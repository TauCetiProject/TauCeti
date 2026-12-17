/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Exact
public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.Basic
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Compatibility of Galois descent for difference modules

This file establishes the compatibility of finite Galois descent for difference modules
(`TauCeti.FrobeniusModuleCat.GaloisDescentData`) with tensor products and the monoidal unit,
exact sequences, and twists of the Frobenius operator by central Galois elements:

* **Monoidal compatibility**: `unit` and `tensorObj` equip the unit module and tensor products
  with descent data, and over a finite Galois field extension `descendUnitIso` and
  `descendTensorIso` identify the descended unit and tensor products with those of the
  descended modules, compatibly with the scalar-extension comparisons.
* **Exactness**: `descendShortComplex` descends equivariant short complexes, and over fields
  `descendShortComplex_shortExact_iff` shows that a descended sequence is short exact if and
  only if the original sequence is short exact.
* **Twists**: twisting a difference module by a central group element `g₀` (`Φ ↦ D_{g₀} ∘ Φ`)
  yields an isomorphic descended module (`descendTwistIso`).

## References

The finite descent and ramification setting for the twist comparison is discussed in

* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Proposition 1.9.
* J.-P. Ramis, J. Sauloy, and C. Zhang, *Local analytic classification of q-difference equations*,
  Theorem 2.2.1(iv).
* J. Sauloy, *Classification analytique locale des équations aux q-différences de pentes
  arbitraires*, §§1.4 and 2.3.2.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat.GaloisDescentData

variable {K L : Type u} [Field K] [Field L] [Algebra K L] in
/-- A field extension is faithfully flat. -/
private theorem faithfullyFlat_algebraMap : (algebraMap K L).FaithfullyFlat :=
  RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {σ : K ≃+* K} {τ : L ≃+* L}
  {h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L)} in
/-- Scalar extension along a field extension is faithful on difference modules. -/
local instance : (extendScalars (algebraMap K L) h).Faithful :=
  faithful_extendScalars_of_faithfullyFlat (algebraMap K L) h faithfullyFlat_algebraMap

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {σ : K ≃+* K} {τ : L ≃+* L}
  {h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L)} in
/-- Scalar extension along a field extension reflects isomorphisms of difference modules. -/
local instance : (extendScalars (algebraMap K L) h).ReflectsIsomorphisms :=
  reflectsIsomorphisms_extendScalars_of_faithfullyFlat (algebraMap K L) h
    faithfullyFlat_algebraMap

/-- `ModuleCat.extendScalars_isEquivalence_of_ringEquiv`, restated for the coercion of a ring
automorphism to a ring endomorphism, the form in which coefficient automorphisms appear here. -/
local instance {R : Type u} [CommRing R] (e : R ≃+* R) :
    (ModuleCat.extendScalars.{u, u, u} (e : R →+* R)).IsEquivalence :=
  ModuleCat.extendScalars_isEquivalence_of_ringEquiv e

section Monoidal

section Carriers

/-! The carrier of a tensor product of difference modules is the tensor product of the carriers
only after unfolding the monoidal structure. The following lemmas state the tensor operator and
tensor products of horizontal maps on `M.carrier ⊗[S] N.carrier`, so that later proofs can
rewrite with ordinary tensor product lemmas. -/

variable {S : Type u} [CommRing S] {ρ : S →+* S}

/-- The operator of a tensor product, applied on the tensor product of the carriers. -/
private theorem tensor_frobenius_apply_map (M N : FrobeniusModuleCat ρ)
    (x : M.carrier ⊗[S] N.carrier) :
    (M ⊗ N).frobenius x = TensorProduct.map M.frobenius N.frobenius x :=
  DFunLike.congr_fun (tensor_frobenius M N) x

/-- A tensor product of horizontal maps, applied on the tensor product of the carriers. -/
private theorem tensorHom_hom_f_apply_map {M M' N N' : FrobeniusModuleCat ρ} (f : M ⟶ M')
    (g : N ⟶ N') (x : M.carrier ⊗[S] N.carrier) :
    (f ⊗ₘ g).hom.f x = TensorProduct.map f.hom.f.hom g.hom.f.hom x := by
  rw [tensorHom_hom_f]
  exact LinearMap.congr_fun (ModuleCat.hom_tensorHom f.hom.f g.hom.f) x

/-- A composite of horizontal maps out of a tensor product, applied on the tensor product of the
carriers. -/
private theorem tensor_comp_hom_f_apply {M N P Q : FrobeniusModuleCat ρ} (φ : M ⊗ N ⟶ P)
    (ψ : P ⟶ Q) (x : M.carrier ⊗[S] N.carrier) :
    (φ ≫ ψ).hom.f x = ψ.hom.f (φ.hom.f x) := by
  rw [comp_hom_f]
  exact ModuleCat.comp_apply φ.hom.f ψ.hom.f x

/-- Horizontal maps out of a tensor product agree if they agree on pure tensors. -/
private theorem tensor_hom_ext {M N P : FrobeniusModuleCat ρ} {φ ψ : M ⊗ N ⟶ P}
    (hφψ : ∀ (m : M.carrier) (n : N.carrier), φ.hom.f (m ⊗ₜ n) = ψ.hom.f (m ⊗ₜ n)) :
    φ = ψ :=
  hom_ext (ModuleCat.MonoidalCategory.tensor_ext hφψ)

end Carriers

section ExtendScalarsCarriers

/-! The carrier of a scalar extension of difference modules is the module scalar extension
`L ⊗[K] X` only after unfolding `extendScalars`. The following lemmas evaluate the scalar
extension of maps and its monoidal comparisons on pure tensors. -/

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))

/-- The scalar extension of a horizontal map acts on pure tensors on the second factor. -/
private theorem extendScalars_map_hom_f_tmul {X Y : FrobeniusModuleCat (σ : K →+* K)}
    (φ : X ⟶ Y) (a : L) (x : X.carrier) :
    ((extendScalars (algebraMap K L) h).map φ).hom.f (a ⊗ₜ[K, algebraMap K L] x) =
      a ⊗ₜ[K, algebraMap K L] φ.hom.f x := by
  rw [extendScalars_map_hom_f]
  exact ModuleCat.ExtendScalars.map_tmul (algebraMap K L) φ.hom.f a x

/-- The unit comparison of scalar extension sends `a` to `a ⊗ 1`. -/
private theorem extendScalarsεIso_hom_hom_f_apply
    (a : (𝟙_ (FrobeniusModuleCat (τ : L →+* L))).carrier) :
    (extendScalarsεIso (algebraMap K L) h).hom.hom.f a = a ⊗ₜ[K, algebraMap K L] (1 : K) := by
  rw [extendScalarsεIso_hom_hom_f]
  exact ModuleCat.extendScalars_ε_apply (algebraMap K L) a

/-- The tensor comparison of scalar extension multiplies the coefficients of pure tensors. -/
private theorem extendScalarsμIso_hom_hom_f_tmul (X Y : FrobeniusModuleCat (σ : K →+* K))
    (a b : L) (x : X.carrier) (y : Y.carrier) :
    (extendScalarsμIso (algebraMap K L) h X Y).hom.hom.f
        (TensorProduct.tmul L
          (M := ((extendScalars (algebraMap K L) h).obj X).carrier)
          (N := ((extendScalars (algebraMap K L) h).obj Y).carrier)
          (a ⊗ₜ[K, algebraMap K L] x) (b ⊗ₜ[K, algebraMap K L] y)) =
      (a * b) ⊗ₜ[K, algebraMap K L] (x ⊗ₜ[K] y) := by
  rw [extendScalarsμIso_hom_hom_f]
  exact ModuleCat.extendScalars_μ_tmul (algebraMap K L) X.carrier Y.carrier a b x y

end ExtendScalarsCarriers

section CommRing

variable (G : Type*) [Group G] {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  [MulSemiringAction G L] [SMulCommClass G K L]

/-- The canonical Galois descent data on the unit difference module `(L, τ)` when the Galois
action commutes with `τ`. -/
def unit (K : Type u) [CommRing K] [Algebra K L] [SMulCommClass G K L] (τ : L ≃+* L)
    (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) :
    GaloisDescentData G K (𝟙_ (FrobeniusModuleCat (τ : L →+* L))) :=
  letI : DistribMulAction G ((ModuleCat.restrictScalars (algebraMap K L)).obj
      (𝟙_ (FrobeniusModuleCat (τ : L →+* L))).carrier) :=
    inferInstanceAs (DistribMulAction G L)
  haveI : SMulCommClass G K ((ModuleCat.restrictScalars (algebraMap K L)).obj
      (𝟙_ (FrobeniusModuleCat (τ : L →+* L))).carrier) :=
    ⟨fun g c (a : L) ↦ by
      -- `c • a` in `restrictScalars` is `algebraMap K L c * a`, and `G` fixes `algebraMap K L c`.
      change g • (algebraMap K L c * a) = algebraMap K L c * (g • a)
      rw [smul_mul', smul_algebraMap]⟩
  { representation := Representation.ofDistribMulAction K G _
    map_smul := fun g a (v : L) ↦ by
      -- The unit carrier is `L`: its scalar multiplication is multiplication in `L`, and the
      -- representation acts by `g • ·`.
      change g • (a * v) = g • a * g • v
      exact smul_mul' g a v
    commute_frobenius := fun g v ↦
      -- The unit carrier and its restriction of scalars have the elements of `L`.
      let v' : L := v
      (congrArg (fun x : L ↦ g • x)
        (tensorUnit_frobenius_apply (σ := (τ : L →+* L)) v')).trans
        ((hτ g v').trans (tensorUnit_frobenius_apply (σ := (τ : L →+* L)) (g • v')).symm) }

/-- The descent representation on the unit module acts by the Galois action on `L`. -/
@[simp]
theorem unit_representation_apply (τ : L ≃+* L)
    (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) (g : G) (a : L) :
    (unit G K τ hτ).representation g a = g • a :=
  (rfl)

variable {G} {τ : L ≃+* L} {M N M' N' : FrobeniusModuleCat (τ : L →+* L)}

private def tensorSemilinear (D : GaloisDescentData G K M) (E : GaloisDescentData G K N)
    (g : G) :
    M.carrier ⊗[L] N.carrier →ₛₗ[MulSemiringAction.toRingHom G L g] M.carrier ⊗[L] N.carrier :=
  TensorProduct.map (D.semilinearMap g) (E.semilinearMap g)

private def tensorRepMap (D : GaloisDescentData G K M) (E : GaloisDescentData G K N)
    (g : G) :
    ((ModuleCat.restrictScalars (algebraMap K L)).obj (M ⊗ N).carrier) →ₗ[K]
      ((ModuleCat.restrictScalars (algebraMap K L)).obj (M ⊗ N).carrier) :=
  ModuleCat.restrictScalarsLinearMap (algebraMap K L) (algebraMap K L) (D.tensorSemilinear E g)
    fun c ↦ (MulSemiringAction.toRingHom_apply G L g (algebraMap K L c)).trans
      (smul_algebraMap g c)

omit [SMulCommClass G K L] in
private theorem tensorSemilinear_tmul (D : GaloisDescentData G K M)
    (E : GaloisDescentData G K N) (g : G) (m : M.carrier) (n : N.carrier) :
    D.tensorSemilinear E g (m ⊗ₜ[L] n) = D.semilinearMap g m ⊗ₜ[L] E.semilinearMap g n :=
  TensorProduct.map_tmul _ _ _ _

/-- `tensorRepMap` applies as `tensorSemilinear` on the underlying tensor product. -/
private theorem tensorRepMap_apply (D : GaloisDescentData G K M)
    (E : GaloisDescentData G K N) (g : G) (x : M.carrier ⊗[L] N.carrier) :
    D.tensorRepMap E g x = D.tensorSemilinear E g x :=
  ModuleCat.restrictScalarsLinearMap_apply _ _ _ _ _

omit [SMulCommClass G K L] in
/-- Semilinear maps that intertwine the descent actions factorwise have a tensor product that
intertwines the tensor actions. -/
private theorem tensorSemilinear_map {ρ : L →+* L} (D : GaloisDescentData G K M)
    (E : GaloisDescentData G K N) (D' : GaloisDescentData G K M')
    (E' : GaloisDescentData G K N') (g : G) (f₁ : M.carrier →ₛₗ[ρ] M'.carrier)
    (f₂ : N.carrier →ₛₗ[ρ] N'.carrier)
    (hf₁ : ∀ m, D'.semilinearMap g (f₁ m) = f₁ (D.semilinearMap g m))
    (hf₂ : ∀ n, E'.semilinearMap g (f₂ n) = f₂ (E.semilinearMap g n))
    (x : M.carrier ⊗[L] N.carrier) :
    D'.tensorSemilinear E' g (TensorProduct.map f₁ f₂ x) =
      TensorProduct.map f₁ f₂ (D.tensorSemilinear E g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp only [TensorProduct.map_tmul, tensorSemilinear_tmul, hf₁, hf₂]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The tensor product of two Galois descent data on difference modules over `L`. -/
def tensorObj (D : GaloisDescentData G K M) (E : GaloisDescentData G K N) :
    GaloisDescentData G K (M ⊗ N) where
  representation :=
    { toFun := D.tensorRepMap E
      map_one' := LinearMap.ext fun (x : M.carrier ⊗[L] N.carrier) ↦ by
        -- The unit endomorphism over the base ring acts by the identity on the tensor carrier.
        change D.tensorRepMap E 1 x = x
        rw [tensorRepMap_apply]
        induction x using TensorProduct.inductionOn with
        | tmul m n => rw [tensorSemilinear_tmul, semilinearMap_one, semilinearMap_one]
        | add x y hx hy => rw [map_add, hx, hy]
      map_mul' g h := LinearMap.ext fun (x : M.carrier ⊗[L] N.carrier) ↦ by
        -- Multiplication of endomorphisms over the base ring is composition on this carrier.
        change D.tensorRepMap E (g * h) x = D.tensorRepMap E g (D.tensorRepMap E h x)
        simp only [tensorRepMap_apply]
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          rw [tensorSemilinear_tmul, tensorSemilinear_tmul, tensorSemilinear_tmul,
            semilinearMap_mul, semilinearMap_mul]
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy] }
  map_smul g a (v : M.carrier ⊗[L] N.carrier) := by
    -- The representation field is defined by `tensorRepMap`, which wraps `tensorSemilinear`.
    change D.tensorRepMap E g (a • v) = (g • a) • D.tensorRepMap E g v
    rw [tensorRepMap_apply, tensorRepMap_apply]
    exact (D.tensorSemilinear E g).map_smulₛₗ a v
  commute_frobenius g (v : M.carrier ⊗[L] N.carrier) := by
    -- The representation field is the tensor action viewed as a linear map over the base ring.
    change D.tensorRepMap E g ((M ⊗ N).frobenius v) =
      (M ⊗ N).frobenius (D.tensorRepMap E g v)
    rw [D.tensorRepMap_apply E g ((M ⊗ N).frobenius v), D.tensorRepMap_apply E g v,
      tensor_frobenius_apply_map, tensor_frobenius_apply_map]
    refine D.tensorSemilinear_map E D E g _ _ (fun m ↦ ?_) (fun n ↦ ?_) v
    · rw [semilinearMap_apply, semilinearMap_apply]
      exact D.commute_frobenius g m
    · rw [semilinearMap_apply, semilinearMap_apply]
      exact E.commute_frobenius g n

private theorem tensorRepMap_tmul (D : GaloisDescentData G K M)
    (E : GaloisDescentData G K N) (g : G) (m : M.carrier) (n : N.carrier) :
    D.tensorRepMap E g (m ⊗ₜ[L] n) = D.semilinearMap g m ⊗ₜ[L] E.semilinearMap g n :=
  (D.tensorRepMap_apply E g _).trans (D.tensorSemilinear_tmul E g m n)

/-- The tensor descent action, applied on the tensor product of the carriers. -/
private theorem tensorObj_representation_apply (D : GaloisDescentData G K M)
    (E : GaloisDescentData G K N) (g : G) (x : M.carrier ⊗[L] N.carrier) :
    (D.tensorObj E).representation g x = D.tensorSemilinear E g x :=
  -- The representation field is defined by `tensorRepMap`, which wraps `tensorSemilinear`.
  D.tensorRepMap_apply E g x

/-- On pure tensors, the tensor descent action acts factorwise. -/
@[simp]
theorem tensorObj_representation_tmul (D : GaloisDescentData G K M)
    (E : GaloisDescentData G K N) (g : G) (m : M.carrier) (n : N.carrier) :
    (D.tensorObj E).representation g (m ⊗ₜ[L] n) =
      (D.representation g m) ⊗ₜ[L] (E.representation g n) := by
  -- The representation field is defined by this base-ring linear map.
  change D.tensorRepMap E g (m ⊗ₜ[L] n) = _
  exact (D.tensorRepMap_tmul E g m n).trans
    (congrArg₂ (· ⊗ₜ[L] ·) (D.semilinearMap_apply g m) (E.semilinearMap_apply g n))

/-- The tensor product of two equivariant horizontal maps is equivariant. -/
theorem IsEquivariant.tensorHom {D : GaloisDescentData G K M} {E : GaloisDescentData G K N}
    {D' : GaloisDescentData G K M'} {E' : GaloisDescentData G K N'}
    {f : M ⟶ M'} {g : N ⟶ N'} (hf : D.IsEquivariant D' f) (hg : E.IsEquivariant E' g) :
    (D.tensorObj E).IsEquivariant (D'.tensorObj E') (f ⊗ₘ g) := by
  rw [isEquivariant_iff] at hf hg ⊢
  -- The restricted carrier of `M ⊗ N` has the elements of `M.carrier ⊗[L] N.carrier`.
  intro γ (v : M.carrier ⊗[L] N.carrier)
  rw [tensorHom_hom_f_apply_map, tensorObj_representation_apply, tensorObj_representation_apply,
    tensorHom_hom_f_apply_map]
  refine D.tensorSemilinear_map E D' E' γ _ _ (fun m ↦ ?_) (fun n ↦ ?_) v
  · rw [semilinearMap_apply, semilinearMap_apply]
    exact hf γ m
  · rw [semilinearMap_apply, semilinearMap_apply]
    exact hg γ n

end CommRing

section Field

section Unit

variable (G : Type*) {K L : Type u} [Field K] [Field L] [Algebra K L]
  [Group G] [MulSemiringAction G L] [IsGaloisGroup G K L]
  {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))

private def descendUnitLin (K : Type u) [Field K] [Algebra K L] [IsGaloisGroup G K L]
    (τ : L ≃+* L) (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) :
    K →ₗ[K] (unit G K τ hτ).representation.invariants where
  toFun (c : K) := ⟨(algebraMap K L c : L), fun g ↦
    (smul_algebraMap g c : g • algebraMap K L c = algebraMap K L c)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r (c : K) := Subtype.ext (map_mul (algebraMap K L) r c)

private theorem descendUnitLin_bijective (K : Type u) [Field K] [Algebra K L] [IsGaloisGroup G K L]
    (τ : L ≃+* L) (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) :
    Function.Bijective (descendUnitLin G K τ hτ) := by
  refine ⟨fun c₁ c₂ hc ↦ (algebraMap K L).injective (congrArg Subtype.val hc), fun ⟨a, ha⟩ ↦ ?_⟩
  -- The invariant vector `a` lies in the restricted unit carrier, whose elements are those of `L`.
  let a' : L := a
  have ha' : ∀ g : G, g • a' = a' := fun g ↦
    (unit_representation_apply G τ hτ g a').symm.trans
      (((unit G K τ hτ).representation.mem_invariants a).mp ha g)
  obtain ⟨c, hc⟩ := (IsGaloisGroup.isInvariant (G := G) (A := K) (B := L)).isInvariant a' ha'
  exact ⟨c, Subtype.ext hc⟩

private def descendUnitCarrierIso (K : Type u) [Field K] [Algebra K L] [IsGaloisGroup G K L]
    (σ : K ≃+* K) (τ : L ≃+* L)
    (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
    (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) :
    (𝟙_ (FrobeniusModuleCat (σ : K →+* K))).carrier ≅ ((unit G K τ hτ).descend h).carrier :=
  (LinearEquiv.ofBijective (descendUnitLin G K τ hτ)
    (descendUnitLin_bijective G K τ hτ)).toModuleIso

private theorem descendUnitCarrierIso_commutes (K : Type u) [Field K] [Algebra K L]
    [IsGaloisGroup G K L] (σ : K ≃+* K) (τ : L ≃+* L)
    (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
    (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a))
    (m : (𝟙_ (FrobeniusModuleCat (σ : K →+* K))).carrier) :
    (descendUnitCarrierIso G K σ τ h hτ).hom ((𝟙_ (FrobeniusModuleCat (σ : K →+* K))).frobenius m) =
      ((unit G K τ hτ).descend h).frobenius ((descendUnitCarrierIso G K σ τ h hτ).hom m) := by
  -- The unit carrier of `(K, σ)` has the elements of `K`.
  let c : K := m
  apply Subtype.ext
  refine (congrArg (algebraMap K L) (tensorUnit_frobenius_apply (σ := (σ : K →+* K)) c)).trans ?_
  refine (RingHom.congr_fun h c).trans ?_
  refine (tensorUnit_frobenius_apply (σ := (τ : L →+* L)) (algebraMap K L c)).symm.trans ?_
  exact (descend_frobenius_val (D := unit G K τ hτ) h ⟨algebraMap K L c, _⟩).symm

/-- Descending the unit module `(L, τ)` with its canonical Galois action recovers the unit
module `(K, σ)`. -/
def descendUnitIso (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) :
    𝟙_ (FrobeniusModuleCat (σ : K →+* K)) ≅ (unit G K τ hτ).descend h :=
  isoMkOfFrobenius (descendUnitCarrierIso G K σ τ h hτ)
    (descendUnitCarrierIso_commutes G K σ τ h hτ)

/-- The unit descent isomorphism maps `c : K` to `algebraMap K L c` in the invariants. -/
@[simp]
theorem descendUnitIso_hom_apply_val (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) (c : K) :
    ((descendUnitIso G h hτ).hom.hom.f c).val = algebraMap K L c := by
  rw [descendUnitIso, isoMkOfFrobenius_hom_hom_f]
  -- `descendUnitCarrierIso` is the linear equivalence underlying `descendUnitLin`, which sends
  -- `c` to `algebraMap K L c` by definition.
  rfl

variable [Finite G]

/-- Under scalar extension, `descendUnitIso` matches the monoidal unit comparison
`extendScalarsεIso` with `descendIso` of the unit module. -/
@[reassoc]
theorem extendScalars_map_descendUnitIso_comp_descendIso
    (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) :
    (extendScalarsεIso (algebraMap K L) h).hom ≫
        (extendScalars (algebraMap K L) h).map (descendUnitIso G h hτ).hom ≫
          ((unit G K τ hτ).descendIso h).hom =
      𝟙 _ := by
  apply hom_ext
  refine ConcreteCategory.ext_apply fun a ↦ ?_
  rw [comp_hom_f, comp_hom_f, id_hom_f, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.id_apply, extendScalarsεIso_hom_hom_f_apply]
  -- The pure tensor `a ⊗ 1` has its first factor in the unit carrier, which is `L` only after
  -- unfolding, so the remaining comparisons are evaluated with `Eq.trans` rather than `rw`.
  refine (congrArg _
    (extendScalars_map_hom_f_tmul h (descendUnitIso G h hτ).hom a (1 : K))).trans ?_
  refine ((unit G K τ hτ).descendIso_hom_tmul h a _).trans ?_
  rw [descendUnitIso_hom_apply_val, map_one]
  -- Scalar multiplication on the unit carrier is multiplication in `L`.
  exact mul_one (M := L) a

end Unit

section Tensor

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] [Finite G] [IsGaloisGroup G K L]
  {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  {M N M' N' : FrobeniusModuleCat (τ : L →+* L)}
  (D : GaloisDescentData G K M) (E : GaloisDescentData G K N)

/-- The original coefficient action on the carrier of a restricted module. -/
local instance (V : ModuleCat L) :
    Module L ((ModuleCat.restrictScalars (algebraMap K L)).obj V) := V.isModule

/-- `ModuleCat.isScalarTower_restrictScalars_algebraMap`, restated for the local action above. -/
local instance (V : ModuleCat L) :
    IsScalarTower K L ((ModuleCat.restrictScalars (algebraMap K L)).obj V) :=
  ModuleCat.isScalarTower_restrictScalars_algebraMap V

/-- Commutativity of the `L`- and `K`-actions on the carrier of a restricted module. -/
local instance (V : ModuleCat L) :
    SMulCommClass L K ((ModuleCat.restrictScalars (algebraMap K L)).obj V) :=
  ⟨fun a c x ↦ by
    rw [ModuleCat.restrictScalars.smul_def, ModuleCat.restrictScalars.smul_def]
    exact smul_comm a (algebraMap K L c) (x : V)⟩

/-- The bilinear map `(v, w) ↦ v ⊗ w` over `L`, viewed on the restricted carriers. -/
private abbrev tensorMk :
    ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) →ₗ[L]
      ((ModuleCat.restrictScalars (algebraMap K L)).obj N.carrier) →ₗ[L]
        ((ModuleCat.restrictScalars (algebraMap K L)).obj (M ⊗ N).carrier) :=
  TensorProduct.mk L M.carrier N.carrier

omit [Finite G] in
private theorem tensorMk_mem_invariants (v : D.representation.invariants)
    (w : E.representation.invariants) :
    tensorMk (M := M) (N := N) (D.representation.invariants.subtype v)
        (E.representation.invariants.subtype w) ∈
      LinearMap.range (D.tensorObj E).representation.invariants.subtype := by
  refine ⟨⟨(v.val : M.carrier) ⊗ₜ[L] (w.val : N.carrier), fun g ↦ ?_⟩, rfl⟩
  exact (D.tensorObj_representation_tmul E g v.val w.val).trans
    (congrArg₂ (· ⊗ₜ[L] ·) ((D.representation.mem_invariants _).mp v.property g)
      ((E.representation.mem_invariants _).mp w.property g))

omit [Finite G] in
private def descendTensorBilin :
    (D.descend h).carrier →ₗ[K] (E.descend h).carrier →ₗ[K]
      ((D.tensorObj E).descend h).carrier :=
  LinearMap.restrictScalarsRange₂ D.representation.invariants.subtype
    E.representation.invariants.subtype (D.tensorObj E).representation.invariants.subtype
    Subtype.val_injective tensorMk (D.tensorMk_mem_invariants E)

omit [Finite G] in
private theorem descendTensorBilin_apply_val (v : (D.descend h).carrier)
    (w : (E.descend h).carrier) :
    (D.descendTensorBilin h E v w).val = (v.val : M.carrier) ⊗ₜ[L] (w.val : N.carrier) :=
  LinearMap.restrictScalarsRange₂_apply D.representation.invariants.subtype
    E.representation.invariants.subtype (D.tensorObj E).representation.invariants.subtype
    Subtype.val_injective tensorMk (D.tensorMk_mem_invariants E) v w

private def descendTensorCarrierHom :
    (D.descend h ⊗ E.descend h).carrier ⟶ ((D.tensorObj E).descend h).carrier :=
  ModuleCat.ofHom (TensorProduct.lift (D.descendTensorBilin h E))

private def descendTensorHom :
    (D.descend h) ⊗ (E.descend h) ⟶ (D.tensorObj E).descend h :=
  homMkOfFrobenius (D.descendTensorCarrierHom h E) fun x ↦ by
    let φ := TensorProduct.lift (D.descendTensorBilin h E)
    revert x
    -- The carrier of `D.descend h ⊗ E.descend h` has the elements of the tensor product of the
    -- carriers (`tensor_carrier`).
    refine fun (x : (D.descend h).carrier ⊗[K] (E.descend h).carrier) ↦ ?_
    -- The carrier map is the linear lift of the bilinear pairing on invariant vectors.
    change φ ((D.descend h ⊗ E.descend h).frobenius x) =
      ((D.tensorObj E).descend h).frobenius (φ x)
    rw [tensor_frobenius_apply_map]
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      apply Subtype.ext
      rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
        descend_frobenius_val, D.descendTensorBilin_apply_val h E,
        D.descendTensorBilin_apply_val h E, descend_frobenius_val, descend_frobenius_val]
      exact (tensor_frobenius_tmul M N v.val w.val).symm
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

omit [Finite G] in
private theorem descendTensorHom_tmul_val (v : (D.descend h).carrier)
    (w : (E.descend h).carrier) :
    ((D.descendTensorHom h E).hom.f (v ⊗ₜ[K] w)).val = v.val ⊗ₜ[L] w.val := by
  rw [descendTensorHom, homMkOfFrobenius_hom_f]
  exact (congrArg Subtype.val (TensorProduct.lift.tmul
    (R := K) (M := (D.descend h).carrier) (N := (E.descend h).carrier) v w)).trans
    (D.descendTensorBilin_apply_val h E v w)

private theorem extendScalars_map_descendTensorHom_tmul
    (a b : L) (v : (D.descend h).carrier) (w : (E.descend h).carrier) :
    ((extendScalarsμIso (algebraMap K L) h (D.descend h) (E.descend h)).hom ≫
        (extendScalars (algebraMap K L) h).map (D.descendTensorHom h E) ≫
          ((D.tensorObj E).descendIso h).hom).hom.f
        (TensorProduct.tmul L
          (M := ((extendScalars (algebraMap K L) h).obj (D.descend h)).carrier)
          (N := ((extendScalars (algebraMap K L) h).obj (E.descend h)).carrier)
          (a ⊗ₜ[K, algebraMap K L] v) (b ⊗ₜ[K, algebraMap K L] w)) =
      ((D.descendIso h).hom.hom.f ⊗ₘ (E.descendIso h).hom.hom.f)
        ((a ⊗ₜ[K, algebraMap K L] v) ⊗ₜ[L] (b ⊗ₜ[K, algebraMap K L] w)) := by
  rw [tensor_comp_hom_f_apply, extendScalarsμIso_hom_hom_f_tmul, comp_hom_f]
  -- The pure tensors live on carriers of scalar extensions and of tensor products, which are
  -- `L ⊗[K] -` and `- ⊗[L] -` only after unfolding, so the remaining maps are evaluated with
  -- `Eq.trans` rather than `rw`.
  refine (ModuleCat.comp_apply _ _ _).trans ?_
  refine (congrArg _
    (extendScalars_map_hom_f_tmul h (D.descendTensorHom h E) (a * b) (v ⊗ₜ[K] w))).trans ?_
  refine ((D.tensorObj E).descendIso_hom_tmul h _ _).trans ?_
  refine Eq.trans ?_ (ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _).symm
  rw [descendTensorHom_tmul_val, descendIso_hom_tmul, descendIso_hom_tmul]
  exact (TensorProduct.smul_tmul_smul a b (v.val : M.carrier) (w.val : N.carrier)).symm

omit [Finite G] in
/-- The comparison between `L ⊗[K] X` and the carrier of the scalar extension of `X`. -/
private def extendScalarsCarrierIso (X : FrobeniusModuleCat (σ : K →+* K)) :
    ModuleCat.of L (L ⊗[K] X.carrier) ≅ ((extendScalars (algebraMap K L) h).obj X).carrier :=
  (ModuleCat.extendScalarsAlgebraMapIso (S := L) X.carrier).symm ≪≫
    (extendScalarsCompForgetIso (algebraMap K L) h).symm.app X

omit [Finite G] in
private theorem extendScalarsCarrierIso_hom_tmul (X : FrobeniusModuleCat (σ : K →+* K)) (a : L)
    (x : X.carrier) :
    (extendScalarsCarrierIso h X).hom (a ⊗ₜ[K] x) = a ⊗ₜ[K, algebraMap K L] x :=
  (ModuleCat.comp_apply _ _ _).trans <|
    (congrArg ((extendScalarsCompForgetIso (algebraMap K L) h).inv.app X)
      (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (S := L) X.carrier a x)).trans
      (by rw [extendScalarsCompForgetIso_inv_app]; exact ModuleCat.id_apply _ _)

private theorem extendScalars_map_descendTensorHom_comp_descendIso :
    (extendScalarsμIso (algebraMap K L) h (D.descend h) (E.descend h)).hom ≫
        (extendScalars (algebraMap K L) h).map (D.descendTensorHom h E) ≫
          ((D.tensorObj E).descendIso h).hom =
      (D.descendIso h).hom ⊗ₘ (E.descendIso h).hom := by
  apply hom_ext
  rw [tensorHom_hom_f]
  apply (cancel_epi ((extendScalarsCarrierIso h (D.descend h)).hom ⊗ₘ
    (extendScalarsCarrierIso h (E.descend h)).hom)).mp
  apply ModuleCat.hom_ext
  apply TensorProduct.curry_injective
  refine LinearMap.ext_one_tmul₂ fun v w ↦ ?_
  simp only [TensorProduct.curry_apply]
  refine (ModuleCat.comp_apply _ _ _).trans <| Eq.trans ?_ (ModuleCat.comp_apply _ _ _).symm
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, extendScalarsCarrierIso_hom_tmul,
    extendScalarsCarrierIso_hom_tmul]
  exact D.extendScalars_map_descendTensorHom_tmul h E 1 1 v w

private instance isIso_descendTensorHom : IsIso (D.descendTensorHom h E) := by
  rw [← isIso_iff_of_reflects_iso _ (extendScalars (algebraMap K L) h),
    ← isIso_comp_right_iff _ ((D.tensorObj E).descendIso h).hom,
    ← isIso_comp_left_iff (extendScalarsμIso (algebraMap K L) h (D.descend h) (E.descend h)).hom,
    D.extendScalars_map_descendTensorHom_comp_descendIso h E]
  infer_instance

/-- Descending a tensor product of Galois descent data is canonically isomorphic to the tensor
product of the descended modules. -/
def descendTensorIso : (D.descend h) ⊗ (E.descend h) ≅ (D.tensorObj E).descend h :=
  asIso (D.descendTensorHom h E)

/-- On pure tensors, `descendTensorIso` maps `v ⊗ w` to `v ⊗ w` in the invariant tensor
submodule. -/
@[simp]
theorem descendTensorIso_hom_tmul_val (v : (D.descend h).carrier) (w : (E.descend h).carrier) :
    ((D.descendTensorIso h E).hom.hom.f (v ⊗ₜ[K] w)).val = v.val ⊗ₜ[L] w.val :=
  D.descendTensorHom_tmul_val h E v w

/-- Under scalar extension, `descendTensorIso` intertwines `extendScalarsμIso` and `descendIso`. -/
@[reassoc]
theorem extendScalars_map_descendTensorIso_comp_descendIso :
    (extendScalarsμIso (algebraMap K L) h (D.descend h) (E.descend h)).hom ≫
        (extendScalars (algebraMap K L) h).map (D.descendTensorIso h E).hom ≫
          ((D.tensorObj E).descendIso h).hom =
      (D.descendIso h).hom ⊗ₘ (E.descendIso h).hom :=
  D.extendScalars_map_descendTensorHom_comp_descendIso h E

/-- `descendTensorIso` is natural in equivariant horizontal maps. -/
@[reassoc]
theorem descendTensorIso_hom_naturality {D' : GaloisDescentData G K M'}
    {E' : GaloisDescentData G K N'} {f : M ⟶ M'} {g : N ⟶ N'}
    (hf : D.IsEquivariant D' f) (hg : E.IsEquivariant E' g) :
    (D.descendMap h D' f hf ⊗ₘ E.descendMap h E' g hg) ≫ (D'.descendTensorIso h E').hom =
      (D.descendTensorIso h E).hom ≫
        (D.tensorObj E).descendMap h (D'.tensorObj E') (f ⊗ₘ g)
          (IsEquivariant.tensorHom hf hg) := by
  refine tensor_hom_ext fun v w ↦ Subtype.ext ?_
  rw [tensor_comp_hom_f_apply, tensor_comp_hom_f_apply, tensorHom_hom_f_apply_map,
    TensorProduct.map_tmul, descendTensorIso_hom_tmul_val, descendMap_val, descendMap_val,
    descendMap_val, descendTensorIso_hom_tmul_val]
  exact ((tensorHom_hom_f_apply_map f g _).trans (TensorProduct.map_tmul _ _ _ _)).symm

end Tensor

end Field

end Monoidal

section Exact

section CommRing

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}
  {σ : K ≃+* K} (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  {M N : FrobeniusModuleCat (τ : L →+* L)}
  (D : GaloisDescentData G K M) (E : GaloisDescentData G K N)

-- The body is exposed so that the projection lemmas below can state `.f`, `.g` and the
-- components of `descendShortComplexIso` without transporting along object equalities.
/-- Descend a short complex of difference modules equipped with equivariant descent data. -/
@[expose]
def descendShortComplex (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    ShortComplex (FrobeniusModuleCat (σ : K →+* K)) where
  X₁ := D₁.descend h
  X₂ := D₂.descend h
  X₃ := D₃.descend h
  f := D₁.descendMap h D₂ S.f hf
  g := D₂.descendMap h D₃ S.g hg
  zero :=
    (D₁.descendMap_comp h D₂ D₃ hf hg).trans <|
      (D₁.descendMap_congr h D₃ _ (D₁.isEquivariant_zero D₃) S.zero).trans
        (D₁.descendMap_zero h D₃)

/-- The first object of a descended short complex is the descent of the original first object. -/
@[simp]
theorem descendShortComplex_X₁ (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplex h S D₁ D₂ D₃ hf hg).X₁ = D₁.descend h :=
  (rfl)

/-- The middle object of a descended short complex is the descent of the original middle object. -/
@[simp]
theorem descendShortComplex_X₂ (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplex h S D₁ D₂ D₃ hf hg).X₂ = D₂.descend h :=
  (rfl)

/-- The last object of a descended short complex is the descent of the original last object. -/
@[simp]
theorem descendShortComplex_X₃ (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplex h S D₁ D₂ D₃ hf hg).X₃ = D₃.descend h :=
  (rfl)

/-- The first map of a descended short complex is the descent of the original first map. -/
@[simp]
theorem descendShortComplex_f (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplex h S D₁ D₂ D₃ hf hg).f = D₁.descendMap h D₂ S.f hf :=
  (rfl)

/-- The second map of a descended short complex is the descent of the original second map. -/
@[simp]
theorem descendShortComplex_g (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplex h S D₁ D₂ D₃ hf hg).g = D₂.descendMap h D₃ S.g hg :=
  (rfl)

end CommRing

section Field

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] [Finite G] [IsGaloisGroup G K L]
  {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))

/-- Extending scalars on a descended short complex recovers the original short complex. -/
def descendShortComplexIso (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplex h S D₁ D₂ D₃ hf hg).map (extendScalars (algebraMap K L) h) ≅ S :=
  ShortComplex.isoMk (D₁.descendIso h) (D₂.descendIso h) (D₃.descendIso h)
    (D₁.descendIso_hom_naturality h D₂ S.f hf).symm
    (D₂.descendIso_hom_naturality h D₃ S.g hg).symm

/-- The first forward component of `descendShortComplexIso` is the descent comparison on `S.X₁`. -/
@[simp]
theorem descendShortComplexIso_hom_τ₁
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplexIso h S D₁ D₂ D₃ hf hg).hom.τ₁ = (D₁.descendIso h).hom :=
  (rfl)

/-- The second forward component of `descendShortComplexIso` is the descent comparison on `S.X₂`. -/
@[simp]
theorem descendShortComplexIso_hom_τ₂
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplexIso h S D₁ D₂ D₃ hf hg).hom.τ₂ = (D₂.descendIso h).hom :=
  (rfl)

/-- The third forward component of `descendShortComplexIso` is the descent comparison on `S.X₃`. -/
@[simp]
theorem descendShortComplexIso_hom_τ₃
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplexIso h S D₁ D₂ D₃ hf hg).hom.τ₃ = (D₃.descendIso h).hom :=
  (rfl)

/-- The first inverse component of `descendShortComplexIso` is the inverse descent comparison on
`S.X₁`. -/
@[simp]
theorem descendShortComplexIso_inv_τ₁
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplexIso h S D₁ D₂ D₃ hf hg).inv.τ₁ = (D₁.descendIso h).inv :=
  (rfl)

/-- The second inverse component of `descendShortComplexIso` is the inverse descent comparison on
`S.X₂`. -/
@[simp]
theorem descendShortComplexIso_inv_τ₂
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplexIso h S D₁ D₂ D₃ hf hg).inv.τ₂ = (D₂.descendIso h).inv :=
  (rfl)

/-- The third inverse component of `descendShortComplexIso` is the inverse descent comparison on
`S.X₃`. -/
@[simp]
theorem descendShortComplexIso_inv_τ₃
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplexIso h S D₁ D₂ D₃ hf hg).inv.τ₃ = (D₃.descendIso h).inv :=
  (rfl)

/-- A descended short complex is short exact if and only if the original short complex is
short exact. -/
@[simp]
theorem descendShortComplex_shortExact_iff
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplex h S D₁ D₂ D₃ hf hg).ShortExact ↔ S.ShortExact := by
  rw [← shortExact_map_extendScalars_iff (algebraMap K L) h faithfullyFlat_algebraMap
      (descendShortComplex h S D₁ D₂ D₃ hf hg),
    ShortComplex.shortExact_iff_of_iso (descendShortComplexIso h S D₁ D₂ D₃ hf hg)]

variable {M N : FrobeniusModuleCat (τ : L →+* L)}
  (D : GaloisDescentData G K M) (E : GaloisDescentData G K N)

/-- An equivariant horizontal map descends to an isomorphism if and only if it is an
isomorphism. -/
@[simp]
theorem descendMap_isIso_iff (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    IsIso (D.descendMap h E f hf) ↔ IsIso f := by
  rw [← isIso_iff_of_reflects_iso _ (extendScalars (algebraMap K L) h),
    D.extendScalars_map_descendMap h E f hf, isIso_comp_left_iff, isIso_comp_right_iff]

/-- An equivariant horizontal map descends to a monomorphism if and only if it is a
monomorphism. -/
@[simp]
theorem descendMap_mono_iff (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    Mono (D.descendMap h E f hf) ↔ Mono f := by
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap K L)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_algebraMap
  rw [← (extendScalars (algebraMap K L) h).mono_map_iff_mono,
    D.extendScalars_map_descendMap h E f hf, mono_comp_iff_of_isIso, mono_comp_iff_of_mono]

/-- An equivariant horizontal map descends to an epimorphism if and only if it is an
epimorphism. -/
@[simp]
theorem descendMap_epi_iff (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    Epi (D.descendMap h E f hf) ↔ Epi f := by
  rw [← (extendScalars (algebraMap K L) h).epi_map_iff_epi,
    D.extendScalars_map_descendMap h E f hf, epi_comp_iff_of_epi, epi_comp_iff_of_isIso]

end Field

end Exact

section Twist

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}
  {M N : FrobeniusModuleCat (τ : L →+* L)} (D : GaloisDescentData G K M)
  (E : GaloisDescentData G K N)

/-- The twisted semilinear operator `D_{g₀} ∘ Φ_M` on `M`, which is semilinear over
`τ' = (a ↦ g₀ • τ a)`. -/
def twistFrobenius (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a) :
    M.carrier →ₛₗ[(τ' : L →+* L)] M.carrier :=
  haveI : RingHomCompTriple (τ : L →+* L) (MulSemiringAction.toRingHom G L g₀) (τ' : L →+* L) :=
    ⟨RingHom.ext fun a ↦ (hτ' a).symm⟩
  (D.semilinearMap g₀).comp M.frobenius

/-- The twisted operator acts by `v ↦ D_{g₀} (Φ_M v)`. -/
@[simp]
theorem twistFrobenius_apply (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (v : M.carrier) :
    D.twistFrobenius g₀ hτ' v = D.representation g₀ (M.frobenius v) :=
  -- A composite of semilinear maps applies as the composite of functions.
  D.semilinearMap_apply g₀ (M.frobenius v)

/-- The twisted operator is bijective, as a composite of bijections. -/
theorem twistFrobenius_bijective (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a) :
    Function.Bijective (D.twistFrobenius g₀ hτ') :=
  (D.semilinearMap_bijective g₀).comp M.frobenius_bijective

/-- The linearization of the twisted operator is an isomorphism. -/
instance isIso_twistFrobenius (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a) :
    IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap (τ' : L →+* L) M.carrier M.carrier).symm
      (D.twistFrobenius g₀ hτ')) :=
  (ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_iff τ' _).mpr
    (D.twistFrobenius_bijective g₀ hτ')

/-- Twist a difference module with Galois descent data by a group element `g₀`: its new
semilinear operator is `D.twistFrobenius g₀ hτ' = D_{g₀} ∘ Φ_M`, which is semilinear over
`a ↦ g₀ • τ a`. -/
@[expose]
def twistModule (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a) :
    FrobeniusModuleCat (τ' : L →+* L) :=
  ofFrobenius M.carrier (D.twistFrobenius g₀ hτ')

/-- The carrier of the twisted difference module is the original carrier. -/
theorem twistModule_carrier (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a) :
    (D.twistModule g₀ hτ').carrier = M.carrier :=
  (rfl)

/-- The semilinear operator of the twisted module is `v ↦ D_{g₀} (Φ_M v)`. -/
@[simp]
theorem twistModule_frobenius_apply (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (v : M.carrier) :
    (D.twistModule g₀ hτ').frobenius v = D.representation g₀ (M.frobenius v) :=
  (DFunLike.congr_fun (frobenius_ofFrobenius M.carrier (D.twistFrobenius g₀ hτ')) v).trans
    (D.twistFrobenius_apply g₀ hτ' v)

/-- When `g₀` is central in `G`, the Galois descent data transfers to the twisted difference
module `D.twistModule g₀ hτ'`. -/
def twist (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g) :
    GaloisDescentData G K (D.twistModule g₀ hτ') where
  representation := D.representation
  map_smul := D.map_smul
  commute_frobenius g v :=
    -- `D_g D_{g₀} Φ = D_{g₀} D_g Φ = D_{g₀} Φ D_g`, by centrality and `D.commute_frobenius`.
    (congrArg (D.representation g) (D.twistModule_frobenius_apply g₀ hτ' v)).trans <|
      (DFunLike.congr_fun ((hcomm g).map D.representation).eq.symm (M.frobenius v)).trans <|
        (congrArg (D.representation g₀) (D.commute_frobenius g v)).trans
          (D.twistModule_frobenius_apply g₀ hτ' (D.representation g v)).symm

/-- The twisted Galois descent data has the same underlying representation. -/
@[simp]
theorem twist_representation (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g) :
    (D.twist g₀ hτ' hcomm).representation = D.representation :=
  (rfl)

/-- An equivariant horizontal map induces a horizontal map between twisted modules;
when `g₀` is central, `IsEquivariant.twistMap` shows it is equivariant for the twisted
descent data. -/
def twistMap (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    D.twistModule g₀ hτ' ⟶ E.twistModule g₀ hτ' :=
  homMkOfFrobenius (M := D.twistModule g₀ hτ') (N := E.twistModule g₀ hτ') f.hom.f fun v ↦ by
    -- The twisted module has the original carrier (`twistModule_carrier`), and the carrier map is
    -- `f.hom.f` on it.
    let w : M.carrier := v
    change f.hom.f ((D.twistModule g₀ hτ').frobenius w) =
      (E.twistModule g₀ hτ').frobenius (f.hom.f w)
    rw [D.twistModule_frobenius_apply g₀ hτ' w,
      E.twistModule_frobenius_apply g₀ hτ' (f.hom.f w),
      ← (D.isEquivariant_iff E f).mp hf g₀ (M.frobenius w), map_frobenius]

/-- The twisted map acts on the underlying module by `f.hom.f`. -/
@[simp]
theorem twistMap_hom_f_apply (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (f : M ⟶ N) (hf : D.IsEquivariant E f) (v : M.carrier) :
    (D.twistMap E g₀ hτ' f hf).hom.f v = f.hom.f v :=
  ConcreteCategory.congr_hom
    (homMkOfFrobenius_hom_f (M := D.twistModule g₀ hτ') (N := E.twistModule g₀ hτ') f.hom.f _) v

variable {D E} in
/-- A twisted equivariant map remains equivariant for the twisted descent data. -/
theorem IsEquivariant.twistMap (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g) {f : M ⟶ N} (hf : D.IsEquivariant E f) :
    (D.twist g₀ hτ' hcomm).IsEquivariant (E.twist g₀ hτ' hcomm)
      (D.twistMap E g₀ hτ' f hf) := by
  rw [isEquivariant_iff]
  intro g v
  -- The twisted descent data have the original representations (`twist_representation`).
  exact (congrArg (E.representation g) (D.twistMap_hom_f_apply E g₀ hτ' f hf v)).trans <|
    ((D.isEquivariant_iff E f).mp hf g v).trans
      (D.twistMap_hom_f_apply E g₀ hτ' f hf (D.representation g v)).symm

section Intertwine

variable [SMulCommClass G K L] {σ : K ≃+* K}

/-- Twisting `τ` by `g₀ ∈ G` preserves the intertwining identity with `σ` on `K`. -/
theorem twist_intertwines
    (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
    (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a) :
    (algebraMap K L).comp (σ : K →+* K) = (τ' : L →+* L).comp (algebraMap K L) :=
  -- `algebraMap K L (σ c) = g₀ • algebraMap K L (σ c) = g₀ • τ (algebraMap K L c)`.
  RingHom.ext fun c ↦ (smul_algebraMap g₀ (σ c)).symm.trans <|
    (congrArg (g₀ • ·) (RingHom.congr_fun h c)).trans (hτ' (algebraMap K L c)).symm

variable (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))

private def descendTwistCarrierIso (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g) :
    ((D.twist g₀ hτ' hcomm).descend (twist_intertwines h g₀ hτ')).carrier ≅
      (D.descend h).carrier :=
  Iso.refl _

private theorem descendTwistCarrierIso_commutes (g₀ : G) {τ' : L ≃+* L}
    (hτ' : ∀ a, τ' a = g₀ • τ a) (hcomm : ∀ g : G, Commute g₀ g)
    (v : ((D.twist g₀ hτ' hcomm).descend (twist_intertwines h g₀ hτ')).carrier) :
    (D.descendTwistCarrierIso h g₀ hτ' hcomm).hom
        (((D.twist g₀ hτ' hcomm).descend (twist_intertwines h g₀ hτ')).frobenius v) =
      (D.descend h).frobenius ((D.descendTwistCarrierIso h g₀ hτ' hcomm).hom v) :=
  Subtype.ext <| by
    refine (descend_frobenius_val (D := D.twist g₀ hτ' hcomm) _ v).trans ?_
    refine (D.twistModule_frobenius_apply g₀ hτ' v.val).trans ?_
    have hv : D.representation g₀ (M.frobenius v.val) = M.frobenius v.val :=
      (D.commute_frobenius g₀ v.val).trans
        (congrArg M.frobenius ((D.representation.mem_invariants _).mp v.property g₀))
    exact hv.trans (D.descend_frobenius_val h v).symm

/-- Twisting by a central group element preserves the descended difference module up to canonical
isomorphism: on invariant vectors `D_{g₀}` acts trivially. -/
def descendTwistIso (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g) :
    (D.twist g₀ hτ' hcomm).descend (twist_intertwines h g₀ hτ') ≅ D.descend h :=
  isoMkOfFrobenius (D.descendTwistCarrierIso h g₀ hτ' hcomm)
    (D.descendTwistCarrierIso_commutes h g₀ hτ' hcomm)

/-- The twist descent isomorphism is the identity on invariant vectors. -/
@[simp]
theorem descendTwistIso_hom_val (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g)
    (v : ((D.twist g₀ hτ' hcomm).descend (twist_intertwines h g₀ hτ')).carrier) :
    ((D.descendTwistIso h g₀ hτ' hcomm).hom.hom.f v).val = v.val := by
  rw [descendTwistIso, isoMkOfFrobenius_hom_hom_f, descendTwistCarrierIso, Iso.refl_hom]
  exact congrArg Subtype.val (ModuleCat.id_apply _ v)

/-- The twist descent isomorphism is natural in equivariant horizontal maps. -/
@[reassoc]
theorem descendTwistIso_hom_naturality (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g) {f : M ⟶ N} (hf : D.IsEquivariant E f) :
    (D.twist g₀ hτ' hcomm).descendMap (twist_intertwines h g₀ hτ') (E.twist g₀ hτ' hcomm)
        (D.twistMap E g₀ hτ' f hf) (hf.twistMap g₀ hτ' hcomm) ≫
        (E.descendTwistIso h g₀ hτ' hcomm).hom =
      (D.descendTwistIso h g₀ hτ' hcomm).hom ≫ D.descendMap h E f hf := by
  apply hom_ext
  apply ModuleCat.hom_ext
  ext v
  apply Subtype.ext
  rw [comp_hom_f, comp_hom_f, ModuleCat.comp_apply, ModuleCat.comp_apply,
    descendTwistIso_hom_val, descendMap_val, descendMap_val, descendTwistIso_hom_val]
  exact D.twistMap_hom_f_apply E g₀ hτ' f hf v.val

end Intertwine

end Twist

end TauCeti.FrobeniusModuleCat.GaloisDescentData
