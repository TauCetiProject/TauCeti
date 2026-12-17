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

section Monoidal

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
    map_smul := fun g a (v : L) ↦ smul_eq_mul a v ▸ smul_mul' g a v
    commute_frobenius := fun g v ↦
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
    (g : G) : (M ⊗ N).carrier →ₛₗ[MulSemiringAction.toRingHom G L g] (M ⊗ N).carrier :=
  TensorProduct.map (D.semilinearMap g) (E.semilinearMap g)

private def tensorRepMap (D : GaloisDescentData G K M) (E : GaloisDescentData G K N)
    (g : G) :
    ((ModuleCat.restrictScalars (algebraMap K L)).obj (M ⊗ N).carrier) →ₗ[K]
      ((ModuleCat.restrictScalars (algebraMap K L)).obj (M ⊗ N).carrier) :=
  ModuleCat.restrictScalarsLinearMap (algebraMap K L) (algebraMap K L) (D.tensorSemilinear E g)
    fun c ↦ (MulSemiringAction.toRingHom_apply G L g (algebraMap K L c)).trans
      (smul_algebraMap g c)

private theorem tensorRepMap_tmul (D : GaloisDescentData G K M)
    (E : GaloisDescentData G K N) (g : G) (m : M.carrier) (n : N.carrier) :
    D.tensorRepMap E g (m ⊗ₜ[L] n) = D.semilinearMap g m ⊗ₜ[L] E.semilinearMap g n :=
  (ModuleCat.restrictScalarsLinearMap_apply _ _ _ _ _).trans (TensorProduct.map_tmul _ _ _ _)

/-- The tensor product of two Galois descent data on difference modules over `L`. -/
def tensorObj (D : GaloisDescentData G K M) (E : GaloisDescentData G K N) :
    GaloisDescentData G K (M ⊗ N) where
  representation :=
    { toFun := D.tensorRepMap E
      map_one' := LinearMap.ext fun (x : M.carrier ⊗[L] N.carrier) ↦ by
        -- The unit endomorphism over the base ring acts by the identity on the tensor carrier.
        change D.tensorRepMap E 1 x = x
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          simp only [tensorRepMap_tmul, semilinearMap_one]
          rfl
        | add x y hx hy =>
          erw [map_add (D.tensorRepMap E 1)]
          exact congrArg₂ (· + ·) hx hy
      map_mul' g h := LinearMap.ext fun (x : M.carrier ⊗[L] N.carrier) ↦ by
        -- Multiplication of endomorphisms over the base ring is composition on this carrier.
        change D.tensorRepMap E (g * h) x = D.tensorRepMap E g (D.tensorRepMap E h x)
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          simp only [tensorRepMap_tmul, semilinearMap_mul]
          rfl
        | add x y hx hy =>
          erw [map_add (D.tensorRepMap E (g * h)), map_add (D.tensorRepMap E h),
            map_add (D.tensorRepMap E g)]
          exact congrArg₂ (· + ·) hx hy }
  map_smul g a v := by
    -- The representation field is defined by `tensorRepMap`, which wraps `tensorSemilinear`.
    change D.tensorRepMap E g (a • v) = (g • a) • D.tensorRepMap E g v
    rw [tensorRepMap, ModuleCat.restrictScalarsLinearMap_apply,
      ModuleCat.restrictScalarsLinearMap_apply]
    exact ((D.tensorSemilinear E g).map_smulₛₗ a v).trans (by
      rw [MulSemiringAction.toRingHom_apply]
      rfl)
  commute_frobenius g (v : M.carrier ⊗[L] N.carrier) := by
    -- The representation field is the tensor action viewed as a linear map over the base ring.
    change D.tensorRepMap E g ((M ⊗ N).frobenius v) =
      (M ⊗ N).frobenius (D.tensorRepMap E g v)
    induction v using TensorProduct.inductionOn with
    | tmul m n =>
      simp only [tensor_frobenius_tmul, tensorRepMap_tmul, semilinearMap_apply]
      erw [tensor_frobenius_tmul M N (D.representation g m) (E.representation g n),
        D.commute_frobenius g m, E.commute_frobenius g n]
    | add x y hx hy =>
      erw [map_add (M ⊗ N).frobenius, map_add (D.tensorRepMap E g),
        map_add (D.tensorRepMap E g), map_add (M ⊗ N).frobenius]
      exact congrArg₂ (· + ·) hx hy

/-- On pure tensors, the tensor descent action acts factorwise. -/
@[simp]
theorem tensorObj_representation_tmul (D : GaloisDescentData G K M)
    (E : GaloisDescentData G K N) (g : G) (m : M.carrier) (n : N.carrier) :
    (D.tensorObj E).representation g (m ⊗ₜ[L] n) =
      (D.representation g m) ⊗ₜ[L] (E.representation g n) := by
  -- The representation field is defined by this base-ring linear map.
  change D.tensorRepMap E g (m ⊗ₜ[L] n) = _
  erw [D.tensorRepMap_tmul E g m n, D.semilinearMap_apply g m, E.semilinearMap_apply g n]
  rfl

/-- The tensor product of two equivariant horizontal maps is equivariant. -/
theorem IsEquivariant.tensorHom {D : GaloisDescentData G K M} {E : GaloisDescentData G K N}
    {D' : GaloisDescentData G K M'} {E' : GaloisDescentData G K N'}
    {f : M ⟶ M'} {g : N ⟶ N'} (hf : D.IsEquivariant D' f) (hg : E.IsEquivariant E' g) :
    (D.tensorObj E).IsEquivariant (D'.tensorObj E') (f ⊗ₘ g) := by
  rw [isEquivariant_iff] at hf hg ⊢
  intro γ v
  rw [tensorHom_hom_f]
  induction v using TensorProduct.inductionOn with
  | tmul m n =>
    erw [ModuleCat.MonoidalCategory.tensorHom_tmul f.hom.f g.hom.f m n,
      D'.tensorObj_representation_tmul E' γ (f.hom.f m) (g.hom.f n),
      D.tensorObj_representation_tmul E γ m n,
      ModuleCat.MonoidalCategory.tensorHom_tmul f.hom.f g.hom.f
        (D.representation γ m) (E.representation γ n)]
    exact congrArg₂ (· ⊗ₜ[L] ·) (hf γ m) (hg γ n)
  | add x y hx hy =>
    erw [map_add (f.hom.f ⊗ₘ g.hom.f).hom, map_add ((D'.tensorObj E').representation γ),
      map_add ((D.tensorObj E).representation γ), map_add (f.hom.f ⊗ₘ g.hom.f).hom]
    exact congrArg₂ (· + ·) hx hy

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
  apply ModuleCat.hom_ext
  refine LinearMap.ext_ring (R := L) ?_
  simp only [comp_hom_f, id_hom_f, extendScalarsεIso_hom_hom_f, extendScalars_map_hom_f]
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.extendScalars_ε_apply,
    ModuleCat.ExtendScalars.map_tmul, descendIso_hom_tmul,
    descendUnitIso_hom_apply_val, map_one]
  exact one_smul L (1 : L)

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

omit [Finite G] in
private def descendTensorBilin :
    (D.descend h).carrier →ₗ[K] (E.descend h).carrier →ₗ[K]
      ((D.tensorObj E).descend h).carrier :=
  @LinearMap.restrictScalarsRange₂ L K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ (ModuleCat.isScalarTower_restrictScalars_algebraMap M.carrier)
    (ModuleCat.isScalarTower_restrictScalars_algebraMap N.carrier)
    (ModuleCat.isScalarTower_restrictScalars_algebraMap (M ⊗ N).carrier)
    _ _ _ _ _ _ _
    D.representation.invariants.subtype E.representation.invariants.subtype
    (D.tensorObj E).representation.invariants.subtype Subtype.val_injective
    (TensorProduct.mk L M.carrier N.carrier :
      ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) →ₗ[L]
      ((ModuleCat.restrictScalars (algebraMap K L)).obj N.carrier) →ₗ[L]
      ((ModuleCat.restrictScalars (algebraMap K L)).obj (M ⊗ N).carrier)) fun v w ↦
    ⟨⟨(v.val : M.carrier) ⊗ₜ[L] (w.val : N.carrier), fun g ↦ by
      erw [D.tensorObj_representation_tmul E g v.val w.val,
        (D.representation.mem_invariants _).mp v.property g,
        (E.representation.mem_invariants _).mp w.property g]
      rfl⟩, rfl⟩

omit [Finite G] in
private theorem descendTensorBilin_apply_val (v : (D.descend h).carrier)
    (w : (E.descend h).carrier) :
    (D.descendTensorBilin h E v w).val = (v.val : M.carrier) ⊗ₜ[L] (w.val : N.carrier) :=
  @LinearMap.restrictScalarsRange₂_apply L K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ (ModuleCat.isScalarTower_restrictScalars_algebraMap M.carrier)
    (ModuleCat.isScalarTower_restrictScalars_algebraMap N.carrier)
    (ModuleCat.isScalarTower_restrictScalars_algebraMap (M ⊗ N).carrier)
    _ _ _ _ _ _ _
    D.representation.invariants.subtype E.representation.invariants.subtype
    (D.tensorObj E).representation.invariants.subtype Subtype.val_injective
    (TensorProduct.mk L M.carrier N.carrier :
      ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) →ₗ[L]
      ((ModuleCat.restrictScalars (algebraMap K L)).obj N.carrier) →ₗ[L]
      ((ModuleCat.restrictScalars (algebraMap K L)).obj (M ⊗ N).carrier)) _ v w

private def descendTensorCarrierHom :
    (D.descend h ⊗ E.descend h).carrier ⟶ ((D.tensorObj E).descend h).carrier :=
  ModuleCat.ofHom (TensorProduct.lift (D.descendTensorBilin h E))

private def descendTensorHom :
    (D.descend h) ⊗ (E.descend h) ⟶ (D.tensorObj E).descend h :=
  homMkOfFrobenius (D.descendTensorCarrierHom h E) fun x ↦ by
    let φ := TensorProduct.lift (D.descendTensorBilin h E)
    -- The carrier map is the linear lift of the bilinear pairing on invariant vectors.
    change φ ((D.descend h ⊗ E.descend h).frobenius x) =
      ((D.tensorObj E).descend h).frobenius (φ x)
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      apply Subtype.ext
      erw [tensor_frobenius_tmul (D.descend h) (E.descend h) v w,
        TensorProduct.lift.tmul, TensorProduct.lift.tmul, descend_frobenius_val,
        D.descendTensorBilin_apply_val h E, D.descendTensorBilin_apply_val h E,
        descend_frobenius_val, descend_frobenius_val, tensor_frobenius_tmul]
      rfl
    | add x y hx hy =>
      erw [map_add (D.descend h ⊗ E.descend h).frobenius, map_add φ, map_add φ,
        map_add ((D.tensorObj E).descend h).frobenius]
      rw [hx, hy]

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
  simp only [comp_hom_f, extendScalarsμIso_hom_hom_f, extendScalars_map_hom_f]
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.extendScalars_μ_tmul,
    ModuleCat.ExtendScalars.map_tmul, descendIso_hom_tmul, descendTensorHom_tmul_val,
    ModuleCat.MonoidalCategory.tensorHom_tmul, descendIso_hom_tmul, descendIso_hom_tmul]
  exact (TensorProduct.smul_tmul_smul a b (v.val : M.carrier) (w.val : N.carrier)).symm

private theorem extendScalars_map_descendTensorHom_comp_descendIso :
    (extendScalarsμIso (algebraMap K L) h (D.descend h) (E.descend h)).hom ≫
        (extendScalars (algebraMap K L) h).map (D.descendTensorHom h E) ≫
          ((D.tensorObj E).descendIso h).hom =
      (D.descendIso h).hom ⊗ₘ (E.descendIso h).hom := by
  apply hom_ext
  rw [tensorHom_hom_f]
  let eD : ModuleCat.of L (L ⊗[K] (D.descend h).carrier) ≅
      ((extendScalars (algebraMap K L) h).obj (D.descend h)).carrier :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := L) (D.descend h).carrier).symm ≪≫
      ((extendScalarsCompForgetIso (algebraMap K L) h).symm.app (D.descend h))
  let eE : ModuleCat.of L (L ⊗[K] (E.descend h).carrier) ≅
      ((extendScalars (algebraMap K L) h).obj (E.descend h)).carrier :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := L) (E.descend h).carrier).symm ≪≫
      ((extendScalarsCompForgetIso (algebraMap K L) h).symm.app (E.descend h))
  apply (cancel_epi (eD.hom ⊗ₘ eE.hom)).mp
  apply ModuleCat.hom_ext
  apply TensorProduct.curry_injective
  refine LinearMap.ext_one_tmul₂ fun v w ↦ ?_
  have heD : eD.hom (1 ⊗ₜ[K] v) = (1 : L) ⊗ₜ[K, algebraMap K L] v :=
    (ModuleCat.comp_apply _ _ _).trans <|
      (congrArg ((extendScalarsCompForgetIso (algebraMap K L) h).inv.app (D.descend h))
        (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (S := L) (D.descend h).carrier 1 v)).trans
        (by rw [extendScalarsCompForgetIso_inv_app]; rfl)
  have heE : eE.hom (1 ⊗ₜ[K] w) = (1 : L) ⊗ₜ[K, algebraMap K L] w :=
    (ModuleCat.comp_apply _ _ _).trans <|
      (congrArg ((extendScalarsCompForgetIso (algebraMap K L) h).inv.app (E.descend h))
        (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (S := L) (E.descend h).carrier 1 w)).trans
        (by rw [extendScalarsCompForgetIso_inv_app]; rfl)
  have h11 := D.extendScalars_map_descendTensorHom_tmul h E 1 1 v w
  simp only [TensorProduct.curry_apply]
  refine (ModuleCat.comp_apply _ _ _).trans ?_
  refine (congrArg _ (ModuleCat.MonoidalCategory.tensorHom_tmul eD.hom eE.hom _ _)).trans ?_
  rw [heD, heE]
  refine h11.trans ?_
  refine (ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _).trans ?_
  refine (congrArg₂ (· ⊗ₜ[L] ·) (congrArg _ heD.symm) (congrArg _ heE.symm)).trans ?_
  refine (ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _).symm.trans ?_
  refine (congrArg _ (ModuleCat.MonoidalCategory.tensorHom_tmul eD.hom eE.hom _ _).symm).trans ?_
  exact (ModuleCat.comp_apply _ _ _).symm

private instance isIso_descendTensorHom : IsIso (D.descendTensorHom h E) := by
  have := reflectsIsomorphisms_extendScalars_of_faithfullyFlat (algebraMap K L) h
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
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
  apply hom_ext
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro v w
  apply Subtype.ext
  simp only [comp_hom_f, tensorHom_hom_f]
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    descendTensorIso_hom_tmul_val, descendMap_val, descendMap_val, descendMap_val,
    descendTensorIso_hom_tmul_val, tensorHom_hom_f, ModuleCat.MonoidalCategory.tensorHom_tmul]
  rfl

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

/-- Descend a short complex of difference modules equipped with equivariant descent data. -/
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
    (descendShortComplex h S D₁ D₂ D₃ hf hg).f =
      eqToHom (descendShortComplex_X₁ h S D₁ D₂ D₃ hf hg) ≫ D₁.descendMap h D₂ S.f hf ≫
        eqToHom (descendShortComplex_X₂ h S D₁ D₂ D₃ hf hg).symm := by
  -- The object projections agree definitionally with the descended objects in this module.
  change D₁.descendMap h D₂ S.f hf = 𝟙 _ ≫ D₁.descendMap h D₂ S.f hf ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

/-- The second map of a descended short complex is the descent of the original second map. -/
@[simp]
theorem descendShortComplex_g (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplex h S D₁ D₂ D₃ hf hg).g =
      eqToHom (descendShortComplex_X₂ h S D₁ D₂ D₃ hf hg) ≫ D₂.descendMap h D₃ S.g hg ≫
        eqToHom (descendShortComplex_X₃ h S D₁ D₂ D₃ hf hg).symm := by
  -- The object projections agree definitionally with the descended objects in this module.
  change D₂.descendMap h D₃ S.g hg = 𝟙 _ ≫ D₂.descendMap h D₃ S.g hg ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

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
    (descendShortComplexIso h S D₁ D₂ D₃ hf hg).hom.τ₁ =
      eqToHom (congrArg (extendScalars (algebraMap K L) h).obj
        (descendShortComplex_X₁ h S D₁ D₂ D₃ hf hg)) ≫ (D₁.descendIso h).hom := by
  -- The object projection agrees definitionally with `D₁.descend h` in this module.
  change (D₁.descendIso h).hom = 𝟙 _ ≫ (D₁.descendIso h).hom
  exact (Category.id_comp _).symm

/-- The second forward component of `descendShortComplexIso` is the descent comparison on `S.X₂`. -/
@[simp]
theorem descendShortComplexIso_hom_τ₂
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplexIso h S D₁ D₂ D₃ hf hg).hom.τ₂ =
      eqToHom (congrArg (extendScalars (algebraMap K L) h).obj
        (descendShortComplex_X₂ h S D₁ D₂ D₃ hf hg)) ≫ (D₂.descendIso h).hom := by
  -- The object projection agrees definitionally with `D₂.descend h` in this module.
  change (D₂.descendIso h).hom = 𝟙 _ ≫ (D₂.descendIso h).hom
  exact (Category.id_comp _).symm

/-- The third forward component of `descendShortComplexIso` is the descent comparison on `S.X₃`. -/
@[simp]
theorem descendShortComplexIso_hom_τ₃
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplexIso h S D₁ D₂ D₃ hf hg).hom.τ₃ =
      eqToHom (congrArg (extendScalars (algebraMap K L) h).obj
        (descendShortComplex_X₃ h S D₁ D₂ D₃ hf hg)) ≫ (D₃.descendIso h).hom := by
  -- The object projection agrees definitionally with `D₃.descend h` in this module.
  change (D₃.descendIso h).hom = 𝟙 _ ≫ (D₃.descendIso h).hom
  exact (Category.id_comp _).symm

/-- The first inverse component of `descendShortComplexIso` is the inverse descent comparison on
`S.X₁`. -/
@[simp]
theorem descendShortComplexIso_inv_τ₁
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplexIso h S D₁ D₂ D₃ hf hg).inv.τ₁ =
      (D₁.descendIso h).inv ≫ eqToHom (congrArg (extendScalars (algebraMap K L) h).obj
        (descendShortComplex_X₁ h S D₁ D₂ D₃ hf hg)).symm := by
  -- The object projection agrees definitionally with `D₁.descend h` in this module.
  change (D₁.descendIso h).inv = (D₁.descendIso h).inv ≫ 𝟙 _
  exact (Category.comp_id _).symm

/-- The second inverse component of `descendShortComplexIso` is the inverse descent comparison on
`S.X₂`. -/
@[simp]
theorem descendShortComplexIso_inv_τ₂
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplexIso h S D₁ D₂ D₃ hf hg).inv.τ₂ =
      (D₂.descendIso h).inv ≫ eqToHom (congrArg (extendScalars (algebraMap K L) h).obj
        (descendShortComplex_X₂ h S D₁ D₂ D₃ hf hg)).symm := by
  -- The object projection agrees definitionally with `D₂.descend h` in this module.
  change (D₂.descendIso h).inv = (D₂.descendIso h).inv ≫ 𝟙 _
  exact (Category.comp_id _).symm

/-- The third inverse component of `descendShortComplexIso` is the inverse descent comparison on
`S.X₃`. -/
@[simp]
theorem descendShortComplexIso_inv_τ₃
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplexIso h S D₁ D₂ D₃ hf hg).inv.τ₃ =
      (D₃.descendIso h).inv ≫ eqToHom (congrArg (extendScalars (algebraMap K L) h).obj
        (descendShortComplex_X₃ h S D₁ D₂ D₃ hf hg)).symm := by
  -- The object projection agrees definitionally with `D₃.descend h` in this module.
  change (D₃.descendIso h).inv = (D₃.descendIso h).inv ≫ 𝟙 _
  exact (Category.comp_id _).symm

/-- A descended short complex is short exact if and only if the original short complex is
short exact. -/
@[simp]
theorem descendShortComplex_shortExact_iff
    (S : ShortComplex (FrobeniusModuleCat (τ : L →+* L)))
    (D₁ : GaloisDescentData G K S.X₁) (D₂ : GaloisDescentData G K S.X₂)
    (D₃ : GaloisDescentData G K S.X₃) (hf : D₁.IsEquivariant D₂ S.f)
    (hg : D₂.IsEquivariant D₃ S.g) :
    (descendShortComplex h S D₁ D₂ D₃ hf hg).ShortExact ↔ S.ShortExact := by
  have : (ModuleCat.extendScalars.{u, u, u} (σ : K →+* K)).IsEquivalence :=
    ModuleCat.extendScalars_isEquivalence_of_ringEquiv σ
  have : (ModuleCat.extendScalars.{u, u, u} (τ : L →+* L)).IsEquivalence :=
    ModuleCat.extendScalars_isEquivalence_of_ringEquiv τ
  rw [← shortExact_map_extendScalars_iff (algebraMap K L) h
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
      (descendShortComplex h S D₁ D₂ D₃ hf hg),
    ShortComplex.shortExact_iff_of_iso (descendShortComplexIso h S D₁ D₂ D₃ hf hg)]

variable {M N : FrobeniusModuleCat (τ : L →+* L)}
  (D : GaloisDescentData G K M) (E : GaloisDescentData G K N)

private theorem extendScalars_map_descendMap (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    (extendScalars (algebraMap K L) h).map (D.descendMap h E f hf) =
      (D.descendIso h).hom ≫ f ≫ (E.descendIso h).inv := by
  rw [← D.descendIso_hom_naturality_assoc h E f hf, Iso.hom_inv_id, Category.comp_id]

/-- An equivariant horizontal map descends to an isomorphism if and only if it is an
isomorphism. -/
@[simp]
theorem descendMap_isIso_iff (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    IsIso (D.descendMap h E f hf) ↔ IsIso f := by
  have := reflectsIsomorphisms_extendScalars_of_faithfullyFlat (algebraMap K L) h
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  rw [← isIso_iff_of_reflects_iso _ (extendScalars (algebraMap K L) h),
    D.extendScalars_map_descendMap h E f hf, isIso_comp_left_iff, isIso_comp_right_iff]

/-- An equivariant horizontal map descends to a monomorphism if and only if it is a
monomorphism. -/
@[simp]
theorem descendMap_mono_iff (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    Mono (D.descendMap h E f hf) ↔ Mono f := by
  have : (ModuleCat.extendScalars.{u, u, u} (σ : K →+* K)).IsEquivalence :=
    ModuleCat.extendScalars_isEquivalence_of_ringEquiv σ
  have : (ModuleCat.extendScalars.{u, u, u} (τ : L →+* L)).IsEquivalence :=
    ModuleCat.extendScalars_isEquivalence_of_ringEquiv τ
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap K L)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_algebraMap
  have : (extendScalars (algebraMap K L) h).Faithful :=
    faithful_extendScalars_of_faithfullyFlat (algebraMap K L) h
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  rw [← (extendScalars (algebraMap K L) h).mono_map_iff_mono,
    D.extendScalars_map_descendMap h E f hf, mono_comp_iff_of_isIso, mono_comp_iff_of_mono]

/-- An equivariant horizontal map descends to an epimorphism if and only if it is an
epimorphism. -/
@[simp]
theorem descendMap_epi_iff (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    Epi (D.descendMap h E f hf) ↔ Epi f := by
  have : (extendScalars (algebraMap K L) h).Faithful :=
    faithful_extendScalars_of_faithfullyFlat (algebraMap K L) h
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  rw [← (extendScalars (algebraMap K L) h).epi_map_iff_epi,
    D.extendScalars_map_descendMap h E f hf, epi_comp_iff_of_epi, epi_comp_iff_of_isIso]

end Field

end Exact

section Twist

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}
  {M N : FrobeniusModuleCat (τ : L →+* L)} (D : GaloisDescentData G K M)
  (E : GaloisDescentData G K N)

/-- Twist a difference module with Galois descent data by a group element `g₀`: its new
semilinear operator is `D_{g₀} ∘ Φ_M`, which is semilinear over `a ↦ g₀ • τ a`. -/
@[expose]
def twistModule (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a) :
    FrobeniusModuleCat (τ' : L →+* L) :=
  haveI : RingHomCompTriple (τ : L →+* L) (MulSemiringAction.toRingHom G L g₀) (τ' : L →+* L) :=
    ⟨RingHom.ext fun a ↦ (hτ' a).symm⟩
  let ϕ : M.carrier →ₛₗ[(τ' : L →+* L)] M.carrier := (D.semilinearMap g₀).comp M.frobenius
  let hbij : Function.Bijective ϕ := (D.semilinearMap_bijective g₀).comp M.frobenius_bijective
  letI := (ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_iff τ'
    (M := M.carrier) (N := M.carrier) ϕ).mpr hbij
  ofFrobenius M.carrier ϕ

/-- The carrier of the twisted difference module is the original carrier. -/
theorem twistModule_carrier (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a) :
    (D.twistModule g₀ hτ').carrier = M.carrier :=
  (rfl)

/-- The semilinear operator of the twisted module is `v ↦ D_{g₀} (Φ_M v)`. -/
@[simp]
theorem twistModule_frobenius_apply (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (v : M.carrier) :
    (D.twistModule g₀ hτ').frobenius v = D.representation g₀ (M.frobenius v) := by
  unfold twistModule
  rw [frobenius_ofFrobenius]
  exact D.semilinearMap_apply g₀ (M.frobenius v)

/-- When `g₀` is central in `G`, the Galois descent data transfers to the twisted difference
module `D.twistModule g₀ hτ'`. -/
def twist (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g) :
    GaloisDescentData G K (D.twistModule g₀ hτ') where
  representation := D.representation
  map_smul := D.map_smul
  commute_frobenius g v := by
    let w : M.carrier := v
    erw [D.twistModule_frobenius_apply g₀ hτ' w,
      D.twistModule_frobenius_apply g₀ hτ' (D.representation g w), ← D.commute_frobenius g w]
    exact DFunLike.congr_fun ((hcomm g).map D.representation).eq.symm (M.frobenius w)

/-- The twisted Galois descent data has the same underlying representation. -/
@[simp]
theorem twist_representation (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g) :
    (D.twist g₀ hτ' hcomm).representation = D.representation :=
  (rfl)

private def twistCarrierHom (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (f : M ⟶ N) : (D.twistModule g₀ hτ').carrier ⟶ (E.twistModule g₀ hτ').carrier :=
  f.hom.f

/-- An equivariant horizontal map induces a horizontal map between twisted modules;
when `g₀` is central, `IsEquivariant.twistMap` shows it is equivariant for the twisted
descent data. -/
def twistMap (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    D.twistModule g₀ hτ' ⟶ E.twistModule g₀ hτ' :=
  homMkOfFrobenius (D.twistCarrierHom E g₀ hτ' f) fun v ↦ by
    let w : M.carrier := v
    -- The carrier map is `f.hom.f` on the original carriers, which the twist retains.
    change f.hom.f ((D.twistModule g₀ hτ').frobenius w) =
      (E.twistModule g₀ hτ').frobenius (f.hom.f w)
    erw [D.twistModule_frobenius_apply g₀ hτ' w,
      E.twistModule_frobenius_apply g₀ hτ' (f.hom.f w),
      ← (D.isEquivariant_iff E f).mp hf g₀ (M.frobenius w), map_frobenius]

/-- The twisted map acts on the underlying module by `f.hom.f`. -/
@[simp]
theorem twistMap_hom_f_apply (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (f : M ⟶ N) (hf : D.IsEquivariant E f) (v : M.carrier) :
    (D.twistMap E g₀ hτ' f hf).hom.f v = f.hom.f v := by
  rw [twistMap, homMkOfFrobenius_hom_f]
  rfl

variable {D E} in
/-- A twisted equivariant map remains equivariant for the twisted descent data. -/
theorem IsEquivariant.twistMap (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g) {f : M ⟶ N} (hf : D.IsEquivariant E f) :
    (D.twist g₀ hτ' hcomm).IsEquivariant (E.twist g₀ hτ' hcomm)
      (D.twistMap E g₀ hτ' f hf) := by
  rw [isEquivariant_iff]
  intro g v
  -- Type the vector on the original carrier so that the pointwise twist lemmas match.
  let w : M.carrier := v
  change (E.twist g₀ hτ' hcomm).representation g ((D.twistMap E g₀ hτ' f hf).hom.f w) =
    (D.twistMap E g₀ hτ' f hf).hom.f ((D.twist g₀ hτ' hcomm).representation g w)
  erw [E.twist_representation g₀ hτ' hcomm, D.twist_representation g₀ hτ' hcomm,
    D.twistMap_hom_f_apply E g₀ hτ' f hf w,
    D.twistMap_hom_f_apply E g₀ hτ' f hf (D.representation g w)]
  exact (D.isEquivariant_iff E f).mp hf g w

section Intertwine

variable [SMulCommClass G K L] {σ : K ≃+* K}

/-- Twisting `τ` by `g₀ ∈ G` preserves the intertwining identity with `σ` on `K`. -/
theorem twist_intertwines
    (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
    (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a) :
    (algebraMap K L).comp (σ : K →+* K) = (τ' : L →+* L).comp (algebraMap K L) := by
  apply RingHom.ext
  intro c
  simp only [RingHom.comp_apply]
  have hc : algebraMap K L (σ c) = τ (algebraMap K L c) := RingHom.congr_fun h c
  erw [hτ' (algebraMap K L c), ← hc]
  exact (smul_algebraMap g₀ (σ c)).symm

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
  rw [descendTwistIso, isoMkOfFrobenius_hom_hom_f]
  rfl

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
