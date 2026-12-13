/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Coherence
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Exact
public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.Basic

/-!
# Compatibility of Galois descent for difference modules

This file establishes the compatibility of finite Galois descent for difference modules
(`TauCeti.FrobeniusModuleCat.GaloisDescentData`) with the symmetric monoidal structure,
exact sequences, and root-change twists:

* **Monoidal compatibility**: `unit` and `tensorObj` equip the unit module and tensor products
  with descent data, and over a finite Galois field extension `descendUnitIso` and
  `descendTensorIso` identify the descended unit and tensor products with those of the
  descended modules, compatibly with the scalar-extension comparisons.
* **Exactness**: `descendShortComplex` descends equivariant short complexes, and over fields
  `descendShortComplex_shortExact_iff` shows that a descended sequence is short exact if and
  only if the original sequence is short exact.
* **Twists**: twisting a difference module by a central group element `g₀` (`Φ ↦ D_{g₀} ∘ Φ`)
  yields an isomorphic descended module (`descendTwistIso`).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat.GaloisDescentData

section Semilinear

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}
  {M : FrobeniusModuleCat (τ : L →+* L)} (D : GaloisDescentData G K M)

/-- The `g`-semilinear automorphism of `M` induced by Galois descent data. -/
@[expose]
def semilinearMap (g : G) :
    M.carrier →ₛₗ[MulSemiringAction.toRingHom G L g] M.carrier where
  toFun v := D.representation g v
  map_add' v w := (D.representation g).map_add v w
  map_smul' a v := D.map_smul g a v

/-- The semilinear action agrees with `D.representation` on elements. -/
@[simp]
theorem semilinearMap_apply (g : G) (v : M.carrier) :
    D.semilinearMap g v = D.representation g v :=
  (rfl)

/-- The identity element acts as the identity semilinear map. -/
theorem semilinearMap_one (v : M.carrier) : D.semilinearMap 1 v = v := by
  change D.representation 1 (v : ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier)) = v
  rw [map_one]
  rfl

/-- Semilinear maps compose according to multiplication in `G`. -/
theorem semilinearMap_mul (g h : G) (v : M.carrier) :
    D.semilinearMap (g * h) v = D.semilinearMap g (D.semilinearMap h v) := by
  change D.representation (g * h)
      (v : ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier)) =
    D.representation g (D.representation h v)
  rw [map_mul]
  rfl

/-- Each semilinear action operator is bijective, with inverse given by `g⁻¹`. -/
theorem semilinearMap_bijective (g : G) : Function.Bijective (D.semilinearMap g) :=
  ⟨fun v w hvw ↦ by
    have h' := congrArg (D.semilinearMap g⁻¹) hvw
    rwa [← semilinearMap_mul, ← semilinearMap_mul, inv_mul_cancel, semilinearMap_one,
      semilinearMap_one] at h',
   fun v ↦ ⟨D.semilinearMap g⁻¹ v, by rw [← semilinearMap_mul, mul_inv_cancel, semilinearMap_one]⟩⟩

end Semilinear

section Monoidal

section CommRing

variable (G : Type*) [Group G] {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  [MulSemiringAction G L] [SMulCommClass G K L]

private def unitRepMap (g : G) :
    ((ModuleCat.restrictScalars (algebraMap K L)).obj
        (𝟙_ (FrobeniusModuleCat (τ : L →+* L))).carrier) →ₗ[K]
      ((ModuleCat.restrictScalars (algebraMap K L)).obj
        (𝟙_ (FrobeniusModuleCat (τ : L →+* L))).carrier) where
  toFun (a : L) := g • a
  map_add' (a b : L) := smul_add g a b
  map_smul' c (a : L) := by
    -- `c • a` in `restrictScalars` is `algebraMap K L c * a`, and `G` fixes `algebraMap K L c`.
    change g • (algebraMap K L c * a) = algebraMap K L c * (g • a)
    rw [smul_mul', smul_algebraMap]

/-- The canonical Galois descent data on the unit difference module `(L, τ)` when the Galois
action commutes with `τ`. -/
def unit (K : Type u) [CommRing K] [Algebra K L] [SMulCommClass G K L] (τ : L ≃+* L)
    (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) :
    GaloisDescentData G K (𝟙_ (FrobeniusModuleCat (τ : L →+* L))) where
  representation :=
    { toFun := unitRepMap G
      map_one' := LinearMap.ext fun (x : L) ↦ one_smul G x
      map_mul' g h := LinearMap.ext fun (x : L) ↦ mul_smul g h x }
  map_smul g a (v : L) := smul_eq_mul a v ▸ smul_mul' g a v
  commute_frobenius g v :=
    let v' : L := v
    (congrArg (fun x : L ↦ g • x)
      (tensorUnit_frobenius_apply (σ := (τ : L →+* L)) v')).trans
      ((hτ g v').trans (tensorUnit_frobenius_apply (σ := (τ : L →+* L)) (g • v')).symm)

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
      ((ModuleCat.restrictScalars (algebraMap K L)).obj (M ⊗ N).carrier) where
  toFun := D.tensorSemilinear E g
  map_add' := (D.tensorSemilinear E g).map_add
  map_smul' c x :=
    ((D.tensorSemilinear E g).map_smulₛₗ (algebraMap K L c) (x : (M ⊗ N).carrier)).trans
      (congrArg (· • D.tensorSemilinear E g (x : (M ⊗ N).carrier))
        ((MulSemiringAction.toRingHom_apply G L g _).trans (smul_algebraMap g c)))

/-- The tensor product of two Galois descent data on difference modules over `L`. -/
def tensorObj (D : GaloisDescentData G K M) (E : GaloisDescentData G K N) :
    GaloisDescentData G K (M ⊗ N) where
  representation :=
    { toFun := D.tensorRepMap E
      map_one' := LinearMap.ext fun (x : M.carrier ⊗[L] N.carrier) ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          exact (TensorProduct.map_tmul (D.semilinearMap 1) (E.semilinearMap 1) m n).trans
            (congrArg₂ (· ⊗ₜ[L] ·) (D.semilinearMap_one m) (E.semilinearMap_one n))
        | add x y hx hy => exact (map_add (D.tensorRepMap E 1) x y).trans (congrArg₂ (· + ·) hx hy)
      map_mul' g h := LinearMap.ext fun (x : M.carrier ⊗[L] N.carrier) ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul m n =>
          exact (TensorProduct.map_tmul (D.semilinearMap (g * h)) (E.semilinearMap (g * h))
              m n).trans <|
            (congrArg₂ (· ⊗ₜ[L] ·) (D.semilinearMap_mul g h m)
              (E.semilinearMap_mul g h n)).trans
              ((TensorProduct.map_tmul (D.semilinearMap g) (E.semilinearMap g) _ _).symm.trans
                (congrArg (D.tensorRepMap E g)
                  (TensorProduct.map_tmul (D.semilinearMap h) (E.semilinearMap h) m n).symm))
        | add x y hx hy =>
          exact (map_add (D.tensorRepMap E (g * h)) x y).trans
            ((congrArg₂ (· + ·) hx hy).trans (map_add (D.tensorRepMap E g * D.tensorRepMap E h)
              x y).symm) }
  map_smul g a v := (D.tensorSemilinear E g).map_smulₛₗ a v
  commute_frobenius g (v : M.carrier ⊗[L] N.carrier) := by
    induction v using TensorProduct.inductionOn with
    | tmul m n =>
      refine (congrArg (D.tensorSemilinear E g) (tensor_frobenius_tmul M N m n)).trans ?_
      refine (TensorProduct.map_tmul (D.semilinearMap g) (E.semilinearMap g) _ _).trans ?_
      refine (congrArg₂ (fun (a : M.carrier) (b : N.carrier) ↦ a ⊗ₜ[L] b)
        (D.commute_frobenius g m) (E.commute_frobenius g n)).trans ?_
      exact (tensor_frobenius_tmul M N _ _).symm.trans
        (congrArg (M ⊗ N).frobenius
          (TensorProduct.map_tmul (D.semilinearMap g) (E.semilinearMap g) m n).symm)
    | add x y hx hy =>
      let f := D.tensorRepMap E g
      let x' : (M ⊗ N).carrier := x
      let y' : (M ⊗ N).carrier := y
      change f ((M ⊗ N).frobenius x') = (M ⊗ N).frobenius (f x') at hx
      change f ((M ⊗ N).frobenius y') = (M ⊗ N).frobenius (f y') at hy
      change f ((M ⊗ N).frobenius (x' + y')) = (M ⊗ N).frobenius (f (x' + y'))
      exact (congrArg f (map_add _ x' y')).trans <| (map_add f _ _).trans <|
        (congrArg₂ (· + ·) hx hy).trans <| (map_add (M ⊗ N).frobenius (f x') (f y')).symm.trans
          (congrArg (M ⊗ N).frobenius (map_add f x' y').symm)

/-- On pure tensors, the tensor descent action acts factorwise. -/
@[simp]
theorem tensorObj_representation_tmul (D : GaloisDescentData G K M)
    (E : GaloisDescentData G K N) (g : G) (m : M.carrier) (n : N.carrier) :
    (D.tensorObj E).representation g (m ⊗ₜ[L] n) =
      (D.representation g m) ⊗ₜ[L] (E.representation g n) :=
  (rfl)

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
    refine (congrArg ((D'.tensorObj E').representation γ)
      (ModuleCat.MonoidalCategory.tensorHom_tmul f.hom.f g.hom.f m n)).trans ?_
    refine (tensorObj_representation_tmul D' E' γ (f.hom.f m) (g.hom.f n)).trans ?_
    refine (congrArg₂ (· ⊗ₜ[L] ·) (hf γ m) (hg γ n)).trans ?_
    exact (ModuleCat.MonoidalCategory.tensorHom_tmul f.hom.f g.hom.f _ _).symm
  | add x y hx hy =>
    refine (congrArg ((D'.tensorObj E').representation γ)
      (map_add (f.hom.f ⊗ₘ g.hom.f).hom x y)).trans ?_
    refine (map_add ((D'.tensorObj E').representation γ) _ _).trans ?_
    exact (congrArg₂ (· + ·) hx hy).trans
      ((map_add (f.hom.f ⊗ₘ g.hom.f).hom _ _).symm.trans
        (congrArg (f.hom.f ⊗ₘ g.hom.f).hom (map_add ((D.tensorObj E).representation γ) x y).symm))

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

private theorem descendUnitLin_bijective (K : Type u) [Field K] [Algebra K L]
    [IsGaloisGroup G K L] (τ : L ≃+* L) (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) :
    Function.Bijective (descendUnitLin G K τ hτ) := by
  refine ⟨fun _ _ hc ↦ FaithfulSMul.algebraMap_injective K L (congrArg Subtype.val hc), ?_⟩
  rintro ⟨(a : L), ha⟩
  obtain ⟨c, hc⟩ := (inferInstance : IsGaloisGroup G K L).isInvariant.isInvariant a ha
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
  refine (ModuleCat.comp_apply _ _ _).trans <| (ModuleCat.comp_apply _ _ _).trans ?_
  refine (congrArg (((unit G K τ hτ).descendIso h).hom.hom.f ∘
    ((ModuleCat.extendScalars (algebraMap K L)).map (descendUnitIso G h hτ).hom.hom.f))
      (ModuleCat.extendScalars_ε_apply (algebraMap K L) (1 : L))).trans ?_
  refine (congrArg ((unit G K τ hτ).descendIso h).hom.hom.f
    (ModuleCat.ExtendScalars.map_tmul (algebraMap K L)
      (descendUnitIso G h hτ).hom.hom.f (1 : L) (1 : K))).trans ?_
  refine ((unit G K τ hτ).descendIso_hom_tmul h (1 : L) _).trans ?_
  rw [descendUnitIso_hom_apply_val, map_one]
  exact one_smul L (1 : L)

end Unit

section Tensor

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] [Finite G] [IsGaloisGroup G K L]
  {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  {M N M' N' : FrobeniusModuleCat (τ : L →+* L)}
  (D : GaloisDescentData G K M) (E : GaloisDescentData G K N)

private def descendTensorBilin :
    (D.descend h).carrier →ₗ[K] (E.descend h).carrier →ₗ[K]
      ((D.tensorObj E).descend h).carrier where
  toFun v :=
    { toFun w := ⟨(v.val : M.carrier) ⊗ₜ[L] (w.val : N.carrier), fun g ↦ by
        change (D.representation g v.val) ⊗ₜ[L] (E.representation g w.val) = v.val ⊗ₜ[L] w.val
        exact congrArg₂ (· ⊗ₜ[L] ·)
          ((D.representation.mem_invariants _).mp v.property g)
          ((E.representation.mem_invariants _).mp w.property g)⟩
      map_add' w₁ w₂ := Subtype.ext (TensorProduct.tmul_add _ _ _)
      map_smul' c w := Subtype.ext (TensorProduct.tmul_smul (algebraMap K L c) _ _) }
  map_add' v₁ v₂ := LinearMap.ext fun w ↦ Subtype.ext (TensorProduct.add_tmul _ _ _)
  map_smul' c v := LinearMap.ext fun w ↦
    Subtype.ext (TensorProduct.smul_tmul' (algebraMap K L c) _ _)

private def descendTensorCarrierHom :
    (D.descend h ⊗ E.descend h).carrier ⟶ ((D.tensorObj E).descend h).carrier :=
  ModuleCat.ofHom (TensorProduct.lift (D.descendTensorBilin h E))

private def descendTensorHom :
    (D.descend h) ⊗ (E.descend h) ⟶ (D.tensorObj E).descend h :=
  homMkOfFrobenius (D.descendTensorCarrierHom h E) fun x ↦ by
    change TensorProduct.lift (D.descendTensorBilin h E)
        ((D.descend h ⊗ E.descend h).frobenius x) =
      ((D.tensorObj E).descend h).frobenius (TensorProduct.lift (D.descendTensorBilin h E) x)
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      apply Subtype.ext
      rw [tensor_frobenius_tmul (D.descend h) (E.descend h) v w, TensorProduct.lift.tmul]
      change ((D.descend h).frobenius v).val ⊗ₜ[L] ((E.descend h).frobenius w).val =
        (((D.tensorObj E).descend h).frobenius ⟨v.val ⊗ₜ[L] w.val, _⟩).val
      refine (congrArg₂ (· ⊗ₜ[L] ·)
        (D.descend_frobenius_val h v) (E.descend_frobenius_val h w)).trans ?_
      refine (tensor_frobenius_tmul M N v.val w.val).symm.trans ?_
      exact ((D.tensorObj E).descend_frobenius_val h ⟨v.val ⊗ₜ[L] w.val, _⟩).symm
    | add x y hx hy =>
      let φ := TensorProduct.lift (D.descendTensorBilin h E)
      let x' : ((D.descend h) ⊗ (E.descend h)).carrier := x
      let y' : ((D.descend h) ⊗ (E.descend h)).carrier := y
      change φ ((D.descend h ⊗ E.descend h).frobenius x') =
        ((D.tensorObj E).descend h).frobenius (φ x') at hx
      change φ ((D.descend h ⊗ E.descend h).frobenius y') =
        ((D.tensorObj E).descend h).frobenius (φ y') at hy
      change φ ((D.descend h ⊗ E.descend h).frobenius (x' + y')) =
        ((D.tensorObj E).descend h).frobenius (φ (x' + y'))
      exact (congrArg φ (map_add _ x' y')).trans <| (map_add φ _ _).trans <|
        (congrArg₂ (· + ·) hx hy).trans <|
          (map_add ((D.tensorObj E).descend h).frobenius _ _).symm.trans
            (congrArg ((D.tensorObj E).descend h).frobenius (map_add φ x' y').symm)

omit [Finite G] in
private theorem descendTensorHom_tmul_val (v : (D.descend h).carrier)
    (w : (E.descend h).carrier) :
    ((D.descendTensorHom h E).hom.f (v ⊗ₜ[K] w)).val = v.val ⊗ₜ[L] w.val := by
  rw [descendTensorHom, homMkOfFrobenius_hom_f]
  rfl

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
  refine (ModuleCat.comp_apply _ _ _).trans <| (ModuleCat.comp_apply _ _ _).trans ?_
  refine (congrArg (((D.tensorObj E).descendIso h).hom.hom.f ∘
    ((ModuleCat.extendScalars (algebraMap K L)).map (D.descendTensorHom h E).hom.f))
      (ModuleCat.extendScalars_μ_tmul (algebraMap K L) (D.descend h).carrier
        (E.descend h).carrier a b v w)).trans ?_
  refine (congrArg ((D.tensorObj E).descendIso h).hom.hom.f
    (ModuleCat.ExtendScalars.map_tmul (algebraMap K L)
      (D.descendTensorHom h E).hom.f (a * b) (v ⊗ₜ[K] w))).trans ?_
  refine ((D.tensorObj E).descendIso_hom_tmul h (a * b) _).trans ?_
  refine (congrArg ((a * b) • ·) (D.descendTensorHom_tmul_val h E v w)).trans ?_
  refine Eq.trans ?_ (ModuleCat.MonoidalCategory.tensorHom_tmul (D.descendIso h).hom.hom.f
    (E.descendIso h).hom.hom.f (a ⊗ₜ[K, algebraMap K L] v) (b ⊗ₜ[K, algebraMap K L] w)).symm
  rw [D.descendIso_hom_tmul h a v, E.descendIso_hom_tmul h b w]
  let v0 : M.carrier := v.val
  let w0 : N.carrier := w.val
  change (a * b) • (v0 ⊗ₜ[L] w0) = (a • v0) ⊗ₜ[L] (b • w0)
  calc (a * b) • (v0 ⊗ₜ[L] w0)
      = a • (b • (v0 ⊗ₜ[L] w0)) := mul_smul a b (v0 ⊗ₜ[L] w0)
    _ = a • (v0 ⊗ₜ[L] (b • w0)) := congrArg (a • ·) (TensorProduct.tmul_smul b v0 w0).symm
    _ = (a • v0) ⊗ₜ[L] (b • w0) := (TensorProduct.smul_tmul' a v0 (b • w0)).symm

private theorem extendScalars_map_descendTensorHom_comp_descendIso :
    (extendScalarsμIso (algebraMap K L) h (D.descend h) (E.descend h)).hom ≫
        (extendScalars (algebraMap K L) h).map (D.descendTensorHom h E) ≫
          ((D.tensorObj E).descendIso h).hom =
      (D.descendIso h).hom ⊗ₘ (E.descendIso h).hom := by
  apply hom_ext
  rw [tensorHom_hom_f]
  let lhs : ((extendScalars (algebraMap K L) h).obj (D.descend h)).carrier ⊗
      ((extendScalars (algebraMap K L) h).obj (E.descend h)).carrier ⟶ (M ⊗ N).carrier :=
    ((extendScalarsμIso (algebraMap K L) h (D.descend h) (E.descend h)).hom ≫
      (extendScalars (algebraMap K L) h).map (D.descendTensorHom h E) ≫
        ((D.tensorObj E).descendIso h).hom).hom.f
  let rhs : ((extendScalars (algebraMap K L) h).obj (D.descend h)).carrier ⊗
      ((extendScalars (algebraMap K L) h).obj (E.descend h)).carrier ⟶ (M ⊗ N).carrier :=
    (D.descendIso h).hom.hom.f ⊗ₘ (E.descendIso h).hom.hom.f
  change lhs = rhs
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    induction y using TensorProduct.inductionOn with
    | tmul b w => exact D.extendScalars_map_descendTensorHom_tmul h E a b v w
    | add y₁ y₂ hy₁ hy₂ =>
      let y₁' : ((extendScalars (algebraMap K L) h).obj (E.descend h)).carrier := y₁
      let y₂' : ((extendScalars (algebraMap K L) h).obj (E.descend h)).carrier := y₂
      let x₀ : ((extendScalars (algebraMap K L) h).obj (D.descend h)).carrier :=
        (a : L) ⊗ₜ[K, algebraMap K L] v
      change lhs (x₀ ⊗ₜ[L] (y₁' + y₂')) = rhs (x₀ ⊗ₜ[L] (y₁' + y₂'))
      rw [TensorProduct.tmul_add, map_add, map_add]
      exact congrArg₂ (· + ·) hy₁ hy₂
  | add x₁ x₂ hx₁ hx₂ =>
    let x₁' : ((extendScalars (algebraMap K L) h).obj (D.descend h)).carrier := x₁
    let x₂' : ((extendScalars (algebraMap K L) h).obj (D.descend h)).carrier := x₂
    change lhs ((x₁' + x₂') ⊗ₜ[L] y) = rhs ((x₁' + x₂') ⊗ₜ[L] y)
    rw [TensorProduct.add_tmul, map_add, map_add]
    exact congrArg₂ (· + ·) hx₁ hx₂

private instance isIso_descendTensorHom : IsIso (D.descendTensorHom h E) := by
  have hcomp : IsIso ((extendScalarsμIso (algebraMap K L) h (D.descend h) (E.descend h)).hom ≫
      (extendScalars (algebraMap K L) h).map (D.descendTensorHom h E) ≫
        ((D.tensorObj E).descendIso h).hom) := by
    rw [D.extendScalars_map_descendTensorHom_comp_descendIso h E]
    infer_instance
  have h1 : IsIso ((extendScalars (algebraMap K L) h).map (D.descendTensorHom h E) ≫
      ((D.tensorObj E).descendIso h).hom) :=
    IsIso.of_isIso_comp_left
      (extendScalarsμIso (algebraMap K L) h (D.descend h) (E.descend h)).hom _
  have h2 : IsIso ((extendScalars (algebraMap K L) h).map (D.descendTensorHom h E)) :=
    IsIso.of_isIso_comp_right _ ((D.tensorObj E).descendIso h).hom
  have := extendScalars_reflectsIsomorphisms_of_faithfullyFlat (algebraMap K L) h
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  exact isIso_of_reflects_iso (D.descendTensorHom h E) (extendScalars (algebraMap K L) h)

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
  refine (congrArg (fun x ↦ ((D'.descendTensorIso h E').hom.hom.f x).val)
    (ModuleCat.MonoidalCategory.tensorHom_tmul (D.descendMap h D' f hf).hom.f
      (E.descendMap h E' g hg).hom.f v w)).trans ?_
  rw [descendTensorIso_hom_tmul_val, descendMap_val, descendMap_val]
  refine Eq.trans ?_ (congrArg Subtype.val
    (ModuleCat.comp_apply (D.descendTensorIso h E).hom.hom.f
      ((D.tensorObj E).descendMap h (D'.tensorObj E') (f ⊗ₘ g)
        (IsEquivariant.tensorHom hf hg)).hom.f (v ⊗ₜ[K] w))).symm
  rw [descendMap_val, descendTensorIso_hom_tmul_val, tensorHom_hom_f]
  exact (ModuleCat.MonoidalCategory.tensorHom_tmul f.hom.f g.hom.f v.val w.val).symm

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

/-- The zero horizontal map is equivariant for any Galois descent data. -/
@[simp]
theorem isEquivariant_zero : D.IsEquivariant E (0 : M ⟶ N) := by
  rw [isEquivariant_iff]
  intro g v
  simp only [zero_hom_f]
  exact (map_zero (E.representation g)).trans rfl

/-- Descending the zero horizontal map yields the zero map. -/
@[simp]
theorem descendMap_zero : D.descendMap h E 0 (D.isEquivariant_zero E) = 0 := by
  apply hom_ext
  apply ModuleCat.hom_ext
  ext v
  apply Subtype.ext
  rw [descendMap_val, zero_hom_f]
  rfl

/-- The inverse of an equivariant horizontal isomorphism is equivariant. -/
theorem isEquivariant_inv {f : M ⟶ N} [IsIso f] (hf : D.IsEquivariant E f) :
    E.IsEquivariant D (inv f) := by
  rw [isEquivariant_iff] at hf ⊢
  intro g v
  have : IsIso f.hom.f := Functor.map_isIso (forget _) f
  apply (ConcreteCategory.isIso_iff_bijective f.hom.f).mp inferInstance |>.injective
  have hinv (y : N.carrier) : f.hom.f ((inv f).hom.f y) = y :=
    congrArg (fun u : N ⟶ N ↦ u.hom.f y) (IsIso.inv_hom_id f)
  exact (hf g ((inv f).hom.f v)).symm.trans
    ((congrArg (E.representation g) (hinv v)).trans (hinv _).symm)

/-- Descend an equivariant horizontal isomorphism to an isomorphism of the descended modules. -/
def descendIsoOfEquiv (e : M ≅ N) (he : D.IsEquivariant E e.hom) :
    D.descend h ≅ E.descend h where
  hom := D.descendMap h E e.hom he
  inv := E.descendMap h D e.inv (by
    rw [← IsIso.inv_eq_of_hom_inv_id e.hom_inv_id]
    exact D.isEquivariant_inv E he)
  hom_inv_id := by
    rw [descendMap_comp]
    apply hom_ext; apply ModuleCat.hom_ext; ext v; apply Subtype.ext
    rw [descendMap_val, id_hom_f]
    exact congrArg (fun u : M ⟶ M ↦ u.hom.f v.val) e.hom_inv_id
  inv_hom_id := by
    rw [descendMap_comp]
    apply hom_ext; apply ModuleCat.hom_ext; ext v; apply Subtype.ext
    rw [descendMap_val, id_hom_f]
    exact congrArg (fun u : N ⟶ N ↦ u.hom.f v.val) e.inv_hom_id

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
  zero := by
    rw [descendMap_comp]
    apply hom_ext
    apply ModuleCat.hom_ext
    ext v
    apply Subtype.ext
    rw [descendMap_val, zero_hom_f]
    exact congrArg (fun u : S.X₁ ⟶ S.X₃ ↦ u.hom.f v.val) S.zero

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

/-- A descended short complex is short exact if and only if the original short complex is
short exact. -/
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
theorem descendMap_isIso_iff (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    IsIso (D.descendMap h E f hf) ↔ IsIso f := by
  have hiff : IsIso ((extendScalars (algebraMap K L) h).map (D.descendMap h E f hf)) ↔ IsIso f := by
    rw [D.extendScalars_map_descendMap h E f hf]
    refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
    have : IsIso (f ≫ (E.descendIso h).inv) :=
      IsIso.of_isIso_comp_left (D.descendIso h).hom (f ≫ (E.descendIso h).inv)
    exact IsIso.of_isIso_comp_right f (E.descendIso h).inv
  have := extendScalars_reflectsIsomorphisms_of_faithfullyFlat (algebraMap K L) h
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  exact ⟨fun _ ↦ hiff.mp inferInstance, fun hfiso ↦ by
    have : IsIso ((extendScalars (algebraMap K L) h).map (D.descendMap h E f hf)) :=
      hiff.mpr hfiso
    exact isIso_of_reflects_iso (D.descendMap h E f hf) (extendScalars (algebraMap K L) h)⟩

/-- An equivariant horizontal map descends to a monomorphism if and only if it is a
monomorphism. -/
theorem descendMap_mono_iff (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    Mono (D.descendMap h E f hf) ↔ Mono f := by
  have : (ModuleCat.extendScalars.{u, u, u} (σ : K →+* K)).IsEquivalence :=
    ModuleCat.extendScalars_isEquivalence_of_ringEquiv σ
  have : (ModuleCat.extendScalars.{u, u, u} (τ : L →+* L)).IsEquivalence :=
    ModuleCat.extendScalars_isEquivalence_of_ringEquiv τ
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap K L)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_algebraMap
  have : (extendScalars (algebraMap K L) h).Faithful :=
    extendScalars_faithful_of_faithfullyFlat (algebraMap K L) h
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hiff : Mono ((extendScalars (algebraMap K L) h).map (D.descendMap h E f hf)) ↔ Mono f := by
    rw [D.extendScalars_map_descendMap h E f hf]
    refine ⟨fun _ ↦ ?_, fun _ ↦
      have : Mono (f ≫ (E.descendIso h).inv) := mono_comp f (E.descendIso h).inv
      mono_comp (D.descendIso h).hom (f ≫ (E.descendIso h).inv)⟩
    have hmono : Mono ((D.descendIso h).inv ≫
        ((D.descendIso h).hom ≫ f ≫ (E.descendIso h).inv)) := mono_comp _ _
    rw [Iso.inv_hom_id_assoc] at hmono
    exact mono_of_mono f (E.descendIso h).inv
  exact ⟨fun _ ↦ hiff.mp (Functor.map_mono _ _),
    fun _ ↦ (extendScalars (algebraMap K L) h).mono_of_mono_map (hiff.mpr inferInstance)⟩

/-- An equivariant horizontal map descends to an epimorphism if and only if it is an
epimorphism. -/
theorem descendMap_epi_iff (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    Epi (D.descendMap h E f hf) ↔ Epi f := by
  have : (extendScalars (algebraMap K L) h).Faithful :=
    extendScalars_faithful_of_faithfullyFlat (algebraMap K L) h
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hiff : Epi ((extendScalars (algebraMap K L) h).map (D.descendMap h E f hf)) ↔ Epi f := by
    rw [D.extendScalars_map_descendMap h E f hf]
    refine ⟨fun _ ↦ ?_, fun _ ↦
      have : Epi (f ≫ (E.descendIso h).inv) := epi_comp f (E.descendIso h).inv
      epi_comp (D.descendIso h).hom (f ≫ (E.descendIso h).inv)⟩
    have : Epi (f ≫ (E.descendIso h).inv) :=
      epi_of_epi (D.descendIso h).hom (f ≫ (E.descendIso h).inv)
    rw [← Category.comp_id f, ← Iso.inv_hom_id (E.descendIso h), ← Category.assoc]
    exact epi_comp (f ≫ (E.descendIso h).inv) (E.descendIso h).hom
  exact ⟨fun _ ↦ hiff.mp (Functor.map_epi _ _),
    fun _ ↦ (extendScalars (algebraMap K L) h).epi_of_epi_map (hiff.mpr inferInstance)⟩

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
  let ϕ : M.carrier →ₛₗ[(τ' : L →+* L)] M.carrier :=
    { toFun := fun v ↦ D.representation g₀ (M.frobenius v)
      map_add' := fun v w ↦ (congrArg (D.representation g₀) (map_add M.frobenius v w)).trans
        (map_add (D.representation g₀) _ _)
      map_smul' := fun a v ↦
        (congrArg (D.representation g₀) (M.frobenius.map_smulₛₗ a v)).trans
          ((D.map_smul g₀ (τ a) (M.frobenius v)).trans
            (congrArg (· • D.representation g₀ (M.frobenius v)) (hτ' a).symm)) }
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
  rfl

/-- When `g₀` is central in `G`, the Galois descent data transfers to the twisted difference
module `D.twistModule g₀ hτ'`. -/
def twist (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g) :
    GaloisDescentData G K (D.twistModule g₀ hτ') where
  representation := D.representation
  map_smul := D.map_smul
  commute_frobenius g v := by
    refine (congrArg (D.representation g) (D.twistModule_frobenius_apply g₀ hτ' v)).trans ?_
    have hmul : D.representation g (D.representation g₀ (M.frobenius v)) =
        D.representation g₀ (D.representation g (M.frobenius v)) := by
      change (D.representation g * D.representation g₀) (M.frobenius v) =
        (D.representation g₀ * D.representation g) (M.frobenius v)
      rw [← map_mul, ← map_mul, (hcomm g).eq]
    exact hmul.trans ((congrArg (D.representation g₀) (D.commute_frobenius g v)).trans
      (D.twistModule_frobenius_apply g₀ hτ' (D.representation g v)).symm)

/-- The twisted Galois descent data has the same underlying representation. -/
@[simp]
theorem twist_representation (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g) :
    (D.twist g₀ hτ' hcomm).representation = D.representation :=
  (rfl)

private def twistCarrierHom (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (f : M ⟶ N) : (D.twistModule g₀ hτ').carrier ⟶ (E.twistModule g₀ hτ').carrier :=
  f.hom.f

/-- An equivariant horizontal map induces an equivariant horizontal map between twisted
modules. -/
def twistMap (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    D.twistModule g₀ hτ' ⟶ E.twistModule g₀ hτ' :=
  homMkOfFrobenius (D.twistCarrierHom E g₀ hτ' f) fun v ↦ by
    let v' : M.carrier := v
    change f.hom.f ((D.twistModule g₀ hτ').frobenius v') =
      (E.twistModule g₀ hτ').frobenius (f.hom.f v')
    rw [D.twistModule_frobenius_apply g₀ hτ' v', E.twistModule_frobenius_apply g₀ hτ' (f.hom.f v')]
    exact (((D.isEquivariant_iff E f).mp hf g₀ (M.frobenius v')).symm).trans
      (congrArg (fun x : N.carrier ↦ E.representation g₀ x) (map_frobenius f v'))

/-- The twisted map acts on the underlying module by `f.hom.f`. -/
@[simp]
theorem twistMap_hom_f_apply (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (f : M ⟶ N) (hf : D.IsEquivariant E f) (v : M.carrier) :
    (D.twistMap E g₀ hτ' f hf).hom.f v = f.hom.f v := by
  rw [twistMap, homMkOfFrobenius_hom_f]
  rfl

/-- A twisted equivariant map remains equivariant for the twisted descent data. -/
theorem isEquivariant_twistMap (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a)
    (hcomm : ∀ g : G, Commute g₀ g) (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    (D.twist g₀ hτ' hcomm).IsEquivariant (E.twist g₀ hτ' hcomm)
      (D.twistMap E g₀ hτ' f hf) := by
  have hf' := (D.isEquivariant_iff E f).mp hf
  rw [isEquivariant_iff]
  intro g v
  let v' : M.carrier := v
  let w' : M.carrier := D.representation g v'
  change (E.representation g) ((D.twistMap E g₀ hτ' f hf).hom.f v') =
    (D.twistMap E g₀ hτ' f hf).hom.f w'
  rw [D.twistMap_hom_f_apply E g₀ hτ' f hf v', D.twistMap_hom_f_apply E g₀ hτ' f hf w']
  exact hf' g v'

section Intertwine

variable [SMulCommClass G K L] {σ : K ≃+* K}

/-- Twisting `τ` by `g₀ ∈ G` preserves the intertwining identity with `σ` on `K`. -/
theorem twist_intertwines
    (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
    (g₀ : G) {τ' : L ≃+* L} (hτ' : ∀ a, τ' a = g₀ • τ a) :
    (algebraMap K L).comp (σ : K →+* K) = (τ' : L →+* L).comp (algebraMap K L) := by
  apply RingHom.ext
  intro c
  change algebraMap K L (σ c) = τ' (algebraMap K L c)
  have hc : algebraMap K L (σ c) = τ (algebraMap K L c) := RingHom.congr_fun h c
  rw [hτ', ← hc]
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
    (hcomm : ∀ g : G, Commute g₀ g) (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    (D.twist g₀ hτ' hcomm).descendMap (twist_intertwines h g₀ hτ') (E.twist g₀ hτ' hcomm)
        (D.twistMap E g₀ hτ' f hf) (D.isEquivariant_twistMap E g₀ hτ' hcomm f hf) ≫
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
