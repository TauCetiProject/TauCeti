/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Canonical Galois descent data on scalar extensions

Given a commuting ring extension `K → L` with a `K`-linear `MulSemiringAction` of a group `G` on
`L` commuting with `τ : L ≃+* L`, this file constructs the canonical Galois descent data
`ofExtendScalars` on `(extendScalars (algebraMap K L) h).obj M` acting on the left tensor factor
by `g • (a ⊗ₜ m) = (g • a) ⊗ₜ m`. Over a Galois field extension `L / K`, descending this
data recovers `M` up to canonical horizontal isomorphism (`descendOfExtendScalarsIso`).
-/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat.GaloisDescentData

section CommRing

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]
  {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (M : FrobeniusModuleCat (σ : K →+* K))

private def extendScalarsRepEnd (g : G) :
    Module.End K ((ModuleCat.restrictScalars (algebraMap K L)).obj
      ((ModuleCat.extendScalars (algebraMap K L)).obj M.carrier)) :=
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier
  let f : (L ⊗[K] M.carrier) →ₗ[K] (L ⊗[K] M.carrier) :=
    TensorProduct.map (MulSemiringAction.toAlgHom K L g).toLinearMap LinearMap.id
  { toFun := fun v ↦ e.inv (f (e.hom v))
    map_add' := fun x y ↦ by
      have ha₁ : e.hom (x + y) = e.hom x + e.hom y := map_add e.hom.hom x y
      exact (congrArg (fun z ↦ e.inv (f z)) ha₁).trans <|
        (congrArg e.inv (f.map_add _ _)).trans (map_add e.inv.hom _ _)
    map_smul' := fun c x ↦ by
      rw [RingHom.id_apply]
      have h1 : e.hom (algebraMap K L c • x) = c • e.hom x :=
        (e.hom.hom.map_smul (algebraMap K L c) x).trans (IsScalarTower.algebraMap_smul L c _)
      have h2 (z : L ⊗[K] M.carrier) : e.inv (c • z) = algebraMap K L c • e.inv z :=
        (congrArg e.inv (IsScalarTower.algebraMap_smul L c z).symm).trans
          (e.inv.hom.map_smul (algebraMap K L c) z)
      exact (congrArg (fun z ↦ e.inv (f z)) h1).trans <|
        (congrArg e.inv (f.map_smul c _)).trans (h2 _) }

@[simp] private theorem extendScalarsRepEnd_apply (g : G)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj M.carrier) :
    extendScalarsRepEnd (L := L) G M g v =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
        (TensorProduct.map (MulSemiringAction.toAlgHom K L g).toLinearMap LinearMap.id
          ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).hom v)) :=
  (rfl)

private theorem extendScalarsRepEnd_inv_tmul (g : G) (a : L) (m : M.carrier) :
    extendScalarsRepEnd (L := L) G M g
        ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv (a ⊗ₜ[K] m)) =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv ((g • a) ⊗ₜ[K] m) := by
  rw [extendScalarsRepEnd_apply, ModuleCat.hom_inv_apply, TensorProduct.map_tmul,
    AlgHom.toLinearMap_apply,
    MulSemiringAction.toAlgHom_apply, LinearMap.id_apply]

private theorem forall_extendScalars_inv
    (P : (ModuleCat.extendScalars (algebraMap K L)).obj M.carrier → Prop)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (htmul : ∀ (a : L) (m : M.carrier),
      P ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv (a ⊗ₜ[K] m)))
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj M.carrier) : P v := by
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier
  have ht : ∀ x : L ⊗[K] M.carrier, P (e.inv x) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a m => exact htmul a m
    | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  have hback : e.inv (e.hom v) = v := ModuleCat.inv_hom_apply e v
  exact hback ▸ ht (e.hom v)

private theorem extendScalarsRepEnd_map_smul (g : G) (a : L)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj M.carrier) :
    extendScalarsRepEnd (L := L) G M g (a • v) =
      (g • a) • extendScalarsRepEnd (L := L) G M g v :=
  forall_extendScalars_inv M
    (fun w ↦ extendScalarsRepEnd (L := L) G M g (a • w) =
      (g • a) • extendScalarsRepEnd (L := L) G M g w)
    (fun x y hx hy ↦ by
      have hadd := map_add (extendScalarsRepEnd (L := L) G M g)
      have hs₁ : a • (x + y) = a • x + a • y := smul_add a x y
      exact (congrArg (extendScalarsRepEnd (L := L) G M g) hs₁).trans <|
        (hadd _ _).trans <| (congrArg₂ (· + ·) hx hy).trans <|
          (smul_add (g • a) _ _).symm.trans (congrArg ((g • a) • ·) (hadd x y).symm))
    (fun b m ↦ by
      have hsm (c d : L) :
          c • (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv (d ⊗ₜ[K] m) =
            (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
              ((c * d) ⊗ₜ[K] m) := by
        rw [← (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv.hom.map_smul,
          TensorProduct.smul_tmul', smul_eq_mul]
      change extendScalarsRepEnd (L := L) G M g
          (a • (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv (b ⊗ₜ[K] m)) =
        (g • a) • extendScalarsRepEnd (L := L) G M g
          ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv (b ⊗ₜ[K] m))
      rw [hsm a b, extendScalarsRepEnd_inv_tmul, extendScalarsRepEnd_inv_tmul]
      exact (congrArg (fun z ↦
        (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv (z ⊗ₜ[K] m))
        (smul_mul' g a b)).trans (hsm (g • a) (g • b)).symm) v

private theorem extendScalarsRepEnd_commute_frobenius
    (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) (g : G)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj M.carrier) :
    extendScalarsRepEnd (L := L) G M g
        (((extendScalars (algebraMap K L) h).obj M).frobenius v) =
      ((extendScalars (algebraMap K L) h).obj M).frobenius
        (extendScalarsRepEnd (L := L) G M g v) :=
  forall_extendScalars_inv M
    (fun w ↦ extendScalarsRepEnd (L := L) G M g
        (((extendScalars (algebraMap K L) h).obj M).frobenius w) =
      ((extendScalars (algebraMap K L) h).obj M).frobenius (extendScalarsRepEnd (L := L) G M g w))
    (fun x y hx hy ↦ by
      let F := ((extendScalars (algebraMap K L) h).obj M).frobenius
      have hF : F (x + y) = F x + F y := map_add F x y
      have hadd := map_add (extendScalarsRepEnd (L := L) G M g)
      exact (congrArg (extendScalarsRepEnd (L := L) G M g) hF).trans <|
        (hadd _ _).trans <| (congrArg₂ (· + ·) hx hy).trans <|
          (map_add F _ _).symm.trans (congrArg F (hadd x y).symm))
    (fun a m ↦ by
      have hF (c : L) : ((extendScalars (algebraMap K L) h).obj M).frobenius
          ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv (c ⊗ₜ[K] m)) =
          (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
            (τ c ⊗ₜ[K] M.frobenius m) := by
        rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul,
          ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
        exact extendScalars_frobenius_tmul (algebraMap K L) h M c m
      change extendScalarsRepEnd (L := L) G M g
          (((extendScalars (algebraMap K L) h).obj M).frobenius
            ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
              (a ⊗ₜ[K] m))) =
        ((extendScalars (algebraMap K L) h).obj M).frobenius
          (extendScalarsRepEnd (L := L) G M g
            ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv (a ⊗ₜ[K] m)))
      rw [hF, extendScalarsRepEnd_inv_tmul, extendScalarsRepEnd_inv_tmul, hF, hτ]) v

/-- The canonical Galois descent data on the scalar extension
`(extendScalars (algebraMap K L) h).obj M`, acting on the left factor by `g • (a ⊗ₜ m) =
(g • a) ⊗ₜ m`. -/
def ofExtendScalars (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) :
    GaloisDescentData G K ((extendScalars (algebraMap K L) h).obj M) where
  representation :=
    { toFun := extendScalarsRepEnd (L := L) G M
      map_one' := LinearMap.ext fun v ↦
        forall_extendScalars_inv M (fun w ↦ extendScalarsRepEnd (L := L) G M 1 w = w)
          (fun x y hx hy ↦ (map_add _ x y).trans (congrArg₂ (· + ·) hx hy))
          (fun a m ↦ (extendScalarsRepEnd_inv_tmul G M 1 a m).trans (by rw [one_smul])) v
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun v ↦
        forall_extendScalars_inv M
          (fun w ↦ extendScalarsRepEnd (L := L) G M (g₁ * g₂) w =
            extendScalarsRepEnd (L := L) G M g₁ (extendScalarsRepEnd (L := L) G M g₂ w))
          (fun x y hx hy ↦ by
            have hadd := map_add (extendScalarsRepEnd (L := L) G M (g₁ * g₂))
            have hadd₁ := map_add (extendScalarsRepEnd (L := L) G M g₁)
            have hadd₂ := map_add (extendScalarsRepEnd (L := L) G M g₂)
            exact (hadd x y).trans <| (congrArg₂ (· + ·) hx hy).trans <|
              (hadd₁ _ _).symm.trans (congrArg _ (hadd₂ x y).symm))
          (fun a m ↦ (extendScalarsRepEnd_inv_tmul G M (g₁ * g₂) a m).trans <| by
            rw [mul_smul, ← extendScalarsRepEnd_inv_tmul G M g₁,
              ← extendScalarsRepEnd_inv_tmul G M g₂]) v }
  map_smul := extendScalarsRepEnd_map_smul G M
  commute_frobenius := extendScalarsRepEnd_commute_frobenius G h M hτ

/-- On pure tensors, `ofExtendScalars` acts on the scalar factor. -/
@[simp]
theorem ofExtendScalars_representation_tmul (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a))
    (g : G) (a : L) (m : M.carrier) :
    (ofExtendScalars G h M hτ).representation g (a ⊗ₜ[K,algebraMap K L] m) =
      (g • a) ⊗ₜ[K,algebraMap K L] m := by
  have h1 : (a ⊗ₜ[K,algebraMap K L] m :
      ((ModuleCat.extendScalars (algebraMap K L)).obj M.carrier)) =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv (a ⊗ₜ[K] m) :=
    (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul M.carrier a m).symm
  have h2 : ((g • a) ⊗ₜ[K,algebraMap K L] m :
      ((ModuleCat.extendScalars (algebraMap K L)).obj M.carrier)) =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
        ((g • a) ⊗ₜ[K] m) :=
    (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul M.carrier (g • a) m).symm
  exact (congrArg ((ofExtendScalars G h M hτ).representation g) h1).trans <|
    (extendScalarsRepEnd_inv_tmul G M g a m).trans h2.symm

end CommRing

section Field

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]
  [IsGaloisGroup G K L]
  {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (M : FrobeniusModuleCat (σ : K →+* K))
  (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a))

omit [IsGaloisGroup G K L] in
private theorem baseChange_repr_ofExtendScalars {ι : Type*} (b : Module.Basis ι K M.carrier)
    (g : G) (x : L ⊗[K] M.carrier) (i : ι) :
    let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier
    (b.baseChange L).repr
        (e.hom ((ofExtendScalars G h M hτ).representation g (e.inv x))) i =
      g • ((b.baseChange L).repr x i) := by
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    dsimp only
    have hstep : (ofExtendScalars G h M hτ).representation g (e.inv (a ⊗ₜ[K] m)) =
        e.inv ((g • a) ⊗ₜ[K] m) :=
      extendScalarsRepEnd_inv_tmul G M g a m
    rw [hstep, ModuleCat.hom_inv_apply,
      Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul]
    exact (smul_comm g (b.repr m i) a).symm
  | add x y hx hy =>
    dsimp only
    have hstep : e.hom ((ofExtendScalars G h M hτ).representation g (e.inv (x + y))) =
        e.hom ((ofExtendScalars G h M hτ).representation g (e.inv x)) +
          e.hom ((ofExtendScalars G h M hτ).representation g (e.inv y)) := by
      have hi : e.inv (x + y) = e.inv x + e.inv y := e.inv.hom.map_add x y
      have hr := map_add ((ofExtendScalars G h M hτ).representation g)
      exact (congrArg (fun z ↦ e.hom ((ofExtendScalars G h M hτ).representation g z)) hi).trans <|
        (congrArg e.hom (hr _ _)).trans (e.hom.hom.map_add _ _)
    exact (congrArg (fun z ↦ (b.baseChange L).repr z i) hstep).trans <| by
      rw [map_add, add_apply, map_add, add_apply, smul_add, hx, hy]

private def toDescendOfExtendScalarsLinear :
    M.carrier →ₗ[K] ((ofExtendScalars G h M hτ).descend h).carrier where
  toFun m :=
    ⟨(ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv ((1 : L) ⊗ₜ[K] m),
      fun g ↦ (extendScalarsRepEnd_inv_tmul (L := L) G M g (1 : L) m).trans (by rw [smul_one])⟩
  map_add' m₁ m₂ := Subtype.ext (by
    let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier
    change e.inv ((1 : L) ⊗ₜ[K] (m₁ + m₂)) =
      e.inv ((1 : L) ⊗ₜ[K] m₁) + e.inv ((1 : L) ⊗ₜ[K] m₂)
    rw [TensorProduct.tmul_add, map_add])
  map_smul' c m := Subtype.ext (by
    let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier
    rw [RingHom.id_apply]
    change e.inv ((1 : L) ⊗ₜ[K] (c • m)) = algebraMap K L c • e.inv ((1 : L) ⊗ₜ[K] m)
    rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul L c, e.inv.hom.map_smul])

omit [IsGaloisGroup G K L] in
@[simp] private theorem toDescendOfExtendScalarsLinear_apply_val (m : M.carrier) :
    (toDescendOfExtendScalarsLinear G h M hτ m).val =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
        ((1 : L) ⊗ₜ[K] m) := (rfl)

omit [IsGaloisGroup G K L] in
private theorem toDescendOfExtendScalarsLinear_injective :
    Function.Injective (toDescendOfExtendScalarsLinear G h M hτ) := by
  let b := Module.Basis.ofVectorSpace K M.carrier
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier
  intro m₁ m₂ hm
  have hm' := congrArg (fun v : ((ofExtendScalars G h M hτ).descend h).carrier ↦ e.hom v.val) hm
  simp only [toDescendOfExtendScalarsLinear_apply_val] at hm'
  rw [ModuleCat.hom_inv_apply, ModuleCat.hom_inv_apply] at hm'
  apply b.repr.injective; ext i; apply (algebraMap K L).injective
  simpa only [Module.Basis.baseChange_repr_tmul, one_mul, Algebra.smul_def, mul_one] using
    congrArg (fun x ↦ (b.baseChange L).repr x i) hm'

private theorem toDescendOfExtendScalarsLinear_surjective :
    Function.Surjective (toDescendOfExtendScalarsLinear G h M hτ) := by
  classical
  let b := Module.Basis.ofVectorSpace K M.carrier
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier
  rintro ⟨x, hx⟩
  let y : L ⊗[K] M.carrier := e.hom x
  have hinv (i : _) (g : G) : g • ((b.baseChange L).repr y i) = (b.baseChange L).repr y i := by
    have h1 := baseChange_repr_ofExtendScalars G h M hτ b g y i
    dsimp only at h1
    have h2 : e.inv y = x := ModuleCat.inv_hom_apply e x
    have h3 : (ofExtendScalars G h M hτ).representation g x = x := hx g
    rw [h2, h3] at h1
    exact h1.symm
  have hmem (i : _) : (b.baseChange L).repr y i ∈ (⊥ : IntermediateField K L) := by
    rw [← IsGaloisGroup.fixedPoints_eq_bot G K L]; exact hinv i
  choose a ha using fun i ↦ IntermediateField.mem_bot.mp (hmem i)
  let m : M.carrier := ∑ i ∈ ((b.baseChange L).repr y).support, a i • b i
  refine ⟨m, Subtype.ext ?_⟩
  have hinj : Function.Injective e.hom :=
    ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).1
  apply hinj; apply (b.baseChange L).repr.injective
  change (b.baseChange L).repr (e.hom (e.inv ((1 : L) ⊗ₜ[K] m))) = (b.baseChange L).repr y
  rw [ModuleCat.hom_inv_apply,
    show m = ∑ i ∈ ((b.baseChange L).repr y).support, a i • b i from rfl,
    TensorProduct.tmul_sum, map_sum]
  ext j
  rw [sum_apply]
  have hterm (i : _) : (b.baseChange L).repr ((1 : L) ⊗ₜ[K] (a i • b i)) j =
      a i • (Finsupp.single i (1 : L) j) := by
    rw [Module.Basis.baseChange_repr_tmul, b.repr.map_smul, smul_apply, Module.Basis.repr_self]
    by_cases hij : j = i <;> simp [Algebra.smul_def, hij]
  simp_rw [hterm]
  by_cases hj : j ∈ ((b.baseChange L).repr y).support
  · rw [Finset.sum_eq_single j]
    · simp [Algebra.smul_def, ha]
    · intro i _ hij; simp [Finsupp.single_eq_of_ne hij.symm]
    · intro hc; exact (hc hj).elim
  · rw [Finsupp.notMem_support_iff.mp hj]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := fun e' ↦ hj (e' ▸ hi)
    rw [Finsupp.single_eq_of_ne hij.symm, smul_zero]

private theorem toDescendOfExtendScalarsLinear_bijective :
    Function.Bijective (toDescendOfExtendScalarsLinear G h M hτ) :=
  ⟨toDescendOfExtendScalarsLinear_injective G h M hτ,
    toDescendOfExtendScalarsLinear_surjective G h M hτ⟩

/-- Over a Galois extension `L / K`, descending the canonical Galois descent data on the
scalar extension of `M` recovers `M`. -/
def descendOfExtendScalarsIso : M ≅ (ofExtendScalars G h M hτ).descend h :=
  let f : M.carrier ⟶ ((ofExtendScalars G h M hτ).descend h).carrier :=
    ModuleCat.ofHom (toDescendOfExtendScalarsLinear G h M hτ)
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr
    (toDescendOfExtendScalarsLinear_bijective G h M hτ)
  isoMkOfFrobenius (asIso f) fun m ↦ Subtype.ext <| by
    change (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
        ((1 : L) ⊗ₜ[K] M.frobenius m) =
      (((ofExtendScalars G h M hτ).descend h).frobenius
        (toDescendOfExtendScalarsLinear G h M hτ m)).val
    rw [descend_frobenius_val]
    change (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
        ((1 : L) ⊗ₜ[K] M.frobenius m) =
      ((extendScalars (algebraMap K L) h).obj M).frobenius
        ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
          ((1 : L) ⊗ₜ[K] m))
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul,
      ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
    exact (extendScalars_frobenius_tmul (algebraMap K L) h M 1 m).trans (by rw [map_one]) |>.symm

/-- The canonical isomorphism `M ≅ (ofExtendScalars ... M).descend h` sends `m` to `1 ⊗ₜ m`. -/
@[simp]
theorem descendOfExtendScalarsIso_hom_val (m : M.carrier) :
    ((descendOfExtendScalarsIso G h M hτ).hom.hom.f m).val =
      (1 : L) ⊗ₜ[K,algebraMap K L] m := by
  have h1 : ((descendOfExtendScalarsIso G h M hτ).hom.hom.f m).val =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
        ((1 : L) ⊗ₜ[K] m) := by
    simp only [descendOfExtendScalarsIso, asIso, isoMkOfFrobenius_hom_hom_f]
    exact congrArg Subtype.val (ModuleCat.ofHom_apply (toDescendOfExtendScalarsLinear G h M hτ) m)
  rw [h1, ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]

/-- The inverse descent map recovers a vector from its scalar extension. -/
@[simp] theorem descendOfExtendScalarsIso_inv_hom_f
    (m : M.carrier) (hi) :
    (descendOfExtendScalarsIso G h M hτ).inv.hom.f
      ⟨(1 : L) ⊗ₜ[K,algebraMap K L] m, hi⟩ = m := by
  let e := descendOfExtendScalarsIso G h M hτ
  have he : (⟨(1 : L) ⊗ₜ[K,algebraMap K L] m, hi⟩ :
      ((ofExtendScalars G h M hτ).descend h).carrier) = e.hom.hom.f m :=
    Subtype.ext (descendOfExtendScalarsIso_hom_val G h M hτ m).symm
  rw [he]
  exact congrArg (fun f : M ⟶ M ↦ f.hom.f m) e.hom_inv_id

end Field

end TauCeti.FrobeniusModuleCat.GaloisDescentData
