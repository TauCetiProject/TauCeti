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

namespace TauCeti.FrobeniusModuleCat

namespace GaloisDescentData

section CommRing

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]
  {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (M : FrobeniusModuleCat (σ : K →+* K))

open _root_.ModuleCat (extendScalarsRepEnd extendScalarsRepEnd_inv_tmul
  extendScalarsRepEnd_map_smul extendScalars_induction)

private theorem extendScalarsRepEnd_commute_frobenius
    (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) (g : G)
    (v : (ModuleCat.extendScalars (algebraMap K L)).obj M.carrier) :
    extendScalarsRepEnd (L := L) G M.carrier g
        (((extendScalars (algebraMap K L) h).obj M).frobenius v) =
      ((extendScalars (algebraMap K L) h).obj M).frobenius
        (extendScalarsRepEnd (L := L) G M.carrier g v) :=
  extendScalars_induction M.carrier
    (motive := fun w ↦ extendScalarsRepEnd (L := L) G M.carrier g
        (((extendScalars (algebraMap K L) h).obj M).frobenius w) =
      ((extendScalars (algebraMap K L) h).obj M).frobenius
        (extendScalarsRepEnd (L := L) G M.carrier g w))
    (fun x y hx hy ↦ by
      let F := ((extendScalars (algebraMap K L) h).obj M).frobenius
      have hF : F (x + y) = F x + F y := map_add F x y
      have hadd := map_add (extendScalarsRepEnd (L := L) G M.carrier g)
      exact (congrArg (extendScalarsRepEnd (L := L) G M.carrier g) hF).trans <|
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
      change extendScalarsRepEnd (L := L) G M.carrier g
          (((extendScalars (algebraMap K L) h).obj M).frobenius
            ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
              (a ⊗ₜ[K] m))) =
        ((extendScalars (algebraMap K L) h).obj M).frobenius
          (extendScalarsRepEnd (L := L) G M.carrier g
            ((ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv (a ⊗ₜ[K] m)))
      rw [hF, extendScalarsRepEnd_inv_tmul, extendScalarsRepEnd_inv_tmul, hF, hτ]) v

/-- The canonical Galois descent data on the scalar extension
`(extendScalars (algebraMap K L) h).obj M`, acting on the left factor by `g • (a ⊗ₜ m) =
(g • a) ⊗ₜ m`. -/
def ofExtendScalars (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a)) :
    GaloisDescentData G K (MulEquiv.refl G) ((extendScalars (algebraMap K L) h).obj M) where
  representation :=
    { toFun := extendScalarsRepEnd (L := L) G M.carrier
      map_one' := ModuleCat.extendScalarsRepEnd_one G M.carrier
      map_mul' := ModuleCat.extendScalarsRepEnd_mul G M.carrier }
  map_smul := extendScalarsRepEnd_map_smul G M.carrier
  representation_frobenius := extendScalarsRepEnd_commute_frobenius G h M hτ

/-- On pure tensors, `ofExtendScalars` acts on the scalar factor. -/
@[simp]
theorem ofExtendScalars_representation_tmul (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a))
    (g : G) (a : L) (m : M.carrier) :
    (ofExtendScalars G h M hτ).representation g (a ⊗ₜ[K,algebraMap K L] m) =
      (g • a) ⊗ₜ[K,algebraMap K L] m := by
  exact ModuleCat.extendScalarsRepEnd_tmul G M.carrier g a m

end CommRing

end GaloisDescentData

open GaloisDescentData
open _root_.ModuleCat (extendScalarsRepEnd_inv_tmul)

section Field

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  (G : Type*) [Group G] [MulSemiringAction G L]
  [IsGaloisGroup G K L]
  {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (M : FrobeniusModuleCat (σ : K →+* K))
  (hτ : ∀ (g : G) (a : L), g • τ a = τ (g • a))

private def toDescendOfExtendScalarsLinear :
    M.carrier →ₗ[K] ((ofExtendScalars G h M hτ).descend h).carrier where
  toFun m :=
    ⟨(ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv ((1 : L) ⊗ₜ[K] m),
      fun g ↦ (extendScalarsRepEnd_inv_tmul G M.carrier g (1 : L) m).trans (by rw [smul_one])⟩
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

@[simp] private theorem toDescendOfExtendScalarsLinear_apply_val (m : M.carrier) :
    (toDescendOfExtendScalarsLinear G h M hτ m).val =
      (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
        ((1 : L) ⊗ₜ[K] m) := (rfl)

private theorem toDescendOfExtendScalarsLinear_injective :
    Function.Injective (toDescendOfExtendScalarsLinear G h M hτ) := by
  intro x y he
  apply ModuleCat.ExtendScalars.oneTmul_injective (S := L) M.carrier
  rw [ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.oneTmul_apply]
  have heq := congrArg (fun v : ((ofExtendScalars G h M hτ).descend h).carrier ↦ v.val) he
  simp only [toDescendOfExtendScalarsLinear_apply_val] at heq
  -- Match the descent subtype with the carrier of the restricted module.
  erw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul,
    ModuleCat.extendScalarsAlgebraMapIso_inv_tmul] at heq
  exact heq

private theorem toDescendOfExtendScalarsLinear_surjective :
    Function.Surjective (toDescendOfExtendScalarsLinear G h M hτ) := by
  classical
  let b := Module.Basis.ofVectorSpace K M.carrier
  let e := ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier
  rintro ⟨x, hx⟩
  let y : L ⊗[K] M.carrier := e.hom x
  have hinv (i : _) (g : G) : g • ((b.baseChange L).repr y i) = (b.baseChange L).repr y i := by
    have h1 := ModuleCat.extendScalarsRepEnd_baseChange_repr G M.carrier b g y i
    dsimp only at h1
    have h2 : e.inv y = x := ModuleCat.inv_hom_apply e x
    have h3 : ModuleCat.extendScalarsRepEnd (L := L) G M.carrier g x = x := hx g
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
    -- Expose the underlying map of the bundled isomorphism on the descent subtype.
    change (ModuleCat.extendScalarsAlgebraMapIso (R := K) (S := L) M.carrier).inv
        ((1 : L) ⊗ₜ[K] M.frobenius m) =
      (((ofExtendScalars G h M hτ).descend h).frobenius
        (toDescendOfExtendScalarsLinear G h M hτ m)).val
    rw [descend_frobenius_val]
    -- The descent inclusion sends a fixed vector to the same underlying tensor.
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
@[simp] theorem descendOfExtendScalarsIso_inv_hom_f_one_tmul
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

end TauCeti.FrobeniusModuleCat
