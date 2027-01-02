/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.Algebra.Homology.ModuleCat.HodgeAdicFiltration.Basic

import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# The colimit of the Hodge-adic filtration along multiplication

Let `C` be a `ℤ`-graded cochain complex of `R`-modules and `f ∈ R` a nonzerodivisor on its terms.
Multiplication by `f` maps step `Fⁱ C` of the Hodge-adic filtration
(`CochainComplex.hodgeAdicFiltration`) into `Fⁱ⁺¹ C`. This file computes the colimit of

`F⁰ C ⟶ F¹ C ⟶ F² C ⟶ ⋯`,

with all maps multiplication by `f`: it is the complex `C.smulDifferential f` with the terms of `C`
and the differential `f d`. In degree `n` the map from `Fⁱ C` to the colimit is division by
`f ^ (i - n)`, so it is an isomorphism for `i ≥ n`, and the sequence is constant in degree `n` from
step `n` on.

If `C` is the `q`-de Rham complex of a framed algebra and `f = q - 1`, the colimit is the coordinate
`q`-Hodge complex before completion.

## Main definitions

* `CochainComplex.smulDifferential C f`: the terms of `C` with the differential `f d`.
* `CochainComplex.hodgeAdicFiltrationRescale`: the cochain map `Fⁱ C ⟶ C.smulDifferential f`,
  `f ^ (i - n) y ↦ y` for `n ≤ i` and `y ↦ f ^ (n - i) y` for `n ≥ i`.
* `CochainComplex.hodgeAdicFiltrationSequence`: the sequence `F⁰ C ⟶ F¹ C ⟶ ⋯`.
* `CochainComplex.hodgeAdicFiltrationCocone`: the cocone of the maps to `C.smulDifferential f`.

## Main results

* `CochainComplex.isIso_hodgeAdicFiltrationRescale_f`: `Fⁱ C ⟶ C.smulDifferential f` is an
  isomorphism in the degrees `n ≤ i`.
* `CochainComplex.isColimitHodgeAdicFiltrationCocone`: the cocone is a colimit cocone.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Paragraph 3.5 and
  Example 3.12.
-/

public section

open CategoryTheory Limits
open scoped Pointwise

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R]

section SMulDifferential

variable (C : CochainComplex (ModuleCat.{v} R) ℤ) (f : R)

/-- The cochain complex with the terms of `C` and the differential `f d`. For signs that may depend
on the degree, in any preadditive category, see `CochainComplex.scaleDifferential`. The body is
exposed so that the terms are, definitionally, those of `C`. -/
@[expose] noncomputable def smulDifferential : CochainComplex (ModuleCat.{v} R) ℤ where
  X := C.X
  d m n := f • C.d m n
  shape m n h := by rw [C.shape m n h, smul_zero]
  d_comp_d' k m n _ _ := by simp

@[simp]
lemma smulDifferential_X (n : ℤ) : (C.smulDifferential f).X n = C.X n :=
  (rfl)

variable {C} in
@[simp]
lemma smulDifferential_d_apply {m n : ℤ} (x : C.X m) :
    (C.smulDifferential f).d m n x = f • C.d m n x :=
  (rfl)

variable {C} {D E : CochainComplex (ModuleCat.{v} R) ℤ}

/-- A cochain map commutes with the differentials multiplied by `f`. -/
noncomputable def smulDifferentialMap (φ : C ⟶ D) :
    C.smulDifferential f ⟶ D.smulDifferential f where
  f n := φ.f n
  comm' m n _ := by
    ext x
    exact (congrArg (f • ·) (ConcreteCategory.congr_hom (φ.comm m n) x)).trans
      (map_smul (φ.f n).hom f _).symm

@[simp]
lemma smulDifferentialMap_f_apply (φ : C ⟶ D) {n : ℤ} (x : C.X n) :
    (smulDifferentialMap f φ).f n x = φ.f n x :=
  (rfl)

@[simp]
lemma smulDifferentialMap_id : smulDifferentialMap f (𝟙 C) = 𝟙 _ :=
  (rfl)

@[reassoc (attr := simp)]
lemma smulDifferentialMap_comp (φ : C ⟶ D) (ψ : D ⟶ E) :
    smulDifferentialMap f φ ≫ smulDifferentialMap f ψ = smulDifferentialMap f (φ ≫ ψ) :=
  (rfl)

end SMulDifferential

variable {C : CochainComplex (ModuleCat.{v} R) ℤ} {f : R} (hC : ∀ n, IsSMulRegular (C.X n) f)

section Rescale

/-- The component in degree `n` of `CochainComplex.hodgeAdicFiltrationRescale`. -/
private noncomputable def rescale (i n : ℤ) : C.hodgeAdicSubmodule f i n →ₗ[R] C.X n :=
  f ^ (n - i).toNat •
    (Submodule.smulTopEquiv (R := R) ((hC n).pow (i - n).toNat)).symm.toLinearMap

private lemma rescale_eq {i n : ℤ} {x : C.hodgeAdicSubmodule f i n} {y : C.X n}
    (h : f ^ (i - n).toNat • y = x.val) : rescale hC i n x = f ^ (n - i).toNat • y := by
  obtain ⟨_, hx⟩ := x
  subst h
  exact congrArg (f ^ (n - i).toNat • ·) (Submodule.smulTopEquiv_symm_apply_mk ((hC n).pow _) y)

/-- **The map from step `i` of the filtration to the colimit**: the cochain map from `Fⁱ C` to `C`
with the differential `f d` that sends `f ^ max (i - n) 0 • y` to `f ^ max (n - i) 0 • y` in
degree `n` (`CochainComplex.hodgeAdicFiltrationRescale_f_apply_eq`). -/
noncomputable def hodgeAdicFiltrationRescale (i : ℤ) :
    C.hodgeAdicFiltration f i ⟶ C.smulDifferential f where
  f n := ModuleCat.ofHom (rescale hC i n)
  comm' := by
    rintro n _ rfl
    ext x
    obtain ⟨y, hy⟩ := mem_hodgeAdicSubmodule_iff.1 x.property
    -- Both sides are a power of `f` times `d y`.
    change f • C.d n (n + 1) (rescale hC i n x) =
      rescale hC i (n + 1) ⟨C.d n (n + 1) x.val, d_mem_hodgeAdicSubmodule _ x.property⟩
    rw [rescale_eq hC hy, map_smul, smul_smul, ← pow_succ']
    rcases le_or_gt i n with h | h
    · have hdy : f ^ (i - (n + 1)).toNat • C.d n (n + 1) y = C.d n (n + 1) x.val := by
        rw [← hy, map_smul, (by lia : (i - (n + 1)).toNat = (i - n).toNat)]
      rw [rescale_eq hC hdy, (by lia : (n + 1 - i).toNat = (n - i).toNat + 1)]
    · have hdy : f ^ (i - (n + 1)).toNat • f • C.d n (n + 1) y = C.d n (n + 1) x.val := by
        rw [← hy, map_smul, smul_smul, ← pow_succ,
          (by lia : (i - (n + 1)).toNat + 1 = (i - n).toNat)]
      rw [rescale_eq hC hdy, smul_smul, ← pow_succ,
        (by lia : (n + 1 - i).toNat = (n - i).toNat)]

/-- The map to the colimit sends `f ^ max (i - n) 0 • y` to `f ^ max (n - i) 0 • y`. -/
lemma hodgeAdicFiltrationRescale_f_apply_eq {i n : ℤ} {x : C.hodgeAdicSubmodule f i n} {y : C.X n}
    (h : f ^ (i - n).toNat • y = x.val) :
    (hodgeAdicFiltrationRescale hC i).f n x = f ^ (n - i).toNat • y :=
  rescale_eq hC h

/-- The maps to the colimit are compatible with multiplication by `f`. -/
@[reassoc (attr := simp)]
lemma hodgeAdicFiltrationSMul_comp_rescale {i j : ℤ} (h : j = i + 1) :
    C.hodgeAdicFiltrationSMul f h.le ≫ hodgeAdicFiltrationRescale hC j =
      hodgeAdicFiltrationRescale hC i := by
  subst h
  ext n x
  obtain ⟨y, hy⟩ := mem_hodgeAdicSubmodule_iff.1 x.property
  refine Eq.trans ?_ (hodgeAdicFiltrationRescale_f_apply_eq hC hy).symm
  rcases lt_or_ge i n with h | h
  · refine (hodgeAdicFiltrationRescale_f_apply_eq hC (y := f • y) ?_).trans ?_
    · refine Eq.trans ?_ (hodgeAdicFiltrationSMul_f_apply_val _ x).symm
      rw [← hy, smul_comm,
        (by lia : (i + 1 - n).toNat = (i - n).toNat)]
    · rw [smul_smul, ← pow_succ, (by lia : (n - (i + 1)).toNat + 1 = (n - i).toNat)]
  · refine (hodgeAdicFiltrationRescale_f_apply_eq hC (y := y) ?_).trans ?_
    · refine Eq.trans ?_ (hodgeAdicFiltrationSMul_f_apply_val _ x).symm
      rw [← hy, smul_smul, ← pow_succ',
        (by lia : (i + 1 - n).toNat = (i - n).toNat + 1)]
    · rw [(by lia : (n - (i + 1)).toNat = (n - i).toNat)]

/-- The maps to the colimit are natural in `C`. -/
@[reassoc]
lemma hodgeAdicFiltrationMap_comp_rescale {D : CochainComplex (ModuleCat.{v} R) ℤ}
    (hD : ∀ n, IsSMulRegular (D.X n) f) (φ : C ⟶ D) (i : ℤ) :
    hodgeAdicFiltrationMap f φ i ≫ hodgeAdicFiltrationRescale hD i =
      hodgeAdicFiltrationRescale hC i ≫ smulDifferentialMap f φ := by
  ext n x
  obtain ⟨y, hy⟩ := mem_hodgeAdicSubmodule_iff.1 x.property
  refine (hodgeAdicFiltrationRescale_f_apply_eq hD (y := φ.f n y) ?_).trans ?_
  · refine Eq.trans ?_ (hodgeAdicFiltrationMap_f_apply_val φ x).symm
    rw [← hy, map_smul]
  · exact (map_smul (φ.f n).hom _ y).symm.trans
      (congrArg (φ.f n) (hodgeAdicFiltrationRescale_f_apply_eq hC hy).symm)

/-- In the degrees `n ≤ i`, the map from `Fⁱ C` to the colimit is an isomorphism. -/
lemma isIso_hodgeAdicFiltrationRescale_f {i n : ℤ} (h : n ≤ i) :
    IsIso ((hodgeAdicFiltrationRescale hC i).f n) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2
    (?_ : Function.Bijective (rescale hC i n))
  rw [rescale, Int.toNat_of_nonpos (by lia : n - i ≤ 0), pow_zero, one_smul]
  exact (Submodule.smulTopEquiv ((hC n).pow _)).symm.bijective

end Rescale

section Colimit

variable (C f) in
/-- The sequence `F⁰ C ⟶ F¹ C ⟶ F² C ⟶ ⋯` with all maps multiplication by `f`. -/
@[expose] noncomputable def hodgeAdicFiltrationSequence :
    ℕ ⥤ CochainComplex (ModuleCat.{v} R) ℤ :=
  Functor.ofSequence (X := fun i : ℕ ↦ C.hodgeAdicFiltration f i)
    fun i ↦ C.hodgeAdicFiltrationSMul f (Nat.cast_succ i).le

/-- The cocone of the maps `Fⁱ C ⟶ C.smulDifferential f`. -/
@[expose, simps] noncomputable def hodgeAdicFiltrationCocone :
    Cocone (C.hodgeAdicFiltrationSequence f) where
  pt := C.smulDifferential f
  ι := NatTrans.ofSequence (fun i ↦ hodgeAdicFiltrationRescale hC i) fun i ↦ by
    simp [hodgeAdicFiltrationSequence]

/-- **The colimit of the Hodge-adic filtration along multiplication by `f`** is `C` with its
differential multiplied by `f`. -/
noncomputable def isColimitHodgeAdicFiltrationCocone :
    IsColimit (hodgeAdicFiltrationCocone hC) :=
  HomologicalComplex.isColimitOfEval _ _ fun n ↦ by
    have hiso (i : ℕ) (hi : n.toNat ≤ i) : IsIso (((HomologicalComplex.eval _ _ n).mapCocone
        (hodgeAdicFiltrationCocone hC)).ι.app i) :=
      isIso_hodgeAdicFiltrationRescale_f hC (by lia)
    have hconst : (C.hodgeAdicFiltrationSequence f ⋙
        HomologicalComplex.eval _ _ n).IsEventuallyConstantFrom n.toNat := fun j φ ↦ by
      have := hiso _ le_rfl
      have := hiso j (leOfHom φ)
      exact IsIso.of_isIso_fac_right (((HomologicalComplex.eval _ _ n).mapCocone
        (hodgeAdicFiltrationCocone hC)).w φ)
    have := hiso _ le_rfl
    exact hconst.isColimitOfIsIso _

end Colimit

end CochainComplex
