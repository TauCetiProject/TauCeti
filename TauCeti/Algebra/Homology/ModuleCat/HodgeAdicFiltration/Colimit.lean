/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.Algebra.Homology.ModuleCat.HodgeAdicFiltration.Basic
public import TauCeti.Algebra.Homology.ModuleCat.SMulDifferential

import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# The colimit of the Hodge-adic filtration along multiplication

Let `C` be a `ℤ`-graded cochain complex of `R`-modules and `f ∈ R` a nonzerodivisor on its terms.
Multiplication by `f` maps step `Fⁱ C` of the Hodge-adic filtration
(`CochainComplex.hodgeAdicFiltration`) into `Fⁱ⁺¹ C`. This file computes the colimit of

`F⁰ C ⟶ F¹ C ⟶ F² C ⟶ ⋯`,

with all maps multiplication by `f`: it is the complex `CochainComplex.smulDifferential C f` with the terms of `C`
and the differential `f d`. In degree `n` the map from `Fⁱ C` to the colimit is division by
`f ^ (i - n)`, so it is an isomorphism for `i ≥ n`, and the sequence is constant in degree `n` from
step `n` on.

If `C` is the `q`-de Rham complex of a framed algebra and `f = q - 1`, the colimit is the coordinate
`q`-Hodge complex before completion.

## Main definitions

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

variable {C : CochainComplex (ModuleCat.{v} R) ℤ} {f : R} (hC : ∀ n, IsSMulRegular (C.X n) f)

section Rescale

/-- Multiplication by `f ^ max (i - n) 0`, from `Cⁿ` onto the term of `Fⁱ C`. -/
private noncomputable def smulEquiv (i n : ℤ) : C.X n ≃ₗ[R] C.hodgeAdicSubmodule f i n :=
  (Submodule.smulTopEquiv ((hC n).pow (i - n).toNat)).trans
    (LinearEquiv.ofEq _ _ (C.hodgeAdicSubmodule_def f i n).symm)

/-- The component in degree `n` of `CochainComplex.hodgeAdicFiltrationRescale`. -/
private noncomputable def rescale (i n : ℤ) : C.hodgeAdicSubmodule f i n →ₗ[R] C.X n :=
  f ^ (n - i).toNat • (smulEquiv hC i n).symm.toLinearMap

private lemma rescale_eq {i n : ℤ} {x : C.hodgeAdicSubmodule f i n} {y : C.X n}
    (h : f ^ (i - n).toNat • y = x.val) : rescale hC i n x = f ^ (n - i).toNat • y := by
  have hx : (smulEquiv hC i n).symm x = y :=
    (LinearEquiv.symm_apply_eq _).2 (Subtype.ext (by simp [smulEquiv, h]))
  simp [rescale, hx]

/-- The components `rescale` turn the differential `d` into `f d`: both sides are a power of `f`
times `d y`, where `x = f ^ max (i - n) 0 • y`. -/
private lemma smul_d_rescale {i n : ℤ} {x : C.hodgeAdicSubmodule f i n}
    {x' : C.hodgeAdicSubmodule f i (n + 1)} (hx' : x'.val = C.d n (n + 1) x.val) :
    f • C.d n (n + 1) (rescale hC i n x) = rescale hC i (n + 1) x' := by
  obtain ⟨y, hy⟩ := mem_hodgeAdicSubmodule_iff.1 x.property
  rw [← hy, map_smul] at hx'
  rw [rescale_eq hC hy, map_smul, smul_smul, ← pow_succ']
  rcases le_or_gt i n with h | h
  · rw [(by lia : (i - n).toNat = (i - (n + 1)).toNat)] at hx'
    rw [rescale_eq hC hx'.symm, (by lia : (n + 1 - i).toNat = (n - i).toNat + 1)]
  · rw [(by lia : (i - n).toNat = (i - (n + 1)).toNat + 1), pow_succ, mul_smul] at hx'
    rw [rescale_eq hC hx'.symm, smul_smul, ← pow_succ,
      (by lia : (n + 1 - i).toNat = (n - i).toNat)]

/-- **The map from step `i` of the filtration to the colimit**: the cochain map from `Fⁱ C` to `C`
with the differential `f d` that sends `f ^ max (i - n) 0 • y` to `f ^ max (n - i) 0 • y` in
degree `n` (`CochainComplex.hodgeAdicFiltrationRescale_f_apply_eq`). -/
noncomputable def hodgeAdicFiltrationRescale (i : ℤ) :
    C.hodgeAdicFiltration f i ⟶ C.smulDifferential f where
  f n := ModuleCat.ofHom (rescale hC i n)
  comm' := by
    rintro n _ rfl
    ext x
    exact (smulDifferential_d_apply f _).trans (smul_d_rescale hC (hodgeAdicFiltration_d_apply_val x))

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
  · exact ((smulDifferentialMap_f_apply f φ _).trans
      ((congrArg (φ.f n) (hodgeAdicFiltrationRescale_f_apply_eq hC hy)).trans
        (map_smul (φ.f n).hom _ y))).symm

/-- In the degrees `n ≤ i`, the map from `Fⁱ C` to the colimit is an isomorphism. -/
lemma isIso_hodgeAdicFiltrationRescale_f {i n : ℤ} (h : n ≤ i) :
    IsIso ((hodgeAdicFiltrationRescale hC i).f n) := by
  have hpow (y : C.X n) : f ^ (n - i).toNat • y = y := by
    rw [Int.toNat_of_nonpos (by lia), pow_zero, one_smul]
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x x' hx ↦ ?_, fun y ↦
    ⟨⟨_, mem_hodgeAdicSubmodule_iff.2 ⟨y, rfl⟩⟩,
      (hodgeAdicFiltrationRescale_f_apply_eq hC rfl).trans (hpow y)⟩⟩
  obtain ⟨y, hy⟩ := mem_hodgeAdicSubmodule_iff.1 x.property
  obtain ⟨y', hy'⟩ := mem_hodgeAdicSubmodule_iff.1 x'.property
  have h' := (hodgeAdicFiltrationRescale_f_apply_eq hC hy).symm.trans
    (hx.trans (hodgeAdicFiltrationRescale_f_apply_eq hC hy'))
  rw [hpow, hpow] at h'
  exact Subtype.ext (hy.symm.trans (h' ▸ hy'))

end Rescale

section Colimit

variable (C f) in
/-- The sequence `F⁰ C ⟶ F¹ C ⟶ F² C ⟶ ⋯` with all maps multiplication by `f`. The
body is exposed because the lemmas on its maps, and the cocones on it, typecheck only if its objects
reduce to the steps `Fⁱ C`. -/
@[expose] noncomputable def hodgeAdicFiltrationSequence :
    ℕ ⥤ CochainComplex (ModuleCat.{v} R) ℤ :=
  Functor.ofSequence (X := fun i : ℕ ↦ C.hodgeAdicFiltration f i)
    fun i ↦ C.hodgeAdicFiltrationSMul f (Nat.cast_succ i).le

@[simp]
lemma hodgeAdicFiltrationSequence_obj (i : ℕ) :
    (C.hodgeAdicFiltrationSequence f).obj i = C.hodgeAdicFiltration f i :=
  (rfl)

/-- The maps of the sequence are multiplication by `f`. -/
@[simp]
lemma hodgeAdicFiltrationSequence_map_homOfLE_succ (i : ℕ) :
    (C.hodgeAdicFiltrationSequence f).map (homOfLE (Nat.le_add_right i 1)) =
      C.hodgeAdicFiltrationSMul f (Nat.cast_succ i).le :=
  Functor.ofSequence_map_homOfLE_succ _ i

/-- The cocone of the maps `Fⁱ C ⟶ C.smulDifferential f`. -/
@[expose, simps] noncomputable def hodgeAdicFiltrationCocone :
    Cocone (C.hodgeAdicFiltrationSequence f) where
  pt := C.smulDifferential f
  ι := NatTrans.ofSequence (fun i ↦ hodgeAdicFiltrationRescale hC i) fun i ↦ by
    rw [hodgeAdicFiltrationSequence_map_homOfLE_succ]
    exact (hodgeAdicFiltrationSMul_comp_rescale hC (Nat.cast_succ i)).trans
      (Category.comp_id _).symm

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
