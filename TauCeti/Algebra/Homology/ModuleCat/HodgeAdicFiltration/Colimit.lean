/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.Algebra.Homology.HomologicalComplex.SMulDifferential
public import TauCeti.Algebra.Homology.ModuleCat.HodgeAdicFiltration.Basic

import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# The colimit of the Hodge-adic filtration along multiplication

Let `C` be a `ℤ`-graded cochain complex of `R`-modules and `f ∈ R` a nonzerodivisor on its terms.
Multiplication by `f` maps step `Fⁱ C` of the Hodge-adic filtration
(`CochainComplex.hodgeAdicFiltration`) into `Fⁱ⁺¹ C`. This file computes the colimit of

`F⁰ C ⟶ F¹ C ⟶ F² C ⟶ ⋯`,

with all maps multiplication by `f`: it is the complex `C.smulDifferential f` with the terms of `C`
and the differential `f d` (`HomologicalComplex.smulDifferential`). In degree `n` the map from
`Fⁱ C` to the colimit is division by `f ^ (i - n)`, so it is an isomorphism for `i ≥ n`, and the
sequence is constant in degree `n` from step `n` on.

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

open CategoryTheory Limits HomologicalComplex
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

/-- `f ^ a • y ↦ f ^ b • y` whenever `a - b = i - n`. -/
private lemma rescale_eq {i n : ℤ} {a b : ℕ} (hab : (a : ℤ) - b = i - n)
    {x : C.hodgeAdicSubmodule f i n} {y : C.X n} (h : f ^ a • y = x.val) :
    rescale hC i n x = f ^ b • y := by
  obtain ⟨k, rfl, rfl⟩ : ∃ k, a = (i - n).toNat + k ∧ b = (n - i).toNat + k :=
    ⟨a - (i - n).toNat, by lia, by lia⟩
  have hx : (smulEquiv hC i n).symm x = f ^ k • y :=
    (LinearEquiv.symm_apply_eq _).2 (Subtype.ext (by
      simp [smulEquiv, ← h, smul_smul, pow_add, mul_comm]))
  simp [rescale, hx, pow_add, mul_smul]

/-- The components `rescale` turn the differential `d` into `f d`. -/
private lemma smul_d_rescale {i n : ℤ} {x : C.hodgeAdicSubmodule f i n}
    {x' : C.hodgeAdicSubmodule f i (n + 1)} (hx' : x'.val = C.d n (n + 1) x.val) :
    f • C.d n (n + 1) (rescale hC i n x) = rescale hC i (n + 1) x' := by
  obtain ⟨y, hy⟩ := mem_hodgeAdicSubmodule_iff.1 x.property
  rw [← hy, map_smul] at hx'
  rw [rescale_eq hC (b := (n - i).toNat) (by lia) hy, map_smul, smul_smul, ← pow_succ',
    rescale_eq hC (b := (n - i).toNat + 1) (by lia) hx'.symm]

/-- **The map from step `i` of the filtration to the colimit**, for a nonzerodivisor `f` on the
terms of `C`: the cochain map from `Fⁱ C` to `C` with the differential `f d` that sends
`f ^ max (i - n) 0 • y` to `f ^ max (n - i) 0 • y` in degree `n`
(`CochainComplex.hodgeAdicFiltrationRescale_f_apply_eq`). -/
noncomputable def hodgeAdicFiltrationRescale (i : ℤ) :
    C.hodgeAdicFiltration f i ⟶ C.smulDifferential f where
  f n := ModuleCat.ofHom (rescale hC i n)
  comm' := by
    rintro n _ rfl
    ext x
    -- The composites in `ModuleCat` are evaluated by definition: `rw` cannot do it, since the terms
    -- of the two complexes are the source and target of `rescale` only after unfolding them.
    exact (smulDifferential_d_apply f _).trans
      (smul_d_rescale hC (hodgeAdicFiltration_d_apply_val x))

private lemma hodgeAdicFiltrationRescale_f (i n : ℤ) :
    (hodgeAdicFiltrationRescale hC i).f n = ModuleCat.ofHom (rescale hC i n) :=
  rfl

/-- The map to the colimit sends `f ^ a • y` to `f ^ b • y` whenever `a - b = i - n`, for instance
`f ^ max (i - n) 0 • y` to `f ^ max (n - i) 0 • y`. -/
lemma hodgeAdicFiltrationRescale_f_apply_eq {i n : ℤ} {a b : ℕ} (hab : (a : ℤ) - b = i - n)
    {x : C.hodgeAdicSubmodule f i n} {y : C.X n} (h : f ^ a • y = x.val) :
    (hodgeAdicFiltrationRescale hC i).f n x = f ^ b • y := by
  rw [hodgeAdicFiltrationRescale_f]
  exact rescale_eq hC hab h

/-- The maps to the colimit are compatible with the inclusions of the steps up to a power of `f`. -/
@[reassoc]
lemma hodgeAdicFiltrationLE_comp_hodgeAdicFiltrationRescale {i j : ℤ} (h : j ≤ i) :
    C.hodgeAdicFiltrationLE f h ≫ hodgeAdicFiltrationRescale hC j =
      f ^ (i - j).toNat • hodgeAdicFiltrationRescale hC i := by
  ext n x
  obtain ⟨y, hy⟩ := mem_hodgeAdicSubmodule_iff.1 x.property
  -- The composite is evaluated by definition, for the reason given in `hodgeAdicFiltrationRescale`.
  refine (hodgeAdicFiltrationRescale_f_apply_eq hC (b := (i - j).toNat + (n - i).toNat) (by lia)
    (hy.trans (hodgeAdicFiltrationLE_f_apply_val h x).symm)).trans ?_
  rw [pow_add, mul_smul, ← hodgeAdicFiltrationRescale_f_apply_eq hC (by lia) hy]
  rw [HomologicalComplex.smul_f_apply, ModuleCat.hom_smul, LinearMap.smul_apply]
  -- The sides differ only in the spelling of the application of a morphism of `ModuleCat`.
  rfl

/-- The maps to the colimit are compatible with multiplication by `f`. -/
@[reassoc (attr := simp)]
lemma hodgeAdicFiltrationSMul_comp_hodgeAdicFiltrationRescale {i j : ℤ} (h : j = i + 1) :
    C.hodgeAdicFiltrationSMul f h.le ≫ hodgeAdicFiltrationRescale hC j =
      hodgeAdicFiltrationRescale hC i := by
  ext n x
  obtain ⟨y, hy⟩ := mem_hodgeAdicSubmodule_iff.1 x.property
  have hy' : f ^ ((i - n).toNat + 1) • y =
      Subtype.val ((C.hodgeAdicFiltrationSMul f h.le).f n x) := by
    refine Eq.trans ?_ (hodgeAdicFiltrationSMul_f_apply_val h.le x).symm
    rw [pow_succ', mul_smul, hy]
  -- The composite is evaluated by definition, for the reason given in `hodgeAdicFiltrationRescale`.
  exact (hodgeAdicFiltrationRescale_f_apply_eq hC (b := (n - i).toNat) (by lia) hy').trans
    (hodgeAdicFiltrationRescale_f_apply_eq hC (by lia) hy).symm

/-- The maps to the colimit are natural in `C`. -/
@[reassoc]
lemma hodgeAdicFiltrationMap_comp_hodgeAdicFiltrationRescale
    {D : CochainComplex (ModuleCat.{v} R) ℤ} (hD : ∀ n, IsSMulRegular (D.X n) f) (φ : C ⟶ D)
    (i : ℤ) :
    hodgeAdicFiltrationMap f φ i ≫ hodgeAdicFiltrationRescale hD i =
      hodgeAdicFiltrationRescale hC i ≫ smulDifferentialMap f φ := by
  ext n x
  obtain ⟨y, hy⟩ := mem_hodgeAdicSubmodule_iff.1 x.property
  have hy' : f ^ (i - n).toNat • φ.f n y =
      Subtype.val ((hodgeAdicFiltrationMap f φ i).f n x) := by
    refine Eq.trans ?_ (hodgeAdicFiltrationMap_f_apply_val φ x).symm
    rw [← hy, map_smul]
  -- The two composites are evaluated by definition, for the reason given in
  -- `hodgeAdicFiltrationRescale`.
  refine (hodgeAdicFiltrationRescale_f_apply_eq hD (b := (n - i).toNat) (by lia) hy').trans ?_
  rw [← map_smul, ← hodgeAdicFiltrationRescale_f_apply_eq hC (by lia) hy]
  exact (ConcreteCategory.congr_hom (smulDifferentialMap_f f φ n) _).symm

/-- In the degrees `n ≤ i`, the map from `Fⁱ C` to the colimit is an isomorphism. -/
lemma isIso_hodgeAdicFiltrationRescale_f {i n : ℤ} (h : n ≤ i) :
    IsIso ((hodgeAdicFiltrationRescale hC i).f n) := by
  rw [hodgeAdicFiltrationRescale_f, rescale, Int.toNat_of_nonpos (by lia : n - i ≤ 0), pow_zero,
    one_smul]
  exact (smulEquiv hC i n).symm.toModuleIso.isIso_hom

end Rescale

section Colimit

variable (C f) in
/-- The sequence `F⁰ C ⟶ F¹ C ⟶ F² C ⟶ ⋯` with all maps multiplication by `f`. The body
is exposed because the lemmas on its maps, and the cocones on it, typecheck only if its objects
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
@[expose, simps pt] noncomputable def hodgeAdicFiltrationCocone :
    Cocone (C.hodgeAdicFiltrationSequence f) where
  pt := C.smulDifferential f
  ι := NatTrans.ofSequence (fun i ↦ hodgeAdicFiltrationRescale hC i) fun i ↦ by
    rw [hodgeAdicFiltrationSequence_map_homOfLE_succ]
    -- The maps of the constant functor are identities by definition.
    exact (hodgeAdicFiltrationSMul_comp_hodgeAdicFiltrationRescale hC (Nat.cast_succ i)).trans
      (Category.comp_id _).symm

@[simp]
lemma hodgeAdicFiltrationCocone_ι_app (i : ℕ) :
    (hodgeAdicFiltrationCocone hC).ι.app i = hodgeAdicFiltrationRescale hC i :=
  (rfl)

/-- **The colimit of the Hodge-adic filtration along multiplication by `f`**, for a nonzerodivisor
`f` on the terms of `C`, is `C` with its differential multiplied by `f`. -/
noncomputable def isColimitHodgeAdicFiltrationCocone :
    IsColimit (hodgeAdicFiltrationCocone hC) :=
  HomologicalComplex.isColimitOfEval _ _ fun n ↦ by
    have hiso (i : ℕ) (hi : n.toNat ≤ i) : IsIso (((HomologicalComplex.eval _ _ n).mapCocone
        (hodgeAdicFiltrationCocone hC)).ι.app i) := by
      rw [Functor.mapCocone_ι_app, hodgeAdicFiltrationCocone_ι_app]
      exact isIso_hodgeAdicFiltrationRescale_f hC (by lia)
    have hconst := Cocone.isEventuallyConstantFrom ((HomologicalComplex.eval _ _ n).mapCocone
      (hodgeAdicFiltrationCocone hC)) fun j φ ↦ hiso j (leOfHom φ)
    have := hiso _ le_rfl
    exact hconst.isColimitOfIsIso _

end Colimit

end CochainComplex
