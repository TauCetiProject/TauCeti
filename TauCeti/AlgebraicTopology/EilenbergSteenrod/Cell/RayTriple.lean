/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopTriple
public import TauCeti.AlgebraicTopology.EilenbergSteenrod
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-! # The complement of a ray as an acyclic relative pair -/

@[expose] public section
noncomputable section

open CategoryTheory Limits Set

universe u

namespace TopPair.HomologyPretheory

/-- A homotopy of the identity to a constant in A preserving A contracts (X,A)
through the diagonal pair, hence the relative groups vanish in every degree. -/
theorem isZero_Hₚ_of_subset_contraction {C : Type*} [Category* C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} (HP : HomologyPretheory.{u} C c)
    [HP.HasPairSequence] [HP.IsHomotopyInvariant] (i : ι) {X : TopCat.{u}} {A : Set X}
    (a : A) (F : TopCat.Homotopy (𝟙 X) (TopCat.const (Y := X) a.val))
    (hF : ∀ t x, x ∈ A → F (t, x) ∈ A) :
    IsZero ((HP.Hₚ i).obj (ofSubset A)) := by
  let l : ofSubset A ⟶ diag.obj X := TopPair.ofHom (𝟙 X) (ofSubset A).map rfl
  let r : diag.obj X ⟶ ofSubset A :=
    TopPair.ofHom (TopCat.const (Y := X) a.val) (TopCat.const (Y := TopCat.of A) a) rfl
  have hc : Homotopy (𝟙 (ofSubset A)) (l ≫ r) := by
    have H := ofSubsetHomotopy (g₀ := 𝟙 X) (g₁ := TopCat.const (Y := X) a.val) F hF
    erw [ofSubsetMap_id] at H
    convert H using 1
    apply TopPair.hom_ext_of_fst
    ext x
    exact (ofSubsetMap_fst_apply _ _ x).symm
  have : IsIso (diag.obj X).map := inferInstanceAs (IsIso (𝟙 X))
  rw [IsZero.iff_id_eq_zero, ← (HP.Hₚ i).map_id, HP.map_eq_of_homotopy hc,
    CategoryTheory.Functor.map_comp, (HP.isZero_Hₚ_of_isIso_map i (diag.obj X)).eq_of_tgt
      ((HP.Hₚ i).map _) 0, zero_comp]

end TopPair.HomologyPretheory

namespace TauCeti.TopTriple

/-- Complement of the closed nonnegative vertical ray. -/
def rayCompl (E : Type u) [Zero E] : Set (E × ℝ) :=
  {x | x.1 = 0 ∧ 0 ≤ x.2}ᶜ

theorem rayCompl_subset (E : Type u) [Zero E] :
    rayCompl E ⊆ {(0 : E × ℝ)}ᶜ := by
  rintro _ h rfl
  exact h ⟨rfl, le_rfl⟩

/-- The ambient space, its punctured complement and the complement of the ray. -/
abbrev rayTriple (E : Type u) [TopologicalSpace E] [Zero E] :=
  ofSubset (X := TopCat.of (E × ℝ)) (rayCompl_subset E)

variable (E : Type u) [Zero E] [TopologicalSpace E] [MulActionWithZero ℝ E]
  [ContinuousSMul ℝ E]

/-- Linear contraction of the ambient product to the point directly below the origin. -/
def rayContraction :
    TopCat.Homotopy (𝟙 (TopCat.of (E × ℝ)))
      (TopCat.const (Y := TopCat.of (E × ℝ)) (0, -1)) where
  toFun p := ((1 - (p.1 : ℝ)) • p.2.1, (1 - (p.1 : ℝ)) * p.2.2 - (p.1 : ℝ))
  continuous_toFun := by fun_prop
  map_zero_left x := by
    change ((1 - (0 : ℝ)) • x.1, (1 - (0 : ℝ)) * x.2 - 0) = x
    simp
  map_one_left x := by
    change ((1 - (1 : ℝ)) • x.1, (1 - (1 : ℝ)) * x.2 - 1) = ((0, -1) : E × ℝ)
    simp

/-- The contraction avoids the deleted ray at every time. -/
theorem rayContraction_mem (t : unitInterval) (x : E × ℝ) (hx : x ∈ rayCompl E) :
    rayContraction E (t, x) ∈ rayCompl E := by
  rintro ⟨h₁, h₂⟩
  change (1 - (t : ℝ)) • x.1 = 0 at h₁
  change 0 ≤ (1 - (t : ℝ)) * x.2 - (t : ℝ) at h₂
  by_cases ht : 1 - (t : ℝ) = 0
  · rw [ht, zero_mul] at h₂
    linarith
  · have h : x.1 = 0 := by
      rw [← inv_smul_smul₀ ht x.1, h₁, smul_zero]
    have hx' : x.2 < 0 := lt_of_not_ge fun h' ↦ hx ⟨h, h'⟩
    have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    have hle := mul_nonpos_of_nonneg_of_nonpos ht hx'.le
    have ht₀ : (t : ℝ) = 0 := by linarith [t.property.1]
    rw [ht₀, sub_zero, sub_zero, one_mul] at h₂
    exact hx ⟨h, h₂⟩

/-- Homotopy invariance and exactness alone annihilate the total ray pair. -/
theorem isZero_totalPair_rayTriple {C : Type*} [Category* C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} (HP : TopPair.HomologyPretheory.{u} C c)
    [HP.HasPairSequence] [HP.IsHomotopyInvariant] (n : ι) :
    IsZero ((HP.Hₚ n).obj (totalPair.obj (rayTriple E))) := by
  refine IsZero.of_iso ?_ ((HP.Hₚ n).mapIso
    (ofSubsetTotalPairIso (X := TopCat.of (E × ℝ)) (rayCompl_subset E))).symm
  have ha : ((0, -1) : E × ℝ) ∈ rayCompl E := fun h ↦
    (not_le_of_gt (neg_lt_zero.mpr zero_lt_one)) h.2
  exact HP.isZero_Hₚ_of_subset_contraction n ⟨_, ha⟩ (rayContraction E)
    (rayContraction_mem E)

end TauCeti.TopTriple

end
end
