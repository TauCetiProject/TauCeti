/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Biproduct
public import TauCeti.CategoryTheory.Dagger.Standard
public import TauCeti.CategoryTheory.Monoidal.Rigid.Biproduct
import TauCeti.CategoryTheory.Dagger.RigidBiproduct

/-!
# Direct sums of standard solutions of the conjugate equations

Let `b` and `c` be orthogonal sums of finite families `X` and `Y` of objects of a dagger monoidal
category, and let `X i` and `Y i` be exactly paired for every `i`. The sums of the coevaluations
and of the evaluations pair `b.pt` with `c.pt`
(`CategoryTheory.Limits.Bicone.IsBilimit.exactPairing`). Each of the two closures of an endomorphism
`f` of `b.pt` with this pairing is the sum of the closures of the diagonal blocks
`b.ι i ≫ f ≫ b.π i` with the given pairings: orthogonality of `c` removes the blocks off the
diagonal. Hence the direct sum pairing is standard exactly when every summand is.

## Main declarations

* `CategoryTheory.Limits.Bicone.IsBilimit.coevaluation_whiskerRight_dagger_exactPairing` and
  `CategoryTheory.Limits.Bicone.IsBilimit.dagger_evaluation_whiskerLeft_exactPairing`: the two
  closures of an endomorphism of an orthogonal sum are the sums of the closures of its diagonal
  blocks;
* `CategoryTheory.Limits.Bicone.IsBilimit.isStandard_exactPairing_iff`: a direct sum of exact
  pairings is standard exactly when each summand is.
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti

namespace CategoryTheory.Limits.Bicone.IsBilimit

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C] [Preadditive C]
  [MonoidalPreadditive C] [DaggerPreadditive C] [DaggerMonoidalCategory C]
  {ι : Type*} {X Y : ι → C} [p : ∀ i, ExactPairing (X i) (Y i)]
  {b : Bicone X} {c : Bicone Y}

/-- Closing an endomorphism of an orthogonal sum with the coevaluation of the direct sum pairing
is the sum of the closures of its diagonal blocks. -/
theorem coevaluation_whiskerRight_dagger_exactPairing [Fintype ι] (hb : b.IsBilimit)
    (hc : c.IsBilimit) (hbo : b.IsOrthogonal) (hco : c.IsOrthogonal) (f : b.pt ⟶ b.pt) :
    letI := hb.exactPairing hc
    η_ b.pt c.pt ≫ f ▷ c.pt ≫ dagger (η_ b.pt c.pt) =
      ∑ i, η_ (X i) (Y i) ≫ (b.ι i ≫ f ≫ b.π i) ▷ Y i ≫ dagger (η_ (X i) (Y i)) := by
  classical
  have key (k l : ι) : (b.ι k ⊗ₘ c.ι k) ≫ f ▷ c.pt ≫ (b.π l ⊗ₘ c.π l) =
      (b.ι k ≫ f ≫ b.π l) ⊗ₘ (c.ι k ≫ c.π l) := by
    simp [← tensorHom_id, tensorHom_comp_tensorHom]
  simp only [hb.exactPairing_coevaluation hc, dagger_sum, dagger_comp, dagger_tensorHom,
    hbo.dagger_ι, hco.dagger_ι, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp)]
  · rw [reassoc_of% key, bicone_ι_π_self, tensorHom_id]
  · rw [reassoc_of% key, bicone_ι_π_ne c hk, MonoidalPreadditive.tensor_zero,
      Limits.zero_comp, Limits.comp_zero]

/-- Closing an endomorphism of an orthogonal sum with the evaluation of the direct sum pairing
is the sum of the closures of its diagonal blocks. -/
theorem dagger_evaluation_whiskerLeft_exactPairing [Fintype ι] (hb : b.IsBilimit)
    (hc : c.IsBilimit) (hbo : b.IsOrthogonal) (hco : c.IsOrthogonal) (f : b.pt ⟶ b.pt) :
    letI := hb.exactPairing hc
    dagger (ε_ b.pt c.pt) ≫ c.pt ◁ f ≫ ε_ b.pt c.pt =
      ∑ i, dagger (ε_ (X i) (Y i)) ≫ Y i ◁ (b.ι i ≫ f ≫ b.π i) ≫ ε_ (X i) (Y i) := by
  classical
  have key (k l : ι) : (c.ι k ⊗ₘ b.ι k) ≫ c.pt ◁ f ≫ (c.π l ⊗ₘ b.π l) =
      (c.ι k ≫ c.π l) ⊗ₘ (b.ι k ≫ f ≫ b.π l) := by
    simp [← id_tensorHom, tensorHom_comp_tensorHom]
  rw [hb.dagger_evaluation_exactPairing hc hbo hco, hb.exactPairing_evaluation hc]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp)]
  · rw [reassoc_of% key, bicone_ι_π_self, id_tensorHom]
  · rw [reassoc_of% key, bicone_ι_π_ne c hk, MonoidalPreadditive.zero_tensor,
      Limits.zero_comp, Limits.comp_zero]

/-- The pairing of orthogonal sums induced by exact pairings of the summands is standard exactly
when the pairing of each summand is. -/
theorem isStandard_exactPairing_iff [Finite ι] (hb : b.IsBilimit) (hc : c.IsBilimit)
    (hbo : b.IsOrthogonal) (hco : c.IsOrthogonal) :
    (hb.exactPairing hc).IsStandard ↔ ∀ i, (p i).IsStandard := by
  classical
  have := Fintype.ofFinite ι
  simp only [CategoryTheory.ExactPairing.isStandard_iff,
    hb.coevaluation_whiskerRight_dagger_exactPairing hc hbo hco,
    hb.dagger_evaluation_whiskerLeft_exactPairing hc hbo hco]
  refine ⟨fun h i g ↦ ?_, fun h f ↦ Finset.sum_congr rfl fun i _ ↦ h i _⟩
  -- The endomorphism `b.π i ≫ g ≫ b.ι i` has `g` as its only nonzero diagonal block.
  have hself : b.ι i ≫ (b.π i ≫ g ≫ b.ι i) ≫ b.π i = g := by simp
  have hne (j : ι) (hj : j ≠ i) : b.ι j ≫ (b.π i ≫ g ≫ b.ι i) ≫ b.π j = 0 := by
    simp [bicone_ι_π_ne_assoc b hj]
  have := h (b.π i ≫ g ≫ b.ι i)
  rwa [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hne j hj]; simp) (by simp),
    Finset.sum_eq_single i (fun j _ hj ↦ by rw [hne j hj]; simp) (by simp), hself] at this

end CategoryTheory.Limits.Bicone.IsBilimit
