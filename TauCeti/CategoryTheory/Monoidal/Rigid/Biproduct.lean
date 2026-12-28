/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
import TauCeti.CategoryTheory.Monoidal.Category
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# Exact pairings of finite biproducts

In a monoidal preadditive category, the tensor product distributes over finite biproducts. As a
consequence, dualizable objects are closed under finite biproducts: if `Y i` is a right dual of
`X i` for every `i` in a finite index type, then `⨁ Y` is a right dual of `⨁ X`. The
coevaluation is the sum of the coevaluations of the summands and the evaluation is the sum of the
evaluations of the summands:

```
η = ∑ i, η_ (X i) (Y i) ≫ (biproduct.ι X i ⊗ₘ biproduct.ι Y i)
ε = ∑ i, (biproduct.π Y i ⊗ₘ biproduct.π X i) ≫ ε_ (X i) (Y i)
```

In a category of modules or of sheaves of modules this shows that finite free objects, which are
finite biproducts of copies of the unit, are dualizable.

In the other direction, the right dual of a binary biproduct is the biproduct of the right duals,
`(X ⊞ Y)ᘁ ≅ Xᘁ ⊞ Yᘁ`: the projections of `(X ⊞ Y)ᘁ` are the mates of the inclusions of `X ⊞ Y`,
and its inclusions are the mates of the projections. The same mates make the right dual of the
point of any finite limit bicone over `X` a biproduct of the right duals of the summands, with no
biproduct of these duals assumed to exist.

## Main declarations

* `TauCeti.ExactPairing.biproduct`: the exact pairing between `⨁ X` and `⨁ Y` induced by exact
  pairings between `X i` and `Y i`;
* `CategoryTheory.Limits.Bicone.IsBilimit.exactPairing`: the same pairing between the points of
  any limit bicones over `X` and `Y`, with
  `CategoryTheory.Limits.Bicone.IsBilimit.exactPairing_coevaluation` and
  `CategoryTheory.Limits.Bicone.IsBilimit.exactPairing_evaluation` giving the same formulas in
  terms of their inclusions and projections;
* `TauCeti.ExactPairing.biproduct_ι_tensorHom_biproduct_ι_evaluation` and
  `TauCeti.ExactPairing.coevaluation_biproduct_π_tensorHom_biproduct_π`, with their `_of_ne`
  variants: the evaluation and coevaluation are, componentwise, those of the summands on the
  diagonal and zero off it;
* `TauCeti.rightDualBiprodIso`: the right dual of a binary biproduct is the biproduct of the right
  duals;
* `CategoryTheory.Limits.Bicone.rightDual`, `CategoryTheory.Limits.Bicone.IsBilimit.rightDual`:
  the right dual of the point of a finite limit bicone is a biproduct of the right duals of the
  summands.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section BinaryBiproduct

variable [Preadditive C] [MonoidalPreadditive C] (X Y : C) [HasBinaryBiproduct X Y]
  [HasRightDual X] [HasRightDual Y] [HasRightDual (X ⊞ Y)] [HasBinaryBiproduct Xᘁ Yᘁ]

/-- The right dual of `X ⊞ Y` as a binary bicone over `Xᘁ` and `Yᘁ`: its projections are the
mates of the inclusions of `X ⊞ Y`, and its inclusions are the mates of the projections. -/
private noncomputable def rightDualBinaryBicone : BinaryBicone Xᘁ Yᘁ where
  pt := (X ⊞ Y)ᘁ
  fst := (biprod.inl : X ⟶ X ⊞ Y)ᘁ
  snd := (biprod.inr : Y ⟶ X ⊞ Y)ᘁ
  inl := (biprod.fst : X ⊞ Y ⟶ X)ᘁ
  inr := (biprod.snd : X ⊞ Y ⟶ Y)ᘁ
  inl_fst := by rw [← comp_rightAdjointMate, biprod.inl_fst, rightAdjointMate_id]
  inl_snd := by rw [← comp_rightAdjointMate, biprod.inr_fst, rightAdjointMate_zero]
  inr_fst := by rw [← comp_rightAdjointMate, biprod.inl_snd, rightAdjointMate_zero]
  inr_snd := by rw [← comp_rightAdjointMate, biprod.inr_snd, rightAdjointMate_id]

/-- The right dual of a binary biproduct is the biproduct of the right duals. The components of
the isomorphism are the mates of the inclusions of `X ⊞ Y`, and the components of its inverse
are the mates of the projections. -/
noncomputable def rightDualBiprodIso : (X ⊞ Y)ᘁ ≅ Xᘁ ⊞ Yᘁ :=
  biprod.uniqueUpToIso _ _ <| isBinaryBilimitOfTotal (rightDualBinaryBicone X Y) <| by
    -- The total identity of the bicone is the mate of the total identity of `X ⊞ Y`.
    have h := congrArg rightAdjointMate (biprod.total (X := X) (Y := Y))
    rw [rightAdjointMate_add, comp_rightAdjointMate, comp_rightAdjointMate,
      rightAdjointMate_id] at h
    exact h

/-- The first component of `rightDualBiprodIso` is the mate of the first inclusion. -/
@[reassoc (attr := simp)]
theorem rightDualBiprodIso_hom_fst :
    (rightDualBiprodIso X Y).hom ≫ biprod.fst = (biprod.inl : X ⟶ X ⊞ Y)ᘁ := by
  simp [rightDualBiprodIso, rightDualBinaryBicone]

/-- The second component of `rightDualBiprodIso` is the mate of the second inclusion. -/
@[reassoc (attr := simp)]
theorem rightDualBiprodIso_hom_snd :
    (rightDualBiprodIso X Y).hom ≫ biprod.snd = (biprod.inr : Y ⟶ X ⊞ Y)ᘁ := by
  simp [rightDualBiprodIso, rightDualBinaryBicone]

/-- The first component of the inverse of `rightDualBiprodIso` is the mate of the first
projection. -/
@[reassoc (attr := simp)]
theorem inl_rightDualBiprodIso_inv :
    biprod.inl ≫ (rightDualBiprodIso X Y).inv = (biprod.fst : X ⊞ Y ⟶ X)ᘁ := by
  simp [rightDualBiprodIso, rightDualBinaryBicone]

/-- The second component of the inverse of `rightDualBiprodIso` is the mate of the second
projection. -/
@[reassoc (attr := simp)]
theorem inr_rightDualBiprodIso_inv :
    biprod.inr ≫ (rightDualBiprodIso X Y).inv = (biprod.snd : X ⊞ Y ⟶ Y)ᘁ := by
  simp [rightDualBiprodIso, rightDualBinaryBicone]

end BinaryBiproduct

section RightDualBicone

variable [HasZeroMorphisms C] {ι : Type w} {X : ι → C}
  [∀ i, HasRightDual (X i)]

/-- The right dual of the point of a bicone over `X` as a bicone over the right duals of the
summands: its projections are the mates of the inclusions of `c`, and its inclusions are the mates
of the projections. -/
@[expose] noncomputable def _root_.CategoryTheory.Limits.Bicone.rightDual (c : Bicone X)
    [HasRightDual c.pt] : Bicone fun i ↦ (X i)ᘁ where
  pt := c.ptᘁ
  π i := (c.ι i)ᘁ
  ι i := (c.π i)ᘁ
  ι_π i j := by
    rw [← comp_rightAdjointMate]
    obtain rfl | h := eq_or_ne i j
    · simp
    · rw [bicone_ι_π_ne _ h.symm, rightAdjointMate_zero]
      simp [h]

variable (c : Bicone X) [HasRightDual c.pt]

/-- The point of `c.rightDual` is the right dual of the point of `c`. -/
@[simp] theorem _root_.CategoryTheory.Limits.Bicone.rightDual_pt : c.rightDual.pt = c.ptᘁ := (rfl)

/-- The projections of `c.rightDual` are the mates of the inclusions of `c`. -/
@[simp] theorem _root_.CategoryTheory.Limits.Bicone.rightDual_π (i : ι) :
    c.rightDual.π i = (c.ι i)ᘁ := (rfl)

/-- The inclusions of `c.rightDual` are the mates of the projections of `c`. -/
@[simp] theorem _root_.CategoryTheory.Limits.Bicone.rightDual_ι (i : ι) :
    c.rightDual.ι i = (c.π i)ᘁ := (rfl)

end RightDualBicone

section RightDualBilimit

variable [Preadditive C] [MonoidalPreadditive C] {ι : Type w} {X : ι → C}
  [∀ i, HasRightDual (X i)] {c : Bicone X} [HasRightDual c.pt]

/-- The right dual of the point of a finite limit bicone is a limit bicone over the right duals
of the summands. -/
noncomputable def _root_.CategoryTheory.Limits.Bicone.IsBilimit.rightDual [Finite ι]
    (hc : c.IsBilimit) : c.rightDual.IsBilimit :=
  let _ : Fintype ι := Fintype.ofFinite ι
  isBilimitOfTotal _ <| by
    -- Unfold `Bicone.rightDual` with `change` so the sum is re-elaborated at `c.ptᘁ`.
    -- Projection rewrites alone leave the additive instance on `c.rightDual.pt`.
    change ∑ i, (c.ι i)ᘁ ≫ (c.π i)ᘁ = 𝟙 c.ptᘁ
    rw [Finset.sum_congr rfl fun i _ ↦ comp_rightAdjointMate.symm, ← rightAdjointMate_sum,
      IsBilimit.total hc, rightAdjointMate_id]

end RightDualBilimit

variable [Preadditive C] [MonoidalPreadditive C] {ι : Type w}

section Pairing

variable [Finite ι] (X Y : ι → C) [HasBiproduct X] [HasBiproduct Y]
  [∀ i, ExactPairing (X i) (Y i)]

/-- Exact pairings are closed under finite biproducts: if `Y i` is a right dual of `X i` for each
`i`, then `⨁ Y` is a right dual of `⨁ X`, with coevaluation and evaluation the sums of those of
the summands. -/
noncomputable instance ExactPairing.biproduct : ExactPairing (⨁ X) (⨁ Y) :=
  let _ : Fintype ι := Fintype.ofFinite ι
  { coevaluation' := ∑ i, η_ (X i) (Y i) ≫ (biproduct.ι X i ⊗ₘ biproduct.ι Y i)
    evaluation' := ∑ i, (biproduct.π Y i ⊗ₘ biproduct.π X i) ≫ ε_ (X i) (Y i)
    coevaluation_evaluation' := by
      classical
      -- Expand into a double sum over the coevaluation index `k` and the evaluation index `i`;
      -- only the diagonal terms survive, and they are the zigzags of the summands.
      simp only [whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
        MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
        Quiver.Hom.whiskerLeft_tensorHom_associator_inv_tensorHom_whiskerRight_assoc]
      rw [← Category.id_comp (λ_ (⨁ Y)).inv, ← IsBilimit.total (biproduct.isBilimit Y),
        Preadditive.sum_comp, Preadditive.comp_sum]
      simp only [biproduct.bicone_π, biproduct.bicone_ι]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by
          rw [biproduct.ι_π_ne _ hk, MonoidalPreadditive.tensor_zero,
            MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero,
            Limits.comp_zero]) (by simp),
        biproduct.ι_π_self, Quiver.Hom.coevaluation_evaluation_tensorHom, Category.assoc]
    evaluation_coevaluation' := by
      classical
      -- As above, only the diagonal terms of the double sum survive.
      simp only [whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
        MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
        Quiver.Hom.tensorHom_whiskerRight_associator_hom_whiskerLeft_tensorHom_assoc]
      rw [← Category.id_comp (ρ_ (⨁ X)).inv, ← IsBilimit.total (biproduct.isBilimit X),
        Preadditive.sum_comp, Preadditive.comp_sum]
      simp only [biproduct.bicone_π, biproduct.bicone_ι]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by
          rw [biproduct.ι_π_ne _ hk, MonoidalPreadditive.zero_tensor,
            MonoidalPreadditive.tensor_zero, Limits.zero_comp, Limits.comp_zero,
            Limits.comp_zero]) (by simp),
        biproduct.ι_π_self, Quiver.Hom.evaluation_coevaluation_tensorHom, Category.assoc] }

end Pairing

section Formula

namespace ExactPairing

variable [Fintype ι] (X Y : ι → C) [HasBiproduct X] [HasBiproduct Y]
  [∀ i, ExactPairing (X i) (Y i)]

/-- The coevaluation of the biproduct pairing is the sum of the coevaluations of the summands. -/
theorem biproduct_coevaluation :
    η_ (⨁ X) (⨁ Y) = ∑ i, η_ (X i) (Y i) ≫ (biproduct.ι X i ⊗ₘ biproduct.ι Y i) :=
  Finset.sum_congr (s₁ := @Finset.univ ι (Fintype.ofFinite ι)) (Finset.ext fun _ ↦ by simp)
    fun _ _ ↦ rfl

/-- The evaluation of the biproduct pairing is the sum of the evaluations of the summands. -/
theorem biproduct_evaluation :
    ε_ (⨁ X) (⨁ Y) = ∑ i, (biproduct.π Y i ⊗ₘ biproduct.π X i) ≫ ε_ (X i) (Y i) :=
  Finset.sum_congr (s₁ := @Finset.univ ι (Fintype.ofFinite ι)) (Finset.ext fun _ ↦ by simp)
    fun _ _ ↦ rfl

end ExactPairing

end Formula

section Bicone

variable {X Y : ι → C} [∀ i, ExactPairing (X i) (Y i)] {c : Bicone X} {c' : Bicone Y}

/-- The exact pairing between the points of limit bicones over `X` and `Y` induced by exact
pairings between `X i` and `Y i`: `TauCeti.ExactPairing.biproduct`, transported to the given
limit bicones. -/
@[instance_reducible]
noncomputable def _root_.CategoryTheory.Limits.Bicone.IsBilimit.exactPairing [Finite ι]
    (hc : c.IsBilimit) (hc' : c'.IsBilimit) : ExactPairing c.pt c'.pt :=
  haveI : HasBiproduct X := .mk ⟨c, hc⟩
  haveI : HasBiproduct Y := .mk ⟨c', hc'⟩
  exactPairingCongr (biproduct.uniqueUpToIso X hc) (biproduct.uniqueUpToIso Y hc')

variable [Fintype ι]

/-- The coevaluation of the pairing of limit bicones is the sum of the coevaluations of the
summands, followed by the inclusions. -/
theorem _root_.CategoryTheory.Limits.Bicone.IsBilimit.exactPairing_coevaluation
    (hc : c.IsBilimit) (hc' : c'.IsBilimit) :
    @CategoryTheory.ExactPairing.coevaluation C _ _ _ _ (hc.exactPairing hc') =
      ∑ i, η_ (X i) (Y i) ≫ (c.ι i ⊗ₘ c'.ι i) := by
  have : HasBiproduct X := .mk ⟨c, hc⟩
  have : HasBiproduct Y := .mk ⟨c', hc'⟩
  rw [Bicone.IsBilimit.exactPairing, exactPairingCongr_coevaluation, ← tensorHom_def',
    ExactPairing.biproduct_coevaluation, Preadditive.sum_comp]
  simp only [Category.assoc, tensorHom_comp_tensorHom, biproduct.uniqueUpToIso_inv,
    biproduct.ι_desc]

/-- The evaluation of the pairing of limit bicones is the sum of the projections followed by the
evaluations of the summands. -/
theorem _root_.CategoryTheory.Limits.Bicone.IsBilimit.exactPairing_evaluation
    (hc : c.IsBilimit) (hc' : c'.IsBilimit) :
    @CategoryTheory.ExactPairing.evaluation C _ _ _ _ (hc.exactPairing hc') =
      ∑ i, (c'.π i ⊗ₘ c.π i) ≫ ε_ (X i) (Y i) := by
  have : HasBiproduct X := .mk ⟨c, hc⟩
  have : HasBiproduct Y := .mk ⟨c', hc'⟩
  rw [Bicone.IsBilimit.exactPairing, exactPairingCongr_evaluation, ← Category.assoc,
    ← tensorHom_def', ExactPairing.biproduct_evaluation, Preadditive.comp_sum]
  simp only [tensorHom_comp_tensorHom_assoc, biproduct.uniqueUpToIso_hom, biproduct.lift_π]

end Bicone

end TauCeti

namespace CategoryTheory.Limits.Bicone.IsBilimit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] {ι : Type w}

variable [Finite ι] {X Y : ι → C} [∀ i, ExactPairing (X i) (Y i)]
  {c : Bicone X} {c' : Bicone Y}

/-- On the summand `Y i ⊗ X i`, the pairing of limit bicones evaluates as the `i`-th summand. -/
@[reassoc (attr := simp)]
theorem ι_tensorHom_ι_exactPairing_evaluation
    (hc : c.IsBilimit) (hc' : c'.IsBilimit) (i : ι) :
    (c'.ι i ⊗ₘ c.ι i) ≫ @CategoryTheory.ExactPairing.evaluation C _ _ _ _ (hc.exactPairing hc') =
      ε_ (X i) (Y i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [hc.exactPairing_evaluation hc', Preadditive.comp_sum,
    Finset.sum_eq_single i (fun k _ hk ↦ by
      rw [← Category.assoc, tensorHom_comp_tensorHom, bicone_ι_π_ne c' hk.symm,
        MonoidalPreadditive.zero_tensor, Limits.zero_comp]) (by simp),
    ← Category.assoc, tensorHom_comp_tensorHom, bicone_ι_π_self c', bicone_ι_π_self c,
    tensorHom_id, id_whiskerRight, Category.id_comp]

/-- On the summand `Y i ⊗ X j` with `i ≠ j`, the pairing of limit bicones evaluates to zero. -/
@[reassoc (attr := simp)]
theorem ι_tensorHom_ι_exactPairing_evaluation_of_ne
    (hc : c.IsBilimit) (hc' : c'.IsBilimit) {i j : ι} (h : i ≠ j) :
    (c'.ι i ⊗ₘ c.ι j) ≫ @CategoryTheory.ExactPairing.evaluation C _ _ _ _ (hc.exactPairing hc') =
      0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [hc.exactPairing_evaluation hc', Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Category.assoc, tensorHom_comp_tensorHom]
  obtain rfl | hk := eq_or_ne i k
  · rw [bicone_ι_π_ne c h.symm, MonoidalPreadditive.tensor_zero, Limits.zero_comp]
  · rw [bicone_ι_π_ne c' hk, MonoidalPreadditive.zero_tensor, Limits.zero_comp]

/-- The coevaluation of the pairing of limit bicones projects to that of the `i`-th summand. -/
@[reassoc (attr := simp)]
theorem exactPairing_coevaluation_π_tensorHom_π
    (hc : c.IsBilimit) (hc' : c'.IsBilimit) (i : ι) :
    @CategoryTheory.ExactPairing.coevaluation C _ _ _ _ (hc.exactPairing hc') ≫ (c.π i ⊗ₘ c'.π i) =
      η_ (X i) (Y i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [hc.exactPairing_coevaluation hc', Preadditive.sum_comp,
    Finset.sum_eq_single i (fun k _ hk ↦ by
      rw [Category.assoc, tensorHom_comp_tensorHom, bicone_ι_π_ne c hk,
        MonoidalPreadditive.zero_tensor, Limits.comp_zero]) (by simp),
    Category.assoc, tensorHom_comp_tensorHom, bicone_ι_π_self c, bicone_ι_π_self c',
    tensorHom_id, id_whiskerRight, Category.comp_id]

/-- The coevaluation of the pairing of limit bicones projects to zero off the diagonal. -/
@[reassoc (attr := simp)]
theorem exactPairing_coevaluation_π_tensorHom_π_of_ne
    (hc : c.IsBilimit) (hc' : c'.IsBilimit) {i j : ι} (h : i ≠ j) :
    @CategoryTheory.ExactPairing.coevaluation C _ _ _ _ (hc.exactPairing hc') ≫ (c.π i ⊗ₘ c'.π j) =
      0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [hc.exactPairing_coevaluation hc', Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Category.assoc, tensorHom_comp_tensorHom]
  obtain rfl | hk := eq_or_ne k i
  · rw [bicone_ι_π_ne c' h, MonoidalPreadditive.tensor_zero, Limits.comp_zero]
  · rw [bicone_ι_π_ne c hk, MonoidalPreadditive.zero_tensor, Limits.comp_zero]

end CategoryTheory.Limits.Bicone.IsBilimit

namespace TauCeti.ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] {ι : Type w}

variable [Finite ι] {X Y : ι → C} [HasBiproduct X] [HasBiproduct Y]
  [∀ i, ExactPairing (X i) (Y i)]

/-- On the summand `Y i ⊗ X i`, the evaluation of the biproduct pairing is the evaluation of the
`i`-th summand. -/
@[reassoc (attr := simp)]
theorem biproduct_ι_tensorHom_biproduct_ι_evaluation (i : ι) :
    (biproduct.ι Y i ⊗ₘ biproduct.ι X i) ≫ ε_ (⨁ X) (⨁ Y) = ε_ (X i) (Y i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa only [Bicone.IsBilimit.exactPairing_evaluation, biproduct_evaluation,
    biproduct.bicone_ι, biproduct.bicone_π] using
    (biproduct.isBilimit X).ι_tensorHom_ι_exactPairing_evaluation (biproduct.isBilimit Y) i

/-- On the summand `Y i ⊗ X j` with `i ≠ j`, the evaluation of the biproduct pairing vanishes. -/
@[reassoc (attr := simp)]
theorem biproduct_ι_tensorHom_biproduct_ι_evaluation_of_ne {i j : ι} (h : i ≠ j) :
    (biproduct.ι Y i ⊗ₘ biproduct.ι X j) ≫ ε_ (⨁ X) (⨁ Y) = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa only [Bicone.IsBilimit.exactPairing_evaluation, biproduct_evaluation,
    biproduct.bicone_ι, biproduct.bicone_π] using
    (biproduct.isBilimit X).ι_tensorHom_ι_exactPairing_evaluation_of_ne (biproduct.isBilimit Y) h

/-- The coevaluation of the biproduct pairing, projected to `X i ⊗ Y i`, is the coevaluation of
the `i`-th summand. -/
@[reassoc (attr := simp)]
theorem coevaluation_biproduct_π_tensorHom_biproduct_π (i : ι) :
    η_ (⨁ X) (⨁ Y) ≫ (biproduct.π X i ⊗ₘ biproduct.π Y i) = η_ (X i) (Y i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa only [Bicone.IsBilimit.exactPairing_coevaluation, biproduct_coevaluation,
    biproduct.bicone_ι, biproduct.bicone_π] using
    (biproduct.isBilimit X).exactPairing_coevaluation_π_tensorHom_π (biproduct.isBilimit Y) i

/-- The coevaluation of the biproduct pairing, projected to `X i ⊗ Y j` with `i ≠ j`, vanishes. -/
@[reassoc (attr := simp)]
theorem coevaluation_biproduct_π_tensorHom_biproduct_π_of_ne {i j : ι} (h : i ≠ j) :
    η_ (⨁ X) (⨁ Y) ≫ (biproduct.π X i ⊗ₘ biproduct.π Y j) = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa only [Bicone.IsBilimit.exactPairing_coevaluation, biproduct_coevaluation,
    biproduct.bicone_ι, biproduct.bicone_π] using
    (biproduct.isBilimit X).exactPairing_coevaluation_π_tensorHom_π_of_ne (biproduct.isBilimit Y) h

end TauCeti.ExactPairing
