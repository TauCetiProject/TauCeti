/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# Augmenting the row `0` of a first-quadrant bicomplex

Let `K` be a first-quadrant bicomplex with homological differentials. An augmentation of its
row `0`, that is a chain map `ε : K.flip.X 0 ⟶ E` vanishing on the image of the vertical
differential `K.flip.d 1 0`, induces a chain map
`HomologicalComplex₂.totalRowAugmentation : K.total (ComplexShape.down ℕ) ⟶ E`, equal to `ε` on the
summands `(K.X p).X 0` and zero on the other rows. It is the counterpart for rows of
`HomologicalComplex₂.totalAugmentation`, which augments the column `0`, and is obtained from it by
the symmetry `HomologicalComplex₂.totalFlipIso` of total complexes. No sign appears, since that
symmetry is the identity on the summands of the row `0`.

## Main definitions and results

* `HomologicalComplex₂.totalRowAugmentation`: the chain map induced by an augmentation of the
  row `0`.
* `HomologicalComplex₂.ιTotal_totalRowAugmentation_f_zero`,
  `HomologicalComplex₂.ιTotal_totalRowAugmentation_f_succ`: its values on the summands.
* `HomologicalComplex₂.totalRowAugmentation_comp`,
  `HomologicalComplex₂.total_map_totalRowAugmentation`: its naturality in the target and in the
  bicomplex.
* `HomologicalComplex₂.quasiIso_totalRowAugmentation_iff`: it is a quasi-isomorphism if and only if
  the augmentation of the column `0` of the flip is one.
-/

public section

noncomputable section

open CategoryTheory

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C]
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  [K.HasTotal (ComplexShape.down ℕ)] {E : ChainComplex C ℕ} (ε : K.flip.X 0 ⟶ E)
  (hε : K.flip.d 1 0 ≫ ε = 0)

/-- The chain map from the total complex of a first-quadrant bicomplex `K` to a chain complex `E`
induced by an augmentation `ε : K.flip.X 0 ⟶ E` of the row `0` vanishing on the image of the
vertical differential: it is `ε` on the summands `(K.X p).X 0` and zero on the other rows. -/
def totalRowAugmentation : K.total (ComplexShape.down ℕ) ⟶ E :=
  (K.totalFlipIso (ComplexShape.down ℕ)).inv ≫ K.flip.totalAugmentation ε hε

/-- On the summand `(K.X p).X 0`, the augmentation of the total complex along the row `0` is the
component of `ε` in degree `p`. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalRowAugmentation_f_zero (p : ℕ) :
    K.ιTotal (ComplexShape.down ℕ) p 0 p (add_zero p) ≫ (K.totalRowAugmentation ε hε).f p =
      ε.f p := by
  rw [totalRowAugmentation, HomologicalComplex.comp_f, ιTotal_totalFlipIso_f_inv_assoc,
    ComplexShape.σ_down_ℕ, mul_zero, pow_zero, one_smul, ιTotal_totalAugmentation_f_zero]

/-- The augmentation of the total complex along the row `0` vanishes on the rows `q + 1`. -/
@[reassoc (attr := simp)]
lemma ιTotal_totalRowAugmentation_f_succ (p q n : ℕ)
    (h : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (p, q + 1) = n) :
    K.ιTotal (ComplexShape.down ℕ) p (q + 1) n h ≫ (K.totalRowAugmentation ε hε).f n = 0 := by
  rw [totalRowAugmentation, HomologicalComplex.comp_f, ιTotal_totalFlipIso_f_inv_assoc,
    Linear.units_smul_comp, ιTotal_totalAugmentation_f_succ, smul_zero]

/-- Composing the augmentation of the total complex along the row `0` with a chain map `g` gives
the augmentation induced by `ε ≫ g`. -/
lemma totalRowAugmentation_comp {E' : ChainComplex C ℕ} (g : E ⟶ E') :
    K.totalRowAugmentation ε hε ≫ g =
      K.totalRowAugmentation (ε ≫ g) (by rw [← Category.assoc, hε, Limits.zero_comp]) := by
  rw [totalRowAugmentation, Category.assoc, totalAugmentation_comp, totalRowAugmentation]

/-- Taking total complexes commutes with pulling back an augmentation of the row `0` along a
bicomplex map. -/
@[reassoc (attr := simp)]
lemma total_map_totalRowAugmentation
    {L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    [L.HasTotal (ComplexShape.down ℕ)] (φ : K ⟶ L) (η : L.flip.X 0 ⟶ E)
    (hη : L.flip.d 1 0 ≫ η = 0) :
    total.map φ (ComplexShape.down ℕ) ≫ L.totalRowAugmentation η hη =
      K.totalRowAugmentation (((flipFunctor C _ _).map φ).f 0 ≫ η)
        (by
          rw [← HomologicalComplex.Hom.comm_assoc]
          simp only [flipFunctor_obj, hη, Limits.comp_zero]) := by
  ext n p q h
  rcases q with _ | q
  · obtain rfl : p = n := by simpa using h
    simp
  · simp

/-- The augmentation of the total complex along the row `0` is a quasi-isomorphism if and only if
the augmentation of the total complex of the flip along its column `0` is one. -/
lemma quasiIso_totalRowAugmentation_iff [CategoryWithHomology C] :
    QuasiIso (K.totalRowAugmentation ε hε) ↔ QuasiIso (K.flip.totalAugmentation ε hε) := by
  rw [totalRowAugmentation, quasiIso_iff_comp_left]

end HomologicalComplex₂
