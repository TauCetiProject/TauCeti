/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Model
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.RSymbols
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Basic

/-!
# Gauge equivalent R-symbols have braided equivalent models

For a normalized gauge `g`, the equivalence `Model P ≌ Model (g • P)` that keeps graded bases and
matrices is monoidal, with a tensorator given by the inverse of `g`
(`TauCeti.FSymbols.Model.gaugeEquivalenceMonoidal`). This file shows that it is braided when the
model of `P` is braided by R-symbols `Q` and the model of `g • P` by the R-symbols
`Q.changeGauge g`, whose matrices are `g^{ab}_c R^{ab}_c (g^{ba}_c)⁻¹`.

The compatibility of the tensorator with the two isomorphisms `V ⊗ W ≅ W ⊗ V` does not use the
hexagons, so it is stated for pre-R-symbols.

## Main definitions

* `TauCeti.FSymbols.Model.gaugeBraided`: the braided structure on the functor
  `Model P ⥤ Model (g • P)`.
* `TauCeti.FSymbols.Model.gaugeEquivalenceBraided`: the same structure on the functor of the
  equivalence `Model P ≌ Model (g • P)`.

## Main results

* `TauCeti.FSymbols.Model.gaugeTensorator_comp_map_braiding`: the tensorator is compatible with the
  isomorphisms given by pre-R-symbols and by their gauge change.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, eqs. (239)–(242), pp. 90–91.
-/

public section

noncomputable section

open CategoryTheory Matrix
open scoped MonoidalCategory

namespace TauCeti.FSymbols.Model

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι}

section ChannelMatrix

variable {P : PreFSymbols R N} (G : ∀ a b c, Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R)
  (X Y : Model P) {m : Type*} {a b c : ι}

/-- The entries of a channel matrix between basis vectors in different grades vanish. -/
theorem channelMatrix_apply_of_grade_ne {a' b' : ι} (x : X.basis a) (x' : X.basis a')
    (y : Y.basis b) (y' : Y.basis b') (i : Fin (N.N a b c)) (j : Fin (N.N a' b' c))
    (h : a ≠ a' ∨ b ≠ b') :
    channelMatrix G X Y c ⟨a, b, x, y, i⟩ ⟨a', b', x', y', j⟩ = 0 := by
  rw [channelMatrix_eq_blockDiagonal']
  obtain rfl | ha := eq_or_ne a a'
  · rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_ne _ _ _ (h.resolve_left (· rfl))]
  · rw [blockDiagonal'_apply_ne _ _ _ ha]

/-- Multiplying by a channel matrix on the left acts on the fusion channel of the row. -/
theorem channelMatrix_mul_apply (M : Matrix ((tensorObj X Y).basis c) m R) (x : X.basis a)
    (y : Y.basis b) (i : Fin (N.N a b c)) (w : m) :
    (channelMatrix G X Y c * M) ⟨a, b, x, y, i⟩ w =
      ∑ j, G a b c i j * M ⟨a, b, x, y, j⟩ w := by
  classical
  refine (Matrix.mul_apply ..).trans ((sum_tensorObj_basis X Y c _).trans ?_)
  rw [Fintype.sum_eq_single a fun a' ha ↦ ?_, Fintype.sum_eq_single b fun b' hb ↦ ?_,
    Fintype.sum_eq_single x fun x' hx ↦ ?_, Fintype.sum_eq_single y fun y' hy ↦ ?_]
  · simp
  · simp [hy.symm]
  · simp [hx.symm]
  · simp [channelMatrix_apply_of_grade_ne G X Y _ _ _ _ _ _ (Or.inr hb.symm)]
  · simp [channelMatrix_apply_of_grade_ne G X Y _ _ _ _ _ _ (Or.inl ha.symm)]

/-- Multiplying by a channel matrix on the right acts on the fusion channel of the column. -/
theorem mul_channelMatrix_apply (M : Matrix m ((tensorObj X Y).basis c) R) (w : m)
    (x : X.basis a) (y : Y.basis b) (i : Fin (N.N a b c)) :
    (M * channelMatrix G X Y c) w ⟨a, b, x, y, i⟩ =
      ∑ j, M w ⟨a, b, x, y, j⟩ * G a b c j i := by
  classical
  refine (Matrix.mul_apply ..).trans ((sum_tensorObj_basis X Y c _).trans ?_)
  rw [Fintype.sum_eq_single a fun a' ha ↦ ?_, Fintype.sum_eq_single b fun b' hb ↦ ?_,
    Fintype.sum_eq_single x fun x' hx ↦ ?_, Fintype.sum_eq_single y fun y' hy ↦ ?_]
  · simp
  · simp [hy]
  · simp [hx]
  · simp [channelMatrix_apply_of_grade_ne G X Y _ _ _ _ _ _ (Or.inr hb)]
  · simp [channelMatrix_apply_of_grade_ne G X Y _ _ _ _ _ _ (Or.inl ha)]

end ChannelMatrix

variable (g : N.gaugeGroup R) {P : FSymbols R N}

/-- The gauge change of R-symbols, between the channel matrices of the tensorators. -/
private theorem braiding_inv_mul_channelMatrix (X : PreRSymbols P) (V W : Model P.toPreFSymbols)
    (c : ι) :
    letI F := changeFunctor P.toPreFSymbols (g • P).toPreFSymbols
    -- `F.obj V` is `⟨V.basis⟩`, so `F.obj W ⊗ F.obj V` and `W ⊗ V` have the same bases.
    letI M : Matrix ((tensorObj W V).basis c) ((tensorObj V W).basis c) R :=
      ((X.changeGauge g).braiding (F.obj V) (F.obj W)).inv c
    M * channelMatrix (fun a b c ↦ (g.val a b c).invᵀ) V W c =
      channelMatrix (fun a b c ↦ (g.val a b c).invᵀ) W V c * (X.braiding V W).inv c := by
  ext ⟨b, a, w, v, j⟩ ⟨a', b', v', w', i⟩
  refine (mul_channelMatrix_apply _ V W _ _ v' w' i).trans
    (Eq.trans ?_ (channelMatrix_mul_apply _ W V _ w v j _).symm)
  let F := changeFunctor P.toPreFSymbols (g • P).toPreFSymbols
  by_cases h : a ≠ a' ∨ b ≠ b'
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    · exact (congrArg (· * _) (PreRSymbols.braiding_inv_entry_of_grade_ne
        (X.changeGauge g) (F.obj V) (F.obj W) v v' w w' j k h)).trans (zero_mul _)
    · rw [X.braiding_inv_entry_of_grade_ne _ _ _ _ _ _ _ _ h, mul_zero]
  obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa only [not_or, not_not] using h
  -- Both sides are the entry of `R^{ab}_c (g^{ba}_c)⁻¹`, if the basis vectors agree.
  have key : (g.val a b c).inv * (X.changeGauge g).R a b c = X.R a b c * (g.val b a c).inv := by
    rw [PreRSymbols.changeGauge_R, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (g.val a b c).inv_val,
      Matrix.one_mul]
  have hL (k : Fin (N.N a b c)) := PreRSymbols.braiding_inv_entry (X.changeGauge g) (F.obj V)
    (F.obj W) v v' w w' j k
  by_cases hvw : v = v' ∧ w = w'
  · refine (Finset.sum_congr rfl fun k _ ↦
      congrArg (· * _) ((hL k).trans (ite_eq_left hvw))).trans ?_
    simpa only [X.braiding_inv_entry, ite_eq_left hvw, Matrix.mul_apply, transpose_apply, mul_comm]
      using congrFun₂ key i j
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    · exact (congrArg (· * _) ((hL k).trans (ite_eq_right hvw))).trans (zero_mul _)
    · rw [X.braiding_inv_entry, ite_eq_right hvw, mul_zero]

/-- **The gauge tensorator is compatible with the braidings.** The tensorator of
`Model P ⥤ Model (g • P)` carries the isomorphism `V ⊗ W ≅ W ⊗ V` given by pre-R-symbols to the one
given by their gauge change. No hexagon is assumed. -/
theorem gaugeTensorator_comp_map_braiding (X : PreRSymbols P) (V W : Model P.toPreFSymbols) :
    letI F := changeFunctor P.toPreFSymbols (g • P).toPreFSymbols
    (gaugeTensorator g P V W).hom ≫ F.map (X.braiding V W).hom =
      ((X.changeGauge g).braiding (F.obj V) (F.obj W)).hom ≫ (gaugeTensorator g P W V).hom := by
  let F := changeFunctor P.toPreFSymbols (g • P).toPreFSymbols
  -- Compare the inverses of the braidings, whose entries are the R-matrices.
  have h : ((X.changeGauge g).braiding (F.obj V) (F.obj W)).inv ≫ (gaugeTensorator g P V W).hom =
      (gaugeTensorator g P W V).hom ≫ F.map (X.braiding V W).inv := by
    funext c
    rw [comp_apply, comp_apply, gaugeTensorator_hom_apply, gaugeTensorator_hom_apply,
      changeFunctor_map]
    exact braiding_inv_mul_channelMatrix g X V W c
  rw [← Iso.inv_comp_eq, reassoc_of% h, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]

variable (Q : RSymbols P)

/-- **The gauge functor is braided.** The functor `Model P ⥤ Model (g • P)` keeping graded bases
and matrices, with the monoidal structure `TauCeti.FSymbols.Model.gaugeMonoidal`, is braided for the
braidings given by `Q` and by `Q.changeGauge g`. This is not an instance, because the braidings
depend on the R-symbols. -/
@[instance_reducible]
def gaugeBraided :
    letI := Q.braidedCategory
    letI := (Q.changeGauge g).braidedCategory
    (changeFunctor P.toPreFSymbols (g • P).toPreFSymbols).Braided :=
  letI := Q.braidedCategory
  letI := (Q.changeGauge g).braidedCategory
  { gaugeMonoidal g P with
    braided V W := by
      have h := gaugeTensorator_comp_map_braiding g Q.toPreRSymbols V W
      rwa [← gaugeMonoidal_μ, ← gaugeMonoidal_μ, ← RSymbols.changeGauge_toPreRSymbols,
        ← RSymbols.braidedCategory_braiding, ← RSymbols.braidedCategory_braiding] at h }

/-- The monoidal structure of `TauCeti.FSymbols.Model.gaugeBraided` is
`TauCeti.FSymbols.Model.gaugeMonoidal`. -/
@[simp]
theorem gaugeBraided_toMonoidal :
    letI := Q.braidedCategory
    letI := (Q.changeGauge g).braidedCategory
    (gaugeBraided g Q).toMonoidal = gaugeMonoidal g P :=
  (rfl)

/-- **Gauge equivalent R-symbols have braided equivalent models.** The equivalence
`Model P ≌ Model (g • P)` is braided for the braidings given by `Q` and by `Q.changeGauge g`: this
is `TauCeti.FSymbols.Model.gaugeBraided`, as a structure on the functor of the equivalence. Then
`CategoryTheory.Equivalence.inverseBraided` makes the inverse functor braided. -/
@[instance_reducible]
def gaugeEquivalenceBraided :
    letI := Q.braidedCategory
    letI := (Q.changeGauge g).braidedCategory
    (changeEquivalence P.toPreFSymbols (g • P).toPreFSymbols).functor.Braided :=
  letI := Q.braidedCategory
  letI := (Q.changeGauge g).braidedCategory
  { gaugeEquivalenceMonoidal g P with
    braided V W := by
      have h := gaugeTensorator_comp_map_braiding g Q.toPreRSymbols V W
      rw [← gaugeEquivalenceMonoidal_μ, ← gaugeEquivalenceMonoidal_μ,
        ← RSymbols.changeGauge_toPreRSymbols, ← RSymbols.braidedCategory_braiding,
        ← RSymbols.braidedCategory_braiding] at h
      exact h }

/-- The monoidal structure of `TauCeti.FSymbols.Model.gaugeEquivalenceBraided` is
`TauCeti.FSymbols.Model.gaugeEquivalenceMonoidal`. -/
@[simp]
theorem gaugeEquivalenceBraided_toMonoidal :
    letI := Q.braidedCategory
    letI := (Q.changeGauge g).braidedCategory
    (gaugeEquivalenceBraided g Q).toMonoidal = gaugeEquivalenceMonoidal g P :=
  (rfl)

end TauCeti.FSymbols.Model
