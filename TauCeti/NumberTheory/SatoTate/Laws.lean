/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SatoTate.Coefficients
public import TauCeti.RepresentationTheory.Compact.ConjClasses
-- For second countability of the conjugacy-class space of a closed unitary subgroup.
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

import TauCeti.Data.Fin.Extend
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.NumberTheory.SatoTate.Torus
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Coefficient and trace laws of closed unitary subgroups

For `G ≤ U(d)` closed, `coeffLaw G` is the joint law of the coefficients of `det(1 − T g)`
under normalized Haar measure. Its image under the negative first coefficient is `traceLaw G`;
we extend the coefficient vector by zero so this holds even for the empty matrix.

The class space of `G` is compact, Hausdorff and second countable, hence metrizable. The
coefficients depend only on the conjugacy class. In general they need not separate classes
in `G`, but they do separate classes in `USp(d)` for even `d`, by
`TauCeti.SatoTate.isConj_USp_iff_charpolyRev_eq`. Thus two closed subgroups of `USp(d)` have
the same coefficient law exactly when they induce the same distribution of ambient conjugacy
classes. This is the distinction between the class distribution and the characteristic
polynomial distribution in Sato–Tate theory (Fité–Kedlaya–Rotger–Sutherland, *Sato–Tate
distributions and Galois endomorphism modules in genus 2*, §2).
-/

public section

open MeasureTheory

namespace TauCeti.SatoTate

variable {d : ℕ} (G : ClosedSubgroup (U d))

/-- The joint law of the coefficients of `det(1 − T g)` for `g` drawn from Haar probability. -/
noncomputable def coeffLaw : Measure (Fin (d + 1) → ℂ) :=
  (haarProb G.toSubgroup).map fun g : G.toSubgroup ↦ coeffVec (g : U d)

theorem coeffLaw_def :
    coeffLaw G = (haarProb G.toSubgroup).map fun g : G.toSubgroup ↦ coeffVec (g : U d) := (rfl)

instance : IsProbabilityMeasure (coeffLaw G) := by
  rw [coeffLaw_def]
  infer_instance

/-- The distribution of the trace of a Haar-distributed element of `G`. -/
noncomputable def traceLaw : Measure ℂ :=
  (haarProb G.toSubgroup).map fun g : G.toSubgroup ↦ trace (g : U d)

theorem traceLaw_def :
    traceLaw G = (haarProb G.toSubgroup).map fun g : G.toSubgroup ↦ trace (g : U d) := (rfl)

instance : IsProbabilityMeasure (traceLaw G) := by
  rw [traceLaw_def]
  infer_instance

/-- The trace law is the image of the coefficient law under the negative coefficient at `1`,
after extending by zero outside the vector. -/
theorem traceLaw_eq_map_coeffLaw :
    traceLaw G = (coeffLaw G).map fun a ↦ -Function.extend Fin.val a 0 1 := by
  rw [traceLaw_def, coeffLaw_def, Measure.map_map]
  · simp only [Function.comp_def, extend_coeffVec, coeff_one, neg_neg]
  · exact ((TauCeti.MeasureTheory.measurable_extend (@Fin.val (d + 1)) (0 : ℕ → ℂ)).eval
      (a := 1)).neg
  · exact (continuous_coeffVec.comp continuous_subtypeVal).measurable

/-- In positive degree the coefficient at `1` is an actual coordinate. -/
theorem traceLaw_eq_map_coeffLaw_of_pos (hd : 0 < d) :
    traceLaw G = (coeffLaw G).map fun a ↦ -a ⟨1, Nat.succ_lt_succ hd⟩ := by
  rw [traceLaw_eq_map_coeffLaw]
  congr 1
  funext a
  exact congrArg Neg.neg (Fin.val_injective.extend_apply a 0 ⟨1, Nat.succ_lt_succ hd⟩)

/-- In degree zero the trace vanishes, even though the only coefficient is `1`. -/
@[simp]
theorem traceLaw_zero (H : ClosedSubgroup (U 0)) : traceLaw H = Measure.dirac 0 := by
  simp [traceLaw_eq_map_coeffLaw]

-- For the trivial subgroup in degree two, det(1 − T I) = 1 − 2T + T² and the trace is 2.
example (K : ClosedSubgroup (U 2)) [Subsingleton K.toSubgroup] :
    coeffLaw K = Measure.dirac ![1, -2, 1] ∧ traceLaw K = Measure.dirac 2 := by
  have h : coeffVec (1 : U 2) = ![1, -2, 1] := by
    funext i
    fin_cases i
    · simp
    · simp [trace_def]
    · simpa using coeff_dim (1 : U 2)
  have hc : coeffLaw K = Measure.dirac ![1, -2, 1] := by
    rw [coeffLaw_def, Measure.eq_dirac_of_subsingleton (haarProb K.toSubgroup) 1,
      Measure.map_dirac, Subgroup.coe_one, h]
  exact ⟨hc, by rw [traceLaw_eq_map_coeffLaw_of_pos K (by decide), hc, Measure.map_dirac]; simp⟩

/-! ### Coefficients on the conjugacy-class space -/

variable (H : Subgroup (U d))

/-- The coefficient vector as a function on conjugacy classes in `H`. -/
noncomputable def coeffVecOnConjClasses : ConjClasses H → Fin (d + 1) → ℂ :=
  ClassFunction.toConjClasses ⟨fun g : H ↦ coeffVec (g : U d), by
    rw [ClassFunction.mem_iff]
    intro x h
    simp only [coeffVec_eq_iff_charpolyRev_eq, Subgroup.coe_mul, Subgroup.coe_inv,
      charpolyRev_conj]⟩

@[simp]
theorem coeffVecOnConjClasses_mk (g : H) :
    coeffVecOnConjClasses H (ConjClasses.mk g) = coeffVec (g : U d) := by
  rw [coeffVecOnConjClasses, ClassFunction.toConjClasses_mk]

/-- Coefficients vary continuously on the space of conjugacy classes. -/
@[fun_prop]
theorem continuous_coeffVecOnConjClasses : Continuous (coeffVecOnConjClasses H) := by
  rw [coeffVecOnConjClasses, ClassFunction.continuous_toConjClasses_iff]
  exact continuous_coeffVec.comp continuous_subtypeVal

/-- Pushing the class distribution of `G` forward along the coefficient vector gives its
coefficient law. -/
@[simp]
theorem map_conjLaw_coeffVecOnConjClasses :
    (conjLaw G.toSubgroup : Measure (ConjClasses G.toSubgroup)).map
      (coeffVecOnConjClasses G.toSubgroup) = coeffLaw G := by
  rw [toMeasure_conjLaw, Measure.map_map (continuous_coeffVecOnConjClasses _).measurable
    ConjClasses.continuous_mk.measurable, coeffLaw_def]
  simp only [Function.comp_def, coeffVecOnConjClasses_mk]

/-- In even degree the coefficient vector embeds the space of symplectic unitary conjugacy
classes as a closed subset of coefficient space. -/
theorem isClosedEmbedding_coeffVecOnConjClasses_USp (hd : Even d) :
    Topology.IsClosedEmbedding (coeffVecOnConjClasses (USp d)) := by
  obtain ⟨n, rfl⟩ := hd
  apply (continuous_coeffVecOnConjClasses _).isClosedEmbedding
  intro a b
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep a
  obtain ⟨y, rfl⟩ := ConjClasses.exists_rep b
  rw [coeffVecOnConjClasses_mk, coeffVecOnConjClasses_mk, coeffVec_eq_iff_charpolyRev_eq,
    ← isConj_USp_iff_charpolyRev_eq x.property y.property, ConjClasses.mk_eq_mk_iff_isConj]
  rintro ⟨h, hh, hxy⟩
  exact isConj_iff.mpr ⟨⟨h, hh⟩, Subtype.ext hxy⟩

variable {G H}

/-- Passing to the conjugacy class in a larger subgroup preserves the coefficient vector. -/
@[simp]
theorem coeffVecOnConjClasses_map_inclusion {K : Subgroup (U d)} (h : K ≤ H)
    (c : ConjClasses K) :
    coeffVecOnConjClasses H (ConjClasses.map (Subgroup.inclusion h) c) =
      coeffVecOnConjClasses K c := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
  simp only [ConjClasses.map_mk, coeffVecOnConjClasses_mk, Subgroup.coe_inclusion]

/-- The same coefficient law is obtained by first passing to conjugacy classes in any
ambient unitary subgroup `H` containing `G`. -/
@[simp]
theorem map_map_conjLaw_coeffVecOnConjClasses (hG : G.toSubgroup ≤ H) :
    ((conjLaw G.toSubgroup : Measure (ConjClasses G.toSubgroup)).map
      (ConjClasses.map (Subgroup.inclusion hG))).map (coeffVecOnConjClasses H) = coeffLaw G := by
  rw [Measure.map_map (continuous_coeffVecOnConjClasses _).measurable
    (ConjClasses.continuous_map (Subgroup.continuous_inclusion hG)).measurable,
    ← map_conjLaw_coeffVecOnConjClasses]
  simp only [Function.comp_def, coeffVecOnConjClasses_map_inclusion]

/-- For closed subgroups of `USp(d)` with `d` even, equality of coefficient laws is equivalent
to equality of the induced laws on **ambient** conjugacy classes. -/
theorem coeffLaw_eq_iff_map_conjLaw_eq {K : ClosedSubgroup (U d)} (hd : Even d)
    (hG : G.toSubgroup ≤ USp d) (hK : K.toSubgroup ≤ USp d) :
    coeffLaw G = coeffLaw K ↔
      (conjLaw G.toSubgroup : Measure (ConjClasses G.toSubgroup)).map
          (ConjClasses.map (Subgroup.inclusion hG)) =
        (conjLaw K.toSubgroup : Measure (ConjClasses K.toSubgroup)).map
          (ConjClasses.map (Subgroup.inclusion hK)) := by
  rw [← map_map_conjLaw_coeffVecOnConjClasses hG, ← map_map_conjLaw_coeffVecOnConjClasses hK]
  exact (isClosedEmbedding_coeffVecOnConjClasses_USp hd).measurableEmbedding.map_injective.eq_iff

end TauCeti.SatoTate
