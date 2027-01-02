/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic

/-!
# Square bounds for functionals of finite tuples

For two functionals `QX` and `QY` of finite tuples in the input and the output space,
`TauCeti.RBounded.squareBound QX QY S` is the supremum of the ratios `QY (Tᵢ xᵢ)ᵢ / QX (xᵢ)ᵢ` over
all finite tuples of operators `Tᵢ ∈ S` and of vectors `xᵢ`. Repeated operators are allowed, as in
the random tests defining `TauCeti.RBounded.familyBound`. The functionals are arbitrary, so the
results apply to square function norms in `Lᵖ` spaces, to lattice square function norms and to
random norms.

One-sided comparisons between two pairs of tuple functionals pass to their square bounds
(`TauCeti.RBounded.squareBound_le_mul_squareBound_mul`): one comparison is used on the input tuples
and one on the output tuples. The family bound is the square bound for random norms
(`TauCeti.RBounded.familyBound_eq_squareBound`), so
`TauCeti.RBounded.squareBound_le_mul_familyBound_mul` and
`TauCeti.RBounded.familyBound_le_mul_squareBound_mul` bound the square bound and the family bound by
each other.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.a, pp. 166–168.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.RBounded

section TupleBounds

variable {𝕜 X Y : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
  {QX : ∀ {k : ℕ}, (Fin k → X) → ℝ≥0∞} {QY : ∀ {k : ℕ}, (Fin k → Y) → ℝ≥0∞}
  {S S' : Set (X →L[𝕜] Y)}

/-- The optimal diagonal ratio bound for two finite-tuple functionals. Taking these
functionals to be lattice square-function norms gives the square bound. Repeated operators
and empty tuples are allowed. -/
def squareBound (QX : ∀ {k : ℕ}, (Fin k → X) → ℝ≥0∞)
    (QY : ∀ {k : ℕ}, (Fin k → Y) → ℝ≥0∞) (S : Set (X →L[𝕜] Y)) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (T : Fin k → X →L[𝕜] Y) (_ : ∀ i, T i ∈ S) (x : Fin k → X),
    QY (fun i ↦ T i (x i)) / QX x

/-- The finite-tuple supremum formula for the square bound. -/
theorem squareBound_def : squareBound QX QY S =
    ⨆ (k : ℕ) (T : Fin k → X →L[𝕜] Y) (_ : ∀ i, T i ∈ S) (x : Fin k → X),
      QY (fun i ↦ T i (x i)) / QX x := (rfl)

/-- Every diagonal test ratio is at most the square bound. -/
theorem div_le_squareBound {k : ℕ} {T : Fin k → X →L[𝕜] Y}
    (hT : ∀ i, T i ∈ S) (x : Fin k → X) :
    QY (fun i ↦ T i (x i)) / QX x ≤ squareBound QX QY S := by
  rw [squareBound_def]
  exact le_iSup_of_le k <| le_iSup_of_le T <| le_iSup_of_le hT <| le_iSup_of_le x le_rfl

/-- A constant passing every diagonal test bounds the square bound. -/
theorem squareBound_le_of_forall {C : ℝ≥0∞}
    (h : ∀ (k : ℕ) (T : Fin k → X →L[𝕜] Y), (∀ i, T i ∈ S) →
      ∀ x : Fin k → X, QY (fun i ↦ T i (x i)) ≤ C * QX x) : squareBound QX QY S ≤ C := by
  rw [squareBound_def]
  exact iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦
    ENNReal.div_le_of_le_mul (h k T hT x)

/-- The optimal ratio bound passes a test with finite input functional, provided a zero
input functional forces a zero output functional. The optimal bound may be infinite. -/
theorem le_squareBound_mul {k : ℕ} {T : Fin k → X →L[𝕜] Y}
    (hT : ∀ i, T i ∈ S) (x : Fin k → X) (hfinite : QX x ≠ ∞)
    (hzero : QX x = 0 → QY (fun i ↦ T i (x i)) = 0) :
    QY (fun i ↦ T i (x i)) ≤ squareBound QX QY S * QX x := by
  by_cases hx : QX x = 0
  · rw [hzero hx]
    exact bot_le
  exact (ENNReal.div_le_iff_le_mul (.inl hx) (.inl hfinite)).1 (div_le_squareBound hT x)

/-- For finite input functionals whose zero tests have zero output, a constant bounds the
square bound exactly when it passes every diagonal test. -/
theorem squareBound_le_iff {C : ℝ≥0∞}
    (hfinite : ∀ {k : ℕ} (x : Fin k → X), QX x ≠ ∞)
    (hzero : ∀ {k : ℕ} (T : Fin k → X →L[𝕜] Y), (∀ i, T i ∈ S) →
      ∀ x : Fin k → X, QX x = 0 → QY (fun i ↦ T i (x i)) = 0) :
    squareBound QX QY S ≤ C ↔ ∀ (k : ℕ) (T : Fin k → X →L[𝕜] Y), (∀ i, T i ∈ S) →
      ∀ x : Fin k → X, QY (fun i ↦ T i (x i)) ≤ C * QX x := by
  exact ⟨fun h _ T hT x ↦ (le_squareBound_mul hT x (hfinite x) (hzero T hT x)).trans
    (mul_le_mul' h le_rfl), squareBound_le_of_forall⟩

/-- Enlarging the operator family increases the square bound. -/
@[gcongr]
theorem squareBound_mono (h : S ⊆ S') : squareBound QX QY S ≤ squareBound QX QY S' := by
  rw [squareBound_def]
  exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hT ↦ iSup_le fun x ↦
    div_le_squareBound (fun i ↦ h (hT i)) x

/-- The empty family has square bound zero when the output functional vanishes on the
empty tuple. -/
@[simp]
theorem squareBound_empty (hzero : QY (![] : Fin 0 → Y) = 0) :
    squareBound QX QY (∅ : Set (X →L[𝕜] Y)) = 0 := by
  refine le_antisymm (squareBound_le_of_forall fun k T hT x ↦ ?_) bot_le
  cases k with
  | zero =>
    have he : (fun i ↦ T i (x i)) = (![] : Fin 0 → Y) := Subsingleton.elim _ _
    rw [he, hzero]
    exact bot_le
  | succ k => exact absurd (hT 0) (Set.notMem_empty _)

section Comparison

variable {PX : ∀ {k : ℕ}, (Fin k → X) → ℝ≥0∞} {PY : ∀ {k : ℕ}, (Fin k → Y) → ℝ≥0∞}

/-- **Comparison of tuple functionals.** Suppose that `PX` is at most `b` times `QX` on the input
tuples, for a finite nonzero factor `b`, and that `QY` is at most `a` times `PY` on the output
tuples. Then the square bound for `QX` and `QY` is at most `a` times the square bound for `PX` and
`PY`, times `b`. The functionals are arbitrary, and the factor `a` may be infinite. -/
theorem squareBound_le_mul_squareBound_mul {a b : ℝ≥0∞} (hb : b ≠ 0) (hb' : b ≠ ∞)
    (hX : ∀ {k : ℕ} (x : Fin k → X), PX x ≤ b * QX x)
    (hY : ∀ {k : ℕ} (y : Fin k → Y), QY y ≤ a * PY y) :
    squareBound QX QY S ≤ a * squareBound PX PY S * b := by
  rw [squareBound_def (QX := QX)]
  refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
  calc QY (fun i ↦ T i (x i)) / QX x
      = b * QY (fun i ↦ T i (x i)) / (b * QX x) := (ENNReal.mul_div_mul_left _ _ hb hb').symm
    _ ≤ b * (a * PY fun i ↦ T i (x i)) / PX x :=
      ENNReal.div_le_div (by gcongr; exact hY _) (hX x)
    _ = a * (PY (fun i ↦ T i (x i)) / PX x) * b := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ a * squareBound PX PY S * b := by
      gcongr
      exact div_le_squareBound (QX := PX) (QY := PY) hT x

/-- If `PX` is at most a finite multiple of `QX` and `QY` at most a finite multiple of `PY`, then
the square bound for `QX` and `QY` is finite as soon as the square bound for `PX` and `PY` is. -/
theorem squareBound_lt_top_of_le_mul (h : squareBound PX PY S < ∞) {a b : ℝ≥0}
    (hX : ∀ {k : ℕ} (x : Fin k → X), PX x ≤ b * QX x)
    (hY : ∀ {k : ℕ} (y : Fin k → Y), QY y ≤ a * PY y) : squareBound QX QY S < ∞ := by
  -- Enlarge the input factor to make it nonzero.
  refine (squareBound_le_mul_squareBound_mul (PX := PX) (PY := PY) (b := (b + 1 : ℝ≥0))
    (by simp) ENNReal.coe_ne_top (fun x ↦ (hX x).trans ?_) hY).trans_lt (by finiteness)
  gcongr
  exact le_self_add

end Comparison

end TupleBounds

section Transfer

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
  {QX : ∀ {k : ℕ}, (Fin k → X) → ℝ≥0∞} {QY : ∀ {k : ℕ}, (Fin k → Y) → ℝ≥0∞}
  {S : Set (X →L[𝕜] Y)} {ν : Measure 𝕜} {p q : ℝ≥0∞}

/-- The family bound is the square bound for the random norms of the input and output tuples. -/
theorem familyBound_eq_squareBound : familyBound ν q p S =
    squareBound (fun {_} x ↦ lawNorm ν p x) (fun {_} y ↦ lawNorm ν q y) S := by
  rw [familyBound_def, squareBound_def]

/-- **Square bounds from random bounds, finite input factor.** Suppose that the random norm of order
`p` is at most `b` times the input functional, for a finite factor `b`, and that the output
functional is at most `a` times the random norm of order `q`. Then the square bound is at most `a`
times the family bound with output moment `q` and input moment `p`, times `b`. The `p`-th scalar
moment of the measure `ν` must be nonzero only when `b = 0`; it may be infinite, and so may the
factor `a`. -/
theorem squareBound_le_mul_familyBound_mul_of_ne_top (hν : AEStronglyMeasurable id ν)
    {a b : ℝ≥0∞} (hb : b ≠ ∞) (hp : b ≠ 0 ∨ eLpNorm id p ν ≠ 0)
    (hX : ∀ {k : ℕ} (x : Fin k → X), lawNorm ν p x ≤ b * QX x)
    (hY : ∀ {k : ℕ} (y : Fin k → Y), QY y ≤ a * lawNorm ν q y) :
    squareBound QX QY S ≤ a * familyBound ν q p S * b := by
  rcases eq_or_ne b 0 with rfl | hb0
  · -- A vanishing input factor forces the input space to be zero.
    have hx (v : X) : v = 0 := by
      have hv := hX fun _ : Fin 1 ↦ v
      rw [hν.lawNorm_of_subsingleton 0, zero_mul] at hv
      exact eNorm_eq_zero.1 ((mul_eq_zero.1 (nonpos_iff_eq_zero.1 hv)).resolve_left
        (hp.resolve_left (not_not_intro rfl)))
    refine (squareBound_le_of_forall (C := 0) fun k T _ x ↦ (hY _).trans ?_).trans zero_le
    rw [show (fun i ↦ T i (x i)) = 0 from funext fun i ↦ by simp [hx (x i)], lawNorm_zero, mul_zero]
    exact zero_le
  · rw [familyBound_eq_squareBound]
    exact squareBound_le_mul_squareBound_mul hb0 hb hX hY

/-- **Square bounds from random bounds.** Suppose that the random norm of order `p ≠ 0` is at most
`b` times the input functional and that the output functional is at most `a` times the random norm
of order `q`. Then the square bound is at most `a` times the family bound with output moment `q` and
input moment `p`, times `b`. The finite measure `ν` must have a finite scalar moment of order `p`.
The factors `a` and `b` may be infinite. For a finite factor `b` the assumptions on `ν` and `p` can
be weakened, see `squareBound_le_mul_familyBound_mul_of_ne_top`. -/
theorem squareBound_le_mul_familyBound_mul [IsFiniteMeasure ν] (hν : MemLp id p ν)
    (hp : p ≠ 0) {a b : ℝ≥0∞} (hX : ∀ {k : ℕ} (x : Fin k → X), lawNorm ν p x ≤ b * QX x)
    (hY : ∀ {k : ℕ} (y : Fin k → Y), QY y ≤ a * lawNorm ν q y) :
    squareBound QX QY S ≤ a * familyBound ν q p S * b := by
  rcases eq_or_ne (eLpNorm id p ν) 0 with h0 | h0
  · -- The law is concentrated at zero, so all random norms vanish.
    exact (squareBound_le_of_forall (C := 0) fun k T _ x ↦ (hY _).trans (by
      simp [lawNorm_eq_zero_of_eLpNorm_eq_zero hp h0])).trans zero_le
  rcases eq_or_ne b ∞ with rfl | hb
  · rcases eq_or_ne (a * familyBound ν q p S) 0 with h | h
    · refine (squareBound_le_of_forall (C := 0) fun k T hT x ↦ (hY _).trans ?_).trans zero_le
      rcases mul_eq_zero.1 h with rfl | hS
      · simp
      · have hT0 := lawNorm_le_familyBound_mul (hS.trans_ne ENNReal.zero_ne_top) hT
          (hν.lawNorm_ne_top x)
        rw [hS, zero_mul, nonpos_iff_eq_zero] at hT0
        simp [hT0]
    · rw [ENNReal.mul_top h]
      exact le_top
  · exact squareBound_le_mul_familyBound_mul_of_ne_top hν.aestronglyMeasurable hb (.inr h0) hX hY

/-- **Random bounds from square bounds.** Suppose that the input functional is at most `b` times the
random norm of order `p`, for a finite factor `b`, and that the random norm of order `q` is at most
`a` times the output functional. Then the family bound with output moment `q` and input moment `p`
is at most `a` times the square bound, times `b`. The input functional must vanish only at zero
tuples; this is used only for `b = 0`, see `squareBound_le_mul_squareBound_mul`. The coefficient law
is arbitrary, and the factor `a` may be infinite. -/
theorem familyBound_le_mul_squareBound_mul (hQX : ∀ {k : ℕ} {x : Fin k → X}, QX x = 0 → x = 0)
    {a : ℝ≥0∞} {b : ℝ≥0} (hX : ∀ {k : ℕ} (x : Fin k → X), QX x ≤ b * lawNorm ν p x)
    (hY : ∀ {k : ℕ} (y : Fin k → Y), lawNorm ν q y ≤ a * QY y) :
    familyBound ν q p S ≤ a * squareBound QX QY S * b := by
  rcases eq_or_ne b 0 with rfl | hb
  · refine familyBound_le_of_forall fun k T _ x ↦ ?_
    obtain rfl : x = 0 := hQX (by simpa using hX x)
    simp [← Pi.zero_def]
  rw [familyBound_eq_squareBound]
  exact squareBound_le_mul_squareBound_mul (ENNReal.coe_ne_zero.2 hb) ENNReal.coe_ne_top hX hY

/-- If the input and output functionals are comparable, up to finite constants, with the random
norms of orders `p` and `q`, then the square bound is finite exactly when the family bound with
output moment `q` and input moment `p` is. The coefficient law and the exponents are arbitrary. -/
theorem squareBound_lt_top_iff_familyBound_lt_top {a b c d : ℝ≥0}
    (hX : ∀ {k : ℕ} (x : Fin k → X), lawNorm ν p x ≤ b * QX x)
    (hY : ∀ {k : ℕ} (y : Fin k → Y), QY y ≤ a * lawNorm ν q y)
    (hX' : ∀ {k : ℕ} (x : Fin k → X), QX x ≤ d * lawNorm ν p x)
    (hY' : ∀ {k : ℕ} (y : Fin k → Y), lawNorm ν q y ≤ c * QY y) :
    squareBound QX QY S < ∞ ↔ familyBound ν q p S < ∞ := by
  rw [familyBound_eq_squareBound]
  exact ⟨fun h ↦ squareBound_lt_top_of_le_mul h hX' hY',
    fun h ↦ squareBound_lt_top_of_le_mul h hX hY⟩

end Transfer

end TauCeti.RBounded
