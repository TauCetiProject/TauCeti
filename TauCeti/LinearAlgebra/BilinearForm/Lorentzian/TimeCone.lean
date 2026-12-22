/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Basic
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.HodgeIndex
import TauCeti.LinearAlgebra.QuadraticForm.LightCone
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Time cones of a Lorentzian form and the reverse inequalities

For a real bilinear form `b` and a vector `v`, the *time cone* of `v` is the set
`b.timeCone v = {w | b w w < 0 ∧ b v w < 0}` of timelike vectors pairing negatively with `v`.
For a Lorentzian form `b` and a timelike `v`, the timelike vectors split into the two time cones
`b.timeCone v` and `b.timeCone (-v) = -b.timeCone v`; on a finite-dimensional Hausdorff
topological vector space these are open, convex, and the two connected components of the set of
timelike vectors. Choosing one of them is choosing a time orientation of the vector space: the
vectors of the chosen cone are the future-directed timelike vectors, and the causal vectors of its
closure are the future-directed causal vectors.

The basic fact is the light-cone lemma of `QuadraticForm.sign_polar_eq_sign_polar`: a causal
vector `x` pairs with the timelike vectors of one time cone with a constant sign. So timelike `u`,
`v`, `w` with `b u v < 0` and `b v w < 0` have `b u w < 0`
(`LinearMap.BilinForm.IsLorentzian.neg_of_neg_of_neg`), and two timelike vectors lie in the same
time cone exactly when they pair negatively.

The Lorentzian reverses of the Cauchy–Schwarz and triangle inequalities follow. For a timelike
`v` the orthogonal complement of `v` is spacelike, and writing `w` as a multiple of `v` plus a
vector orthogonal to `v` gives `b v v * b w w ≤ (b v w) ^ 2`, with equality exactly when `w` is a
multiple of `v`. With the Lorentzian length `|v| = √(-b v v)` of a causal vector, two causal
vectors in the closure of one time cone satisfy `|v| |w| ≤ -b v w` and `|v| + |w| ≤ |v + w|`.
For timelike `v`, `w` in one cone this defines their hyperbolic angle `φ ≥ 0`, with
`-b v w = |v| |w| cosh φ`.

## Main definitions

* `LinearMap.BilinForm.timeCone`: the time cone `{w | b w w < 0 ∧ b v w < 0}` of `v`.

## Main results

* `LinearMap.BilinForm.IsLorentzian.apply_ne_zero`: a timelike vector is orthogonal to no causal
  vector.
* `LinearMap.BilinForm.IsLorentzian.neg_of_neg_of_neg`: lying in the same time cone is
  transitive, and `LinearMap.BilinForm.IsLorentzian.timeCone_eq_timeCone_iff`: two timelike
  vectors have the same time cone exactly when they pair negatively.
* `LinearMap.BilinForm.IsLorentzian.timeCone_eq_timeCone_of_mem` and
  `LinearMap.BilinForm.IsLorentzian.timeCone_eq_or_eq_neg`: each vector of the time cone of a
  `v` with `b v v ≤ 0` has that time cone, and the time cone of a causal vector is the time cone
  of a causal `v` or of `-v`.
* `LinearMap.BilinForm.IsLorentzian.setOf_isTimelike_eq_union`: the timelike vectors are the
  union of the two disjoint time cones of a causal vector and its negative.
* `LinearMap.BilinForm.IsLorentzian.convex_timeCone`, `LinearMap.BilinForm.isOpen_timeCone` and
  `LinearMap.BilinForm.IsLorentzian.connectedComponentIn_setOf_isTimelike`: the time cones are
  open and convex, and they are the connected components of the timelike vectors.
* `LinearMap.BilinForm.closure_timeCone` and
  `LinearMap.BilinForm.IsLorentzian.mem_closure_timeCone_iff`: the closure of the time cone of a
  timelike `v` consists of the vectors `w` with `b w w ≤ 0` and `b v w ≤ 0`, and a causal `w` lies
  in it exactly when `b v w < 0`, so in the closure of exactly one of the two time cones.
* `LinearMap.BilinForm.IsLorentzian.apply_mul_apply_le_sq`: the reverse Cauchy–Schwarz
  inequality `b v v * b w w ≤ (b v w) ^ 2` for `b v v ≤ 0`, with its equality case
  `LinearMap.BilinForm.IsLorentzian.apply_mul_apply_eq_sq_iff`.
* `LinearMap.BilinForm.IsLorentzian.apply_mul_apply_lt_two_mul_sq` and
  `LinearMap.BilinForm.IsLorentzian.posDef_add_two_smul_linMulLin`: for timelike `v` and `w ≠ 0`,
  `b v v * b w w < 2 * (b v w) ^ 2`, so `b + 2 • v^♭ ⊗ v^♭` is positive definite when
  `b v v = -1`.
* `LinearMap.BilinForm.IsLorentzian.sqrt_mul_sqrt_le_neg_apply` and
  `LinearMap.BilinForm.IsLorentzian.exists_unique_neg_apply_eq_mul_cosh`: the reverse
  Cauchy–Schwarz inequality for Lorentzian lengths, and the hyperbolic angle.
* `LinearMap.BilinForm.IsLorentzian.sqrt_add_sqrt_le_sqrt_neg_apply_add`: the reverse triangle
  inequality, with its equality case
  `LinearMap.BilinForm.IsLorentzian.sqrt_add_sqrt_eq_sqrt_neg_apply_add_iff`.
* `LinearMap.BilinForm.IsLorentzian.apply_nonpos_of_apply_neg_of_apply_neg`: causal vectors in
  the closure of one time cone pair nonpositively, and
  `LinearMap.BilinForm.IsLorentzian.apply_eq_zero_iff_of_apply_neg_of_apply_neg`: they are
  orthogonal exactly when they are proportional null vectors.
* `LinearMap.BilinForm.IsLorentzian.isCausal_add_of_apply_neg_of_apply_neg` and
  `LinearMap.BilinForm.IsLorentzian.add_mem_timeCone_of_apply_neg`: the sum of two causal
  vectors in the closure of one time cone is causal, and adding one of them to a vector of the
  time cone stays in the time cone.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 5, the section on timecones.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), §1.3,
  Theorems 1.2 and 1.3.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : LinearMap.BilinForm ℝ V} {u v w : V}

/-- The *time cone* of `v` for a real bilinear form `b`: the timelike vectors `w` with
`b v w < 0`. For a Lorentzian form and a timelike `v` it is the connected component of the
timelike vectors containing `v`
(`LinearMap.BilinForm.IsLorentzian.connectedComponentIn_setOf_isTimelike`). -/
def timeCone (b : LinearMap.BilinForm ℝ V) (v : V) : Set V :=
  {w | b.IsTimelike w ∧ b v w < 0}

@[simp]
theorem mem_timeCone : w ∈ b.timeCone v ↔ b.IsTimelike w ∧ b v w < 0 :=
  Iff.rfl

/-- A vector lies in its own time cone exactly when it is timelike. -/
theorem mem_timeCone_self : v ∈ b.timeCone v ↔ b.IsTimelike v := by
  rw [mem_timeCone, isTimelike_iff, and_self]

/-- The time cone of `-v` is the negative of the time cone of `v`. -/
theorem timeCone_neg (b : LinearMap.BilinForm ℝ V) (v : V) :
    b.timeCone (-v) = -b.timeCone v := by
  ext w
  simp [isTimelike_iff]

/-- Time cones are closed under multiplication by positive scalars. -/
theorem smul_mem_timeCone {c : ℝ} (hc : 0 < c) (hw : w ∈ b.timeCone v) :
    c • w ∈ b.timeCone v := by
  rw [mem_timeCone, isTimelike_iff] at hw ⊢
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact ⟨mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc hw.1),
    mul_neg_of_pos_of_neg hc hw.2⟩

/-- Rescaling `v` by a positive scalar does not change its time cone. -/
theorem timeCone_smul {c : ℝ} (hc : 0 < c) (v : V) : b.timeCone (c • v) = b.timeCone v := by
  ext w
  simp [mul_neg_iff, hc, hc.not_gt]

/-- The time cones of `v` and of `-v` are disjoint. -/
theorem disjoint_timeCone_neg (b : LinearMap.BilinForm ℝ V) (v : V) :
    Disjoint (b.timeCone v) (b.timeCone (-v)) := by
  refine Set.disjoint_left.mpr fun w hw hw' ↦ ?_
  rw [mem_timeCone] at hw hw'
  simp only [map_neg, LinearMap.neg_apply, neg_lt_zero] at hw'
  exact hw.2.not_gt hw'.2

/-- A nonempty time cone of `v` is not the time cone of `-v`, since the two are disjoint. -/
theorem timeCone_ne_timeCone_neg (hv : (b.timeCone v).Nonempty) :
    b.timeCone v ≠ b.timeCone (-v) :=
  (b.disjoint_timeCone_neg v).ne hv.ne_empty

namespace IsLorentzian

/-- **The light-cone lemma.** For a Lorentzian form, a timelike vector is orthogonal to no causal
vector. -/
theorem apply_ne_zero (hb : b.IsLorentzian) (hv : b.IsTimelike v) (hw : b.IsCausal w) :
    b v w ≠ 0 := fun hvw ↦ (isCausal_iff.mp hw).1.not_gt
  (hb.apply_self_pos_of_apply_eq_zero (isTimelike_iff.mp hv) hvw hw.ne_zero)

/-- **A causal vector pairs with constant sign on a time cone.** If `y` and `z` are timelike with
`b y z < 0`, so that they lie in one time cone, then a causal `x` pairs negatively with `y` exactly
when it pairs negatively with `z`. -/
theorem apply_neg_iff_apply_neg (hb : b.IsLorentzian) {x y z : V} (hx : b.IsCausal x)
    (hy : b.IsTimelike y) (hz : b.IsTimelike z) (hyz : b y z < 0) :
    b x y < 0 ↔ b x z < 0 := by
  have := hb.finiteDimensional
  -- The sign lemma for `Q = -b`, whose positive index is one, and `polar Q p q = -2 * b p q`.
  have hpolar (p q : V) : QuadraticMap.polar (-b.toQuadraticMap) p q = -2 * b p q := by
    simp only [QuadraticMap.polar, _root_.neg_apply, BilinMap.toQuadraticMap_apply, map_add,
      LinearMap.add_apply, hb.isSymm.eq q p]
    ring
  have h := QuadraticForm.sign_polar_eq_sign_polar (Q := -b.toQuadraticMap) (x := x) (y := y)
    (z := z) ((QuadraticMap.nondegenerate_neg _).mpr hb.nondegenerate_toQuadraticMap)
    (by rw [sigPos_neg, hb.sigNeg_eq_one])
    (by simpa using (isCausal_iff.mp hx).1) hx.ne_zero
    (by simpa [isTimelike_iff] using hy) (by simpa [isTimelike_iff] using hz)
    (by rw [hpolar]; linarith)
  rw [hpolar, hpolar] at h
  have key (a : ℝ) : a < 0 ↔ SignType.sign (-2 * a) = 1 := by
    rw [sign_eq_one_iff]
    constructor <;> intro <;> linarith
  rw [key, key, h]

/-- **Lying in the same time cone is transitive.** For a Lorentzian form, a causal `u` and
timelike `v`, `w` with `b u v < 0` and `b v w < 0` satisfy `b u w < 0`. -/
theorem neg_of_neg_of_neg (hb : b.IsLorentzian) (hu : b.IsCausal u) (hv : b.IsTimelike v)
    (hw : b.IsTimelike w) (huv : b u v < 0) (hvw : b v w < 0) : b u w < 0 :=
  (hb.apply_neg_iff_apply_neg hu hv hw hvw).mp huv

/-- Two vectors of the time cone of a causal vector pair negatively. -/
theorem apply_neg_of_mem_timeCone (hb : b.IsLorentzian) (hv : b.IsCausal v) {w₁ w₂ : V}
    (hw₁ : w₁ ∈ b.timeCone v) (hw₂ : w₂ ∈ b.timeCone v) : b w₁ w₂ < 0 := by
  rw [mem_timeCone] at hw₁ hw₂
  refine (hb.apply_ne_zero hw₁.1 hw₂.1.isCausal).lt_or_gt.resolve_right fun h ↦ ?_
  -- Otherwise `w₁` and `-w₂` lie in one time cone, on which `v` cannot change sign.
  have h' := (hb.apply_neg_iff_apply_neg hv hw₁.1 (z := -w₂) ?_ ?_).mp hw₁.2
  · simp only [map_neg, neg_lt_zero] at h'
    exact hw₂.2.not_gt h'
  · simpa [isTimelike_iff] using hw₂.1
  · simpa using h

/-- Time cones of causal vectors are closed under addition. -/
theorem add_mem_timeCone (hb : b.IsLorentzian) (hv : b.IsCausal v) {w₁ w₂ : V}
    (hw₁ : w₁ ∈ b.timeCone v) (hw₂ : w₂ ∈ b.timeCone v) : w₁ + w₂ ∈ b.timeCone v := by
  have h₁₂ := hb.apply_neg_of_mem_timeCone hv hw₁ hw₂
  rw [mem_timeCone, isTimelike_iff] at hw₁ hw₂ ⊢
  simp only [map_add, LinearMap.add_apply, hb.isSymm.eq w₂ w₁]
  constructor <;> linarith [hw₁.1, hw₂.1]

/-- **Time cones are convex.** -/
theorem convex_timeCone (hb : b.IsLorentzian) (hv : b.IsCausal v) :
    Convex ℝ (b.timeCone v) :=
  convex_iff_forall_pos.mpr fun _ hw₁ _ hw₂ _ _ ha hb' _ ↦
    hb.add_mem_timeCone hv (smul_mem_timeCone ha hw₁) (smul_mem_timeCone hb' hw₂)

/-- The time cone of a causal vector is nonempty. -/
theorem timeCone_nonempty (hb : b.IsLorentzian) (hv : b.IsCausal v) :
    (b.timeCone v).Nonempty := by
  obtain ⟨t, ht⟩ := hb.exists_apply_self_neg
  rcases (hb.apply_ne_zero (isTimelike_iff.mpr ht) hv).lt_or_gt with h | h
  · exact ⟨t, isTimelike_iff.mpr ht, by rwa [hb.isSymm.eq]⟩
  · exact ⟨-t, by simpa [isTimelike_iff] using ht, by simpa [hb.isSymm.eq v t] using h⟩

/-- **The timelike vectors are the union of two time cones.** For a Lorentzian form and a causal
`v`, every timelike vector lies in the time cone of `v` or in that of `-v`; these are disjoint by
`LinearMap.BilinForm.disjoint_timeCone_neg`. -/
theorem setOf_isTimelike_eq_union (hb : b.IsLorentzian) (hv : b.IsCausal v) :
    {w | b.IsTimelike w} = b.timeCone v ∪ b.timeCone (-v) := by
  ext w
  simp only [mem_ofPred_eq, mem_union, mem_timeCone, map_neg, LinearMap.neg_apply, neg_lt_zero]
  refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
  rw [hb.isSymm.eq v w]
  exact (hb.apply_ne_zero hw hv).lt_or_gt.imp (⟨hw, ·⟩) (⟨hw, ·⟩)

/-- **Two timelike vectors lie in the same time cone exactly when they pair negatively.** -/
theorem timeCone_eq_timeCone_iff (hb : b.IsLorentzian) (hv : b.IsTimelike v)
    (hw : b.IsTimelike w) : b.timeCone v = b.timeCone w ↔ b v w < 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hw' : w ∈ b.timeCone v := h ▸ mem_timeCone_self.mpr hw
    exact hw'.2
  · ext x
    simp only [mem_timeCone, and_congr_right_iff]
    intro hx
    rw [hb.isSymm.eq v x, hb.isSymm.eq w x]
    exact hb.apply_neg_iff_apply_neg hx.isCausal hv hw h

/-- **The time cone of a vector depends only on the cone.** For a Lorentzian form and a vector
`v` with `b v v ≤ 0`, each vector `w` of the time cone of `v` has the same time cone as `v`. -/
theorem timeCone_eq_timeCone_of_mem (hb : b.IsLorentzian) (hv : b v v ≤ 0)
    (hw : w ∈ b.timeCone v) : b.timeCone w = b.timeCone v := by
  replace hv : b.IsCausal v := isCausal_iff.mpr ⟨hv, by rintro rfl; simp at hw⟩
  ext x
  simp only [mem_timeCone, and_congr_right_iff]
  intro hx
  rw [mem_timeCone] at hw
  exact ⟨hb.neg_of_neg_of_neg hv hw.1 hx hw.2,
    fun hvx ↦ hb.apply_neg_of_mem_timeCone hv (mem_timeCone.mpr hw) (mem_timeCone.mpr ⟨hx, hvx⟩)⟩

/-- For a Lorentzian form and a causal `v`, the time cone of a causal `u` is the time cone of `v`
or the time cone of `-v`. -/
theorem timeCone_eq_or_eq_neg (hb : b.IsLorentzian) {u : V} (hu : b.IsCausal u)
    (hv : b.IsCausal v) : b.timeCone u = b.timeCone v ∨ b.timeCone u = b.timeCone (-v) := by
  obtain ⟨t, ht⟩ := hb.timeCone_nonempty hu
  have hvv : b v v ≤ 0 := (isCausal_iff.mp hv).1
  have htu := hb.timeCone_eq_timeCone_of_mem (isCausal_iff.mp hu).1 ht
  have ht' : t ∈ {w | b.IsTimelike w} := (mem_timeCone.mp ht).1
  rw [hb.setOf_isTimelike_eq_union hv] at ht'
  rcases ht' with ht' | ht'
  · exact Or.inl (htu.symm.trans (hb.timeCone_eq_timeCone_of_mem hvv ht'))
  · exact Or.inr (htu.symm.trans (hb.timeCone_eq_timeCone_of_mem (by simpa using hvv) ht'))

/-- **Reverse Cauchy–Schwarz inequality.** For a Lorentzian form and a vector `v` with
`b v v ≤ 0`, every `w` satisfies `b v v * b w w ≤ (b v w) ^ 2`. -/
theorem apply_mul_apply_le_sq (hb : b.IsLorentzian) (hv : b v v ≤ 0) (w : V) :
    b v v * b w w ≤ b v w ^ 2 := by
  rcases hv.lt_or_eq with hv | hv
  · -- `b v w • v - b v v • w` is orthogonal to `v`, so `b` is nonnegative on it.
    have h := hb.apply_self_nonneg_of_apply_eq_zero hv
      (w := b v w • v - b v v • w) (by simp [mul_comm])
    rw [apply_smul_sub_smul_sub_eq, hb.isSymm.eq w v] at h
    nlinarith
  · rw [hv, zero_mul]
    exact sq_nonneg _

/-- **Equality in the reverse Cauchy–Schwarz inequality.** For a Lorentzian form and a timelike
`v`, `b v v * b w w = (b v w) ^ 2` exactly when `w` is a multiple of `v`. -/
theorem apply_mul_apply_eq_sq_iff (hb : b.IsLorentzian) (hv : b.IsTimelike v) :
    b v v * b w w = b v w ^ 2 ↔ w ∈ ℝ ∙ v := by
  rw [isTimelike_iff] at hv
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- `b v w • v - b v v • w` is orthogonal to `v` and isotropic, hence zero.
    have hz := hb.eq_zero_of_apply_eq_zero_of_apply_self_nonpos hv
      (w := b v w • v - b v v • w) (by simp [mul_comm])
      (by rw [apply_smul_sub_smul_sub_eq, hb.isSymm.eq w v, ← sq, h, sub_self, mul_zero])
    rw [sub_eq_zero] at hz
    exact (Submodule.smul_mem_iff _ hv.ne).mp
      (hz ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

/-- **Strict reverse Cauchy–Schwarz inequality.** For a Lorentzian form and a timelike `v`,
`b v v * b w w < (b v w) ^ 2` exactly when `v` and `w` are linearly independent. -/
theorem apply_mul_apply_lt_sq_iff_linearIndependent (hb : b.IsLorentzian)
    (hv : b.IsTimelike v) : b v v * b w w < b v w ^ 2 ↔ LinearIndependent ℝ ![v, w] := by
  rw [LinearIndependent.pair_iff' hv.ne_zero,
    (hb.apply_mul_apply_le_sq (isTimelike_iff.mp hv).le w).lt_iff_ne, ne_eq,
    hb.apply_mul_apply_eq_sq_iff hv, Submodule.mem_span_singleton, not_exists]

/-- For a Lorentzian form, a timelike `v` and `w ≠ 0`, `b v v * b w w < 2 * (b v w) ^ 2`: the
form `b - (2 / b v v) • v^♭ ⊗ v^♭` is positive definite. -/
theorem apply_mul_apply_lt_two_mul_sq (hb : b.IsLorentzian) (hv : b.IsTimelike v) (hw : w ≠ 0) :
    b v v * b w w < 2 * b v w ^ 2 := by
  rw [isTimelike_iff] at hv
  rcases eq_or_ne (b v w) 0 with h | h
  · rw [h]
    nlinarith [hb.apply_self_pos_of_apply_eq_zero hv h hw]
  · nlinarith [hb.apply_mul_apply_le_sq hv.le w, sq_pos_of_ne_zero h]

/-- For a Lorentzian form and `b v v = -1`, the form `b + 2 • v^♭ ⊗ v^♭` is positive definite: it
is the Riemannian metric `h_v` that the unit timelike vector `v` induces. -/
theorem posDef_add_two_smul_linMulLin (hb : b.IsLorentzian) (hv : b v v = -1) :
    (b + (2 : ℝ) • linMulLin (b v) (b v)).toQuadraticMap.PosDef := by
  intro w hw
  have h := hb.apply_mul_apply_lt_two_mul_sq (isTimelike_iff.mpr (by linarith)) hw
  simp only [BilinMap.toQuadraticMap_apply, LinearMap.add_apply, LinearMap.smul_apply,
    linMulLin_apply, smul_eq_mul]
  rw [hv] at h
  nlinarith

/-- **Reverse Cauchy–Schwarz inequality for Lorentzian lengths.** For a Lorentzian form, vectors
`v`, `w` with `b v w ≤ 0` satisfy `√(-b v v) * √(-b w w) ≤ -b v w`. In particular this applies
to causal `v`, `w` in the closure of one time cone. -/
theorem sqrt_mul_sqrt_le_neg_apply (hb : b.IsLorentzian) (hvw : b v w ≤ 0) :
    √(-b v v) * √(-b w w) ≤ -b v w := by
  rcases le_or_gt (b v v) 0 with hv | hv
  · rw [← Real.sqrt_mul (neg_nonneg.mpr hv), ← abs_of_nonpos hvw, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [hb.apply_mul_apply_le_sq hv w])
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith), zero_mul]
    linarith

/-- **The hyperbolic angle.** For a Lorentzian form and timelike `v`, `w` with `b v w ≤ 0`, there
is a unique `φ ≥ 0` with `-b v w = √(-b v v) * √(-b w w) * cosh φ`. -/
theorem exists_unique_neg_apply_eq_mul_cosh (hb : b.IsLorentzian) (hv : b.IsTimelike v)
    (hw : b.IsTimelike w) (hvw : b v w ≤ 0) :
    ∃! φ : ℝ, 0 ≤ φ ∧ -b v w = √(-b v v) * √(-b w w) * Real.cosh φ := by
  rw [isTimelike_iff] at hv hw
  have hpos : 0 < √(-b v v) * √(-b w w) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  have hle : 1 ≤ -b v w / (√(-b v v) * √(-b w w)) :=
    (one_le_div hpos).mpr (hb.sqrt_mul_sqrt_le_neg_apply hvw)
  have heq (φ : ℝ) : -b v w = √(-b v v) * √(-b w w) * Real.cosh φ ↔
      Real.cosh φ = -b v w / (√(-b v v) * √(-b w w)) := by
    rw [eq_div_iff hpos.ne', mul_comm, eq_comm]
  refine ⟨Real.arcosh (-b v w / (√(-b v v) * √(-b w w))),
    ⟨Real.arcosh_nonneg hle, (heq _).mpr (Real.cosh_arcosh hle)⟩, fun φ ⟨hφ, h⟩ ↦ ?_⟩
  rw [← (heq φ).mp h, Real.arcosh_cosh hφ]

/-- **Reverse triangle inequality.** For a Lorentzian form and vectors `v`, `w` with
`b v v ≤ 0`, `b w w ≤ 0` and `b v w ≤ 0` (these hypotheses include causal vectors in the
closure of one time cone), `√(-b v v) + √(-b w w) ≤ √(-b (v + w) (v + w))`. -/
theorem sqrt_add_sqrt_le_sqrt_neg_apply_add (hb : b.IsLorentzian) (hv : b v v ≤ 0)
    (hw : b w w ≤ 0) (hvw : b v w ≤ 0) :
    √(-b v v) + √(-b w w) ≤ √(-b (v + w) (v + w)) := by
  have h := hb.sqrt_mul_sqrt_le_neg_apply hvw
  refine Real.le_sqrt_of_sq_le ?_
  simp only [map_add, LinearMap.add_apply, hb.isSymm.eq w v]
  nlinarith [Real.sq_sqrt (neg_nonneg.mpr hv), Real.sq_sqrt (neg_nonneg.mpr hw)]

/-- **Equality in the reverse triangle inequality.** For a Lorentzian form and timelike `v`, `w`
with `b v w ≤ 0`, `√(-b v v) + √(-b w w) = √(-b (v + w) (v + w))` exactly when `w` is a multiple
of `v`. -/
theorem sqrt_add_sqrt_eq_sqrt_neg_apply_add_iff (hb : b.IsLorentzian) (hv : b.IsTimelike v)
    (hw : b.IsTimelike w) (hvw : b v w ≤ 0) :
    √(-b v v) + √(-b w w) = √(-b (v + w) (v + w)) ↔ w ∈ ℝ ∙ v := by
  rw [← hb.apply_mul_apply_eq_sq_iff hv]
  rw [isTimelike_iff] at hv hw
  have ha := Real.sq_sqrt (neg_nonneg.mpr hv.le)
  have hc := Real.sq_sqrt (neg_nonneg.mpr hw.le)
  have hsum : -b (v + w) (v + w) = -b v v - 2 * b v w - b w w := by
    simp only [map_add, LinearMap.add_apply, hb.isSymm.eq w v]
    ring
  have hprod : (√(-b v v) * √(-b w w)) ^ 2 = b v v * b w w := by
    rw [mul_pow, ha, hc]
    ring
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg (-b v v)) (Real.sqrt_nonneg (-b w w))),
    Real.sqrt_inj (sq_nonneg _) (by linarith), add_sq, ha, hc, hsum, ← hprod]
  have hac := mul_nonneg (Real.sqrt_nonneg (-b v v)) (Real.sqrt_nonneg (-b w w))
  constructor
  · intro h
    rw [show √(-b v v) * √(-b w w) = -b v w by linarith]
    ring
  · intro h
    rw [← neg_sq (b v w), sq_eq_sq₀ hac (by linarith)] at h
    linarith

/-- **Causal vectors in the closure of one time cone pair nonpositively.** For a Lorentzian form
and a timelike `u`, vectors `v`, `w` with `b v v ≤ 0`, `b w w ≤ 0`, `b u v < 0` and `b u w < 0`
satisfy `b v w ≤ 0`. For causal `v`, `w` the hypotheses say that both lie in the closure of the
time cone of `u` (`LinearMap.BilinForm.IsLorentzian.mem_closure_timeCone_iff`). -/
theorem apply_nonpos_of_apply_neg_of_apply_neg (hb : b.IsLorentzian) (hu : b.IsTimelike u)
    (hv : b v v ≤ 0) (hw : b w w ≤ 0) (huv : b u v < 0) (huw : b u w < 0) : b v w ≤ 0 := by
  rw [isTimelike_iff] at hu
  have hneg (d : V) (hd : (-b) d u = 0) : (-b) d d ≤ 0 := by
    have hud : b u d = 0 := by simpa [hb.isSymm.eq d u] using hd
    simpa using hb.apply_self_nonneg_of_apply_eq_zero hu hud
  simpa using apply_nonneg_of_apply_self_nonneg (B := -b) hb.isSymm.neg (h := u)
    (by simpa using hu) hneg (by simpa using hv) (by simpa using hw)
    (by simpa [hb.isSymm.eq v u] using huv.le) (by simpa [hb.isSymm.eq w u] using huw.le)

/-- **The sum of two causal vectors in the closure of one time cone is causal.** For a
Lorentzian form and a timelike `u`, vectors `v`, `w` with `b v v ≤ 0`, `b w w ≤ 0`, `b u v < 0`
and `b u w < 0` have a causal sum. -/
theorem isCausal_add_of_apply_neg_of_apply_neg (hb : b.IsLorentzian) (hu : b.IsTimelike u)
    (hv : b v v ≤ 0) (hw : b w w ≤ 0) (huv : b u v < 0) (huw : b u w < 0) :
    b.IsCausal (v + w) := by
  have hvw := hb.apply_nonpos_of_apply_neg_of_apply_neg hu hv hw huv huw
  have hsum : b u (v + w) < 0 := by
    rw [map_add]
    exact add_neg huv huw
  refine isCausal_iff.mpr ⟨?_, fun h ↦ by simp [h] at hsum⟩
  rw [hb.isSymm.apply_add_self v w]
  linarith

/-- **Adding a causal vector of the closed time cone stays in the time cone.** For a Lorentzian
form and a timelike `u`, a vector `w₁` of the time cone of `u` and a vector `w₂` with
`b w₂ w₂ ≤ 0` and `b u w₂ < 0` have `w₁ + w₂` in the time cone of `u`. -/
theorem add_mem_timeCone_of_apply_neg (hb : b.IsLorentzian) (hu : b.IsTimelike u) {w₁ w₂ : V}
    (hw₁ : w₁ ∈ b.timeCone u) (hw₂ : b w₂ w₂ ≤ 0) (huw₂ : b u w₂ < 0) :
    w₁ + w₂ ∈ b.timeCone u := by
  rw [mem_timeCone] at hw₁
  have hw₂' : b.IsCausal w₂ := isCausal_iff.mpr ⟨hw₂, by rintro rfl; simp at huw₂⟩
  have h₁₂ := hb.neg_of_neg_of_neg hw₂' hu hw₁.1 (by rwa [hb.isSymm.eq]) hw₁.2
  have h₁ := isTimelike_iff.mp hw₁.1
  rw [mem_timeCone, isTimelike_iff, hb.isSymm.apply_add_self w₁ w₂, map_add]
  constructor <;> linarith [hb.isSymm.eq w₂ w₁]

/-- **Orthogonal causal vectors in the closure of one time cone.** For a Lorentzian form, a
timelike `u` and vectors `v`, `w` with `b v v ≤ 0`, `b w w ≤ 0`, `b u v < 0` and `b u w < 0`,
`b v w = 0` exactly when `v` and `w` are null and `w` is a multiple of `v`. -/
theorem apply_eq_zero_iff_of_apply_neg_of_apply_neg (hb : b.IsLorentzian) (hu : b.IsTimelike u)
    (hv : b v v ≤ 0) (hw : b w w ≤ 0) (huv : b u v < 0) (huw : b u w < 0) :
    b v w = 0 ↔ b.IsNull v ∧ b.IsNull w ∧ w ∈ ℝ ∙ v := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv
  have hw0 : w ≠ 0 := by rintro rfl; simp at huw
  refine ⟨fun h ↦ ?_, fun ⟨hv', _, hvw⟩ ↦ ?_⟩
  · -- A timelike vector is orthogonal to no causal vector, so `v` and `w` are null.
    have hvv : b v v = 0 := hv.antisymm <| not_lt.mp fun hv' ↦
      hb.apply_ne_zero (isTimelike_iff.mpr hv') (isCausal_iff.mpr ⟨hw, hw0⟩) h
    have hww : b w w = 0 := hw.antisymm <| not_lt.mp fun hw' ↦
      hb.apply_ne_zero (isTimelike_iff.mpr hw') (isCausal_iff.mpr ⟨hv, hv0⟩)
        (by rw [hb.isSymm.eq, h])
    refine ⟨isNull_iff.mpr ⟨hvv, hv0⟩, isNull_iff.mpr ⟨hww, hw0⟩, ?_⟩
    -- `b u w • v - b u v • w` is orthogonal to `u` and isotropic, hence zero.
    have hz := hb.eq_zero_of_apply_eq_zero_of_apply_self_nonpos (isTimelike_iff.mp hu)
      (w := b u w • v - b u v • w) (by simp [mul_comm]) (by simp [hvv, hww, h, hb.isSymm.eq w v])
    rw [sub_eq_zero] at hz
    exact (Submodule.smul_mem_iff _ huv.ne).mp
      (hz ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvw
    simp [(isNull_iff.mp hv').1]

end IsLorentzian

section Topology

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- On a finite-dimensional Hausdorff topological vector space, the timelike vectors of a bilinear
form form an open set. -/
theorem isOpen_setOf_isTimelike [FiniteDimensional ℝ V] (b : LinearMap.BilinForm ℝ V) :
    IsOpen {w | b.IsTimelike w} := by
  simp only [isTimelike_iff]
  exact isOpen_lt (LinearMap.continuous_apply_self b) continuous_const

/-- On a finite-dimensional Hausdorff topological vector space, time cones are open. -/
theorem isOpen_timeCone [FiniteDimensional ℝ V] (b : LinearMap.BilinForm ℝ V) (v : V) :
    IsOpen (b.timeCone v) :=
  (isOpen_setOf_isTimelike b).inter
    (isOpen_lt (b v).continuous_of_finiteDimensional continuous_const)

/-- **The closure of a time cone.** For a symmetric bilinear form on a finite-dimensional
Hausdorff topological vector space and a timelike `v`, the closure of the time cone of `v`
consists of the vectors `w` with `b w w ≤ 0` and `b v w ≤ 0`. -/
theorem closure_timeCone [FiniteDimensional ℝ V] (hb : b.IsSymm) (hv : b.IsTimelike v) :
    closure (b.timeCone v) = {w | b w w ≤ 0 ∧ b v w ≤ 0} := by
  rw [isTimelike_iff] at hv
  have hsub : b.timeCone v ⊆ {w | b w w ≤ 0 ∧ b v w ≤ 0} := fun w hw ↦
    ⟨(isTimelike_iff.mp hw.1).le, hw.2.le⟩
  refine (closure_minimal hsub ?_).antisymm fun w hw ↦ ?_
  · exact (isClosed_le (LinearMap.continuous_apply_self b) continuous_const).inter
      (isClosed_le (b v).continuous_of_finiteDimensional continuous_const)
  -- `w` is the limit of `w + ε • v ∈ b.timeCone v` as `ε → 0⁺`.
  refine mem_closure_of_tendsto (f := fun ε : ℝ ↦ w + ε • v) (b := 𝓝[>] 0) ?_
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  · exact ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 w
      (by simp)).mono_left nhdsWithin_le_nhds
  · rw [mem_timeCone, isTimelike_iff]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hb.eq w v]
    constructor <;> nlinarith [hw.1, hw.2, mul_pos hε hε]

namespace IsLorentzian

omit [T2Space V] in
/-- **Time cones are connected.** -/
theorem isConnected_timeCone (hb : b.IsLorentzian) (hv : b.IsCausal v) :
    IsConnected (b.timeCone v) :=
  ⟨hb.timeCone_nonempty hv, (hb.convex_timeCone hv).isPreconnected⟩

/-- **The time cones are the connected components of the timelike vectors.** For a Lorentzian
form on a Hausdorff topological vector space and a causal `v`, the connected component of the
timelike vectors containing a vector `w` of the time cone of `v` is that time cone. -/
theorem connectedComponentIn_setOf_isTimelike (hb : b.IsLorentzian) (hv : b.IsCausal v)
    (hw : w ∈ b.timeCone v) : connectedComponentIn {x | b.IsTimelike x} w = b.timeCone v := by
  have := hb.finiteDimensional
  refine Subset.antisymm ?_ ((hb.isConnected_timeCone hv).isPreconnected.subset_connectedComponentIn
    hw fun x hx ↦ hx.1)
  have hsub := connectedComponentIn_subset {x | b.IsTimelike x} w
  rw [hb.setOf_isTimelike_eq_union hv] at hsub ⊢
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_timeCone b v)
    (isOpen_timeCone b (-v)) (b.disjoint_timeCone_neg v) hsub
    ⟨w, mem_connectedComponentIn (Or.inl hw), hw⟩

/-- **The closure of a time cone, on causal vectors.** For a Lorentzian form on a Hausdorff
topological vector space, a timelike `v` and a causal `w`, `w` lies in the closure of the time cone
of `v` exactly when `b v w < 0`. -/
theorem mem_closure_timeCone_iff (hb : b.IsLorentzian) (hv : b.IsTimelike v)
    (hw : b.IsCausal w) : w ∈ closure (b.timeCone v) ↔ b v w < 0 := by
  have := hb.finiteDimensional
  rw [closure_timeCone hb.isSymm hv, mem_ofPred_eq, and_iff_right (isCausal_iff.mp hw).1]
  exact (hb.apply_ne_zero hv hw).le_iff_lt

/-- **A causal vector lies in the closure of exactly one of the two time cones.** For a Lorentzian
form on a Hausdorff topological vector space, a timelike `v` and a causal `w`, `w` lies in the
closure of the time cone of `-v` exactly when it does not lie in that of `v`. -/
theorem mem_closure_timeCone_neg_iff (hb : b.IsLorentzian) (hv : b.IsTimelike v)
    (hw : b.IsCausal w) : w ∈ closure (b.timeCone (-v)) ↔ w ∉ closure (b.timeCone v) := by
  rw [hb.mem_closure_timeCone_iff (by simpa [isTimelike_iff] using hv) hw,
    hb.mem_closure_timeCone_iff hv hw, map_neg, LinearMap.neg_apply, neg_lt_zero, not_lt]
  exact ⟨le_of_lt, fun h ↦ h.lt_of_ne' (hb.apply_ne_zero hv hw)⟩

end IsLorentzian

end Topology

end LinearMap.BilinForm
