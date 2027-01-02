/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Euclidean.Volume.UnitBall
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.Convex.Parallel
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Steiner polynomial and the intrinsic volumes

Let `E` be a real inner product space of finite dimension `d`. For a set `K ⊆ E`, the
**Steiner polynomial** `TauCeti.steinerPolynomial K` is the polynomial of degree at most `d`
interpolating the volume of the outer parallel sets `ε ↦ vol (K + closedBall 0 ε)` at the
`d + 1` nodes `ε = 0, 1, …, d`. The **intrinsic volume** `V_j(K) = TauCeti.intrinsicVolume j K`
is the coefficient of `ε ^ (d - j)` in it, divided by the volume `ω_(d - j)` of the unit ball of
`ℝ ^ (d - j)`, and is `0` for `j > d`. Both are defined for every set, so that the intersection
of two convex bodies, which may be empty, needs no case split. For convex bodies these are the
classical Steiner polynomial and intrinsic volumes. Interpolation is exact for every convex set
by `Convex.steiner_formula` in `TauCeti.Geometry.Euclidean.IntegralGeometry.Steiner`, with
`volume.real` counting infinite volumes as `0`. For nonconvex sets the values may depend on the
nodes and need not agree with the additive extension to polyconvex sets.

Steiner's formula states that for a convex set `K` the parallel volume is a polynomial in
`ε ≥ 0` of degree at most `d`; it is then the Steiner polynomial, and the expansion
`TauCeti.eval_steinerPolynomial` becomes the classical form
`vol (K + closedBall 0 ε) = ∑_{j ≤ d} ε ^ (d - j) ω_(d - j) V_j(K)`. The interpolation form of the
definition makes the following properties direct consequences of the corresponding properties of
volume, without Steiner's formula:

* `TauCeti.intrinsicVolume_top`: `V_d(K)` is the volume of `K`, for every set `K`;
* `TauCeti.exists_intrinsicVolume_eq_sum`: every `V_j` is a fixed linear combination of the
  parallel volumes `vol (K + closedBall 0 i)`, `i = 0, …, d`, for every set `K`;
* `TauCeti.intrinsicVolume_empty`: every `V_j` vanishes on the empty set;
* `TauCeti.steinerPolynomial_image_affineIsometryEquiv`,
  `TauCeti.intrinsicVolume_image_affineIsometryEquiv`: the Steiner polynomial and every `V_j` are
  invariant under affine isometries, for every set;
* `TauCeti.intrinsicVolume_closedBall`: `V_j(B^d) = (d choose j) ω_d / ω_(d - j)`;
* `TauCeti.steinerPolynomial_singleton`, `TauCeti.intrinsicVolume_singleton`: a point has Steiner
  polynomial `ω_d ε ^ d`, so its `V_0` is `1` and its other intrinsic volumes are `0`;
* `TauCeti.IsConvexValuation`, `TauCeti.IsMotionInvariant`: additivity on convex bodies and
  invariance under proper rigid motions;
* `TauCeti.IsMotionInvariant.apply_vadd`: invariance under proper rigid motions includes
  invariance under translations;
* `TauCeti.isConvexValuation_intrinsicVolume`, `TauCeti.isMotionInvariant_intrinsicVolume`:
  every intrinsic volume is an additive, motion-invariant functional on convex bodies;
* `TauCeti.intrinsicVolume_union_add_inter`: every `V_j` is additive,
  `V_j(K ∪ M) + V_j(K ∩ M) = V_j(K) + V_j(M)`, for compact `K` and `M` with convex union, since
  taking outer parallel sets commutes with union and, for such pairs, with intersection
  (`Convex.inter_add_closedBall_zero`).

The characterization `TauCeti.steinerPolynomial_eq_of_eval_eq` identifies the Steiner polynomial
with any polynomial of degree at most `d` that agrees with the parallel volume at the nodes; it is
the step from the polynomiality of the parallel volume to Steiner's formula.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, (14.5)–(14.6),
  p. 600, for the Steiner formula and this normalization of the intrinsic volumes; (14.8),
  p. 601, for the intrinsic volumes of the ball.
* M. Kiderlen, *Introduction into integral geometry and stereology*, in E. Spodarev (ed.),
  *Stochastic Geometry, Spatial Statistics and Random Fields*, Lecture Notes in Mathematics 2068,
  Springer, 2013, (2.2), p. 23.
* The interpolation definition and the volume, invariance and additivity statements were
  previously formalized in the lean-MSSS project (`github.com/bjbraams/lean-MSSS`, file
  `MSSS/StochasticGeometry/IntegralGeometry.lean`). The proofs of
  `steinerPolynomial_closedBall` and `intrinsicVolume_closedBall` below are adapted from that file
  (`intrinsicVolume_ball`), as are the valuation and motion-invariance corollaries.
-/

public section

noncomputable section

open MeasureTheory Metric Module Polynomial Set
open scoped Pointwise

namespace TauCeti

section IntrinsicVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Steiner polynomial** of a set `K` in a real inner product space of dimension `d`: the
polynomial of degree at most `d` interpolating the parallel volume
`ε ↦ vol (K + closedBall 0 ε)` at the nodes `ε = 0, 1, …, d`. For every convex set this polynomial
agrees with the parallel volume at every `ε ≥ 0` by `Convex.steiner_formula`, with `volume.real`
counting infinite volumes as `0`. For nonconvex sets it may depend on the nodes. -/
def steinerPolynomial (K : Set E) : ℝ[X] :=
  Lagrange.interpolate (Finset.range (finrank ℝ E + 1)) (fun i : ℕ ↦ (i : ℝ))
    (fun i ↦ volume.real (K + closedBall (0 : E) i))

theorem steinerPolynomial_def (K : Set E) :
    steinerPolynomial K = Lagrange.interpolate (Finset.range (finrank ℝ E + 1))
      (fun i : ℕ ↦ (i : ℝ)) (fun i ↦ volume.real (K + closedBall (0 : E) i)) :=
  (rfl)

/-- The **intrinsic volume** `V_j(K)` of a set `K` in a real inner product space of dimension `d`:
for `j ≤ d`, the coefficient of `ε ^ (d - j)` in the Steiner polynomial of `K`, divided by the
volume `ω_(d - j)` of the unit ball of `ℝ ^ (d - j)`; for `j > d`, zero. The top one `V_d` is the
volume (`TauCeti.intrinsicVolume_top`), and the Steiner polynomial is
`∑_{j ≤ d} ω_(d - j) V_j(K) X ^ (d - j)` (`TauCeti.steinerPolynomial_eq_sum`). For a convex body
this is the classical intrinsic volume. Under the `volume.real` convention interpolation is exact
for every convex set by `Convex.steiner_formula`. For nonconvex sets the value may depend on the
nodes and need not agree with the additive extension to polyconvex sets. -/
def intrinsicVolume (j : ℕ) (K : Set E) : ℝ :=
  if j ≤ finrank ℝ E then
    (steinerPolynomial K).coeff (finrank ℝ E - j) / (unitBallVolume (finrank ℝ E - j)).toReal
  else 0

theorem intrinsicVolume_def (j : ℕ) (K : Set E) :
    intrinsicVolume j K = if j ≤ finrank ℝ E then
      (steinerPolynomial K).coeff (finrank ℝ E - j) / (unitBallVolume (finrank ℝ E - j)).toReal
    else 0 :=
  (rfl)

/-! ### The Steiner polynomial -/

/-- The interpolation nodes `0, 1, …, d` are distinct. -/
private theorem injOn_natCast_range (d : ℕ) :
    InjOn (fun i : ℕ ↦ (i : ℝ)) (Finset.range (d + 1) : Set ℕ) :=
  Nat.cast_injective.injOn

/-- The Steiner polynomial has degree at most the dimension. -/
theorem degree_steinerPolynomial_le (K : Set E) :
    (steinerPolynomial K).degree ≤ finrank ℝ E := by
  rw [steinerPolynomial_def]
  simpa only [Finset.card_range, Nat.add_sub_cancel] using
    Lagrange.degree_interpolate_le _ (injOn_natCast_range (finrank ℝ E))

/-- The Steiner polynomial has degree at most the dimension. -/
theorem natDegree_steinerPolynomial_le (K : Set E) :
    (steinerPolynomial K).natDegree ≤ finrank ℝ E :=
  natDegree_le_iff_degree_le.2 (degree_steinerPolynomial_le K)

/-- At each node `i ≤ d` the Steiner polynomial takes the value of the parallel volume. -/
theorem eval_steinerPolynomial_natCast (K : Set E) {i : ℕ} (hi : i ≤ finrank ℝ E) :
    (steinerPolynomial K).eval (i : ℝ) = volume.real (K + closedBall (0 : E) i) :=
  Lagrange.eval_interpolate_at_node _ (injOn_natCast_range _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- **Characterization of the Steiner polynomial.** A polynomial of degree at most the dimension
`d` that agrees with the parallel volume `ε ↦ vol (K + closedBall 0 ε)` at `ε = 0, 1, …, d` is the
Steiner polynomial of `K`. -/
theorem steinerPolynomial_eq_of_eval_eq {K : Set E} {p : ℝ[X]} (hp : p.degree ≤ finrank ℝ E)
    (hpK : ∀ i ≤ finrank ℝ E, p.eval (i : ℝ) = volume.real (K + closedBall (0 : E) i)) :
    steinerPolynomial K = p :=
  (Lagrange.eq_interpolate_of_eval_eq _ (injOn_natCast_range _)
    (by rw [Finset.card_range]; exact hp.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
    fun i hi ↦ hpK i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).symm

/-- The Steiner polynomial of the empty set is zero. -/
@[simp]
theorem steinerPolynomial_empty : steinerPolynomial (∅ : Set E) = 0 := by
  simp [steinerPolynomial_def]

/-- The coefficient of `ε ^ (d - j)` in the Steiner polynomial is `ω_(d - j) V_j(K)`. -/
theorem coeff_steinerPolynomial (K : Set E) {j : ℕ} (hj : j ≤ finrank ℝ E) :
    (steinerPolynomial K).coeff (finrank ℝ E - j) =
      (unitBallVolume (finrank ℝ E - j)).toReal * intrinsicVolume j K := by
  rw [intrinsicVolume_def, ite_eq_left hj, mul_div_cancel₀]
  exact ENNReal.toReal_ne_zero.2 ⟨unitBallVolume_ne_zero _, unitBallVolume_ne_top _⟩

/-- The Steiner polynomial in terms of the intrinsic volumes:
`∑_{j ≤ d} ω_(d - j) V_j(K) X ^ (d - j)`. -/
theorem steinerPolynomial_eq_sum (K : Set E) :
    steinerPolynomial K = ∑ j ∈ Finset.range (finrank ℝ E + 1),
      C ((unitBallVolume (finrank ℝ E - j)).toReal * intrinsicVolume j K) *
        X ^ (finrank ℝ E - j) := by
  conv_lhs => rw [(steinerPolynomial K).as_sum_range' (finrank ℝ E + 1)
    (Nat.lt_succ_of_le (natDegree_steinerPolynomial_le K))]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ finrank ℝ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [Nat.add_sub_cancel, ← coeff_steinerPolynomial K hj, C_mul_X_pow_eq_monomial]

/-- The value of the Steiner polynomial at `ε` is
`∑_{j ≤ d} ε ^ (d - j) ω_(d - j) V_j(K)`, the right side of Steiner's formula. -/
theorem eval_steinerPolynomial (K : Set E) (ε : ℝ) :
    (steinerPolynomial K).eval ε = ∑ j ∈ Finset.range (finrank ℝ E + 1),
      ε ^ (finrank ℝ E - j) * (unitBallVolume (finrank ℝ E - j)).toReal * intrinsicVolume j K := by
  rw [steinerPolynomial_eq_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  ring

/-! ### The intrinsic volumes -/

/-- The intrinsic volumes of index above the dimension vanish. -/
theorem intrinsicVolume_eq_zero_of_finrank_lt {j : ℕ} (hj : finrank ℝ E < j) (K : Set E) :
    intrinsicVolume j K = 0 := by
  simp [intrinsicVolume_def, hj.not_ge]

/-- Each intrinsic volume is a fixed linear combination of the parallel volumes at the nodes:
there are coefficients `c i`, depending only on `j` and the dimension `d`, such that
`V_j(K) = ∑_{i ≤ d} c i · vol (K + closedBall 0 i)` for every set `K`. -/
theorem exists_intrinsicVolume_eq_sum (j : ℕ) :
    ∃ c : ℕ → ℝ, ∀ K : Set E, intrinsicVolume j K =
      ∑ i ∈ Finset.range (finrank ℝ E + 1), c i * volume.real (K + closedBall (0 : E) i) := by
  by_cases hj : j ≤ finrank ℝ E
  · refine ⟨fun i ↦ (Lagrange.basis (Finset.range (finrank ℝ E + 1)) (fun i : ℕ ↦ (i : ℝ))
      i).coeff (finrank ℝ E - j) / (unitBallVolume (finrank ℝ E - j)).toReal, fun K ↦ ?_⟩
    rw [intrinsicVolume_def, ite_eq_left hj, steinerPolynomial_def, Lagrange.interpolate_apply,
      finsetSum_coeff, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_C_mul]
    ring
  · exact ⟨0, fun K ↦ by simp [intrinsicVolume_eq_zero_of_finrank_lt (not_le.1 hj)]⟩

/-- The intrinsic volumes of the empty set vanish. -/
@[simp]
theorem intrinsicVolume_empty (j : ℕ) : intrinsicVolume j (∅ : Set E) = 0 := by
  simp [intrinsicVolume_def]

/-- The top intrinsic volume `V_d(K)` is the volume of `K`, for every set `K`. -/
@[simp]
theorem intrinsicVolume_top (K : Set E) : intrinsicVolume (finrank ℝ E) K = volume.real K := by
  have h0 := eval_steinerPolynomial_natCast K (Nat.zero_le (finrank ℝ E))
  simpa [intrinsicVolume_def, coeff_zero_eq_eval_zero] using h0

/-- **Motion invariance of the Steiner polynomial.** The Steiner polynomial is invariant under
affine isometries, for every set. -/
@[simp]
theorem steinerPolynomial_image_affineIsometryEquiv (f : E ≃ᵃⁱ[ℝ] E) (K : Set E) :
    steinerPolynomial (f '' K) = steinerPolynomial K := by
  simp only [steinerPolynomial_def, f.addHaar_real_image_add_closedBall_zero]

/-- **Motion invariance.** The intrinsic volumes are invariant under affine isometries, for every
set. -/
@[simp]
theorem intrinsicVolume_image_affineIsometryEquiv (f : E ≃ᵃⁱ[ℝ] E) (j : ℕ) (K : Set E) :
    intrinsicVolume j (f '' K) = intrinsicVolume j K := by
  rw [intrinsicVolume_def, steinerPolynomial_image_affineIsometryEquiv, intrinsicVolume_def]

/-- **The Steiner polynomial is additive.** For compact `K` and `M` with convex union,
`P_{K ∪ M} + P_{K ∩ M} = P_K + P_M`. -/
theorem steinerPolynomial_union_add_inter {K M : Set E} (hK : IsCompact K) (hM : IsCompact M)
    (hKM : Convex ℝ (K ∪ M)) :
    steinerPolynomial (K ∪ M) + steinerPolynomial (K ∩ M) =
      steinerPolynomial K + steinerPolynomial M := by
  simp only [steinerPolynomial_def, ← map_add]
  refine Lagrange.interpolate_eq_of_values_eq_on _ _ fun i _ ↦ ?_
  have hKi := hK.add (isCompact_closedBall (0 : E) i)
  have hMi := hM.add (isCompact_closedBall (0 : E) i)
  simp only [Pi.add_apply]
  rw [union_add, hKM.inter_add_closedBall_zero hK.isClosed hM.isClosed,
    measureReal_union_add_inter hMi.isClosed.measurableSet hKi.measure_ne_top hMi.measure_ne_top]

/-- **The intrinsic volumes are additive.** For compact `K` and `M` with convex union,
`V_j(K ∪ M) + V_j(K ∩ M) = V_j(K) + V_j(M)`. In particular this holds when `K`, `M` and `K ∪ M`
are convex bodies. -/
theorem intrinsicVolume_union_add_inter {K M : Set E} (hK : IsCompact K) (hM : IsCompact M)
    (hKM : Convex ℝ (K ∪ M)) (j : ℕ) :
    intrinsicVolume j (K ∪ M) + intrinsicVolume j (K ∩ M) =
      intrinsicVolume j K + intrinsicVolume j M := by
  simp only [intrinsicVolume_def]
  split_ifs
  · rw [← add_div, ← add_div, ← coeff_add, ← coeff_add,
      steinerPolynomial_union_add_inter hK hM hKM]
  · simp

/-- The Steiner polynomial of the closed unit ball is `ω_d (ε + 1)^d`, where
`d = finrank ℝ E`. -/
theorem steinerPolynomial_closedBall :
    steinerPolynomial (closedBall (0 : E) 1) =
      C (unitBallVolume (finrank ℝ E)).toReal * (X + 1) ^ finrank ℝ E := by
  apply steinerPolynomial_eq_of_eval_eq
  · apply degree_le_natDegree.trans
    exact_mod_cast (natDegree_C_mul_le _ _).trans
      (by simpa only [C_1] using
        (natDegree_pow_X_add_C (R := ℝ) (finrank ℝ E) 1).le)
  · intro i _
    rw [closedBall_add_closedBall zero_le_one (Nat.cast_nonneg i), zero_add,
      measureReal_def, volume_closedBall_eq_unitBallVolume_mul _ (by positivity)]
    simp [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (i : ℝ) + 1), add_comm]

/-- The intrinsic volumes of the closed unit ball: `V_j(B^d) = (d choose j) ω_d / ω_(d - j)`,
where `d = finrank ℝ E`. For `j > d` both sides are `0`. -/
theorem intrinsicVolume_closedBall (j : ℕ) :
    intrinsicVolume j (closedBall (0 : E) 1) =
      (finrank ℝ E).choose j * (unitBallVolume (finrank ℝ E)).toReal /
        (unitBallVolume (finrank ℝ E - j)).toReal := by
  rcases le_or_gt j (finrank ℝ E) with hj | hj
  · rw [intrinsicVolume_def, ite_eq_left hj, steinerPolynomial_closedBall, coeff_C_mul,
      coeff_X_add_one_pow, Nat.choose_symm hj, mul_comm]
  · rw [intrinsicVolume_eq_zero_of_finrank_lt hj, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero,
      zero_mul, zero_div]

/-- The Steiner polynomial of a point is `ω_d ε ^ d`, where `d = finrank ℝ E`. -/
@[simp]
theorem steinerPolynomial_singleton (x : E) :
    steinerPolynomial {x} = C (unitBallVolume (finrank ℝ E)).toReal * X ^ finrank ℝ E := by
  refine steinerPolynomial_eq_of_eval_eq (degree_C_mul_X_pow_le _ _) fun i _ ↦ ?_
  rw [singleton_add_closedBall, add_zero, measureReal_def,
    volume_closedBall_eq_unitBallVolume_mul _ i.cast_nonneg]
  simp [ENNReal.toReal_mul]

/-- The intrinsic volumes of a point: `V_0 = 1`, and `V_j = 0` for `j ≠ 0`. -/
@[simp]
theorem intrinsicVolume_singleton (j : ℕ) (x : E) :
    intrinsicVolume j {x} = if j = 0 then 1 else 0 := by
  rcases le_or_gt j (finrank ℝ E) with hj | hj
  · have hω : (unitBallVolume (finrank ℝ E)).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨unitBallVolume_ne_zero _, unitBallVolume_ne_top _⟩
    have hiff : finrank ℝ E - j = finrank ℝ E ↔ j = 0 := by lia
    rw [intrinsicVolume_def, ite_eq_left hj, steinerPolynomial_singleton, coeff_C_mul_X_pow]
    simp only [hiff]
    split_ifs with h
    · rw [h, Nat.sub_zero, div_self hω]
    · rw [zero_div]
  · rw [intrinsicVolume_eq_zero_of_finrank_lt hj, ite_eq_right (Nat.ne_zero_of_lt hj)]

end IntrinsicVolume

section Valuation

variable {E : Type*}

/-- A functional `φ` on sets is *additive on convex bodies*, a convex valuation, if
`φ (K ∪ M) + φ (K ∩ M) = φ K + φ M` whenever `K`, `M` and `K ∪ M` are compact and convex. -/
def IsConvexValuation [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (φ : Set E → ℝ) :
    Prop :=
  ∀ K M, IsCompact K → Convex ℝ K → IsCompact M → Convex ℝ M → Convex ℝ (K ∪ M) →
    φ (K ∪ M) + φ (K ∩ M) = φ K + φ M

/-- A functional `φ` on sets is *invariant under proper rigid motions* on convex bodies if
`φ (f '' K) = φ K` for every compact convex `K` and every affine isometry `f` whose linear part
has determinant `1`. -/
def IsMotionInvariant [SeminormedAddCommGroup E] [NormedSpace ℝ E] (φ : Set E → ℝ) : Prop :=
  ∀ f : E ≃ᵃⁱ[ℝ] E, LinearMap.det (f.linear : E →ₗ[ℝ] E) = 1 →
    ∀ K, IsCompact K → Convex ℝ K → φ (f '' K) = φ K

theorem isConvexValuation_def [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {φ : Set E → ℝ} :
    IsConvexValuation φ ↔ ∀ K M, IsCompact K → Convex ℝ K → IsCompact M → Convex ℝ M →
      Convex ℝ (K ∪ M) → φ (K ∪ M) + φ (K ∩ M) = φ K + φ M :=
  Iff.rfl

/-- **A valuation on the two sides of a hyperplane.** For an additive functional `φ` on convex
bodies, a compact convex set `K`, a continuous linear functional `f` and a real number `t`, the
values of `φ` on the parts of `K` where `t ≤ f` and where `f ≤ t` add up to `φ K` plus the value on
the section `f = t`. -/
theorem IsConvexValuation.apply_inter_halfSpace_add [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {φ : Set E → ℝ} (hφ : IsConvexValuation φ) {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) (f : StrongDual ℝ E) (t : ℝ) :
    φ (K ∩ {x | t ≤ f x}) + φ (K ∩ {x | f x ≤ t}) = φ K + φ (K ∩ {x | f x = t}) := by
  have h := isConvexValuation_def.1 hφ (K ∩ {x | t ≤ f x}) (K ∩ {x | f x ≤ t})
    (hK.inter_right (isClosed_le continuous_const f.continuous))
    (hKc.inter (convex_halfSpace_ge f.isLinear t))
    (hK.inter_right (isClosed_le f.continuous continuous_const))
    (hKc.inter (convex_halfSpace_le f.isLinear t))
  have hU : K ∩ {x | t ≤ f x} ∪ K ∩ {x | f x ≤ t} = K := by
    rw [← inter_union_distrib_left, inter_eq_left]
    exact fun x _ ↦ le_total t (f x)
  have hI : K ∩ {x | t ≤ f x} ∩ (K ∩ {x | f x ≤ t}) = K ∩ {x | f x = t} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, le_antisymm_iff (a := f x)]
    tauto
  rw [hU, hI] at h
  exact (h hKc).symm

theorem isMotionInvariant_def [SeminormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ} :
    IsMotionInvariant φ ↔ ∀ f : E ≃ᵃⁱ[ℝ] E, LinearMap.det (f.linear : E →ₗ[ℝ] E) = 1 →
      ∀ K, IsCompact K → Convex ℝ K → φ (f '' K) = φ K :=
  Iff.rfl

/-- A functional invariant under proper rigid motions on convex bodies is invariant under
translations: `φ (x +ᵥ K) = φ K` for every compact convex `K`. -/
theorem IsMotionInvariant.apply_vadd [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Set E → ℝ} (hφ : IsMotionInvariant φ) (x : E) {K : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) : φ (x +ᵥ K) = φ K := by
  have := isMotionInvariant_def.1 hφ (AffineIsometryEquiv.constVAdd ℝ E x)
    (by
      rw [AffineIsometryEquiv.linear_eq_linear_isometry,
        AffineIsometryEquiv.linearIsometryEquiv_constVAdd, LinearIsometryEquiv.toLinearEquiv_refl,
        LinearEquiv.refl_toLinearMap, LinearMap.det_id]) K hK hKc
  rwa [AffineIsometryEquiv.coe_constVAdd, image_vadd] at this

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every intrinsic volume is additive on convex bodies. -/
theorem isConvexValuation_intrinsicVolume (j : ℕ) :
    IsConvexValuation (intrinsicVolume (E := E) j) := by
  intro K M hK _ hM _ hKM
  exact intrinsicVolume_union_add_inter hK hM hKM j

/-- Every intrinsic volume is invariant under proper rigid motions on convex bodies. -/
theorem isMotionInvariant_intrinsicVolume (j : ℕ) :
    IsMotionInvariant (intrinsicVolume (E := E) j) :=
  fun f _ K _ _ ↦ intrinsicVolume_image_affineIsometryEquiv f j K

end Valuation

end TauCeti
