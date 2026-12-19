/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Topology
import TauCeti.LinearAlgebra.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.IntegerSlabs
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Crosspolytope
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Minkowski's second theorem

Let `L` be a full lattice in an `n`-dimensional real normed space `E`, let `μ` be an additive
Haar measure on `E`, and let `K` be a convex set symmetric about the origin. Minkowski's second
theorem bounds the product of the successive minima `λ₀ ≤ ⋯ ≤ λₙ₋₁` of `L` with respect to `K`
from both sides:

```text
2ⁿ / n! · covolume L μ ≤ λ₀ ⋯ λₙ₋₁ · μ K ≤ 2ⁿ · covolume L μ.
```

The lower bound assumes that `K` is a convex body with `0` in its interior. Both bounds are sharp:
weighted cross-polytopes attain the lower one and weighted boxes the upper one.

Since `λ₀ ≤ λᵢ` for every `i` (when `0` is an interior point of `K`, and otherwise `μ K = 0`),
the upper bound strengthens Minkowski's first theorem
`λ₀ⁿ · μ K ≤ 2ⁿ · covolume L μ`, and it is the bound against which the products of the gauges of
short lattice bases (such as fundamental systems of units, or bases of the integer kernel of a
matrix) are measured.

The main statement of the upper bound does not use a successive-minima function. It takes
`ℝ`-independent lattice vectors `a i` and nonnegative numbers `g i` such that every lattice vector
`v` with `gauge K v < g j` lies in the span of `a 0, …, a (j - 1)`. Independent vectors realizing
the successive minima satisfy this with `g = λ`: if `gauge K v < λ_j` and `i ≤ j` is least with
`λ_i > gauge K v`, then `a 0, …, a (i - 1)` and `v` lie in `(gauge K v) • K`, so `v` is in the span
of `a 0, …, a (i - 1)` (`ZLattice.mem_span_image_Iio_of_gauge_lt_successiveMin`). Conversely,
every such `g` satisfies `g j ≤ λ_j`.

## Main results

* `ZLattice.prod_mul_measure_le_two_pow_mul_covolume`:
  `(∏ i, g i) * μ K ≤ 2 ^ n * covolume L μ` for a finite-dimensional ambient space `E`.
* `ZLattice.prod_successiveMin_mul_measure_le_two_pow_mul_covolume`: the classical form
  `λ₀ ⋯ λₙ₋₁ · μ K ≤ 2ⁿ · covolume L μ` for a symmetric convex body `K` (without assuming
  `FiniteDimensional ℝ E`), and its real-valued form
  `ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume`.
* `ZLattice.prod_successiveMin_le_covolume_of_two_pow_finrank_le`: `λ₀ ⋯ λₙ₋₁ ≤ covolume L μ`
  for a symmetric convex body `K` with `2ⁿ ≤ μ K` (which forces `E` to be finite-dimensional).
* `ZLattice.successiveMin_pow_mul_measureReal_le_two_pow_mul_covolume`: Minkowski's first theorem
  on the successive minima, `λ₀ⁿ · μ K ≤ 2ⁿ · covolume L μ`, for a symmetric convex body `K` in
  positive dimension `0 < finrank ℝ E`.
* `ZLattice.successiveMin_sq_le_two_mul_covolume_of_finrank_eq_two`: its planar Euclidean case,
  `λ₀² ≤ 2 · covolume L` for the closed unit ball of a two-dimensional inner product space.
* `ZLattice.exists_ne_zero_mem_norm_le`: the case of the unit ball, as a nonzero lattice vector of
  norm at most `ρ` once `2ⁿ · covolume L μ ≤ ρⁿ · μ (closedBall 0 1)`.
* `Convex.prod_mul_volume_real_le_two_pow`: the upper bound for the integer lattice `ℤⁿ ⊆ ℝⁿ` in
  coordinates. If `K ⊆ ℝⁿ` is convex and symmetric and every integer vector `z` with
  `gauge K z < a i` has `z j = 0` for all `j ≥ i`, then `(∏ i, a i) · vol K ≤ 2ⁿ`.
* `ZLattice.two_pow_div_factorial_mul_covolume_le_prod_mul_measure`: the lower bound
  `2 ^ n / n! * covolume L μ ≤ (∏ i, a i) * μ K` for a basis `b` of lattice vectors with
  `b i ∈ a i • K`.
* `ZLattice.two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measure`: the classical
  lower bound `2ⁿ / n! · covolume L μ ≤ λ₀ ⋯ λₙ₋₁ · μ K` for a symmetric convex body `K` with `0`
  in its interior, and its real-valued form
  `ZLattice.two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measureReal`.

## Proof of the upper bound

Coordinates in a `ℤ`-basis of `L` adapted to the flag spanned by the `a i`
(`ZLattice.exists_basis_span_image_eq_flag`) reduce the statement to `L = ℤⁿ ⊆ ℝⁿ`, with
`span (a 0, …, a (j - 1))` the span of the first `j` coordinate vectors, and to the open convex
set `C = ½ • interior K`, whose volume is `2⁻ⁿ μ K / covolume L μ`
(`ZLattice.volume_image_eq_measure_div_covolume`). The hypothesis says that two points of `g j • C`
whose difference is an integer vector agree in all coordinates from the `j`-th on.

For `m ≤ n`, fold a set `Y ⊆ ℝⁿ` modulo the integer vectors supported on the first `m`
coordinates into the slab where those coordinates lie in `[0, 1)`. Folding all `n` coordinates
gives a subset of the unit cube, of volume at most `1`. Folding no coordinate does nothing. Write
`Vₘ(t)` for the volume of the `m`-fold of `t • C`. Two estimates relate these volumes:

* *unfolding* (`volume_fold_le_fold_succ`): `Vₘ(t) ≤ Vₘ₊₁(t)` when `t ≤ g m`, because the
  translates of the `m`-fold of `t • C` by integer multiples of the `m`-th coordinate vector are
  then pairwise disjoint;
* *dilation* (`ofReal_pow_mul_volume_fold_le_volume_fold_smul`): `ρ ^ (n - m) · Vₘ(t) ≤ Vₘ(ρ t)` for
  `ρ ≥ 1`. On each fibre over the last `n - m` coordinates, `ρ` times a nonempty convex set
  contains a translate of it, and the folded volume of a set is translation invariant.

Chaining them from `V₀(g 0) = g 0 ^ n · vol C` up to `Vₙ(g (n - 1)) ≤ 1` gives
`g 0 ⋯ g (n - 1) · vol C ≤ 1`.

## Proof of the lower bound

Take a basis `b` of `E` made of lattice vectors with `b i ∈ λ_i • K`
(`ZLattice.exists_basis_gauge_eq_successiveMin`). Since `K` is convex and symmetric, it contains
the weighted cross-polytope `{x | ∑ i, λ_i * |b.repr x i| ≤ 1}`
(`Convex.weighted_crosspolytope_subset`), whose measure is `2ⁿ / n! / (λ₀ ⋯ λₙ₋₁)` times the
measure of the fundamental parallelepiped of `b` (`Module.Basis.addHaar_weighted_crosspolytope`).
That parallelepiped is a fundamental domain of the sublattice spanned by `b`, so its measure bounds
the covolume of `L` (`ZLattice.covolume_le_abs_det_mul_measureReal`). The argument works with any
Haar measure directly, without transport to a Euclidean space.

## References

* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959, Chapter VIII.
* H. Davenport, *Minkowski's inequality for the minima associated with a convex body*, Quart. J.
  Math. Oxford **10** (1939), 119–121.
* M. Henk, *Successive minima and lattice points*, Rend. Circ. Mat. Palermo (2) Suppl. **70**
  (2002), 377–384, Theorem 1.3 and §3: <https://arxiv.org/abs/math/0204158>.
* J.-H. Evertse, *Geometry of Numbers*, §2.3, Theorem 2.9 and the proof of its lower bound,
  printed pp.24–27: <https://pub.math.leidenuniv.nl/~evertsejh/dio19-2.pdf>.
-/

public section

open MeasureTheory Module Set Submodule
open scoped Pointwise

namespace ZLattice

/-! ### Folding modulo integer vectors -/

section Fold

/-- The fold of `W ⊆ ℝ^ι` modulo `ℤ^ι` into the unit cube: the points of `[0, 1)^ι` some integer
translate of which lies in `W`. -/
private def foldPi {ι : Type*} (W : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y | (∀ i, y i ∈ Ico (0 : ℝ) 1) ∧ ∃ k : ι → ℤ, (y + fun i ↦ (k i : ℝ)) ∈ W}

private theorem foldPi_mono {ι : Type*} {W W' : Set (ι → ℝ)} (h : W ⊆ W') :
    foldPi W ⊆ foldPi W' :=
  fun _ ⟨hy, k, hk⟩ ↦ ⟨hy, k, h hk⟩

/-- The saturation of `W ⊆ ℝ^ι` under translations by `ℤ^ι`. -/
private def intSaturation {ι : Type*} (W : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y | ∃ k : ι → ℤ, (y + fun i ↦ (k i : ℝ)) ∈ W}

private theorem measurableSet_intSaturation {ι : Type*} [Finite ι] {W : Set (ι → ℝ)}
    (hW : MeasurableSet W) : MeasurableSet (intSaturation W) := by
  have : intSaturation W = ⋃ k : ι → ℤ, (· + fun i ↦ (k i : ℝ)) ⁻¹' W := by
    ext; simp [intSaturation]
  exact this ▸ MeasurableSet.iUnion fun k ↦ measurable_add_const _ hW

private theorem intSaturation_preimage_add {ι : Type*} (W : Set (ι → ℝ)) (c : ι → ℝ) :
    intSaturation ((· + c) ⁻¹' W) = (· + c) ⁻¹' intSaturation W := by
  ext; simp [intSaturation, add_right_comm]

/-- The saturation of a set under `ℤ^ι` is invariant under `ℤ^ι`. -/
private theorem preimage_vadd_intSaturation {ι : Type*} [Finite ι] (W : Set (ι → ℝ))
    (g : (span ℤ (range (Pi.basisFun ℝ ι))).toAddSubgroup) :
    (fun x ↦ g +ᵥ x) ⁻¹' intSaturation W = intSaturation W := by
  obtain ⟨g, hg⟩ := g
  choose z hz using fun i ↦ by simpa using ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ g).1 hg i
  ext x
  simp only [mem_preimage, AddSubgroup.vadd_def, vadd_eq_add, intSaturation, mem_ofPred_eq]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k + z, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k - z, ?_⟩⟩ <;>
  · convert hk using 1
    ext i
    simp [hz]
    ring

variable {ι : Type*} [Fintype ι]

/-- The fold of `W` is its saturation cut by the fundamental domain `[0, 1)^ι` of `ℤ^ι`. -/
private theorem foldPi_eq_intSaturation_inter (W : Set (ι → ℝ)) :
    foldPi W = intSaturation W ∩ ZSpan.fundamentalDomain (Pi.basisFun ℝ ι) := by
  ext; simp [foldPi, intSaturation, ZSpan.fundamentalDomain_pi_basisFun, and_comm]

/-- The fold of a set has the same volume as the fold of any of its translates: both are cut
from one `ℤ^ι`-invariant set by two fundamental domains of `ℤ^ι`. -/
private theorem volume_foldPi_preimage_add {W : Set (ι → ℝ)} (hW : MeasurableSet W)
    (c : ι → ℝ) : volume (foldPi ((· + c) ⁻¹' W)) = volume (foldPi W) := by
  let b := Pi.basisFun ℝ ι
  have : Countable (span ℤ (range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (range b)))
  have hF := ZSpan.isAddFundamentalDomain' b volume
  have h : (· + c) ⁻¹' (intSaturation W ∩ (c +ᵥ ZSpan.fundamentalDomain b)) =
      (· + c) ⁻¹' intSaturation W ∩ ZSpan.fundamentalDomain b := by
    ext; simp [mem_vadd_set_iff_neg_vadd_mem]
  rw [foldPi_eq_intSaturation_inter, foldPi_eq_intSaturation_inter, intSaturation_preimage_add,
    ← h, measure_preimage_add_right, (hF.vadd_of_comm c).measure_set_eq hF
      (measurableSet_intSaturation hW) (preimage_vadd_intSaturation W)]

/-- Dilating a convex set by `ρ ≥ 1` does not decrease the volume of its fold, since the dilate
contains a translate of the set. -/
private theorem volume_foldPi_le_smul {W : Set (ι → ℝ)} (hW : MeasurableSet W)
    (hWc : Convex ℝ W) {ρ : ℝ} (hρ : 1 ≤ ρ) : volume (foldPi W) ≤ volume (foldPi (ρ • W)) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp [foldPi]
  have hρ0 : 0 < ρ := by linarith
  rw [← volume_foldPi_preimage_add hW (-((ρ - 1) • w))]
  refine measure_mono (foldPi_mono fun y hy ↦ ?_)
  rw [mem_smul_set_iff_inv_smul_mem₀ hρ0.ne']
  have := hWc hy hw (inv_nonneg.2 hρ0.le) (sub_nonneg.2 (inv_le_one_of_one_le₀ hρ))
    (add_sub_cancel _ _)
  convert this using 1
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  field_simp
  ring

variable {n : ℕ}

/-- The fold of `Y ⊆ ℝⁿ` modulo the integer vectors supported on the first `m` coordinates, into
the slab where those coordinates lie in `[0, 1)`. -/
private def fold (m : ℕ) (Y : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, (i : ℕ) < m → x i ∈ Ico (0 : ℝ) 1) ∧
    ∃ k : Fin n → ℤ, (∀ i : Fin n, m ≤ (i : ℕ) → k i = 0) ∧ (x + fun i ↦ (k i : ℝ)) ∈ Y}

private theorem fold_zero (Y : Set (Fin n → ℝ)) : fold 0 Y = Y := by
  ext x
  refine ⟨fun ⟨_, k, hk, hx⟩ ↦ ?_, fun hx ↦ ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), 0,
    fun _ _ ↦ rfl, by convert hx; ext; simp⟩⟩
  have : (fun i ↦ (k i : ℝ)) = 0 := funext fun i ↦ by simp [hk i (Nat.zero_le _)]
  simpa [this] using hx

private theorem volume_fold_le_one (Y : Set (Fin n → ℝ)) : volume (fold n Y) ≤ 1 :=
  calc volume (fold n Y) ≤ volume (Set.pi univ fun _ : Fin n ↦ Ico (0 : ℝ) 1) :=
        measure_mono fun _ hx i _ ↦ hx.1 i i.isLt
    _ = 1 := by simp [Real.volume_pi_Ico]

private theorem measurableSet_fold (m : ℕ) {Y : Set (Fin n → ℝ)} (hY : MeasurableSet Y) :
    MeasurableSet (fold m Y) := by
  have : fold m Y = (⋂ i : Fin n, ⋂ (_ : (i : ℕ) < m), (fun x ↦ x i) ⁻¹' Ico (0 : ℝ) 1) ∩
      ⋃ k ∈ {k : Fin n → ℤ | ∀ i : Fin n, m ≤ (i : ℕ) → k i = 0},
        (· + fun i ↦ (k i : ℝ)) ⁻¹' Y := by
    ext x; simp [fold]
  rw [this]
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    measurable_pi_apply i measurableSet_Ico).inter
    (MeasurableSet.biUnion (to_countable _) fun k _ ↦ measurable_add_const _ hY)

/-- The translates of the `j`-fold of `X` by integer multiples of the `j`-th coordinate vector,
cut to the slab `0 ≤ x j < 1`, lie in the `(j + 1)`-fold of `X`. -/
private theorem preimage_add_inter_subset_fold_succ (X : Set (Fin n → ℝ)) {j : ℕ} (hj : j < n)
    (m : ℤ) : (· + (m : ℝ) • Pi.single ⟨j, hj⟩ 1) ⁻¹' fold j X ∩
      {x | x ⟨j, hj⟩ ∈ Ico (0 : ℝ) 1} ⊆ fold (j + 1) X := by
  rintro x ⟨⟨hlt, k, hk, hxk⟩, hxJ⟩
  set J : Fin n := ⟨j, hj⟩
  refine ⟨fun i hi ↦ ?_, k + m • Pi.single J 1, fun i hi ↦ ?_, ?_⟩
  · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | hi
    · have hiJ : i ≠ J := fun h ↦ by simp [h, J] at hi
      simpa [hiJ] using hlt i hi
    · simpa [show i = J from Fin.ext hi] using hxJ
  · have hiJ : i ≠ J := fun h ↦ by simp [h, J] at hi
    simp [hk i (by omega), hiJ]
  · convert hxk using 1
    ext i
    by_cases hi : i = J
    · simp [hi]
      ring
    · simp [hi]

/-- Under the hypothesis of `volume_fold_le_fold_succ`, at most one translate of a point by an
integer multiple of the `j`-th coordinate vector lies in the `j`-fold of `X`. -/
private theorem eq_of_add_smul_single_mem_fold {X : Set (Fin n → ℝ)} {j : ℕ} (hj : j < n)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, (∀ i, ∃ k : ℤ, x i - y i = k) → x ⟨j, hj⟩ = y ⟨j, hj⟩)
    {x : Fin n → ℝ} {m m' : ℤ} (hm : x + (m : ℝ) • Pi.single ⟨j, hj⟩ 1 ∈ fold j X)
    (hm' : x + (m' : ℝ) • Pi.single ⟨j, hj⟩ 1 ∈ fold j X) : m = m' := by
  obtain ⟨-, k, hk, hx⟩ := hm
  obtain ⟨-, k', hk', hx'⟩ := hm'
  have h := hsep _ hx _ hx' fun i ↦
    ⟨(m - m') * (Pi.single ⟨j, hj⟩ (1 : ℤ) : Fin n → ℤ) i + k i - k' i, by
      by_cases hi : i = ⟨j, hj⟩ <;> simp [hi]; ring⟩
  exact_mod_cast (by simpa [hk ⟨j, hj⟩ le_rfl, hk' ⟨j, hj⟩ le_rfl] using h : (m : ℝ) = m')

/-- **Unfolding.** If two points of `X` whose difference is an integer vector have the same
`j`-th coordinate, then folding the `j`-th coordinate as well does not decrease the volume of the
`j`-fold of `X`. -/
private theorem volume_fold_le_fold_succ {X : Set (Fin n → ℝ)} (hX : MeasurableSet X) {j : ℕ}
    (hj : j < n)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, (∀ i, ∃ k : ℤ, x i - y i = k) → x ⟨j, hj⟩ = y ⟨j, hj⟩) :
    volume (fold j X) ≤ volume (fold (j + 1) X) := by
  set J : Fin n := ⟨j, hj⟩
  set e : Fin n → ℝ := Pi.single J 1
  set T := fold j X
  have hT : MeasurableSet T := measurableSet_fold j hX
  let B : ℤ → Set (Fin n → ℝ) := fun m ↦ (· + (m : ℝ) • e) ⁻¹' T ∩ {x | x J ∈ Ico 0 1}
  -- Cut `T` along the integer parts of its `j`-th coordinate and translate the pieces.
  calc volume T = ∑' m : ℤ, volume (T ∩ {x | x J ∈ Ico (m : ℝ) (m + 1)}) :=
        TauCeti.measure_eq_tsum_inter_preimage_Ico (measurable_pi_apply J) hT.nullMeasurableSet
    _ = ∑' m : ℤ, volume (B m) := by
        congr 1
        ext m
        rw [← measure_preimage_add_right volume ((m : ℝ) • e)]
        congr 1
        ext x
        simp [B, e, J, add_comm (m : ℝ)]
    _ = volume (⋃ m, B m) := by
        refine (measure_iUnion (fun m m' hmm' ↦ Set.disjoint_left.2 fun x hx hx' ↦ hmm' ?_)
          fun m ↦ (measurable_add_const _ hT).inter (measurable_pi_apply J measurableSet_Ico)).symm
        exact eq_of_add_smul_single_mem_fold hj hsep hx.1 hx'.1
    _ ≤ volume (fold (j + 1) X) :=
        measure_mono (iUnion_subset fun m ↦ preimage_add_inter_subset_fold_succ X hj m)

/-- The splitting of `ℝⁿ` into its first `m` coordinates and the remaining ones. -/
private abbrev splitEquiv (n m : ℕ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (fun i : Fin n ↦ (i : ℕ) < m)

/-- The fibre of the `m`-fold of `Y` over the last `n - m` coordinates is the full fold of the
fibre of `Y`. -/
private theorem fiber_fold (m : ℕ) (Y : Set (Fin n → ℝ)) (z : {i : Fin n // ¬(i : ℕ) < m} → ℝ) :
    {y | (splitEquiv n m).symm (y, z) ∈ fold m Y} =
      foldPi {y | (splitEquiv n m).symm (y, z) ∈ Y} := by
  ext y
  simp only [fold, foldPi, mem_ofPred_eq]
  constructor
  · rintro ⟨hI, k, hk, hY⟩
    refine ⟨fun i ↦ by simpa [i.property] using hI i.val i.property,
      fun i ↦ k i.val, ?_⟩
    convert hY using 1
    ext i
    by_cases h : (i : ℕ) < m
    · simp [h]
    · simp [h, hk i (not_lt.1 h)]
  · rintro ⟨hI, k, hY⟩
    refine ⟨fun i hi ↦ by simpa [hi] using hI ⟨i, hi⟩,
      fun i ↦ if h : (i : ℕ) < m then k ⟨i, h⟩ else 0, fun i hi ↦ by simp [not_lt.2 hi], ?_⟩
    convert hY using 1
    ext i
    by_cases h : (i : ℕ) < m <;> simp [h]

/-- The linear map dividing the coordinates from the `m`-th on by `ρ`. -/
private noncomputable def shrinkLast (m : ℕ) (ρ : ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' (Matrix.diagonal fun i ↦ if (i : ℕ) < m then 1 else ρ⁻¹)

private theorem shrinkLast_apply (m : ℕ) (ρ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    shrinkLast m ρ x i = if (i : ℕ) < m then x i else ρ⁻¹ * x i := by
  by_cases h : (i : ℕ) < m <;> simp [shrinkLast, Matrix.mulVec_diagonal, h]

private theorem det_shrinkLast (m : ℕ) (ρ : ℝ) :
    LinearMap.det (shrinkLast (n := n) m ρ) = ρ⁻¹ ^ (n - m) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i : Fin n ↦ (i : ℕ) < m
  simp only [Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt, not_lt] at h
  simp [shrinkLast, Finset.prod_ite]
  congr 1
  omega

/-- Shrinking the last `n - m` coordinates commutes with folding the first `m`. -/
private theorem fold_preimage_shrinkLast (m : ℕ) (ρ : ℝ) (X : Set (Fin n → ℝ)) :
    fold m (shrinkLast m ρ ⁻¹' X) = shrinkLast m ρ ⁻¹' fold m X := by
  ext x
  simp only [fold, mem_ofPred_eq, mem_preimage]
  refine and_congr (forall_congr' fun i ↦ imp_congr_right fun hi ↦ by simp [shrinkLast_apply, hi])
    (exists_congr fun k ↦ and_congr_right fun hk ↦ ?_)
  have hshrink : shrinkLast m ρ (x + fun i ↦ (k i : ℝ)) =
      shrinkLast m ρ x + fun i ↦ (k i : ℝ) := by
    ext i
    by_cases h : (i : ℕ) < m
    · simp [shrinkLast_apply, h]
    · simp [shrinkLast_apply, h, hk i (not_lt.1 h)]
  rw [hshrink]

/-- The fibre of `ρ • X` over the last `n - m` coordinates is `ρ` times the fibre of
`shrinkLast m ρ ⁻¹' X`. -/
private theorem fiber_smul (m : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) (X : Set (Fin n → ℝ))
    (z : {i : Fin n // ¬(i : ℕ) < m} → ℝ) :
    {y | (splitEquiv n m).symm (y, z) ∈ ρ • X} =
      ρ • {y | (splitEquiv n m).symm (y, z) ∈ shrinkLast m ρ ⁻¹' X} := by
  ext y
  simp only [mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem₀ hρ, mem_preimage]
  have hshrink : shrinkLast m ρ ((splitEquiv n m).symm (ρ⁻¹ • y, z)) =
      ρ⁻¹ • (splitEquiv n m).symm (y, z) := by
    ext i
    by_cases h : (i : ℕ) < m <;> simp [shrinkLast_apply, h]
  rw [hshrink]

/-- The fibre of a convex set over the last `n - m` coordinates is convex. -/
private theorem convex_fiber {S : Set (Fin n → ℝ)} (hS : Convex ℝ S) (m : ℕ)
    (z : {i : Fin n // ¬(i : ℕ) < m} → ℝ) :
    Convex ℝ {y | (splitEquiv n m).symm (y, z) ∈ S} := by
  intro y hy y' hy' a b ha hb hab
  rw [mem_ofPred_eq]
  convert hS hy hy' ha hb hab using 1
  ext i
  by_cases h : (i : ℕ) < m <;> simp [h, ← add_mul, hab]

/-- **Dilation.** Dilating a convex set by `ρ ≥ 1` multiplies the volume of its `m`-fold by at
least `ρ ^ (n - m)`. Dividing the last `n - m` coordinates by `ρ` multiplies volumes by
`ρ ^ -(n - m)` and commutes with folding, and fibrewise it turns the dilate into `ρ` times a convex
set, whose fold is at least as large. -/
private theorem ofReal_pow_mul_volume_fold_le_volume_fold_smul {X : Set (Fin n → ℝ)}
    (hX : MeasurableSet X) (hXc : Convex ℝ X) (m : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ENNReal.ofReal (ρ ^ (n - m)) * volume (fold m X) ≤ volume (fold m (ρ • X)) := by
  have hρ0 : 0 < ρ := by linarith
  set X' := shrinkLast m ρ ⁻¹' X
  have hX' : MeasurableSet X' := (shrinkLast m ρ).continuous_of_finiteDimensional.measurable hX
  have hvol : volume (fold m X') = ENNReal.ofReal (ρ ^ (n - m)) * volume (fold m X) := by
    rw [fold_preimage_shrinkLast, Measure.addHaar_preimage_linearMap _
      (by simp [det_shrinkLast, hρ0.ne']), det_shrinkLast, inv_pow, inv_inv,
      abs_of_pos (by positivity)]
  -- Compare the folds fibrewise over the last `n - m` coordinates.
  have hsplit := fun S : Set (Fin n → ℝ) ↦ Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm
    (fun _ : Fin n ↦ (volume : Measure ℝ)) (fun i : Fin n ↦ (i : ℕ) < m) (s := S)
  rw [← hvol]
  refine (hsplit _ (measurableSet_fold m hX')).trans_le ((lintegral_mono fun z ↦ ?_).trans_eq
    (hsplit _ (measurableSet_fold m (hX.const_smul₀ ρ))).symm)
  rw [fiber_fold, fiber_fold, fiber_smul m hρ0.ne']
  exact volume_foldPi_le_smul ((splitEquiv n m).symm.measurable.comp measurable_prodMk_right hX')
    (convex_fiber (hXc.linear_preimage _) m z) hρ

end Fold

/-! ### The theorem in coordinates -/

/-- The chain of unfoldings and dilations behind `prod_mul_volume_le_one`: if `0 < t` and
`g i ≤ t` for `i < m`, then the `m`-fold of `t • C` has volume at least
`(∏ i < m, g i) * t ^ (n - m) * vol C`. -/
private theorem prod_mul_pow_mul_volume_le_volume_fold {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : MeasurableSet C) (hCc : Convex ℝ C) (g : ℕ → ℝ) (hg0 : ∀ i < n, 0 < g i)
    (hg : ∀ i j, i ≤ j → j < n → g i ≤ g j)
    (hsep : ∀ j (hj : j < n), ∀ x ∈ g j • C, ∀ y ∈ g j • C, (∀ i, ∃ k : ℤ, x i - y i = k) →
      x ⟨j, hj⟩ = y ⟨j, hj⟩) {m : ℕ} (hm : m ≤ n) {t : ℝ} (ht : 0 < t)
    (hgt : ∀ i < m, g i ≤ t) :
    ENNReal.ofReal ((∏ i ∈ Finset.range m, g i) * t ^ (n - m)) * volume C ≤
      volume (fold m (t • C)) := by
  induction m generalizing t with
  | zero =>
    rw [fold_zero, Measure.addHaar_smul_of_nonneg _ ht.le, finrank_fin_fun]
    simp
  | succ m ih =>
    have hm' : m < n := hm
    have hs : 0 < g m := hg0 m hm'
    have h1 := ofReal_pow_mul_volume_fold_le_volume_fold_smul (hC.const_smul₀ (g m))
      (hCc.smul (g m)) (m + 1)
      ((one_le_div hs).2 (hgt m (Nat.lt_succ_self m)))
    rw [smul_smul, div_mul_cancel₀ t hs.ne'] at h1
    have h2 := volume_fold_le_fold_succ (hC.const_smul₀ (g m)) hm' (hsep m hm')
    have h3 := ih hm'.le hs fun i hi ↦ hg i m hi.le hm'
    calc ENNReal.ofReal ((∏ i ∈ Finset.range (m + 1), g i) * t ^ (n - (m + 1))) * volume C
        = ENNReal.ofReal ((t / g m) ^ (n - (m + 1))) *
            (ENNReal.ofReal ((∏ i ∈ Finset.range m, g i) * g m ^ (n - m)) * volume C) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hpow : n - m = n - (m + 1) + 1 := by omega
          rw [Finset.prod_range_succ, div_pow, hpow, pow_succ]
          field_simp
      _ ≤ _ := (mul_le_mul_right (h3.trans h2) _).trans h1

/-- Minkowski's second theorem for `ℤⁿ ⊆ ℝⁿ`, in the form produced by the coordinates: if two
points of `g j • C` whose difference is an integer vector always have the same `j`-th coordinate,
then `g 0 ⋯ g (n - 1) · vol C ≤ 1`. -/
private theorem prod_mul_volume_le_one {n : ℕ} {C : Set (Fin n → ℝ)} (hC : MeasurableSet C)
    (hCc : Convex ℝ C) (g : ℕ → ℝ) (hg0 : ∀ i < n, 0 < g i)
    (hg : ∀ i j, i ≤ j → j < n → g i ≤ g j)
    (hsep : ∀ j (hj : j < n), ∀ x ∈ g j • C, ∀ y ∈ g j • C, (∀ i, ∃ k : ℤ, x i - y i = k) →
      x ⟨j, hj⟩ = y ⟨j, hj⟩) :
    ENNReal.ofReal (∏ i ∈ Finset.range n, g i) * volume C ≤ 1 := by
  have ht : 0 < ∑ i ∈ Finset.range n, g i + 1 := by
    have := Finset.sum_nonneg fun i (hi : i ∈ Finset.range n) ↦ (hg0 i (by simpa using hi)).le
    linarith
  have := prod_mul_pow_mul_volume_le_volume_fold hC hCc g hg0 hg hsep le_rfl ht fun i hi ↦ by
    have := Finset.single_le_sum (fun j (hj : j ∈ Finset.range n) ↦ (hg0 j (by simpa using hj)).le)
      (Finset.mem_range.2 hi)
    linarith
  simpa using this.trans (volume_fold_le_one _)

/-! ### The general theorem -/

/-- In coordinates `φ` in which `L` is `ℤⁿ`, if the `j`-th coordinate vanishes on every `v ∈ L`
with `gauge K v < t`, then two points of `t • φ '' (½ • interior K)` whose difference is an
integer vector have the same `j`-th coordinate: their difference is `φ w` for some `w ∈ L` with
`gauge K w < t`. -/
private theorem apply_eq_of_mem_smul_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {L : Submodule ℤ E} {K : Set E} (hK : Convex ℝ K)
    (hKs : ∀ x ∈ K, -x ∈ K) (hKabs : Absorbent ℝ K) {n : ℕ} (φ : E ≃ₗ[ℝ] (Fin n → ℝ))
    (hmemL : ∀ v, v ∈ L ↔ ∀ i, φ v i ∈ range ((↑) : ℤ → ℝ)) (j : Fin n) {t : ℝ} (ht : 0 < t)
    (hgap : ∀ v ∈ L, gauge K v < t → φ v j = 0) {x y : Fin n → ℝ}
    (hx : x ∈ t • φ '' ((1 / 2 : ℝ) • interior K))
    (hy : y ∈ t • φ '' ((1 / 2 : ℝ) • interior K)) (hxy : ∀ i, ∃ k : ℤ, x i - y i = k) :
    x j = y j := by
  obtain ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩ := hx
  obtain ⟨_, ⟨_, ⟨u', hu', rfl⟩, rfl⟩, rfl⟩ := hy
  set w : E := (t / 2) • (u - u')
  have hw : φ w = t • φ ((1 / 2 : ℝ) • u) - t • φ ((1 / 2 : ℝ) • u') := by
    simp only [w, map_smul, map_sub, smul_sub, smul_smul]
    ring_nf
  have hwL : w ∈ L := (hmemL w).2 fun i ↦ by
    obtain ⟨k, hk⟩ := hxy i
    exact ⟨k, by rw [hw, Pi.sub_apply, hk]⟩
  have hgauge : gauge K w < t := by
    have h1 := interior_subset_gauge_lt_one K hu
    have h2 := interior_subset_gauge_lt_one K hu'
    have h3 : gauge K (u - u') ≤ gauge K u + gauge K u' := by
      simpa [sub_eq_add_neg, gauge_neg hKs] using gauge_add_le hK hKabs u (-u')
    simp only [mem_ofPred_eq] at h1 h2
    rw [gauge_smul_of_nonneg (by linarith), smul_eq_mul]
    nlinarith
  have := hgap w hwL hgauge
  rwa [hw, Pi.sub_apply, sub_eq_zero] at this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The theorem in coordinates `φ` in which `L` is `ℤⁿ`: if the `j`-th coordinate vanishes on
every `v ∈ L` with `gauge K v < g j`, then `(∏ i, g i) * vol (φ '' (½ • interior K)) ≤ 1`. -/
private theorem prod_mul_volume_image_le_one {L : Submodule ℤ E}
    {K : Set E} (hK : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K) (hKabs : Absorbent ℝ K) {n : ℕ}
    (φ : E ≃ₗ[ℝ] (Fin n → ℝ)) (hmemL : ∀ v, v ∈ L ↔ ∀ i, φ v i ∈ range ((↑) : ℤ → ℝ))
    {g : Fin n → ℝ} (hg0 : ∀ i, 0 < g i) (hg : Monotone g)
    (hgap : ∀ j, ∀ v ∈ L, gauge K v < g j → φ v j = 0) :
    ENNReal.ofReal (∏ i, g i) * volume (φ '' ((1 / 2 : ℝ) • interior K)) ≤ 1 := by
  have := FiniteDimensional.of_injective φ.toLinearMap φ.injective
  have hCopen : IsOpen (φ '' ((1 / 2 : ℝ) • interior K)) :=
    φ.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ (isOpen_interior.smul₀ (by norm_num))
  let g' : ℕ → ℝ := fun i ↦ if h : i < n then g ⟨i, h⟩ else 0
  have hprod : ∏ i ∈ Finset.range n, g' i = ∏ i, g i := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [g', i.isLt]
  rw [← hprod]
  refine prod_mul_volume_le_one hCopen.measurableSet
    ((hK.interior.smul _).linear_image φ.toLinearMap) g' (fun i hi ↦ by simp [g', hi, hg0])
    (fun i j hij hj ↦ ?_) fun j hj x hx y hy hxy ↦ ?_
  · simp only [g', hj, lt_of_le_of_lt hij hj, dite_true]
    exact hg (Fin.mk_le_mk.2 hij)
  · simp only [g', hj, dite_true] at hx hy
    exact apply_eq_of_mem_smul_image hK hKs hKabs φ hmemL _ (hg0 _) (hgap _) hx hy hxy

variable [MeasurableSpace E] [BorelSpace E]

/-- The theorem for the interior of `K`, assuming `0 ∈ interior K`, `0 < g i` and that `g` is
monotone. -/
private theorem prod_mul_measure_interior_le [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} (hK : Convex ℝ K)
    (hKs : ∀ x ∈ K, -x ∈ K) (h0 : (0 : E) ∈ interior K) {n : ℕ} (hn : n = finrank ℝ E)
    {a : Fin n → E} (haL : ∀ i, a i ∈ L) (ha : LinearIndependent ℝ a) {g : Fin n → ℝ}
    (hg0 : ∀ i, 0 < g i) (hg : Monotone g)
    (hgap : ∀ j, ∀ v ∈ L, gauge K v < g j → v ∈ span ℝ (a '' Iio j)) :
    ENNReal.ofReal (∏ i, g i) * μ (interior K) ≤
      2 ^ n * ENNReal.ofReal (ZLattice.covolume L μ) := by
  have hKabs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 h0)
  -- Coordinates from a basis `b` of `L` adapted to the flag spanned by `a`.
  set e := basisOfLinearIndependentOfCardEqFinrank' a ha (by simp [hn])
  have he : ⇑e = a := coe_basisOfLinearIndependentOfCardEqFinrank' ..
  -- The independent family already forces the discrete submodule to span `E`.
  have : IsZLattice ℝ L := by
    refine ⟨eq_top_iff.2 ?_⟩
    rw [← e.span_eq]
    exact span_mono (range_subset_iff.2 (by simpa [he] using haL))
  obtain ⟨b, hb⟩ := exists_basis_span_image_eq_flag e (by simpa [he] using haL)
  set bR := b.ofZLatticeBasis ℝ L
  have hmemL : ∀ v, v ∈ L ↔ ∀ i, bR.equivFun v i ∈ range ((↑) : ℤ → ℝ) := fun v ↦ by
    rw [← b.ofZLatticeBasis_span ℝ L]
    exact bR.mem_span_iff_repr_mem ℤ v
  have core := prod_mul_volume_image_le_one hK hKs hKabs bR.equivFun hmemL hg0 hg
    fun j v hv hlt ↦ equivFun_ofZLatticeBasis_apply_eq_zero hb j (he ▸ hgap j v hv hlt)
  rw [image_smul_set, Measure.addHaar_smul_of_nonneg _ (by norm_num), finrank_fin_fun,
    ZLattice.volume_image_eq_measure_div_covolume L b μ] at core
  -- `core` reads `(∏ g) * (2⁻ⁿ * (μ (interior K) / covolume L μ)) ≤ 1`.
  have hcov : ENNReal.ofReal (ZLattice.covolume L μ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (ZLattice.covolume_pos L μ)).ne'
  -- Divide the goal by `covolume L μ` and by `2 ^ n`.
  rw [← ENNReal.div_le_iff hcov ENNReal.ofReal_ne_top, ← one_mul ((2 : ENNReal) ^ n),
    ← ENNReal.div_le_iff (by simp) (by simp)]
  convert core using 1
  simp [div_eq_mul_inv, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos]
  ring

/-- **Minkowski's second theorem**, upper bound. Let `L` be a `ℤ`-submodule of a finite-dimensional
real normed space `E` of dimension `n`, `μ` a Haar measure on `E`, and `K ⊆ E` convex and symmetric
about `0`. Let `a 0, …, a (n - 1)` be `ℝ`-linearly independent vectors of `L` and
`g 0, …, g (n - 1)` nonnegative numbers such that every `v ∈ L` with `gauge K v < g j` lies in the
span of `a 0, …, a (j - 1)`. Then `(∏ i, g i) * μ K ≤ 2 ^ n * covolume L μ`.
If some `g i` vanishes the bound is trivial. Otherwise, when `K` has nonempty interior, the gap
condition at index `0` (where `g 0 > 0`) makes `L` discrete, and the full independent family then
implies that `L` is a full lattice.

Independent lattice vectors realizing the successive minima `λ₀ ≤ ⋯ ≤ λₙ₋₁` of `L` with respect to
`K` satisfy the hypothesis with `g = λ`, which gives the classical form
`λ₀ ⋯ λₙ₋₁ · μ K ≤ 2ⁿ · covolume L μ`. -/
theorem prod_mul_measure_le_two_pow_mul_covolume [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] {K : Set E}
    (hK : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K) {n : ℕ} (hn : n = finrank ℝ E) {a : Fin n → E}
    (haL : ∀ i, a i ∈ L) (ha : LinearIndependent ℝ a) {g : Fin n → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hgap : ∀ j, ∀ v ∈ L, gauge K v < g j → v ∈ span ℝ (a '' Iio j)) :
    ENNReal.ofReal (∏ i, g i) * μ K ≤ 2 ^ n * ENNReal.ofReal (ZLattice.covolume L μ) := by
  -- Degenerate cases: some `g i` vanishes, or `K` has empty interior and hence measure zero.
  by_cases hgz : ∃ i, g i = 0
  · obtain ⟨i, hi⟩ := hgz
    simp [Finset.prod_eq_zero (Finset.mem_univ i) hi]
  push Not at hgz
  have hKint : μ (interior K) = μ K := measure_interior_of_null_frontier (hK.addHaar_frontier μ)
  rcases (interior K).eq_empty_or_nonempty with hempty | hne
  · simp [← hKint, hempty]
  -- Otherwise `K` is a neighbourhood of `0`, being convex and symmetric.
  have h0 : (0 : E) ∈ interior K := (hK.zero_mem_interior_iff_interior_nonempty hKs).2 hne
  -- The gap condition at index `0` makes `0` isolated in `L`, so `L` is discrete.
  have : DiscreteTopology L := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · have : Subsingleton E := Module.finrank_zero_iff.1 hn.symm
      infer_instance
    refine discreteTopology_of_isOpen_singleton_zero ?_
    have hopen : IsOpen {v : E | gauge K v < g ⟨0, hnpos⟩} :=
      isOpen_lt (continuous_gauge hK (mem_interior_iff_mem_nhds.1 h0)) continuous_const
    convert hopen.preimage (continuous_subtypeVal (p := (· ∈ L))) using 1
    ext v
    simp only [mem_singleton_iff, mem_preimage, mem_ofPred_eq]
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · simp [hv, (hg0 ⟨0, hnpos⟩).lt_of_ne' (hgz _)]
    · have hIio : Iio (⟨0, hnpos⟩ : Fin n) = ∅ := by
        ext i
        simp [Fin.lt_def]
      have h := hgap ⟨0, hnpos⟩ v v.property hv
      rw [hIio, image_empty, span_empty, mem_bot] at h
      exact Subtype.ext h
  -- Replace `g` by its running maximum `G`, which is monotone and still satisfies `hgap`.
  let G : Fin n → ℝ := fun j ↦ (Finset.Iic j).sup' ⟨j, Finset.mem_Iic.2 le_rfl⟩ g
  have hgG : ∀ i, g i ≤ G i := fun i ↦ Finset.le_sup' g (Finset.mem_Iic.2 le_rfl)
  have hG : Monotone G := fun i j hij ↦ Finset.sup'_mono g (Finset.Iic_subset_Iic.2 hij) _
  have hGgap : ∀ j, ∀ v ∈ L, gauge K v < G j → v ∈ span ℝ (a '' Iio j) := fun j v hv hlt ↦ by
    obtain ⟨i, hi, hGi⟩ := Finset.exists_mem_eq_sup' ⟨j, Finset.mem_Iic.2 le_rfl⟩ g
    exact span_mono (image_mono (Iio_subset_Iio (Finset.mem_Iic.1 hi)))
      (hgap i v hv (hGi ▸ hlt))
  rw [← hKint]
  calc ENNReal.ofReal (∏ i, g i) * μ (interior K)
      ≤ ENNReal.ofReal (∏ i, G i) * μ (interior K) := by
        gcongr with i
        exacts [fun i _ ↦ hg0 i, hgG i]
    _ ≤ _ := prod_mul_measure_interior_le L μ hK hKs h0 hn haL ha
      (fun i ↦ ((hg0 i).lt_of_ne' (hgz i)).trans_le (hgG i)) hG hGgap

/-- **Minkowski's second theorem**, upper bound, in terms of the successive minima. For a full
lattice `L` in a real normed space `E`, a Haar measure `μ` on `E`, and a convex body `K` symmetric
about `0`, the successive minima `λ i = successiveMin L K i` satisfy
`λ₀ ⋯ λₙ₋₁ · μ K ≤ 2ⁿ · covolume L μ`, where `n = finrank ℝ E`. If `K` has empty interior or `E`
is infinite-dimensional, then `μ K = 0` and the inequality holds trivially
(`0 ≤ 2ⁿ · covolume L μ`). -/
theorem prod_successiveMin_mul_measure_le_two_pow_mul_covolume (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hKs : ∀ x ∈ K, -x ∈ K) :
    ENNReal.ofReal (∏ i, successiveMin L K i) * μ K ≤
      2 ^ finrank ℝ E * ENNReal.ofReal (ZLattice.covolume L μ) := by
  by_cases hμ : μ K = 0
  · simp [hμ]
  have := μ.finiteDimensional_of_isCompact_measure_ne_zero ℝ K.isCompact hμ
  rcases (interior (K : Set E)).eq_empty_or_nonempty with hK | hK
  · rw [← measure_interior_of_null_frontier (K.convex.addHaar_frontier μ), hK]
    simp
  have hK₀ : (0 : E) ∈ interior (K : Set E) :=
    (K.convex.zero_mem_interior_iff_interior_nonempty hKs).2 hK
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMin L hK₀
  exact prod_mul_measure_le_two_pow_mul_covolume L μ K.convex hKs rfl (fun i ↦ (haL i).1) ha
    (successiveMin_nonneg L K) fun j v hvL hv ↦ mem_span_image_Iio_of_gauge_lt_successiveMin hK₀ ha
      (fun i ↦ (haL i).1) (fun i ↦ (haL i).2.le) hvL hv

/-- **Minkowski's second theorem**, upper bound, in terms of the successive minima and with real
measures: `λ₀ ⋯ λₙ₋₁ · μ.real K ≤ 2ⁿ · covolume L μ`, where `n = finrank ℝ E`. If `K` has empty
interior or `E` is infinite-dimensional, then `μ K = 0` and the inequality holds trivially. -/
theorem prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hKs : ∀ x ∈ K, -x ∈ K) :
    (∏ i, successiveMin L K i) * μ.real K ≤ 2 ^ finrank ℝ E * ZLattice.covolume L μ := by
  have h := ENNReal.toReal_mono (by finiteness)
    (prod_successiveMin_mul_measure_le_two_pow_mul_covolume L μ hKs)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (Finset.prod_nonneg fun i _ ↦ successiveMin_nonneg L K i), ENNReal.toReal_ofReal
    (ZLattice.covolume_nonneg L μ), ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h

/-- **Minkowski's second theorem for bodies of measure at least `2ⁿ`.** For a full lattice `L` in
a real normed space `E`, an additive Haar measure `μ` on `E`, and a convex body `K` symmetric about
`0` with `2ⁿ ≤ μ K` (where `n = finrank ℝ E`), `E` is finite-dimensional and the successive minima
of `L` with respect to `K` satisfy `λ₀ ⋯ λₙ₋₁ ≤ covolume L μ`. This applies, for instance, to the
`n`-dimensional central slices of a cube `[-1, 1]ᴺ`, whose `n`-dimensional volume is at least `2ⁿ`
by Vaaler's theorem. -/
theorem prod_successiveMin_le_covolume_of_two_pow_finrank_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hKs : ∀ x ∈ K, -x ∈ K) (hμK : 2 ^ finrank ℝ E ≤ μ K) :
    ∏ i, successiveMin L K i ≤ ZLattice.covolume L μ := by
  have hμ : μ K ≠ 0 := (lt_of_lt_of_le (by positivity) hμK).ne'
  have := μ.finiteDimensional_of_isCompact_measure_ne_zero ℝ K.isCompact hμ
  rw [← ENNReal.ofReal_le_ofReal_iff (ZLattice.covolume_pos L μ).le,
    ← ENNReal.mul_le_mul_iff_left (pow_ne_zero (finrank ℝ E) two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
  calc ENNReal.ofReal (∏ i, successiveMin L K i) * 2 ^ finrank ℝ E
      ≤ ENNReal.ofReal (∏ i, successiveMin L K i) * μ K := by gcongr
    _ ≤ 2 ^ finrank ℝ E * ENNReal.ofReal (ZLattice.covolume L μ) :=
      prod_successiveMin_mul_measure_le_two_pow_mul_covolume L μ hKs
    _ = ENNReal.ofReal (ZLattice.covolume L μ) * 2 ^ finrank ℝ E := mul_comm _ _

/-- **Minkowski's first theorem on the successive minima.** For a full lattice `L` in a real normed
space `E` of positive dimension `n`, a Haar measure `μ` on `E`, and a convex body `K` symmetric
about `0`, the first successive minimum `λ₀` of `L` with respect to `K` satisfies
`λ₀ⁿ · μ.real K ≤ 2ⁿ · covolume L μ`. It follows from the upper bound of Minkowski's second
theorem, since `λ₀ ≤ λᵢ` for every `i` when `0` is an interior point of `K` (otherwise `K` has
empty interior and `μ.real K = 0`). -/
theorem successiveMin_pow_mul_measureReal_le_two_pow_mul_covolume (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hKs : ∀ x ∈ K, -x ∈ K) (hE : 0 < finrank ℝ E) :
    successiveMin L K ⟨0, hE⟩ ^ finrank ℝ E * μ.real K ≤
      2 ^ finrank ℝ E * ZLattice.covolume L μ := by
  have := Module.finite_of_finrank_pos hE
  refine le_trans ?_ (prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L μ hKs)
  -- If `K` has empty interior, its measure is zero.
  rcases (interior (K : Set E)).eq_empty_or_nonempty with hK | hK
  · rw [measureReal_def, ← measure_interior_of_null_frontier (K.convex.addHaar_frontier μ), hK]
    simp
  have hK₀ : (0 : E) ∈ interior (K : Set E) :=
    (K.convex.zero_mem_interior_iff_interior_nonempty hKs).2 hK
  gcongr
  rw [← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ successiveMin_nonneg L K _)
    fun i _ ↦ monotone_successiveMin L hK₀ (Fin.mk_le_mk.2 i.val.zero_le)

/-- **Minkowski's first theorem in the plane.** For a full lattice `L` in a two-dimensional real
inner product space, the first successive minimum `λ₀` of `L` with respect to the closed unit ball
satisfies `λ₀² ≤ 2 · covolume L`. Minkowski's first theorem gives `π λ₀² ≤ 4 · covolume L`, and
`4 / π ≤ 2`. -/
theorem successiveMin_sq_le_two_mul_covolume_of_finrank_eq_two {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [BorelSpace W] (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L]
    (hW : finrank ℝ W = 2) :
    successiveMin L (ConvexBody.closedUnitBall W) ⟨0, by omega⟩ ^ 2 ≤
      2 * ZLattice.covolume L := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h := successiveMin_pow_mul_measureReal_le_two_pow_mul_covolume L volume
    (K := ConvexBody.closedUnitBall W) (fun x hx ↦ by
      simpa only [← SetLike.mem_coe, ConvexBody.coe_closedUnitBall, Metric.mem_closedBall,
        dist_zero_right, norm_neg] using hx)
    (by omega)
  rw [ConvexBody.coe_closedUnitBall, measureReal_def,
    InnerProductSpace.volume_closedBall_of_dim_even (k := 1) (by omega)] at h
  simp only [hW] at h
  norm_num [Real.pi_pos.le] at h
  nlinarith [Real.two_le_pi,
    sq_nonneg (successiveMin L (ConvexBody.closedUnitBall W) ⟨0, by omega⟩)]

/-- **Minkowski's first theorem for the unit ball.** A full lattice `L` in a real normed space `E`
of positive dimension `n` has a nonzero vector of norm at most `ρ ≥ 0` as soon as
`2ⁿ · covolume L μ ≤ ρⁿ · μ.real (closedBall 0 1)`, for a Haar measure `μ` on `E`. -/
theorem exists_ne_zero_mem_norm_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] (hE : 0 < finrank ℝ E) {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (h : 2 ^ finrank ℝ E * ZLattice.covolume L μ ≤
      ρ ^ finrank ℝ E * μ.real (Metric.closedBall (0 : E) 1)) :
    ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ ≤ ρ := by
  have := Module.finite_of_finrank_pos hE
  have := FiniteDimensional.proper_real E
  set B := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hB : (B : Set E) = Metric.closedBall 0 1 := ConvexBody.coe_closedBall _ _ _
  have hB0 : 0 < μ.real (Metric.closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos μ 0 one_pos).ne' measure_closedBall_lt_top.ne
  have h₁ := successiveMin_pow_mul_measureReal_le_two_pow_mul_covolume L μ (K := B)
    (fun x hx ↦ by
      rw [← SetLike.mem_coe, hB, mem_closedBall_zero_iff] at hx ⊢
      rwa [norm_neg]) hE
  rw [hB] at h₁
  have h₂ : successiveMin L B ⟨0, hE⟩ ≤ ρ :=
    (pow_le_pow_iff_left₀ (successiveMin_nonneg _ _ _) hρ hE.ne').1
      (le_of_mul_le_mul_right (h₁.trans h) hB0)
  obtain ⟨x, hxL, hx0, hxB⟩ := (successiveMin_zero_le_iff L
    (ConvexBody.mem_interior_closedBall_self 0 one_pos) hE hρ).1 h₂
  refine ⟨x, hxL, hx0, ?_⟩
  rwa [hB, smul_unitClosedBall_of_nonneg hρ, mem_closedBall_zero_iff] at hxB

/-! ### The lower bound -/

/-- **Minkowski's second theorem**, lower bound, general form. Let `L` be a discrete `ℤ`-submodule
of an `n`-dimensional real normed space `E`, `μ` a Haar measure on `E`, and `K ⊆ E` convex,
containing `0` and symmetric about it. If `b` is a basis of `E` over `ℝ` made of vectors of `L` and
the nonnegative numbers `a i` satisfy `b i ∈ a i • K`, then `2 ^ n / n! * covolume L μ ≤
(∏ i, a i) * μ K`. The basis already implies that `L` is a full lattice.

A basis attaining the successive minima `λ₀ ≤ ⋯ ≤ λₙ₋₁` of `L` with respect to `K` satisfies the
hypothesis with `a = λ`, which gives the classical form `2ⁿ / n! · covolume L μ ≤
λ₀ ⋯ λₙ₋₁ · μ K`. -/
theorem two_pow_div_factorial_mul_covolume_le_prod_mul_measure (L : Submodule ℤ E)
    [DiscreteTopology L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] {K : Set E}
    (hK : Convex ℝ K) (h0 : (0 : E) ∈ K) (hKs : ∀ x ∈ K, -x ∈ K) {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ E) (hbL : ∀ i, b i ∈ L) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hbK : ∀ i, b i ∈ a i • K) :
    ENNReal.ofReal (2 ^ finrank ℝ E / (finrank ℝ E).factorial * ZLattice.covolume L μ) ≤
      ENNReal.ofReal (∏ i, a i) * μ K := by
  classical
  have := Module.Finite.of_basis b
  -- `hbK` excludes `a i = 0`, since `b i ≠ 0`.
  replace ha : ∀ i, 0 < a i := fun i ↦ (ha i).lt_of_ne fun hz ↦ by
    obtain ⟨x, -, hx⟩ := hbK i
    exact b.ne_zero i (by simpa [← hz] using hx.symm)
  -- The fundamental parallelepiped of `b` bounds the covolume of `L`, the cross-polytope spanned
  -- by the `(a i)⁻¹ • b i` lies in `K`, and the two measures differ by `2 ^ n / n! / ∏ i, a i`.
  have hprod : 0 < ∏ i, a i := Finset.prod_pos fun i _ ↦ ha i
  have hcov : ZLattice.covolume L μ ≤ μ.real (ZSpan.fundamentalDomain b) := by
    simpa [Basis.det_self] using ZLattice.covolume_le_abs_det_mul_measureReal L b hbL b μ
  have hF : μ (ZSpan.fundamentalDomain b) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  calc ENNReal.ofReal (2 ^ finrank ℝ E / (finrank ℝ E).factorial * ZLattice.covolume L μ)
      ≤ ENNReal.ofReal (2 ^ finrank ℝ E / (finrank ℝ E).factorial *
          μ.real (ZSpan.fundamentalDomain b)) := by gcongr
    _ = ENNReal.ofReal (∏ i, a i) * μ {x : E | ∑ i, a i * |b.repr x i| ≤ 1} := by
      rw [b.addHaar_weighted_crosspolytope μ ha, ← finrank_eq_card_basis b, ← ofReal_measureReal hF,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hprod.le]
      congr 1
      field_simp
    _ ≤ ENNReal.ofReal (∏ i, a i) * μ K := by
      gcongr
      exact hK.weighted_crosspolytope_subset h0 hKs b ha hbK

/-- **Minkowski's second theorem**, lower bound, in terms of the successive minima. For a full
lattice `L` in a real normed space `E` of dimension `n`, a Haar measure `μ` on `E`, and a convex
body `K` symmetric about `0` with `0` in its interior, the successive minima
`λ i = successiveMin L K i` satisfy `2ⁿ / n! · covolume L μ ≤ λ₀ ⋯ λₙ₋₁ · μ K`. -/
theorem two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measure (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E)) (hKs : ∀ x ∈ K, -x ∈ K) :
    ENNReal.ofReal (2 ^ finrank ℝ E / (finrank ℝ E).factorial * ZLattice.covolume L μ) ≤
      ENNReal.ofReal (∏ i, successiveMin L K i) * μ K := by
  obtain ⟨b, hbL, -, hbK, -⟩ := exists_basis_gauge_eq_successiveMin L hK
  exact two_pow_div_factorial_mul_covolume_le_prod_mul_measure L μ K.convex (interior_subset hK)
    hKs b hbL (successiveMin_nonneg L K) hbK

/-- **Minkowski's second theorem**, lower bound, in terms of the successive minima and with real
measures: `2ⁿ / n! · covolume L μ ≤ λ₀ ⋯ λₙ₋₁ · μ.real K`. -/
theorem two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measureReal
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E := by volume_tac)
    [μ.IsAddHaarMeasure] {K : ConvexBody E} (hK : 0 ∈ interior (K : Set E))
    (hKs : ∀ x ∈ K, -x ∈ K) :
    2 ^ finrank ℝ E / (finrank ℝ E).factorial * ZLattice.covolume L μ ≤
      (∏ i, successiveMin L K i) * μ.real K := by
  have := FiniteDimensional.of_isCompact_of_nonempty_interior ℝ K.isCompact ⟨0, hK⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    K.isCompact.measure_lt_top.ne)
    (two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measure L μ hK hKs)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (Finset.prod_nonneg fun i _ ↦ successiveMin_nonneg L K i), ENNReal.toReal_ofReal
    (mul_nonneg (by positivity) (ZLattice.covolume_pos L μ).le), ← measureReal_def] at h

end ZLattice

/-! ### The upper bound for the integer lattice in coordinates -/

/-- **Minkowski's second theorem**, upper bound, for the integer lattice `ℤⁿ ⊆ ℝⁿ` in coordinates.
Let `K ⊆ ℝⁿ` be convex and symmetric about `0`, and let `a 0, …, a (n - 1)` be nonnegative numbers
such that every integer vector `z` with `gauge K z < a i` has `z j = 0` for all `j ≥ i`. Then
`(∏ i, a i) · vol K ≤ 2ⁿ`, where `vol K` is the real-valued volume (zero if `K` has infinite
volume). Neither monotonicity of `a` nor `0 ∈ interior K` is assumed. -/
theorem Convex.prod_mul_volume_real_le_two_pow {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    (hKs : ∀ x ∈ K, -x ∈ K) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hgap : ∀ i (z : Fin n → ℤ), gauge K (fun j ↦ (z j : ℝ)) < a i → ∀ j, i ≤ j → z j = 0) :
    (∏ i, a i) * volume.real K ≤ 2 ^ n := by
  -- Apply the general upper bound to the lattice spanned by the standard basis `e`, with the
  -- vectors `e i` and the numbers `a i`.
  set e := Pi.basisFun ℝ (Fin n)
  set L := span ℤ (range e)
  have hcov : ZLattice.covolume L = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume
      (ZSpan.isAddFundamentalDomain e volume), ZSpan.volume_real_fundamentalDomain,
      ← Pi.basisFun_det_apply, Basis.det_self, abs_one]
  have h := ZLattice.prod_mul_measure_le_two_pow_mul_covolume L volume hK hKs
    (finrank_fin_fun ℝ).symm (a := e) (fun i ↦ subset_span (mem_range_self i))
    e.linearIndependent ha fun i v hv hlt ↦ by
      -- The lattice vector `v` has integer coordinates `z`, which vanish from the `i`-th on.
      obtain ⟨z, rfl⟩ : ∃ z : Fin n → ℤ, v = fun j ↦ (z j : ℝ) := by
        choose z hz using fun k ↦ by simpa [e] using (e.mem_span_iff_repr_mem ℤ v).1 hv k
        exact ⟨z, funext fun k ↦ (hz k).symm⟩
      rw [e.mem_span_image]
      intro j hj
      by_contra hji
      exact (Finsupp.mem_support_iff.1 hj) (by simpa [e] using hgap i z hlt j (not_lt.1 hji))
  rw [hcov, ENNReal.ofReal_one, mul_one] at h
  have h' := ENNReal.toReal_mono (by simp) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ ha i),
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← measureReal_def] at h'
