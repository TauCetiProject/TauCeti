/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.NumberTheory.GeometryOfNumbers.StarBody.Basic
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# The critical determinant of a star body

The *critical determinant* `Δ(K)` of a star body `K` in a finite-dimensional real normed space
`E` with an additive Haar measure `μ` is the infimum of the covolumes of the discrete full lattices
admissible for `K`, those with no nonzero point in the open sublevel set `{x | K.gauge x < 1}`. It
measures how sparse a lattice must be to avoid `K`: Mahler's theorem says that the infimum is
attained by a *critical lattice* for every star body of finite type, bounded or not. For a body
that is not of finite type the infimum is over the empty set, and `Δ(K)` takes the junk value `0`
(Mahler sets `Δ(K) = ∞`).

For the Euclidean plane, `Δ` of the closed unit disc is `√3 / 2`, attained by the hexagonal
lattice, and for the hyperbolic region `|x y| ≤ 1` it is `√5`, attained by the ring of integers of
`ℚ(√5)` embedded by its two real places; the second value is Hurwitz's theorem on the
approximation of irrationals.

## Main definitions

* `TauCeti.StarBody.criticalDeterminant K μ`: the critical determinant `Δ(K)` of `K` with respect
  to the Haar measure `μ`, which defaults to `volume`.

## Main statements

* `TauCeti.StarBody.criticalDeterminant_le_covolume`: `Δ(K)` is at most the covolume of every
  admissible full lattice.
* `TauCeti.StarBody.le_criticalDeterminant_iff`: for a body of finite type, `c ≤ Δ(K)` exactly
  when `c` bounds the covolumes of all admissible full lattices from below.
* `TauCeti.StarBody.criticalDeterminant_mono`: `K ≤ H` implies `Δ(K) ≤ Δ(H)` when `H` is of finite
  type.
* `TauCeti.StarBody.criticalDeterminant_smul`: `Δ(a • K) = |a|ⁿ Δ(K)` in dimension `n`.
* `TauCeti.StarBody.exists_pos_forall_le_covolume`: the covolumes of the lattices admissible for
  `K` are bounded below by a positive constant, by Minkowski's first theorem for a ball inside `K`.
* `TauCeti.StarBody.criticalDeterminant_pos`: `0 < Δ(K)` for every star body of finite type.

## References

* K. Mahler, *Lattice points in two-dimensional star domains I*, Proc. London Math. Soc. (2) 49
  (1946), 128–157, §§5–6.
* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959, Chapter IV, §1.
-/

public section

open MeasureTheory Metric Module
open scoped Pointwise

namespace TauCeti.StarBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The *critical determinant* `Δ(K)` of a star body `K` with respect to a Haar measure `μ`: the
infimum of the covolumes of the discrete full lattices admissible for `K`. It is `0` when `K` is
not of finite type, the infimum then being over the empty set. -/
noncomputable def criticalDeterminant (K : StarBody E) (μ : Measure E := by volume_tac) : ℝ :=
  sInf {d | ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
    K.IsAdmissible L ∧ ZLattice.covolume L μ = d}

variable {K H : StarBody E} {μ : Measure E}

/-- Unfolding `TauCeti.StarBody.criticalDeterminant`. -/
theorem criticalDeterminant_def (K : StarBody E) (μ : Measure E) :
    K.criticalDeterminant μ = sInf {d | ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), K.IsAdmissible L ∧ ZLattice.covolume L μ = d} := by
  rw [criticalDeterminant]

private theorem bddBelow_covolumes (K : StarBody E) (μ : Measure E) :
    BddBelow {d | ∃ (L : Submodule ℤ E) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      K.IsAdmissible L ∧ ZLattice.covolume L μ = d} :=
  ⟨0, by rintro _ ⟨L, _, _, -, rfl⟩; exact ENNReal.toReal_nonneg⟩

/-- The critical determinant is nonnegative. -/
theorem criticalDeterminant_nonneg (K : StarBody E) (μ : Measure E) :
    0 ≤ K.criticalDeterminant μ := by
  rw [criticalDeterminant_def]
  exact Real.sInf_nonneg (by rintro _ ⟨L, _, _, -, rfl⟩; exact ENNReal.toReal_nonneg)

/-- The critical determinant of a star body that is not of finite type is `0`. -/
theorem criticalDeterminant_of_not_isFiniteType (hK : ¬K.IsFiniteType) :
    K.criticalDeterminant μ = 0 := by
  rw [criticalDeterminant_def]
  convert Real.sInf_empty using 2
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨L, hd, hz, hL, -⟩
  exact hK (isFiniteType_iff.2 ⟨L, hd, hz, hL⟩)

/-- The critical determinant is at most the covolume of every admissible full lattice. -/
theorem criticalDeterminant_le_covolume {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : K.IsAdmissible L) : K.criticalDeterminant μ ≤ ZLattice.covolume L μ := by
  rw [criticalDeterminant_def]
  exact csInf_le (bddBelow_covolumes K μ) ⟨L, inferInstance, inferInstance, hL, rfl⟩

/-- For a star body of finite type, `c ≤ Δ(K)` exactly when `c` is at most the covolume of every
admissible full lattice. -/
theorem le_criticalDeterminant_iff (hK : K.IsFiniteType) {c : ℝ} :
    c ≤ K.criticalDeterminant μ ↔ ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
      K.IsAdmissible L → c ≤ ZLattice.covolume L μ := by
  refine ⟨fun h L _ _ hL ↦ h.trans (criticalDeterminant_le_covolume hL), fun h ↦ ?_⟩
  obtain ⟨L, _, _, hL⟩ := isFiniteType_iff.1 hK
  rw [criticalDeterminant_def]
  refine le_csInf ⟨_, L, inferInstance, inferInstance, hL, rfl⟩ ?_
  rintro _ ⟨M, _, _, hM, rfl⟩
  exact h M hM

/-- **Monotonicity of the critical determinant.** A smaller star body has a smaller critical
determinant, provided the larger one is of finite type. -/
theorem criticalDeterminant_mono (hKH : K ≤ H) (hH : H.IsFiniteType) :
    K.criticalDeterminant μ ≤ H.criticalDeterminant μ :=
  (le_criticalDeterminant_iff hH).2 fun _ _ _ hL ↦ criticalDeterminant_le_covolume (hL.mono hKH)

/-- In a zero-dimensional space, the critical determinant of every star body is the covolume of
the unique lattice. -/
theorem criticalDeterminant_eq_covolume_of_subsingleton [Subsingleton E] (K : StarBody E)
    (μ : Measure E) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    K.criticalDeterminant μ = ZLattice.covolume L μ := by
  have hL : K.IsAdmissible L := isAdmissible_iff.2 fun x _ hx0 ↦ (hx0 (Subsingleton.elim x 0)).elim
  refine le_antisymm (criticalDeterminant_le_covolume hL)
    ((le_criticalDeterminant_iff (isFiniteType_iff.2 ⟨L, inferInstance, inferInstance, hL⟩)).2
      fun M _ _ _ ↦ ?_)
  rw [Subsingleton.elim M L]

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Scaling the critical determinant.** Dilating a star body by `a` multiplies its critical
determinant by `|a| ^ n`, where `n` is the dimension. For `a = 0` and `n > 0` both sides vanish,
the body `0 • K` being the whole space. -/
theorem criticalDeterminant_smul (K : StarBody E) (μ : Measure E) [μ.IsAddHaarMeasure] (a : ℝ) :
    (a • K).criticalDeterminant μ = |a| ^ finrank ℝ E * K.criticalDeterminant μ := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases subsingleton_or_nontrivial E with hE | hE
    · obtain ⟨L, _, _, -⟩ := ZLattice.exists_forall_ne_zero_lt_norm (E := E) 0
      rw [finrank_zero_of_subsingleton, pow_zero, one_mul,
        criticalDeterminant_eq_covolume_of_subsingleton _ μ L,
        criticalDeterminant_eq_covolume_of_subsingleton _ μ L]
    · rw [criticalDeterminant_of_not_isFiniteType (not_isFiniteType_zero_smul K), abs_zero,
        zero_pow finrank_pos.ne', zero_mul]
  have : NeZero a := ⟨ha⟩
  have : NeZero a⁻¹ := ⟨inv_ne_zero ha⟩
  rw [criticalDeterminant_def, criticalDeterminant_def, ← smul_eq_mul,
    ← Real.sInf_smul_of_nonneg (by positivity)]
  congr 1
  ext d
  simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
  constructor
  · -- An `a • K`-admissible lattice is `a • M` for the `K`-admissible lattice `M = a⁻¹ • L`.
    rintro ⟨L, _, _, hL, rfl⟩
    refine ⟨_, ⟨a⁻¹ • L, inferInstance, inferInstance, ?_, rfl⟩, ?_⟩
    · rw [← isAdmissible_smul_iff ha, smul_inv_smul₀ ha]
      exact hL
    · rw [ZLattice.covolume_smul L μ (c := a⁻¹), abs_inv, inv_pow,
        mul_inv_cancel_left₀ (by positivity)]
  · rintro ⟨_, ⟨L, _, _, hL, rfl⟩, rfl⟩
    exact ⟨a • L, inferInstance, inferInstance, (isAdmissible_smul_iff ha).2 hL,
      ZLattice.covolume_smul L μ⟩

/-- **Admissible lattices are not too dense.** The covolumes of the discrete full lattices
admissible for a star body `K` are bounded below by a positive constant. In positive dimension
this is Minkowski's first theorem applied to a ball contained in `{x | K.gauge x < 1}`. -/
theorem exists_pos_forall_le_covolume (K : StarBody E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ c > 0, ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
      K.IsAdmissible L → c ≤ ZLattice.covolume L μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero there is a single lattice.
    obtain ⟨L₀, _, _, -⟩ := ZLattice.exists_forall_ne_zero_lt_norm (E := E) 0
    refine ⟨ZLattice.covolume L₀ μ, ZLattice.covolume_pos L₀ μ, fun L _ _ _ ↦ ?_⟩
    rw [Subsingleton.elim L L₀]
  have := FiniteDimensional.proper_real E
  obtain ⟨ρ, hρ, hL⟩ := K.exists_pos_forall_le_norm_of_isAdmissible
  have hB : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' measure_closedBall_lt_top.ne
  refine ⟨(ρ / 2) ^ finrank ℝ E * μ.real (closedBall (0 : E) 1) / 2 ^ finrank ℝ E, by positivity,
    fun L _ _ hLK ↦ ?_⟩
  -- Minkowski's first theorem would give a nonzero vector of norm at most `ρ / 2 < ρ` otherwise.
  rw [div_le_iff₀' (by positivity)]
  by_contra! h
  obtain ⟨x, hx, hx0, hxρ⟩ :=
    ZLattice.exists_ne_zero_mem_norm_le L μ finrank_pos (by positivity) h.le
  linarith [hL L hLK x hx hx0]

/-- **Positivity of the critical determinant.** A star body of finite type has positive critical
determinant. -/
theorem criticalDeterminant_pos (hK : K.IsFiniteType) (μ : Measure E) [μ.IsAddHaarMeasure] :
    0 < K.criticalDeterminant μ := by
  obtain ⟨c, hc, h⟩ := K.exists_pos_forall_le_covolume μ
  exact hc.trans_le ((le_criticalDeterminant_iff hK).2 h)

end TauCeti.StarBody
