/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.Propagation

/-!
# Zero propagation and diagonal operators

Coordinatewise operators have zero propagation even at infinite exponent. Conversely, on
an extended metric space at finite exponent, zero propagation forces an operator to act
coordinatewise. Separation prevents mixing distinct coordinates at distance zero, and the
finite exponent allows recovery of the operator from its matrix blocks.
-/

public section

open scoped ENNReal lp

namespace ContinuousLinearMap

variable {X : Type*} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

open Classical in
/-- An operator preserving each coordinate subspace has zero propagation. -/
theorem propagation_eq_zero_of_single {K : Type*} [NormedField K] [∀ x, NormedSpace K (E x)]
    [PseudoEMetricSpace X] {T : lp E p →L[K] lp E p}
    (hT : ∀ x (v : E x), ∃ w, T (lp.single p x v) = lp.single p x w) :
    T.propagation = 0 := by
  refine nonpos_iff_eq_zero.mp (propagation_le_iff.mpr fun x y v h => ?_)
  obtain ⟨w, hw⟩ := hT x v
  rw [hw]
  exact lp.single_apply_ne _ _ _ (by rintro rfl; simp at h)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [∀ x, NormedSpace 𝕜 (E x)]

/-- A uniformly bounded family of endomorphisms acts with zero propagation. -/
@[simp]
theorem propagation_mapCLM [PseudoEMetricSpace X] (A : ∀ x, E x →L[𝕜] E x)
    {K : ℝ} (hK : 0 ≤ K) (hA : ∀ x, ‖A x‖ ≤ K) :
    (lp.mapCLM p A hK hA).propagation = 0 := by
  classical
  apply propagation_eq_zero_of_single
  intro x v
  rw [lp.mapCLM_single]
  exact ⟨_, rfl⟩

/-- Multiplication by a bounded scalar function has zero propagation. -/
@[simp]
theorem propagation_diagonalCLM [PseudoEMetricSpace X] (d : ℓ^∞(X, 𝕜)) :
    (lp.diagonalCLM (p := p) d).propagation = 0 := by
  classical
  apply propagation_eq_zero_of_single
  intro x v
  rw [lp.diagonalCLM_single]
  exact ⟨_, rfl⟩

/-- At finite exponent the operators of zero propagation are precisely the direct sums
of uniformly bounded endomorphisms of the individual fibres. -/
theorem propagation_eq_zero_iff_exists_mapCLM [EMetricSpace X] (hp : p ≠ ∞)
    (T : lp E p →L[𝕜] lp E p) :
    T.propagation = 0 ↔ ∃ (A : ∀ x, E x →L[𝕜] E x) (hA : ∀ x, ‖A x‖ ≤ ‖T‖),
      T = lp.mapCLM p A (norm_nonneg T) hA := by
  classical
  constructor
  · intro h
    let A := fun x => lp.evalCLM 𝕜 E p x ∘L T ∘L lp.singleContinuousLinearMap 𝕜 E p x
    have hA (x : X) : ‖A x‖ ≤ ‖T‖ := by
      refine opNorm_le_bound _ (norm_nonneg T) fun v => ?_
      have hp' : 0 < p := zero_lt_one.trans_le Fact.out
      change ‖T (lp.single p x v) x‖ ≤ _
      exact (lp.norm_apply_le_norm hp'.ne' _ x).trans
        ((T.le_opNorm _).trans_eq (by rw [lp.norm_single hp']))
    refine ⟨A, hA, (lp.eq_mapCLM_iff ..).mpr fun x => ?_⟩
    ext f
    change T f x = T (lp.single p x (f x)) x
    have hz := (propagation_le_iff_forall_eq_zero hp).mp h.le
      (f - lp.single p x (f x)) x
    rw [← sub_eq_zero, ← Pi.sub_apply, ← FunLike.coe_sub, ← map_sub]
    apply hz
    intro y hy
    obtain rfl := edist_eq_zero.mp (nonpos_iff_eq_zero.mp hy)
    simp
  · rintro ⟨A, hA, heq⟩
    rw [heq]
    exact propagation_mapCLM _ _ _

end ContinuousLinearMap
