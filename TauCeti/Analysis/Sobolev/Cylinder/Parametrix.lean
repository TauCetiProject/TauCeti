/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Sobolev.Strip.Parametrix

/-!
# Fredholm operators on the cylinder with invertible models at the ends

Let `1 ≤ p < ∞` and let `D ξ = M (ξ, ∂s ξ, ∂t ξ)` be a first-order operator on the cylinder
`ℝ × S¹` with an essentially bounded coefficient field `M`, realized from the Sobolev space
`W^{1,p}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.W1p V p`) to `Lᵖ(ℝ × S¹, W)` by
`TauCeti.jetOperator p stripMeasure`. This file proves that `D` is Fredholm as soon as it is
asymptotic, as `s → -∞` and as `s → +∞`, to operators `Dneg` and `Dpos` with the same principal
part which are invertible from `W^{1,p}` onto `Lᵖ`
(`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`).
The invertibility of `Dneg` and `Dpos` is a hypothesis. The result is designed to apply to the
linearized Floer operator `∂s + J₀ ∂t + S(s, t)` along a Floer trajectory, written in a unitary
frame as a `jetOperator`, with models the stationary cylinder operators `∂s + J₀ (∂t - S±(t))` at
the two asymptotic orbits, once their invertibility is supplied; for `p = 2` this is done in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Parametrix`. For `p > 2`, where elements of `W^{1,p}`
are continuous (`TauCeti.CylinderSobolev.continuousValue`), it is the Fredholm setting in which the
nonlinear Floer section is analysed.

The parametrix is constructed in `TauCeti.Analysis.Sobolev.Strip.Parametrix`, for every space of
sections over the strip which is invariant under multiplication by functions of `s` and satisfies
Rellich's theorem. The test sections of the cylinder are invariant under these multiplications
(`TauCeti.CylinderSobolev.smul_fst_mem_testSection`), and Rellich's theorem is
`TauCeti.CylinderSobolev.isCompactOperator_restrictValue_comp_subtypeL`.

## Main results

* `TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`: a first-order
  operator on the cylinder with the principal part of, and asymptotic to, invertible models at
  both ends is Fredholm on `W^{1,p}`.
* `TauCeti.CylinderSobolev.exists_pos_forall_isFredholm_jetOperator_comp_subtypeL`: the same up to
  a first-order error below a bound that depends only on the models, which may change the
  principal part everywhere by a small amount.
* `TauCeti.CylinderSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero`:
  zeroth-order operators with essentially bounded coefficients vanishing at infinity are compact on
  `W^{1,p}`.
* `TauCeti.CylinderSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero_of_le_or_le`:
  zeroth-order operators with essentially bounded coefficients supported in a band `T₀ < s < T₁` are
  compact on `W^{1,p}`.
* `TauCeti.CylinderSobolev.isFredholm_and_index_eq_of_tendsto_zero`: such a zeroth-order
  perturbation vanishing at infinity preserves the Fredholm property and the index.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm theory of `∂s + J₀ ∂t + S(s, t)` on the
  cylinder.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc. 27
  (1995), 1–33.
* F. V. Atkinson, *The normal solubility of linear equations in normed spaces*, Mat. Sbornik
  N.S. 28 (70) (1951), 3–14.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

open StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Zeroth-order operators with small or compactly supported coefficients -/

section Operator

/-- **Zeroth-order operators with coefficients vanishing at infinity are compact on `W^{1,p}`.**
Let `1 ≤ p < ∞`. If the essentially bounded coefficient field `G` acts on values only,
`G z (0, a, b) = 0`, and tends to zero as `|s| → ∞`, in the sense that for every
`ε > 0` there is `R` with `‖G z‖ ≤ ε` for `|s| > R`, then the operator `ξ ↦ (z ↦ G z (ξ z))`, that
is `(jetOperator p stripMeasure G).comp (W1p V p).subtypeL`, is compact from `W1p V p` to `Lᵖ`. -/
theorem isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero [FiniteDimensional ℝ V]
    [CompleteSpace W] (hp : p ≠ ∞) {G : ℝ × ℝ → V × V × V →L[ℝ] W} (hG : MemLp G ∞ stripMeasure)
    (hval : ∀ᵐ z ∂stripMeasure, ∀ a b : V, G z (0, a, b) = 0)
    (hlim : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < |z.1| → ‖G z‖ ≤ ε) :
    IsCompactOperator ((jetOperator p stripMeasure G).comp (W1p V p).subtypeL) :=
  StripSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero
    (isCompactOperator_restrictValue_comp_subtypeL hp) hG hval hlim

/-- **Zeroth-order operators with coefficients supported in a band are compact on `W^{1,p}`.** Let
`1 ≤ p < ∞`. If the essentially bounded coefficient field `G` acts on values only,
`G z (0, a, b) = 0`, and vanishes for `s ≤ T₀` and for `s ≥ T₁`, then the operator
`ξ ↦ (z ↦ G z (ξ z))`, that is `(jetOperator p stripMeasure G).comp (W1p V p).subtypeL`, is compact
from `W1p V p` to `Lᵖ`. -/
theorem isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero_of_le_or_le
    [FiniteDimensional ℝ V] [CompleteSpace W] (hp : p ≠ ∞) {G : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ stripMeasure)
    (hval : ∀ᵐ z ∂stripMeasure, ∀ a b : V, G z (0, a, b) = 0) {T₀ T₁ : ℝ}
    (hout : ∀ᵐ z ∂stripMeasure, z.1 ≤ T₀ ∨ T₁ ≤ z.1 → G z = 0) :
    IsCompactOperator ((jetOperator p stripMeasure G).comp (W1p V p).subtypeL) := by
  refine isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero hp hG hval fun ε hε ↦
    ⟨max |T₀| |T₁|, ?_⟩
  filter_upwards [hout] with z hz hR
  suffices G z = 0 by simpa [this] using hε.le
  refine hz ?_
  rcases lt_abs.1 hR with h | h
  · exact Or.inr ((le_abs_self T₁).trans ((le_max_right _ _).trans h.le))
  · exact Or.inl (by linarith [neg_abs_le T₀, le_max_left |T₀| |T₁|])

/-- **Zeroth-order perturbations vanishing at infinity preserve the Fredholm index.** Let
`1 ≤ p < ∞`, and let `M` and `M'` be essentially bounded coefficient fields that agree on the
derivatives, `M z (0, a, b) = M' z (0, a, b)`, and whose difference tends to zero as `|s| → ∞`.
If the operator of `M` is Fredholm from `W1p V p` to `Lᵖ`, then so is the operator of `M'`, with
the same index: the difference of the two operators is compact
(`TauCeti.CylinderSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero`). -/
theorem isFredholm_and_index_eq_of_tendsto_zero [FiniteDimensional ℝ V] [CompleteSpace W]
    (hp : p ≠ ∞) {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ stripMeasure)
    (hM' : MemLp M' ∞ stripMeasure)
    (hval : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = M' z (0, a, b))
    (hlim : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < |z.1| → ‖M z - M' z‖ ≤ ε)
    (hF : ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).IsFredholm) :
    ((jetOperator p stripMeasure M').comp (W1p V p).subtypeL).IsFredholm ∧
      ((jetOperator p stripMeasure M').comp (W1p V p).subtypeL).index =
        ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).index := by
  have hG := isCompactOperator_jetOperator_comp_subtypeL_of_tendsto_zero hp (hM'.sub hM)
    (hval.mono fun z hz a b ↦ by rw [Pi.sub_apply, sub_apply, hz, sub_self])
    fun ε hε ↦ (hlim ε hε).imp fun _ h ↦ h.mono fun z hz hzR ↦ by
      rw [Pi.sub_apply, norm_sub_rev]
      exact hz hzR
  rw [show M' = M + (M' - M) from (add_sub_cancel M M').symm, jetOperator_add hM (hM'.sub hM),
    ContinuousLinearMap.add_comp]
  exact ⟨hF.add_of_isCompactOperator hG, ContinuousLinearMap.index_add_of_isCompactOperator hF hG⟩

end Operator

/-! ### Operators with invertible models at the ends -/

/-- **Fredholm property on the cylinder from invertible models at the ends.** Let `1 ≤ p < ∞`,
let `M` be an essentially bounded coefficient field on the cylinder, with first-order operator
`D ξ = M (ξ, ∂s ξ, ∂t ξ)` on `W^{1,p}(ℝ × S¹, V)`, and let `Mneg` and `Mpos` be essentially
bounded coefficient fields whose operators `Dneg` and `Dpos` are invertible from
`W^{1,p}(ℝ × S¹, V)` onto `Lᵖ(ℝ × S¹, W)`. Suppose that `M` has the same principal part as
`Mneg` and `Mpos`, `M z (0, a, b) = Mneg z (0, a, b) = Mpos z (0, a, b)`, and that `M` is
asymptotic to `Mneg` as `s → -∞` and to `Mpos` as `s → +∞`: for every `ε > 0` there is `R` with
`‖M z - Mneg z‖ ≤ ε` for `s < -R` and `‖M z - Mpos z‖ ≤ ε` for `s > R`. Then `D` is Fredholm.

The theorem applies to the linearized Floer operator `∂s + J₀ ∂t + S(s, t)` along a trajectory
once it is written as a `jetOperator` in a unitary frame and the stationary cylinder operators at
the two asymptotic orbits are shown to be invertible on `W^{1,p}`. -/
theorem isFredholm_jetOperator_comp_subtypeL_of_isInvertible [FiniteDimensional ℝ V]
    [CompleteSpace W] (hp : p ≠ ∞) {M Mneg Mpos : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure)
    (hMneg : MemLp Mneg ∞ stripMeasure) (hMpos : MemLp Mpos ∞ stripMeasure)
    (hDneg : ((jetOperator p stripMeasure Mneg).comp (W1p V p).subtypeL).IsInvertible)
    (hDpos : ((jetOperator p stripMeasure Mpos).comp (W1p V p).subtypeL).IsInvertible)
    (hpneg : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = Mneg z (0, a, b))
    (hppos : ∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) = Mpos z (0, a, b))
    (hlimneg : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖M z - Mneg z‖ ≤ ε)
    (hlimpos : ∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖M z - Mpos z‖ ≤ ε) :
    ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).IsFredholm :=
  StripSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible
    (isCompactOperator_restrictValue_comp_subtypeL hp) hM hMneg hMpos hDneg hDpos hpneg hppos
    hlimneg hlimpos

/-- **Fredholm property on the cylinder from invertible models, up to a small first-order
perturbation.** Let `1 ≤ p < ∞` and let `Mneg` and `Mpos` be essentially bounded coefficient
fields whose operators are invertible from `W^{1,p}(ℝ × S¹, V)` onto `Lᵖ(ℝ × S¹, W)`. There is
`ε > 0`, depending only on `Mneg` and `Mpos`, with the following property. Let `M` and `N` be
essentially bounded coefficient fields with `‖N z‖ ≤ ε` almost everywhere, where `N` may act on
the derivatives, such that `M - N` has the principal part of the models and is asymptotic to
`Mneg` as `s → -∞` and to `Mpos` as `s → +∞`, as in
`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`. Then the operator
of `M` is Fredholm on `W^{1,p}`.

The bound does not depend on `M`: the parametrix spliced from the inverses of the models inverts
the operator of `M - N` modulo compact operators, and the operator of `N` adds an error of norm
less than one. So the principal part of `M` may differ from that of the models by a small amount
everywhere, not only far out. -/
theorem exists_pos_forall_isFredholm_jetOperator_comp_subtypeL [FiniteDimensional ℝ V]
    [CompleteSpace W] (hp : p ≠ ∞) {Mneg Mpos : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hMneg : MemLp Mneg ∞ stripMeasure) (hMpos : MemLp Mpos ∞ stripMeasure)
    (hDneg : ((jetOperator p stripMeasure Mneg).comp (W1p V p).subtypeL).IsInvertible)
    (hDpos : ((jetOperator p stripMeasure Mpos).comp (W1p V p).subtypeL).IsInvertible) :
    ∃ ε > 0, ∀ M N : ℝ × ℝ → V × V × V →L[ℝ] W, MemLp M ∞ stripMeasure →
      MemLp N ∞ stripMeasure →
      (∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) - N z (0, a, b) = Mneg z (0, a, b)) →
      (∀ᵐ z ∂stripMeasure, ∀ a b : V, M z (0, a, b) - N z (0, a, b) = Mpos z (0, a, b)) →
      (∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, z.1 < -R → ‖M z - N z - Mneg z‖ ≤ ε) →
      (∀ ε > 0, ∃ R, ∀ᵐ z ∂stripMeasure, R < z.1 → ‖M z - N z - Mpos z‖ ≤ ε) →
      (∀ᵐ z ∂stripMeasure, ‖N z‖ ≤ ε) →
      ((jetOperator p stripMeasure M).comp (W1p V p).subtypeL).IsFredholm :=
  StripSobolev.exists_pos_forall_isFredholm_jetOperator_comp_subtypeL
    (isCompactOperator_restrictValue_comp_subtypeL hp) hMneg hMpos hDneg hDpos

end TauCeti.CylinderSobolev
