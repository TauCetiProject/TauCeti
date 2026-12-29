/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FourManifold.Basic
public import TauCeti.AlgebraicTopology.Singular.Transfer.BettiNumber
public import TauCeti.Topology.Covering.Proper

/-!
# The middle Betti number of a finite cover of closed four-manifolds

Let `p : X → Y` be a covering map all of whose fibres have `d` points, between connected closed
four-manifolds with fundamental classes over a field `k`, with base of finite CW type.
Euler multiplicativity
`χ(X) = d * χ(Y)` and the formula `χ = 2 - 2 * b₁ + b₂` give the integral identity
`b₂(X) - 2 * b₁(X) = d * (b₂(Y) - 2 * b₁(Y)) + 2 * (d - 1)` (`IsCoveringMap.middleBetti_eq`).
Compactness and Hausdorffness of `X`, finiteness of the fibres, surjectivity of `p`, connectedness
and the charts of `Y` are all derived.

When `d` is nonzero in `k` and `H₁(X; k)` is finite-dimensional, the homological transfer is
injective, so vanishing first Betti number descends (`IsCoveringMap.bettiNumber_eq_zero`). With
two sheets and `2 ≠ 0` in `k`, source Euler
characteristic 24 and source first Betti number zero, the base has second Betti number 10
(`IsCoveringMap.bettiNumber_two_eq_ten_of_doubleCover`). No deck action or regularity is assumed.

The explicit Enriques model and its source invariants, and the integral lattice parity,
unimodularity and signature, remain independent inputs.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapters 20–21, pp. 152, 165.
* A. Hatcher, *Algebraic Topology*, Theorem 2.44 and Section 3.G, pp. 321–322.
* I. Dolgachev, *A Brief Introduction to Enriques Surfaces*, arXiv:1412.7744v2, pp. 6, 8–9.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module TauCeti

universe u

namespace IsCoveringMap

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [FiniteCWType Y]
  {k : Type u} [Field k] {p : X → Y}
  {μY : ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of k k) 4 : ModuleCat k)}

/-- **The middle Betti comparison for a finite cover of closed four-manifolds.** Let `X` be a
connected four-manifold with a fundamental class over a field `k`, let `Y` be a Hausdorff space
of finite CW type with a fundamental class over `k`, and let `p : X → Y` be a covering map all of
whose fibres have `d` points. Then
`b₂(X) - 2 * b₁(X) = d * (b₂(Y) - 2 * b₁(Y)) + 2 * (d - 1)` in the integers. The charts of `Y`
are pushed forward from `X` along `p`, and no condition on the characteristic of `k` is needed. -/
theorem middleBetti_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [ConnectedSpace X]
    {μX : ((TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of k k) 4 : ModuleCat k)}
    (hp : IsCoveringMap p) {d : ℕ} (hd : ∀ y, Nat.card ↥(p ⁻¹' {y}) = d)
    (hX : IsFundamentalClass μX) (hY : IsFundamentalClass μY) (hE : finrank ℝ E = 4) :
    (bettiNumber k X 2 : ℤ) - 2 * bettiNumber k X 1 =
      d * ((bettiNumber k Y 2 : ℤ) - 2 * bettiNumber k Y 1) + 2 * ((d : ℤ) - 1) := by
  have : T2Space X := hp.t2Space
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have : CompactSpace X := hX.compactSpace hE
  have hfin := hp.isProperMap_iff_finite_fiber.mp hp.continuous.isProperMap
  have hdpos : 0 < d := by
    let x : X := Classical.arbitrary X
    have : Nonempty ↥(p ⁻¹' {p x}) := ⟨⟨x, rfl⟩⟩
    rw [← hd (p x)]
    exact Nat.card_pos
  have hsurj : Function.Surjective p := fun y ↦ by
    obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp ((hd y).symm ▸ hdpos)).1
    exact ⟨x, hx⟩
  have : ConnectedSpace Y := hsurj.connectedSpace hp.continuous
  let : ChartedSpace E Y := hp.isLocalHomeomorph.chartedSpace hsurj
  have := hp.finiteCWType hfin
  have hχ := eulerChar_eq_mul_of_isCoveringMap hp hfin hd
  rw [hX.eulerChar_eq_two_sub_two_mul_bettiNumber_one_add_bettiNumber_two hE,
    hY.eulerChar_eq_two_sub_two_mul_bettiNumber_one_add_bettiNumber_two (E := E) hE] at hχ
  linear_combination hχ

/-- **A two-sheeted cover with source Euler characteristic 24 and first Betti number zero has
base second Betti number 10.** Let `Y` be a connected Hausdorff four-manifold of finite CW type
with a fundamental class over a field `k` of characteristic different from 2, and let
`p : X → Y` be a covering map all of whose fibres have two points. If `χ(X) = 24` and
`b₁(X; k) = 0`, then `b₁(Y; k) = 0` and `b₂(Y; k) = 10`. The source values are hypotheses, not
an implicit claim to have constructed the Enriques model. -/
theorem bettiNumber_two_eq_ten_of_doubleCover {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ChartedSpace F Y] [ConnectedSpace Y] (hp : IsCoveringMap p)
    (hd : ∀ y, Nat.card ↥(p ⁻¹' {y}) = 2) (h2 : (2 : k) ≠ 0)
    (hY : IsFundamentalClass μY) (hF : finrank ℝ F = 4)
    (hχX : letI := hp.finiteCWType (fun y ↦ Nat.finite_of_card_ne_zero
      (by rw [hd y]; decide)); eulerChar X = 24)
    (h₁X : bettiNumber k X 1 = 0) :
    bettiNumber k Y 1 = 0 ∧ bettiNumber k Y 2 = 10 := by
  have hfin (y : Y) : Finite ↥(p ⁻¹' {y}) :=
    Nat.finite_of_card_ne_zero (by rw [hd y]; decide)
  have := hp.finiteCWType hfin
  have := finite_singularHomology_of_finiteCWType X (ModuleCat.of k k) 1
  have h₁Y := hp.bettiNumber_eq_zero hd (by rwa [Nat.cast_ofNat]) h₁X
  have hχ := eulerChar_eq_mul_of_isCoveringMap hp hfin hd
  rw [hχX, hY.eulerChar_eq_two_sub_two_mul_bettiNumber_one_add_bettiNumber_two hF, h₁Y] at hχ
  exact ⟨h₁Y, by omega⟩

end IsCoveringMap
