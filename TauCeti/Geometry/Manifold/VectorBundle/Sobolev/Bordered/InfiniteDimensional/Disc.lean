/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.InfiniteDimensional
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect
import TauCeti.Geometry.Manifold.VectorBundle.Section.InfiniteDimensional

/-!
# `W^{k,p}` on the closed disc is infinite-dimensional

The closed unit disc `Complex.UnitClosedDisc` has infinitely many points, so the `Cᵏ` sections of
the trivial bundle of a nonzero fibre `F` over it are infinite-dimensional
(`TauCeti.not_finiteDimensional_contMDiffSection_unitClosedDisc`), and so is the bordered Sobolev
space `W^{k,p}` for every finite bundle atlas, every order `k` and `1 ≤ p ≤ ∞`
(`TauCeti.BorderedSobolevSection.not_finiteDimensional_unitClosedDisc`). Its identity is not a
compact operator (`TauCeti.BorderedSobolevSection.not_isCompactOperator_id_unitClosedDisc`).

## Main results

* `TauCeti.not_finiteDimensional_contMDiffSection_unitClosedDisc`: the `Cᵏ` sections of the trivial
  bundle over the closed disc are infinite-dimensional.
* `TauCeti.BorderedSobolevSection.not_finiteDimensional_unitClosedDisc`,
  `TauCeti.BorderedSobolevSection.not_isCompactOperator_id_unitClosedDisc`: `W^{k,p}` on the
  closed disc is infinite-dimensional, and its identity is not compact.
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ENNReal ContDiff Complex.UnitDisc

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The `Cᵏ` sections over the closed disc are infinite-dimensional**, for the trivial bundle of a
nonzero fibre `F`. -/
theorem not_finiteDimensional_contMDiffSection_unitClosedDisc [Nontrivial F] (k : ℕ) :
    ¬ FiniteDimensional ℝ Cₛ^k⟮closedUpperHalfPlaneModel; F, Bundle.Trivial 𝕔𝔻 F⟯ :=
  have : Infinite 𝕔𝔻 := closedUpperHalfPlaneModel.infinite_of_nontrivial
  ContMDiffSection.not_finiteDimensional k

namespace BorderedSobolevSection

variable [Nontrivial F] [FiniteDimensional ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- **`W^{k,p}` on the closed disc is infinite-dimensional.** For the trivial bundle over the
closed unit disc with a nonzero finite-dimensional fibre and every finite bundle atlas, the Sobolev
space of sections is infinite-dimensional. -/
theorem not_finiteDimensional_unitClosedDisc
    (A : FiniteBundleAtlas ClosedUpperHalfPlane 𝕔𝔻 F (Bundle.Trivial 𝕔𝔻 F)) :
    ¬ FiniteDimensional ℝ (BorderedSobolevSection A p k) :=
  not_finiteDimensional A (not_finiteDimensional_contMDiffSection_unitClosedDisc k)

/-- **`W^{k,p} → W^{k,p}` is not compact on the closed disc.** For the trivial bundle over the
closed unit disc with a nonzero finite-dimensional fibre, every finite bundle atlas, every order `k`
and `1 ≤ p ≤ ∞`, the identity of the Sobolev space of sections is not a compact operator. -/
theorem not_isCompactOperator_id_unitClosedDisc
    (A : FiniteBundleAtlas ClosedUpperHalfPlane 𝕔𝔻 F (Bundle.Trivial 𝕔𝔻 F)) :
    ¬ IsCompactOperator (id : BorderedSobolevSection A p k → BorderedSobolevSection A p k) :=
  not_isCompactOperator_id A (not_finiteDimensional_contMDiffSection_unitClosedDisc k)

end BorderedSobolevSection

end TauCeti
