/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel
public import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous
public import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

/-!
# Strong continuity of the holomorphic discrete series

The weight-`n` action `π_n` of `SL(2, ℝ)` on the weighted Bergman space `A²_n` of the upper
half-plane (`TauCeti.holomorphicDiscreteSeries`) is strongly continuous: every orbit
`g ↦ π_n(g) u` is continuous. Together with unitarity this makes `π_n` a unitary representation of
the locally compact group `SL(2, ℝ)`, and for even `n` of `PSL(2, ℝ)`. For `n ≥ 2` this is the
holomorphic discrete series; for `n ≤ 1` the space `A²_n` is zero.

The proof goes through the reproducing kernel. Pairing with the kernel vector `K_τ` of a point
`τ ∈ ℍ` evaluates at `τ`, so `⟪K_τ, π_n(g) u⟫ = j(g⁻¹, τ) ^ (-n) u(g⁻¹ • τ)`, which is continuous
in `g` because `u` is holomorphic on `ℍ` and `SL(2, ℝ)` acts continuously. The kernel vectors span
a dense subspace (`RKHS.kerFun_dense`), and continuity of a unitary family is tested on matrix
coefficients against a set with dense span
(`TauCeti.StrongUnitary.continuous_iff_forall_continuous_inner_of_dense_span`).

## Main results

* `TauCeti.holomorphicDiscreteSeriesStrongUnitary n : SL(2, ℝ) →* StrongUnitary ℂ A²_n` with
  `TauCeti.continuous_holomorphicDiscreteSeriesStrongUnitary`, continuity for the strong operator
  topology, and the same for `PSL(2, ℝ)` and even `n`
  (`TauCeti.continuous_holomorphicDiscreteSeriesPSL_apply`,
  `TauCeti.continuous_holomorphicDiscreteSeriesPSLStrongUnitary`).
* `TauCeti.continuous_inner_holomorphicDiscreteSeries`: the matrix coefficients are continuous.
* `TauCeti.continuous_holomorphicDiscreteSeries_apply`: the orbits `g ↦ π_n(g) u` are continuous.
* `TauCeti.holomorphicDiscreteSeriesContRepresentation n`: `π_n` as a `ContRepresentation`, which
  is unitary (`TauCeti.isUnitary_holomorphicDiscreteSeriesContRepresentation`).

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (square-integrable representations and the holomorphic discrete series of `PSL₂(ℝ)`).
-/

public noncomputable section

open MeasureTheory Set UpperHalfPlane Matrix.SpecialLinearGroup Filter Topology
open scoped InnerProductSpace MatrixGroups

namespace TauCeti

variable {n : ℕ}

/-- The point of `ℍ` underlying a point of `TauCeti.upperHalfPlaneOpens`. -/
private def opensToUpperHalfPlane (τ : upperHalfPlaneOpens) : ℍ :=
  ⟨τ, mem_upperHalfPlaneOpens.1 τ.property⟩

private theorem coe_opensToUpperHalfPlane (τ : upperHalfPlaneOpens) :
    (opensToUpperHalfPlane τ : ℂ) = τ :=
  rfl

/-- For a point `τ ∈ ℍ`, the value `(π_n(g) u)(τ) = j(g⁻¹, τ) ^ (-n) u(g⁻¹ • τ)` is continuous in
`g ∈ SL(2, ℝ)`. -/
theorem continuous_representative_holomorphicDiscreteSeries (u : discreteSeriesSpace n) (τ : ℍ) :
    Continuous fun g : SL(2, ℝ) ↦
      WeightedBergmanSpace.representative (holomorphicDiscreteSeries n g u) τ := by
  simp_rw [representative_holomorphicDiscreteSeries]
  have hdenom : Continuous fun g : SL(2, ℝ) ↦ denom (mapGL ℝ g⁻¹) τ := by
    simp only [denom, mapGL_coe_matrix]
    fun_prop
  have hdenom0 (g : SL(2, ℝ)) : denom (mapGL ℝ g⁻¹) τ ≠ 0 :=
    denom_ne_zero _ τ
  refine ((hdenom.pow n).inv₀ fun g ↦ pow_ne_zero n (hdenom0 g)).mul ?_
  exact (WeightedBergmanSpace.differentiableOn_representative_upperHalfPlane u).continuousOn
    |>.comp_continuous (continuous_coe.comp (continuous_inv.smul continuous_const))
      fun g ↦ (g⁻¹ • τ).im_pos

/-- Pairing with a kernel vector: `g ↦ ⟪K_τ, π_n(g) u⟫ = (π_n(g) u)(τ)` is continuous. -/
private theorem continuous_inner_kerFun (u : discreteSeriesSpace n) (τ : upperHalfPlaneOpens)
    (c : ℂ) :
    Continuous fun g : SL(2, ℝ) ↦
      ⟪RKHS.kerFun (discreteSeriesSpace n) τ c, holomorphicDiscreteSeries n g u⟫_ℂ := by
  simp_rw [RKHS.kerFun_inner, WeightedBergmanSpace.coe_eq_representative]
  have h := continuous_representative_holomorphicDiscreteSeries u (opensToUpperHalfPlane τ)
  rw [coe_opensToUpperHalfPlane] at h
  exact continuous_const.inner h

/-- **The weight-`n` action of `SL(2, ℝ)` on `A²_n`** as a homomorphism to the unitary group of
`A²_n` with its strong operator topology. For `n ≥ 2` this is the holomorphic discrete series of
weight `n`; for `n ≤ 1` the space `A²_n` is zero. -/
def holomorphicDiscreteSeriesStrongUnitary (n : ℕ) :
    SL(2, ℝ) →* StrongUnitary ℂ (discreteSeriesSpace n) :=
  StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp (holomorphicDiscreteSeries n)

@[simp]
theorem holomorphicDiscreteSeriesStrongUnitary_apply (g : SL(2, ℝ)) (u : discreteSeriesSpace n) :
    holomorphicDiscreteSeriesStrongUnitary n g u = holomorphicDiscreteSeries n g u :=
  StrongUnitary.linearIsometryEquiv_symm_apply _ _

/-- **Strong continuity of the holomorphic discrete series**: `π_n` is continuous into the unitary
group with the strong operator topology. -/
theorem continuous_holomorphicDiscreteSeriesStrongUnitary (n : ℕ) :
    Continuous (holomorphicDiscreteSeriesStrongUnitary n) := by
  refine (StrongUnitary.continuous_iff_forall_continuous_inner_of_dense_span
    (Submodule.dense_iff_topologicalClosure_eq_top.2 (RKHS.kerFun_dense _))).2 ?_
  rintro _ ⟨τ, c, rfl⟩ u
  simpa using continuous_inner_kerFun u τ c

/-- **Weak continuity.** Every matrix coefficient `g ↦ ⟪ξ, π_n(g) u⟫` is continuous. -/
theorem continuous_inner_holomorphicDiscreteSeries (ξ u : discreteSeriesSpace n) :
    Continuous fun g : SL(2, ℝ) ↦ ⟪ξ, holomorphicDiscreteSeries n g u⟫_ℂ := by
  simpa using
    StrongUnitary.continuous_iff_forall_continuous_inner.1
      (continuous_holomorphicDiscreteSeriesStrongUnitary n) ξ u

/-- **Strong continuity of the holomorphic discrete series**: every orbit `g ↦ π_n(g) u` is
continuous. -/
theorem continuous_holomorphicDiscreteSeries_apply (u : discreteSeriesSpace n) :
    Continuous fun g : SL(2, ℝ) ↦ holomorphicDiscreteSeries n g u := by
  simpa using
    (StrongUnitary.continuous_iff_forall_continuous.1
      (continuous_holomorphicDiscreteSeriesStrongUnitary n)) u

/-- **The holomorphic discrete series as a continuous representation**: the weight-`n` action of
`SL(2, ℝ)` on `A²_n` by continuous linear maps, obtained from
`TauCeti.holomorphicDiscreteSeriesStrongUnitary n`. -/
def holomorphicDiscreteSeriesContRepresentation (n : ℕ) :
    ContRepresentation ℂ SL(2, ℝ) (discreteSeriesSpace n) :=
  StrongUnitary.toContRepresentation (holomorphicDiscreteSeriesStrongUnitary n)

/-- `TauCeti.holomorphicDiscreteSeriesContRepresentation n g` acts as `π_n(g)`. -/
@[simp]
theorem holomorphicDiscreteSeriesContRepresentation_apply (g : SL(2, ℝ))
    (u : discreteSeriesSpace n) :
    holomorphicDiscreteSeriesContRepresentation n g u = holomorphicDiscreteSeries n g u := by
  rw [holomorphicDiscreteSeriesContRepresentation, StrongUnitary.toContRepresentation_apply_apply,
    holomorphicDiscreteSeriesStrongUnitary_apply]

/-- `TauCeti.holomorphicDiscreteSeriesContRepresentation n` is unitary. -/
theorem isUnitary_holomorphicDiscreteSeriesContRepresentation :
    (holomorphicDiscreteSeriesContRepresentation n).IsUnitary :=
  StrongUnitary.isUnitary_toContRepresentation _

/-- **The weight-`n` action of `PSL(2, ℝ)` on `A²_n`** for even `n`, as a homomorphism to the
unitary group of `A²_n` with its strong operator topology. For `n ≥ 2` this is the holomorphic
discrete series of `PSL(2, ℝ)`; for `n = 0` the space `A²_n` is zero. -/
def holomorphicDiscreteSeriesPSLStrongUnitary (n : ℕ) (hn : Even n) :
    PSL(2, ℝ) →* StrongUnitary ℂ (discreteSeriesSpace n) :=
  StrongUnitary.linearIsometryEquiv.symm.toMonoidHom.comp (holomorphicDiscreteSeriesPSL n hn)

@[simp]
theorem holomorphicDiscreteSeriesPSLStrongUnitary_apply (hn : Even n) (g : PSL(2, ℝ))
    (u : discreteSeriesSpace n) :
    holomorphicDiscreteSeriesPSLStrongUnitary n hn g u = holomorphicDiscreteSeriesPSL n hn g u :=
  StrongUnitary.linearIsometryEquiv_symm_apply _ _

/-- For even `n`, the representation of `PSL(2, ℝ)` (with the quotient topology) is strongly
continuous. -/
theorem continuous_holomorphicDiscreteSeriesPSLStrongUnitary (hn : Even n) :
    Continuous (holomorphicDiscreteSeriesPSLStrongUnitary n hn) := by
  refine (QuotientGroup.isQuotientMap_mk (Subgroup.center SL(2, ℝ))).continuous_iff.2 ?_
  convert continuous_holomorphicDiscreteSeriesStrongUnitary n using 1
  ext g u
  simp

/-- For even `n`, every orbit `g ↦ π_n(g) u` of `PSL(2, ℝ)` is continuous. -/
theorem continuous_holomorphicDiscreteSeriesPSL_apply (hn : Even n) (u : discreteSeriesSpace n) :
    Continuous fun g : PSL(2, ℝ) ↦ holomorphicDiscreteSeriesPSL n hn g u := by
  simpa using
    (StrongUnitary.continuous_iff_forall_continuous.1
      (continuous_holomorphicDiscreteSeriesPSLStrongUnitary hn)) u

end TauCeti
