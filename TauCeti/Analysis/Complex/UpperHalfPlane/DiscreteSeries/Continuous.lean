/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel
public import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Strong continuity of the holomorphic discrete series

The weight-`n` action `π_n` of `SL(2, ℝ)` on the weighted Bergman space `A²_n` of the upper
half-plane (`TauCeti.holomorphicDiscreteSeries`) is strongly continuous: every orbit
`g ↦ π_n(g) u` is continuous. Together with unitarity this makes `π_n` a unitary representation of
the locally compact group `SL(2, ℝ)`, and for even `n` of `PSL(2, ℝ)`.

The proof goes through the reproducing kernel. Pairing with the kernel vector `K_τ` of a point
`τ ∈ ℍ` evaluates at `τ`, so `⟪K_τ, π_n(g) u⟫ = j(g⁻¹, τ) ^ (-n) u(g⁻¹ • τ)`, which is continuous
in `g` because `u` is holomorphic on `ℍ` and `SL(2, ℝ)` acts continuously. The kernel vectors span
a dense subspace (`RKHS.kerFun_dense`), and since every `π_n(g)` is an isometry, the matrix
coefficients `g ↦ ⟪ξ, π_n(g) u⟫` are uniform limits of matrix coefficients against that span,
hence continuous for every `ξ`. Weak continuity of a unitary family is strong continuity
(`TauCeti.StrongUnitary.continuous_iff_forall_continuous_inner`).

## Main results

* `TauCeti.continuous_inner_holomorphicDiscreteSeries`: the matrix coefficients are continuous.
* `TauCeti.continuous_holomorphicDiscreteSeries_apply`: the orbits `g ↦ π_n(g) u` are continuous.
* `TauCeti.holomorphicDiscreteSeriesStrongUnitary n : SL(2, ℝ) →* StrongUnitary ℂ A²_n` with
  `TauCeti.continuous_holomorphicDiscreteSeriesStrongUnitary`, continuity for the strong operator
  topology, and the same for `PSL(2, ℝ)` and even `n`
  (`TauCeti.continuous_holomorphicDiscreteSeriesPSL_apply`,
  `TauCeti.continuous_holomorphicDiscreteSeriesPSLStrongUnitary`).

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

/-- For a point `τ ∈ ℍ`, the value `(π_n(g) u)(τ) = j(g⁻¹, τ) ^ (-n) u(g⁻¹ • τ)` is continuous in
`g ∈ SL(2, ℝ)`. -/
theorem continuous_representative_holomorphicDiscreteSeries (u : discreteSeriesSpace n) (τ : ℍ) :
    Continuous fun g : SL(2, ℝ) ↦
      WeightedBergmanSpace.representative (holomorphicDiscreteSeries n g u) τ := by
  simp_rw [representative_holomorphicDiscreteSeries]
  have hdenom : Continuous fun g : SL(2, ℝ) ↦ denom (mapGL ℝ g⁻¹) τ := by
    simp only [denom, mapGL_coe_matrix]
    fun_prop
  have hnum : Continuous fun g : SL(2, ℝ) ↦ num (mapGL ℝ g⁻¹) τ := by
    simp only [num, mapGL_coe_matrix]
    fun_prop
  have hdenom0 (g : SL(2, ℝ)) : denom (mapGL ℝ g⁻¹) τ ≠ 0 :=
    denom_ne_zero _ τ
  have hsmul : Continuous fun g : SL(2, ℝ) ↦ ((g⁻¹ • τ : ℍ) : ℂ) := by
    have h (g : SL(2, ℝ)) : ((g⁻¹ • τ : ℍ) : ℂ) =
        num (mapGL ℝ g⁻¹) τ / denom (mapGL ℝ g⁻¹) τ := by
      rw [← mapGL_smul, coe_smul_of_det_pos (val_det_mapGL_pos ℝ g⁻¹)]
    simp_rw [h]
    exact hnum.div hdenom hdenom0
  refine ((hdenom.pow n).inv₀ fun g ↦ pow_ne_zero n (hdenom0 g)).mul ?_
  exact (WeightedBergmanSpace.differentiableOn_representative_upperHalfPlane u).continuousOn
    |>.comp_continuous hsmul fun g ↦ (g⁻¹ • τ).im_pos

/-- Pairing with a kernel vector: `g ↦ ⟪K_τ, π_n(g) u⟫ = (π_n(g) u)(τ)` is continuous. -/
private theorem continuous_inner_kerFun (u : discreteSeriesSpace n) (τ : upperHalfPlaneOpens)
    (c : ℂ) :
    Continuous fun g : SL(2, ℝ) ↦
      ⟪RKHS.kerFun (discreteSeriesSpace n) τ c, holomorphicDiscreteSeries n g u⟫_ℂ := by
  simp_rw [RKHS.kerFun_inner, WeightedBergmanSpace.coe_eq_representative]
  exact continuous_const.inner
    (continuous_representative_holomorphicDiscreteSeries u (opensToUpperHalfPlane τ))

/-- **Weak continuity.** Every matrix coefficient `g ↦ ⟪ξ, π_n(g) u⟫` of the holomorphic discrete
series is continuous: it is a uniform limit of matrix coefficients against finite combinations of
kernel vectors, which are continuous by `continuous_representative_holomorphicDiscreteSeries`. -/
theorem continuous_inner_holomorphicDiscreteSeries (ξ u : discreteSeriesSpace n) :
    Continuous fun g : SL(2, ℝ) ↦ ⟪ξ, holomorphicDiscreteSeries n g u⟫_ℂ := by
  set D := Submodule.span ℂ {x | ∃ (τ : upperHalfPlaneOpens) (c : ℂ),
    RKHS.kerFun (discreteSeriesSpace n) τ c = x}
  have hD : ∀ ζ ∈ D, Continuous fun g : SL(2, ℝ) ↦ ⟪ζ, holomorphicDiscreteSeries n g u⟫_ℂ := by
    intro ζ hζ
    induction hζ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨τ, c, rfl⟩ := hx
      exact continuous_inner_kerFun u τ c
    | zero => simpa using continuous_const
    | add x y _ _ hx hy =>
      simp_rw [inner_add_left]
      exact hx.add hy
    | smul a x _ hx =>
      simp_rw [inner_smul_left]
      exact continuous_const.mul hx
  have hξ : ξ ∈ closure (D : Set (discreteSeriesSpace n)) := by
    rw [← Submodule.topologicalClosure_coe, RKHS.kerFun_dense]
    trivial
  obtain ⟨ζ, hζD, hζ⟩ := mem_closure_iff_seq_limit.1 hξ
  refine TendstoUniformly.continuous (p := atTop)
    (F := fun k g ↦ ⟪ζ k, holomorphicDiscreteSeries n g u⟫_ℂ)
    ?_ (Frequently.of_forall fun k ↦ hD _ (hζD k))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun k ↦ ‖ζ k - ξ‖ * ‖u‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.1 hζ).mul_const ‖u‖
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk g
  rw [dist_eq_norm, ← inner_sub_left]
  calc ‖⟪ξ - ζ k, holomorphicDiscreteSeries n g u⟫_ℂ‖
      ≤ ‖ξ - ζ k‖ * ‖holomorphicDiscreteSeries n g u‖ := norm_inner_le_norm _ _
    _ = ‖ζ k - ξ‖ * ‖u‖ := by rw [norm_sub_rev, LinearIsometryEquiv.norm_map]
    _ < ε := hk

/-- **The holomorphic discrete series of weight `n`** as a homomorphism from `SL(2, ℝ)` to the
unitary group of `A²_n` with its strong operator topology. -/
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
    Continuous (holomorphicDiscreteSeriesStrongUnitary n) :=
  StrongUnitary.continuous_iff_forall_continuous_inner.2 fun ξ u ↦ by
    simpa using continuous_inner_holomorphicDiscreteSeries ξ u

/-- **Strong continuity of the holomorphic discrete series**: every orbit `g ↦ π_n(g) u` is
continuous. -/
theorem continuous_holomorphicDiscreteSeries_apply (u : discreteSeriesSpace n) :
    Continuous fun g : SL(2, ℝ) ↦ holomorphicDiscreteSeries n g u := by
  simpa using
    (StrongUnitary.continuous_iff_forall_continuous.1
      (continuous_holomorphicDiscreteSeriesStrongUnitary n)) u

/-- **The holomorphic discrete series of `PSL(2, ℝ)`** of even weight `n` as a homomorphism to the
unitary group of `A²_n` with its strong operator topology. -/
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
