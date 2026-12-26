/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Deriv
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology

/-!
# Spatial derivatives of symbols in a direction

The coordinate spatial derivatives `∂_{x_j}` of a symbol (`TauCeti.Symbol.spatialDeriv`) combine
into the spatial derivative in an arbitrary direction `v`,
`∂_{x, v} a = ∑ⱼ vⱼ ∂_{x_j} a` (`TauCeti.Symbol.lineSpatialDeriv`). It is a symbol of the same
order, whose coefficient at `(x, ξ)` is the derivative of `y ↦ a(y, ξ)` at `x` in the direction
`v` (`TauCeti.Symbol.coefficient_lineSpatialDeriv`); along a basis vector it is `∂_{x_j} a`
(`TauCeti.Symbol.lineSpatialDeriv_single`). It preserves estimates uniform in the
position (`TauCeti.Symbol.IsUniform.lineSpatialDeriv`), it vanishes at positions outside a
closed set when `a` does (`TauCeti.Symbol.coefficient_lineSpatialDeriv_eq_zero`), and it is
continuous for the Fréchet topology of the symbol class
(`TauCeti.Symbol.continuous_lineSpatialDeriv`).
-/

public section

noncomputable section

open scoped Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-- The spatial derivative `∂_{x, v} a = ∑ⱼ vⱼ ∂_{x_j} a` of a symbol in the direction `v`, again
a symbol of order `m`. -/
def lineSpatialDeriv (v : CoordinateSpace n) : Symbol n V W m →ₗ[ℂ] Symbol n V W m :=
  ∑ j, ((v j : ℝ) : ℂ) • spatialDeriv j

theorem lineSpatialDeriv_apply (v : CoordinateSpace n) (a : Symbol n V W m) :
    lineSpatialDeriv v a = ∑ j, ((v j : ℝ) : ℂ) • spatialDeriv j a := by
  simp only [lineSpatialDeriv, LinearMap.sum_apply, LinearMap.smul_apply]

/-- `∂_{x, v} a (x, ξ)` is the derivative of `y ↦ a(y, ξ)` at `x` in the direction `v`. -/
@[simp]
theorem coefficient_lineSpatialDeriv (v : CoordinateSpace n) (a : Symbol n V W m)
    (x ξ : CoordinateSpace n) :
    (lineSpatialDeriv v a).coefficient (x, ξ) = fderiv ℝ (fun y ↦ a.coefficient (y, ξ)) x v := by
  simp only [lineSpatialDeriv_apply, coefficient_sum, Finset.sum_apply, coefficient_smul,
    Pi.smul_apply]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    fderiv_coefficient_single, Complex.coe_smul]

/-- Along the `j`-th basis vector `eⱼ`, `∂_{x, eⱼ} a` is the coordinate derivative `∂_{x_j} a`. -/
@[simp]
theorem lineSpatialDeriv_single (j : Fin n) (a : Symbol n V W m) :
    lineSpatialDeriv (EuclideanSpace.single j 1) a = spatialDeriv j a := by
  refine Symbol.ext (funext fun ⟨x, ξ⟩ ↦ ?_)
  rw [coefficient_lineSpatialDeriv, fderiv_coefficient_single]

/-- The directional derivative `∂_{x, v} a` vanishes at positions outside a closed set if `a`
does. -/
theorem coefficient_lineSpatialDeriv_eq_zero {a : Symbol n V W m} {K : Set (CoordinateSpace n)}
    (hK : IsClosed K) (haK : ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) (v : CoordinateSpace n) :
    ∀ x ∉ K, ∀ ξ, (lineSpatialDeriv v a).coefficient (x, ξ) = 0 := fun x hx ξ ↦ by
  have h : (fun y ↦ a.coefficient (y, ξ)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using haK y hy ξ
  simp [h.fderiv_eq]

theorem IsUniform.lineSpatialDeriv {a : Symbol n V W m} (ha : a.IsUniform)
    (v : CoordinateSpace n) : (lineSpatialDeriv v a).IsUniform := by
  rw [lineSpatialDeriv_apply]
  exact IsUniform.sum fun j _ ↦ (ha.spatialDeriv j).smul _

/-- The directional derivative `a ↦ ∂_{x, v} a` in the position is continuous. -/
@[continuity, fun_prop]
theorem continuous_lineSpatialDeriv (v : CoordinateSpace n) :
    Continuous (lineSpatialDeriv v : Symbol n V W m → Symbol n V W m) := by
  simp only [funext (lineSpatialDeriv_apply v)]
  exact continuous_finsetSum _ fun j _ ↦
    (continuous_spatialDeriv j).const_smul ((v j : ℝ) : ℂ)

end Symbol

end TauCeti
