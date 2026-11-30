/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Basic
public import TauCeti.Topology.Algebra.Group.CartanLift
public import TauCeti.Topology.Algebra.Star.SelfAdjoint.SimplyConnected
public import TauCeti.Topology.Instances.Matrix.LocallyConvex
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Topology.Algebra.Group.Covering

/-!
# The Cartan decomposition and Cartan involution of a covering group of `GL(n, 𝕜)`

Let `π : G →* GL(n, 𝕜)` be a covering homomorphism of topological groups, for `𝕜 = ℝ` or `ℂ`.
The Cartan decomposition `U(n) × Herm(n) ≃ₜ GL(n, 𝕜)`, `(k, X) ↦ k * exp X`
(`Matrix.GeneralLinearGroup.unitaryCartanHomeomorph`), lifts to `G`: the exponential of Hermitian
matrices lifts through `π` to a continuous `X ↦ exp~ X` with `exp~ 0 = 1`, since the Hermitian
matrices form a real vector space, and `(k, X) ↦ k * exp~ X` is a homeomorphism from
`π⁻¹(U(n)) × Herm(n)` onto `G` (`Matrix.GeneralLinearGroup.coverCartanHomeomorph`).

The Cartan involution `g ↦ (gᴴ)⁻¹` of `GL(n, 𝕜)` (`TauCeti.starInv`) lifts to
the continuous involutive automorphism `k * exp~ X ↦ k * (exp~ X)⁻¹` of `G`, which fixes the whole
preimage `π⁻¹(U(n))` pointwise, kernel included, and has exactly that preimage as its fixed points
(`Matrix.GeneralLinearGroup.coverCartanInvolution`). It is the only continuous map `G → G`
lifting `g ↦ (gᴴ)⁻¹` that fixes `π⁻¹(U(n))` pointwise. When `π` is surjective and `π⁻¹(U(n))` is
compact, for instance for a finite cover, `π⁻¹(U(n))` is a maximal compact subgroup of `G`, by
`Subgroup.maximal_isCompact_comap` applied to
`Matrix.GeneralLinearGroup.maximal_isCompact_unitarySubgroup`.

These are the global Cartan decomposition and Cartan involution of a finite central cover of a
matrix group, with `H = GL(n, 𝕜)`; the general mechanism is `TauCeti.cartanLiftHomeomorph` and
`TauCeti.cartanLiftInvolution`.

## Main definitions and results

* `Matrix.GeneralLinearGroup.coverExp`: the lift of `X ↦ exp X` along a covering homomorphism,
  with `map_coverExp`, `coverExp_zero` and the uniqueness `eq_coverExp`.
* `Matrix.GeneralLinearGroup.coverCartanHomeomorph`: the lifted Cartan decomposition.
* `Matrix.GeneralLinearGroup.coverCartanInvolution`: the lifted Cartan involution, with the
  formulas `coverCartanInvolution_mul_coverExp` and `coverCartanInvolution_coverExp`,
  `coverCartanInvolution_symm`, `map_coverCartanInvolution`, `coverCartanInvolution_of_mem_comap`,
  `coverCartanInvolution_coverCartanInvolution`, `continuous_coverCartanInvolution`,
  `coverCartanInvolution_eq_self_iff` and the uniqueness `eq_coverCartanInvolution`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 2 (Theorem 6.31, the Cartan decomposition on the
  group level).
-/

public section

noncomputable section

namespace Matrix.GeneralLinearGroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ### Lifting along a covering homomorphism -/

section Cover

variable {G : Type*} [Group G] [TopologicalSpace G] {π : G →* GL n 𝕜}

private theorem exists_coverExp (hcov : IsCoveringMap π) :
    ∃ ε : selfAdjoint (Matrix n n 𝕜) → G, Continuous ε ∧ ε 0 = 1 ∧
      ∀ X, π (ε X) = unitaryCartanHomeomorph n 𝕜 (1, X) :=
  hcov.exists_cartanLift <| Units.ext <| by simp [val_unitaryCartanHomeomorph_apply]

/-- The lift `exp~` of the exponential `X ↦ exp X` of Hermitian matrices along a covering
homomorphism `π : G →* GL n 𝕜`, normalized by `exp~ 0 = 1`. -/
def coverExp (hcov : IsCoveringMap π) : selfAdjoint (Matrix n n 𝕜) → G :=
  (exists_coverExp hcov).choose

variable (hcov : IsCoveringMap π)

/-- The lifted exponential is continuous. -/
theorem continuous_coverExp : Continuous (coverExp hcov) :=
  (exists_coverExp hcov).choose_spec.1

/-- The lifted exponential sends `0` to `1`. -/
@[simp]
theorem coverExp_zero : coverExp hcov 0 = 1 :=
  (exists_coverExp hcov).choose_spec.2.1

/-- The lifted exponential lies over `exp X`. -/
@[simp]
theorem map_coverExp (X : selfAdjoint (Matrix n n 𝕜)) :
    π (coverExp hcov X) = unitaryCartanHomeomorph n 𝕜 (1, X) :=
  (exists_coverExp hcov).choose_spec.2.2 X

/-- The lifted exponential lies over `exp X`, as matrices. -/
theorem val_map_coverExp (X : selfAdjoint (Matrix n n 𝕜)) :
    (π (coverExp hcov X) : Matrix n n 𝕜) = NormedSpace.exp (X : Matrix n n 𝕜) := by
  simp [val_unitaryCartanHomeomorph_apply]

/-- **Uniqueness of the lifted exponential.** A continuous lift `ε` of `X ↦ exp X` along `π` with
`ε 0 = 1` is `coverExp`. -/
theorem eq_coverExp {ε : selfAdjoint (Matrix n n 𝕜) → G} (hεc : Continuous ε) (hε₀ : ε 0 = 1)
    (hε : ∀ X, (π (ε X) : Matrix n n 𝕜) = NormedSpace.exp (X : Matrix n n 𝕜)) :
    ε = coverExp hcov :=
  hcov.eq_of_comp_eq hεc (continuous_coverExp hcov)
    (funext fun X ↦ Units.ext <| by simp [hε]) 0
    (hε₀.trans (coverExp_zero hcov).symm)

variable [IsTopologicalGroup G]

/-- **The Cartan decomposition of a covering group of `GL n 𝕜`.** For a covering homomorphism
`π : G →* GL n 𝕜`, the map `(k, X) ↦ k * exp~ X` is a homeomorphism from the product of
`π⁻¹(U(n))` and the Hermitian matrices onto `G`. -/
def coverCartanHomeomorph :
    (unitarySubgroup (GL n 𝕜)).comap π × selfAdjoint (Matrix n n 𝕜) ≃ₜ G :=
  TauCeti.cartanLiftHomeomorph π (unitaryCartanHomeomorph n 𝕜) (coverExp hcov)
    unitaryCartanHomeomorph_apply_eq_mul (map_coverExp hcov) hcov.continuous
    (continuous_coverExp hcov)

/-- The lifted Cartan decomposition sends `(k, X)` to `k * exp~ X`. -/
@[simp]
theorem coverCartanHomeomorph_apply
    (p : (unitarySubgroup (GL n 𝕜)).comap π × selfAdjoint (Matrix n n 𝕜)) :
    coverCartanHomeomorph hcov p = p.1 * coverExp hcov p.2 :=
  TauCeti.cartanLiftHomeomorph_apply _ _ _ _ p

/-- The Hermitian coordinate of `g` in the lifted Cartan decomposition is that of `π g`. -/
@[simp]
theorem coverCartanHomeomorph_symm_apply_snd (g : G) :
    ((coverCartanHomeomorph hcov).symm g).2 = ((unitaryCartanHomeomorph n 𝕜).symm (π g)).2 :=
  TauCeti.cartanLiftHomeomorph_symm_apply_snd _ _ _ _ g

/-- The `π⁻¹(U(n))`-coordinate of `g` in the lifted Cartan decomposition is `g * (exp~ X)⁻¹`, for
`X` the Hermitian coordinate of `π g`. -/
@[simp]
theorem coe_coverCartanHomeomorph_symm_apply_fst (g : G) :
    (((coverCartanHomeomorph hcov).symm g).1 : G) =
      g * (coverExp hcov ((unitaryCartanHomeomorph n 𝕜).symm (π g)).2)⁻¹ :=
  TauCeti.coe_cartanLiftHomeomorph_symm_apply_fst _ _ _ _ g

/-- **The Cartan involution of a covering group of `GL n 𝕜`**: the continuous involutive
automorphism `k * exp~ X ↦ k * (exp~ X)⁻¹`, lifting `g ↦ (gᴴ)⁻¹` and fixing `π⁻¹(U(n))`
pointwise. -/
def coverCartanInvolution : G ≃* G :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution π (unitaryCartanHomeomorph n 𝕜) (coverExp hcov)
    unitaryCartanHomeomorph_apply_eq_mul (map_coverExp hcov) hcov.continuous
    (continuous_coverExp hcov) (coverExp_zero hcov) (TauCeti.starInv (GL n 𝕜)).toMonoidHom
    starInv_mul_unitaryCartanHomeomorph

/-- The lifted Cartan involution sends `k * exp~ X` to `k * (exp~ X)⁻¹`, for `k` over `U(n)`. -/
@[simp]
theorem coverCartanInvolution_mul_coverExp (k : (unitarySubgroup (GL n 𝕜)).comap π)
    (X : selfAdjoint (Matrix n n 𝕜)) :
    coverCartanInvolution hcov (k * coverExp hcov X) = k * (coverExp hcov X)⁻¹ :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_mul_cartanLift _ _ _ _ _ _ _ k X

/-- The lifted Cartan involution sends `exp~ X` to `(exp~ X)⁻¹`. -/
@[simp]
theorem coverCartanInvolution_coverExp (X : selfAdjoint (Matrix n n 𝕜)) :
    coverCartanInvolution hcov (coverExp hcov X) = (coverExp hcov X)⁻¹ :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_cartanLift _ _ _ _ _ _ _ X

/-- The lifted Cartan involution is its own inverse. -/
@[simp]
theorem coverCartanInvolution_symm :
    (coverCartanInvolution hcov).symm = coverCartanInvolution hcov :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_symm _ _ _ _ _ _ _

/-- The lifted Cartan involution lifts `g ↦ (gᴴ)⁻¹`. -/
@[simp]
theorem map_coverCartanInvolution (g : G) :
    π (coverCartanInvolution hcov g) = (star (π g))⁻¹ :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  (TauCeti.map_cartanLiftInvolution _ _ _ _ _ _ _ g).trans (TauCeti.starInv_apply _)

/-- The lifted Cartan involution fixes `π⁻¹(U(n))` pointwise, including the kernel of `π`. -/
theorem coverCartanInvolution_of_mem_comap {k : G} (hk : k ∈ (unitarySubgroup (GL n 𝕜)).comap π) :
    coverCartanInvolution hcov k = k :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_of_mem_comap _ _ _ _ _ _ _ hk

/-- The lifted Cartan involution is continuous. -/
theorem continuous_coverCartanInvolution : Continuous (coverCartanInvolution hcov) :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.continuous_cartanLiftInvolution _ _ _ _ _ _ _

/-- The lifted Cartan involution is involutive. -/
@[simp]
theorem coverCartanInvolution_coverCartanInvolution (g : G) :
    coverCartanInvolution hcov (coverCartanInvolution hcov g) = g :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_cartanLiftInvolution _ _ _ _ _ _ _ g

/-- The fixed points of the lifted Cartan involution are exactly `π⁻¹(U(n))`. -/
theorem coverCartanInvolution_eq_self_iff (g : G) :
    coverCartanInvolution hcov g = g ↔ g ∈ (unitarySubgroup (GL n 𝕜)).comap π :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_eq_self_iff _ _ _ _ _ _ _
    (fun h hh ↦ (TauCeti.mem_unitarySubgroup_iff_starInv_eq h).2 hh) g

/-- **Uniqueness of the lifted Cartan involution.** A continuous map `G → G` lifting
`g ↦ (gᴴ)⁻¹` that fixes `π⁻¹(U(n))` pointwise is `coverCartanInvolution`. -/
theorem eq_coverCartanInvolution {θ : G → G} (hθc : Continuous θ)
    (hθπ : ∀ g, π (θ g) = (star (π g))⁻¹)
    (hθK : ∀ k ∈ (unitarySubgroup (GL n 𝕜)).comap π, θ k = k) :
    θ = coverCartanInvolution hcov :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.eq_cartanLiftInvolution _ _ _ _ _ _ _ hθc
    (fun g ↦ (hθπ g).trans (TauCeti.starInv_apply _).symm) hθK

end Cover

end Matrix.GeneralLinearGroup
