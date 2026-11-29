/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RepresentationTheory.Continuous.Unitary.Reducing

/-!
# Central actions and denominators on a line

A finite unitary group action has an orthogonal projection onto its invariant vectors, given by
averaging. An equivariant kernel family has an invariant sum. Operators commuting with the action
have a stable common kernel and stable orthogonal complement.

For a clearing endomorphism of a line, scalarity identifies its determinant with its action. This
turns the denominator pairing hypothesis into a bound on a product of two line projections.
Pairing against the unnormalized orbit sum `∑ g : G, T g x` of translates recovers the projection
pairing scaled by `|G|`, introducing the reciprocal norm `‖place (|G|)‖⁻¹`; at a complex p-adic
place this equals `p ^ padicValNat p |G|`.

The pairing hypotheses below are the precise integrality inputs. Coordinate integrality and
orthogonality to false lifts belong to the applications that establish those hypotheses.

## Main results

* `TauCeti.ThetaLift.inner_sum_orbit_starProjection`, the cardinality scaling of an orbit pairing.
* `TauCeti.ThetaLift.norm_inner_starProjection_span_singleton_le_exp`, the direct denominator
  bound.
* `TauCeti.ThetaLift.norm_inner_starProjection_centralAverage_le_exp`, the orbit-sum bound with
  reciprocal cardinality factor `‖place (Fintype.card G : ℂ)‖⁻¹`.
* `TauCeti.ThetaLift.norm_inner_starProjection_centralAverage_le_exp_padic`, its explicit p-adic
  form `Real.exp β * (p : ℝ) ^ padicValNat p (Fintype.card G)`.

## References

The statements and argument follow [ShortProof](https://github.com/lsernau/grh-lean),
`lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, file
`grh/src/New/OneLift/HeckeValues/CentralAction.lean`. The abstract formulation here makes the
integral-pairing and invariance hypotheses explicit. The proofs are independent.
-/

public noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.ThetaLift

variable {G E : Type*} [Group G]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Regard a group action by linear isometries as a continuous linear representation. -/
private def isometryRepresentation (T : G →* E →ₗᵢ[ℂ] E) : ContRepresentation ℂ G E :=
  .ofMonoidHom
    { toFun := fun g ↦ (T g).toContinuousLinearMap
      map_one' := by rw [T.map_one]; rfl
      map_mul' := fun g h ↦ by rw [T.map_mul]; rfl }

/-- The continuous representation induced by linear isometries is unitary. -/
private theorem isUnitary_isometryRepresentation (T : G →* E →ₗᵢ[ℂ] E) :
    (isometryRepresentation T).IsUnitary :=
  (ContRepresentation.isUnitary_iff_isometry _).2 fun g ↦ (T g).isometry

/-- The sum of an equivariant kernel family is fixed by every action operator. -/
theorem apply_kernelSum [Fintype G] (T : G →* E →ₗᵢ[ℂ] E) (K : G → E)
    (hK : ∀ z g, T z⁻¹ (K g) = K (g * z)) (z : G) :
    T z (∑ g, K g) = ∑ g, K g := by
  classical
  have hK' (g : G) : T z (K g) = K (g * z⁻¹) := by simpa using hK z⁻¹ g
  calc
    T z (∑ g, K g) = ∑ g, T z (K g) := by simp
    _ = ∑ g, K (g * z⁻¹) := by simp [hK']
    _ = ∑ g, K g := Equiv.sum_comp (Equiv.mulRight z⁻¹) K

/-- A unitary action preserves the orthogonal complement of a commuting family's common kernel. -/
theorem representation_apply_mem_orthogonal_falseLiftCommonKernel {ι : Type*}
    (T : G →* E →ₗᵢ[ℂ] E) (A : ι → Module.End ℂ E) (z : G)
    (hcomm : ∀ i x, T z⁻¹ (A i x) = A i (T z⁻¹ x)) {x : E}
    (hx : x ∈ (LinearMap.ker (LinearMap.pi A))ᗮ) : T z x ∈ (LinearMap.ker (LinearMap.pi A))ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro w hw
  have hinv : ⟪w, T z x⟫_ℂ = ⟪T z⁻¹ w, x⟫_ℂ :=
    (isUnitary_isometryRepresentation T).inner_map_right z w x
  rw [hinv]
  exact hx _ (LinearMap.map_ker_pi_le_of_commute A (T z⁻¹).toLinearMap hcomm
    (Submodule.mem_map_of_mem hw))

/-- Direct denominator bound on a projecting subspace, given scalarity of the clearing map. -/
theorem norm_inner_starProjection_le_exp (Z : Submodule ℂ E) [Z.HasOrthogonalProjection]
    {k : Type*} [NormedField k] (place : ℂ →+* k) (Λ : Module.End ℂ Z) (β : ℝ)
    (x y : E) (hdet : Real.exp (-β) ≤ ‖place (LinearMap.det Λ)‖)
    (hscalar : ((Λ (Z.orthogonalProjectionOnto y) : Z) : E) =
      LinearMap.det Λ • Z.starProjection y)
    (hpair : ‖place (inner ℂ x ((Λ (Z.orthogonalProjectionOnto y) : Z) : E))‖ ≤ 1) :
    ‖place (inner ℂ (Z.starProjection x) (Z.starProjection y))‖ ≤ Real.exp β := by
  have hproj : ⟪Z.starProjection x, Z.starProjection y⟫_ℂ = ⟪x, Z.starProjection y⟫_ℂ :=
    Z.inner_orthogonalProjectionOnto_eq_of_mem_right (Z.orthogonalProjectionOnto y) x
  rw [hscalar, inner_smul_right, ← hproj, map_mul, norm_mul] at hpair
  apply (inv_mul_le_one₀ (Real.exp_pos β)).mp
  exact (mul_le_mul_of_nonneg_right (by simpa only [Real.exp_neg] using hdet)
    (norm_nonneg _)).trans hpair

/-- The direct denominator bound for the line of a vector. -/
theorem norm_inner_starProjection_span_singleton_le_exp {k : Type*} [NormedField k]
    (place : ℂ →+* k) (φ : E) (Λ : Module.End ℂ (ℂ ∙ φ))
    (β : ℝ) (x y : E) (hdet : Real.exp (-β) ≤ ‖place (LinearMap.det Λ)‖)
    (hpair : ‖place (inner ℂ x
      ((Λ ((ℂ ∙ φ).orthogonalProjectionOnto y) : ℂ ∙ φ) : E))‖ ≤ 1) :
    ‖place (inner ℂ ((ℂ ∙ φ).starProjection x) ((ℂ ∙ φ).starProjection y))‖ ≤
      Real.exp β := by
  by_cases hφ : φ = 0
  · subst φ
    simpa using Real.exp_nonneg β
  apply norm_inner_starProjection_le_exp (ℂ ∙ φ) place Λ β x y hdet _ hpair
  exact congrArg Subtype.val <| LinearMap.apply_eq_det_smul_of_finrank_eq_one
    (finrank_span_singleton hφ) Λ ((ℂ ∙ φ).orthogonalProjectionOnto y)

/-- Pairing the unnormalized `G`-orbit sum of `x` with an element of an invariant line scales the
projection pairing by `Fintype.card G`. -/
theorem inner_sum_orbit_starProjection [Fintype G] (T : G →* E →ₗᵢ[ℂ] E)
    {φ : E} (hφ : ∀ z, T z φ = φ) (x y : E) :
    ⟪∑ g : G, T g x, (ℂ ∙ φ).starProjection y⟫_ℂ =
      (Fintype.card G : ℂ) * ⟪(ℂ ∙ φ).starProjection x, (ℂ ∙ φ).starProjection y⟫_ℂ := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero hcard
  let π := isometryRepresentation T
  have hπ := isUnitary_isometryRepresentation T
  have hφ' : φ ∈ π.invariants := fun g ↦ hφ g
  have horbit : ∑ g : G, T g x = (Fintype.card G : ℂ) • π.toRepresentation.averageMap x := by
    rw [Representation.averageMap_apply, invOf_eq_inv, smul_inv_smul₀ hcard]
    rfl
  have := hπ.hasOrthogonalProjection_invariants
  have hle : ℂ ∙ φ ≤ π.invariants := (Submodule.span_singleton_le_iff_mem φ π.invariants).mpr hφ'
  have hproj : (ℂ ∙ φ).starProjection (π.toRepresentation.averageMap x) =
      (ℂ ∙ φ).starProjection x := by
    rw [← hπ.starProjection_invariants_apply]
    exact DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hle) x
  rw [horbit, inner_smul_left, map_natCast, ← hproj]
  congr 1
  exact ((ℂ ∙ φ).inner_orthogonalProjectionOnto_eq_of_mem_right
    ((ℂ ∙ φ).orthogonalProjectionOnto y) (π.toRepresentation.averageMap x)).symm

/-- The central-action denominator bound on an invariant line: a single integral pairing against
the `G`-orbit sum `∑ g, T g x` bounds `‖place ⟪pr x, pr y⟫‖` by
`Real.exp β * ‖place (Fintype.card G : ℂ)‖⁻¹`. -/
theorem norm_inner_starProjection_centralAverage_le_exp [Fintype G]
    {k : Type*} [NormedField k] (place : ℂ →+* k)
    (T : G →* E →ₗᵢ[ℂ] E) (φ : E) (hφ : ∀ z, T z φ = φ)
    (Λ : Module.End ℂ (ℂ ∙ φ)) (β : ℝ) (x y : E)
    (hdet : Real.exp (-β) ≤ ‖place (LinearMap.det Λ)‖)
    (hpair : ‖place (inner ℂ (∑ g : G, T g x)
      ((Λ ((ℂ ∙ φ).orthogonalProjectionOnto y) : ℂ ∙ φ) : E))‖ ≤ 1) :
    ‖place (inner ℂ ((ℂ ∙ φ).starProjection x) ((ℂ ∙ φ).starProjection y))‖ ≤
      Real.exp β * ‖place (Fintype.card G : ℂ)‖⁻¹ := by
  have hdirect :
      ‖place (inner ℂ ((ℂ ∙ φ).starProjection (∑ g : G, T g x))
        ((ℂ ∙ φ).starProjection y))‖ ≤ Real.exp β :=
    norm_inner_starProjection_span_singleton_le_exp place φ Λ β (∑ g : G, T g x) y hdet hpair
  have hscale :
      inner ℂ ((ℂ ∙ φ).starProjection (∑ g : G, T g x)) ((ℂ ∙ φ).starProjection y) =
        (Fintype.card G : ℂ) *
          inner ℂ ((ℂ ∙ φ).starProjection x) ((ℂ ∙ φ).starProjection y) := by
    calc
      _ = ⟪∑ g : G, T g x, (ℂ ∙ φ).starProjection y⟫_ℂ :=
        (ℂ ∙ φ).inner_orthogonalProjectionOnto_eq_of_mem_right
          ((ℂ ∙ φ).orthogonalProjectionOnto y) _
      _ = _ := inner_sum_orbit_starProjection T hφ x y
  rw [hscale, map_mul, norm_mul] at hdirect
  have hcard_pos : 0 < ‖place (Fintype.card G : ℂ)‖ := by
    exact norm_pos_iff.mpr ((map_ne_zero_iff place place.injective).mpr
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  rw [mul_comm (Real.exp β)]
  exact (le_inv_mul_iff₀ hcard_pos).mpr hdirect

/-- The central-action denominator bound with the explicit p-adic cardinality factor. -/
theorem norm_inner_starProjection_centralAverage_le_exp_padic [Fintype G]
    {p : ℕ} [Fact p.Prime] (place : ℂ →+* ℂ_[p]) (T : G →* E →ₗᵢ[ℂ] E)
    (φ : E) (hφ : ∀ z, T z φ = φ)
    (Λ : Module.End ℂ (ℂ ∙ φ)) (β : ℝ) (x y : E)
    (hdet : Real.exp (-β) ≤ ‖place (LinearMap.det Λ)‖)
    (hpair : ‖place (inner ℂ (∑ g : G, T g x)
      ((Λ ((ℂ ∙ φ).orthogonalProjectionOnto y) : ℂ ∙ φ) : E))‖ ≤ 1) :
    ‖place (inner ℂ ((ℂ ∙ φ).starProjection x) ((ℂ ∙ φ).starProjection y))‖ ≤
      Real.exp β * (p : ℝ) ^ padicValNat p (Fintype.card G) := by
  have hnorm := PadicComplex.norm_extends' p (Fintype.card G : ℚ_[p])
  simp only [map_natCast, PadicComplex.coe_natCast] at hnorm
  have hcard : ‖place (Fintype.card G : ℂ)‖⁻¹ = (p : ℝ) ^ padicValNat p (Fintype.card G) := by
    rw [map_natCast, hnorm, Padic.norm_natCast_eq_zpow Fintype.card_ne_zero, zpow_neg, inv_inv,
      zpow_natCast]
  simpa only [hcard] using
    norm_inner_starProjection_centralAverage_le_exp place T φ hφ Λ β x y hdet hpair

end TauCeti.ThetaLift
