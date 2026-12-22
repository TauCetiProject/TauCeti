/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Analysis.HeisenbergModel.Unitary
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Continuous

/-!
# The Schrödinger model of a Lagrangian decomposition

Let `β` be a Heisenberg datum on an abelian topological group `W`. A *Lagrangian decomposition*
of `W` is a decomposition `W = X ⊕ Y`, given as an isomorphism of topological groups
`X × Y ≃ₜ+ W`, such that `β` is `1` on `X × X` and on `Y × Y`, and `t ↦ β(·, t) ^ 2` is an
isomorphism of topological groups from `Y` onto the Pontryagin dual of `X`.

For a translation-invariant measure `μ` on `X`, the *Schrödinger operators* on `Lᵖ(X, μ)` are

`(ϱ(s + t) φ)(u) = β(s, t) * β(u, t) ^ 2 * φ(u + s)` for `s, u ∈ X` and `t ∈ Y`.

For `p < ∞`, `μ` locally finite and inner regular for sets of finite measure, `X` an `R₁` space
and `Y` first countable (for instance a Haar measure on a second countable locally compact group),
they form a representation of `β` in the sense of `TauCeti.HeisenbergDatum.Representation`: the
operators are isometries, `ϱ(x) ϱ(y) = β(x, y) ϱ(x + y)`, and `(x, φ) ↦ ϱ(x) φ` is jointly
continuous. On `L²(X, μ)` the operators are unitary, as are those of every representation of `β`
on a Hilbert space (`TauCeti.HeisenbergDatum.Representation.apply_mem_unitary`).

The operator `ϱ(s + t)` is `β(s, t)` times the polarized Schrödinger operator of `(s, t)`
(`LinearMap.polarizedSchroedingerLp`) for the circle-valued pairing `(u, t) ↦ β(u, t) ^ 2`; that
operator is an isometry and strongly continuous in `(s, t)`. The law
`ϱ(x) ϱ(y) = β(x, y) ϱ(x + y)` follows from the isotropy of `X` and `Y`.

## Main definitions

* `TauCeti.HeisenbergDatum.LagrangianDecomposition β X Y`: a Lagrangian decomposition
  `X × Y ≃ₜ+ W` of a Heisenberg datum `β` on `W`.
* `TauCeti.HeisenbergDatum.LagrangianDecomposition.schroedinger`: the Schrödinger representation
  of `β` on `Lᵖ(X, μ)` for `p < ∞`.

## Main results

* `TauCeti.HeisenbergDatum.LagrangianDecomposition.coeFn_schroedinger`: the operator of
  `s + t` is almost everywhere `φ ↦ (u ↦ β(s, t) * β(u, t) ^ 2 * φ(u + s))`.
-/

public section

noncomputable section

open MeasureTheory Multiplicative TauCeti
open scoped ENNReal

-- The Heisenberg groups of `LinearMap.polarizedSchroedingerLp` are extensions with the trivial
-- action of the space coordinates on the centre.
attribute [local instance] trivialMulDistribMulAction

namespace TauCeti.HeisenbergDatum

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] (β : HeisenbergDatum W)

/-- A *Lagrangian decomposition* of a Heisenberg datum `β` on `W`: an isomorphism of topological
groups `X × Y ≃ₜ+ W` such that `β` is `1` on the images of `X × X` and of `Y × Y`, and such that
`t ↦ (u ↦ β(u, t) ^ 2)` is an isomorphism of topological groups from `Y` onto the Pontryagin
dual of `X`. The images of `X` and `Y` in `W` are closed subgroups when `X` and `Y` are `T₁`. -/
structure LagrangianDecomposition (X Y : Type*) [AddCommGroup X] [TopologicalSpace X]
    [AddCommGroup Y] [TopologicalSpace Y] where
  /-- The decomposition `X × Y ≃ₜ+ W`. -/
  equiv : X × Y ≃ₜ+ W
  /-- `β` is `1` on `X × X`. -/
  apply_inl_inl (u u' : X) : β (equiv (u, 0)) (equiv (u', 0)) = 1
  /-- `β` is `1` on `Y × Y`. -/
  apply_inr_inr (t t' : Y) : β (equiv (0, t)) (equiv (0, t')) = 1
  /-- `t ↦ (u ↦ β(u, t) ^ 2)` is an isomorphism of topological groups from `Y` onto the
  Pontryagin dual of `X`. -/
  exists_continuousMulEquiv_pontryaginDual :
    ∃ d : Multiplicative Y ≃ₜ* PontryaginDual (Multiplicative X),
      ∀ t u, (d (ofAdd t) (ofAdd u) : ℂ) = β (equiv (u, 0)) (equiv (0, t)) ^ 2

namespace LagrangianDecomposition

variable {β} {X Y : Type*} [AddCommGroup X] [TopologicalSpace X] [AddCommGroup Y]
  [TopologicalSpace Y] (L : β.LagrangianDecomposition X Y)

/-! ### The circle-valued pairing -/

private theorem equiv_inl_add (u u' : X) :
    L.equiv (u + u', 0) = L.equiv (u, 0) + L.equiv (u', 0) := by
  rw [← map_add, Prod.mk_add_mk, add_zero]

private theorem equiv_inr_add (t t' : Y) :
    L.equiv (0, t + t') = L.equiv (0, t) + L.equiv (0, t') := by
  rw [← map_add, Prod.mk_add_mk, add_zero]

/-- The phases of the Schrödinger operators satisfy the law of a representation of `β`: for
`w = (s, t)` and `w' = (s', t')`,
`β(s, t) β(s', t') β(s, t') ^ 2 = β(s + t, s' + t') β(s + s', t + t')`, by isotropy. -/
private theorem phase_mul_phase (w w' : X × Y) :
    β (L.equiv (w.1, 0)) (L.equiv (0, w.2)) * β (L.equiv (w'.1, 0)) (L.equiv (0, w'.2)) *
        β (L.equiv (w.1, 0)) (L.equiv (0, w'.2)) ^ 2 =
      β (L.equiv w) (L.equiv w') * β (L.equiv ((w + w').1, 0)) (L.equiv (0, (w + w').2)) := by
  rcases w with ⟨s, t⟩
  rcases w' with ⟨s', t'⟩
  have hw (s : X) (t : Y) : L.equiv (s, t) = L.equiv (s, 0) + L.equiv (0, t) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hw s t, hw s' t']
  simp only [Prod.mk_add_mk, equiv_inl_add, equiv_inr_add, β.map_add_left, β.map_add_right,
    L.apply_inl_inl, L.apply_inr_inr]
  -- what is left is `β(t, s') β(s', t) = 1`
  linear_combination
    (-(β (L.equiv (s, 0)) (L.equiv (0, t)) * β (L.equiv (s', 0)) (L.equiv (0, t')) *
      β (L.equiv (s, 0)) (L.equiv (0, t')) ^ 2)) *
      β.apply_mul_apply_swap (L.equiv (0, t)) (L.equiv (s', 0))

/-- The value `β(u, t) ^ 2` as a point of the circle. -/
private def phase (u : X) (t : Y) : Circle :=
  ⟨β (L.equiv (u, 0)) (L.equiv (0, t)) ^ 2, by simp [Submonoid.unitSphere]⟩

private theorem coe_phase (u : X) (t : Y) :
    (L.phase u t : ℂ) = β (L.equiv (u, 0)) (L.equiv (0, t)) ^ 2 :=
  (rfl)

private theorem phase_add_left (u u' : X) (t : Y) :
    L.phase (u + u') t = L.phase u t * L.phase u' t := by
  refine Circle.ext ?_
  rw [Circle.coe_mul, coe_phase, coe_phase, coe_phase, equiv_inl_add, β.map_add_left, mul_pow]

private theorem phase_add_right (u : X) (t t' : Y) :
    L.phase u (t + t') = L.phase u t * L.phase u t' := by
  refine Circle.ext ?_
  rw [Circle.coe_mul, coe_phase, coe_phase, coe_phase, equiv_inr_add, β.map_add_right, mul_pow]

private theorem continuous_phase (u : X) : Continuous (L.phase u) := by
  have h : Continuous fun t ↦ (L.phase u t : ℂ) := by
    simp only [coe_phase]
    fun_prop
  exact continuous_induced_rng.2 h

/-- `t ↦ β(u, t) ^ 2`, written additively in the circle, as a `ℤ`-linear map. -/
private def phaseRight (u : X) : Y →ₗ[ℤ] Additive Circle :=
  (AddMonoidHom.mk' (fun t ↦ Additive.ofMul (L.phase u t)) fun t t' ↦ by
    rw [phase_add_right, ofMul_mul]).toIntLinearMap

private theorem phaseRight_apply (u : X) (t : Y) :
    L.phaseRight u t = Additive.ofMul (L.phase u t) := by
  simp [phaseRight]

/-- The pairing `(u, t) ↦ β(u, t) ^ 2`, written additively in the circle, as a `ℤ`-bilinear
map. -/
private def pairing : X →ₗ[ℤ] Y →ₗ[ℤ] Additive Circle :=
  (AddMonoidHom.mk' L.phaseRight fun u u' ↦ LinearMap.ext fun t ↦ by
    rw [LinearMap.add_apply, phaseRight_apply, phaseRight_apply, phaseRight_apply,
      phase_add_left, ofMul_mul]).toIntLinearMap

private theorem pairing_apply (u : X) (t : Y) :
    L.pairing u t = Additive.ofMul (L.phase u t) := by
  simp [pairing, phaseRight_apply]

/-- The inclusion of the circle into `ℂ`, as an additive character of `Additive Circle`. -/
private def circleChar : AddChar (Additive Circle) ℂ where
  toFun c := (Additive.toMul c : Circle)
  map_zero_eq_one' := by rw [toMul_zero, Circle.coe_one]
  map_add_eq_mul' a b := by rw [toMul_add, Circle.coe_mul]

private theorem circleChar_apply (c : Additive Circle) :
    circleChar c = ((Additive.toMul c : Circle) : ℂ) := by
  rw [circleChar, AddChar.coe_mk]

private theorem norm_circleChar (c : Additive Circle) : ‖circleChar c‖ = 1 := by
  rw [circleChar_apply, Circle.norm_coe]

private theorem circleChar_pairing (u : X) (t : Y) :
    circleChar (L.pairing u t) = β (L.equiv (u, 0)) (L.equiv (0, t)) ^ 2 := by
  rw [circleChar_apply, pairing_apply, toMul_ofMul, coe_phase]

/-! ### The Schrödinger operators -/

variable [MeasurableSpace X] [BorelSpace X] [ContinuousAdd X] (μ : Measure X)
  [μ.IsAddRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [ContinuousAdd X] [μ.IsAddRightInvariant] in
private theorem aestronglyMeasurable_circleChar_pairing (t : Y) :
    AEStronglyMeasurable (fun u ↦ circleChar (L.pairing u t)) μ := by
  simp only [circleChar_pairing]
  exact Continuous.aestronglyMeasurable (by fun_prop)

/-- The operator `φ ↦ (u ↦ β(u, t) ^ 2 * φ(u + s))` on `Lᵖ(X, μ)`, for `w = (s, t)`: the polarized
Schrödinger operator of `(0, w)`. -/
private def modTrans (w : X × Y) : Lp ℂ p μ →ₗᵢ[ℂ] Lp ℂ p μ where
  toLinearMap := L.pairing.polarizedSchroedingerLp circleChar ℂ μ p norm_circleChar
    (L.aestronglyMeasurable_circleChar_pairing μ)
    (L.pairing.polarizedForm.bilinearFactorSet.canonicalSection (ofAdd w))
  norm_map' := LinearMap.norm_polarizedSchroedingerLp_apply _ _ _

private theorem modTrans_modTrans (w w' : X × Y) (f : Lp ℂ p μ) :
    L.modTrans μ p w (L.modTrans μ p w' f) =
      β (L.equiv (w.1, 0)) (L.equiv (0, w'.2)) ^ 2 • L.modTrans μ p (w + w') f := by
  simp only [modTrans, LinearIsometry.coe_mk]
  rw [← mul_apply_eq_comp, ← map_mul, FactorSet.canonicalSection_mul, map_mul,
    mul_apply_eq_comp, LinearMap.BilinMap.bilinearFactorSet_apply,
    LinearMap.polarizedSchroedingerLp_inl]
  simp [circleChar_pairing]

private theorem coeFn_modTrans (w : X × Y) (f : Lp ℂ p μ) :
    L.modTrans μ p w f =ᵐ[μ] fun u ↦ β (L.equiv (u, 0)) (L.equiv (0, w.2)) ^ 2 • f (u + w.1) := by
  filter_upwards [LinearMap.coeFn_polarizedSchroedingerLp norm_circleChar
    (L.aestronglyMeasurable_circleChar_pairing μ)
    (L.pairing.polarizedForm.bilinearFactorSet.canonicalSection (ofAdd w)) f] with u hu
  simp only [modTrans, LinearIsometry.coe_mk, hu]
  simp [circleChar_pairing]

/-- The Schrödinger operator of `L.equiv w`, for `w = (s, t)`:
`φ ↦ (u ↦ β(s, t) * β(u, t) ^ 2 * φ(u + s))`. -/
private def op (w : X × Y) : Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  β (L.equiv (w.1, 0)) (L.equiv (0, w.2)) • (L.modTrans μ p w).toContinuousLinearMap

private theorem op_apply (w : X × Y) (f : Lp ℂ p μ) :
    L.op μ p w f = β (L.equiv (w.1, 0)) (L.equiv (0, w.2)) • L.modTrans μ p w f :=
  (rfl)

private theorem norm_op_apply (w : X × Y) (f : Lp ℂ p μ) : ‖L.op μ p w f‖ = ‖f‖ := by
  rw [op_apply, norm_smul, β.norm_apply, one_mul, LinearIsometry.norm_map]

private theorem lipschitzWith_op (w : X × Y) : LipschitzWith 1 (L.op μ p w) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_op_apply, NNReal.coe_one, one_mul]

private theorem op_op (w w' : X × Y) (f : Lp ℂ p μ) :
    L.op μ p w (L.op μ p w' f) = β (L.equiv w) (L.equiv w') • L.op μ p (w + w') f := by
  rw [op_apply, op_apply, op_apply, map_smul, modTrans_modTrans, smul_smul, smul_smul, smul_smul,
    phase_mul_phase]

variable [FirstCountableTopology Y] [R1Space X] [μ.InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure μ]

private theorem continuous_modTrans_apply (hp : p ≠ ∞) (f : Lp ℂ p μ) :
    Continuous fun w ↦ L.modTrans μ p w f := by
  have hψ : Continuous circleChar := (continuous_congr circleChar_apply).2 (by fun_prop)
  have hB (u : X) : Continuous (L.pairing u) :=
    (continuous_congr (L.pairing_apply u)).2 (continuous_ofMul.comp (L.continuous_phase u))
  have hσ : Continuous fun w : X × Y ↦
      L.pairing.polarizedForm.bilinearFactorSet.canonicalSection (ofAdd w) :=
    (FactorSet.continuous_canonicalSection _).comp continuous_ofAdd
  exact (LinearMap.continuous_polarizedSchroedingerLp_apply hp norm_circleChar
    (L.aestronglyMeasurable_circleChar_pairing μ) hψ hB f).comp hσ

private theorem continuous_op_uncurry (hp : p ≠ ∞) :
    Continuous fun q : W × Lp ℂ p μ ↦ L.op μ p (L.equiv.symm q.1) q.2 := by
  refine continuous_prod_of_continuous_lipschitzWith'
    (fun q : W × Lp ℂ p μ ↦ L.op μ p (L.equiv.symm q.1) q.2) 1
    (fun z ↦ by exact L.lipschitzWith_op μ p (L.equiv.symm z)) fun f ↦ ?_
  have hc : Continuous fun w : X × Y ↦ β (L.equiv (w.1, 0)) (L.equiv (0, w.2)) := by fun_prop
  exact (hc.smul (L.continuous_modTrans_apply μ p hp f)).comp L.equiv.symm.continuous

/-- **The Schrödinger representation** of `β` on `Lᵖ(X, μ)`, `p < ∞`, attached to a Lagrangian
decomposition `L` and a translation-invariant measure `μ` on `X` that is locally finite and inner
regular for sets of finite measure (for instance a Haar measure on a second countable locally
compact group): `(ϱ(s + t) φ)(u) = β(s, t) * β(u, t) ^ 2 * φ(u + s)` for `s, u ∈ X` and `t ∈ Y`
(`TauCeti.HeisenbergDatum.LagrangianDecomposition.coeFn_schroedinger`). For `p = 2` the operators
are unitary (`TauCeti.HeisenbergDatum.Representation.apply_mem_unitary`). -/
def schroedinger (hp : p ≠ ∞) : β.Representation (Lp ℂ p μ) where
  toFun z := L.op μ p (L.equiv.symm z)
  apply_apply' z z' f := by
    obtain ⟨w, rfl⟩ := L.equiv.surjective z
    obtain ⟨w', rfl⟩ := L.equiv.surjective z'
    rw [← map_add, ContinuousAddEquiv.symm_apply_apply, ContinuousAddEquiv.symm_apply_apply,
      ContinuousAddEquiv.symm_apply_apply, op_op]
  norm_apply' z f := L.norm_op_apply μ p _ f
  continuous_uncurry' := L.continuous_op_uncurry μ p hp

private theorem schroedinger_apply_eq_op (hp : p ≠ ∞) (z : W) :
    L.schroedinger μ p hp z = L.op μ p (L.equiv.symm z) :=
  (rfl)

/-- The Schrödinger operator of `s + t` is almost everywhere
`φ ↦ (u ↦ β(s, t) * β(u, t) ^ 2 * φ(u + s))`. -/
theorem coeFn_schroedinger (hp : p ≠ ∞) (s : X) (t : Y) (f : Lp ℂ p μ) :
    L.schroedinger μ p hp (L.equiv (s, t)) f =ᵐ[μ] fun u ↦
      β (L.equiv (s, 0)) (L.equiv (0, t)) * β (L.equiv (u, 0)) (L.equiv (0, t)) ^ 2 *
        f (u + s) := by
  rw [schroedinger_apply_eq_op, ContinuousAddEquiv.symm_apply_apply, op_apply]
  filter_upwards [Lp.coeFn_smul (β (L.equiv (s, 0)) (L.equiv (0, t))) (L.modTrans μ p (s, t) f),
    L.coeFn_modTrans μ p (s, t) f] with u h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul, smul_eq_mul, mul_assoc]

end LagrangianDecomposition

end TauCeti.HeisenbergDatum
