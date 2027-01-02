/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.Pluricanonical
public import TauCeti.LinearAlgebra.Projectivization.Action
import TauCeti.FieldTheory.FunctionField.Consequences.LinearSystem.Generation
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Faithfulness of the tricanonical projective action

Automorphisms of a function field of genus at least two, with exact constants, act faithfully
on the projective space of tricanonical sections. This holds in every characteristic, and the
constant field need not be algebraically closed.

More generally, the projective action on `L(nW)` is faithful when `deg(nW) ≥ 2g + 1`.
The representation uses the rational frame given by a nonzero Weil differential.
Only the identity automorphism acts by a scalar: if `ρₙ(σ)` multiplies every section by the
same constant, then `σ` fixes every ratio of two sections, and such ratios generate the
function field in this degree. The projective action is expressed as a homomorphism
into permutations of projective space, using Mathlib's action of the general linear group.
This supplies a faithful projective realization of the automorphism group for the
tricanonical model of the curve.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, Section 2, first lemma.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Corollary IV.3.2.
-/

public noncomputable section

open scoped LinearAlgebra.Projectivization

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
  {ω : Module.Dual k ↥(repartitionSpace k F)}
  (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0)

/-- Only the identity automorphism acts by a scalar on `n`-canonical sections, provided the
divisor has degree at least `2g + 1`. -/
theorem eq_one_of_pluricanonicalRepresentation_eq_smul (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω))
    (σ : F ≃ₐ[k] F) (a : k)
    (hσ : ∀ f, pluricanonicalRepresentation hF hex hmem hω n σ f = a • f) : σ = 1 := by
  have hdeg' : 2 * (genus k F : ℤ) + 1 ≤
      Divisor.degree (n • weilDifferentialDivisor hF hex hmem hω) := by
    rw [map_nsmul, nsmul_eq_mul]
    omega
  obtain ⟨t, ht, ht0⟩ := (Submodule.ne_bot_iff _).mp
    (Divisor.riemannRochSpace_ne_bot_of_genus_le_degree hF
      (D := n • weilDifferentialDivisor hF hex hmem hω) (by omega))
  -- the scalar is nonzero, since `ρₙ(σ)` does not kill the nonzero section `t`
  have ha : a ≠ 0 := by
    rintro rfl
    have hz := hσ ⟨t, ht⟩
    rw [zero_smul] at hz
    exact ht0 (congrArg Subtype.val ((map_eq_zero_iff _
      ((pluricanonicalRepresentation hF hex hmem hω n).apply_bijective σ).injective).mp hz))
  -- The common multiplier cancels in ratios, which generate the function field.
  let c := algebraMap k F a⁻¹ * weilDifferentialMultiplier hF hex hmem hω σ ^ n
  have hc : c ≠ 0 := mul_ne_zero (by simpa using ha)
    (pow_ne_zero n (weilDifferentialMultiplier_ne_zero hF hex hmem hω σ))
  have hmul (f : riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :
      c * σ (f : F) = f := by
    have hf := congrArg Subtype.val (hσ f)
    simp only [Submodule.coe_smul, coe_pluricanonicalRepresentation_apply,
      Algebra.smul_def] at hf
    rw [mul_assoc, hf, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  exact IntermediateField.algEquiv_eq_one_of_adjoin_eq_top
    (Divisor.adjoin_div_riemannRochSpace_eq_top hF hex hdeg' ht0) (by
      rintro _ ⟨f, hf, rfl⟩
      dsimp only
      rw [map_div₀, ← mul_div_mul_left _ _ hc, hmul ⟨f, hf⟩, hmul ⟨t, ht⟩])

/-- The `n`-canonical representation induces projective transformations on its section space.
It sends the line of a section `f` to the line of `c(σ)^n σ(f)`. -/
def pluricanonicalProjectiveHom (n : ℕ) :
    (F ≃ₐ[k] F) →* Equiv.Perm
      (ℙ k ↥(riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω))) :=
  (MulAction.toPermHom
    (LinearMap.GeneralLinearGroup k
      ↥(riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω))) _).comp
    (pluricanonicalRepresentation hF hex hmem hω n).asGroupHom

/-- The projective action is the general linear action of the pluricanonical representation. -/
@[simp]
theorem pluricanonicalProjectiveHom_apply (n : ℕ) (σ : F ≃ₐ[k] F)
    (p : ℙ k ↥(riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω))) :
    pluricanonicalProjectiveHom hF hex hmem hω n σ p =
      (pluricanonicalRepresentation hF hex hmem hω n).asGroupHom σ • p := (rfl)

/-- The only automorphism acting trivially on projective `n`-canonical sections is the identity,
when the divisor has degree at least `2g + 1`. -/
@[simp]
theorem pluricanonicalProjectiveHom_eq_one_iff (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω))
    (σ : F ≃ₐ[k] F) : pluricanonicalProjectiveHom hF hex hmem hω n σ = 1 ↔ σ = 1 := by
  refine ⟨fun hσ ↦ ?_, fun hσ ↦ hσ ▸ map_one _⟩
  have hfix : ∀ p : ℙ k ↥(riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)),
      (pluricanonicalRepresentation hF hex hmem hω n).asGroupHom σ • p = p := by
    intro p
    simpa only [pluricanonicalProjectiveHom_apply, Equiv.Perm.one_apply] using
      DFunLike.congr_fun hσ p
  obtain ⟨a, ha⟩ := Projectivization.forall_smul_eq_iff_exists_smul
    ((pluricanonicalRepresentation hF hex hmem hω n).asGroupHom σ) |>.mp hfix
  apply eq_one_of_pluricanonicalRepresentation_eq_smul hF hex hmem hω n hdeg σ a
  intro f
  simpa only [Units.smul_def, Representation.asGroupHom_apply, Module.End.smul_def] using ha f

/-- The projective `n`-canonical action is faithful when the divisor has degree at least
`2g + 1`, in every characteristic. -/
theorem pluricanonicalProjectiveHom_injective (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω)) :
    Function.Injective (pluricanonicalProjectiveHom hF hex hmem hω n) :=
  (injective_iff_map_eq_one' _).2
    (pluricanonicalProjectiveHom_eq_one_iff hF hex hmem hω n hdeg)

/-- The projective tricanonical action of the automorphism group is faithful in genus at least
two, with no restriction on the characteristic. -/
theorem pluricanonicalProjectiveHom_three_injective (hg : 2 ≤ genus k F) :
    Function.Injective (pluricanonicalProjectiveHom hF hex hmem hω 3) := by
  apply pluricanonicalProjectiveHom_injective hF hex hmem hω 3
  rw [degree_weilDifferentialDivisor hF hex hmem hω]
  omega

end TauCeti
