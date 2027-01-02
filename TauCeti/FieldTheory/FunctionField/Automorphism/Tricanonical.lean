/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.Pluricanonical
public import TauCeti.FieldTheory.FunctionField.Consequences.LinearSystem.Separation
public import TauCeti.FieldTheory.FunctionField.Automorphism.Rigidity
public import TauCeti.LinearAlgebra.Projectivization.Action
import TauCeti.FieldTheory.FunctionField.Consequences.LinearSystem.Generation

/-!
# Faithfulness of the tricanonical projective action

Over algebraically closed constants, automorphisms of a function field of genus at least two
act faithfully on the projective space of tricanonical sections. This holds in every
characteristic, including when the Weierstrass gaps coincide in the constant field.

More generally, the projective action on `L(nW)` is faithful when `deg(nW) ≥ 2g + 1`.
The representation uses the rational frame given by a nonzero Weil differential.
Only the identity automorphism acts by a scalar: such an action preserves the vanishing of
every section at every place, and sections of this degree separate distinct places. Rigidity
then detects the automorphism itself. The projective action is expressed as a homomorphism
into permutations of projective space, using Mathlib's action of the general linear group.
This supplies a faithful projective realization of the automorphism group for the
tricanonical model of the curve.

Over any exact constant field, an invertible scalar multiple of the action of an automorphism on
`L(nW)` determines the automorphism, since the ratios of sections generate the function field
(`TauCeti.eq_of_smul_pluricanonicalRepresentation_eq`).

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

/-- Only the identity automorphism acts by a scalar on `n`-canonical sections over
algebraically closed constants, provided the divisor has degree at least `2g + 1`. -/
theorem eq_one_of_pluricanonicalRepresentation_eq_smul [IsAlgClosed k] (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω))
    (σ : F ≃ₐ[k] F) (a : k)
    (hσ : ∀ f, pluricanonicalRepresentation hF hex hmem hω n σ f = a • f) : σ = 1 := by
  have hfix (P : Place k F) : σ • P = P := by
    by_contra hP
    obtain ⟨f, hf, hf0, hfP, hfQ⟩ :=
      Divisor.exists_mem_ord_eq_and_lt_ord_of_ne hF hex (Ne.symm hP)
        (D := n • weilDifferentialDivisor hF hex hmem hω)
        (by simpa only [(σ • P).degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
          Nat.cast_one, map_nsmul, nsmul_eq_mul, Order.add_one_le_iff] using hdeg)
    have ha : a ≠ 0 := by
      intro ha
      have hz := hσ ⟨f, hf⟩
      rw [ha, zero_smul] at hz
      have this := (map_eq_zero_iff _
        ((pluricanonicalRepresentation hF hex hmem hω n).apply_bijective σ).injective).mp hz
      exact hf0 (congrArg Subtype.val this)
    have heq := ord_pluricanonicalRepresentation_apply_add_coeff hF hex hmem hω n σ P
      ⟨f, hf⟩ hf0
    rw [hσ] at heq
    simp only [Submodule.coe_smul, Algebra.smul_def] at heq
    rw [(σ • P).ord_mul (by simpa using (algebraMap k F).injective.ne ha) hf0,
      Place.ord_algebraMap] at heq
    omega
  have : Infinite (Place k F) := Place.infinite hF
  obtain ⟨S, hS⟩ := Finset.exists_card_eq (α := Place k F) (2 * genus k F + 3)
  exact eq_one_of_two_mul_genus_add_three_le_card hF hex
    (fun P _ ↦ ⟨P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, hfix P⟩) hS.ge

/-- An invertible scalar multiple of the `n`-canonical action determines the automorphism,
provided `deg(nW) ≥ 2g + 1`: the two automorphisms agree on the ratios of `n`-canonical sections,
which generate `F`. No hypothesis on `k` beyond exactness is needed. -/
theorem eq_of_smul_pluricanonicalRepresentation_eq (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω))
    {σ τ : F ≃ₐ[k] F} {a c : k}
    (hu : IsUnit (a • pluricanonicalRepresentation hF hex hmem hω n σ))
    (h : a • pluricanonicalRepresentation hF hex hmem hω n σ =
      c • pluricanonicalRepresentation hF hex hmem hω n τ) :
    σ = τ := by
  have hdeg' : 2 * (genus k F : ℤ) + 1 ≤
      Divisor.degree (n • weilDifferentialDivisor hF hex hmem hω) := by
    rw [map_nsmul, nsmul_eq_mul]
    omega
  obtain ⟨t, ht, ht0⟩ := (Submodule.ne_bot_iff _).mp
    (Divisor.riemannRochSpace_ne_bot_of_genus_le_degree hF
      (D := n • weilDifferentialDivisor hF hex hmem hω) (by omega))
  -- a scalar zero map is invertible only on the zero space
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, isUnit_zero_iff] at hu
    exact ht0 (congrArg Subtype.val (LinearMap.congr_fun hu ⟨t, ht⟩)).symm
  set m := weilDifferentialMultiplier hF hex hmem hω
  have hσ (f : riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :
      algebraMap k F a * m σ ^ n * σ f = algebraMap k F c * m τ ^ n * τ f := by
    have := congrArg Subtype.val (LinearMap.congr_fun h f)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, Submodule.coe_smul,
      coe_pluricanonicalRepresentation_apply, coe_pluricanonicalRepresentation_apply,
      Algebra.smul_def, Algebra.smul_def] at this
    simpa only [mul_assoc] using this
  have ht' : algebraMap k F a * m σ ^ n * σ t ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr ha)
      (pow_ne_zero n (weilDifferentialMultiplier_ne_zero hF hex hmem hω σ)))
      ((map_ne_zero σ).mpr ht0)
  refine AlgEquiv.coe_toAlgHom_injective <| AlgHom.ext_of_fieldAdjoin_eq_top
    (Divisor.adjoin_div_riemannRochSpace_eq_top hF hex hdeg' ht0) ?_
  rintro _ ⟨f, hf, rfl⟩
  have hf' : algebraMap k F a * m σ ^ n * σ f = algebraMap k F c * m τ ^ n * τ f := hσ ⟨f, hf⟩
  have ht'' : algebraMap k F a * m σ ^ n * σ t = algebraMap k F c * m τ ^ n * τ t := hσ ⟨t, ht⟩
  change σ (f / t) = τ (f / t)
  rw [map_div₀, map_div₀, ← mul_div_mul_left (σ f) (σ t) (left_ne_zero_of_mul ht'), hf', ht'',
    mul_div_mul_left _ _ (left_ne_zero_of_mul (ht'' ▸ ht'))]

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
over algebraically closed constants when the divisor has degree at least `2g + 1`. -/
@[simp]
theorem pluricanonicalProjectiveHom_eq_one_iff [IsAlgClosed k] (n : ℕ)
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

/-- The projective `n`-canonical action is faithful over algebraically closed constants
when the divisor has degree at least `2g + 1`, in every characteristic. -/
theorem pluricanonicalProjectiveHom_injective [IsAlgClosed k] (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω)) :
    Function.Injective (pluricanonicalProjectiveHom hF hex hmem hω n) :=
  (injective_iff_map_eq_one' _).2
    (pluricanonicalProjectiveHom_eq_one_iff hF hex hmem hω n hdeg)

/-- The projective tricanonical action of the automorphism group is faithful in genus at least
two over algebraically closed constants, with no restriction on the characteristic. -/
theorem pluricanonicalProjectiveHom_three_injective [IsAlgClosed k] (hg : 2 ≤ genus k F) :
    Function.Injective (pluricanonicalProjectiveHom hF hex hmem hω 3) := by
  apply pluricanonicalProjectiveHom_injective hF hex hmem hω 3
  rw [degree_weilDifferentialDivisor hF hex hmem hω]
  omega

end TauCeti
