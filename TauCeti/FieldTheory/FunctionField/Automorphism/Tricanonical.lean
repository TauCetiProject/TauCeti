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
