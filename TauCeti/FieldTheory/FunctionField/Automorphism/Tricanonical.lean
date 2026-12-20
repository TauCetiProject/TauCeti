/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.Pluricanonical
public import TauCeti.FieldTheory.FunctionField.Consequences.LinearSystemSeparation
public import TauCeti.FieldTheory.FunctionField.Automorphism.Rigidity
public import TauCeti.LinearAlgebra.Projectivization.Action

/-!
# Faithfulness of the tricanonical projective action

Over algebraically closed constants, automorphisms of a function field of genus at least two
act faithfully on the projective space of tricanonical sections. This holds in every
characteristic, including when the Weierstrass gaps coincide in the constant field.

The representation on `L(3W)` uses the rational frame given by a nonzero Weil differential.
Only the identity automorphism acts by a scalar: such an action preserves the vanishing of
every section at every place, and tricanonical sections separate distinct places. Rigidity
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

/-- Only the identity automorphism acts by a scalar on tricanonical sections of a
function field of genus at least two over algebraically closed constants. -/
theorem eq_one_of_pluricanonicalRepresentation_three_eq_smul [IsAlgClosed k]
    (hg : 2 ≤ genus k F) (σ : F ≃ₐ[k] F) (a : k)
    (hσ : ∀ f, pluricanonicalRepresentation hF hex hmem hω 3 σ f = a • f) : σ = 1 := by
  have hW := isRiemannRochDivisor_weilDifferentialDivisor hF hex hmem hω
  have hfix (P : Place k F) : σ • P = P := by
    by_contra hP
    obtain ⟨f, hf, hf0, hfP, hfQ⟩ :=
      hW.exists_mem_three_nsmul_ord_eq_and_lt_ord_of_ne hF hg (Ne.symm hP)
    have ha : a ≠ 0 := by
      intro ha
      have hz := hσ ⟨f, hf⟩
      rw [ha, zero_smul] at hz
      have hback := congrArg
        (fun v ↦ pluricanonicalRepresentation hF hex hmem hω 3 σ⁻¹ v) hz
      have : (⟨f, hf⟩ : riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω)) = 0 := by
        simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
          one_apply_eq_self, map_zero] using hback
      exact hf0 (congrArg Subtype.val this)
    have heq := ord_pluricanonicalRepresentation_apply_add_coeff hF hex hmem hω 3 σ P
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

/-- The tricanonical representation induces projective transformations on its section space.
It sends the line of a section `f` to the line of `c(σ)^3 σ(f)`. -/
def tricanonicalProjectiveHom :
    (F ≃ₐ[k] F) →* Equiv.Perm
      (ℙ k ↥(riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω))) :=
  (MulAction.toPermHom
    (LinearMap.GeneralLinearGroup k
      ↥(riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω))) _).comp
    (pluricanonicalRepresentation hF hex hmem hω 3).asGroupHom

/-- The projective action is the general linear action of the pluricanonical representation. -/
@[simp]
theorem tricanonicalProjectiveHom_apply (σ : F ≃ₐ[k] F)
    (p : ℙ k ↥(riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω))) :
    tricanonicalProjectiveHom hF hex hmem hω σ p =
      (pluricanonicalRepresentation hF hex hmem hω 3).asGroupHom σ • p := (rfl)

/-- The only automorphism acting trivially on projective tricanonical sections is the identity,
over algebraically closed constants in every characteristic. -/
@[simp]
theorem tricanonicalProjectiveHom_eq_one_iff [IsAlgClosed k] (hg : 2 ≤ genus k F)
    (σ : F ≃ₐ[k] F) : tricanonicalProjectiveHom hF hex hmem hω σ = 1 ↔ σ = 1 := by
  refine ⟨fun hσ ↦ ?_, fun hσ ↦ hσ ▸ map_one _⟩
  have hfix : ∀ p : ℙ k ↥(riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω)),
      (pluricanonicalRepresentation hF hex hmem hω 3).asGroupHom σ • p = p := by
    intro p
    simpa only [tricanonicalProjectiveHom_apply, Equiv.Perm.one_apply] using
      DFunLike.congr_fun hσ p
  obtain ⟨a, ha⟩ := Projectivization.forall_smul_eq_iff_exists_smul
    ((pluricanonicalRepresentation hF hex hmem hω 3).asGroupHom σ) |>.mp hfix
  apply eq_one_of_pluricanonicalRepresentation_three_eq_smul hF hex hmem hω hg σ a
  intro f
  simpa only [Units.smul_def, Representation.asGroupHom_apply, Module.End.smul_def] using ha f

/-- The projective tricanonical action of the automorphism group is faithful in genus at least
two over algebraically closed constants, with no restriction on the characteristic. -/
theorem tricanonicalProjectiveHom_injective [IsAlgClosed k] (hg : 2 ≤ genus k F) :
    Function.Injective (tricanonicalProjectiveHom hF hex hmem hω) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  ext σ
  simp only [MonoidHom.mem_ker, Subgroup.mem_bot,
    tricanonicalProjectiveHom_eq_one_iff hF hex hmem hω hg]

end TauCeti
