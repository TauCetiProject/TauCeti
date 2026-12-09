/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.Fourier.Pontryagin.Torus
public import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector

/-!
# Weight decompositions of representations of compact commutative groups

Let `ρ` be a finite-dimensional complex representation of a compact commutative group `G` whose
matrix coefficients `g ↦ f (ρ g v)` are continuous. This file proves that `ρ` is a sum of
characters: its joint eigenspaces

`V_χ = {v | ∀ g, ρ g v = χ g • v}`, for `χ : G →* ℂˣ`,

span `V` (`Representation.iSup_iInf_eigenspace_unitHom_eq_top_of_continuous`), and each
character `χ` with `V_χ ≠ 0` is continuous with values in the unit circle
(`Representation.continuous_coe_of_iInf_eigenspace_ne_bot`,
`Representation.norm_coe_eq_one_of_iInf_eigenspace_ne_bot`), so it defines an element
`Representation.pontryaginDualOfIInfEigenspaceNeBot` of the Pontryagin dual. Hence `V` has a
basis of weight vectors: a basis `b` and continuous characters `χⱼ : G → S¹` with
`ρ g (b j) = χⱼ g • b j` (`Representation.exists_basis_apply_eq_smul_of_continuous`).

Both statements come from complete reducibility of continuous representations of compact groups
(`Representation.isSemisimpleRepresentation_of_continuous`): a semisimple finite-dimensional
complex representation of a commutative group is spanned by common eigenvectors
(`Representation.span_setOf_forall_apply_eq_smul_eq_top`,
`Representation.exists_basis_forall_apply_eq_smul`), and the eigenvalues of a common eigenvector
form a character (`MonoidHom.unitHomOfJointEigenvector`).

For the torus `T = (S¹)^ι`, every continuous character is `t ↦ ∏ᵢ tᵢ ^ aᵢ` for a unique integer
weight `a ∈ ℤ^ι` (`TauCeti.circleProductCharacter_surjective`). So a continuous finite-dimensional
complex representation of the torus has a basis in which `t` acts diagonally by the monomials
`∏ᵢ tᵢ ^ aⱼᵢ` (`Representation.exists_basis_apply_eq_prod_zpow_smul_of_continuous`): it is a sum
of weight lines. Equivariant invariants of a torus representation, such as the equivariant Euler
class of its Borel construction or the isotropy weights at a fixed point of a torus action, are
computed through this splitting.

## Main results

* `Representation.iSup_iInf_eigenspace_unitHom_eq_top_of_continuous`: the joint eigenspaces of
  a continuous finite-dimensional complex representation of a compact commutative group span.
* `Representation.continuous_coe_of_iInf_eigenspace_ne_bot`,
  `Representation.norm_coe_eq_one_of_iInf_eigenspace_ne_bot`: a character occurring in such a
  representation is continuous and unitary.
* `Representation.pontryaginDualOfIInfEigenspaceNeBot`: such a character as an element of the
  Pontryagin dual.
* `Representation.exists_basis_apply_eq_smul_of_continuous`: such a representation has a basis
  of weight vectors with continuous characters into the circle.
* `Representation.exists_basis_apply_eq_prod_zpow_smul_of_continuous`: for the torus `(S¹)^ι`,
  the weights are integer vectors `a ∈ ℤ^ι`, acting by `t ↦ ∏ᵢ tᵢ ^ aᵢ`.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter II (representations of tori).
* D. Bump, *Lie Groups*, second edition, Springer GTM 225 (2013), Chapter 2, Proposition 2.1
  (complete reducibility).
-/

public section

open Module Set

namespace Representation

section Continuous

variable {G V : Type*} [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]

/-- A character whose joint eigenspace is nonzero is read off from a matrix coefficient, so it is
continuous as soon as the matrix coefficients of `ρ` are. -/
theorem continuous_coe_of_iInf_eigenspace_ne_bot [Monoid G] (ρ : Representation ℂ G V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) {χ : G →* ℂˣ}
    (hχ : ⨅ g, Module.End.eigenspace (ρ g) (χ g) ≠ ⊥) : Continuous fun g ↦ (χ g : ℂ) := by
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.mp hχ
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ V, f v ≠ 0 := by
    by_contra! h
    exact hv0 ((forall_dual_apply_eq_zero_iff ℂ v).mp h)
  have hv' : ∀ g, ρ g v = (χ g : ℂ) • v := fun g ↦
    Module.End.mem_eigenspace_iff.mp (Submodule.mem_iInf _ |>.mp hv g)
  convert (hρ f v).div_const (f v) using 2 with g
  rw [hv', map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hf]

variable [Group G] [ContinuousInv G] [CompactSpace G]

/-- A character occurring in a representation of a compact group with continuous matrix
coefficients takes values in the unit circle. -/
theorem norm_coe_eq_one_of_iInf_eigenspace_ne_bot (ρ : Representation ℂ G V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) {χ : G →* ℂˣ}
    (hχ : ⨅ g, Module.End.eigenspace (ρ g) (χ g) ≠ ⊥) (g : G) : ‖(χ g : ℂ)‖ = 1 :=
  ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace_of_group
    ⟨(Units.coeHom ℂ).comp χ, continuous_coe_of_iInf_eigenspace_ne_bot ρ hρ hχ⟩ g

/-- A character `χ : G →* ℂˣ` occurring in a representation of a compact group with continuous
matrix coefficients, as an element of the Pontryagin dual: it is continuous
(`Representation.continuous_coe_of_iInf_eigenspace_ne_bot`) and circle-valued
(`Representation.norm_coe_eq_one_of_iInf_eigenspace_ne_bot`). -/
def pontryaginDualOfIInfEigenspaceNeBot (ρ : Representation ℂ G V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) {χ : G →* ℂˣ}
    (hχ : ⨅ g, Module.End.eigenspace (ρ g) (χ g) ≠ ⊥) : PontryaginDual G where
  toFun g :=
    ⟨χ g, mem_sphere_zero_iff_norm.mpr (norm_coe_eq_one_of_iInf_eigenspace_ne_bot ρ hρ hχ g)⟩
  map_one' := Circle.ext (by simp)
  map_mul' g h := Circle.ext (congrArg Units.val (map_mul χ g h))
  continuous_toFun := (continuous_coe_of_iInf_eigenspace_ne_bot ρ hρ hχ).subtype_mk _

/-- The circle-valued character `ρ.pontryaginDualOfIInfEigenspaceNeBot hρ hχ` takes the values of
`χ`. -/
@[simp]
theorem coe_pontryaginDualOfIInfEigenspaceNeBot_apply (ρ : Representation ℂ G V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) {χ : G →* ℂˣ}
    (hχ : ⨅ g, Module.End.eigenspace (ρ g) (χ g) ≠ ⊥) (g : G) :
    (ρ.pontryaginDualOfIInfEigenspaceNeBot hρ hχ g : ℂ) = χ g := (rfl)

end Continuous

variable {G V : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **A representation of a compact commutative group is a sum of characters.** For a
finite-dimensional complex representation of a compact commutative group with continuous matrix
coefficients, the joint eigenspaces `{v | ∀ g, ρ g v = χ g • v}`, `χ : G →* ℂˣ`, span the
whole space. -/
theorem iSup_iInf_eigenspace_unitHom_eq_top_of_continuous (ρ : Representation ℂ G V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) :
    ⨆ χ : G →* ℂˣ, ⨅ g, Module.End.eigenspace (ρ g) (χ g) = ⊤ := by
  have := isSemisimpleRepresentation_of_continuous ρ hρ
  -- The common eigenvectors span, and each nonzero one lies in the space of its character.
  refine eq_top_iff.mpr ((span_setOf_forall_apply_eq_smul_eq_top ρ).ge.trans
    (Submodule.span_le.mpr fun v hv ↦ ?_))
  rcases eq_or_ne v 0 with rfl | hv0
  · exact zero_mem _
  choose c hc using hv
  have hmem (g : G) : v ∈ Module.End.eigenspace (ρ g) (c g) :=
    Module.End.mem_eigenspace_iff.mpr (hc g)
  exact Submodule.mem_iSup_of_mem (MonoidHom.unitHomOfJointEigenvector ρ c v hv0 hmem)
    (Submodule.mem_iInf _ |>.mpr (by simpa only [MonoidHom.unitHomOfJointEigenvector_apply]))

/-- **Weight bases of representations of compact commutative groups.** A finite-dimensional
complex representation of a compact commutative group with continuous matrix coefficients has a
basis `b` of weight vectors: there are continuous characters `χⱼ : G → S¹` with
`ρ g (b j) = χⱼ g • b j` for every `g` and `j`. -/
theorem exists_basis_apply_eq_smul_of_continuous (ρ : Representation ℂ G V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (χ : Fin (finrank ℂ V) → PontryaginDual G),
      ∀ g j, ρ g (b j) = (χ j g : ℂ) • b j := by
  have := isSemisimpleRepresentation_of_continuous ρ hρ
  obtain ⟨s, b, hb⟩ := exists_basis_forall_apply_eq_smul ρ
  -- The eigenvalues of each basis vector form a character, which is continuous and unitary.
  have hweight (i : s) : ∃ χ : PontryaginDual G, ∀ g, ρ g (b i) = (χ g : ℂ) • b i := by
    choose c hc using hb i
    have hmem (g : G) : b i ∈ Module.End.eigenspace (ρ g) (c g) :=
      Module.End.mem_eigenspace_iff.mpr (hc g)
    have hne : ⨅ g, Module.End.eigenspace (ρ g)
        (MonoidHom.unitHomOfJointEigenvector ρ c (b i) (b.ne_zero i) hmem g) ≠ ⊥ :=
      Submodule.ne_bot_iff _ |>.mpr ⟨b i, Submodule.mem_iInf _ |>.mpr
        (by simpa only [MonoidHom.unitHomOfJointEigenvector_apply]), b.ne_zero i⟩
    refine ⟨ρ.pontryaginDualOfIInfEigenspaceNeBot hρ hne, fun g ↦ ?_⟩
    rw [coe_pontryaginDualOfIInfEigenspaceNeBot_apply,
      MonoidHom.unitHomOfJointEigenvector_apply, hc]
  choose χ hχ using hweight
  let e := b.indexEquiv (finBasis ℂ V)
  exact ⟨b.reindex e, fun j ↦ χ (e.symm j), fun g j ↦ by simpa using hχ (e.symm j) g⟩

/-- **Weight bases of torus representations.** A finite-dimensional complex representation of
the torus `(S¹)^ι` with continuous matrix coefficients splits into weight lines: there are a
basis `b` and integer weights `a j ∈ ℤ^ι` such that `t` acts on `b j` by the monomial
`∏ᵢ tᵢ ^ a j i`. -/
theorem exists_basis_apply_eq_prod_zpow_smul_of_continuous {ι : Type*} [Fintype ι]
    (ρ : Representation ℂ (ι → Circle) V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun t ↦ f (ρ t v)) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (a : Fin (finrank ℂ V) → ι → ℤ),
      ∀ t j, ρ t (b j) = (∏ i, (t i : ℂ) ^ a j i) • b j := by
  obtain ⟨b, χ, hχ⟩ := exists_basis_apply_eq_smul_of_continuous ρ hρ
  choose a ha using fun j ↦ TauCeti.circleProductCharacter_surjective (χ j)
  refine ⟨b, a, fun t j ↦ ?_⟩
  rw [hχ, ← ha, TauCeti.circleProductCharacter_apply, Circle.coe_prod]
  simp

end Representation
