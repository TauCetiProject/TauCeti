/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.Fourier.Pontryagin.Torus
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
public import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Normed.Ring.CompactMonoid

/-!
# Weight decompositions of representations of compact commutative groups

Let `ρ` be a finite-dimensional complex representation of a compact commutative group `G` whose
matrix coefficients `g ↦ f (ρ g v)` are continuous. This file proves that `ρ` is a sum of
characters: its joint eigenspaces

`V_χ = {v | ∀ g, ρ g v = χ g • v}`, for `χ : G →* ℂˣ`,

span `V` (`Representation.iSup_iInf_eigenspace_eq_top_of_continuous`), and each character `χ`
with `V_χ ≠ 0` is continuous with values in the unit circle
(`Representation.continuous_coe_of_iInf_eigenspace_ne_bot`,
`Representation.norm_coe_eq_one_of_iInf_eigenspace_ne_bot`). Hence `V` has a basis of weight
vectors: a basis `b` and continuous characters `χⱼ : G → S¹` with `ρ g (b j) = χⱼ g • b j`
(`Representation.exists_basis_apply_eq_smul_of_continuous`).

The spanning statement combines complete reducibility of continuous representations of compact
groups (`Representation.isSemisimpleRepresentation_of_continuous`) with the existence of a joint
eigenvector for a commuting family of endomorphisms of a nonzero finite-dimensional complex
space (`TauCeti.exists_unitHom_jointEigenvector_of_pairwise_commute_of_isAlgClosed`): the sum of
the joint eigenspaces is a subrepresentation, and a nonzero invariant complement of it would
contain a further joint eigenvector.

For the torus `T = (S¹)^ι`, every continuous character is `t ↦ ∏ᵢ tᵢ ^ aᵢ` for a unique integer
weight `a ∈ ℤ^ι` (`TauCeti.circleProductCharacter_surjective`). So a continuous finite-dimensional
complex representation of the torus has a basis in which `t` acts diagonally by the monomials
`∏ᵢ tᵢ ^ aⱼᵢ` (`Representation.exists_basis_apply_eq_prod_zpow_smul_of_continuous`): it is a sum
of weight lines. Equivariant invariants of a torus representation, such as the equivariant Euler
class of its Borel construction or the isotropy weights at a fixed point of a torus action, are
computed through this splitting.

## Main results

* `Representation.iSup_iInf_eigenspace_eq_top_of_continuous`: the joint eigenspaces of a
  continuous finite-dimensional complex representation of a compact commutative group span.
* `Representation.continuous_coe_of_iInf_eigenspace_ne_bot`,
  `Representation.norm_coe_eq_one_of_iInf_eigenspace_ne_bot`: a character occurring in such a
  representation is continuous and unitary.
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
theorem continuous_coe_of_iInf_eigenspace_ne_bot [Monoid G] {ρ : Representation ℂ G V}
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

/-- A character occurring in a representation of a compact group with continuous matrix
coefficients takes values in the unit circle. -/
theorem norm_coe_eq_one_of_iInf_eigenspace_ne_bot [Group G] [ContinuousInv G] [CompactSpace G]
    {ρ : Representation ℂ G V}
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) {χ : G →* ℂˣ}
    (hχ : ⨅ g, Module.End.eigenspace (ρ g) (χ g) ≠ ⊥) (g : G) : ‖(χ g : ℂ)‖ = 1 :=
  ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace_of_group
    ⟨(Units.coeHom ℂ).comp χ, continuous_coe_of_iInf_eigenspace_ne_bot hρ hχ⟩ g

end Continuous

variable {G V : Type*} [CommGroup G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

/-- The joint eigenspaces of a representation of a commutative group are subrepresentations. -/
theorem apply_mem_iInf_eigenspace (χ : G →* ℂˣ) (g : G) {v : V}
    (hv : v ∈ ⨅ h, Module.End.eigenspace (ρ h) (χ h)) :
    ρ g v ∈ ⨅ h, Module.End.eigenspace (ρ h) (χ h) := by
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hv ⊢
  intro h
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hv h, map_smul]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional ℂ V]

/-- **A representation of a compact commutative group is a sum of characters.** For a
finite-dimensional complex representation of a compact commutative group with continuous matrix
coefficients, the joint eigenspaces `{v | ∀ g, ρ g v = χ g • v}`, `χ : G →* ℂˣ`, span the
whole space. -/
theorem iSup_iInf_eigenspace_eq_top_of_continuous
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) :
    ⨆ χ : G →* ℂˣ, ⨅ g, Module.End.eigenspace (ρ g) (χ g) = ⊤ := by
  set S := ⨆ χ : G →* ℂˣ, ⨅ g, Module.End.eigenspace (ρ g) (χ g)
  -- The sum of the joint eigenspaces is a subrepresentation, which has an invariant complement.
  have hS (g : G) : S ≤ S.comap (ρ g) := iSup_le fun χ v hv ↦
    Submodule.mem_iSup_of_mem χ (apply_mem_iInf_eigenspace χ g hv)
  let σ : Subrepresentation ρ := ⟨S, fun g _ hv ↦ hS g hv⟩
  have := isSemisimpleRepresentation_of_continuous ρ hρ
  obtain ⟨τ, hστ⟩ := exists_isCompl σ
  have hc : IsCompl S τ.toSubmodule := Subrepresentation.isCompl_toSubmodule.mpr hστ
  -- A nonzero complement would contain a joint eigenvector, which lies in `S`.
  suffices hτ : τ.toSubmodule = ⊥ by simpa [hτ] using hc.sup_eq_top
  by_contra hτ
  have : Nontrivial τ.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hτ
  obtain ⟨χ, w, hw, hwχ⟩ :=
    TauCeti.exists_unitHom_jointEigenvector_of_pairwise_commute_of_isAlgClosed
      τ.toRepresentation fun g h _ ↦ (Commute.all g h).map τ.toRepresentation
  have hwS : (w : V) ∈ S := Submodule.mem_iSup_of_mem χ <| Submodule.mem_iInf _ |>.mpr fun g ↦
    Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val (hwχ g))
  exact hw (Subtype.ext (hc.disjoint.le_bot ⟨hwS, w.property⟩))

/-- **Weight bases of representations of compact commutative groups.** A finite-dimensional
complex representation of a compact commutative group with continuous matrix coefficients has a
basis `b` of weight vectors: there are continuous characters `χⱼ : G → S¹` with
`ρ g (b j) = χⱼ g • b j` for every `g` and `j`. -/
theorem exists_basis_apply_eq_smul_of_continuous
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g ↦ f (ρ g v)) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (χ : Fin (finrank ℂ V) → PontryaginDual G),
      ∀ g j, ρ g (b j) = (χ j g : ℂ) • b j := by
  -- The nonzero weight vectors span `V`; extract a basis from them.
  set s : Set V := {v | v ≠ 0 ∧ ∃ χ : G →* ℂˣ, v ∈ ⨅ g, Module.End.eigenspace (ρ g) (χ g)}
  have hspan : Submodule.span ℂ s = ⊤ := by
    refine eq_top_iff.mpr ((iSup_iInf_eigenspace_eq_top_of_continuous hρ).ge.trans
      (iSup_le fun χ v hv ↦ ?_))
    rcases eq_or_ne v 0 with rfl | hv0
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨hv0, χ, hv⟩
  obtain ⟨t, hts, htspan, hli⟩ := exists_linearIndependent ℂ s
  let b₀ : Basis t ℂ V := Basis.mk hli (by simp [htspan, hspan])
  let e : t ≃ Fin (finrank ℂ V) := b₀.indexEquiv (Module.finBasis ℂ V)
  -- Each basis vector is a weight vector for a character, which is continuous and unitary.
  have hweight (j : Fin (finrank ℂ V)) :
      ∃ χ : PontryaginDual G, ∀ g, ρ g (b₀ (e.symm j)) = (χ g : ℂ) • b₀ (e.symm j) := by
    obtain ⟨hv0, χ, hχ⟩ := hts (e.symm j).property
    have hne : ⨅ g, Module.End.eigenspace (ρ g) (χ g) ≠ ⊥ :=
      Submodule.ne_bot_iff _ |>.mpr ⟨_, hχ, hv0⟩
    have hnorm := norm_coe_eq_one_of_iInf_eigenspace_ne_bot hρ hne
    -- `Circle` is the unit-sphere submonoid of `ℂ`, into which `χ` lands by `hnorm`.
    refine ⟨{ ((Units.coeHom ℂ).comp χ).codRestrict (Submonoid.unitSphere ℂ) fun g ↦
                mem_sphere_zero_iff_norm.mpr (hnorm g) with
              continuous_toFun := (continuous_coe_of_iInf_eigenspace_ne_bot hρ hne).subtype_mk _ },
      fun g ↦ ?_⟩
    rw [Basis.mk_apply]
    exact Module.End.mem_eigenspace_iff.mp (Submodule.mem_iInf _ |>.mp hχ g)
  choose χ hχ using hweight
  exact ⟨b₀.reindex e, χ, fun g j ↦ by simpa using hχ j g⟩

/-- **Weight bases of torus representations.** A finite-dimensional complex representation of
the torus `(S¹)^ι` with continuous matrix coefficients splits into weight lines: there are a
basis `b` and integer weights `a j ∈ ℤ^ι` such that `t` acts on `b j` by the monomial
`∏ᵢ tᵢ ^ a j i`. -/
theorem exists_basis_apply_eq_prod_zpow_smul_of_continuous {ι : Type*} [Fintype ι]
    {ρ : Representation ℂ (ι → Circle) V}
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun t ↦ f (ρ t v)) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (a : Fin (finrank ℂ V) → ι → ℤ),
      ∀ t j, ρ t (b j) = (∏ i, (t i : ℂ) ^ a j i) • b j := by
  obtain ⟨b, χ, hχ⟩ := exists_basis_apply_eq_smul_of_continuous hρ
  choose a ha using fun j ↦ TauCeti.circleProductCharacter_surjective (χ j)
  refine ⟨b, a, fun t j ↦ ?_⟩
  rw [hχ, ← ha, TauCeti.circleProductCharacter_apply, Circle.coe_prod]
  simp

end Representation
