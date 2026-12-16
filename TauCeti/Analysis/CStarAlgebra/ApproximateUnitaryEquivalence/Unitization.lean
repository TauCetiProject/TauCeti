/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnitaryEquivalence.Basic
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import TauCeti.Algebra.Algebra.Unitization

/-!
# Approximate unitary equivalence with unitaries of the unitization

For star homomorphisms `φ ψ : A → B` into a possibly nonunital C⋆-algebra `B`, approximate
unitary equivalence with unitaries of the minimal unitization `B⁺ = Unitization ℂ B` is the
target-unitary relation `TauCeti.ApproximatelyUnitarilyEquivalent` for the composites of `φ` and
`ψ` with the inclusion `B → B⁺`: on every finite set some unitary `w` of `B⁺` has
`‖w φ(a) w⋆ - ψ(a)‖ < ε`, the norm being that of `B` since the inclusion is isometric. The laws
of the target-unitary relation, including the sequential criterion for separable sources, apply
to it verbatim.

This file compares the unitization relation with the target-unitary one. For a unital target
the two relations agree: a unitary `w` of `B⁺` maps to a unitary of `B` under the unital map
`B⁺ → B` extending the identity, and a unitary `u` of `B` gives the unitary
`u + (1 - 1_B)` of `B⁺`, which acts on `B` by the same conjugation. Unlike the target-unitary
relation, the unitization relation is preserved by postcomposition with every star
homomorphism, since star homomorphisms extend unitally to unitizations.

Passing to the minimal unitization `A⁺` of the source does not change either relation, since
conjugation fixes scalars. For a unital target `B`, the maps are approximately unitarily
equivalent using unitaries in `B` exactly when their unital extensions `A⁺ → B` are, using
unitaries in the same `B` (`starLift_iff`). For a possibly nonunital target `B`, the maps are
approximately unitarily equivalent using unitaries in `B⁺` exactly when their unital extensions
`A⁺ → B⁺` are, using unitaries in the same `B⁺` (`starMap_iff_unitization`).

The unitization relation is the one in which approximate unitary equivalence of
*-homomorphisms between AF algebras is characterized by K-theory.

## References

* M. Rørdam, *Classification of nuclear, simple C*-algebras*, in *Classification of Nuclear
  C*-Algebras. Entropy in Operator Algebras*, Encyclopaedia Math. Sci. 126, Springer, 2002,
  Definition 1.1.15.
-/

public section

open scoped CStarAlgebra

namespace TauCeti.ApproximatelyUnitarilyEquivalent

variable {A B C : Type*} [NonUnitalCStarAlgebra A]

section Unital

variable [CStarAlgebra B]

/-- For a unital target, approximate unitary equivalence with unitaries of the unitization is
approximate unitary equivalence with unitaries of the target. -/
theorem unitization_iff {φ ψ : A →⋆ₙₐ[ℂ] B} :
    ApproximatelyUnitarilyEquivalent ((Unitization.inrNonUnitalStarAlgHom ℂ B).comp φ)
        ((Unitization.inrNonUnitalStarAlgHom ℂ B).comp ψ) ↔
      ApproximatelyUnitarilyEquivalent φ ψ := by
  constructor
  · intro h
    simpa only [NonUnitalStarAlgHom.id_comp] using
      h.postcomp_of_comp_eq (κ := NonUnitalStarAlgHom.id ℂ B)
        (Unitization.starLift (NonUnitalStarAlgHom.id ℂ B)).toNonUnitalStarAlgHom
        (Unitization.starLift_comp_inr _)
  · intro h
    rw [approximatelyUnitarilyEquivalent_def] at h ⊢
    intro F ε hε
    obtain ⟨u, hu⟩ := h F ε hε
    refine ⟨Unitary.map (Unitization.oneAddInrSubOne (R := ℂ)) u, fun a ha ↦ ?_⟩
    have hconj :
        (Unitary.map (Unitization.oneAddInrSubOne (R := ℂ) (B := B)) u : Unitization ℂ B) *
          ((φ a : B) : Unitization ℂ B) *
          star (Unitary.map (Unitization.oneAddInrSubOne (R := ℂ) (B := B)) u : Unitization ℂ B) =
          (((u : B) * φ a * star (u : B) : B) : Unitization ℂ B) := by
      rw [Unitary.coe_map, ← map_star, Unitization.oneAddInrSubOne_mul_inr,
        Unitization.inr_mul_oneAddInrSubOne]
    simpa only [NonUnitalStarAlgHom.comp_apply, Unitization.inrNonUnitalStarAlgHom_apply, hconj,
      ← Unitization.inr_sub, Unitization.norm_inr] using hu a ha

/-- For a unital target, the unital extensions of two star homomorphisms to the minimal
unitization of the source are approximately unitarily equivalent exactly when the original
homomorphisms are, with implementing unitaries in the target in both relations. -/
@[simp]
theorem starLift_iff {φ ψ : A →⋆ₙₐ[ℂ] B} :
    ApproximatelyUnitarilyEquivalent (Unitization.starLift φ).toNonUnitalStarAlgHom
        (Unitization.starLift ψ).toNonUnitalStarAlgHom ↔
      ApproximatelyUnitarilyEquivalent φ ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Unitization.starLift_comp_inr] using
      h.precomp (Unitization.inrNonUnitalStarAlgHom ℂ A)
  classical
  rw [approximatelyUnitarilyEquivalent_def] at h ⊢
  intro F ε hε
  obtain ⟨u, hu⟩ := h (F.image fun x : Unitization ℂ A ↦ x.snd) ε hε
  refine ⟨u, fun x hx ↦ ?_⟩
  -- Conjugation fixes the common scalar part `algebraMap ℂ B x.fst` of both extensions.
  have hconj : Unitary.conjStarAlgAut ℂ B u (Unitization.starLift φ x) -
      Unitization.starLift ψ x = Unitary.conjStarAlgAut ℂ B u (φ x.snd) - ψ x.snd := by
    rw [Unitization.starLift_apply_apply, Unitization.starLift_apply_apply, map_add,
      AlgHomClass.commutes, add_sub_add_left_eq_sub]
  rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply] at hconj
  simpa only [StarAlgHom.coe_toNonUnitalStarAlgHom, hconj] using
    hu x.snd (Finset.mem_image_of_mem _ hx)

end Unital

variable [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] {φ ψ : A →⋆ₙₐ[ℂ] B}

/-- Approximate unitary equivalence with unitaries of the unitization is preserved by
postcomposition with any star homomorphism, unital or not. -/
theorem unitization_postcomp
    (h : ApproximatelyUnitarilyEquivalent ((Unitization.inrNonUnitalStarAlgHom ℂ B).comp φ)
      ((Unitization.inrNonUnitalStarAlgHom ℂ B).comp ψ))
    (ρ : B →⋆ₙₐ[ℂ] C) :
    ApproximatelyUnitarilyEquivalent ((Unitization.inrNonUnitalStarAlgHom ℂ C).comp (ρ.comp φ))
      ((Unitization.inrNonUnitalStarAlgHom ℂ C).comp (ρ.comp ψ)) := by
  simpa only [NonUnitalStarAlgHom.comp_assoc] using
    h.postcomp_of_comp_eq (κ := (Unitization.inrNonUnitalStarAlgHom ℂ C).comp ρ)
      (Unitization.starMap ρ).toNonUnitalStarAlgHom (NonUnitalStarAlgHom.ext fun _ ↦ by simp)

/-- Approximate unitary equivalence of the unital extensions to the minimal unitization of the
source is approximate unitary equivalence of the original maps into a possibly nonunital
target `B`, with implementing unitaries in the same `B⁺` in both relations. -/
@[simp]
theorem starMap_iff_unitization :
    ApproximatelyUnitarilyEquivalent (Unitization.starMap φ).toNonUnitalStarAlgHom
        (Unitization.starMap ψ).toNonUnitalStarAlgHom ↔
      ApproximatelyUnitarilyEquivalent ((Unitization.inrNonUnitalStarAlgHom ℂ B).comp φ)
        ((Unitization.inrNonUnitalStarAlgHom ℂ B).comp ψ) :=
  starLift_iff

end TauCeti.ApproximatelyUnitarilyEquivalent
