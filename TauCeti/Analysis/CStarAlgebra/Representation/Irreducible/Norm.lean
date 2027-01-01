/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.Irreducible
import Mathlib.Analysis.CStarAlgebra.Unitization
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.CStarAlgebra.State.Spectrum

/-!
# Irreducible representations detect the norm

Every element `a` of a nonzero C⋆-algebra `A` is represented with its full norm by some irreducible
representation: there is an irreducible `π` with `‖π a‖ = ‖a‖`
(`TauCeti.CStarAlgebra.exists_isIrreducible_norm_apply_eq`). So the norm of `a` is the supremum of
`‖π a‖` over the irreducible representations `π` on Hilbert spaces in the universe of `A`
(`TauCeti.CStarAlgebra.norm_le_iff_forall_isIrreducible`), and these representations separate the
points of `A` (`TauCeti.CStarAlgebra.eq_iff_forall_isIrreducible`). These are the irreducible
counterparts of `TauCeti.CStarAlgebra.norm_le_iff_forall_isNondegenerate` and
`TauCeti.CStarAlgebra.eq_iff_forall_isNondegenerate`.

For unital `A` the representation is the GNS representation of a pure state
(`TauCeti.CStarAlgebra.exists_mem_extremePoints_stateSpace_norm_gnsNonUnitalStarAlgHom_apply_eq`):
choose a pure state `φ` with `φ (a⋆ a) = ‖a‖²`
(`TauCeti.exists_mem_extremePoints_stateSpace_apply_star_mul_self_eq_norm_sq`). Its
GNS representation is irreducible, and its cyclic unit vector `Ω` satisfies
`‖π_φ(a) Ω‖² = φ (a⋆ a) = ‖a‖²`. For nonunital `A` and `a ≠ 0`, apply this to `a` in the unitization
and restrict the representation to `A`. The restriction is still irreducible because it does not
vanish at `a` (`NonUnitalStarAlgHom.IsIrreducible.comp_inrNonUnitalStarAlgHom`). For `a = 0`, take
the irreducible representation obtained from any nonzero element of `A`.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.4.9.
-/

public section

universe u

open WeakDual

namespace TauCeti.CStarAlgebra

/-- **The GNS representations of pure states detect the norm** (Blackadar II.6.4.9). Every element
`a` of a nonzero unital C⋆-algebra has a pure state `φ` whose GNS representation satisfies
`‖π_φ a‖ = ‖a‖`. -/
theorem exists_mem_extremePoints_stateSpace_norm_gnsNonUnitalStarAlgHom_apply_eq {A : Type*}
    [_root_.CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A] (a : A) :
    ∃ φ : stateSpace A, (φ : WeakDual ℂ A) ∈ (stateSpace A).extremePoints ℝ ∧
      ‖(StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom a‖ = ‖a‖ := by
  obtain ⟨φ, hφ, hφa⟩ := exists_mem_extremePoints_stateSpace_apply_star_mul_self_eq_norm_sq a
  set f := StateSpace.toPositiveLinearMap ⟨φ, hφ.1⟩ with hf
  refine ⟨⟨φ, hφ.1⟩, hφ, le_antisymm (NonUnitalStarAlgHom.norm_apply_le _ a) ?_⟩
  have hf₁ : f 1 = 1 := by
    simpa [hf, StateSpace.toPositiveLinearMap_apply] using map_one_of_mem_stateSpace hφ.1
  -- the GNS class of `a` has norm `‖a‖`, because its squared norm is `φ (a⋆ a) = ‖a‖ ^ 2`
  have hsq : ‖f.toGNS a‖ ^ 2 = ‖a‖ ^ 2 := by
    have h := f.norm_toGNS_sq a
    rw [hf, StateSpace.toPositiveLinearMap_apply, hφa] at h
    exact_mod_cast h
  calc ‖a‖ = ‖f.toGNS a‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq.symm
    _ = ‖f.gnsNonUnitalStarAlgHom a f.gnsVector‖ := by
      rw [f.gnsNonUnitalStarAlgHom_apply_gnsVector, f.toGNS_apply]
    _ ≤ ‖f.gnsNonUnitalStarAlgHom a‖ * ‖f.gnsVector‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖f.gnsNonUnitalStarAlgHom a‖ := by rw [f.norm_gnsVector hf₁, mul_one]

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- An irreducible representation preserving the norm of a nonzero element. -/
private theorem exists_isIrreducible_norm_apply_eq_of_ne_zero {a : A} (ha : a ≠ 0) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible ∧ ‖π a‖ = ‖a‖ := by
  let _ : PartialOrder (Unitization ℂ A) := _root_.CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing (Unitization ℂ A) := _root_.CStarAlgebra.spectralOrderedRing _
  -- the GNS representation of a pure state of the unitization that preserves the norm of `a`
  obtain ⟨φ, hφ, hφa⟩ :=
    exists_mem_extremePoints_stateSpace_norm_gnsNonUnitalStarAlgHom_apply_eq (a : Unitization ℂ A)
  set π := (StateSpace.toPositiveLinearMap φ).gnsNonUnitalStarAlgHom
  have hπ : π.IsIrreducible :=
    isIrreducible_gnsNonUnitalStarAlgHom_of_mem_extremePoints_stateSpace hφ
  rw [Unitization.norm_inr] at hφa
  refine ⟨_, _, _, _, π.comp (Unitization.inrNonUnitalStarAlgHom ℂ A),
    hπ.comp_inrNonUnitalStarAlgHom ⟨a, fun h ↦ ha ?_⟩, by simpa using hφa⟩
  rwa [h, norm_zero, eq_comm, norm_eq_zero] at hφa

/-- **Irreducible representations detect the norm** (Blackadar II.6.4.9). Every element `a` of a
nonzero C⋆-algebra `A` has an irreducible representation `π` on a Hilbert space in the universe of
`A` with `‖π a‖ = ‖a‖`. -/
theorem exists_isIrreducible_norm_apply_eq [Nontrivial A] (a : A) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible ∧ ‖π a‖ = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · -- every irreducible representation preserves the norm of `0`, and one exists
    obtain ⟨b, hb⟩ := exists_ne (0 : A)
    obtain ⟨H, _, _, _, π, hπ, -⟩ := exists_isIrreducible_norm_apply_eq_of_ne_zero hb
    exact ⟨H, _, _, _, π, hπ, by simp⟩
  · exact exists_isIrreducible_norm_apply_eq_of_ne_zero ha

/-- The norm of `a` in a nonzero C⋆-algebra `A` is bounded by `c` if and only if `‖π a‖ ≤ c` for
every irreducible representation `π` on a Hilbert space in the universe of `A`. -/
theorem norm_le_iff_forall_isIrreducible [Nontrivial A] {a : A} {c : ℝ} :
    ‖a‖ ≤ c ↔ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible → ‖π a‖ ≤ c := by
  refine ⟨fun h H _ _ _ π _ ↦ (NonUnitalStarAlgHom.norm_apply_le π a).trans h, fun h ↦ ?_⟩
  obtain ⟨H, _, _, _, π, hπ, hπa⟩ := exists_isIrreducible_norm_apply_eq a
  exact hπa ▸ h H π hπ

/-- **Irreducible representations separate points.** Two elements of a C⋆-algebra `A` are equal if
and only if every irreducible representation on a Hilbert space in the universe of `A` takes the
same value at them. -/
theorem eq_iff_forall_isIrreducible {a b : A} :
    a = b ↔ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible → π a = π b := by
  refine ⟨fun h _ _ _ _ _ _ ↦ h ▸ rfl, fun h ↦ sub_eq_zero.1 ?_⟩
  by_contra hab
  have : Nontrivial A := ⟨a - b, 0, hab⟩
  obtain ⟨H, _, _, _, π, hπ, hπa⟩ := exists_isIrreducible_norm_apply_eq (a - b)
  rw [map_sub, h H π hπ, sub_self, norm_zero, eq_comm, norm_eq_zero] at hπa
  exact hab hπa

end TauCeti.CStarAlgebra
