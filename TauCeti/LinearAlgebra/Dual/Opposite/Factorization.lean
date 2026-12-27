/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.Order.Preorder.Finite
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Detecting factorizations with the opposite dual

For maps from a finite module to projective modules, inclusion of the ranges of the dual
maps detects factorization. Only finitely many coordinates in a free module are needed,
even for infinitely generated projective targets. If the dual of the source is uniserial,
one member of a nonempty finite family of maps suffices to generate all the others.
-/

public section

namespace LinearMap

/-- A map from a finite module to a projective module factors through another map if and
only if every scalar component does. To see sufficiency, embed the projective as a summand
of a free module and retain the coordinates used by the images of a finite generating set. -/
theorem range_lcomp_le_range_lcomp_iff
    {R T P Q : Type*} [Semiring R] [AddCommMonoid T] [Module R T] [Module.Finite R T]
    [AddCommMonoid P] [Module R P] [Module.Projective R P] [AddCommMonoid Q] [Module R Q]
    (f : T →ₗ[R] P) (g : T →ₗ[R] Q) :
    range (f.lcomp Rᵐᵒᵖ R) ≤ range (g.lcomp Rᵐᵒᵖ R) ↔
      ∃ a : Q →ₗ[R] P, a ∘ₗ g = f := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- `f` is fixed by an endomorphism `P → Rⁿ → P`; factor each coordinate of `b ∘ f` through `g`.
    obtain ⟨n, b, a, hab⟩ := f.exists_comp_comp_eq_self_of_projective
    have lift (l : Fin n) : ∃ ψ : Module.Dual R Q, ψ ∘ₗ g = (LinearMap.proj l ∘ₗ b) ∘ₗ f :=
      h ⟨LinearMap.proj l ∘ₗ b, lcomp_apply' ..⟩
    choose ψ hψ using lift
    have hψ' : LinearMap.pi ψ ∘ₗ g = b ∘ₗ f :=
      LinearMap.ext fun x ↦ funext fun l ↦ by simpa using LinearMap.congr_fun (hψ l) x
    exact ⟨a ∘ₗ LinearMap.pi ψ, by rw [comp_assoc, hψ', ← comp_assoc, hab]⟩
  · rintro ⟨a, rfl⟩ _ ⟨φ, rfl⟩
    exact ⟨φ ∘ₗ a, by simp only [lcomp_apply', LinearMap.comp_assoc]⟩

end LinearMap

namespace TauCeti

/-- If the opposite dual of a finite module is uniserial, every nonempty finite family of
maps from that module to projectives has a member through which all the maps factor. -/
theorem exists_factor_through_of_total_opDual {R T : Type*} [Semiring R] [AddCommMonoid T]
    [Module R T] [Module.Finite R T]
    [h : Std.Total (α := Submodule Rᵐᵒᵖ (Module.Dual R T)) (· ≤ ·)]
    {ι : Type*} [Finite ι] [Nonempty ι] {P : ι → Type*} [∀ i, AddCommMonoid (P i)]
    [∀ i, Module R (P i)] [∀ i, Module.Projective R (P i)] (f : ∀ i, T →ₗ[R] P i) :
    ∃ j, ∀ i, ∃ a : P j →ₗ[R] P i, a ∘ₗ f j = f i := by
  let dualMap (i : ι) := (f i).lcomp Rᵐᵒᵖ R
  obtain ⟨j, hj⟩ := Set.Finite.exists_maximalFor (fun i ↦ LinearMap.range (dualMap i))
    Set.univ Set.finite_univ Set.univ_nonempty
  refine ⟨j, fun i ↦ ?_⟩
  have hi : LinearMap.range (dualMap i) ≤ LinearMap.range (dualMap j) :=
    (h.total _ _).elim _root_.id (hj.2 (Set.mem_univ i))
  exact ((f i).range_lcomp_le_range_lcomp_iff (f j)).mp hi

end TauCeti
