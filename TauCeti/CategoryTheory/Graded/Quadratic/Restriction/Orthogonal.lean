/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Restriction.Pairing
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Dual relations of a full subquiver

Suppose only finitely many omitted blocks contribute, their last arrows are
finite projective and the restricted multiplication has projective cokernel.
Then the orthogonal of the restricted relations is the projection of the
ambient orthogonal. The proof first extends a functional across the image
of the retained multiplication, then represents it on the omitted paths.
Over a field, extension of the functional is automatic.

This is the relation calculation for Mazorchuk–Ovsienko–Stroppel, *Quadratic
duals, Koszul dual functors, and applications*, Lemma 27.
-/

public section

open TensorProduct Module

namespace TauCeti.Quadratic.Square

noncomputable section

variable {R : Type*} [CommRing R] {ι κ : Type*} (e : κ ↪ ι)
  {V : ι → ι → Type*} [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)]
  (i j : κ)

variable
  (hs : {x | x ∉ Set.range e ∧ Nontrivial (V x (e j) ⊗[R] V (e i) x)}.Finite)
  (hf : ∀ x ∉ Set.range e, Nontrivial (V x (e j) ⊗[R] V (e i) x) →
    Module.Finite R (V x (e j)) ∧ Projective R (V x (e j)))

include hs hf in
/-- It suffices that the cokernel of the restricted map is projective.
There is no surjectivity assumption on the original map. -/
theorem map_proj_orthogonal_ker {P : Type*} [AddCommGroup P] [Module R P]
    (g : Square R V (e i) (e j) →ₗ[R] P)
    [Projective R (P ⧸ LinearMap.range (g ∘ₗ incl e V R i j))] :
    (orthogonal (LinearMap.ker g)).map (proj e (reverseDual R V) R j i) =
      orthogonal (LinearMap.ker (g ∘ₗ incl e V R i j)) := by
  refine le_antisymm (by rw [LinearMap.ker_comp]; exact map_proj_orthogonal_le e i j _) ?_
  intro z hz
  rw [orthogonal_eq_comap_dualAnnihilator, Submodule.mem_comap,
    ← LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_subtype_range_surjective] at hz
  · obtain ⟨ψ, hψ⟩ := hz
    obtain ⟨w, hw, hp⟩ := exists_pairing_eq_proj_eq e i j hs hf (ψ ∘ₗ g) z hψ.symm
    refine ⟨w, (mem_orthogonal_iff _ _).mpr fun t ht => ?_, hp⟩
    rw [hw, LinearMap.comp_apply, LinearMap.mem_ker.mp ht, map_zero]
  · rw [← Submodule.dualRestrict_def]
    exact Submodule.dualRestrict_surjective_of_projective_quotient

include hs hf in
/-- Project dual relations for the multiplication of a graded quiver.
Degree two may contain generators independent of all paths. -/
theorem map_proj_orthogonal_relations {P : Type*} [AddCommGroup P] [Module R P]
    (m : ∀ x, V x (e j) →ₗ[R] V (e i) x →ₗ[R] P)
    [Projective R (P ⧸ LinearMap.range (lift (restrictProduct e i j m)))] :
    (orthogonal (relations m)).map (proj e (reverseDual R V) R j i) =
      orthogonal (relations (restrictProduct e i j m)) := by
  have : Projective R (P ⧸ LinearMap.range (lift m ∘ₗ incl e V R i j)) := by
    rw [← lift_restrictProduct]
    infer_instance
  rw [relations_eq_ker, relations_eq_ker, lift_restrictProduct]
  exact map_proj_orthogonal_ker e i j hs hf _

include hs hf in
/-- Projection takes the ambient orthogonal onto the orthogonal of the restricted
relations when the contributing omitted blocks have finite support and finite projective
last arrows, and the restricted quotient map has projective cokernel. -/
theorem map_proj_orthogonal (L : Submodule R (Square R V (e i) (e j)))
    [Projective R ((Square R V (e i) (e j) ⧸ L) ⧸
      LinearMap.range (L.mkQ ∘ₗ incl e V R i j))] :
    (orthogonal L).map (proj e (reverseDual R V) R j i) =
      orthogonal (L.comap (incl e V R i j)) := by
  simpa only [LinearMap.ker_comp, Submodule.ker_mkQ] using
    map_proj_orthogonal_ker e i j hs hf L.mkQ

end

end TauCeti.Quadratic.Square
