/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Restriction.Pairing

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
/-- Projecting the orthogonal of the relations of `m` gives the orthogonal of the
relations of the restricted product. This assumes finite support and finite projective
last arrows for the contributing omitted blocks, and projective cokernel for the
restricted product. The map `lift m` need not be surjective. -/
theorem map_proj_orthogonal_relations {P : Type*} [AddCommGroup P] [Module R P]
    (m : ∀ x, V x (e j) →ₗ[R] V (e i) x →ₗ[R] P)
    [Projective R (P ⧸ LinearMap.range (lift (restrictProduct e i j m)))] :
    (orthogonal (relations m)).map (proj e (reverseDual R V) R j i) =
      orthogonal (relations (restrictProduct e i j m)) := by
  refine le_antisymm (by rw [relations_restrictProduct]; exact map_proj_orthogonal_le e i j _) ?_
  intro z hz
  rw [orthogonal_relations, Submodule.mem_comap, lift_restrictProduct] at hz
  obtain ⟨ψ, hψ⟩ := hz
  obtain ⟨w, hw, hp⟩ := exists_pairing_eq_proj_eq e i j hs hf (ψ ∘ₗ lift m) z hψ.symm
  refine ⟨w, (mem_orthogonal_iff _ _).mpr fun t ht => ?_, hp⟩
  rw [hw, LinearMap.comp_apply, (mem_relations_iff m t).mp ht, map_zero]

include hs hf in
/-- Projection maps the orthogonal of `ker g` onto the orthogonal of the kernel of
`g ∘ₗ incl e V R i j` when the contributing omitted blocks have finite support and
finite projective last arrows and the restricted map has projective cokernel.
No surjectivity of `g` is required. -/
theorem map_proj_orthogonal_ker {P : Type*} [AddCommGroup P] [Module R P]
    (g : Square R V (e i) (e j) →ₗ[R] P)
    [Projective R (P ⧸ LinearMap.range (g ∘ₗ incl e V R i j))] :
    (orthogonal (LinearMap.ker g)).map (proj e (reverseDual R V) R j i) =
      orthogonal (LinearMap.ker (g ∘ₗ incl e V R i j)) := by
  obtain ⟨m, hm⟩ := liftEquiv.surjective g
  rw [liftEquiv_apply] at hm
  subst g
  have : Projective R (P ⧸ LinearMap.range (lift (restrictProduct e i j m))) := by
    rw [lift_restrictProduct]
    infer_instance
  simpa only [relations_eq_ker, lift_restrictProduct] using
    map_proj_orthogonal_relations e i j hs hf m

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
