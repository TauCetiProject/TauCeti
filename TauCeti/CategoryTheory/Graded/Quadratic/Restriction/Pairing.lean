/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.Quadratic.Restriction.Basic
public import TauCeti.CategoryTheory.Graded.Quadratic.Orthogonal

/-!
# Restriction and the ordered pairing

Projection on dual squares is adjoint to inclusion. A functional represented on the
retained paths extends to a representing tensor with the prescribed projection if
only finitely many omitted blocks contribute and the last arrows of these blocks
are finite projective. There is no finiteness requirement on the retained blocks.
-/

public section

open DirectSum TensorProduct Module

namespace TauCeti.Quadratic.Square

noncomputable section

variable {R : Type*} [CommSemiring R] {ι κ : Type*} (e : κ ↪ ι)
  {V : ι → ι → Type*} [∀ i j, AddCommMonoid (V i j)] [∀ i j, Module R (V i j)]
  (i j : κ)

/-- The ordered pairing restricts by deleting exactly the omitted components. -/
theorem pairing_proj (z : Square R (reverseDual R V) (e j) (e i)) :
    pairing R (restrictArrows e V) i j (proj e (reverseDual R V) R j i z) =
      (pairing R V (e i) (e j) z) ∘ₗ incl e V R i j := by
  apply path_ext
  intro x a b
  rw [pairing_path, LinearMap.comp_apply, incl_path, pairing_path, proj_apply]

/-- Every ambient dual relation projects to a dual relation of the full subquiver. -/
theorem map_proj_orthogonal_le (L : Submodule R (Square R V (e i) (e j))) :
    (orthogonal L).map (proj e (reverseDual R V) R j i) ≤
      orthogonal (L.comap (incl e V R i j)) := by
  rintro _ ⟨z, hz, rfl⟩
  refine (mem_orthogonal_iff _ _).mpr fun t ht => ?_
  rw [pairing_proj, LinearMap.comp_apply]
  exact (mem_orthogonal_iff _ _).mp hz _ ht

/-- On a retained path, inclusion preserves the ordered pairing. -/
@[simp]
theorem pairing_incl_path (z : Square R (reverseDual R (restrictArrows e V)) j i)
    (x : κ) (a : V (e x) (e j)) (b : V (e i) (e x)) :
    pairing R V (e i) (e j) (incl e (reverseDual R V) R j i z) (path R (e x) a b) =
      pairing R (restrictArrows e V) i j z (path R x a b) := by
  rw [pairing_path, incl_apply, pairing_path]

@[simp]
theorem pairing_incl_path_of_notMem
    (z : Square R (reverseDual R (restrictArrows e V)) j i)
    {x : ι} (hx : x ∉ Set.range e) (a : V x (e j)) (b : V (e i) x) :
    pairing R V (e i) (e j) (incl e (reverseDual R V) R j i z) (path R x a b) = 0 := by
  rw [pairing_path, incl_apply_of_notMem e _ _ _ _ _ hx, map_zero, map_zero,
    LinearMap.zero_apply]

/-- Extend a representative on the retained blocks to a representative of the given
functional. Finite projectivity of the last arrow is needed only for a contributing
omitted block. -/
theorem exists_pairing_eq_proj_eq
    (hs : {x | x ∉ Set.range e ∧ Nontrivial (V x (e j) ⊗[R] V (e i) x)}.Finite)
    (hf : ∀ x ∉ Set.range e, Nontrivial (V x (e j) ⊗[R] V (e i) x) →
      Module.Finite R (V x (e j)) ∧ Projective R (V x (e j)))
    (φ : Dual R (Square R V (e i) (e j)))
    (z : Square R (reverseDual R (restrictArrows e V)) j i)
    (hz : pairing R (restrictArrows e V) i j z = φ ∘ₗ incl e V R i j) :
    ∃ w : Square R (reverseDual R V) (e j) (e i),
      pairing R V (e i) (e j) w = φ ∧ proj e (reverseDual R V) R j i w = z := by
  classical
  -- Restrict the functional to omitted summands without subtracting over a semiring.
  let M := fun x => V x (e j) ⊗[R] V (e i) x
  let ψ : Dual R (Square R V (e i) (e j)) :=
    toModule R ι R fun x => if x ∈ Set.range e then 0 else φ ∘ₗ lof R ι M x
  have hψ (x : ι) : ψ ∘ₗ lof R ι M x =
      if x ∈ Set.range e then 0 else φ ∘ₗ lof R ι M x := by
    apply LinearMap.ext
    intro t
    unfold ψ
    rw [LinearMap.comp_apply, toModule_lof]
  have support : {x | ψ ∘ₗ lof R ι M x ≠ 0} ⊆
      {x | x ∉ Set.range e ∧ Nontrivial (M x)} := by
    intro x hx
    refine ⟨fun h => hx ((hψ x).trans (ite_eq_left h)), ?_⟩
    by_contra h
    have : Subsingleton (M x) := not_nontrivial_iff_subsingleton.mp h
    apply hx
    apply LinearMap.ext
    intro t
    rw [Subsingleton.elim t 0, map_zero, LinearMap.zero_apply]
  obtain ⟨y, hy⟩ := mem_range_pairing_of_finite_support (V := V) (i := e i) (j := e j)
    ψ (hs.subset support) (fun x hx => hf x (support hx).1 (support hx).2)
  -- Use the underlying DFinsupp of the direct sum to retain just the omitted blocks.
  let u : Square R (reverseDual R V) (e j) (e i) := DFinsupp.filter (fun x => x ∉ Set.range e) y
  let w := incl e (reverseDual R V) R j i z + u
  have hp : proj e (reverseDual R V) R j i w = z := by
    apply DirectSum.ext
    intro x
    unfold w u
    rw [proj_apply, DirectSum.add_apply, incl_apply,
      DFinsupp.filter_apply, ite_eq_right (not_not.mpr (Set.mem_range_self x)), add_zero]
  refine ⟨w, ?_, hp⟩
  apply path_ext
  intro x a b
  by_cases hx : x ∈ Set.range e
  · obtain ⟨u, rfl⟩ := hx
    have h := pairing_proj e i j (V := V) w
    rw [hp, hz] at h
    simpa only [LinearMap.comp_apply, incl_path] using
      DFunLike.congr_fun h.symm (path (V := restrictArrows e V) R u a b)
  have h := hψ x
  rw [ite_eq_right hx, ← hy] at h
  have ht := DFunLike.congr_fun h (a ⊗ₜ[R] b)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← path_eq_lof] at ht
  unfold w u
  rw [map_add, LinearMap.add_apply, pairing_incl_path_of_notMem e i j z hx, zero_add,
    pairing_path, DFinsupp.filter_apply, ite_eq_left hx, ← pairing_path, ht]

end

end TauCeti.Quadratic.Square
