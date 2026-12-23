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

@[simp]
theorem pairing_incl_path_of_notMem
    (z : Square R (reverseDual R (restrictArrows e V)) j i)
    {x : ι} (hx : x ∉ Set.range e) (a : V x (e j)) (b : V (e i) x) :
    pairing R V (e i) (e j) (incl e (reverseDual R V) R j i z) (path R x a b) = 0 := by
  induction z using path_induction_on with
  | zero => simp
  | pair u f g =>
    rw [incl_path, pairing_path_path_of_ne R (show e u ≠ x from fun h => hx ⟨u, h⟩)]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]

private theorem exists_block {x : ι} [Module.Finite R (V x (e j))]
    [Projective R (V x (e j))] (φ : Dual R (Square R V (e i) (e j))) :
    ∃ z : Dual R (V (e i) x) ⊗[R] Dual R (V x (e j)),
      ∀ (a : V x (e j)) (b : V (e i) x),
        dualDistrib R _ _ (TensorProduct.comm R _ _ z) (a ⊗ₜ[R] b) = φ (path R x a b) := by
  classical
  let g := φ ∘ₗ lof R ι (fun y => V y (e j) ⊗[R] V (e i) y) x
  obtain ⟨t, ht⟩ := dualDistrib_bijective_of_finite_projective_left.2 g
  refine ⟨(TensorProduct.comm R _ _).symm t, fun a b => ?_⟩
  rw [LinearEquiv.apply_symm_apply, ht, path_eq_lof]
  rfl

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
  let s := hs.toFinset
  have blocks (x : s) := by
    have hx := hs.mem_toFinset.mp x.property
    obtain ⟨h₁, h₂⟩ := hf x hx.1 hx.2
    exact exists_block e i j (x := x.val) φ
  choose t ht using blocks
  let w := incl e (reverseDual R V) R j i z
  let y := DirectSum.mk (fun x => Dual R (V (e i) x) ⊗[R] Dual R (V x (e j))) s t
  have hy : proj e (reverseDual R V) R j i y = 0 := by
    apply DFinsupp.ext
    intro x
    have hn : e x ∉ s := fun h => (hs.mem_toFinset.mp h).1 ⟨x, rfl⟩
    rw [proj_apply, DirectSum.mk_apply_of_notMem hn]
    rfl
  have hp : proj e (reverseDual R V) R j i (w + y) = z := by
    rw [map_add, hy, add_zero, proj_incl]
  refine ⟨w + y, ?_, hp⟩
  apply path_ext
  intro x a b
  by_cases hx : x ∈ Set.range e
  · obtain ⟨u, rfl⟩ := hx
    have h := pairing_proj e i j (V := V) (w + y)
    rw [hp, hz] at h
    simpa only [LinearMap.comp_apply, incl_path] using
      DFunLike.congr_fun h.symm (path (V := restrictArrows e V) R u a b)
  rw [map_add, LinearMap.add_apply]
  have hw := pairing_incl_path_of_notMem e i j z hx a b
  rw [hw, zero_add]
  cases subsingleton_or_nontrivial (V x (e j) ⊗[R] V (e i) x) with
  | inl h =>
    rw [path_eq_lof, Subsingleton.elim (a ⊗ₜ[R] b) 0, map_zero, map_zero, map_zero]
  | inr h =>
    have hxs : x ∈ s := hs.mem_toFinset.mpr ⟨hx, h⟩
    rw [pairing_path, DirectSum.mk_apply_of_mem hxs]
    exact ht ⟨x, hxs⟩ a b

end

end TauCeti.Quadratic.Square
