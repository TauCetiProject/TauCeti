/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Radical
-- Non-public: the list reformulation only uses `List.ofFn` inside its proof, and the passage
-- between the vanishing of the associated bilinear form and orthogonality for the quadratic form
-- is likewise a proof step.
import Mathlib.Data.List.OfFn
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# Polar coordinates and orthogonal bases of quadratic forms

In any characteristic, `QuadraticMap.eq_sum_polar_smul_add_polar_smul` recovers a vector
from its polar pairings with the two halves of a hyperbolic basis of the polar form.

Over a field in which `2` is invertible, every symmetric bilinear form on a finite-dimensional
space admits an orthogonal basis (`LinearMap.BilinForm.exists_orthogonal_basis`). This file records
the refinement that nondegeneracy adds: **no member of such a basis is isotropic**. Indeed a basis
vector orthogonal to all the others and to itself is orthogonal to everything, so it lies in the
radical; nondegeneracy makes it zero, which a basis vector is not.

The refinement is what turns an orthogonal basis into a *usable* one: the volume element
`v₁ ⋯ vₙ` of an orthogonal family in a Clifford algebra squares to the scalar
`(-1) ^ (n.choose 2) ∏ᵢ Q vᵢ` (`CliffordAlgebra.prod_map_ι_sq_scalar`), which is invertible exactly
when no `Q vᵢ` vanishes. `QuadraticMap.Nondegenerate.exists_list_pairwise_isOrtho` packages
the basis as a spanning list of pairwise orthogonal vectors for the Clifford-algebra API.

## Orthogonal bases when 2 is invertible

* `QuadraticMap.exists_list_pairwise_isOrtho`: every quadratic form on a finite-dimensional space
  has a spanning list of pairwise orthogonal vectors.
* `QuadraticMap.Nondegenerate.exists_orthogonal_basis`: a nondegenerate quadratic form on a
  finite-dimensional space has an orthogonal basis none of whose members is isotropic.
* `QuadraticMap.Nondegenerate.exists_list_pairwise_isOrtho`: the same basis read as a spanning list
  of pairwise orthogonal, non-isotropic vectors whose length is the dimension.
* `QuadraticMap.Nondegenerate.exists_orthogonal_triple`: in dimension at least three, three
  pairwise orthogonal, non-isotropic vectors.
* `QuadraticMap.nondegenerate_and_length_eq_finrank_of_pairwise_isOrtho`: conversely, a spanning
  list of pairwise orthogonal, non-isotropic vectors is a basis, so the form is nondegenerate and
  the list has the length of the dimension.
* `QuadraticMap.nondegenerate_of_isOrthoᵢ`: the same converse for a basis: a form with an
  orthogonal basis of non-isotropic vectors is nondegenerate, in any dimension.
-/

public section

namespace QuadraticMap

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {Q : QuadraticForm F V}

/-- In a finite-dimensional space, a full set of hyperbolic pairs for the polar form
gives coordinates by pairing against the opposite half. This works in any characteristic.
In characteristic two the vectors need not be isotropic for `Q`. -/
theorem eq_sum_polar_smul_add_polar_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    [FiniteDimensional F V] {x y : ι → V}
    (hxy : ∀ i j, polar Q (x i) (y j) = if i = j then 1 else 0)
    (hxx : ∀ i j, polar Q (x i) (x j) = 0) (hyy : ∀ i j, polar Q (y i) (y j) = 0)
    (hn : Module.finrank F V = 2 * Fintype.card ι) (u : V) :
    u = ∑ i, (polar Q u (y i) • x i + polar Q u (x i) • y i) := by
  have h := LinearMap.eq_sum_apply_smul (B := Q.polarBilin) (v := Sum.elim x y)
    (w := Sum.elim y x) (fun a b ↦ by
      rw [polarBilin_apply_apply]
      rcases a with i | i <;> rcases b with j | j
      · simp [hxy]
      · simp [hxx]
      · simp [hyy]
      · rw [Sum.elim_inr, Sum.elim_inr, polar_comm, hxy]
        simp [eq_comm])
    (by simp [hn, two_mul]) u
  simp only [polarBilin_apply_apply] at h
  rwa [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at h

section FiniteDimensional

variable [Invertible (2 : F)] [FiniteDimensional F V]

variable (Q) in
/-- **Every quadratic form has an orthogonal spanning list**: Mathlib's
`LinearMap.BilinForm.exists_orthogonal_basis` for the associated bilinear form, read as a list of
pairwise orthogonal vectors spanning the space. This is the shape in which the Clifford-algebra API
consumes an orthogonal family. -/
theorem exists_list_pairwise_isOrtho :
    ∃ l : List V, l.Pairwise Q.IsOrtho ∧ Submodule.span F {x : V | x ∈ l} = ⊤ := by
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := QuadraticMap.associated Q) (QuadraticForm.associated_isSymm F Q)
  refine ⟨List.ofFn b, List.pairwise_ofFn.mpr fun _ _ hij =>
    associated_isOrtho.mp (hb (Fin.ne_of_lt hij)), ?_⟩
  have hset : {x : V | x ∈ List.ofFn b} = Set.range b := by
    ext x
    simp
  rw [hset, b.span_eq]

/-- **A nondegenerate quadratic form has an anisotropic orthogonal basis.** Mathlib's
`LinearMap.BilinForm.exists_orthogonal_basis` supplies the orthogonality, and
`LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft` rules out an isotropic member: such a
member would be orthogonal to the whole space. -/
theorem Nondegenerate.exists_orthogonal_basis (hQ : Q.Nondegenerate) :
    ∃ b : Basis (Fin (finrank F V)) F V,
      (∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) ∧ ∀ i, Q (b i) ≠ 0 := by
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := QuadraticMap.associated Q) (QuadraticForm.associated_isSymm F Q)
  refine ⟨b, fun i j hij => associated_isOrtho.mp (hb hij), fun i => ?_⟩
  -- Read the statement through the associated bilinear form, which is nondegenerate too.
  have hb' := hb.not_isOrtho_basis_self_of_separatingLeft
    (nondegenerate_associated_iff.mpr hQ).1 i
  rwa [associated_eq_self_apply F Q] at hb'

/-- **A nondegenerate quadratic form has an anisotropic orthogonal spanning list.** This is
`QuadraticMap.Nondegenerate.exists_orthogonal_basis` read as a list, the shape in which the Clifford
volume element of `CliffordAlgebra.prod_map_ι_sq_scalar` consumes an orthogonal family. -/
theorem Nondegenerate.exists_list_pairwise_isOrtho (hQ : Q.Nondegenerate) :
    ∃ l : List V, l.Pairwise Q.IsOrtho ∧ l.length = finrank F V ∧
      Submodule.span F {x : V | x ∈ l} = ⊤ ∧ ∀ v ∈ l, Q v ≠ 0 := by
  obtain ⟨b, hortho, haniso⟩ := hQ.exists_orthogonal_basis
  refine ⟨List.ofFn b, ?_, List.length_ofFn, ?_, ?_⟩
  · exact List.pairwise_ofFn.mpr fun i j hij => hortho i j (Fin.ne_of_lt hij)
  · have hset : {x : V | x ∈ List.ofFn b} = Set.range b := by
      ext x
      simp
    rw [hset, b.span_eq]
  · rintro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact haniso i

end FiniteDimensional

section Triple

variable [Invertible (2 : F)]

/-- A nondegenerate quadratic form on a space of dimension at least three has three pairwise
orthogonal anisotropic vectors, taken from an anisotropic orthogonal basis. -/
theorem Nondegenerate.exists_orthogonal_triple (hQ : Q.Nondegenerate) (hV : 3 ≤ finrank F V) :
    ∃ x y z : V, Q.IsOrtho x y ∧ Q.IsOrtho x z ∧ Q.IsOrtho y z ∧
      Q x ≠ 0 ∧ Q y ≠ 0 ∧ Q z ≠ 0 := by
  let _ : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨B, horth, haniso⟩ := hQ.exists_orthogonal_basis
  let n0 : Fin (finrank F V) := ⟨0, by omega⟩
  let n1 : Fin (finrank F V) := ⟨1, by omega⟩
  let n2 : Fin (finrank F V) := ⟨2, by omega⟩
  exact ⟨B n0, B n1, B n2, horth n0 n1 (by simp [n0, n1]), horth n0 n2 (by simp [n0, n2]),
    horth n1 n2 (by simp [n1, n2]), haniso n0, haniso n1, haniso n2⟩

end Triple

/-- **An anisotropic orthogonal spanning list is a basis**, the converse of
`QuadraticMap.Nondegenerate.exists_list_pairwise_isOrtho`: the form is nondegenerate and the list
has the length of the dimension. No finiteness is assumed; the list itself makes the space
finite-dimensional. -/
theorem nondegenerate_and_length_eq_finrank_of_pairwise_isOrtho [NeZero (2 : F)] {l : List V}
    (hl : l.Pairwise Q.IsOrtho) (hspan : Submodule.span F {x : V | x ∈ l} = ⊤)
    (hQl : ∀ v ∈ l, Q v ≠ 0) :
    Q.Nondegenerate ∧ l.length = finrank F V := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
  let v : Fin l.length → V := fun i ↦ l[i]
  have hortho : LinearMap.BilinForm.iIsOrtho Q.polarBilin v := by
    intro i j hij
    refine isOrtho_polarBilin.mpr ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact List.pairwise_iff_getElem.mp hl i j i.isLt j.isLt h
    · exact isOrtho_comm.mp (List.pairwise_iff_getElem.mp hl j i j.isLt i.isLt h)
  have hself : ∀ i, Q.polarBilin (v i) (v i) ≠ 0 := fun i ↦ by
    rw [polarBilin_apply_apply, polar_self, two_smul, ← two_mul]
    exact mul_ne_zero (NeZero.ne 2) (hQl _ (List.getElem_mem _))
  have hrange : Set.range v = {x : V | x ∈ l} := by
    ext x
    simp [v, List.mem_iff_getElem, Fin.exists_iff]
  let b : Basis (Fin l.length) F V :=
    Basis.mk (LinearMap.BilinForm.linearIndependent_of_iIsOrtho hortho hself)
      (by rw [hrange, hspan])
  have hb : ⇑b = v := Basis.coe_mk _ _
  refine ⟨nondegenerate_polar_iff.mp ?_, by simpa using (finrank_eq_card_basis b).symm⟩
  exact (LinearMap.BilinForm.iIsOrtho.nondegenerate_iff_not_isOrtho_basis_self _ b
    (hb ▸ hortho)).mpr (hb ▸ hself)

/-- **An orthogonal basis of non-isotropic vectors makes the form nondegenerate**, in any
dimension. This is the basis form of
`QuadraticMap.nondegenerate_and_length_eq_finrank_of_pairwise_isOrtho`. -/
theorem nondegenerate_of_isOrthoᵢ [Invertible (2 : F)] {ι : Type*} {b : Basis ι F V}
    (hb : (associated Q).IsOrthoᵢ b) (hQ : ∀ i, Q (b i) ≠ 0) : Q.Nondegenerate :=
  nondegenerate_associated_iff.mp <| hb.nondegenerate_of_not_isOrtho_basis_self b fun i ↦ by
    rw [associated_eq_self_apply]
    exact hQ i

end QuadraticMap
