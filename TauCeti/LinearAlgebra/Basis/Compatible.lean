/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.Order.ModularLattice.Compatible
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.DirectSum.Module

/-!
# Compatible families of subspaces and adapted bases

A family of submodules is compatible (`TauCeti.IsLatticeCompatible`) when the sublattice it
generates is distributive. This file identifies compatibility of subspaces of a vector space with
the existence of a common adapted basis, the form in which compatibility of the Hodge, weight and
Kashiwara–Malgrange filtrations is used in linear algebra: one basis splits finitely many subspaces
at once, hence all of finitely many filtrations with finitely many distinct steps.

* `LinearIndependent.isLatticeCompatible_span_image`: over any semiring, the spans of the
  subfamilies `v '' s i` of one linearly independent family `v` are compatible, since spans of
  subfamilies meet in the span of the common subfamily (`LinearIndependent.span_image_inter`). In
  particular coordinate subspaces of a basis are compatible.
* `TauCeti.isLatticeCompatible_iff_exists_linearIndepOn`: a finite family of subspaces of a vector
  space is compatible exactly when the space has a basis `b` (as a set) with each subspace spanned
  by the basis vectors it contains.

Two examples show the scope of the notion. The three coordinate planes of `K³` are compatible
(`TauCeti.isLatticeCompatible_coordinatePlanes`), though they are not a chain. The lines through
`e₀`, `e₁` and `e₀ + e₁` in a plane are pairwise compatible, as any two elements of a lattice are
(`TauCeti.isLatticeCompatible_pair`), but not compatible
(`TauCeti.not_isLatticeCompatible_three_lines`): the third meets the join of the others in itself,
and each of the others in zero.

## References

* M. Saito, *Modules de Hodge polarisables*, Publ. Res. Inst. Math. Sci. 24 (1988), 849–995,
  §1.1 and Remark 1.2.15.
* A. Polishchuk and L. Positselski, *Quadratic Algebras*, University Lecture Series 37, Amer.
  Math. Soc., 2005, Chapter 1, Proposition 7.1.
-/

public section

open Submodule

variable {ι κ R M K V : Type*}

/-- The spans of subfamilies of a linearly independent family are compatible. -/
theorem LinearIndependent.isLatticeCompatible_span_image [Semiring R] [AddCommMonoid M] [Module R M]
    {v : κ → M} (hv : LinearIndependent R v) (s : ι → Set κ) :
    TauCeti.IsLatticeCompatible fun i ↦ span R (v '' s i) := by
  -- The spans lie in the image of the lattice homomorphism `U ↦ span R (v '' U)` out of `Set κ`.
  let f : LatticeHom (Set κ) (Submodule R M) :=
    { toFun U := span R (v '' U)
      map_sup' U V := by simp [Set.image_union, span_union]
      map_inf' U V := hv.span_image_inter U V }
  refine TauCeti.isLatticeCompatible_of_range_subset_range f ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨s i, rfl⟩

namespace TauCeti

section DivisionRing

variable [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A finite family of subspaces of a vector space is compatible exactly when there is a basis
`b` of the space, given as a linearly independent spanning set, such that each subspace is spanned
by the basis vectors it contains. -/
theorem isLatticeCompatible_iff_exists_linearIndepOn [Finite ι] {A : ι → Submodule K V} :
    IsLatticeCompatible A ↔
      ∃ b : Set V, LinearIndepOn K id b ∧ span K b = ⊤ ∧ ∀ i, A i = span K (b ∩ A i) := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb, _, hA⟩ ↦ ?_⟩
  · classical
    obtain ⟨W, hind, htop, hA⟩ := h.exists_iSupIndep
    have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
    let v := fun T ↦ Module.Basis.ofVectorSpace K (W T)
    let cb := hint.collectedBasis v
    refine ⟨Set.range cb, ?_, cb.span_eq, fun i ↦ le_antisymm ?_
      (span_le.2 Set.inter_subset_right)⟩
    · exact (linearIndepOn_id_range_iff cb.injective).2 cb.linearIndependent
    -- Each piece `W T` with `i ∈ T` is spanned by collected basis vectors lying in `A i`.
    rw [hA i]
    refine iSup₂_le fun T hT ↦ (v T).span_range_coe.ge.trans (span_mono ?_)
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨⟨T, k⟩, by simp [cb, hint.collectedBasis_coe]⟩, ?_⟩
    exact le_iSup₂ (f := fun T (_ : i ∈ T) ↦ W T) T hT (v T k).property
  · have hA' : A = fun i ↦ span K (((↑) : b → V) '' {x | (x : V) ∈ A i}) := by
      ext1 i
      conv_lhs => rw [hA i]
      congr 1
      ext x
      simp [and_comm]
    rw [hA']
    exact LinearIndependent.isLatticeCompatible_span_image hb _

end DivisionRing

/-- The three coordinate planes `span {e₀, e₁}`, `span {e₁, e₂}` and `span {e₀, e₂}` of `R³` are
compatible: they are spanned by subsets of the standard basis. -/
theorem isLatticeCompatible_coordinatePlanes (R : Type*) [Semiring R] :
    IsLatticeCompatible ![span R {(Pi.single 0 1 : Fin 3 → R), Pi.single 1 1},
      span R {(Pi.single 1 1 : Fin 3 → R), Pi.single 2 1},
      span R {(Pi.single 0 1 : Fin 3 → R), Pi.single 2 1}] := by
  convert (Pi.basisFun R (Fin 3)).linearIndependent.isLatticeCompatible_span_image
    ![{0, 1}, {1, 2}, {0, 2}] using 1
  ext1 i
  fin_cases i <;> simp

/-- The lines through `e₀`, `e₁` and `e₀ + e₁` in `R²` are not compatible: the third lies in the
join of the other two but meets each of them in zero. Any two of them are compatible, as any two
elements of a lattice are (`TauCeti.isLatticeCompatible_pair`), so compatibility is not a pairwise
condition. -/
theorem not_isLatticeCompatible_three_lines (R : Type*) [Semiring R] [Nontrivial R] :
    ¬IsLatticeCompatible ![R ∙ (Pi.single 0 1 : Fin 2 → R), R ∙ (Pi.single 1 1 : Fin 2 → R),
      R ∙ ((Pi.single 0 1 : Fin 2 → R) + Pi.single 1 1)] := by
  intro h
  set e₀ : Fin 2 → R := Pi.single 0 1
  set e₁ : Fin 2 → R := Pi.single 1 1
  have hmem (i : Fin 3) := subset_latticeClosure (Set.mem_range_self (f := ![R ∙ e₀, R ∙ e₁,
    R ∙ (e₀ + e₁)]) i)
  have hdist := isLatticeCompatible_iff.1 h (hmem 2) (hmem 0) (hmem 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hdist
  -- `e₀ + e₁` lies in the join of the first and second lines.
  have hle : R ∙ (e₀ + e₁) ≤ (R ∙ e₀) ⊔ R ∙ e₁ :=
    (span_singleton_le_iff_mem _ _).2 (add_mem (mem_sup_left (mem_span_singleton_self e₀))
      (mem_sup_right (mem_span_singleton_self e₁)))
  -- The third line meets each of the others in zero: compare a coordinate where the other vanishes,
  -- using that every coordinate of `e₀ + e₁` is `1`.
  have he (j : Fin 2) : (e₀ + e₁) j = 1 := by fin_cases j <;> simp [e₀, e₁]
  have hdisj (v : Fin 2 → R) (j : Fin 2) (hv : v j = 0) : (R ∙ (e₀ + e₁)) ⊓ R ∙ v = ⊥ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    obtain ⟨⟨a, rfl⟩, ⟨c, hc⟩⟩ := And.imp mem_span_singleton.1 mem_span_singleton.1 (mem_inf.1 hx)
    have h1 := congrFun hc j
    simp only [Pi.smul_apply, hv, he, smul_eq_mul, mul_zero, mul_one] at h1
    simp [← h1]
  rw [inf_eq_left.2 hle, hdisj e₀ 1 (by simp [e₀]), hdisj e₁ 0 (by simp [e₁]), sup_bot_eq,
    span_singleton_eq_bot] at hdist
  simpa [he] using congrFun hdist 0

end TauCeti
