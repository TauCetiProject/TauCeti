/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TauCeti.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Bases adapted to a subspace

A subspace of a finite-dimensional vector space over a division ring is spanned by a subset of
a basis indexed by any finite type of size `finrank k V`. The cardinality of that subset is the
dimension of the subspace. This is useful when constructions on coordinate summands must be applied
to arbitrary subspaces. The basis is assembled from bases of the subspace and of a complement.
Equivalently, in that basis the subspace is cut out by the vanishing of the remaining coordinates.
Any finite-dimensional subspace of dimension `e` is also the range of a linear map from `kᵉ` with a
linear left inverse, which gives linear coordinates on it.

Over a commutative ring, a finite free submodule with finite free quotient is spanned by
a subset of a `Fin n`-indexed basis (`Submodule.exists_basis_span_image_eq_of_free`).

Two finite-dimensional subspaces admit bases sharing an initial basis of their intersection, whose
combined complementary parts complete a basis of their sum. This gives compatible
coordinates for comparing determinants of the four subspaces.

The image of a submodule under a semilinear map has the same span as the images of any of its
bases, including when that span is taken over a larger scalar ring and without assuming surjectivity
of the scalar ring homomorphism.
-/

public section

open Submodule TauCeti

namespace Submodule

/-- A submodule `M` of `W` such that `M` and `W ⧸ M` are finite free is a coordinate summand for a
basis of `W`; the number of basis vectors that span it is its rank. -/
theorem exists_basis_span_image_eq_of_free {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] (M : Submodule R W) [Module.Free R M] [Module.Finite R M]
    [Module.Free R (W ⧸ M)] [Module.Finite R (W ⧸ M)] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) R W) (s : Finset (Fin n)),
      span R (b '' (s : Set (Fin n))) = M ∧ s.card = Module.finrank R M := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R W
    exact ⟨1, .ofRepr default, Finset.univ, Subsingleton.elim _ _, by simp⟩
  let bM := Module.finBasis R M
  let b := bM.sumQuot (Module.finBasis R (W ⧸ M))
  let e := finSumFinEquiv (m := Module.finrank R M) (n := Module.finrank R (W ⧸ M))
  let s := Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)
  refine ⟨_, b.reindex e, s, ?_, by simp [s]⟩
  have h : b.reindex e '' (s : Set _) = Set.range fun i ↦ (bM i : W) := by
    ext x
    simp [b, s]
  rw [h, bM.span_range_coe]

variable {k V : Type*} [DivisionRing k] [AddCommMonoid V] [Module k V]

section Finite

variable [Module.Finite k V]

/-- A subspace of a finite-dimensional vector space is a coordinate summand for a basis indexed by
any finite type `ι` of size `finrank k V`. -/
theorem exists_basis_span_image_eq (W : Submodule k V) {ι : Type*} [Finite ι]
    (hι : Module.finrank k V = Nat.card ι) :
    ∃ (b : Module.Basis ι k V) (s : Finset ι),
      span k (b '' (s : Set ι)) = W ∧ s.card = Module.finrank k W := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := V)
  have := Fintype.ofFinite ι
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  let bW := Module.finBasis k W
  let c := (bW.prod (Module.finBasis k W')).map (W.prodEquivOfIsCompl W' hW')
  let e := Fintype.equivOfCardEq <|
    (Module.finrank_eq_card_basis c).symm.trans (hι.trans Nat.card_eq_fintype_card)
  let s := Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)
  refine ⟨c.reindex e, s, ?_, by simp [s]⟩
  have himage : c.reindex e '' (s : Set _) = Set.range fun i ↦ (bW i : V) := by
    ext x
    simp [s, c, Module.Basis.prod_apply]
  rw [himage, bW.span_range_coe]

/-- In a suitable basis indexed by any finite type `ι` of size `finrank k V`, a subspace `W` is
cut out by the vanishing of the coordinates outside a set of `finrank k W` indices. -/
theorem exists_basis_mem_iff_forall_repr_eq_zero (W : Submodule k V) {ι : Type*} [Finite ι]
    (hι : Module.finrank k V = Nat.card ι) :
    ∃ (b : Module.Basis ι k V) (s : Finset ι),
      (∀ v, v ∈ W ↔ ∀ i ∉ s, b.repr v i = 0) ∧ s.card = Module.finrank k W := by
  obtain ⟨b, s, hspan, hs⟩ := W.exists_basis_span_image_eq hι
  refine ⟨b, s, fun v ↦ ?_, hs⟩
  simp only [← hspan, b.mem_span_image_iff_repr_eq_zero, Finset.mem_coe]

end Finite

/-- **Coordinates on a finite-dimensional subspace.** A subspace `W` of dimension `e` is the range
of a linear map `g : kᵉ → V` that has a linear left inverse `π : V → kᵉ`. -/
theorem exists_range_eq_and_comp_eq_id (W : Submodule k V) [Module.Finite k W] :
    ∃ (g : (Fin (Module.finrank k W) → k) →ₗ[k] V) (π : V →ₗ[k] Fin (Module.finrank k W) → k),
      LinearMap.range g = W ∧ π ∘ₗ g = LinearMap.id := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := V)
  let g := W.subtype ∘ₗ (Module.finBasis k W).equivFun.symm.toLinearMap
  obtain ⟨π, hπ⟩ := g.exists_leftInverse_of_injective <| LinearMap.ker_eq_bot.2 <|
    Subtype.val_injective.comp (Module.finBasis k W).equivFun.symm.injective
  refine ⟨g, π, ?_, hπ⟩
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

/-- Two finite-dimensional subspaces admit bases with a common initial basis for their intersection.
The concatenation of the common part and the two complementary parts is a basis
of their sum. Empty parts, nested subspaces and the zero space are allowed. -/
theorem exists_linearIndependent_span_inf_sup (U W : Submodule k V)
    [Module.Finite k U] [Module.Finite k W] :
    ∃ (p q r : ℕ) (x : Fin p → V) (y : Fin q → V) (z : Fin r → V),
      LinearIndependent k (Fin.append x (Fin.append y z)) ∧
      span k (Set.range x) = U ⊓ W ∧
      span k (Set.range (Fin.append x y)) = U ∧
      span k (Set.range (Fin.append x z)) = W ∧
      span k (Set.range (Fin.append x (Fin.append y z))) = U ⊔ W := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := V)
  -- Choose complements of the intersection inside each subspace.
  obtain ⟨Y, hIY, hU⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_left : U ⊓ W ≤ U)
  obtain ⟨Z, hIZ, hW⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : U ⊓ W ≤ W)
  have hZW : Z ≤ W := hW ▸ le_sup_right
  have : Module.Finite k Y := finiteDimensional_of_le (hU ▸ le_sup_right : Y ≤ U)
  have : Module.Finite k Z := finiteDimensional_of_le hZW
  have hUZ : Disjoint U Z :=
    disjoint_def.2 fun v hvU hvZ ↦ disjoint_def.1 hIZ v ⟨hvU, hZW hvZ⟩ hvZ
  let bX := Module.finBasis k ↥(U ⊓ W)
  let bY := Module.finBasis k Y
  let bZ := Module.finBasis k Z
  refine ⟨_, _, _, (fun i ↦ (bX i : V)), (fun i ↦ (bY i : V)), (fun i ↦ (bZ i : V)),
    ?_, bX.span_range_coe, ?_, ?_, ?_⟩
  · have hxy := linearIndependent_fin_append.2
      ⟨bX.linearIndependent_coe_basis, bY.linearIndependent_coe_basis, by
        simp only [Module.Basis.span_range_coe]; exact hIY⟩
    have hxyz := linearIndependent_fin_append.2
      ⟨hxy, bZ.linearIndependent_coe_basis, by
        simp only [span_range_fin_append, Module.Basis.span_range_coe, hU]; exact hUZ⟩
    rw [Fin.append_assoc] at hxyz
    exact (linearIndependent_equiv (finCongr (Nat.add_assoc _ _ _))).1 hxyz
  · simp only [span_range_fin_append, Module.Basis.span_range_coe, hU]
  · simp only [span_range_fin_append, Module.Basis.span_range_coe, hW]
  · simp only [span_range_fin_append, Module.Basis.span_range_coe, ← sup_assoc, hU]
    calc U ⊔ Z = U ⊔ ((U ⊓ W) ⊔ Z) := by rw [← sup_assoc, sup_inf_self]
      _ = U ⊔ W := by rw [hW]

end Submodule

namespace Module.Basis

/-- The span of the image of a submodule under a semilinear map is generated by the images of any
basis, including when the span is taken over a larger scalar ring. The ring homomorphism defining
semilinearity need not be surjective. -/
theorem span_image {R R' S M N α F : Type*} [Semiring R] [Semiring R'] [Semiring S]
    {σ : R →+* R'} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R' N] [Module S N]
    [SMul R' S] [IsScalarTower R' S N] [FunLike F M N] [SemilinearMapClass F σ M N]
    {U : Submodule R M} (b : Basis α R U) (f : F) :
    Submodule.span S (f '' (U : Set M)) = Submodule.span S (Set.range fun i ↦ f (b i)) := by
  have hrange : Set.range ((LinearMap.ofClass f).domRestrict U) = f '' (U : Set M) := by
    ext x
    simp
  simpa only [hrange, Function.comp_def, LinearMap.domRestrict_apply, LinearMap.coe_ofClass] using
    Submodule.span_range_eq_span_range_comp_of_span_eq_top b.span_eq
      ((LinearMap.ofClass f).domRestrict U)

end Module.Basis
