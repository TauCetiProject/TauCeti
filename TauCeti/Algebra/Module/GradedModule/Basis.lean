/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Finsupp
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.LinearAlgebra.DirectSum.Basis
public import TauCeti.Algebra.Homology.EulerCharacteristic.GradedDimension
import TauCeti.Algebra.Module.GradedModule.Finite.Rank

/-!
# Counting homogeneous basis vectors

A homogeneous basis restricts to a basis in each degree, and an element lies in a homogeneous piece
exactly when only basis vectors of that degree occur in it
(`TauCeti.InternalGrading.mem_piece_iff_repr`). Consequently the dimension of a
homogeneous piece counts basis vectors of that degree, and the graded dimension of a finite
homogeneous basis is the sum of its degree monomials; it is defined for every internal grading
of a finite-dimensional vector space (`TauCeti.InternalGrading.hasFiniteLaurentSupport`). The
same holds for a family of submodules with a `DirectSum.Decomposition`
(`Module.Basis.decompositionPiece`). Matching such bases degree by degree, two gradings of vector
spaces with finite-dimensional pieces are related by a linear equivalence of degree zero exactly
when their pieces have the same dimensions
(`TauCeti.InternalGrading.exists_linearEquiv_isHomogeneous_iff_finrank_piece_eq`).

Conversely, a basis `b` together with degrees `d` of its vectors grades the module
(`TauCeti.InternalGrading.ofBasis b d`), with `b a` in degree `d a`. A linear map out of this
grading is homogeneous of degree `q` exactly when it sends each `b a` into degree `d a + q`
(`TauCeti.InternalGrading.isHomogeneous_ofBasis_iff`), a case of the same criterion for any
grading with a homogeneous basis (`TauCeti.InternalGrading.isHomogeneous_iff_of_basis_mem`).
-/

public section

noncomputable section

namespace TauCeti.InternalGrading

variable {R M ι α : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] (G : InternalGrading R M ι) (b : Module.Basis α R M) (d : α → ι)
  (hb : ∀ a, b a ∈ G.piece (d a))

include hb

/-- Each graded piece is spanned by the basis vectors of that degree. -/
theorem piece_eq_span_basis (p : ι) :
    G.piece p = Submodule.span R (Set.range fun a : {a // d a = p} ↦ b a.val) := by
  classical
  have hr : Set.range (fun a : {a // d a = p} ↦ b a.val) = b '' {a | d a = p} := by
    ext x
    simp
  rw [hr]
  apply le_antisymm
  · intro x hx
    rw [b.mem_span_image]
    intro a ha
    rw [Set.mem_ofPred_eq]
    by_contra h
    have hz := b.repr_decompose_apply_of_mem hb x a
    rw [DirectSum.decompose_of_mem_ne _ hx (Ne.symm h)] at hz
    exact (Finsupp.mem_support_iff.mp ha) (by simpa using hz.symm)
  · apply Submodule.span_le.2
    rintro _ ⟨a, ha, rfl⟩
    exact ha ▸ hb a

/-- An element has degree `p` exactly when each of its nonzero coordinates in a homogeneous basis is
at a basis vector of degree `p`. -/
theorem mem_piece_iff_repr {p : ι} {x : M} :
    x ∈ G.piece p ↔ ∀ a, b.repr x a ≠ 0 → d a = p := by
  have hr : (Set.range fun a : {a // d a = p} ↦ b a.val) = b '' {a | d a = p} := by
    ext x
    simp
  rw [G.piece_eq_span_basis b d hb, hr, b.mem_span_image]
  simp [Set.subset_def]

/-- The basis vectors of a given degree form a basis of that homogeneous piece. -/
def basisPiece (p : ι) : Module.Basis {a // d a = p} R (G.piece p) :=
  (b.spanImageFiber d p).map (LinearEquiv.ofEq _ _ (b.eq_span_image_fiber_of_mem hb p).symm)

/-- The restricted homogeneous basis has the same vectors as the original basis. -/
@[simp]
theorem coe_basisPiece_apply (p : ι) (a : {a // d a = p}) :
    (G.basisPiece b d hb p a : M) = b a.val := by
  simp [basisPiece]

/-- The coordinates of a homogeneous element in the restricted basis are its coordinates in the
original basis. -/
@[simp]
theorem basisPiece_repr_apply (p : ι) (x : G.piece p) (a : {a // d a = p}) :
    (G.basisPiece b d hb p).repr x a = b.repr (x : M) a := by
  simp [basisPiece]

/-- The rank of a homogeneous piece counts the basis vectors of that degree. -/
theorem finrank_piece_eq_card_basis [StrongRankCondition R] (p : ι) :
    Module.finrank R (G.piece p) = Nat.card {a // d a = p} :=
  Module.finrank_eq_nat_card_basis (G.basisPiece b d hb p)

/-- A linear map out of a module with a homogeneous basis is homogeneous of degree `q` exactly
when it sends each basis vector `b a` into degree `d a + q`. -/
theorem isHomogeneous_iff_of_basis_mem [Add ι] {N : Type*} [AddCommMonoid N] [Module R N]
    {ℬ : ι → Submodule R N} {f : M →ₗ[R] N} {q : ι} :
    LinearMap.IsHomogeneous f G.piece ℬ q ↔ ∀ a, f (b a) ∈ ℬ (d a + q) := by
  -- Homogeneity is a property of the whole family of pieces, so lift the pointwise span equality
  -- to an equality of families before applying the span criterion.
  have hG : G.piece = fun p ↦ Submodule.span R (Set.range fun a : {a // d a = p} ↦ b a.val) :=
    funext (G.piece_eq_span_basis b d hb)
  rw [hG, LinearMap.isHomogeneous_span_iff]
  simp

end TauCeti.InternalGrading

namespace Module.Basis

open TauCeti.InternalGrading

variable {R M ι α : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] (b : Module.Basis α R M) (d : α → ι)

/-- For a family of submodules with a decomposition, the vectors of a homogeneous basis lying in
a given piece form a basis of that piece. -/
def decompositionPiece (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (hb : ∀ a, b a ∈ ℳ (d a)) (p : ι) : Module.Basis {a // d a = p} R (ℳ p) :=
  ((ofDecomposition ℳ).basisPiece b d
    (fun a ↦ by rw [ofDecomposition_piece]; exact hb a) p).map
      (LinearEquiv.ofEq _ _ (congrFun (ofDecomposition_piece ℳ) p))

/-- The restricted homogeneous basis of a decomposition piece has the same vectors as the original
basis. -/
@[simp]
theorem coe_decompositionPiece_apply (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (hb : ∀ a, b a ∈ ℳ (d a)) (p : ι) (a : {a // d a = p}) :
    (decompositionPiece b d ℳ hb p a : M) = b a.val := by
  simp [decompositionPiece]

/-- The coordinates of an element of a decomposition piece in the restricted basis are its
coordinates in the original basis. -/
@[simp]
theorem decompositionPiece_repr_apply (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (hb : ∀ a, b a ∈ ℳ (d a)) (p : ι) (x : ℳ p) (a : {a // d a = p}) :
    (decompositionPiece b d ℳ hb p).repr x a = b.repr (x : M) a := by
  simp [decompositionPiece]

end Module.Basis

namespace TauCeti.InternalGrading

/-- An internal grading of a finite-dimensional vector space has finite Laurent support. -/
theorem hasFiniteLaurentSupport {K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] (G : InternalGrading K M ℤ) :
    HasFiniteLaurentSupport K fun p ↦ G.piece p :=
  ⟨fun _ ↦ inferInstance, G.finite_support_finrank_piece⟩

variable {K M α : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]
  [Fintype α] (G : InternalGrading K M ℤ) (b : Module.Basis α K M) (d : α → ℤ)
  (hb : ∀ a, b a ∈ G.piece (d a))

include b hb

/-- A finite homogeneous basis computes the Laurent polynomial graded dimension. -/
theorem gradedDimension_eq_sum_basis (h : HasFiniteLaurentSupport K fun p ↦ G.piece p) :
    gradedDimension K (fun p ↦ G.piece p) h = ∑ a, LaurentPolynomial.T (d a) := by
  classical
  ext p
  rw [coeff_gradedDimension, G.finrank_piece_eq_card_basis b d hb]
  simp [LaurentPolynomial.T_apply, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm]

end TauCeti.InternalGrading

/-! ### The grading of a basis by assigned degrees -/

namespace TauCeti.InternalGrading

variable {R M N ι α : Type*} [Ring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [DecidableEq ι]

/-- The grading of a module with a basis `b` that puts each basis vector `b a` in degree `d a`: the
grading `TauCeti.InternalGrading.finsupp` of the coordinates, transported along `b`. -/
def ofBasis (b : Module.Basis α R M) (d : α → ι) : InternalGrading R M ι :=
  (finsupp R d).map b.repr.symm

/-- The degree-`p` piece of `TauCeti.InternalGrading.ofBasis b d` is the image under `b.repr.symm`
of the coordinates supported on basis vectors of degree `p`. -/
theorem ofBasis_piece (b : Module.Basis α R M) (d : α → ι) (p : ι) :
    (ofBasis b d).piece p = ((finsupp R d).piece p).map b.repr.symm.toLinearMap :=
  map_piece _ _ p

/-- An element has degree `p` for `TauCeti.InternalGrading.ofBasis b d` exactly when each of its
nonzero coordinates is at a basis vector of degree `p`. -/
@[simp]
theorem mem_ofBasis_piece_iff {b : Module.Basis α R M} {d : α → ι} {p : ι} {x : M} :
    x ∈ (ofBasis b d).piece p ↔ ∀ a, b.repr x a ≠ 0 → d a = p := by
  rw [ofBasis, mem_map_piece_iff, LinearEquiv.symm_symm, mem_finsupp_piece_iff]

/-- The basis vector `b a` has degree `d a`. -/
theorem basis_mem_ofBasis_piece (b : Module.Basis α R M) (d : α → ι) (a : α) :
    b a ∈ (ofBasis b d).piece (d a) := by
  rw [ofBasis, mem_map_piece_iff, LinearEquiv.symm_symm, Module.Basis.repr_self]
  exact single_mem_finsupp_piece a 1

/-- A linear map out of a module graded by a basis is homogeneous of degree `q` exactly when it
sends each basis vector `b a` into degree `d a + q`. -/
theorem isHomogeneous_ofBasis_iff [Add ι] {b : Module.Basis α R M} {d : α → ι}
    {ℬ : ι → Submodule R N} {f : M →ₗ[R] N} {q : ι} :
    LinearMap.IsHomogeneous f (ofBasis b d).piece ℬ q ↔ ∀ a, f (b a) ∈ ℬ (d a + q) :=
  (ofBasis b d).isHomogeneous_iff_of_basis_mem b d (basis_mem_ofBasis_piece b d)

/-- The coordinates `b.repr` have degree zero, from the grading of `b` to the grading of the
coordinates by `d`. -/
theorem isHomogeneous_repr_ofBasis (b : Module.Basis α R M) (d : α → ι) [AddMonoid ι] :
    LinearMap.IsHomogeneous b.repr.toLinearMap (ofBasis b d).piece (finsupp R d).piece 0 :=
  (finsupp R d).isHomogeneous_map_symm b.repr.symm

end TauCeti.InternalGrading

/-! ### Graded vector spaces with the same graded dimensions -/

namespace TauCeti.InternalGrading

variable {K M M' ι : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [AddCommGroup M']
  [Module K M'] [DecidableEq ι] [AddMonoid ι] {G : InternalGrading K M ι}
  {G' : InternalGrading K M' ι}

/-- **Graded vector spaces with finite-dimensional pieces are classified by their dimensions**:
two gradings are related by a linear equivalence of degree zero exactly when their pieces have the
same dimension in every degree. -/
theorem exists_linearEquiv_isHomogeneous_iff_finrank_piece_eq [∀ p, Module.Finite K (G.piece p)]
    [∀ p, Module.Finite K (G'.piece p)] :
    (∃ e : M ≃ₗ[K] M', LinearMap.IsHomogeneous e.toLinearMap G.piece G'.piece 0) ↔
      ∀ p, Module.finrank K (G.piece p) = Module.finrank K (G'.piece p) := by
  refine ⟨fun ⟨e, he⟩ p ↦ (he.pieceEquiv p).finrank_eq, fun h ↦ ?_⟩
  -- Bases of the pieces, collected into homogeneous bases of `M` and `M'` whose index types are
  -- matched degree by degree.
  have hb := G.isInternal.collectedBasis_mem fun p ↦ Module.finBasis K (G.piece p)
  have hb' := G'.isInternal.collectedBasis_mem fun p ↦ Module.finBasis K (G'.piece p)
  refine ⟨(G.isInternal.collectedBasis fun p ↦ Module.finBasis K (G.piece p)).equiv
    (G'.isInternal.collectedBasis fun p ↦ Module.finBasis K (G'.piece p))
    (Equiv.sigmaCongrRight fun p ↦ finCongr (h p)), ?_⟩
  rw [G.isHomogeneous_iff_of_basis_mem _ Sigma.fst hb]
  intro a
  rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.sigmaCongrRight_apply,
    add_zero]
  exact hb' ⟨a.1, _⟩

end TauCeti.InternalGrading
