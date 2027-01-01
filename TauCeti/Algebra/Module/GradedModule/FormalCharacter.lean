/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.Algebra.Module.GradedModule.Concentrated
public import TauCeti.Algebra.Module.GradedModule.Dual.Basic
public import TauCeti.Algebra.Module.GradedModule.Finite.Rank
public import TauCeti.Algebra.Module.GradedModule.Prod
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basis

import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# Formal characters of finitely generated graded modules

Let `G` be an internal grading, indexed by a type `X`, of a finitely generated module `M` over a
nontrivial semiring `K`. Only finitely many pieces `M_μ = G.piece μ` are nonzero, and the
**formal character** of the grading is the element

`ch M = ∑_μ (Module.finrank K M_μ) · [μ]`

of `ℤ[X]`. Here `Module.finrank` is `0` for a module of infinite rank; the pieces are finitely
generated, so this happens only when `K` fails the strong rank condition.

The character is additive
* on short exact sequences, and for a homogeneous submodule and its quotient, when `K` satisfies the
  strong rank condition and the rank-nullity theorem (`HasRankNullity`), as a division ring does;
* on products, when `K` satisfies the strong rank condition and the pieces are free.

It is multiplicative on tensor products, graded by total degree, when `K` is commutative and
satisfies the strong rank condition and the pieces are free, and a module concentrated in degree
`μ` has character `(Module.finrank K M) · [μ]`. When `K` is commutative and nontrivial, `M` is
projective and the pieces are free, the character of the graded dual, in which a functional of
degree `μ` is supported on the piece of degree `-μ`, is obtained from `ch M` by negating the
degrees.

The maps in a short exact sequence may be linear over a ring `S` acting compatibly with `K`, and
the sub and quotient may be taken by a homogeneous `S`-submodule. The case in view is a type-1
module over the specialized integral form `S = U_k` of a quantized enveloping algebra, graded by
the weight lattice `X`, whose character is treated in
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Character`.

Finite generation of `M` is the natural hypothesis: over a field, `M` is finite-dimensional exactly
when all `M_μ` are finite-dimensional and almost all of them vanish, which is what an element of
`ℤ[X]` with these coefficients records.

For `X = ℤ`, the formal character of a grading of a finite-dimensional vector space is its graded
dimension `TauCeti.gradedDimension` in `ℤ[T;T⁻¹] = ℤ[ℤ]`. For `X = ℤ × ℤ`,
`TauCeti.InternalGrading.poincareSeries` records the same dimensions in the semiring `ℕ[ℤ × ℤ]`.

## Main definitions

* `TauCeti.InternalGrading.formalCharacter`: the formal character
  `∑_μ (Module.finrank K M_μ) · [μ] ∈ ℤ[X]`.

## Main results

* `TauCeti.InternalGrading.formalCharacter_coeff`: the coefficients are the values of
  `Module.finrank` on the pieces.
* `TauCeti.InternalGrading.sum_formalCharacter_coeff_eq_finrank`: under the strong rank condition,
  when the pieces are free, the coefficients add up to `Module.finrank K M`.
* `TauCeti.InternalGrading.lift_one_formalCharacter`: under the same hypotheses, the augmentation
  `ℤ[X] → ℤ` sends the character to `Module.finrank K M`, when the degrees form a monoid.
* `TauCeti.InternalGrading.formalCharacter_eq_sum_of_basis`: under the strong rank condition, the
  character is the sum of the degrees of a homogeneous basis.
* `LinearEquiv.formalCharacter_congr`: graded isomorphisms preserve the character.
* `TauCeti.InternalGrading.formalCharacter_eq_add_of_exact`: additivity on short exact sequences,
  under rank-nullity.
* `TauCeti.InternalGrading.formalCharacter_submodule_add_quotient`: additivity for a homogeneous
  submodule and its quotient, under rank-nullity.
* `TauCeti.InternalGrading.formalCharacter_prod`: additivity for a product of modules with free
  pieces.
* `TauCeti.InternalGrading.formalCharacter_map`: transporting a grading along a linear equivalence
  does not change the character.
* `TauCeti.InternalGrading.formalCharacter_concentrated`: a module concentrated in degree `μ` has
  character `(Module.finrank K M) · [μ]`.
* `TauCeti.InternalGrading.gradedDimension_eq_formalCharacter`: for `X = ℤ`, the graded dimension
  is the formal character.
* `TauCeti.InternalGrading.formalCharacter_tensorProduct`: `ch (M ⊗ N) = ch M * ch N` for modules
  with free pieces; `TauCeti.InternalGrading.gradedDimension_tensorProduct` is its case `X = ℤ`
  over a field.
* `TauCeti.InternalGrading.formalCharacter_dual`: for a finite projective module with free pieces,
  the character of the graded dual is the image of `ch M` under `[μ] ↦ [-μ]`.
-/

public section

open Module DirectSum

namespace TauCeti.InternalGrading

universe v

variable {X K : Type*} [DecidableEq X]

section Defs

variable {M : Type*} [Semiring K] [Nontrivial K] [AddCommMonoid M] [Module K M] [Module.Finite K M]

/-- **The formal character** of a graded finitely generated module: the element of `ℤ[X]` whose
coefficient at `μ` is the `Module.finrank` of the piece of degree `μ`. -/
noncomputable def formalCharacter (G : InternalGrading K M X) : AddMonoidAlgebra ℤ X :=
  .ofCoeff (.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero
    (Finsupp.ofSupportFinite _ G.finite_support_finrank_piece))

/-- The coefficient of the formal character at `μ` is the `Module.finrank` of the piece of degree
`μ`. -/
@[simp]
theorem formalCharacter_coeff (G : InternalGrading K M X) (μ : X) :
    G.formalCharacter.coeff μ = (finrank K (G.piece μ) : ℤ) := by
  rw [formalCharacter, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply,
    Finsupp.ofSupportFinite_coe]

/-- **Graded isomorphisms preserve the formal character.** -/
theorem _root_.LinearEquiv.formalCharacter_congr [AddZeroClass X] {N : Type*} [AddCommMonoid N]
    [Module K N] [Module.Finite K N] {G : InternalGrading K M X} {H : InternalGrading K N X}
    (e : M ≃ₗ[K] N) (he : LinearMap.IsHomogeneous e.toLinearMap G.piece H.piece 0) :
    G.formalCharacter = H.formalCharacter :=
  AddMonoidAlgebra.ext (Finsupp.ext fun μ ↦ by
    rw [formalCharacter_coeff, formalCharacter_coeff, ← e.finrank_map_eq (G.piece μ),
      he.map_piece_eq_inf_range_of_degree_zero, e.range, inf_top_eq])

/-- **The formal character as a sum over a homogeneous basis.** If `K` satisfies the strong rank
condition, then each basis vector contributes its degree. -/
theorem formalCharacter_eq_sum_of_basis [StrongRankCondition K] {α : Type*} [Fintype α]
    (G : InternalGrading K M X) (b : Module.Basis α K M) (d : α → X)
    (hb : ∀ a, b a ∈ G.piece (d a)) :
    G.formalCharacter = ∑ a, AddMonoidAlgebra.single (d a) 1 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun μ ↦ ?_)
  rw [formalCharacter_coeff, G.finrank_piece_eq_card_basis b d hb, AddMonoidAlgebra.coeff_sum,
    _root_.sum_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Finsupp.single_apply, eq_comm]

/-- **Transporting a grading along a linear equivalence does not change the formal character.** -/
@[simp]
theorem formalCharacter_map {N : Type*} [AddCommMonoid N] [Module K N] [Module.Finite K N]
    (G : InternalGrading K M X) (e : M ≃ₗ[K] N) :
    (G.map e).formalCharacter = G.formalCharacter :=
  AddMonoidAlgebra.ext (Finsupp.ext fun μ ↦ by
    rw [formalCharacter_coeff, formalCharacter_coeff, map_piece, e.finrank_map_eq])

/-- **A module concentrated in degree `μ` has character `(Module.finrank K M) · [μ]`.** -/
@[simp]
theorem formalCharacter_concentrated (μ : X) :
    (concentrated K M μ).formalCharacter = AddMonoidAlgebra.single μ (finrank K M : ℤ) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun ν ↦ ?_)
  rw [formalCharacter_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [h, concentrated_piece_self, finrank_top]
  · rw [concentrated_piece_of_ne K M h, finrank_bot, Nat.cast_zero]

end Defs

/-- For `X = ℤ`, **the graded dimension of a finite-dimensional graded vector space is its formal
character**, both having the dimensions of the pieces as coefficients. -/
theorem gradedDimension_eq_formalCharacter {M : Type*} [DivisionRing K] [AddCommGroup M]
    [Module K M] [Module.Finite K M] (G : InternalGrading K M ℤ)
    (h : HasFiniteLaurentSupport K fun p ↦ G.piece p) :
    gradedDimension K (fun p ↦ G.piece p) h = G.formalCharacter :=
  AddMonoidAlgebra.ext (Finsupp.ext fun p ↦ by
    rw [coeff_gradedDimension, formalCharacter_coeff])

section Free

variable {M : Type*} [Semiring K] [StrongRankCondition K] [AddCommMonoid M] [Module K M]
  [Module.Finite K M]

/-- **The coefficients of the formal character add up to the rank of the module**, when the
coefficients satisfy the strong rank condition and the pieces are free, as over a division ring. -/
theorem sum_formalCharacter_coeff_eq_finrank (G : InternalGrading K M X)
    [∀ μ, Module.Free K (G.piece μ)] :
    (G.formalCharacter.coeff.sum fun _ n ↦ n) = (finrank K M : ℤ) := by
  let b := G.isInternal.collectedBasis fun μ ↦ Module.Free.chooseBasis K (G.piece μ)
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite (Σ μ, Module.Free.ChooseBasisIndex K (G.piece μ))
  rw [G.formalCharacter_eq_sum_of_basis b Sigma.fst (G.isInternal.collectedBasis_mem _),
    AddMonoidAlgebra.coeff_sum, ← Finsupp.sum_finsetSum_index (fun _ ↦ rfl) fun _ _ _ ↦ rfl,
    finrank_eq_card_basis b]
  simp

/-- **The augmentation `ℤ[X] → ℤ`, `[μ] ↦ 1`, sends the formal character to the rank of the
module**, when the coefficients satisfy the strong rank condition and the pieces are free. -/
theorem lift_one_formalCharacter {X : Type*} [AddMonoid X] [DecidableEq X]
    (G : InternalGrading K M X) [∀ μ, Module.Free K (G.piece μ)] :
    AddMonoidAlgebra.lift ℤ ℤ X 1 G.formalCharacter = (finrank K M : ℤ) := by
  rw [← G.sum_formalCharacter_coeff_eq_finrank, AddMonoidAlgebra.lift_apply]
  simp

end Free

/-- An endomorphism acting by a scalar on each free piece has trace given by evaluating
the formal character at those scalars. -/
theorem trace_eq_map_formalCharacter {M : Type*} [CommSemiring K] [StrongRankCondition K]
    [AddCommMonoid M] [Module K M] [Module.Finite K M] (G : InternalGrading K M X)
    [∀ μ, Module.Free K (G.piece μ)] (f : M →ₗ[K] M) (φ : AddMonoidAlgebra ℤ X →+ K)
    (hf : ∀ ⦃μ⦄ ⦃m⦄, m ∈ G.piece μ → f m = φ (AddMonoidAlgebra.single μ 1) • m) :
    LinearMap.trace K M f = φ G.formalCharacter := by
  classical
  let b := G.isInternal.collectedBasis fun μ ↦ Module.Free.chooseBasis K (G.piece μ)
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite (Σ μ, Module.Free.ChooseBasisIndex K (G.piece μ))
  have hb (a) : b a ∈ G.piece a.1 := G.isInternal.collectedBasis_mem _ a
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace,
    G.formalCharacter_eq_sum_of_basis b Sigma.fst hb, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hf (hb a)]
  simp

section Exact

variable [Ring K] [StrongRankCondition K] {M P : Type*} {N : Type v}
  [HasRankNullity.{v} K]
  [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup N] [Module K N] [Module.Finite K N]
  [AddCommGroup P] [Module K P] [Module.Finite K P]

/-- If in each degree `g` maps the piece of `N` onto the piece of `P`, with kernel the image of the
piece of `M` under the injective map `f`, then `ch N = ch M + ch P`. -/
private theorem formalCharacter_eq_add_of_map_piece {G : InternalGrading K M X}
    {H : InternalGrading K N X} {L : InternalGrading K P X} {f : M →ₗ[K] N} {g : N →ₗ[K] P}
    (hinj : Function.Injective f) (himg : ∀ μ, (H.piece μ).map g = L.piece μ)
    (hker : ∀ μ, H.piece μ ⊓ LinearMap.ker g = (G.piece μ).map f) :
    H.formalCharacter = G.formalCharacter + L.formalCharacter := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun μ ↦ ?_)
  have := H.moduleFinite_piece μ
  have hrank := g.finrank_map_add_finrank_inf_ker (H.piece μ)
  rw [himg, hker, ← (Submodule.equivMapOfInjective f hinj _).finrank_eq] at hrank
  rw [AddMonoidAlgebra.coeff_add, _root_.add_apply]
  simp only [formalCharacter_coeff]
  omega

/-- **The formal character is additive on short exact sequences.** Let `K` satisfy the strong rank
condition and the rank-nullity theorem, as a division ring does. For a short exact sequence
`0 → M → N → P → 0` of maps homogeneous of degree zero, `ch N = ch M + ch P`. The maps may be linear
over any semiring `S` such that `S`-linear maps are `K`-linear. -/
theorem formalCharacter_eq_add_of_exact [AddZeroClass X] {S : Type*} [Semiring S]
    [Module S M] [Module S N] [Module S P] [LinearMap.CompatibleSMul M N K S]
    [LinearMap.CompatibleSMul N P K S]
    {G : InternalGrading K M X} {H : InternalGrading K N X}
    {L : InternalGrading K P X} {f : M →ₗ[S] N} {g : N →ₗ[S] P}
    (hf : LinearMap.IsHomogeneous f G.piece H.piece 0)
    (hg : LinearMap.IsHomogeneous g H.piece L.piece 0) (hinj : Function.Injective f)
    (hex : Function.Exact f g) (hsurj : Function.Surjective g) :
    H.formalCharacter = G.formalCharacter + L.formalCharacter := by
  have hfK : LinearMap.IsHomogeneous (f.restrictScalars K) G.piece H.piece 0 :=
    LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ hf.map_mem hx
  have hgK : LinearMap.IsHomogeneous (g.restrictScalars K) H.piece L.piece 0 :=
    LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ hg.map_mem hx
  have hexK : Function.Exact (f.restrictScalars K) (g.restrictScalars K) := by
    simpa only [LinearMap.coe_restrictScalars] using hex
  have htop : LinearMap.range (g.restrictScalars K) = ⊤ := LinearMap.range_eq_top.2 hsurj
  refine formalCharacter_eq_add_of_map_piece (f := f.restrictScalars K)
    (g := g.restrictScalars K) hinj (fun μ ↦ ?_) fun μ ↦ ?_
  · rw [hgK.map_piece_eq_inf_range_of_degree_zero, htop, inf_top_eq]
  · rw [hfK.map_piece_eq_inf_range_of_degree_zero, hexK.linearMap_ker_eq]

/-- The formal character of a graded module is the sum of those of a homogeneous `S`-submodule and
of the quotient by it, when `K` satisfies the strong rank condition and the rank-nullity theorem. -/
theorem formalCharacter_submodule_add_quotient {S : Type*} [Ring S] [SMul K S] [Module S N]
    [IsScalarTower K S N] (H : InternalGrading K N X) (U : Submodule S N)
    (hU : SetLike.IsHomogeneous H.piece U) [Module.Finite K U] :
    (H.submodule U hU).formalCharacter + (H.quotient U hU).formalCharacter =
      H.formalCharacter := by
  refine (formalCharacter_eq_add_of_map_piece (f := U.subtype.restrictScalars K)
    (g := U.mkQ.restrictScalars K) U.injective_subtype
    (fun μ ↦ (H.quotient_piece U hU μ).symm) fun μ ↦ ?_).symm
  rw [submodule_piece, Submodule.map_comap_eq, LinearMap.range_restrictScalars,
    Submodule.range_subtype, LinearMap.ker_restrictScalars, Submodule.ker_mkQ, inf_comm]

end Exact

section Prod

variable {M N : Type*} [Semiring K] [StrongRankCondition K] [AddCommMonoid M] [Module K M]
  [Module.Finite K M] [AddCommMonoid N] [Module K N] [Module.Finite K N]

/-- **The formal character is additive on products** of graded modules with free pieces, when the
coefficients satisfy the strong rank condition. -/
@[simp]
theorem formalCharacter_prod (G : InternalGrading K M X) (H : InternalGrading K N X)
    [∀ μ, Module.Free K (G.piece μ)] [∀ μ, Module.Free K (H.piece μ)] :
    (G.prod H).formalCharacter = G.formalCharacter + H.formalCharacter := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun μ ↦ ?_)
  have := G.moduleFinite_piece μ
  have := H.moduleFinite_piece μ
  rw [AddMonoidAlgebra.coeff_add, _root_.add_apply]
  simp only [formalCharacter_coeff]
  rw [prod_piece, Submodule.finrank_prod, Nat.cast_add]

end Prod

section TensorProduct

variable {M N : Type*} [CommSemiring K] [StrongRankCondition K] [AddCommMonoid M] [Module K M]
  [Module.Finite K M] [AddCommMonoid N] [Module K N] [Module.Finite K N] [Add X]

/-- **The formal character is multiplicative on tensor products**, graded by total degree, for
modules with free pieces, when the coefficients satisfy the strong rank condition. -/
@[simp]
theorem formalCharacter_tensorProduct (G : InternalGrading K M X) (H : InternalGrading K N X)
    [∀ μ, Module.Free K (G.piece μ)] [∀ μ, Module.Free K (H.piece μ)] :
    (G.tensorProduct H).formalCharacter = G.formalCharacter * H.formalCharacter := by
  -- Count degrees along the tensor product of homogeneous bases collected from the pieces.
  let b := G.isInternal.collectedBasis fun μ ↦ Module.Free.chooseBasis K (G.piece μ)
  let c := H.isInternal.collectedBasis fun μ ↦ Module.Free.chooseBasis K (H.piece μ)
  have hb := G.isInternal.collectedBasis_mem fun μ ↦ Module.Free.chooseBasis K (G.piece μ)
  have hc := H.isInternal.collectedBasis_mem fun μ ↦ Module.Free.chooseBasis K (H.piece μ)
  have := Module.Finite.finite_basis b
  have := Module.Finite.finite_basis c
  have := Fintype.ofFinite (Σ μ, Module.Free.ChooseBasisIndex K (G.piece μ))
  have := Fintype.ofFinite (Σ μ, Module.Free.ChooseBasisIndex K (H.piece μ))
  rw [(G.tensorProduct H).formalCharacter_eq_sum_of_basis (b.tensorProduct c)
      (fun ab ↦ ab.1.1 + ab.2.1) (basis_tensorProduct_mem_tensorProduct G H hb hc),
    G.formalCharacter_eq_sum_of_basis b Sigma.fst hb,
    H.formalCharacter_eq_sum_of_basis c Sigma.fst hc, Finset.sum_mul_sum,
    ← Finset.univ_product_univ, Finset.sum_product]
  simp

end TensorProduct

/-- **The graded dimension of a tensor product is the product of the graded dimensions**, for
finite-dimensional graded vector spaces. -/
theorem gradedDimension_tensorProduct {M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] [AddCommGroup N] [Module K N] [Module.Finite K N]
    (G : InternalGrading K M ℤ) (H : InternalGrading K N ℤ) :
    gradedDimension K (fun p ↦ (G.tensorProduct H).piece p)
        (G.tensorProduct H).hasFiniteLaurentSupport =
      gradedDimension K (fun p ↦ G.piece p) G.hasFiniteLaurentSupport *
        gradedDimension K (fun p ↦ H.piece p) H.hasFiniteLaurentSupport := by
  rw [gradedDimension_eq_formalCharacter, gradedDimension_eq_formalCharacter,
    gradedDimension_eq_formalCharacter, formalCharacter_tensorProduct]

section Dual

variable {M : Type*} [CommSemiring K] [Nontrivial K] [AddCommMonoid M] [Module K M]
  [Module.Finite K M] [Module.Projective K M] [AddGroup X]

/-- **The formal character of the graded dual** of a finite projective graded module with free
pieces is obtained by negating the degrees: the functionals of degree `μ` are supported on the
piece of degree `-μ`. -/
@[simp]
theorem formalCharacter_dual (G : InternalGrading K M X) [∀ μ, Module.Free K (G.piece μ)]
    (hD : {μ | G.dualPiece μ ≠ ⊥}.Finite) :
    (G.dual hD).formalCharacter = G.formalCharacter.mapDomain Neg.neg := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun μ ↦ ?_)
  obtain ⟨ν, rfl⟩ := neg_surjective μ
  have := G.moduleFinite_piece ν
  rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective neg_injective,
    formalCharacter_coeff, formalCharacter_coeff, dual_piece, (G.dualPieceEquiv _).finrank_eq,
    neg_neg, ← (Module.Free.chooseBasis K (G.piece ν)).toDualEquiv.finrank_eq]

end Dual

end TauCeti.InternalGrading
