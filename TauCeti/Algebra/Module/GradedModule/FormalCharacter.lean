/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.Algebra.Module.GradedModule.Prod
public import TauCeti.Algebra.Module.GradedModule.Quotient

import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# Formal characters of finitely generated graded modules

Let `G` be an internal grading, indexed by a type `X`, of a finitely generated module `M` over a
ring `K`. Only finitely many pieces `M_μ = G.piece μ` are nonzero, and the **formal character** of
the grading is the element

`ch M = ∑_μ (Module.finrank K M_μ) · [μ]`

of `ℤ[X]`. Here `Module.finrank` is `0` for a module of infinite rank; the pieces are finitely
generated, so this happens only when `K` fails the strong rank condition.

The character is additive
* on short exact sequences, and for a homogeneous submodule and its quotient, when `K` satisfies the
  strong rank condition and the rank-nullity theorem (`HasRankNullity`), as a division ring does;
* on products, when `K` satisfies the strong rank condition and the pieces are free.

The maps in a short exact sequence may be linear over a ring `S` acting compatibly with `K`, and
the sub and quotient may be taken by a homogeneous `S`-submodule. The case in view is a type-1
module over the specialized integral form `S = U_k` of a quantized enveloping algebra, graded by
the weight lattice `X`, whose character is treated in
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Character`.

Finite generation of `M` is the natural hypothesis: over a field, `M` is finite-dimensional exactly
when all `M_μ` are finite-dimensional and almost all of them vanish, which is what an element of
`ℤ[X]` with these coefficients records.

For `X = ℤ × ℤ`, `TauCeti.InternalGrading.poincareSeries` records the same dimensions in the
semiring `ℕ[ℤ × ℤ]`.

## Main definitions

* `TauCeti.InternalGrading.formalCharacter`: the formal character
  `∑_μ (Module.finrank K M_μ) · [μ] ∈ ℤ[X]`.

## Main results

* `TauCeti.InternalGrading.formalCharacter_coeff`: the coefficients are the values of
  `Module.finrank` on the pieces.
* `TauCeti.InternalGrading.sum_formalCharacter_coeff_eq_finrank`: when the pieces are free, the
  coefficients add up to `Module.finrank K M`.
* `TauCeti.InternalGrading.formalCharacter_eq_sum_of_basis`: the character is the sum of the
  degrees of a homogeneous basis.
* `LinearEquiv.formalCharacter_congr`: graded isomorphisms preserve the character.
* `TauCeti.InternalGrading.formalCharacter_eq_add_of_exact`: additivity on short exact sequences,
  under rank-nullity.
* `TauCeti.InternalGrading.formalCharacter_submodule_add_quotient`: additivity for a homogeneous
  submodule and its quotient, under rank-nullity.
* `TauCeti.InternalGrading.formalCharacter_prod`: additivity for a product of modules with free
  pieces.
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
theorem _root_.LinearEquiv.formalCharacter_congr [AddMonoid X] {N : Type*} [AddCommMonoid N]
    [Module K N] [Module.Finite K N] {G : InternalGrading K M X} {H : InternalGrading K N X} (e : M ≃ₗ[K] N)
    (he : LinearMap.IsHomogeneous e.toLinearMap G.piece H.piece 0) :
    G.formalCharacter = H.formalCharacter :=
  AddMonoidAlgebra.ext (Finsupp.ext fun μ ↦ by
    rw [formalCharacter_coeff, formalCharacter_coeff, (he.pieceEquiv μ).finrank_eq])

/-- **The formal character as a sum over a homogeneous basis.** Each basis vector contributes its
degree. -/
theorem formalCharacter_eq_sum_of_basis [StrongRankCondition K] {α : Type*} [Fintype α]
    (G : InternalGrading K M X) (b : Module.Basis α K M) (d : α → X)
    (hb : ∀ a, b a ∈ G.piece (d a)) :
    G.formalCharacter = ∑ a, AddMonoidAlgebra.single (d a) 1 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun μ ↦ ?_)
  rw [formalCharacter_coeff, G.finrank_piece_eq_card_basis b d hb, AddMonoidAlgebra.coeff_sum,
    _root_.sum_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Finsupp.single_apply, eq_comm]

end Defs

section Free

variable {M : Type*} [Ring K] [StrongRankCondition K] [AddCommGroup M] [Module K M]
  [Module.Finite K M]

/-- **The coefficients of the formal character add up to the rank of the module**, when the pieces
are free, as they are over a division ring. -/
theorem sum_formalCharacter_coeff_eq_finrank (G : InternalGrading K M X)
    [∀ μ, Module.Free K (G.piece μ)] :
    (G.formalCharacter.coeff.sum fun _ n ↦ n) = (finrank K M : ℤ) := by
  have := G.moduleFinite_piece
  rw [← finsum_finrank_eq_finrank_of_isInternal G.isInternal G.finite_piece_ne_bot,
    finsum_eq_sum_of_support_subset (s := G.formalCharacter.coeff.support) _ fun μ hμ ↦ by
      simpa using hμ]
  simp [Finsupp.sum]

end Free

section Exact

variable [AddMonoid X] [Ring K] [StrongRankCondition K] {M P : Type*} {N : Type v}
  [HasRankNullity.{v} K]
  [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup N] [Module K N] [Module.Finite K N]
  [AddCommGroup P] [Module K P] [Module.Finite K P]

omit [StrongRankCondition K] [HasRankNullity.{v} K] [Module.Finite K M] [Module.Finite K N] in
/-- A map homogeneous of degree zero carries the piece of degree `μ` onto the part of its image of
degree `μ`. The degrees form an arbitrary additive monoid, whereas
`LinearMap.IsHomogeneous.map_piece_eq_inf_range`, for maps of any degree, needs cancellation. -/
private theorem map_piece_eq_inf_range_of_degree_zero {G : InternalGrading K M X}
    {H : InternalGrading K N X} {f : M →ₗ[K] N}
    (hf : LinearMap.IsHomogeneous f G.piece H.piece 0) (μ : X) :
    (G.piece μ).map f = H.piece μ ⊓ LinearMap.range f := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨by simpa using hf.map_mem hx, LinearMap.mem_range_self f x⟩
  · rintro _ ⟨hy, x, rfl⟩
    refine ⟨DirectSum.decompose G.piece x μ, SetLike.coe_mem _, ?_⟩
    rw [← hf.coe_restrict_apply, hf.restrict_decompose, DirectSum.decompose_of_mem_same _ hy]

/-- **The formal character is additive on short exact sequences.** Let `K` satisfy the strong rank
condition and the rank-nullity theorem, as a division ring does. For a short exact sequence
`0 → M → N → P → 0` of maps homogeneous of degree zero, `ch N = ch M + ch P`. The maps may be linear
over any semiring `S` such that `S`-linear maps are `K`-linear. -/
theorem formalCharacter_eq_add_of_exact {S : Type*} [Semiring S] [Module S M] [Module S N]
    [Module S P] [LinearMap.CompatibleSMul M N K S] [LinearMap.CompatibleSMul N P K S]
    {G : InternalGrading K M X} {H : InternalGrading K N X}
    {L : InternalGrading K P X} {f : M →ₗ[S] N} {g : N →ₗ[S] P}
    (hf : LinearMap.IsHomogeneous f G.piece H.piece 0)
    (hg : LinearMap.IsHomogeneous g H.piece L.piece 0) (hinj : Function.Injective f)
    (hex : Function.Exact f g) (hsurj : Function.Surjective g) :
    H.formalCharacter = G.formalCharacter + L.formalCharacter := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun μ ↦ ?_)
  have := H.moduleFinite_piece μ
  have hfK := hf.restrictScalars K
  have hgK := hg.restrictScalars K
  have hexK : Function.Exact (f.restrictScalars K) (g.restrictScalars K) := by
    simpa only [LinearMap.coe_restrictScalars] using hex
  -- `g` maps `N_μ` onto `P_μ`, and the kernel of `g` on `N_μ` is the image of `M_μ`.
  have himg : (H.piece μ).map (g.restrictScalars K) = L.piece μ := by
    have htop : LinearMap.range (g.restrictScalars K) = ⊤ := LinearMap.range_eq_top.2 hsurj
    rw [map_piece_eq_inf_range_of_degree_zero hgK, htop, inf_top_eq]
  have hker : H.piece μ ⊓ LinearMap.ker (g.restrictScalars K) =
      (G.piece μ).map (f.restrictScalars K) := by
    rw [map_piece_eq_inf_range_of_degree_zero hfK, hexK.linearMap_ker_eq]
  have hrank := (g.restrictScalars K).finrank_map_add_finrank_inf_ker (H.piece μ)
  rw [himg, hker, ← (Submodule.equivMapOfInjective (f.restrictScalars K) hinj _).finrank_eq]
    at hrank
  rw [AddMonoidAlgebra.coeff_add, _root_.add_apply]
  simp only [formalCharacter_coeff]
  omega

/-- The formal character of a graded module is the sum of those of a homogeneous `S`-submodule and
of the quotient by it, when `K` satisfies the strong rank condition and the rank-nullity theorem. -/
theorem formalCharacter_submodule_add_quotient {S : Type*} [Ring S] [SMul K S] [Module S N]
    [IsScalarTower K S N] (H : InternalGrading K N X) (U : Submodule S N)
    (hU : SetLike.IsHomogeneous H.piece U) [Module.Finite K U] :
    (H.submodule U hU).formalCharacter + (H.quotient U hU).formalCharacter =
      H.formalCharacter :=
  (formalCharacter_eq_add_of_exact (H.isHomogeneous_subtype U hU) (H.isHomogeneous_mkQ U hU)
    U.injective_subtype (LinearMap.exact_subtype_mkQ U) U.mkQ_surjective).symm

end Exact

section Prod

variable {M N : Type*} [Semiring K] [StrongRankCondition K] [AddCommMonoid M] [Module K M]
  [Module.Finite K M] [AddCommMonoid N] [Module K N] [Module.Finite K N]

/-- **The formal character is additive on products** of graded modules with free pieces. -/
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

end TauCeti.InternalGrading
