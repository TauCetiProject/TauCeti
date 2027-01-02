/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.Data.Multiset.Sort

/-!
# PBW decomposition relative to a Lie subalgebra

An ordered monomial in a family indexed by an ordered sum `ιA ⊕ₗ ιB` is the product of an ordered
monomial in the first half of the family and one in the second half
(`TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_sort_toMultiset_sumLex`). So these products span
the enveloping algebra if the family spans the Lie algebra, over every commutative ring
(`TauCeti.UniversalEnvelopingAlgebra.span_range_pbwMonomial_mul_pbwMonomial_eq_top`). An ordered
basis of a complement of a Lie subalgebra, followed by an ordered basis of the subalgebra, gives a
PBW basis whose monomials factor in that order. If the complement is itself a Lie subalgebra,
multiplication identifies the tensor product of the two enveloping algebras with the enveloping
algebra of the ambient Lie algebra as modules. The subalgebras need not commute, so this is a linear
equivalence. This is the algebraic input to triangular decomposition and to induced highest weight
modules.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §17.4 and §20.3.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

open LieAlgebra Module

universe u v w₁ w₂

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

section SumLex

variable {ιA : Type w₁} {ιB : Type w₂} [LinearOrder ιA] [LinearOrder ιB]

/-- The ordered monomial of an exponent vector on an ordered sum `ιA ⊕ₗ ιB` is the ordered monomial
of its first half times that of its second half. -/
theorem pbwMonomial_sort_toMultiset_sumLex (e : ιA ⊕ₗ ιB → L) (α : ιA →₀ ℕ) (β : ιB →₀ ℕ) :
    pbwMonomial R L e
        ((Finsupp.sumLexFinsuppEquivProdFinsupp.symm (α, β)).toMultiset.sort (· ≤ ·)) =
      pbwMonomial R L (fun i ↦ e (Sum.inlₗ i)) (α.toMultiset.sort (· ≤ ·)) *
        pbwMonomial R L (fun j ↦ e (Sum.inrₗ j)) (β.toMultiset.sort (· ≤ ·)) := by
  -- The exponent vector of `(α, β)` is the sum of the two halves, pushed into `ιA ⊕ₗ ιB`.
  have hexp : (Finsupp.sumLexFinsuppEquivProdFinsupp.symm (α, β)).toMultiset =
      α.toMultiset.map Sum.inlₗ + β.toMultiset.map Sum.inrₗ := by
    simp only [Finsupp.sumLexFinsuppEquivProdFinsupp_symm_apply, Finsupp.toMultiset_add,
      Finsupp.toMultiset_map, Function.comp_def]
  -- Every index of `ιA` precedes every index of `ιB`, so the sorted list splits in two.
  have hle : ∀ a ∈ α.toMultiset.map Sum.inlₗ, ∀ b ∈ β.toMultiset.map (Sum.inrₗ (α := ιA)),
      a ≤ b := by
    simp only [Multiset.mem_map]
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
    exact Sum.Lex.inl_le_inr i j
  have hsort : (Finsupp.sumLexFinsuppEquivProdFinsupp.symm (α, β)).toMultiset.sort (· ≤ ·) =
      (α.toMultiset.sort (· ≤ ·)).map Sum.inlₗ ++ (β.toMultiset.sort (· ≤ ·)).map Sum.inrₗ := by
    rw [hexp, Multiset.sort_add _ hle,
      Multiset.map_sort Sum.inlₗ α.toMultiset (fun a b : ιA ↦ a ≤ b)
        (fun a b : ιA ⊕ₗ ιB ↦ a ≤ b) (fun _ _ _ _ ↦ Sum.Lex.inl_le_inl_iff.symm),
      Multiset.map_sort Sum.inrₗ β.toMultiset (fun a b : ιB ↦ a ≤ b)
        (fun a b : ιA ⊕ₗ ιB ↦ a ≤ b) (fun _ _ _ _ ↦ Sum.Lex.inr_le_inr_iff.symm)]
  -- The monomial of the concatenation is the product of the two monomials.
  rw [hsort, pbwMonomial_append]
  simp only [pbwMonomial_def, List.map_map, Function.comp_def]

/-- **Products of ordered monomials span the enveloping algebra**: if two families `a` and `b`
together span `L`, then the products of an ordered monomial in `a` and an ordered monomial in `b`
span `U(L)`. -/
theorem span_range_pbwMonomial_mul_pbwMonomial_eq_top {a : ιA → L} {b : ιB → L}
    (h : Submodule.span R (Set.range a) ⊔ Submodule.span R (Set.range b) = ⊤) :
    Submodule.span R (Set.range fun p : (ιA →₀ ℕ) × (ιB →₀ ℕ) ↦
      pbwMonomial R L a (p.1.toMultiset.sort (· ≤ ·)) *
        pbwMonomial R L b (p.2.toMultiset.sort (· ≤ ·))) = ⊤ := by
  let e : ιA ⊕ₗ ιB → L := fun x ↦ Sum.elim a b (ofLex x)
  have he : Submodule.span R (Set.range e) = ⊤ := by
    rw [← h, ← Submodule.span_union, ← Set.Sum.elim_range]
    exact congrArg _ (ofLex.surjective.range_comp (Sum.elim a b))
  rw [eq_top_iff, ← span_iUnion_orderedPBWMonomials_eq_top R L e he]
  refine Submodule.span_mono (Set.iUnion_subset fun k x hx ↦ ?_)
  obtain ⟨word, hword, -, rfl⟩ := (mem_orderedPBWMonomials_iff R L e).1 hx
  obtain ⟨p, hp⟩ := Finsupp.sumLexFinsuppEquivProdFinsupp.symm.surjective
    (Multiset.toFinsupp (word : Multiset (ιA ⊕ₗ ιB)))
  refine ⟨p, ?_⟩
  have hsort : word = (Finsupp.sumLexFinsuppEquivProdFinsupp.symm p).toMultiset.sort (· ≤ ·) := by
    rw [hp, Multiset.toFinsupp_toMultiset, Multiset.coe_sort, List.mergeSort_eq_self _ hword]
  rw [hsort, pbwMonomial_sort_toMultiset_sumLex]
  simp [e]

end SumLex

section Adapted

variable (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
  {ιA : Type w₁} {ιB : Type w₂} (bA : Basis ιA R A) (bB : Basis ιB R B)

/-- The basis of `L` listing the basis `bA` of the complement before the basis `bB` of `B`. -/
private noncomputable def adaptedBasis : Basis (ιA ⊕ₗ ιB) R L :=
  ((bA.prod bB).map (Submodule.prodEquivOfIsCompl A (B : Submodule R L) hA)).reindex toLex

private theorem adaptedBasis_inl (i : ιA) :
    adaptedBasis B hA bA bB (Sum.inlₗ i) = (bA i : L) := by
  simp only [adaptedBasis, Basis.coe_reindex, toLex_symm_eq, Function.comp_apply, ofLex_toLex,
    Basis.map_apply, Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl]
  rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]

private theorem adaptedBasis_inr (j : ιB) :
    adaptedBasis B hA bA bB (Sum.inrₗ j) = (bB j : L) := by
  simp only [adaptedBasis, Basis.coe_reindex, toLex_symm_eq, Function.comp_apply, ofLex_toLex,
    Basis.map_apply, Basis.prod_apply, LinearMap.coe_inr, Sum.elim_inr]
  rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]

end Adapted

end TauCeti.UniversalEnvelopingAlgebra

namespace LieSubalgebra

open LieAlgebra Module TauCeti TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w₁ w₂

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "U" => UniversalEnvelopingAlgebra R L

section Adapted

variable (B : LieSubalgebra R L) {A : Submodule R L} (hA : IsCompl A (B : Submodule R L))
  {ιA : Type w₁} {ιB : Type w₂} (bA : Basis ιA R A) (bB : Basis ιB R B)
  [LinearOrder ιA] [LinearOrder ιB]

/-- The PBW basis indexed separately by the exponents on a complement and on the subalgebra.
Its values are the products described by `relativePBWBasis_apply`. -/
noncomputable def relativePBWBasis :
    Basis ((ιA →₀ ℕ) × (ιB →₀ ℕ)) R U :=
  (adaptedBasis B hA bA bB).pbwBasis.reindex Finsupp.sumLexFinsuppEquivProdFinsupp

/-- A relative PBW basis vector is an ordered complement monomial times a subalgebra monomial. -/
theorem relativePBWBasis_apply
    (α : ιA →₀ ℕ) (β : ιB →₀ ℕ) :
    relativePBWBasis B hA bA bB (α, β) =
      pbwMonomial R L (fun i ↦ (bA i : L)) (α.toMultiset.sort (· ≤ ·)) *
        UniversalEnvelopingAlgebra.map R B.incl (bB.pbwBasis β) := by
  rw [relativePBWBasis, Basis.reindex_apply, Basis.pbwBasis_apply, Basis.pbwBasis_apply,
    map_pbwMonomial, pbwMonomial_sort_toMultiset_sumLex]
  simp only [adaptedBasis_inl, adaptedBasis_inr, LieSubalgebra.coe_incl]

/-- **The relative PBW basis is adapted to the PBW filtration.** An element has filtration degree
at most `k` exactly when its relative PBW coordinates are supported on pairs of exponent vectors
of total degree at most `k`. -/
theorem mem_pbwFiltration_iff_relativePBWBasis_repr {k : ℕ} {a : U} :
    a ∈ pbwFiltration R L k ↔
      ∀ p ∈ ((relativePBWBasis B hA bA bB).repr a).support, p.1.degree + p.2.degree ≤ k := by
  rw [(adaptedBasis B hA bA bB).mem_pbwFiltration_iff_pbwBasis_repr,
    ← Finsupp.sumLexFinsuppEquivProdFinsupp.symm.forall_congr_right]
  simp [relativePBWBasis]

end Adapted

section Subalgebras

variable (A B : LieSubalgebra R L)

/-- Multiply the images of two enveloping algebras inside the ambient enveloping algebra. -/
noncomputable def mulMap :
    UniversalEnvelopingAlgebra R A ⊗[R] UniversalEnvelopingAlgebra R B →ₗ[R] U :=
  (TensorProduct.lift (LinearMap.mul R U)).comp
    (TensorProduct.map (UniversalEnvelopingAlgebra.map R A.incl).toLinearMap
      (UniversalEnvelopingAlgebra.map R B.incl).toLinearMap)

/-- On pure tensors the multiplication map is multiplication in the ambient algebra. -/
@[simp]
theorem mulMap_tmul (a : UniversalEnvelopingAlgebra R A)
    (b : UniversalEnvelopingAlgebra R B) :
    mulMap A B (a ⊗ₜ b) =
      UniversalEnvelopingAlgebra.map R A.incl a * UniversalEnvelopingAlgebra.map R B.incl b := by
  simp [mulMap]

private theorem mulMap_bijective_of_basis
    (h : IsCompl (A : Submodule R L) (B : Submodule R L))
    {ιA : Type w₁} {ιB : Type w₂} [LinearOrder ιA] [LinearOrder ιB]
    (bA : Basis ιA R A) (bB : Basis ιB R B) : Function.Bijective (mulMap A B) := by
  let e := (bA.pbwBasis.tensorProduct bB.pbwBasis).equiv
    (relativePBWBasis B h bA bB) (Equiv.refl _)
  have he : e.toLinearMap = mulMap A B := by
    apply (bA.pbwBasis.tensorProduct bB.pbwBasis).ext
    rintro ⟨α, β⟩
    dsimp only [e]
    rw [LinearEquiv.coe_toLinearMap, Basis.equiv_apply, Equiv.refl_apply]
    simp only [relativePBWBasis_apply, Basis.tensorProduct_apply, mulMap_tmul,
      Basis.pbwBasis_apply, map_pbwMonomial, LieSubalgebra.coe_incl]
  exact he ▸ e.bijective

/-- Multiplication is bijective when two free Lie subalgebras complement each other as modules.
There are no characteristic or finite-dimensionality assumptions. -/
theorem mulMap_bijective (h : IsCompl (A : Submodule R L) (B : Submodule R L))
    [Module.Free R A] [Module.Free R B] : Function.Bijective (mulMap A B) := by
  let _ : LinearOrder (Module.Free.ChooseBasisIndex R A) := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder (Module.Free.ChooseBasisIndex R B) := IsWellOrder.linearOrder WellOrderingRel
  exact mulMap_bijective_of_basis A B h (Module.Free.chooseBasis R A) (Module.Free.chooseBasis R B)

/-- The relative PBW decomposition: multiplication identifies the tensor product of the enveloping
algebras of complementary free Lie subalgebras with the ambient enveloping algebra. -/
noncomputable def mulEquiv (h : IsCompl (A : Submodule R L) (B : Submodule R L))
    [Module.Free R A] [Module.Free R B] :
    UniversalEnvelopingAlgebra R A ⊗[R] UniversalEnvelopingAlgebra R B ≃ₗ[R] U :=
  LinearEquiv.ofBijective (mulMap A B) (mulMap_bijective A B h)

/-- The relative PBW equivalence is normalized by multiplication of the two factors. -/
@[simp]
theorem mulEquiv_tmul (h : IsCompl (A : Submodule R L) (B : Submodule R L))
    [Module.Free R A] [Module.Free R B] (a : UniversalEnvelopingAlgebra R A)
    (b : UniversalEnvelopingAlgebra R B) :
    mulEquiv A B h (a ⊗ₜ b) =
      UniversalEnvelopingAlgebra.map R A.incl a * UniversalEnvelopingAlgebra.map R B.incl b :=
  mulMap_tmul A B a b

/-- The inverse relative PBW equivalence recovers the tensor factors of a product. -/
@[simp]
theorem mulEquiv_symm_mul (h : IsCompl (A : Submodule R L) (B : Submodule R L))
    [Module.Free R A] [Module.Free R B] (a : UniversalEnvelopingAlgebra R A)
    (b : UniversalEnvelopingAlgebra R B) :
    (mulEquiv A B h).symm
        (UniversalEnvelopingAlgebra.map R A.incl a * UniversalEnvelopingAlgebra.map R B.incl b) =
      a ⊗ₜ b := by
  rw [← mulEquiv_tmul A B h, LinearEquiv.symm_apply_apply]

/-- Linear maps out of the ambient enveloping algebra are determined by their values on products of
elements of the two factors of the relative PBW decomposition, for free Lie subalgebras `A` and `B`
which complement each other as modules. -/
theorem linearMap_ext_mul (h : IsCompl (A : Submodule R L) (B : Submodule R L))
    [Module.Free R A] [Module.Free R B] {P : Type*} [AddCommMonoid P] [Module R P] {f g : U →ₗ[R] P}
    (hfg : ∀ (a : UniversalEnvelopingAlgebra R A) (b : UniversalEnvelopingAlgebra R B),
      f (UniversalEnvelopingAlgebra.map R A.incl a * UniversalEnvelopingAlgebra.map R B.incl b) =
        g (UniversalEnvelopingAlgebra.map R A.incl a * UniversalEnvelopingAlgebra.map R B.incl b)) :
    f = g := by
  have key : f ∘ₗ (mulEquiv A B h).toLinearMap = g ∘ₗ (mulEquiv A B h).toLinearMap :=
    TensorProduct.ext' fun a b ↦ by simpa using hfg a b
  exact (LinearMap.cancel_right (mulEquiv A B h).surjective).mp key

/-- The relative PBW decomposition in terms of Mathlib's `IsTensorProduct`: when two free Lie
subalgebras complement each other as modules, the ambient enveloping algebra is the tensor product
of their enveloping algebras through multiplication. -/
theorem isTensorProduct_mul (h : IsCompl (A : Submodule R L) (B : Submodule R L))
    [Module.Free R A] [Module.Free R B] :
    IsTensorProduct ((LinearMap.mul R U).compl₁₂
      (UniversalEnvelopingAlgebra.map R A.incl).toLinearMap
      (UniversalEnvelopingAlgebra.map R B.incl).toLinearMap) :=
  .of_equiv (mulEquiv A B h) fun a b ↦ by simp

end Subalgebras

end LieSubalgebra
