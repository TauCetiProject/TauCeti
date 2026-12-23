/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FillingFamily
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace.FullColumns

/-!
# Bideterminant basis families at several places

Let `Φ` be a finite set of places and, for each place `τ`, let `I τ` be a bideterminant basis
family of fillings of the Young diagram `μ τ` (`TauCeti.DualWeylModule.IsBideterminantBasis`): its
bideterminants are a `ℤ`-basis of the one-place dual Weyl lattice, for instance the semistandard
tableaux. This file shows that the products over the places of the bideterminants of these families
form a basis of the multi-place dual Weyl module `TauCeti.multiDualWeylModule` over every
commutative ring, and that nothing about this basis depends on the families chosen.

* Over every commutative ring `R`, the products `∏ τ, b_{I τ (x τ)}`, for `x : ∀ τ, ι τ`, form an
  `R`-basis of the multi-place dual Weyl module
  (`TauCeti.DualWeylModule.multiBideterminantBasis`). For the semistandard tableaux at every place
  it is the multi-place standard basis `TauCeti.DualWeylModule.multiStandardBasis`.
* Two choices of families at every place differ by the Kronecker product of the one-place
  transition matrices, an integer matrix with an integer inverse, which expresses one product
  family in the other over every commutative ring
  (`TauCeti.DualWeylModule.exists_int_matrix_prod_rename_bideterminant`).
* Multiplied by powers of the full-row minors, the basis is a basis of the multi-place dual Weyl
  module with as many further full columns at each place
  (`TauCeti.DualWeylModule.multiFullColumnsBideterminantBasis`).
* The content generating function of the product family is the product over the places of the
  Schur polynomials (`TauCeti.DualWeylModule.sum_prod_prod_pow_fillingWeight`).

The basis is obtained from the multi-place standard basis: the transition matrices show that the
product family spans, and a spanning family of a free module over a commutative ring with as many
members as the rank is a basis (`linearIndependent_of_top_le_span_of_card_eq_finrank`).

## Main definitions

* `TauCeti.DualWeylModule.multiBideterminantBasis`: the basis of products of bideterminants of
  bideterminant basis families.
* `TauCeti.DualWeylModule.multiFullColumnsBideterminantBasis`: the same basis with full columns
  prepended at every place.

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129–165.
-/

public section

universe u

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ} {μ : Φ → YoungDiagram}
  {hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ}

/-- Expanding each factor of a product over the places with an integer matrix expands the product
with the Kronecker product of the matrices. -/
private theorem prod_rename_sum_zsmul {R : Type*} [CommRing R] {ι ι' : Φ → Type*}
    [∀ τ, Fintype (ι τ)] (A : ∀ τ, Matrix (ι τ) (ι' τ) ℤ)
    (f : ∀ τ, ι τ → MvPolynomial (Fin (N τ) × Fin (n τ)) R) (x' : ∀ τ, ι' τ) :
    ∏ τ : Φ, rename (Sigma.mk τ) (∑ x, A τ x (x' τ) • f τ x) =
      ∑ x : ∀ τ, ι τ, kroneckerPi A x x' • ∏ τ : Φ, rename (Sigma.mk τ) (f τ (x τ)) := by
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast, Fintype.prod_sum,
    Finset.prod_mul_distrib, kroneckerPi_apply, Int.cast_prod]

variable {ι ι' : Φ → Type*}
  {I : ∀ τ, ι τ → ∀ i j : ℕ, (i, j) ∈ μ τ → Fin (N τ)}
  {I' : ∀ τ, ι' τ → ∀ i j : ℕ, (i, j) ∈ μ τ → Fin (N τ)}

/-- **Two choices of bideterminant basis families differ by a unimodular integer matrix.** If at
every place `τ` both `I τ` and `I' τ` are bideterminant basis families, there are integer matrices
`A` and `B`, inverse to each other, such that over every commutative ring `R` the product of the
bideterminants of `I' τ (x' τ)` is `∑ x, A x x' •` the product of the bideterminants of
`I τ (x τ)`, and conversely with `B`. The matrices are the Kronecker products of the one-place
transition matrices. -/
theorem exists_int_matrix_prod_rename_bideterminant [∀ τ, Fintype (ι τ)] [∀ τ, DecidableEq (ι τ)]
    [∀ τ, Fintype (ι' τ)] [∀ τ, DecidableEq (ι' τ)] (h : ∀ τ, IsBideterminantBasis (hμ τ) (I τ))
    (h' : ∀ τ, IsBideterminantBasis (hμ τ) (I' τ)) :
    ∃ (A : Matrix (∀ τ, ι τ) (∀ τ, ι' τ) ℤ) (B : Matrix (∀ τ, ι' τ) (∀ τ, ι τ) ℤ),
      A * B = 1 ∧ B * A = 1 ∧
      (∀ (R : Type u) [CommRing R] (x' : ∀ τ, ι' τ),
        ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (I' τ (x' τ))) =
          ∑ x, A x x' • ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (I τ (x τ)))) ∧
      ∀ (R : Type u) [CommRing R] (x : ∀ τ, ι τ),
        ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (I τ (x τ))) =
          ∑ x', B x' x •
            ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (I' τ (x' τ))) := by
  classical
  choose A B hAB hBA hA hB using fun τ ↦ (h τ).exists_int_matrix (h' τ)
  refine ⟨kroneckerPi A, kroneckerPi B, ?_, ?_, fun R _ x' ↦ ?_, fun R _ x ↦ ?_⟩
  · rw [← kroneckerPi_mul, show (fun τ ↦ A τ * B τ) = fun τ ↦ 1 from funext hAB, kroneckerPi_one]
  · rw [← kroneckerPi_mul, show (fun τ ↦ B τ * A τ) = fun τ ↦ 1 from funext hBA, kroneckerPi_one]
  · rw [← prod_rename_sum_zsmul A (fun τ y ↦ bideterminant R (μ τ) (hμ τ) (I τ y)) x']
    exact Finset.prod_congr rfl fun τ _ ↦ congrArg _ (hA τ R (x' τ))
  · rw [← prod_rename_sum_zsmul B (fun τ y ↦ bideterminant R (μ τ) (hμ τ) (I' τ y)) x]
    exact Finset.prod_congr rfl fun τ _ ↦ congrArg _ (hB τ R (x τ))

/-- The product over the places of the bideterminants of bideterminant basis families, as an
element of the multi-place dual Weyl module. -/
private noncomputable def prodVector (R : Type*) [CommRing R] (x : ∀ τ, ι τ) :
    multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s) :=
  ⟨∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (I τ (x τ))),
    prod_rename_bideterminant_mem_multiDualWeylModule μ hμ fun τ ↦ I τ (x τ)⟩

/-- The products of bideterminants of bideterminant basis families span the multi-place dual Weyl
module. -/
private theorem top_le_span_prodVector (h : ∀ τ, IsBideterminantBasis (hμ τ) (I τ))
    (R : Type*) [CommRing R] :
    ⊤ ≤ Submodule.span R (Set.range (prodVector (hμ := hμ) (I := I) R)) := by
  classical
  have _ (τ : Φ) : Fintype (ι τ) := Fintype.ofEquiv _ (h τ).nonempty_equivBoundedSSYT.some.symm
  obtain ⟨-, B, -, -, -, hB⟩ := exists_int_matrix_prod_rename_bideterminant
    (fun τ ↦ isBideterminantBasis_ssytFilling (N τ) (hμ τ)) h
  rw [← (multiStandardBasis R N hμ).span_eq, Submodule.span_le]
  rintro _ ⟨T, rfl⟩
  have hT : multiStandardBasis R N hμ T = ∑ x, B x T • prodVector (hμ := hμ) (I := I) R x :=
    Subtype.ext <| by
      rw [coe_multiStandardBasis, hB R T]
      simp only [Submodule.coe_sum, AddSubgroupClass.coe_zsmul, prodVector]
  rw [SetLike.mem_coe, hT]
  exact Submodule.sum_mem _ fun x _ ↦
    Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- The products of bideterminants of bideterminant basis families are linearly independent in the
multi-place dual Weyl module. -/
private theorem linearIndependent_prodVector (h : ∀ τ, IsBideterminantBasis (hμ τ) (I τ))
    (R : Type*) [CommRing R] :
    LinearIndependent R (prodVector (hμ := hμ) (I := I) R) := by
  nontriviality R
  have _ (τ : Φ) : Fintype (ι τ) := Fintype.ofEquiv _ (h τ).nonempty_equivBoundedSSYT.some.symm
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (top_le_span_prodVector h R) ?_
  rw [Module.finrank_eq_card_basis (multiStandardBasis R N hμ), Fintype.card_pi, Fintype.card_pi]
  exact Finset.prod_congr rfl fun τ _ ↦ (h τ).card_eq

/-- **Bideterminant basis families give a basis at several places.** If at every place `τ` the
family `I τ` is a bideterminant basis family, then over every commutative ring `R` the products
`∏ τ, b_{I τ (x τ)}` of their bideterminants, for `x : ∀ τ, ι τ`, form an `R`-basis of the
multi-place dual Weyl module `∇_R(μ)`. -/
noncomputable def multiBideterminantBasis (h : ∀ τ, IsBideterminantBasis (hμ τ) (I τ))
    (R : Type*) [CommRing R] :
    Module.Basis (∀ τ, ι τ) R (multiDualWeylModule (n := n) R N (fun τ s ↦ (μ τ).rowLen s)) :=
  Module.Basis.mk (linearIndependent_prodVector h R) (top_le_span_prodVector h R)

/-- The basis vector of `TauCeti.DualWeylModule.multiBideterminantBasis` at `x` is the product
over the places of the bideterminants of `I τ (x τ)`. -/
@[simp]
theorem coe_multiBideterminantBasis (h : ∀ τ, IsBideterminantBasis (hμ τ) (I τ))
    (R : Type*) [CommRing R] (x : ∀ τ, ι τ) :
    (multiBideterminantBasis h R x : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R) =
      ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (I τ (x τ))) := by
  rw [multiBideterminantBasis, Module.Basis.mk_apply, prodVector]

omit [DecidableEq Φ] in
/-- Over every commutative ring, the products of bideterminants of bideterminant basis families
are linearly independent. -/
theorem linearIndependent_prod_rename_bideterminant (h : ∀ τ, IsBideterminantBasis (hμ τ) (I τ))
    (R : Type*) [CommRing R] :
    LinearIndependent R fun x : ∀ τ, ι τ ↦
      ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (I τ (x τ))) := by
  classical
  simpa only [Function.comp_def, Submodule.coe_subtype, coe_multiBideterminantBasis] using
    (multiBideterminantBasis h R).linearIndependent.map' _
      (multiDualWeylModule (n := n) R N fun τ s ↦ (μ τ).rowLen s).ker_subtype

/-- Over every commutative ring, the products of bideterminants of bideterminant basis families
span the multi-place dual Weyl module. -/
theorem span_prod_rename_bideterminant_eq (h : ∀ τ, IsBideterminantBasis (hμ τ) (I τ))
    (R : Type*) [CommRing R] :
    Submodule.span R (Set.range fun x : ∀ τ, ι τ ↦
      ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (I τ (x τ)))) =
        multiDualWeylModule (n := n) R N fun τ s ↦ (μ τ).rowLen s := by
  classical
  have := congrArg (Submodule.map
    (multiDualWeylModule (n := n) R N fun τ s ↦ (μ τ).rowLen s).subtype)
      (multiBideterminantBasis h R).span_eq
  simpa only [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype,
    Function.comp_def, Submodule.coe_subtype, coe_multiBideterminantBasis] using this

/-- For the semistandard tableaux at every place, the basis of
`TauCeti.DualWeylModule.multiBideterminantBasis` is the multi-place standard basis. -/
@[simp]
theorem multiBideterminantBasis_ssytFilling (R : Type*) [CommRing R] :
    multiBideterminantBasis (I := fun τ (T : BoundedSSYT (N τ) (μ τ)) ↦ ssytFilling T)
      (fun τ ↦ isBideterminantBasis_ssytFilling (N τ) (hμ τ)) R = multiStandardBasis R N hμ := by
  ext T : 1
  apply Subtype.ext
  rw [coe_multiBideterminantBasis, coe_multiStandardBasis]

/-- Changing coefficients sends the basis of bideterminant basis families over `R` to the one over
`S`. -/
@[simp]
theorem multiBaseChangeMap_multiBideterminantBasis
    (h : ∀ τ, IsBideterminantBasis (hμ τ) (I τ)) (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (x : ∀ τ, ι τ) :
    multiBaseChangeMap R S N (fun τ s ↦ (μ τ).rowLen s) (multiBideterminantBasis h R x) =
      multiBideterminantBasis h S x := by
  apply Subtype.ext
  simp only [coe_multiBaseChangeMap_apply, coe_multiBideterminantBasis, map_prod, map_rename,
    map_bideterminant]

/-- **The character of bideterminant basis families at several places.** The content generating
function of the products of bideterminant basis families is the product over the places of the
Schur polynomials of `μ τ` in `N τ` variables. -/
theorem sum_prod_prod_pow_fillingWeight [∀ τ, Fintype (ι τ)]
    (h : ∀ τ, IsBideterminantBasis (hμ τ) (I τ))
    {R : Type*} [CommSemiring R] (u : ∀ τ, Fin (N τ) → R) :
    ∑ x : ∀ τ, ι τ, ∏ τ : Φ, ∏ a, u τ a ^ fillingWeight (I τ (x τ)) a =
      ∏ τ : Φ, eval (u τ) (diagramSchurPoly (N τ) R (μ τ)) := by
  refine (Fintype.prod_sum fun τ (y : ι τ) ↦ ∏ a, u τ a ^ fillingWeight (I τ y) a).symm.trans ?_
  exact Finset.prod_congr rfl fun τ _ ↦ (h τ).sum_prod_pow_fillingWeight (u τ)

section FullColumns

variable {d : Φ → ℕ} {ν : Φ → YoungDiagram}

/-- **Bideterminant basis families with full columns.** Let `ν τ` be `μ τ` with `d τ` columns of
height `N τ` prepended, and `Δ_τ` the minor of the `N τ × n τ` matrix of variables on all rows and
the first `N τ` columns. If at every place `I τ` is a bideterminant basis family for `μ τ`, then
over every commutative ring `R` the products `∏ τ, Δ_τ ^ d τ * b_{I τ (x τ)}` form an `R`-basis of
the multi-place dual Weyl module of `ν`. -/
noncomputable def multiFullColumnsBideterminantBasis (R : Type*) [CommRing R]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (hd : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ) (hN : ∀ τ, N τ ≤ n τ)
    (h : ∀ τ, IsBideterminantBasis ((hμ τ).trans (hN τ)) (I τ)) :
    Module.Basis (∀ τ, ι τ) R
      (multiDualWeylModule R N (fun τ (s : Fin (n τ)) ↦ (ν τ).rowLen s)) :=
  (multiBideterminantBasis h R).map (multiFullColumnsEquiv R hμ hν hd hN)

/-- A basis vector of `TauCeti.DualWeylModule.multiFullColumnsBideterminantBasis` is the product of
the full-row minor powers and of the bideterminants of the families. -/
@[simp]
theorem coe_multiFullColumnsBideterminantBasis (R : Type*) [CommRing R]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (hd : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ) (hN : ∀ τ, N τ ≤ n τ)
    (h : ∀ τ, IsBideterminantBasis ((hμ τ).trans (hN τ)) (I τ)) (x : ∀ τ, ι τ) :
    (multiFullColumnsBideterminantBasis R hμ hν hd hN h x :
        MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R) =
      ∏ τ : Φ, rename (Sigma.mk τ)
        (mvPolynomialMinor R id (Fin.castLE (hN τ)) ^ d τ *
          bideterminant R (μ τ) ((hμ τ).trans (hN τ)) (I τ (x τ))) := by
  rw [multiFullColumnsBideterminantBasis, Module.Basis.map_apply, coe_multiFullColumnsEquiv_apply,
    coe_multiBideterminantBasis]
  simp only [map_mul, map_pow, Finset.prod_mul_distrib]

end FullColumns

end TauCeti.DualWeylModule
