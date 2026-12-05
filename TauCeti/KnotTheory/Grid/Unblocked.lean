/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Algebra.MvPolynomial.Rename
public import TauCeti.KnotTheory.Grid.Chain.Relabeling
public import TauCeti.KnotTheory.Grid.Grading.MarkingCount
public import TauCeti.RingTheory.MvPolynomial.ConstantCoeffReduction
import TauCeti.KnotTheory.Grid.CyclicInterval.Rotate
import TauCeti.KnotTheory.Grid.Rectangle.Count
import TauCeti.KnotTheory.Grid.Rectangle.Swap
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# The unblocked grid complex `GC⁻`

The fully blocked differential `TauCeti.GridDiagram.fullyBlockedDifferential` counts only
rectangles that avoid every marking,
so it forgets the `O`-markings entirely. The *unblocked* complex `GC⁻` remembers them:
it is the free module on grid states over the polynomial ring `R[V₀, …, V_{n-1}]`, one variable
`V_c` for the `O`-marking of column `c`, and its differential

`∂⁻ x = ∑_y ∑_r V^{O(r)} · y`

runs over the empty rectangles `r` from `x` to `y` carrying no `X`-marking, each weighted by the
monomial `V^{O(r)} = ∏ V_c` over the columns whose `O`-marking the rectangle covers. This is the
theory that survives (de)stabilization and whose homology is a module over `R[U]`. The simply
blocked theory is obtained by setting one selected variable, conventionally `V₀`, to zero; setting
every variable to zero gives the fully blocked count of `BlockedRectangle.lean`, which is
`fullyBlockedRectangleCount_eq_constantCoeff`.

Two conventions are fixed here.

*Which region carries a marking.* Markings sit at the centres of their squares, so a rectangle
carries the markings of the squares it covers, `GridRectangle.coveredSquares`, not those of the
grid points in its open interior. That is the region the Maslov and Alexander grading changes are
computed against in `Grading/MarkingCount.lean`, and it is the region used throughout this file.
It is also the region the marking-avoidance predicate `GridRectangle.AvoidsMarkings` of the grid
differential tests, which is what makes the fully blocked count a specialization of a matrix
coefficient here.

*Which grading the variables carry.* Giving `V_c` bidegree `(-2, -1)` makes the differential
homogeneous of bidegree `(-1, 0)`: `maslovO_sub_two_mul_card_OColumns_eq_maslovO_sub_one` and
`alexander_sub_card_OColumns_eq_alexander` say exactly that the term `V^{O(r)} · y` contributed by
a rectangle `r` from `x` to `y` has Maslov grading `M_O(x) - 1` and Alexander grading `A(x)`. The
Maslov statement needs the rectangle to be empty; the Alexander statement holds for every
`X`-avoiding rectangle.

The differential is defined over an arbitrary commutative coefficient ring. It squares to zero
only in characteristic two: over a general ring the rectangle counts must be corrected by a sign
assignment, which `SignAssignment/Differential.lean` does.

## Main definitions

* `TauCeti.GridDiagram.OColumns`: the columns whose `O`-marking a rectangle covers.
* `TauCeti.GridDiagram.OMonomialOfSquares`: the squarefree monomial `∏ V_c` of the `O`-markings in a
  set of squares; the rectangle, hexagon and annulus weights are its values.
* `TauCeti.GridDiagram.OMonomial`: the monomial `V^{O(r)}` weighting a rectangle.
* `TauCeti.GridDiagram.unblockedRectangles`: the empty rectangles carrying no `X`-marking.
* `TauCeti.GridChainMinus`: the free `R[V₀, …, V_{n-1}]`-module on grid states.
* `TauCeti.GridChainMinus.monomialChainBasis`: the ground-semiring basis of `GC⁻` given by the
  monomial generators `V^e · x`.
* `TauCeti.GridChain.relabelColumnsRenameEquiv`: the semilinear equivalence on `GC⁻` that
  relabels columns and renames the coefficient variables.
* `TauCeti.GridChain.renameMatrixMap`: the semilinear map on `GC⁻` over a renaming of the
  variables with prescribed matrix coefficients.
* `TauCeti.GridDiagram.unblockedDifferential`: the unblocked differential, as a linear map over
  the polynomial ring.

## Main results

* `TauCeti.GridDiagram.card_OColumns`: the number of covered `O`-columns is the number of
  `O`-markings among the covered squares.
* `TauCeti.GridDiagram.prod_OColumnsOfSquares_union_inter`: the `O`-markings two sets of squares
  carry, counted with multiplicity, depend only on their union and their intersection.
* `TauCeti.GridDiagram.OMonomialOfSquares_union_mul_inter`: the monomials of a union and an
  intersection of two sets of squares multiply to the product of the two monomials.
* `TauCeti.GridDiagram.OMonomialOfSquares_ne_zero`,
  `TauCeti.GridDiagram.totalDegree_OMonomialOfSquares`: the monomial of a set of squares is
  nonzero, of degree the number of `O`-markings lying in the squares.
* `TauCeti.GridDiagram.totalDegree_OMonomial`: the weight of a rectangle is a squarefree monomial
  whose degree is the number of `O`-markings the rectangle covers.
* `TauCeti.GridDiagram.OMonomial_eq_prod_coveredSquares`: the weight of a rectangle as a product
  over the squares it covers.
* `TauCeti.GridDiagram.unblockedRectangles_X_eq_empty` and
  `TauCeti.GridDiagram.unblockedDifferential_single_X`: no counted rectangle leaves the
  `X`-marking state, which is therefore a cycle of `GC⁻`.
* `TauCeti.GridDiagram.unblockedRectangles_X_of_X_toPerm_eq_finRotate_pow` and
  `TauCeti.GridDiagram.even_card_unblockedRectangles_X_of_X_toPerm_eq_finRotate_pow`: when the
  `X`-marking permutation is a power of the cyclic shift, every rectangle into the `X`-marking
  state is counted, and each grid state has an even number, zero or two, of them.
* `TauCeti.GridDiagram.unblockedDifferentialOnGenerator_support_subset`: the differential of a
  generator is supported on the column transpositions of that generator.
* `TauCeti.GridDiagram.mapRange_map_unblockedDifferential`: mapping coefficients along a ring
  homomorphism intertwines the unblocked differentials.
* `TauCeti.GridDiagram.unblockedDifferential_sq_single_apply`: the matrix of `∂⁻ ∘ ∂⁻` is a
  sum over intermediate states of products of matrix coefficients.
* `TauCeti.GridDiagram.maslovO_sub_two_mul_card_OColumns_eq_maslovO_sub_one`,
  `TauCeti.GridDiagram.alexander_sub_card_OColumns_eq_alexander`: the differential is homogeneous
  of bidegree `(-1, 0)` once `V_c` is given bidegree `(-2, -1)`.
* `TauCeti.GridDiagram.constantCoeff_sum_OMonomial` and
  `TauCeti.GridDiagram.constantCoeff_unblockedCoefficient`: the constant term of a sum of
  rectangle weights, in particular of a matrix coefficient, counts the rectangles that carry no
  `O`-marking.
* `TauCeti.GridDiagram.fullyBlockedRectangles_eq_filter`,
  `TauCeti.GridDiagram.fullyBlockedRectangleCount_eq_constantCoeff`: those rectangles are the
  fully blocked ones, so the fully blocked matrix coefficient is the constant term of `∂⁻`.
* `TauCeti.GridDiagram.exists_mem_unblockedRectangles_of_mem_support_unblockedCoefficient`: every
  monomial of a matrix coefficient is the weight of a contributing rectangle.
* `TauCeti.GridChain.relabelColumnsRenameEquiv_symm_apply`: the inverse column relabeling and
  coefficient-renaming formula.
* `TauCeti.GridChain.forall_mem_support_relabelRowsEquiv_iff`,
  `TauCeti.GridChain.forall_mem_support_relabelColumnsRenameEquiv_iff`: a property of every
  monomial `V^e · x` of a relabeled chain is the same property of the relabeled monomials of the
  original chain.

## References

The definitions and the bidegree computation follow Ozsváth--Stipsicz--Szabó, *Grid Homology for
Knots and Links*, Chapter 4.6.
-/

public section

namespace TauCeti

open MvPolynomial

/-- The unblocked chain module `GC⁻` of a grid diagram of size `n`: the free module on grid
states over the polynomial ring `R[V₀, …, V_{n-1}]`, with one variable for each `O`-marking. -/
abbrev GridChainMinus (R : Type*) [CommSemiring R] (n : ℕ) : Type _ :=
  GridChain (MvPolynomial (Fin n) R) n

namespace GridChainMinus

variable {n : ℕ} (R : Type*) [CommSemiring R]

/-- The ground-semiring basis of `GC⁻` given by the monomial generators `V^e · x`. -/
noncomputable def monomialChainBasis :
    Module.Basis (Σ _ : GridState n, Fin n →₀ ℕ) R (GridChainMinus R n) :=
  Finsupp.basis fun _ : GridState n ↦ MvPolynomial.basisMonomials (Fin n) R

/-- Evaluating `monomialChainBasis` at `(x, d)` gives `Finsupp.single x (monomial d 1)`. -/
@[simp]
theorem monomialChainBasis_apply (ix : Σ _ : GridState n, Fin n →₀ ℕ) :
    monomialChainBasis (n := n) R ix = Finsupp.single ix.fst (monomial ix.snd 1) := by
  simp [monomialChainBasis, Finsupp.coe_basis]

/-- The coordinate of a chain `c` in `monomialChainBasis` at `(x, e)` is the polynomial
coefficient `(c x).coeff e`. -/
@[simp]
theorem monomialChainBasis_repr {R : Type*} [CommSemiring R] (c : GridChainMinus R n)
    (ix : Σ _ : GridState n, Fin n →₀ ℕ) :
    (monomialChainBasis (n := n) R).repr c ix = (c ix.fst).coeff ix.snd := by
  simp only [monomialChainBasis, Finsupp.basis_repr]
  rfl

end GridChainMinus

namespace GridChain

variable {n : ℕ} (R : Type*) [CommSemiring R]

/-- The semilinear equivalence on `GC⁻` induced by relabeling columns and renaming coefficient
variables by the same permutation. Its inverse uses the inverse column permutation. -/
noncomputable def relabelColumnsRenameEquiv (κ : Equiv.Perm (Fin n)) :
    GridChainMinus R n ≃ₛₗ[((MvPolynomial.renameEquiv R κ).toRingEquiv :
      MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R)] GridChainMinus R n :=
  (Finsupp.mapRange.linearEquiv
    (MvPolynomial.renameEquiv R κ).toRingEquiv.toSemilinearEquiv).trans (relabelColumnsEquiv κ)

/-- The coefficient of a relabeled and renamed chain at a state is the renamed coefficient at the
inverse-relabeled state. -/
@[simp]
theorem relabelColumnsRenameEquiv_apply (κ : Equiv.Perm (Fin n)) (c : GridChainMinus R n)
    (y : GridState n) :
    (relabelColumnsRenameEquiv R κ).toLinearMap c y =
      rename κ (c (y.relabelColumns κ.symm)) := by
  rw [LinearEquiv.coe_toLinearMap, relabelColumnsRenameEquiv, LinearEquiv.trans_apply,
    relabelColumnsEquiv_apply, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
    RingEquiv.toSemilinearEquiv_apply, AlgEquiv.coe_toRingEquiv, renameEquiv_apply]

/-- Relabeling and renaming send a generator with coefficient `a` to the relabeled generator with
the renamed coefficient. -/
@[simp]
theorem relabelColumnsRenameEquiv_single (κ : Equiv.Perm (Fin n)) (x : GridState n)
    (a : MvPolynomial (Fin n) R) :
    (relabelColumnsRenameEquiv R κ).toLinearMap (Finsupp.single x a) =
      Finsupp.single (x.relabelColumns κ) (rename κ a) := by
  rw [LinearEquiv.coe_toLinearMap, relabelColumnsRenameEquiv, LinearEquiv.trans_apply,
    Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single, relabelColumnsEquiv_single,
    RingEquiv.toSemilinearEquiv_apply, AlgEquiv.coe_toRingEquiv, renameEquiv_apply]

/-- The inverse equivalence relabels columns and coefficient variables by the inverse
permutation. -/
@[simp]
theorem relabelColumnsRenameEquiv_symm_apply (κ : Equiv.Perm (Fin n))
    (c : GridChainMinus R n) (y : GridState n) :
    (relabelColumnsRenameEquiv R κ).symm c y =
      rename κ.symm (c (y.relabelColumns κ)) := by
  rw [relabelColumnsRenameEquiv, LinearEquiv.symm_trans_apply, Finsupp.mapRange.linearEquiv_symm,
    Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply, relabelColumnsEquiv_symm_apply,
    LinearEquiv.symm_apply_eq, RingEquiv.toSemilinearEquiv_apply, AlgEquiv.coe_toRingEquiv,
    renameEquiv_apply, rename_rename, Equiv.self_comp_symm, rename_id_apply]

/-- The coefficient of a relabeled and renamed chain at a relabeled state is the renamed original
coefficient. -/
theorem relabelColumnsRenameEquiv_apply_relabelColumns (κ : Equiv.Perm (Fin n))
    (c : GridChainMinus R n) (y : GridState n) :
    relabelColumnsRenameEquiv R κ c (y.relabelColumns κ) = rename κ (c y) := by
  rw [← LinearEquiv.coe_toLinearMap, relabelColumnsRenameEquiv_apply,
    GridState.relabelColumns_relabelColumns, Equiv.self_trans_symm, GridState.relabelColumns_refl]

/-- The monomials of a relabeled and renamed chain at a relabeled state are the renamed monomials
of the original coefficient. -/
theorem support_relabelColumnsRenameEquiv_apply_relabelColumns (κ : Equiv.Perm (Fin n))
    (c : GridChainMinus R n) (y : GridState n) :
    (relabelColumnsRenameEquiv R κ c (y.relabelColumns κ)).support =
      (c y).support.image (Finsupp.mapDomain κ) := by
  classical
  rw [relabelColumnsRenameEquiv_apply_relabelColumns, support_rename_of_injective κ.injective]

/-- A property holds for every monomial `V^e · x` of a row-relabeled chain exactly when it holds
for the relabeled monomials of the original chain. -/
theorem forall_mem_support_relabelRowsEquiv_iff (ρ : Equiv.Perm (Fin n))
    (c : GridChainMinus R n) (P : GridState n → (Fin n →₀ ℕ) → Prop) :
    (∀ x, ∀ e ∈ (relabelRowsEquiv ρ c x).support, P x e) ↔
      ∀ x, ∀ e ∈ (c x).support, P (x.relabelRows ρ) e := by
  rw [Function.Surjective.forall (f := fun x : GridState n ↦ x.relabelRows ρ)
    fun x ↦ ⟨x.relabelRows ρ.symm, by simp⟩]
  simp only [relabelRowsEquiv_apply_relabelRows]

/-- A property holds for every monomial `V^e · x` of a relabeled and renamed chain exactly when it
holds for the relabeled and renamed monomials of the original chain. -/
theorem forall_mem_support_relabelColumnsRenameEquiv_iff (κ : Equiv.Perm (Fin n))
    (c : GridChainMinus R n) (P : GridState n → (Fin n →₀ ℕ) → Prop) :
    (∀ x, ∀ e ∈ (relabelColumnsRenameEquiv R κ c x).support, P x e) ↔
      ∀ x, ∀ e ∈ (c x).support, P (x.relabelColumns κ) (Finsupp.mapDomain κ e) := by
  rw [Function.Surjective.forall (f := fun x : GridState n ↦ x.relabelColumns κ)
    fun x ↦ ⟨x.relabelColumns κ.symm, by simp⟩]
  simp only [support_relabelColumnsRenameEquiv_apply_relabelColumns, Finset.forall_mem_image]

/-- The map on `GC⁻` with matrix coefficients `M`, linear over the polynomial ring: it sends the
generator `x` with coefficient `p` to `∑ y, p * M x y • y`. -/
noncomputable def matrixMap (M : GridState n → GridState n → MvPolynomial (Fin n) R) :
    GridChainMinus R n →ₗ[MvPolynomial (Fin n) R] GridChainMinus R n :=
  Finsupp.linearCombination (MvPolynomial (Fin n) R) fun x => Finsupp.equivFunOnFinite.symm (M x)

/-- The matrix coefficients of the map with matrix coefficients `M`. -/
theorem matrixMap_single_apply (M : GridState n → GridState n → MvPolynomial (Fin n) R)
    (x y : GridState n) (p : MvPolynomial (Fin n) R) :
    matrixMap R M (Finsupp.single x p) y = p * M x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_single_apply M x y p

/-- The coefficient formula for the map with matrix coefficients `M` on an arbitrary chain. -/
@[simp]
theorem matrixMap_apply_apply (M : GridState n → GridState n → MvPolynomial (Fin n) R)
    (c : GridChainMinus R n) (y : GridState n) :
    matrixMap R M c y = c.sum fun x p => p * M x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_apply M c y

/-- The map on `GC⁻` with matrix coefficients `M`, semilinear over the renaming of the variables
by `σ`: it sends the generator `x` with coefficient `p` to `∑ y, rename σ p * M x y • y`. -/
noncomputable def renameMatrixMap (σ : Equiv.Perm (Fin n))
    (M : GridState n → GridState n → MvPolynomial (Fin n) R) :
    GridChainMinus R n →ₛₗ[((MvPolynomial.renameEquiv R σ).toRingEquiv :
      MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R)] GridChainMinus R n :=
  Finsupp.lsum (MvPolynomial (Fin n) R) fun x : GridState n =>
    ((LinearMap.id :
        MvPolynomial (Fin n) R →ₗ[MvPolynomial (Fin n) R] MvPolynomial (Fin n) R).smulRight
      (∑ y : GridState n, Finsupp.single y (M x y))).comp
        (renameEquiv R σ).toRingEquiv.toSemilinearEquiv.toLinearMap

/-- The map with matrix coefficients `M` sends a generator with coefficient `p` to the renamed
coefficient times the row of `M` at that generator. -/
@[simp]
theorem renameMatrixMap_single (σ : Equiv.Perm (Fin n))
    (M : GridState n → GridState n → MvPolynomial (Fin n) R) (x : GridState n)
    (p : MvPolynomial (Fin n) R) :
    renameMatrixMap R σ M (Finsupp.single x p) =
      rename σ p • ∑ y : GridState n, Finsupp.single y (M x y) := by
  rw [renameMatrixMap, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.smulRight_apply,
    LinearMap.id_apply, LinearEquiv.coe_toLinearMap, RingEquiv.toSemilinearEquiv_apply,
    AlgEquiv.coe_toRingEquiv, renameEquiv_apply]

/-- The coefficient formula for the map with matrix coefficients `M` on an arbitrary chain. -/
@[simp]
theorem renameMatrixMap_apply_apply (σ : Equiv.Perm (Fin n))
    (M : GridState n → GridState n → MvPolynomial (Fin n) R) (c : GridChainMinus R n)
    (y : GridState n) :
    renameMatrixMap R σ M c y = c.sum fun x p => rename σ p * M x y := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, Finsupp.sum_zero_index]
  | add c d hc hd =>
    rw [map_add, Finsupp.add_apply, hc, hd, Finsupp.sum_add_index'] <;> simp [add_mul]
  | single x p =>
    rw [renameMatrixMap_single, Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply,
      Finset.sum_eq_single y (fun z _ hz => by simp [hz.symm]) (by simp),
      Finsupp.single_eq_same, Finsupp.sum_single_index (by simp)]

/-- A monomial of the coefficient at `y` of `GridChain.renameMatrixMap R σ M c` comes from a
monomial of an input coefficient `c x` and a monomial of the matrix entry `M x y`; its exponent
is the `σ`-renaming of the former plus the latter. -/
theorem exists_eq_mapDomain_add_of_mem_support_sum_rename_mul (c : GridChainMinus R n)
    (σ : Equiv.Perm (Fin n)) (M : GridState n → GridState n → MvPolynomial (Fin n) R)
    {y : GridState n} {e : Fin n →₀ ℕ}
    (he : e ∈ (c.sum fun x p => rename σ p * M x y).support) :
    ∃ x, ∃ d ∈ (c x).support, ∃ w ∈ (M x y).support,
      e = Finsupp.mapDomain σ d + w := by
  classical
  rw [Finsupp.sum] at he
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
  obtain ⟨d', hd', w, hw, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hx)
  rw [support_rename_of_injective σ.injective, Finset.mem_image] at hd'
  obtain ⟨d, hd, rfl⟩ := hd'
  exact ⟨x, d, hd, w, hw, rfl⟩

end GridChain

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-! ### The `O`-monomial of a rectangle -/

/-- The columns whose `O`-marking belongs to a given set of squares. -/
noncomputable def OColumnsOfSquares (s : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun c => (c, G.O c) ∈ s

/-- A column belongs to `OColumnsOfSquares` exactly when its `O`-marking belongs to the given
set of squares. -/
@[simp]
theorem mem_OColumnsOfSquares {s : Finset (Fin n × Fin n)} {c : Fin n} :
    c ∈ G.OColumnsOfSquares s ↔ (c, G.O c) ∈ s := by
  simp [OColumnsOfSquares]

/-- The `O`-markings in a set of squares are exactly those indexed by its covered `O`-columns. -/
theorem OSet_inter_eq_image_OColumnsOfSquares (s : Finset (Fin n × Fin n)) :
    G.OSet ∩ s = (G.OColumnsOfSquares s).image fun c => (c, G.O c) := by
  ext p
  simp only [Finset.mem_inter, Finset.mem_image, mem_OColumnsOfSquares, mem_OSet]
  constructor
  · rintro ⟨hp, hs⟩
    exact ⟨p.1, by rwa [hp], by rw [hp]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨rfl, hc⟩

/-- The number of covered `O`-columns is the number of `O`-markings in a set of squares. -/
theorem card_OColumnsOfSquares (s : Finset (Fin n × Fin n)) :
    (G.OColumnsOfSquares s).card = (G.OSet ∩ s).card := by
  rw [OSet_inter_eq_image_OColumnsOfSquares, Finset.card_image_of_injective _
    fun a b hab => congrArg Prod.fst hab]

/-- A product over marked squares is the product of the corresponding column factors over
its covered `O`-columns. -/
theorem prod_ite_OSet_eq_prod_OColumnsOfSquares {M : Type*} [CommMonoid M]
    (f : Fin n → M) (S : Finset (Fin n × Fin n)) :
    ∏ p ∈ S, (if p ∈ G.OSet then f p.1 else 1) =
      ∏ c ∈ G.OColumnsOfSquares S, f c := by
  classical
  rw [Finset.prod_ite_mem, Finset.inter_comm, G.OSet_inter_eq_image_OColumnsOfSquares,
    Finset.prod_image fun _ _ _ _ h => congrArg Prod.fst h]

/-- Preserving the union and intersection of two square sets transfers `X`-avoidance and
preserves the product of their `O`-weights in any commutative monoid, including square
multiplicities. -/
theorem disjoint_and_prod_OSet_eq_of_union_inter_eq {M : Type*} [CommMonoid M]
    (f : Fin n → M) (A B S T : Finset (Fin n × Fin n))
    (hu : A ∪ B = S ∪ T) (hi : A ∩ B = S ∩ T)
    (hA : Disjoint A G.XSet) (hB : Disjoint B G.XSet) :
    Disjoint S G.XSet ∧ Disjoint T G.XSet ∧
      (∏ p ∈ A, if p ∈ G.OSet then f p.1 else 1) *
          (∏ p ∈ B, if p ∈ G.OSet then f p.1 else 1) =
        (∏ p ∈ S, if p ∈ G.OSet then f p.1 else 1) *
          (∏ p ∈ T, if p ∈ G.OSet then f p.1 else 1) := by
  have hX : Disjoint S G.XSet ∧ Disjoint T G.XSet := by
    rw [← Finset.disjoint_union_left, ← hu, Finset.disjoint_union_left]
    exact ⟨hA, hB⟩
  refine ⟨hX.1, hX.2, ?_⟩
  rw [← Finset.prod_union_inter (s₁ := A), ← Finset.prod_union_inter (s₁ := S), hu, hi]

/-- A domain supported in two distinct columns contributes each column's factor exactly when
its `O`-marking lies in the prescribed row set. -/
theorem prod_OColumnsOfSquares_union_singleton_product {M : Type*} [CommMonoid M]
    (f : Fin n → M) (i j : Fin n) (S T : Finset (Fin n)) (hij : i ≠ j) :
    ∏ c ∈ G.OColumnsOfSquares (({i} ×ˢ S) ∪ ({j} ×ˢ T)), f c =
      (if G.O i ∈ S then f i else 1) * (if G.O j ∈ T then f j else 1) := by
  classical
  have hcols : G.OColumnsOfSquares (({i} ×ˢ S) ∪ ({j} ×ˢ T)) =
      ({i, j} : Finset (Fin n)).filter (fun c => if c = i then G.O c ∈ S else G.O c ∈ T) := by
    ext c
    simp only [mem_OColumnsOfSquares, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_insert]
    split_ifs <;> grind
  rw [hcols, Finset.prod_filter, Finset.prod_pair hij]
  simp only [ite_true, hij.symm, ite_false]

/-- A domain supported in one row contributes its unique `O`-marking's factor exactly
when the column containing that marking belongs to the prescribed column set. -/
theorem prod_OColumnsOfSquares_product_singleton {M : Type*} [CommMonoid M]
    (f : Fin n → M) (T : Finset (Fin n)) (s : Fin n) :
    ∏ d ∈ G.OColumnsOfSquares (T ×ˢ {s}), f d =
      if G.O.transpose s ∈ T then f (G.O.transpose s) else 1 := by
  classical
  have hcols : G.OColumnsOfSquares (T ×ˢ {s}) =
      ({G.O.transpose s} : Finset (Fin n)).filter (fun d => d ∈ T) := by
    ext d
    simp only [mem_OColumnsOfSquares, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_filter, GridState.transpose_apply, Equiv.eq_symm_apply]
    tauto
  rw [hcols, Finset.prod_filter, Finset.prod_singleton]

/-- A row with one column omitted contributes its unique `O`-marking's factor unless that
marking lies in the omitted column. -/
theorem prod_OColumnsOfSquares_univ_erase_product_singleton {M : Type*} [CommMonoid M]
    (f : Fin n → M) (c s : Fin n) :
    ∏ d ∈ G.OColumnsOfSquares ((Finset.univ.erase c) ×ˢ {s}), f d =
      if G.O c = s then 1 else f (G.O.transpose s) := by
  classical
  rw [G.prod_OColumnsOfSquares_product_singleton]
  have h : G.O.transpose s = c ↔ G.O c = s := by
    rw [GridState.transpose_apply, Equiv.symm_apply_eq, eq_comm]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, h, ite_not]

/-- The `O`-markings covered by a union of sets of squares are those covered by either set. -/
@[simp]
theorem OColumnsOfSquares_union (A B : Finset (Fin n × Fin n)) :
    G.OColumnsOfSquares (A ∪ B) = G.OColumnsOfSquares A ∪ G.OColumnsOfSquares B := by
  ext c
  simp only [Finset.mem_union, mem_OColumnsOfSquares]

/-- The `O`-markings covered by an intersection of sets of squares are those covered by both
sets. -/
@[simp]
theorem OColumnsOfSquares_inter (A B : Finset (Fin n × Fin n)) :
    G.OColumnsOfSquares (A ∩ B) = G.OColumnsOfSquares A ∩ G.OColumnsOfSquares B := by
  ext c
  simp only [Finset.mem_inter, mem_OColumnsOfSquares]

/-- A product over the covered `O`-columns of two sets of squares, counted with multiplicity, is
the product over the covered `O`-columns of their union and of their intersection. So the
`O`-markings two sets of squares carry depend only on their union and their intersection. -/
theorem prod_OColumnsOfSquares_union_inter {M : Type*} [CommMonoid M] (f : Fin n → M)
    (A B : Finset (Fin n × Fin n)) :
    (∏ c ∈ G.OColumnsOfSquares (A ∪ B), f c) * ∏ c ∈ G.OColumnsOfSquares (A ∩ B), f c =
      (∏ c ∈ G.OColumnsOfSquares A, f c) * ∏ c ∈ G.OColumnsOfSquares B, f c := by
  rw [OColumnsOfSquares_union, OColumnsOfSquares_inter, Finset.prod_union_inter]

/-- The columns whose `O`-marking lies in the squares a toroidal rectangle covers.

The `O`-markings of a grid diagram are indexed by their columns, so this finite set of columns is
the index set of the variables occurring in the rectangle's weight. -/
noncomputable def OColumns (r : GridRectangle n) : Finset (Fin n) :=
  G.OColumnsOfSquares r.coveredSquares

/-- The `O`-columns of a rectangle are those of the squares it covers. -/
theorem OColumns_def (r : GridRectangle n) :
    G.OColumns r = G.OColumnsOfSquares r.coveredSquares :=
  (rfl)

/-- A column is a covered `O`-column exactly when its `O`-marking is a covered square. -/
@[simp]
theorem mem_OColumns {r : GridRectangle n} {c : Fin n} :
    c ∈ G.OColumns r ↔ (c, G.O c) ∈ r.coveredSquares := by
  simp [OColumns]

/-- Swapping two columns carries the covered `O`-columns of a rectangle to their images under
the same swap, provided the rectangle either covers both columns or covers neither. -/
theorem OColumns_swapColumns_eq_image_of_coveredColumns (r : GridRectangle n) {a b : Fin n}
    (h : a ∈ r.coveredColumns ↔ b ∈ r.coveredColumns) :
    (G.swapColumns a b).OColumns r = (G.OColumns r).image (Equiv.swap a b) := by
  ext c
  rw [(G.swapColumns a b).mem_OColumns, Finset.mem_image]
  simp only [GridDiagram.swapColumns_O, GridState.swapColumns_apply]
  constructor
  · intro hc
    refine ⟨Equiv.swap a b c, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [G.mem_OColumns]
    exact (r.mem_coveredSquares_swap_iff_of_coveredColumns h
      (c, G.O (Equiv.swap a b c))).mpr hc
  · rintro ⟨d, hd, rfl⟩
    rw [G.mem_OColumns] at hd
    simpa only [Equiv.swap_apply_self] using
      (r.mem_coveredSquares_swap_iff_of_coveredColumns h (d, G.O d)).mpr hd

/-- The number of covered `O`-columns is the number of `O`-markings among the covered squares:
a grid diagram has exactly one `O`-marking in each column. -/
theorem card_OColumns (r : GridRectangle n) :
    (G.OColumns r).card = (G.OSet ∩ r.coveredSquares).card := by
  exact G.card_OColumnsOfSquares r.coveredSquares

/-- A rectangle covers no `O`-column exactly when its covered squares carry no `O`-marking. -/
theorem OColumns_eq_empty_iff (r : GridRectangle n) :
    G.OColumns r = ∅ ↔ Disjoint r.coveredSquares G.OSet := by
  rw [← Finset.card_eq_zero, card_OColumns, Finset.card_eq_zero,
    ← Finset.disjoint_iff_inter_eq_empty]
  exact disjoint_comm

variable (R : Type*) [CommSemiring R]

/-- The squarefree monomial `∏ V_c` over the columns whose `O`-marking lies in a given set of
squares.

An embedded domain (a rectangle, a hexagon, an annulus) covers each marked square at most once, so
every exponent of its Heegaard Floer weight `V₀^{O₀(D)} ⋯ V_{n-1}^{O_{n-1}(D)}` is `0` or `1`, and
the weight is this monomial of the squares the domain covers. -/
noncomputable def OMonomialOfSquares (S : Finset (Fin n × Fin n)) : MvPolynomial (Fin n) R :=
  ∏ c ∈ G.OColumnsOfSquares S, MvPolynomial.X c

/-- The monomial of a set of squares is the product of the variables of its `O`-columns. -/
theorem OMonomialOfSquares_def (S : Finset (Fin n × Fin n)) :
    G.OMonomialOfSquares R S = ∏ c ∈ G.OColumnsOfSquares S, MvPolynomial.X c :=
  (rfl)

/-- The monomial of a set of squares, written with an explicit exponent vector. -/
theorem OMonomialOfSquares_eq_monomial (S : Finset (Fin n × Fin n)) :
    G.OMonomialOfSquares R S = monomial (∑ c ∈ G.OColumnsOfSquares S, Finsupp.single c 1) 1 := by
  rw [OMonomialOfSquares, monomial_sum_one]
  simp only [← X_pow_eq_monomial, pow_one]

/-- The monomial of a set of squares is the product, over the squares, of the variable of the
square's column at the `O`-marked squares and of `1` elsewhere. -/
theorem OMonomialOfSquares_eq_prod_ite (S : Finset (Fin n × Fin n)) :
    G.OMonomialOfSquares R S = ∏ p ∈ S, if p ∈ G.OSet then MvPolynomial.X p.1 else 1 :=
  (G.prod_ite_OSet_eq_prod_OColumnsOfSquares MvPolynomial.X S).symm

/-- The monomial of a set of squares carrying no `O`-marking is `1`. -/
theorem OMonomialOfSquares_eq_one_of_disjoint {S : Finset (Fin n × Fin n)} (h : Disjoint S G.OSet) :
    G.OMonomialOfSquares R S = 1 := by
  rw [OMonomialOfSquares_eq_prod_ite]
  exact Finset.prod_eq_one fun p hp => ite_eq_right (Finset.disjoint_left.mp h hp)

/-- The monomial of the empty set of squares is `1`. -/
@[simp]
theorem OMonomialOfSquares_empty : G.OMonomialOfSquares R ∅ = 1 :=
  G.OMonomialOfSquares_eq_one_of_disjoint R (Finset.disjoint_empty_left _)

/-- The monomial of a set of squares is never zero. -/
theorem OMonomialOfSquares_ne_zero [Nontrivial R] (S : Finset (Fin n × Fin n)) :
    G.OMonomialOfSquares R S ≠ 0 := by
  rw [OMonomialOfSquares_eq_monomial]
  simp

/-- The monomial of a set of squares has total degree the number of `O`-markings lying in
the squares (the columns whose `O`-square belongs to the set). -/
theorem totalDegree_OMonomialOfSquares [Nontrivial R] (S : Finset (Fin n × Fin n)) :
    (G.OMonomialOfSquares R S).totalDegree = (G.OColumnsOfSquares S).card := by
  rw [OMonomialOfSquares_eq_monomial, totalDegree_monomial _ (one_ne_zero (α := R)),
    Finsupp.sum_fintype _ _ fun _ => rfl]
  simp only [Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp

/-- The monomials of the union and of the intersection of two sets of squares multiply to the
product of their monomials. -/
theorem OMonomialOfSquares_union_mul_inter (A B : Finset (Fin n × Fin n)) :
    G.OMonomialOfSquares R (A ∪ B) * G.OMonomialOfSquares R (A ∩ B) =
      G.OMonomialOfSquares R A * G.OMonomialOfSquares R B :=
  G.prod_OColumnsOfSquares_union_inter MvPolynomial.X A B

/-- The monomial of a union of two disjoint sets of squares is the product of their monomials. -/
theorem OMonomialOfSquares_union_of_disjoint {A B : Finset (Fin n × Fin n)} (h : Disjoint A B) :
    G.OMonomialOfSquares R (A ∪ B) = G.OMonomialOfSquares R A * G.OMonomialOfSquares R B := by
  simpa [Finset.disjoint_iff_inter_eq_empty.mp h] using G.OMonomialOfSquares_union_mul_inter R A B

/-- The weight of a toroidal rectangle in the unblocked differential: the squarefree monomial
`∏ V_c` over the columns whose `O`-marking the rectangle covers, `GridDiagram.OMonomialOfSquares` of
the squares it covers. -/
noncomputable def OMonomial (r : GridRectangle n) : MvPolynomial (Fin n) R :=
  G.OMonomialOfSquares R r.coveredSquares

/-- The weight of a rectangle is the monomial of the squares it covers. -/
theorem OMonomial_eq_OMonomialOfSquares (r : GridRectangle n) :
    G.OMonomial R r = G.OMonomialOfSquares R r.coveredSquares :=
  (rfl)

/-- The weight of a rectangle is the product of the variables of its `O`-columns. -/
theorem OMonomial_eq_prod_OColumns (r : GridRectangle n) :
    G.OMonomial R r = ∏ c ∈ G.OColumns r, MvPolynomial.X c :=
  (rfl)

/-- The rectangle monomial of a column-swapped diagram renames the variables of the original
monomial by the same swap, provided the rectangle either covers both columns or covers
neither. -/
theorem OMonomial_swapColumns_eq_rename_of_coveredColumns (r : GridRectangle n) {a b : Fin n}
    (h : a ∈ r.coveredColumns ↔ b ∈ r.coveredColumns) :
    (G.swapColumns a b).OMonomial R r =
      MvPolynomial.rename (Equiv.swap a b) (G.OMonomial R r) := by
  rw [OMonomial_eq_prod_OColumns, OMonomial_eq_prod_OColumns,
    G.OColumns_swapColumns_eq_image_of_coveredColumns r h, map_prod]
  simp only [MvPolynomial.rename_X, Finset.prod_image (Equiv.swap a b).injective.injOn]

/-- The weight of a rectangle covering no `O`-marking is `1`. -/
theorem OMonomial_eq_one_of_disjoint {r : GridRectangle n}
    (h : Disjoint r.coveredSquares G.OSet) :
    G.OMonomial R r = 1 :=
  G.OMonomialOfSquares_eq_one_of_disjoint R h

/-- The weight of a rectangle, written as a monomial with an explicit exponent vector. -/
theorem OMonomial_eq_monomial (r : GridRectangle n) :
    G.OMonomial R r = monomial (∑ c ∈ G.OColumns r, Finsupp.single c 1) (1 : R) := by
  rw [OMonomial_eq_OMonomialOfSquares, G.OMonomialOfSquares_eq_monomial R, OColumns_def]

/-- Every monomial of a sum of rectangle weights is the weight of one of the summed rectangles. -/
theorem exists_mem_of_mem_support_sum_OMonomial {x y : GridState n}
    {s : Finset (GridRectangleBetween x y)} {d : Fin n →₀ ℕ}
    (hd : d ∈ (∑ r ∈ s, G.OMonomial R r.toGridRectangle).support) :
    ∃ r ∈ s, d = ∑ c ∈ G.OColumns r.toGridRectangle, Finsupp.single c 1 := by
  classical
  obtain ⟨r, hr, hdr⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  refine ⟨r, hr, Finset.mem_singleton.mp ?_⟩
  rw [G.OMonomial_eq_monomial R] at hdr
  exact MvPolynomial.support_monomial_subset hdr

/-- The weight of a rectangle is never zero. -/
theorem OMonomial_ne_zero [Nontrivial R] (r : GridRectangle n) : G.OMonomial R r ≠ 0 :=
  G.OMonomialOfSquares_ne_zero R _

/-- The weight of a rectangle is the product, over the squares it covers, of the variable of the
square's column at the `O`-marked squares and of `1` elsewhere.

Written this way the weight is a multiplicative function of the covered-square domain alone, so
any repartition of a union of covered squares into rectangles preserves the product of the
weights. That is what the recutting arguments for `∂⁻ ∘ ∂⁻ = 0` need. -/
theorem OMonomial_eq_prod_coveredSquares (r : GridRectangle n) :
    G.OMonomial R r =
      ∏ p ∈ r.coveredSquares,
        if p ∈ G.OSet then MvPolynomial.X p.1 else (1 : MvPolynomial (Fin n) R) :=
  G.OMonomialOfSquares_eq_prod_ite R _

/-- The weight of a rectangle has total degree the number of `O`-markings the rectangle covers.

With each variable `V_c` in Maslov degree `-2` and Alexander degree `-1`, this says that the
weight shifts the two gradings of the target generator by `-2` and `-1` times the number of
covered `O`-markings. -/
theorem totalDegree_OMonomial [Nontrivial R] (r : GridRectangle n) :
    (G.OMonomial R r).totalDegree = (G.OColumns r).card := by
  rw [OMonomial_eq_OMonomialOfSquares, G.totalDegree_OMonomialOfSquares R, OColumns_def]

/-! ### The rectangles the unblocked differential counts -/

/-- The rectangles counted by the unblocked differential from `x` to `y`: the empty rectangles
whose covered squares carry no `X`-marking.

Unlike the fully blocked count, `O`-markings are not forbidden; a covered `O`-marking is recorded
by the variable `V_c` in the rectangle's weight instead. -/
noncomputable def unblockedRectangles (x y : GridState n) :
    Finset (GridRectangleBetween x y) :=
  (GridRectangleBetween.emptyRectangles x y).filter fun r =>
    Disjoint r.toGridRectangle.coveredSquares G.XSet

/-- Membership in the unblocked rectangle set is emptiness together with `X`-avoidance. -/
@[simp]
theorem mem_unblockedRectangles {x y : GridState n} (r : GridRectangleBetween x y) :
    r ∈ G.unblockedRectangles x y ↔
      r.IsEmpty ∧ Disjoint r.toGridRectangle.coveredSquares G.XSet := by
  simp [unblockedRectangles]

/-- Every rectangle the unblocked differential counts is empty. -/
theorem isEmpty_of_mem_unblockedRectangles {x y : GridState n} {r : GridRectangleBetween x y}
    (hr : r ∈ G.unblockedRectangles x y) : r.IsEmpty :=
  ((G.mem_unblockedRectangles r).mp hr).1

/-- Every rectangle the unblocked differential counts covers no `X`-marking. -/
theorem disjoint_XSet_of_mem_unblockedRectangles {x y : GridState n}
    {r : GridRectangleBetween x y} (hr : r ∈ G.unblockedRectangles x y) :
    Disjoint r.toGridRectangle.coveredSquares G.XSet :=
  ((G.mem_unblockedRectangles r).mp hr).2

/-- A rectangle the unblocked differential counts covers no `X`-marking square. -/
theorem X_notMem_toGridRectangle_coveredSquares_of_mem_unblockedRectangles {x y : GridState n}
    {r : GridRectangleBetween x y} (hr : r ∈ G.unblockedRectangles x y) (c : Fin n) :
    (c, G.X c) ∉ r.toGridRectangle.coveredSquares := fun h =>
  Finset.disjoint_left.mp (G.disjoint_XSet_of_mem_unblockedRectangles hr) h
    ((G.mk_mem_XSet _ _).mpr rfl)

/-- The rectangles the unblocked differential counts are empty rectangles. -/
theorem unblockedRectangles_subset_emptyRectangles (x y : GridState n) :
    G.unblockedRectangles x y ⊆ GridRectangleBetween.emptyRectangles x y := fun _ hr =>
  (GridRectangleBetween.mem_emptyRectangles _).mpr (G.isEmpty_of_mem_unblockedRectangles hr)

/-- At most two rectangles contribute to each matrix coefficient of the unblocked
differential. -/
theorem card_unblockedRectangles_le_two (x y : GridState n) :
    (G.unblockedRectangles x y).card ≤ 2 :=
  GridRectangleBetween.card_le_two (G.unblockedRectangles x y)

/-- There is no rectangle from a grid state to itself, so the unblocked differential has no
diagonal term. -/
@[simp]
theorem unblockedRectangles_self (x : GridState n) : G.unblockedRectangles x x = ∅ := by
  simp [unblockedRectangles]

/-- Every rectangle leaving the `X`-marking state `G.X`, the grid state whose points are the
lower-left corners of the `X`-marked squares, covers the `X`-marking at its own lower-left corner,
so the unblocked differential counts no rectangle from `G.X`. -/
@[simp]
theorem unblockedRectangles_X_eq_empty (y : GridState n) : G.unblockedRectangles G.X y = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  exact Finset.disjoint_left.mp (G.disjoint_XSet_of_mem_unblockedRectangles hr)
    r.left_bottom_mem_coveredSquares ((G.mk_mem_XSet _ _).mpr r.bottom_def.symm)

/-! ### Rectangles into the `X`-marking state of a cyclic-shift grid

When the `X`-marking permutation is a power of the cyclic shift `finRotate n`, as it is for the
standard torus link grids, powers of the shift preserve the cyclic intervals of the grid
(`Grid.mem_cIco_finRotate_pow_finRotate_pow`), which pins down every rectangle into the
`X`-marking state `G.X`. Such a rectangle has its two `G.X`-corners at the upper-left and
lower-right, so its rows form the cyclic interval from `G.X` of its right column to `G.X` of its
left column, while the `X`-markings of its covered columns occupy the complementary interval.
Hence it avoids the `X`-markings and contains no point of its source state in its interior, so the
unblocked differential counts every rectangle into `G.X`, of which each grid state has none or
two. -/

section CyclicShift

variable {k : ℕ} {y : GridState n}

/-- When the `X`-marking permutation is a power of the cyclic shift, a rectangle into the
`X`-marking state covers no `X`-marking: the `X`-markings of its covered columns lie in the cyclic
interval of rows complementary to the one it covers. -/
theorem disjoint_coveredSquares_XSet_of_X_toPerm_eq_finRotate_pow
    (hX : G.X.toPerm = finRotate n ^ k) (r : GridRectangleBetween y G.X) :
    Disjoint r.toGridRectangle.coveredSquares G.XSet := by
  rw [Finset.disjoint_left]
  intro p hp hpX
  rw [GridRectangleBetween.mem_toGridRectangle_coveredSquares_target] at hp
  rw [mem_XSet] at hpX
  obtain ⟨hc, hs⟩ := hp
  rw [← hpX, hX, Grid.mem_cIco_finRotate_pow_finRotate_pow] at hs
  exact Finset.disjoint_left.mp (Grid.disjoint_cIco_swap r.left r.right) hc hs

/-- When the `X`-marking permutation is a power of the cyclic shift, a rectangle into the
`X`-marking state is empty: the points of its source state in the columns strictly between its
sides are `X`-corners, which lie in the cyclic interval of rows complementary to the one it
spans. -/
theorem isEmpty_of_X_toPerm_eq_finRotate_pow (hX : G.X.toPerm = finRotate n ^ k)
    (r : GridRectangleBetween y G.X) : r.IsEmpty := by
  rw [GridRectangleBetween.isEmpty_iff_forall_notMem_cIoo_target]
  intro c hc hcy
  rw [hX, Grid.mem_cIoo_finRotate_pow_finRotate_pow] at hcy
  exact Finset.disjoint_left.mp (Grid.disjoint_cIoo_swap r.left r.right) hc hcy

variable (y)

/-- When the `X`-marking permutation is a power of the cyclic shift, the unblocked differential
counts every rectangle into the `X`-marking state. -/
theorem unblockedRectangles_X_of_X_toPerm_eq_finRotate_pow (hX : G.X.toPerm = finRotate n ^ k) :
    G.unblockedRectangles y G.X = Finset.univ := by
  ext r
  simp [G.isEmpty_of_X_toPerm_eq_finRotate_pow hX,
    G.disjoint_coveredSquares_XSet_of_X_toPerm_eq_finRotate_pow hX]

/-- When the `X`-marking permutation is a power of the cyclic shift, every grid state has an even
number, zero or two, of rectangles into the `X`-marking state counted by the unblocked
differential. -/
theorem even_card_unblockedRectangles_X_of_X_toPerm_eq_finRotate_pow
    (hX : G.X.toPerm = finRotate n ^ k) : Even (G.unblockedRectangles y G.X).card := by
  rw [G.unblockedRectangles_X_of_X_toPerm_eq_finRotate_pow y hX, Finset.card_univ]
  rcases isEmpty_or_nonempty (GridRectangleBetween y G.X) with h | h
  · rw [Fintype.card_eq_zero]
    exact Even.zero
  · rw [GridRectangleBetween.card_eq_two_of_nonempty]
    exact even_two

end CyclicShift

/-! ### The unblocked complex and its differential -/

/-- The matrix coefficient of the unblocked differential from `x` to `y`: the sum of the weights
of the empty rectangles from `x` to `y` that carry no `X`-marking. -/
noncomputable def unblockedCoefficient (x y : GridState n) : MvPolynomial (Fin n) R :=
  ∑ r ∈ G.unblockedRectangles x y, G.OMonomial R r.toGridRectangle

/-- The matrix coefficient is the sum of the weights of its contributing rectangles. -/
theorem unblockedCoefficient_def (x y : GridState n) :
    G.unblockedCoefficient R x y =
      ∑ r ∈ G.unblockedRectangles x y, G.OMonomial R r.toGridRectangle := by
  rw [unblockedCoefficient]

/-- The unblocked differential has no diagonal matrix coefficient. -/
@[simp]
theorem unblockedCoefficient_self (x : GridState n) : G.unblockedCoefficient R x x = 0 := by
  rw [unblockedCoefficient, unblockedRectangles_self, Finset.sum_empty]

/-- The constant term of a sum of rectangle weights counts the rectangles carrying no
`O`-marking: the weight of such a rectangle is `1`, and every other weight has a variable
factor. -/
theorem constantCoeff_sum_OMonomial {x y : GridState n} (s : Finset (GridRectangleBetween x y)) :
    constantCoeff (∑ r ∈ s, G.OMonomial R r.toGridRectangle) =
      ((s.filter fun r => G.OColumns r.toGridRectangle = ∅).card : R) := by
  rw [map_sum, ← Finset.sum_filter_add_sum_filter_not s fun r =>
    G.OColumns r.toGridRectangle = ∅]
  have h₁ : ∀ r ∈ s.filter fun r => G.OColumns r.toGridRectangle = ∅,
      constantCoeff (G.OMonomial R r.toGridRectangle) = 1 := fun r hr => by
    rw [G.OMonomial_eq_monomial R, (Finset.mem_filter.mp hr).2, Finset.sum_empty,
      MvPolynomial.constantCoeff_monomial]
    simp
  have h₂ : ∀ r ∈ s.filter fun r => ¬G.OColumns r.toGridRectangle = ∅,
      constantCoeff (G.OMonomial R r.toGridRectangle) = 0 := fun r hr => by
    obtain ⟨c, hc⟩ := Finset.ne_empty_iff_nonempty.1 (Finset.mem_filter.mp hr).2
    rw [G.OMonomial_eq_monomial R, MvPolynomial.constantCoeff_monomial]
    have hsum : (∑ c ∈ G.OColumns r.toGridRectangle, Finsupp.single c 1) ≠
        (0 : Fin n →₀ ℕ) := by
      intro h
      have hc0 := congrArg (fun d : Fin n →₀ ℕ => d c) h
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hc] at hc0
    simp [hsum]
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, Finset.sum_const, Finset.sum_const_zero,
    nsmul_eq_mul, mul_one, add_zero]

/-- The constant term of a matrix coefficient of the unblocked differential counts those
contributing rectangles that carry no `O`-marking either.

This is the count obtained by setting every variable to zero;
`fullyBlockedRectangles_eq_filter` identifies the rectangles it counts with the fully blocked
ones. -/
theorem constantCoeff_unblockedCoefficient (x y : GridState n) :
    constantCoeff (G.unblockedCoefficient R x y) =
      (((G.unblockedRectangles x y).filter fun r =>
        G.OColumns r.toGridRectangle = ∅).card : R) := by
  rw [unblockedCoefficient, constantCoeff_sum_OMonomial]

/-- The rectangles the unblocked differential counts with trivial weight are exactly the fully
blocked ones: both sets consist of the empty rectangles covering no `X`-marking, and covering no
`O`-marking is the remaining fully blocked condition. -/
theorem fullyBlockedRectangles_eq_filter (x y : GridState n) :
    G.fullyBlockedRectangles x y =
      (G.unblockedRectangles x y).filter fun r => G.OColumns r.toGridRectangle = ∅ := by
  classical
  ext r
  simp only [Finset.mem_filter, mem_fullyBlockedRectangles, mem_unblockedRectangles,
    GridRectangleBetween.avoidsMarkings_iff, G.OColumns_eq_empty_iff]
  tauto

/-- The constant term of a matrix coefficient of the unblocked differential is the number of
fully blocked rectangles it counts. -/
@[simp]
theorem constantCoeff_unblockedCoefficient_eq_card_fullyBlockedRectangles (x y : GridState n) :
    constantCoeff (G.unblockedCoefficient R x y) =
      ((G.fullyBlockedRectangles x y).card : R) := by
  rw [G.constantCoeff_unblockedCoefficient R x y, G.fullyBlockedRectangles_eq_filter x y]

/-- The fully blocked matrix coefficient is the constant term of the unblocked one: blocking every
`O`-marking is setting every variable to zero. -/
theorem fullyBlockedRectangleCount_eq_constantCoeff (x y : GridState n) :
    G.fullyBlockedRectangleCount x y =
      constantCoeff (G.unblockedCoefficient (ZMod 2) x y) := by
  rw [G.constantCoeff_unblockedCoefficient_eq_card_fullyBlockedRectangles (ZMod 2) x y,
    fullyBlockedRectangleCount_def]

/-- Every monomial occurring in a matrix coefficient of the unblocked differential is the weight of
one of the rectangles that coefficient counts. -/
theorem exists_mem_unblockedRectangles_of_mem_support_unblockedCoefficient {x y : GridState n}
    {d : Fin n →₀ ℕ} (hd : d ∈ (G.unblockedCoefficient R x y).support) :
    ∃ r ∈ G.unblockedRectangles x y,
      d = ∑ c ∈ G.OColumns r.toGridRectangle, Finsupp.single c 1 := by
  rw [unblockedCoefficient_def] at hd
  exact G.exists_mem_of_mem_support_sum_OMonomial R hd

/-- The value of the unblocked differential on a single grid-state generator. -/
noncomputable def unblockedDifferentialOnGenerator (x : GridState n) :
    GridChainMinus R n :=
  Finset.univ.sum fun y : GridState n => Finsupp.single y (G.unblockedCoefficient R x y)

/-- The `y`-coefficient of the unblocked differential on the generator `x`. -/
@[simp]
theorem unblockedDifferentialOnGenerator_apply (x y : GridState n) :
    G.unblockedDifferentialOnGenerator R x y = G.unblockedCoefficient R x y := by
  rw [unblockedDifferentialOnGenerator, Finsupp.finsetSum_apply, Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    simp [hz.symm]
  · intro hy
    exact (hy (Finset.mem_univ y)).elim

/-- There is no self-term in the unblocked differential of a generator. -/
theorem unblockedDifferentialOnGenerator_apply_self (x : GridState n) :
    G.unblockedDifferentialOnGenerator R x x = 0 := by
  simp

/-- The unblocked differential of a generator is supported on the column transpositions of that
generator: only a state differing from `x` in exactly two columns, where the two states exchange
rows, can receive a rectangle. -/
theorem unblockedDifferentialOnGenerator_support_subset (x : GridState n) :
    (G.unblockedDifferentialOnGenerator R x).support ⊆ x.columnSwapNeighbors := by
  intro y hy
  rw [Finsupp.mem_support_iff, unblockedDifferentialOnGenerator_apply] at hy
  have hne : (G.unblockedRectangles x y).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro he
    rw [unblockedCoefficient, he, Finset.sum_empty] at hy
    exact hy rfl
  obtain ⟨r, -⟩ := hne
  exact GridState.mem_columnSwapNeighbors.mpr
    ⟨r.left, r.right, r.left_ne_right, r.target_eq_swapColumns⟩

/-- The unblocked grid differential `∂⁻`, as a linear map on `GC⁻` over the polynomial ring. -/
noncomputable def unblockedDifferential :
    GridChainMinus R n →ₗ[MvPolynomial (Fin n) R] GridChainMinus R n :=
  Finsupp.lsum (MvPolynomial (Fin n) R) fun x : GridState n =>
    (LinearMap.id :
        MvPolynomial (Fin n) R →ₗ[MvPolynomial (Fin n) R] MvPolynomial (Fin n) R).smulRight
      (G.unblockedDifferentialOnGenerator R x)

/-- The unblocked differential sends a single generator to the corresponding row of weights. -/
@[simp]
theorem unblockedDifferential_single (x : GridState n) :
    G.unblockedDifferential R (Finsupp.single x 1) = G.unblockedDifferentialOnGenerator R x := by
  rw [unblockedDifferential, Finsupp.lsum_single]
  simp

/-- The matrix coefficient of the unblocked differential on a single generator is the sum of the
weights of the contributing rectangles. -/
theorem unblockedDifferential_single_apply (x y : GridState n) :
    G.unblockedDifferential R (Finsupp.single x 1) y = G.unblockedCoefficient R x y := by
  simp

/-- Setting every variable to zero in the unblocked differential gives the fully blocked
differential. -/
@[simp]
theorem constantCoeffReduction_unblockedDifferential_eq_fullyBlockedDifferential :
    (G.unblockedDifferential (ZMod 2)).constantCoeffReduction =
      G.fullyBlockedDifferential := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply,
    LinearMap.constantCoeffReduction_single_apply, one_mul]
  rw [G.unblockedDifferential_single_apply,
    ← G.fullyBlockedRectangleCount_eq_constantCoeff, G.fullyBlockedDifferential_single_apply]

/-- Taking constant coefficients intertwines the unblocked and fully blocked differentials. -/
@[simp]
theorem fullyBlockedDifferential_mapRange_constantCoeff (c : GridChainMinus (ZMod 2) n) :
    G.fullyBlockedDifferential (c.mapRange constantCoeff (map_zero _)) =
      (G.unblockedDifferential (ZMod 2) c).mapRange constantCoeff (map_zero _) := by
  rw [← G.constantCoeffReduction_unblockedDifferential_eq_fullyBlockedDifferential,
    LinearMap.constantCoeffReduction_mapRange_constantCoeff]

/-- A grid state that no counted rectangle leaves is a cycle of `GC⁻`. -/
theorem unblockedDifferential_single_eq_zero {z : GridState n}
    (hz : ∀ y : GridState n, G.unblockedRectangles z y = ∅) :
    G.unblockedDifferential R (Finsupp.single z 1) = 0 := by
  ext y
  rw [unblockedDifferential_single_apply, unblockedCoefficient_def, hz y, Finset.sum_empty,
    Finsupp.zero_apply]

/-- The `X`-marking state is a cycle of `GC⁻`. -/
theorem unblockedDifferential_single_X :
    G.unblockedDifferential R (Finsupp.single G.X 1) = 0 :=
  G.unblockedDifferential_single_eq_zero R G.unblockedRectangles_X_eq_empty

-- `simp` rewrites `∂⁻` of a single generator to its row, so this is the form of
-- `unblockedDifferential_single_X` that `simp` can use.
/-- The row of `∂⁻` at the `X`-marking state vanishes: the `X`-marking state is a cycle of
`GC⁻`. -/
@[simp]
theorem unblockedDifferentialOnGenerator_X : G.unblockedDifferentialOnGenerator R G.X = 0 := by
  rw [← unblockedDifferential_single, unblockedDifferential_single_X]

/-- The unblocked differential is the finite sum of its generator rows over the support of a
chain. -/
theorem unblockedDifferential_apply (c : GridChainMinus R n) :
    G.unblockedDifferential R c =
      c.sum fun x a => a • G.unblockedDifferentialOnGenerator R x := by
  rw [unblockedDifferential, Finsupp.lsum_apply]
  simp [Finsupp.sum, LinearMap.smulRight_apply]

/-- The unblocked differential is the polynomial linear combination of its generator rows. -/
theorem unblockedDifferential_eq_linearCombination (c : GridChainMinus R n) :
    G.unblockedDifferential R c =
      Finsupp.linearCombination (MvPolynomial (Fin n) R)
        (G.unblockedDifferentialOnGenerator R) c := by
  rw [unblockedDifferential_apply, Finsupp.linearCombination_apply]

/-- The coefficient formula for the unblocked differential on an arbitrary chain. -/
@[simp]
theorem unblockedDifferential_apply_apply (c : GridChainMinus R n) (y : GridState n) :
    G.unblockedDifferential R c y = c.sum fun x a => a * G.unblockedCoefficient R x y := by
  rw [unblockedDifferential_apply]
  simp [Finsupp.sum_apply]

/-- Mapping coefficients along a ring homomorphism preserves the matrix coefficients of the
unblocked differential. -/
@[simp]
theorem map_unblockedCoefficient {F R : Type*} [CommSemiring F] [CommSemiring R]
    (φ : F →+* R) (x y : GridState n) :
    MvPolynomial.map φ (G.unblockedCoefficient F x y) = G.unblockedCoefficient R x y := by
  simp only [unblockedCoefficient_def, map_sum, OMonomial_eq_prod_OColumns, map_prod,
    MvPolynomial.map_X]

/-- Mapping coefficients along a ring homomorphism preserves the unblocked differential of each
grid-state generator. -/
@[simp]
theorem mapRange_map_unblockedDifferentialOnGenerator {F R : Type*} [CommSemiring F]
    [CommSemiring R] (φ : F →+* R) (x : GridState n) :
    (G.unblockedDifferentialOnGenerator F x).mapRange (MvPolynomial.map φ) (map_zero _) =
      G.unblockedDifferentialOnGenerator R x := by
  ext y
  simp [unblockedDifferentialOnGenerator_apply]

/-- Mapping coefficients along a ring homomorphism intertwines the unblocked differentials. -/
@[simp]
theorem mapRange_map_unblockedDifferential {F R : Type*} [CommSemiring F] [CommSemiring R]
    (φ : F →+* R) (c : GridChainMinus F n) :
    (G.unblockedDifferential F c).mapRange (MvPolynomial.map φ) (map_zero _) =
      G.unblockedDifferential R (c.mapRange (MvPolynomial.map φ) (map_zero _)) := by
  rw [unblockedDifferential_eq_linearCombination, unblockedDifferential_eq_linearCombination,
    Finsupp.mapRange_linearCombination (MvPolynomial.map φ)]
  simp only [mapRange_map_unblockedDifferentialOnGenerator]

/-- The matrix of the square of the unblocked differential: its `(x, z)` entry is the sum over
intermediate grid states of the products of the two matrix coefficients. -/
theorem unblockedDifferential_sq_single_apply (x z : GridState n) :
    G.unblockedDifferential R (G.unblockedDifferential R (Finsupp.single x 1)) z =
      ∑ y : GridState n, G.unblockedCoefficient R x y * G.unblockedCoefficient R y z := by
  rw [unblockedDifferential_single, unblockedDifferential_apply_apply,
    Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  exact Finset.sum_congr rfl fun y _ => by
    rw [unblockedDifferentialOnGenerator_apply]

/-! ### The bidegree of the unblocked differential -/

/-- A rectangle counted by the unblocked differential drops the `O`-Maslov grading by one, once
its weight `V^{O(r)}` is charged `-2` per variable.

With `V_c` in Maslov degree `-2`, the term `V^{O(r)} · y` of `∂⁻ x` has Maslov grading
`M_O(x) - 1`: the unblocked differential lowers the Maslov grading by exactly one. -/
theorem maslovO_sub_two_mul_card_OColumns_eq_maslovO_sub_one
    {x y : GridState n} {r : GridRectangleBetween x y} (hr : r.IsEmpty) :
    G.maslovO y - 2 * ((G.OColumns r.toGridRectangle).card : ℚ) = G.maslovO x - 1 := by
  have h := G.maslovO_sub_maslovO_eq_one_sub_two_mul_card r hr
  rw [G.card_OColumns r.toGridRectangle]
  linarith

/-- A rectangle counted by the unblocked differential preserves the Alexander grading, once its
weight `V^{O(r)}` is charged `-1` per variable.

With `V_c` in Alexander degree `-1`, the term `V^{O(r)} · y` of `∂⁻ x` has Alexander grading
`A(x)`. Unlike the Maslov statement, this uses only that the rectangle carries no
`X`-marking. -/
theorem alexander_sub_card_OColumns_eq_alexander
    {x y : GridState n} {r : GridRectangleBetween x y}
    (hr : Disjoint r.toGridRectangle.coveredSquares G.XSet) :
    G.alexander y - ((G.OColumns r.toGridRectangle).card : ℚ) = G.alexander x := by
  have hX : G.XSet ∩ r.toGridRectangle.coveredSquares = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp hr.symm
  have h := G.alexander_sub_alexander_eq_card_sub_card r
  rw [hX, Finset.card_empty, Nat.cast_zero] at h
  rw [G.card_OColumns r.toGridRectangle]
  linarith

end GridDiagram

end TauCeti
