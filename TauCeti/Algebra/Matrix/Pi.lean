/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Subalgebra.Center.Basic
public import TauCeti.RingTheory.TensorProduct.Pi
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
-- `FiniteDimensional` is a hypothesis of, and a conclusion of, the presentation results below.
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
-- `Algebra.IsSeparable` is a hypothesis and the conclusion of the center-separability result.
public import Mathlib.FieldTheory.Separable
-- Non-public: `Matrix.entryLinearMap` is used only inside a proof, to exhibit a coefficient algebra
-- as a linear quotient of its matrix block, and `Module.finrank_pos` together with
-- `LinearMap.finrank_le_finrank_of_surjective` only to bound a block from below by the dimension of
-- its coefficients and from above by that of the algebra presented.
-- `Matrix.piRingEquiv` and `Matrix.algebraMap_matrix_apply` build `piLeftMatrixEquiv`.
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
-- `Matrix.piMatrix_eq_sum_single` decomposes `z` in `mul_piMatrixIntertwiner`.
import TauCeti.Data.Matrix.Basis
-- `Matrix.OrthogonalIdempotents.card_le_card` bounds the block sizes in
-- `sum_card_le_card_of_injective`.
import TauCeti.LinearAlgebra.Matrix.Rank
-- `IsSeparable.algHom` projects a separable central element onto one block.
import TauCeti.FieldTheory.Separable.AlgHom

/-!
# Finite products of matrix algebras

The center of a product `Π i, Matₙᵢ(k)` of matrix algebras over a commutative semiring,
and its dimension when the semiring satisfies the strong rank condition, read off the sizes
`nᵢ` alone, together with the dimensions that an algebra equivalence
`A ≃ₐ[k] ∏ᵢ Matₙᵢ(Dᵢ)` onto such a product — over an arbitrary family of coefficient algebras
`Dᵢ` over a field `k` — transports back to the algebra `A` presented. Such a product is what a
structure theorem of
Artin--Wedderburn type presents an algebra as, and these are the invariants such a presentation
transports; nothing here needs the presentation to come from Artin--Wedderburn, nor the
coefficients to be division algebras.

* `TauCeti.finrank_pi_matrix`: over a semiring with the strong rank condition, the dimension of
  the product is `∑ᵢ nᵢ²`;
* `TauCeti.centerPiMatrixAlgEquiv`: when every size is nonzero the center consists of the tuples of
  scalar matrices, so it is the algebra `ι → k` of functions on the index, whose dimension is the
  number of factors (`TauCeti.finrank_center_pi_matrix`);
* `TauCeti.finiteDimensional_of_algEquiv_pi_matrix`: the coefficient algebra of a block of *nonzero*
  size in a presentation of a finite-dimensional algebra is itself finite-dimensional. A block of
  size `0` is the zero ring whatever its coefficients are, so it constrains them not at all: the
  positivity hypothesis is essential rather than an artefact of the proof;
* `TauCeti.finrank_eq_sum_sq_finrank`: **the dimension count** `finrank k A = ∑ᵢ nᵢ² · finrank k Dᵢ`
  for an algebra presented as `∏ᵢ Matₙᵢ(Dᵢ)`. The count itself needs no positivity: a block of size
  `0` contributes `0` to both sides;
* `TauCeti.sq_le_finrank_of_algEquiv_pi_matrix` and `TauCeti.card_le_finrank_of_algEquiv_pi_matrix`:
  the bounds `nᵢ² ≤ finrank k A` on the degree of a single block with nontrivial coefficients — no
  other block plays any part, so the index need not even be finite — and, when every block is
  nonzero over nontrivial coefficients, `Nat.card ι ≤ finrank k A` on the number of blocks;
* `TauCeti.exists_ne_zero_of_algEquiv_pi_matrix`: a presentation of a nontrivial algebra has a block
  of nonzero size;
* `TauCeti.isSeparable_center_of_algEquiv_pi_matrix`: if the center of `A` is a separable
  `k`-algebra, then the center of the coefficient algebra `Dᵢ` of every nonzero block is separable
  over `k`; no other block plays any part.

Matrices over a finite product of commutative semirings are the product of the matrix algebras
over the factors, so matrix splittings of a tensor product assemble over such a product:

* `TauCeti.piLeftMatrixEquiv`: `A i`-algebra isomorphisms `A i ⊗[R] B ≃ₐ[A i] Matrix n n (A i)`
  assemble into one `(∀ i, A i) ⊗[R] B ≃ₐ[∀ i, A i] Matrix n n (∀ i, A i)`.

Two facts read off the matrix units of the blocks:

* `Matrix.forall_pi_mul_comm_iff_forall_subsingleton`: a product of matrix algebras over a
  nontrivial commutative semiring is commutative exactly when every block has size at most one;
* `Matrix.sum_card_le_card_of_injective`: if a finite product of matrix algebras embeds in the
  `n × n` matrices over a field, then the block sizes add up to at most `n`.

The blockwise matrix units satisfy the identities of the matrix units of one block:

* `Matrix.piSingle_single_mul_eq_sum`: the product of a matrix unit with an element of the product,
  expanded in matrix units;
* `Matrix.sum_piSingle_single_eq_one`: the diagonal matrix units of all the blocks sum to one.

Homomorphisms out of a finite product `Π i, Matrix (d i) (d i) R` are controlled by the images of
the blockwise matrix units, feeding the retract criteria in
`TauCeti.LinearAlgebra.Matrix.PiRetract`:

* `Matrix.piMatrixNonemptyExtend`: extension by zero from the nonempty blocks
  `{i // Nonempty (d i)}` to all blocks `ι` as an `R`-algebra homomorphism, with evaluation,
  `Pi.single`, and restriction simp lemmas (`piMatrixNonemptyExtend_apply_of_nonempty`,
  `piMatrixNonemptyExtend_single`, `piMatrixNonemptyExtend_restrict`).
* `Matrix.piMatrixNonemptyAlgEquiv`: restriction to the nonempty blocks as an algebra
  equivalence, with inverse `Matrix.piMatrixNonemptyExtend`. The block index may be infinite.
* `Matrix.piMatrixIntertwiner`: the matrix
  `∑ i, ∑ a : d i, f (E^i_{a, b i}) * U i * f' (E^i_{b i, a})` constructed from two maps out of
  `Π i, Matrix (d i) (d i) R`, which intertwines non-unital algebra homomorphisms over a
  commutative semiring (`mul_piMatrixIntertwiner`), together with its defining equation
  (`piMatrixIntertwiner_def`) and multiplication and composition rules
  (`piMatrixIntertwiner_mul_map_single`, `map_single_mul_piMatrixIntertwiner`,
  `piMatrixIntertwiner_mul_piMatrixIntertwiner`).

## Provenance

`Matrix.piMatrixIntertwiner`, `Matrix.piMatrixIntertwiner_mul_map_single`,
`Matrix.map_single_mul_piMatrixIntertwiner`, and `Matrix.mul_piMatrixIntertwiner` are adapted from
`New.intertwiner`, `New.intertwiner_mul_map_piMatrixUnit`, `New.map_piMatrixUnit_mul_intertwiner`,
and `New.mul_intertwiner` in `src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit `cf8d57980d503952316f62ee86a46790e7d60e8c`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

For the dimension count, see C. W. Curtis and I. Reiner,
*Representation Theory of Finite Groups and Associative Algebras*, §25, or T. Y. Lam, *A First
Course in Noncommutative Rings*, §3.
-/

public section

namespace TauCeti

open scoped BigOperators

section Semiring

variable (k : Type*) [Semiring k] [StrongRankCondition k] {ι : Type*} [Fintype ι] (d : ι → ℕ)

/-- The dimension of a finite product of matrix modules over a semiring with the strong rank
condition is the sum of the squares of the sizes. -/
theorem finrank_pi_matrix :
    Module.finrank k (Π i, Matrix (Fin (d i)) (Fin (d i)) k) = ∑ i, d i ^ 2 := by
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_matrix]
  simp [sq]

end Semiring

section CommSemiring

variable (k : Type*) [CommSemiring k] {ι : Type*} (d : ι → ℕ)

/-- The center of a product of nonzero matrix algebras over a commutative semiring consists of
tuples of scalar matrices, so it is the algebra of functions on the index. -/
noncomputable def centerPiMatrixAlgEquiv [∀ i, NeZero (d i)] :
    Subalgebra.center k (Π i, Matrix (Fin (d i)) (Fin (d i)) k) ≃ₐ[k] (ι → k) :=
  centerPiAlgEquiv.trans (AlgEquiv.piCongrRight fun i =>
    haveI : FaithfulSMul k (Matrix (Fin (d i)) (Fin (d i)) k) :=
      inferInstanceAs (FaithfulSMul k (Fin (d i) → Fin (d i) → k))
    centerAlgEquivOfIsCentral k _)

/-- `centerPiMatrixAlgEquiv` reads off the scalar of each component: the `i`-th component of a
central tuple is the scalar matrix on the `i`-th value of the corresponding function. -/
@[simp]
theorem algebraMap_centerPiMatrixAlgEquiv_apply [∀ i, NeZero (d i)]
    (x : Subalgebra.center k (Π i, Matrix (Fin (d i)) (Fin (d i)) k)) (i : ι) :
    algebraMap k (Matrix (Fin (d i)) (Fin (d i)) k) (centerPiMatrixAlgEquiv k d x i) =
      (x : Π i, Matrix (Fin (d i)) (Fin (d i)) k) i := by
  simp [centerPiMatrixAlgEquiv]

/-- The inverse of `centerPiMatrixAlgEquiv` assembles a function on the index into the tuple of the
corresponding scalar matrices. -/
@[simp]
theorem centerPiMatrixAlgEquiv_symm_apply_coe [∀ i, NeZero (d i)] (f : ι → k) (i : ι) :
    ((centerPiMatrixAlgEquiv k d).symm f : Π i, Matrix (Fin (d i)) (Fin (d i)) k) i =
      algebraMap k (Matrix (Fin (d i)) (Fin (d i)) k) (f i) := by
  simp [centerPiMatrixAlgEquiv]

section FiniteIndex

variable [StrongRankCondition k] [Fintype ι]

/-- The center of a finite product of nonzero matrix algebras over a commutative semiring with the
strong rank condition has dimension the number of factors. -/
theorem finrank_center_pi_matrix [∀ i, NeZero (d i)] :
    Module.finrank k (Subalgebra.center k (Π i, Matrix (Fin (d i)) (Fin (d i)) k)) =
      Fintype.card ι := by
  rw [(centerPiMatrixAlgEquiv k d).toLinearEquiv.finrank_eq, Module.finrank_pi]

end FiniteIndex

end CommSemiring

/-- A presentation of a nontrivial algebra as a product of matrix algebras has a block of nonzero
size. In particular there is at least one block. -/
theorem exists_ne_zero_of_algEquiv_pi_matrix {k ι A : Type*} [CommSemiring k] [Semiring A]
    [Algebra k A] [Nontrivial A] {d : ι → ℕ} {D : ι → Type*} [∀ i, Semiring (D i)]
    [∀ i, Algebra k (D i)] (e : A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) :
    ∃ i, d i ≠ 0 := by
  by_contra! h
  have (i : ι) : IsEmpty (Fin (d i)) := by rw [h i]; infer_instance
  exact not_subsingleton A e.toEquiv.subsingleton

section Field

variable (k : Type*) [Field k] {ι : Type*} (d : ι → ℕ)

/-! ### Dimensions read off a presentation -/

section Presentation

variable {d : ι → ℕ} {A : Type*} [Ring A] [Algebra k A] {D : ι → Type*} [∀ i, Ring (D i)]
  [∀ i, Algebra k (D i)]

section Blocks

variable [FiniteDimensional k A] (e : A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))

include e

/-- A matrix block of a presentation of a finite-dimensional algebra as a product of matrix algebras
is finite-dimensional: it is a direct factor, hence a linear quotient, of the algebra. -/
private theorem finiteDimensional_matrix_of_algEquiv_pi_matrix (i : ι) :
    FiniteDimensional k (Matrix (Fin (d i)) (Fin (d i)) (D i)) := by
  have : Module.Finite k (Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
    Module.Finite.equiv e.toLinearEquiv
  exact Module.Finite.of_surjective _ (LinearMap.proj_surjective (R := k)
    (φ := fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i)

/-- The coefficient algebra of a block of nonzero size in a presentation of a finite-dimensional
algebra as a product of matrix algebras is itself finite-dimensional, so no such presentation can
smuggle an infinite-dimensional coefficient algebra into a nonzero block.

The positivity hypothesis `NeZero (d i)` is essential and not an artefact of the proof: a block of
size `0` is the zero ring whatever its coefficients are, so it constrains `D i` not at all. Every
Artin--Wedderburn presentation supplies that positivity. -/
theorem finiteDimensional_of_algEquiv_pi_matrix (i : ι) [NeZero (d i)] :
    FiniteDimensional k (D i) := by
  have := finiteDimensional_matrix_of_algEquiv_pi_matrix k e i
  obtain ⟨j⟩ : Nonempty (Fin (d i)) :=
    Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne (d i)))
  exact Module.Finite.of_surjective (Matrix.entryLinearMap k (D i) j j)
    fun x => ⟨Matrix.of fun _ _ => x, rfl⟩

end Blocks

section Count

variable [Fintype ι] [FiniteDimensional k A]

/-- **The Wedderburn dimension count.** If a finite-dimensional `k`-algebra `A` is presented as a
finite product `∏ᵢ Matₙᵢ(Dᵢ)` of matrix algebras, then `finrank k A = ∑ᵢ nᵢ² · finrank k Dᵢ`.

No positivity is needed: a block of size `0` contributes `0` to both sides, whatever its
coefficients are. Only the presentation is used: `A` is not assumed semisimple, although by
`RingEquiv.isSemisimpleRing` it is one as soon as the coefficients `Dᵢ` are division algebras. -/
theorem finrank_eq_sum_sq_finrank (e : A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) :
    Module.finrank k A = ∑ i, d i ^ 2 * Module.finrank k (D i) := by
  have : ∀ i, Module.Finite k (Matrix (Fin (d i)) (Fin (d i)) (D i)) := fun i =>
    finiteDimensional_matrix_of_algEquiv_pi_matrix k e i
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_matrix, Fintype.card_fin, sq]

end Count

section Bounds

variable [FiniteDimensional k A] (e : A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))

include e

/-- **The degree of a block is bounded by the dimension**: `nᵢ² ≤ finrank k A` for a block with
nontrivial coefficients in a presentation of a finite-dimensional algebra by matrix algebras.

Only the block `i` takes part: the bound reads off the surjection of `A` onto that block alone, so
neither the other coefficient algebras nor the finiteness of the index are assumed. -/
theorem sq_le_finrank_of_algEquiv_pi_matrix (i : ι) [Nontrivial (D i)] :
    d i ^ 2 ≤ Module.finrank k A := by
  rcases eq_or_ne (d i) 0 with h | h
  · simp [h]
  · have : NeZero (d i) := ⟨h⟩
    have := finiteDimensional_of_algEquiv_pi_matrix k e i
    calc d i ^ 2 ≤ d i ^ 2 * Module.finrank k (D i) :=
          Nat.le_mul_of_pos_right _ (Module.finrank_pos (R := k) (M := D i))
      _ = Module.finrank k (Matrix (Fin (d i)) (Fin (d i)) (D i)) := by
          rw [Module.finrank_matrix, Fintype.card_fin, sq]
      _ ≤ Module.finrank k A :=
          LinearMap.finrank_le_finrank_of_surjective
            (f := (LinearMap.proj (R := k) (φ := fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i)
              ∘ₗ (e.toLinearEquiv : A →ₗ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)))
            ((LinearMap.proj_surjective (R := k)
              (φ := fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i).comp
              e.toLinearEquiv.surjective)

/-- **The number of blocks is bounded by the dimension**: a finite-dimensional algebra presented by
nonzero matrix blocks over nontrivial coefficients has at most `finrank k A` of them.

For the group algebra of a finite group over a splitting field this bounds the number of irreducible
representations by the order of the group. -/
theorem card_le_finrank_of_algEquiv_pi_matrix [∀ i, NeZero (d i)]
    [∀ i, Nontrivial (D i)] : Nat.card ι ≤ Module.finrank k A := by
  rcases finite_or_infinite ι with hι | hι
  swap
  · simp [Nat.card_eq_zero_of_infinite]
  have : Fintype ι := Fintype.ofFinite ι
  rw [finrank_eq_sum_sq_finrank k e, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun i _ => ?_
  have := finiteDimensional_of_algEquiv_pi_matrix k e i
  exact Nat.one_le_iff_ne_zero.mpr <| Nat.mul_ne_zero (pow_ne_zero 2 (NeZero.ne (d i)))
    (Module.finrank_pos (R := k) (M := D i)).ne'

end Bounds

/-! ### Separability of the centers of the coefficients -/

/-- **The coefficients of a presentation inherit a separable center.** If `A` is presented as a
product of matrix algebras over `k`-algebras `D i` and the center of `A` is a separable
`k`-algebra, then so is the center of `D i` whenever the `i`-th block is nonzero; no other block
plays any part. A central element `z` of `D i` gives the central element of the product that is
the scalar matrix `z` in the `i`-th factor and `0` in the others, and the minimal polynomial over
`k` of this element annihilates its `i`-th component, the scalar matrix `z`. -/
theorem isSeparable_center_of_algEquiv_pi_matrix [Algebra.IsSeparable k (Subalgebra.center k A)]
    (e : A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) (i : ι) [NeZero (d i)] :
    Algebra.IsSeparable k (Subalgebra.center k (D i)) := by
  classical
  refine Subalgebra.isSeparable_iff.mpr fun z hz ↦ ?_
  let x : Π j, Matrix (Fin (d j)) (Fin (d j)) (D j) := Pi.single i (Matrix.scalar _ z)
  have hx : x ∈ Set.center (Π j, Matrix (Fin (d j)) (Fin (d j)) (D j)) := by
    rw [Set.center_pi, Set.mem_univ_pi]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp only [x, Pi.single_eq_same]
      rw [Matrix.center_eq_scalar_image]
      exact ⟨z, Semigroup.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hz), rfl⟩
    · simp only [x, Pi.single_eq_of_ne hj]
      exact Set.zero_mem_center
  have hsep : IsSeparable k x := e.symm.isSeparable_iff.mp <| Subalgebra.isSeparable_iff.mp ‹_› _ <|
    Subalgebra.mem_center_iff.mpr <| Semigroup.mem_center_iff.mp <|
      (MulEquivClass.apply_mem_center_iff e.symm).mpr hx
  -- Projecting to the `i`-th factor keeps separability.
  have hsep_i : IsSeparable k (Matrix.scalarAlgHom (Fin (d i)) k z) := by
    have hxi : Pi.evalAlgHom k _ i x = Matrix.scalarAlgHom (Fin (d i)) k z := by simp [x]
    rw [← hxi]
    exact hsep.algHom _
  exact (isSeparable_map_iff _ fun _ _ h ↦ Matrix.scalar_inj.mp h).mp hsep_i

end Presentation

end Field

section piLeftMatrixEquiv

open scoped TensorProduct

variable {R : Type*} {ι : Type*} {A : ι → Type*} {B : Type*} [CommSemiring R]
  [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)] [Semiring B] [Algebra R B]
  [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Matrix splittings over the factors of a finite product assemble to one over the product.**
Given `A i`-algebra isomorphisms `A i ⊗[R] B ≃ₐ[A i] Matrix n n (A i)`, this is the
`(∀ i, A i)`-algebra isomorphism `(∀ i, A i) ⊗[R] B ≃ₐ[∀ i, A i] Matrix n n (∀ i, A i)`
whose entry `(j, k)` in coordinate `i` is that of `e i` (`piLeftMatrixEquiv_apply`). -/
def piLeftMatrixEquiv (e : ∀ i, A i ⊗[R] B ≃ₐ[A i] Matrix n n (A i)) :
    (∀ i, A i) ⊗[R] B ≃ₐ[∀ i, A i] Matrix n n (∀ i, A i) :=
  AlgEquiv.ofCommutes (e := ((Algebra.TensorProduct.piLeft R A B).toRingEquiv.trans
      (RingEquiv.piCongrRight fun i ↦ (e i).toRingEquiv)).trans Matrix.piRingEquiv.symm)
    fun a ↦ by
      ext j k i
      have h := (e i).commutes (a i)
      simp only [_root_.Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply] at h
      simp [_root_.Algebra.TensorProduct.algebraMap_apply, h, Matrix.algebraMap_matrix_apply,
        apply_ite (fun f : ∀ i, A i ↦ f i)]

/-- Entry `(j, k)` of `piLeftMatrixEquiv e x` in coordinate `i` is entry `(j, k)` of the image
under `e i` of the `i`-th component of `x`. -/
@[simp]
theorem piLeftMatrixEquiv_apply (e : ∀ i, A i ⊗[R] B ≃ₐ[A i] Matrix n n (A i))
    (x : (∀ i, A i) ⊗[R] B) (j k : n) (i : ι) :
    piLeftMatrixEquiv e x j k i = e i (Algebra.TensorProduct.piLeft R A B x i) j k := by
  simp [piLeftMatrixEquiv]

/-- The inverse of `piLeftMatrixEquiv e` sends a matrix `M` over the product to the preimage
under `piLeft` of the family whose `i`-th member is the preimage under `e i` of the `i`-th
coordinate matrix `M.map fun x ↦ x i`. It is not a simp lemma, so that `simp` can cancel
`piLeftMatrixEquiv e ((piLeftMatrixEquiv e).symm M)`. -/
theorem piLeftMatrixEquiv_symm_apply (e : ∀ i, A i ⊗[R] B ≃ₐ[A i] Matrix n n (A i))
    (M : Matrix n n (∀ i, A i)) :
    (piLeftMatrixEquiv e).symm M =
      (Algebra.TensorProduct.piLeft R A B).symm fun i ↦ (e i).symm (M.map fun x ↦ x i) := by
  rw [AlgEquiv.symm_apply_eq]
  ext j k i
  rw [piLeftMatrixEquiv_apply, AlgEquiv.apply_symm_apply]
  simp

end piLeftMatrixEquiv

end TauCeti

namespace Matrix

section Blocks

variable {R ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]

/-- A product of matrix algebras over a nontrivial commutative semiring is commutative exactly when
every block has size at most one. -/
theorem forall_pi_mul_comm_iff_forall_subsingleton [CommSemiring R] [Nontrivial R] :
    (∀ a b : Π i, Matrix (d i) (d i) R, a * b = b * a) ↔ ∀ i, Subsingleton (d i) := by
  classical
  refine ⟨fun h i ↦ ⟨fun p q ↦ by_contra fun hpq ↦ ?_⟩, fun h a b ↦ ?_⟩
  · have h' := congrFun (h (Pi.single i (single p q 1)) (Pi.single i (single q q 1))) i
    simpa [single_mul_single_of_ne _ _ _ _ (Ne.symm hpq), single_apply_of_row_ne (Ne.symm hpq)]
      using congrFun₂ h' p q
  · ext i p q
    obtain rfl := Subsingleton.elim p q
    simp only [Pi.mul_apply, Matrix.mul_apply, Fintype.sum_subsingleton _ p, mul_comm]

/-- If a finite product of matrix algebras over a nontrivial semiring embeds in the `n × n` matrices
over a field, then the block sizes add up to at most `n`. The embedding need not preserve the
unit. -/
theorem sum_card_le_card_of_injective [NonAssocSemiring R] [Nontrivial R] [Fintype ι]
    {K n F : Type*} [Field K] [Fintype n] [FunLike F (Π i, Matrix (d i) (d i) R) (Matrix n n K)]
    [NonUnitalRingHomClass F (Π i, Matrix (d i) (d i) R) (Matrix n n K)] (f : F)
    (hf : Function.Injective f) : ∑ i, Fintype.card (d i) ≤ Fintype.card n := by
  classical
  -- The images of the diagonal matrix units are nonzero orthogonal idempotents.
  have he : OrthogonalIdempotents fun x : Σ i, d i ↦
      f (Pi.single x.1 (single x.2 x.2 (1 : R))) := by
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [IsIdempotentElem, ← map_mul, ← Pi.single_mul, single_mul_single_same, one_mul]
    · obtain ⟨i, p⟩ := x
      obtain ⟨j, q⟩ := y
      rw [← map_mul]
      refine (congrArg f ?_).trans (map_zero f)
      obtain rfl | hij := eq_or_ne i j
      · have hpq : p ≠ q := fun h ↦ hxy (by rw [h])
        rw [← Pi.single_mul, single_mul_single_of_ne _ _ _ _ hpq, Pi.single_zero]
      · ext k : 1
        obtain rfl | hk := eq_or_ne k i
        · simp [Pi.single_eq_of_ne hij]
        · simp [Pi.single_eq_of_ne hk]
  simpa using OrthogonalIdempotents.card_le_card he fun x h0 ↦ by
    have h1 := congrFun (hf (h0.trans (map_zero f).symm)) x.1
    simpa using congrFun₂ h1 x.2 x.2

end Blocks

section MatrixUnits

variable {R ι : Type*} [Semiring R] [DecidableEq ι] {m : ι → Type*} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)]

/-- The matrix unit `E_{a c}` of the `i`th factor times an element `y` of a product of matrix
algebras is the combination of the matrix units `E_{a b}` with coefficients the row `c` of `y i`. -/
theorem piSingle_single_mul_eq_sum (y : ∀ i, Matrix (m i) (m i) R) (i : ι) (a c : m i) :
    (Pi.single i (single a c (1 : R)) : ∀ i, Matrix (m i) (m i) R) * y =
      ∑ b, y i c b • Pi.single i (single a b (1 : R)) := by
  ext j p q
  rcases eq_or_ne j i with rfl | hj
  · by_cases hp : a = p <;>
      simp [Matrix.mul_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.single_apply, hp]
  · simp [Finset.sum_apply, Matrix.sum_apply, hj]

/-- The diagonal matrix units of all the factors sum to one. -/
theorem sum_piSingle_single_eq_one [Fintype ι] :
    ∑ i, ∑ a, (Pi.single i (single a a (1 : R)) : ∀ i, Matrix (m i) (m i) R) = 1 := by
  calc _ = ∑ i, Pi.single i (∑ a, single a a (1 : R)) :=
        Finset.sum_congr rfl fun i _ ↦
          (map_sum (AddMonoidHom.single (fun i ↦ Matrix (m i) (m i) R) i) _ _).symm
    _ = 1 := by
        simp_rw [Matrix.sum_single_one]
        exact Finset.univ_sum_single (1 : ∀ i, Matrix (m i) (m i) R)

end MatrixUnits

section NonemptyExtend

variable (R : Type*) {ι : Type*} (d : ι → Type*) [CommSemiring R] [∀ i, Fintype (d i)]
  [∀ i, DecidableEq (d i)]

open scoped Classical in
/-- Extension by zero from the nonempty blocks `{i // Nonempty (d i)}` to all blocks `ι`
as an `R`-algebra homomorphism. -/
noncomputable def piMatrixNonemptyExtend :
    (Π i : {i : ι // Nonempty (d i)}, Matrix (d i.val) (d i.val) R) →ₐ[R]
      Π i : ι, Matrix (d i) (d i) R :=
  AlgHom.pi fun i ↦
    if h : Nonempty (d i) then
      Pi.evalAlgHom R (fun j : {j : ι // Nonempty (d j)} ↦ Matrix (d j.val) (d j.val) R) ⟨i, h⟩
    else
      haveI : IsEmpty (d i) := not_nonempty_iff.mp h
      default

variable {R d}

/-- Evaluating `piMatrixNonemptyExtend` at a nonempty block `i` recovers `z ⟨i, h⟩`. -/
@[simp]
theorem piMatrixNonemptyExtend_apply_of_nonempty
    (z : Π i : {i : ι // Nonempty (d i)}, Matrix (d i.val) (d i.val) R)
    {i : ι} (h : Nonempty (d i)) :
    piMatrixNonemptyExtend R d z i = z ⟨i, h⟩ := by
  simp [piMatrixNonemptyExtend, h]

/-- `piMatrixNonemptyExtend` maps `Pi.single i x` on a nonempty block `i` to `Pi.single i.val x`. -/
@[simp]
theorem piMatrixNonemptyExtend_single [DecidableEq ι] (i : {i : ι // Nonempty (d i)})
    (x : Matrix (d i.val) (d i.val) R) :
    piMatrixNonemptyExtend R d (Pi.single i x) = Pi.single i.val x := by
  rcases i with ⟨i, hi⟩
  ext j a c
  rw [piMatrixNonemptyExtend_apply_of_nonempty _ ⟨a⟩]
  by_cases hji : j = i
  · subst hji; simp
  · have hne : (⟨j, ⟨a⟩⟩ : {i : ι // Nonempty (d i)}) ≠ ⟨i, hi⟩ :=
      fun h ↦ hji (congrArg Subtype.val h)
    simp [hne, hji]

/-- Restricting `z` to the nonempty blocks and extending back recovers `z`. -/
@[simp]
theorem piMatrixNonemptyExtend_restrict (z : Π i, Matrix (d i) (d i) R) :
    piMatrixNonemptyExtend R d (fun i ↦ z i.val) = z := by
  ext i a c
  rw [piMatrixNonemptyExtend_apply_of_nonempty _ ⟨a⟩]

end NonemptyExtend

section NonemptyEquiv

variable (R : Type*) {ι : Type*} (d : ι → Type*) [CommSemiring R] [∀ i, Fintype (d i)]

open scoped Classical in
/-- Restriction to the nonempty blocks is an algebra equivalence: a matrix on an empty
index type is unique, so extending by zero recovers the original family. -/
noncomputable def piMatrixNonemptyAlgEquiv :
    (Π i, Matrix (d i) (d i) R) ≃ₐ[R]
      Π i : {i : ι // Nonempty (d i)}, Matrix (d i.val) (d i.val) R where
  toFun z i := z i.val
  invFun := piMatrixNonemptyExtend R d
  left_inv := piMatrixNonemptyExtend_restrict
  right_inv z := funext fun i ↦ piMatrixNonemptyExtend_apply_of_nonempty z i.property
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

variable {R d}

/-- Restriction preserves each nonempty block. -/
@[simp]
theorem piMatrixNonemptyAlgEquiv_apply (z : Π i, Matrix (d i) (d i) R)
    (i : {i : ι // Nonempty (d i)}) :
    piMatrixNonemptyAlgEquiv R d z i = z i.val :=
  (rfl)

/-- The inverse of restriction recovers the given matrix at each nonempty block. -/
@[simp]
theorem piMatrixNonemptyAlgEquiv_symm_apply_coe
    (z : Π i : {i : ι // Nonempty (d i)}, Matrix (d i.val) (d i.val) R)
    (i : {i : ι // Nonempty (d i)}) :
    (piMatrixNonemptyAlgEquiv R d).symm z i.val = z i := by
  simpa only [piMatrixNonemptyAlgEquiv_apply] using
    congrFun ((piMatrixNonemptyAlgEquiv R d).apply_symm_apply z) i

/-- The inverse is extension by zero. Leave this untagged so `simp` can cancel the equivalence
with its inverse before evaluating individual blocks. -/
theorem piMatrixNonemptyAlgEquiv_symm_apply [∀ i, DecidableEq (d i)]
    (z : Π i : {i : ι // Nonempty (d i)}, Matrix (d i.val) (d i.val) R) :
    (piMatrixNonemptyAlgEquiv R d).symm z = piMatrixNonemptyExtend R d z := by
  rw [AlgEquiv.symm_apply_eq]
  funext i
  rw [piMatrixNonemptyAlgEquiv_apply, piMatrixNonemptyExtend_apply_of_nonempty z i.property]

end NonemptyEquiv

section Intertwiner

variable {R ι N n : Type*} {d : ι → Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [Fintype N] [Fintype n] {F F' : Type*}
  [FunLike F (Π i, Matrix (d i) (d i) R) (Matrix N N R)]
  [FunLike F' (Π i, Matrix (d i) (d i) R) (Matrix n n R)]

/-- The matrix `∑ i, ∑ a : d i, f (E^i_{a, b i}) * U i * f' (E^i_{b i, a})` constructed from
two maps `f` and `f'` out of `Π i, M_{d i}(R)`. When `f` and `f'` are non-unital algebra
homomorphisms over a commutative semiring, it intertwines `f` and `f'`
(see `mul_piMatrixIntertwiner`). -/
def piMatrixIntertwiner (f : F) (f' : F') (b : ∀ i, d i) (U : ι → Matrix N n R) :
    Matrix N n R :=
  ∑ i, ∑ a : d i,
    f (Pi.single i (single a (b i) 1)) * U i * f' (Pi.single i (single (b i) a 1))

/-- Defining equation of `piMatrixIntertwiner`. -/
theorem piMatrixIntertwiner_def (f : F) (f' : F') (b : ∀ i, d i) (U : ι → Matrix N n R) :
    piMatrixIntertwiner f f' b U =
      ∑ i, ∑ a : d i,
        f (Pi.single i (single a (b i) 1)) * U i * f' (Pi.single i (single (b i) a 1)) :=
  (rfl)

/-- Multiplying `piMatrixIntertwiner f f' b U` on the right by `f' (E^i_{a, c})`. -/
@[simp]
theorem piMatrixIntertwiner_mul_map_single
    [MulHomClass F' (Π i, Matrix (d i) (d i) R) (Matrix n n R)]
    [ZeroHomClass F' (Π i, Matrix (d i) (d i) R) (Matrix n n R)]
    (f : F) (f' : F') (b : ∀ i, d i) (U : ι → Matrix N n R) (i : ι) (a c : d i) :
    piMatrixIntertwiner f f' b U * f' (Pi.single i (single a c 1)) =
      f (Pi.single i (single a (b i) 1)) * U i * f' (Pi.single i (single (b i) c 1)) := by
  simp only [piMatrixIntertwiner_def, Matrix.sum_mul, Matrix.mul_assoc, ← map_mul]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single a]
    · simp [← Pi.single_mul]
    · intro x hxa; rw [← Pi.single_mul, single_mul_single_of_ne _ _ _ _ hxa]; simp
  · intro j hji
    have hmul (x : d j) : (Pi.single j (single (b j) x (1 : R)) : Π k, Matrix (d k) (d k) R) *
        Pi.single i (single a c 1) = 0 := by
      ext k r s; by_cases hk : k = i <;> simp [hk, hji]
    simp [hmul]

/-- Multiplying `piMatrixIntertwiner f f' b U` on the left by `f (E^i_{a, c})`. -/
@[simp]
theorem map_single_mul_piMatrixIntertwiner
    [MulHomClass F (Π i, Matrix (d i) (d i) R) (Matrix N N R)]
    [ZeroHomClass F (Π i, Matrix (d i) (d i) R) (Matrix N N R)]
    (f : F) (f' : F') (b : ∀ i, d i) (U : ι → Matrix N n R) (i : ι) (a c : d i) :
    f (Pi.single i (single a c 1)) * piMatrixIntertwiner f f' b U =
      f (Pi.single i (single a (b i) 1)) * U i * f' (Pi.single i (single (b i) c 1)) := by
  simp only [piMatrixIntertwiner_def, Matrix.mul_sum, ← Matrix.mul_assoc, ← map_mul]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single c]
    · simp [← Pi.single_mul]
    · intro x hxc; rw [← Pi.single_mul, single_mul_single_of_ne _ _ _ _ hxc.symm]; simp
  · intro j hji
    have hmul (x : d j) : (Pi.single i (single a c (1 : R)) : Π k, Matrix (d k) (d k) R) *
        Pi.single j (single x (b j) 1) = 0 := by
      ext k r s; by_cases hk : k = j <;> simp [hk, hji.symm]
    simp [hmul]

/-- The product of two opposite `piMatrixIntertwiner`s collapses to a blockwise sum. -/
theorem piMatrixIntertwiner_mul_piMatrixIntertwiner
    [MulHomClass F (Π i, Matrix (d i) (d i) R) (Matrix N N R)]
    [ZeroHomClass F (Π i, Matrix (d i) (d i) R) (Matrix N N R)]
    (f : F) (f' : F') (b : ∀ i, d i) (U' : ι → Matrix n N R) (U : ι → Matrix N n R) :
    piMatrixIntertwiner f' f b U' * piMatrixIntertwiner f f' b U =
      ∑ i, ∑ a : d i, f' (Pi.single i (single a (b i) 1)) *
        (U' i * f (Pi.single i (single (b i) (b i) 1)) * U i) *
        f' (Pi.single i (single (b i) a 1)) := by
  conv_lhs => rw [piMatrixIntertwiner_def]
  simp only [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, map_single_mul_piMatrixIntertwiner]
  simp [Matrix.mul_assoc]

end Intertwiner

/-- `piMatrixIntertwiner f f' b U` intertwines `f` and `f'` on `Π i, M_{d i}(R)`. -/
theorem mul_piMatrixIntertwiner {R ι N n : Type*} {d : ι → Type*}
    [CommSemiring R] [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [Fintype N] [Fintype n] {F F' : Type*}
    [FunLike F (Π i, Matrix (d i) (d i) R) (Matrix N N R)]
    [NonUnitalAlgHomClass F R (Π i, Matrix (d i) (d i) R) (Matrix N N R)]
    [FunLike F' (Π i, Matrix (d i) (d i) R) (Matrix n n R)]
    [NonUnitalAlgHomClass F' R (Π i, Matrix (d i) (d i) R) (Matrix n n R)]
    (f : F) (f' : F') (b : ∀ i, d i) (U : ι → Matrix N n R) (z : Π i, Matrix (d i) (d i) R) :
    f z * piMatrixIntertwiner f f' b U = piMatrixIntertwiner f f' b U * f' z := by
  conv_lhs => rw [piMatrix_eq_sum_single z]
  conv_rhs => rw [piMatrix_eq_sum_single z]
  simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    map_single_mul_piMatrixIntertwiner, piMatrixIntertwiner_mul_map_single]

end Matrix
