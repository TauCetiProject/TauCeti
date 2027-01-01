/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.QuotientRing
import TauCeti.Algebra.Ring.Parity
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
-- Non-public: the general linear version of `vecMul_eq_iff_eq_vecMul_inv` is used only in a proof.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Special linear groups: reduction, centers, and coordinate descriptions

The natural reduction map `SL(n, ℤ) → SL(n, ℤ/dℤ)` is surjective for every finite matrix size.
For `SL₂` it is jointly surjective at two coprime moduli by the Chinese remainder theorem.
For `n` of even cardinality, scalar extension `SL(n, R) → SL(n, S)` commutes with negation, and
the base-change map `SL(n, R) → GL(n, S)` commutes with negation, sending `-I` to `-I`. Basic
coordinate descriptions for `SL₂` and its image under `mapGL` are also recorded here for
downstream matrix computations, together with what the determinant says about a matrix with a
prescribed bottom row `(c, d)`: it is the Bézout relation `a d - b c = 1` for the top row
`(a, b)`.

`mem_center_iff_eq_one_or_eq_neg_one` pins down `±I` itself, which is what the base-change
statement moves around:
over a commutative ring without zero divisors the centre of `SL₂` is exactly `{±I}`, the
scalar form Mathlib gives having no other square roots of `1` to offer.

The general positive-size center is identified with the corresponding roots-of-unity group by
specializing Mathlib's finite-index-type equivalence to `Fin n`.
In size two, `zero_zero_smul_eq_of_div_mem_center` shows that rescaling a matrix by its
top-left entry is invariant under central scalars, and `mem_center_of_zero_zero_smul_eq_one`
detects central matrices when that rescaling gives the identity.

For any finite index type `ι`, the kernel of reduction `SL(ι, ℤ) → SL(ι, ℤ/Nℤ)`, the principal
congruence subgroup of level `N`, is described entrywise: it consists of the matrices congruent
to the identity modulo `N`. The same description holds for reduction `SL(ι, A) → SL(ι, A ⧸ I)`
modulo an ideal of a commutative ring.

Surjectivity follows from `Ideal.specialLinearGroup_map_quotientMk_surjective` and Mathlib’s
`Int.quotientSpanNatEquivZMod`. The original `SL₂` proof was ported from the AINTLIB
`LeanModularForms` project
(`LeanModularForms/HeckeRIngs/GLn/SL2Surjection.lean`, Chris Birkbeck). It realizes every unit of
`ZMod N` as the lower-right entry of a matrix in `Γ₀(N)`, providing the lifts used to define
diamond operators.

The two-modulus form generalizes an ad-hoc instance from the same project at commit
`2baa76f742bdb4fb8ee323fabba41203bd390e08` (Apache-2.0):
`LeanModularForms/StrongMultiplicityOne/DescentCosets.lean` proves `descendExtraGamma_exists`
for the single coprime pair `(p, N / p)`. The statement here is the general coprime pair, and the
proof is independent of the source's.

## Main results

* `Matrix.SpecialLinearGroup.mulVec_dotProduct_adjugate_transpose_mulVec`: the standard and dual
  actions preserve the dot product. The reversed pairing is
  `Matrix.SpecialLinearGroup.adjugate_transpose_mulVec_dotProduct_mulVec`.
* `Matrix.SpecialLinearGroup.adjugate_transpose_adjugate_transpose`: the inverse transpose
  is involutive.
* `Matrix.SpecialLinearGroup.map_intCast_zmod_surjective`: surjective reduction in every finite
  size.
  `Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective` is the two-modulus form for `SL₂`:
  reductions prescribed at coprime `d` and `d'` are realized by one integral matrix.
* `Matrix.SpecialLinearGroup.chineseRemainder`: the Chinese remainder isomorphism
  `SL(n, ℤ/dd') ≃* SL(n, ℤ/d) × SL(n, ℤ/d')` for coprime `d` and `d'`, and
  `Matrix.SpecialLinearGroup.chineseRemainder_map_intCast`: it sends the reduction modulo `d * d'`
  of an integral matrix to the pair of its reductions.
  `Matrix.SpecialLinearGroup.fst_chineseRemainder` and
  `Matrix.SpecialLinearGroup.snd_chineseRemainder` give its two components as reductions modulo
  `d` and `d'`, and `Matrix.SpecialLinearGroup.chineseRemainder_symm_apply_coe` computes its
  inverse entrywise.
* `Matrix.SpecialLinearGroup.mem_ker_map_iff`, `Matrix.SpecialLinearGroup.ker_map_mono`: an
  element of `SL(ι, R)` lies in the kernel of base change along `f : R →+* S` iff it is congruent
  to the identity modulo `RingHom.ker f` entrywise, and these kernels grow with `RingHom.ker f`.
* `Matrix.SpecialLinearGroup.mem_ker_map_intCast_zmod_iff`: an element of `SL(ι, ℤ)` lies in
  the kernel of reduction modulo `N` iff it is congruent to the identity modulo `N` entrywise.
* `Matrix.SpecialLinearGroup.mem_ker_map_quotientMk_iff`,
  `Matrix.SpecialLinearGroup.ker_map_quotientMk_mono`: the same entrywise description modulo an
  ideal `I`, and monotonicity of these kernels in `I`.
  `Matrix.SpecialLinearGroup.kerMap` is the homomorphism between these kernels induced by a ring
  homomorphism carrying one ideal into the other.
  `Matrix.SpecialLinearGroup.apply_mem_of_mem_ker_map_quotientMk` and
  `Matrix.SpecialLinearGroup.apply_self_sub_one_mem_of_mem_ker_map_quotientMk` read off the
  off-diagonal and diagonal entries.
* `Matrix.SpecialLinearGroup.toGL_mem_ker_map_iff`, `Matrix.SpecialLinearGroup.kerMapToGL`:
  `toGL` identifies the kernel of base change on `SL(ι, -)` with its preimage of the kernel of
  base change on `GL ι`, and restricts to a homomorphism between these kernels.
* `Matrix.SpecialLinearGroup.ker_map_quotientMk_bot` and
  `Matrix.SpecialLinearGroup.ker_map_quotientMk_top`: the kernels at the zero and unit ideals are
  trivial and full, respectively.
* `RingEquiv.map_specialLinearGroup_ker_map_quotientMk`: a ring isomorphism carries the kernel
  at `I` to the kernel at `I.map e`. The induced isomorphism on special linear groups over the
  quotient rings is `Matrix.SpecialLinearGroup.mapEquiv` of Mathlib's `Ideal.quotientEquiv`.
* `Matrix.SpecialLinearGroup.map_injective` and `Matrix.SpecialLinearGroup.mem_range_map_iff`:
  along an injective ring hom, base change is injective and its range is described entrywise.
* `Matrix.SpecialLinearGroup.comap_toGL_range_map`: along any ring hom `R →+* S`, the image of
  `SL(n, R)` is the intersection of `SL(n, S)` with the image of `GL(n, R)`.
* `Matrix.SpecialLinearGroup.map_neg`, `Matrix.SpecialLinearGroup.map_neg_one`, and
  `Matrix.SpecialLinearGroup.map_zpowers_neg_one`: for `n` of even cardinality,
  `map f (-g) = -map f g`, `map f (-1) = -1`, and
  `(Subgroup.zpowers (-1)).map (map f) = Subgroup.zpowers (-1)`.
* `Matrix.SpecialLinearGroup.mapGL_neg` and `Matrix.SpecialLinearGroup.mapGL_neg_one`:
  `mapGL S (-g) = -mapGL S g`, in particular `mapGL S (-1) = -1`.
* `Matrix.SpecialLinearGroup.toGL_neg_one`, `Matrix.SpecialLinearGroup.neg_one_eq_one_iff` and
  `Matrix.SpecialLinearGroup.neg_one_eq_one_iff_dvd_two`: `-I` of `SL(n, R)` is `-I` of
  `GL(n, R)`, and it equals `I` exactly when `-1 = 1` in `R`; in `SL(2, ℤ/Nℤ)`, when `N ∣ 2`.
  `Matrix.SpecialLinearGroup.neg_one_eq_one_iff_two_mem` is the form modulo an ideal: in
  `SL(n, R ⧸ I)`, when `2 ∈ I`.
* `Matrix.SpecialLinearGroup.toGL_neg`: likewise `toGL (-g) = -toGL g`.
* `Matrix.SpecialLinearGroup.vecMul_eq_iff_eq_vecMul_inv`: right multiplication of row vectors
  by `g` is inverted by `g⁻¹`.
* `Matrix.SpecialLinearGroup.vecMul_bijective`: it is a bijection of `n → R`.
* `Matrix.SpecialLinearGroup.prod_comp_vecMul` and `Matrix.SpecialLinearGroup.sum_comp_vecMul`:
  over a finite ring, this right multiplication leaves products and sums over all row vectors
  unchanged.
* `Matrix.SpecialLinearGroup.vecMul_map_mul` and
  `Matrix.SpecialLinearGroup.vecMul_map_inv_vecMul_map`: through a ring hom of the entries,
  the right action on row vectors composes as a right action, and `g⁻¹` is undone by `g`.
* `Matrix.SpecialLinearGroup.intCast_comp_vecCons_eq_zsmul_vecMul_inv`: the bottom row of
  `γ⁻¹` for `γ = [a, b; c, d] ∈ SL₂(ℤ)` is `(-c, a)`, in any commutative ring; and
  `Matrix.SpecialLinearGroup.neg_vecMul_inv`: replacing `γ` by `-γ` negates `v ᵥ* γ⁻¹`.
* `Matrix.SpecialLinearGroup.vecMul_inv_apply_zero` and
  `Matrix.SpecialLinearGroup.vecMul_inv_apply_one`: the coordinates of `x ᵥ* γ⁻¹` for
  `γ ∈ SL₂(R)` in terms of those of `x` and `γ`.
* `Matrix.SpecialLinearGroup` is countable when its coefficient ring is.
* `Matrix.SpecialLinearGroup.coe_ne_zero`: a square matrix of determinant one over a nontrivial
  ring, indexed by a nonempty type, is nonzero.
* `Matrix.SpecialLinearGroup.coe_mul_coe_inv` and `Matrix.SpecialLinearGroup.coe_inv_mul_coe`:
  an element of `SL(n, R)` and its inverse multiply to `1` as matrices.
* `Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one`: the determinant-one identity in
  coordinates, with `intCast_fin_two_mul_sub_mul_eq_one` its cast from `SL₂(ℤ)` to any
  nonassociative ring. So the vector `(d, -b)` of `[[a, b], [c, d]] ∈ SL₂(ℤ)` stays nonzero in any
  nontrivial ring
  (`Matrix.SpecialLinearGroup.intCast_vecCons_apply_one_one_neg_apply_zero_one_ne_zero`).
* `Matrix.SpecialLinearGroup.mul_inv_apply_one_zero` and
  `Matrix.SpecialLinearGroup.inv_mul_apply_zero_one`: the lower-left entry of `g * h⁻¹` and the
  upper-right entry of `g⁻¹ * h` in `SL₂(R)`, as two-by-two determinants.
* `Matrix.SpecialLinearGroup.vecMul_symplectic`: right multiplication of row vectors by
  `g ∈ SL₂(R)` preserves the symplectic form `(u, v) ↦ u₁ v₀ - u₀ v₁`.
* `Matrix.SpecialLinearGroup.odd_apply_one_of_even_apply_zero`: in a row of an element of
  `SL₂(ℤ)` with even first entry, the second entry is odd.
* `Matrix.SpecialLinearGroup.coe_GL_eq_mapGL`: the coercion of `SL(n, ℤ)` into `GL(n, S)` is
  `mapGL S`.
* `Matrix.SpecialLinearGroup.coe_mapGL_int`: the matrix of `mapGL S` on `SL(n, ℤ)` is the
  entrywise integer cast.
* `Matrix.SpecialLinearGroup.coe_mapGL_fin_two`: the entrywise matrix of `mapGL S` on `SL₂(R)`,
  with `coe_mapGL_int_rat_fin_two` its `ℤ`-to-`ℚ` specialization.
* `Matrix.SpecialLinearGroup.mul_sub_mul_eq_one_of_lowerRow`: a bottom row `(c, d)` of an
  `SL₂(R)` matrix over a commutative ring gives the Bézout relation `a d - b c = 1` for its top
  row `(a, b)`.
* `Matrix.SpecialLinearGroup.apply_zero_zero_mul_apply_one_one_of_apply_one_zero_eq_zero`: an
  upper triangular `(a b; 0 d)` in `SL₂(R)` has `a d = 1`.
* `Matrix.SpecialLinearGroup.apply_zero_zero_ne_zero_of_apply_one_zero_eq_zero` and
  `Matrix.SpecialLinearGroup.apply_one_one_ne_zero_of_apply_one_zero_eq_zero`: over a nontrivial
  ring, both diagonal entries of such a matrix are nonzero.
* `Matrix.SpecialLinearGroup.centerMulEquivRootsOfUnityFin`: the center of `SL(Fin n, A)` is
  `rootsOfUnity n A` when `0 < n`.
* `Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one` and
  `Matrix.SpecialLinearGroup.center_eq_zpowers_neg_one`: the centre of `SL₂` is `{±I}`, i.e.
  `Subgroup.zpowers (-1)`, when `R` has no zero divisors.
* `Matrix.SpecialLinearGroup.neg_one_ne_one_of_neZero_two`: `-I ≠ I` in `SL(n, R)` when
  `(2 : R) ≠ 0`, for `n` nonempty of even cardinality.
* `Matrix.SpecialLinearGroup.not_exists_isComplement'_center`: over any commutative ring `R` with
  `(2 : R) ≠ 0`, the centre of `SL₂(R)` admits no complement in `SL₂(R)`.
* `Matrix.SpecialLinearGroup.finite_center`: the centre of `SL(n, R)` is finite when `R` has no
  zero divisors.
* `Matrix.SpecialLinearGroup.card_center_dvd`: the order of the centre of `SL(n, R)` divides `n`
  when `R` has no zero divisors.
* `Matrix.SpecialLinearGroup.card_center_le_two`: the centre of `SL₂` has order at most two.
* `Matrix.SpecialLinearGroup.card_center_eq_two` and
  `Matrix.SpecialLinearGroup.card_center_eq_two_of_neZero`: it has order exactly two when
  `-I ≠ I`, equivalently when `(2 : R) ≠ 0`.
* `Matrix.SpecialLinearGroup.center_le_iff_neg_one_mem`: a subgroup of `SL₂` contains the centre
  exactly when it contains `-I`.
* `Matrix.SpecialLinearGroup.center_le_range_map_intCast`: the centre of `SL₂(R)` lies in the
  image of `SL₂(ℤ)`.
* `Matrix.SpecialLinearGroup.index_eq_two_mul_index_withCenter_of_neg_one_notMem` and
  `Matrix.SpecialLinearGroup.relIndex_withCenter_eq_two_of_neg_one_notMem`: when `-I ∉ Γ`,
  `[SL₂(R) : Γ] = 2 · [SL₂(R) : ±Γ]`.
* `Matrix.SpecialLinearGroup.disjoint_center_iff_neg_one_notMem`: the simp-normal form of the
  `= 1` case, `Disjoint (center _) Γ ↔ -I ∉ Γ`.
* `Matrix.SpecialLinearGroup.card_center_subgroupOf_eq_two_iff` and
  `Matrix.SpecialLinearGroup.card_center_subgroupOf_eq_one_iff`: for a subgroup `Γ ≤ SL₂`, the
  part of the centre that `Γ` contains has order `2` exactly when `-I ∈ Γ` and `1` exactly when
  it does not — both under `-1 ≠ 1`, which fails exactly when `(2 : R) = 0`.
* `Matrix.SpecialLinearGroup.card_center_subgroupOf_eq_one_or_two`: that order is `1` or `2`,
  needing no hypothesis beyond `NoZeroDivisors R`.

## References

* Shimura, *Introduction to the arithmetic theory of automorphic functions*, §1.6
* Serre, *A course in arithmetic*, Ch. VII
-/

public section

open Matrix

open scoped MatrixGroups

variable {d : ℕ}

namespace Matrix.SpecialLinearGroup

section Adjugate

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The standard and dual actions of a special linear matrix preserve the dot product. -/
@[simp] theorem mulVec_dotProduct_adjugate_transpose_mulVec (A : SpecialLinearGroup ι R)
    (u w : ι → R) : A.val *ᵥ u ⬝ᵥ A.val.adjugateᵀ *ᵥ w = u ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, adjugate_mul, A.det_coe, one_smul,
    one_mulVec]

/-- The dual and standard actions preserve the dot product in the opposite order. -/
@[simp] theorem adjugate_transpose_mulVec_dotProduct_mulVec (A : SpecialLinearGroup ι R)
    (u w : ι → R) : A.val.adjugateᵀ *ᵥ u ⬝ᵥ A.val *ᵥ w = u ⬝ᵥ w := by
  rw [dotProduct_comm, A.mulVec_dotProduct_adjugate_transpose_mulVec, dotProduct_comm]

/-- Taking the transpose of the adjugate twice fixes a special linear matrix. -/
@[simp] theorem adjugate_transpose_adjugate_transpose (A : SpecialLinearGroup ι R) :
    A.val.adjugateᵀ.adjugateᵀ = A.val := by
  rw [adjugate_transpose, transpose_transpose, ← A.coe_inv, ← coe_inv, inv_inv]

end Adjugate

/-- Extending scalars from ℤ commutes with the action on column vectors. -/
theorem cast_mulVec {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : SpecialLinearGroup n ℤ) (v : n → ℤ) :
    (fun t ↦ (((M : Matrix n n ℤ) *ᵥ v) t : R)) =
      ((M : SpecialLinearGroup n R) : Matrix n n R) *ᵥ (fun t ↦ (v t : R)) :=
  funext ((Int.castRingHom R).map_mulVec (M : Matrix n n ℤ) v)

/-- **`SL(n, R)` is countable when the coefficient ring is**, the index type being finite. -/
instance {R : Type*} [CommRing R] [Countable R] {n : Type*} [Fintype n] [DecidableEq n] :
    Countable (SpecialLinearGroup n R) :=
  letI : Countable (Matrix n n R) := inferInstanceAs (Countable (n → n → R))
  inferInstanceAs (Countable { A : Matrix n n R // A.det = 1 })

/-- A square matrix of determinant one over a nontrivial ring, indexed by a nonempty type, is
nonzero. -/
theorem coe_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (A : SpecialLinearGroup n R) : (A : Matrix n n R) ≠ 0 := fun h ↦
  A.det_ne_zero (by rw [h, det_zero])

/-- An element of `SL(n, R)` times its inverse, as matrices, is `1`. -/
theorem coe_mul_coe_inv {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A : SpecialLinearGroup n R) : (A : Matrix n n R) * ((A⁻¹ : SpecialLinearGroup n R) :
      Matrix n n R) = 1 := by
  rw [← coe_mul, mul_inv_cancel, coe_one]

/-- The inverse of an element of `SL(n, R)` times the element, as matrices, is `1`. -/
theorem coe_inv_mul_coe {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A : SpecialLinearGroup n R) : ((A⁻¹ : SpecialLinearGroup n R) : Matrix n n R) *
      (A : Matrix n n R) = 1 := by
  rw [← coe_mul, inv_mul_cancel, coe_one]

/-- Entrywise coefficient mapping commutes with scalar extension of an integer matrix. -/
@[simp]
theorem map_intCast_coe {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n]
    [DecidableEq n] (f : R →+* S) (g : SpecialLinearGroup n ℤ) :
    map f (g : SpecialLinearGroup n R) = (g : SpecialLinearGroup n S) := by
  rw [← MonoidHom.comp_apply, map_comp_map,
    RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

/-- A matrix of `SL(n, R)` lies in the kernel of base change along `f` on `GL n` exactly when it
lies in the kernel of base change along `f` on `SL(n, -)`. -/
theorem toGL_mem_ker_map_iff {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] [DecidableEq n] {f : R →+* S} {g : SpecialLinearGroup n R} :
    toGL g ∈ (GeneralLinearGroup.map f).ker ↔ g ∈ (map f).ker := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← toGL_map, ← map_one toGL, toGL_injective.eq_iff]

/-- The inclusion `toGL`, restricted to the kernels of base change along `f`: it carries the
kernel on `SL(n, -)` into the kernel on `GL n`. -/
def kerMapToGL {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n] [DecidableEq n]
    (f : R →+* S) : (map (n := n) f).ker →* (GeneralLinearGroup.map (n := n) f).ker :=
  (toGL.comp (Subgroup.subtype _)).codRestrict _ fun g ↦ toGL_mem_ker_map_iff.2 g.property

@[simp]
theorem coe_kerMapToGL {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n]
    [DecidableEq n] (f : R →+* S) (g : (map (n := n) f).ker) :
    (kerMapToGL f g : GL n R) = toGL (g : SpecialLinearGroup n R) :=
  (rfl)

/-- Base change of special linear groups along an injective ring hom is injective. -/
theorem map_injective {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n]
    [DecidableEq n] {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map (n := n) f) :=
  fun _ _ h ↦ Subtype.ext (Matrix.map_injective hf (congrArg Subtype.val h))

/-- Along an injective ring hom, a special linear matrix comes by base change exactly when each of
its entries lies in the range of the ring hom. Injectivity lifts the determinant-one condition.

This is not a `simp` lemma: `MonoidHom.mem_range` already unfolds the left-hand side into an
existential, so it is not in `simp`-normal form. -/
theorem mem_range_map_iff {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n]
    [DecidableEq n] {f : R →+* S} (hf : Function.Injective f) (g : SpecialLinearGroup n S) :
    g ∈ (map (n := n) f).range ↔ ∀ i j, g i j ∈ f.range := by
  constructor
  · rintro ⟨g₀, rfl⟩ i j
    exact ⟨g₀ i j, rfl⟩
  · intro hg
    choose A hA using hg
    have hmap : (Matrix.of A).map f = g := Matrix.ext hA
    have hdet : (Matrix.of A).det = 1 := by
      apply hf
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap, g.property, map_one]
    exact ⟨⟨Matrix.of A, hdet⟩, Subtype.ext hmap⟩

/-- Along a ring hom `f : R →+* S`, the image of `GL(n, R)` in `GL(n, S)` meets `SL(n, S)` in the
image of `SL(n, R)`. -/
theorem comap_toGL_range_map {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n]
    [DecidableEq n] (f : R →+* S) :
    (GeneralLinearGroup.map (n := n) f).range.comap toGL = (map (n := n) f).range := by
  ext g
  rw [Subgroup.mem_comap]
  constructor
  · rintro ⟨A, hA⟩
    rcases isEmpty_or_nonempty n with _ | ⟨⟨i⟩⟩
    · exact ⟨1, Subsingleton.elim _ _⟩
    -- Rescaling a column of `A` by `(det A)⁻¹`, which `f` sends to `1`, does not change `f(A)`.
    have hdet : Units.map (f : R →* S) (GeneralLinearGroup.det A) = 1 := by
      rw [← GeneralLinearGroup.map_det, hA, coeToGL_det]
    obtain ⟨B, hB⟩ : A * GeneralLinearGroup.diagonal (Pi.mulSingle i (GeneralLinearGroup.det A)⁻¹) ∈
        (toGL (n := n) (R := R)).range := by
      rw [range_toGL_eq_ker_det, MonoidHom.mem_ker, map_mul, TauCeti.det_diagGL_mulSingle,
        mul_inv_cancel]
    have hdiag : (fun j => Units.map (f : R →* S)
        (Pi.mulSingle (M := fun _ => Rˣ) i (GeneralLinearGroup.det A)⁻¹ j)) = 1 := by
      funext j
      rw [Pi.apply_mulSingle (fun _ => Units.map (f : R →* S)) (fun _ => map_one _), map_inv, hdet,
        inv_one, Pi.mulSingle_one]
    exact ⟨B, toGL_injective <| by
      rw [toGL_map, hB, map_mul, hA, TauCeti.map_diagGL, hdiag, map_one, mul_one]⟩
  · rintro ⟨A, rfl⟩
    exact ⟨toGL A, (toGL_map f A).symm⟩

open TauCeti (det_diagGL_mulSingle map_diagGL) in
/-- A factorization in `GL` over two coefficient rings can be taken in `SL` if the product
has determinant one. This extends `comap_toGL_range_map` to products of images.
Neither coefficient map needs to be injective. -/
theorem exists_map_mul_map_iff_toGL {ι A B C : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing A] [CommRing B] [CommRing C] (f : A →+* C) (h : B →+* C)
    (g : SpecialLinearGroup ι C) :
    (∃ (p : SpecialLinearGroup ι A) (q : SpecialLinearGroup ι B), map f p * map h q = g) ↔
      ∃ (p : GL ι A) (q : GL ι B),
        GeneralLinearGroup.map f p * GeneralLinearGroup.map h q = toGL g := by
  constructor
  · rintro ⟨p, q, rfl⟩
    exact ⟨toGL p, toGL q, by rw [map_mul, toGL_map, toGL_map]⟩
  rintro ⟨p, q, hpq⟩
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact ⟨1, 1, Subsingleton.elim _ _⟩
  -- The two diagonal corrections cancel over C.
  have hd : Units.map (f : A →* C) p.det = (Units.map (h : B →* C) q.det)⁻¹ := by
    rw [← GeneralLinearGroup.map_det, ← GeneralLinearGroup.map_det, eq_inv_iff_mul_eq_one,
      ← map_mul, hpq, coeToGL_det]
  obtain ⟨a, ha⟩ : p * GeneralLinearGroup.diagonal (Pi.mulSingle i p.det⁻¹) ∈
      (toGL (n := ι) (R := A)).range := by
    rw [range_toGL_eq_ker_det, MonoidHom.mem_ker, map_mul, det_diagGL_mulSingle, mul_inv_cancel]
  have hb : (map f a)⁻¹ * g ∈ (map (n := ι) h).range := by
    rw [← comap_toGL_range_map, Subgroup.mem_comap]
    simp only [map_mul, map_inv, toGL_map, ha,
      ← hpq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    refine ⟨GeneralLinearGroup.diagonal (Pi.mulSingle i q.det)⁻¹ * q, ?_⟩
    simp only [map_mul, map_inv, map_diagGL]
    congr 3
    funext j
    by_cases hij : j = i <;> simp [hij, hd]
  obtain ⟨b, hb⟩ := hb
  exact ⟨a, b, by rw [hb, mul_inv_cancel_left]⟩

/-- Right multiplication of row vectors by `g ∈ SL(n, R)` is inverted by `g⁻¹`. -/
theorem vecMul_eq_iff_eq_vecMul_inv {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (g : SpecialLinearGroup n R) (a y : n → R) :
    a ᵥ* (g : Matrix n n R) = y ↔ a = y ᵥ* ((g⁻¹ : SpecialLinearGroup n R) : Matrix n n R) := by
  simpa [← map_inv] using GeneralLinearGroup.vecMul_eq_iff_eq_vecMul_inv (toGL g) a y

/-- Right multiplication of row vectors by `g ∈ SL(n, R)` is a bijection of `n → R`, since `g` is
an invertible matrix. -/
theorem vecMul_bijective {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (g : SpecialLinearGroup n R) : Function.Bijective fun a : n → R ↦ a ᵥ* (g : Matrix n n R) := by
  have hg : IsUnit (g : Matrix n n R) := by
    rw [isUnit_iff_isUnit_det, det_coe]
    exact isUnit_one
  exact ⟨vecMul_injective_of_isUnit hg, vecMul_surjective_iff_isUnit.2 hg⟩

/-- Right multiplication of row vectors by `g ∈ SL(n, R)` permutes `n → R`, so it does not change
a product over all row vectors when `R` is finite. -/
@[to_additive (dont_translate := R) sum_comp_vecMul /-- Right multiplication of row vectors by
`g ∈ SL(n, R)` permutes `n → R`, so it does not change a sum over all row vectors when `R` is
finite. -/]
theorem prod_comp_vecMul {R : Type*} [CommRing R] [Fintype R] {n : Type*} [Fintype n]
    [DecidableEq n] {M : Type*} [CommMonoid M] (F : (n → R) → M)
    (g : SpecialLinearGroup n R) :
    ∏ a, F (a ᵥ* (g : Matrix n n R)) = ∏ a, F a :=
  (vecMul_bijective g).prod_comp F

/-- The right action of a special linear group on row vectors, through a ring homomorphism of the
entries, composes as a right action: `r (g h) = (r g) h`. -/
theorem vecMul_map_mul {A R : Type*} [CommRing A] [Ring R] {n : Type*} [Fintype n]
    [DecidableEq n] (f : A →+* R) (r : n → R) (g h : SpecialLinearGroup n A) :
    r ᵥ* (↑(g * h) : Matrix n n A).map f =
      (r ᵥ* (g : Matrix n n A).map f) ᵥ* (h : Matrix n n A).map f := by
  rw [vecMul_vecMul, ← Matrix.map_mul, ← coe_mul]

/-- Acting on a row vector by `g⁻¹` and then by `g` gives back the row vector: `(r g⁻¹) g = r`. -/
theorem vecMul_map_inv_vecMul_map {A R : Type*} [CommRing A] [Ring R] {n : Type*} [Fintype n]
    [DecidableEq n] (f : A →+* R) (r : n → R) (g : SpecialLinearGroup n A) :
    (r ᵥ* (↑g⁻¹ : Matrix n n A).map f) ᵥ* (g : Matrix n n A).map f = r := by
  rw [← vecMul_map_mul, inv_mul_cancel, coe_one,
    Matrix.map_one _ (map_zero _) (map_one _), vecMul_one]

/-- Right multiplication by an integral determinant-one matrix preserves nonintegrality of
row vectors over any ring: a vector outside the image of integer casting remains outside it. -/
theorem vecMul_map_ne_intCast {R : Type*} [Ring R] {n : Type*} [Fintype n]
    [DecidableEq n] (γ : SpecialLinearGroup n ℤ) {r : n → R}
    (hr : ∀ s : n → ℤ, r ≠ fun i ↦ (s i : R)) (s : n → ℤ) :
    r ᵥ* (γ : Matrix n n ℤ).map (Int.castRingHom R) ≠ fun i ↦ (s i : R) := by
  intro hs
  apply hr (s ᵥ* ((γ⁻¹ : SpecialLinearGroup n ℤ) : Matrix n n ℤ))
  have h := congrArg
    (fun v ↦ v ᵥ* ((γ⁻¹ : SpecialLinearGroup n ℤ) : Matrix n n ℤ).map (Int.castRingHom R)) hs
  have hcancel := vecMul_map_inv_vecMul_map (Int.castRingHom R) r γ⁻¹
  rw [inv_inv] at hcancel
  rw [hcancel] at h
  exact h.trans (funext fun j ↦ ((Int.castRingHom R).map_vecMul _ s j).symm)

/-- For `γ = [a, b; c, d] ∈ SL₂(ℤ)`, the bottom row of `γ⁻¹` is `(-c, a)`: its `n`-th multiple,
cast to any commutative ring `R`, is `n • ((0, 1) ᵥ* γ⁻¹)`. -/
theorem intCast_comp_vecCons_eq_zsmul_vecMul_inv {R : Type*} [CommRing R] (γ : SL(2, ℤ))
    (n : ℤ) :
    ((↑) ∘ ![-(n * γ 1 0), n * γ 0 0] : Fin 2 → R) =
      n • ((![0, 1] : Fin 2 → R) ᵥ* (γ⁻¹ : SL(2, ℤ))) := by
  ext i
  fin_cases i <;> simp [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]

/-- Replacing `γ ∈ SL₂(ℤ)` by `-γ` negates the right multiplication of row vectors by `γ⁻¹`,
over any commutative ring `R`. -/
theorem neg_vecMul_inv {R : Type*} [CommRing R] (v : Fin 2 → R) (γ : SL(2, ℤ)) :
    (-(v ᵥ* (γ⁻¹ : SL(2, ℤ))) : Fin 2 → R) = v ᵥ* ((-γ)⁻¹ : SL(2, ℤ)) := by
  ext i
  fin_cases i <;> simp [vecMul, dotProduct]

/-- The first coordinate of `x γ⁻¹` for `γ ∈ SL₂(R)`. -/
lemma vecMul_inv_apply_zero {R : Type*} [CommRing R] (x : Fin 2 → R) (γ : SL(2, R)) :
    (x ᵥ* ((γ⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) 0 = x 0 * γ 1 1 - x 1 * γ 1 0 := by
  simp [vecMul, dotProduct, Matrix.adjugate_fin_two]
  ring

/-- The second coordinate of `x γ⁻¹` for `γ ∈ SL₂(R)`. -/
lemma vecMul_inv_apply_one {R : Type*} [CommRing R] (x : Fin 2 → R) (γ : SL(2, R)) :
    (x ᵥ* ((γ⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) 1 = -(x 0 * γ 0 1) + x 1 * γ 0 0 := by
  simp [vecMul, dotProduct, Matrix.adjugate_fin_two]

/-- The determinant-one identity for an element of `SL₂(R)`, written in coordinates. -/
lemma fin_two_mul_sub_mul_eq_one {R : Type*} [CommRing R] (g : SL(2, R)) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.det_coe

/-- The symplectic form `(u, v) ↦ u₁ v₀ - u₀ v₁` on `R²` is invariant under `SL(2, R)`. -/
lemma vecMul_symplectic {R : Type*} [CommRing R] (g : SL(2, R)) (u v : Fin 2 → R) :
    (u ᵥ* (g : Matrix (Fin 2) (Fin 2) R)) 1 * (v ᵥ* (g : Matrix (Fin 2) (Fin 2) R)) 0 -
        (u ᵥ* (g : Matrix (Fin 2) (Fin 2) R)) 0 * (v ᵥ* (g : Matrix (Fin 2) (Fin 2) R)) 1 =
      u 1 * v 0 - u 0 * v 1 := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp only [vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (u 1 * v 0 - u 0 * v 1) * hdet

/-- The determinant-one identity for an element of `SL₂(ℤ)`, cast to any nonassociative ring. -/
lemma intCast_fin_two_mul_sub_mul_eq_one {R : Type*} [NonAssocRing R] (g : SL(2, ℤ)) :
    ((g 0 0 : ℤ) : R) * (g 1 1 : ℤ) - (g 0 1 : ℤ) * (g 1 0 : ℤ) = 1 := by
  exact_mod_cast congrArg (Int.cast : ℤ → R) g.fin_two_mul_sub_mul_eq_one

/-- For `g = [[a, b], [c, d]] ∈ SL₂(ℤ)`, the vector `(d, -b)` cast to a nontrivial ring is nonzero,
since `a d - b c = 1`. -/
lemma intCast_vecCons_apply_one_one_neg_apply_zero_one_ne_zero {R : Type*} [NonAssocRing R]
    [Nontrivial R] (g : SL(2, ℤ)) : ![((g 1 1 : ℤ) : R), -((g 0 1 : ℤ) : R)] ≠ 0 := by
  intro h
  have h1 : ((g 1 1 : ℤ) : R) = 0 := by simpa using congrFun h 0
  have h2 : ((g 0 1 : ℤ) : R) = 0 := by simpa using congrFun h 1
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := R) g
  rw [h1, h2, mul_zero, zero_mul, sub_zero] at hdet
  exact zero_ne_one hdet

/-- In a row of an element of `SL₂(ℤ)`, if the first entry is even then the second is odd, the two
being coprime. -/
lemma odd_apply_one_of_even_apply_zero (g : SL(2, ℤ)) {i : Fin 2} (h : Even (g i 0)) :
    Odd (g i 1) := by
  refine (Int.even_or_odd (g i 1)).resolve_left fun he ↦ ?_
  have hu := (g.isCoprime_row i).isUnit_of_dvd' (even_iff_two_dvd.mp h) (even_iff_two_dvd.mp he)
  rcases Int.isUnit_iff.mp hu with h | h <;> omega

/-- The coercion of `SL(n, ℤ)` into `GL(n, S)` is `mapGL S`. -/
lemma coe_GL_eq_mapGL {n : Type*} [Fintype n] [DecidableEq n] {S : Type*} [CommRing S]
    (g : SpecialLinearGroup n ℤ) : (g : GL n S) = mapGL S g :=
  rfl

/-- The matrix of `mapGL S σ` for an integral `σ` is its entrywise integer cast: this is
`mapGL_coe_matrix` with `algebraMap ℤ S` written as `Int.cast`. -/
lemma coe_mapGL_int {n : Type*} [Fintype n] [DecidableEq n] {S : Type*} [CommRing S]
    (σ : SpecialLinearGroup n ℤ) :
    (↑(mapGL S σ) : Matrix n n S) = (σ : Matrix n n ℤ).map (Int.cast : ℤ → S) := by
  simp [mapGL_coe_matrix, algebraMap_int_eq]

/-- The matrix of `mapGL S σ`, written entrywise for `σ ∈ SL₂(R)`. -/
lemma coe_mapGL_fin_two {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (σ : SL(2, R)) :
    (↑(mapGL S σ) : Matrix (Fin 2) (Fin 2) S) =
      !![algebraMap R S (σ 0 0), algebraMap R S (σ 0 1);
        algebraMap R S (σ 1 0), algebraMap R S (σ 1 1)] := by
  rw [mapGL_coe_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The rational matrix of `mapGL ℚ σ`, written entrywise for `σ ∈ SL₂(ℤ)`. -/
lemma coe_mapGL_int_rat_fin_two (σ : SL(2, ℤ)) :
    (↑(mapGL ℚ σ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![((σ 0 0 : ℤ) : ℚ), ((σ 0 1 : ℤ) : ℚ);
        ((σ 1 0 : ℤ) : ℚ), ((σ 1 1 : ℤ) : ℚ)] := by
  simpa only [eq_intCast] using coe_mapGL_fin_two (S := ℚ) σ

/-- The top row `(a, b)` of an `SL₂(R)` matrix with bottom row `(c, d)` satisfies the Bézout
relation `a d - b c = 1`. -/
lemma mul_sub_mul_eq_one_of_lowerRow {R : Type*} [CommRing R] {c d : R} {σ : SL(2, R)}
    (hσ10 : σ 1 0 = c) (hσ11 : σ 1 1 = d) : σ 0 0 * d - σ 0 1 * c = 1 := by
  simpa only [hσ10, hσ11] using fin_two_mul_sub_mul_eq_one σ

/-- For an upper triangular `σ = (a b; 0 d)` of `SL₂(R)`, the determinant is `a d = 1`. -/
lemma apply_zero_zero_mul_apply_one_one_of_apply_one_zero_eq_zero {R : Type*} [CommRing R]
    {σ : SL(2, R)} (hσ : σ 1 0 = 0) : σ 0 0 * σ 1 1 = 1 := by
  simpa [hσ] using fin_two_mul_sub_mul_eq_one σ

/-- The upper-left entry of an upper triangular `σ = (a b; 0 d)` of `SL₂(R)` is nonzero. -/
lemma apply_zero_zero_ne_zero_of_apply_one_zero_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {σ : SL(2, R)} (hσ : σ 1 0 = 0) : σ 0 0 ≠ 0 :=
  left_ne_zero_of_mul_eq_one (apply_zero_zero_mul_apply_one_one_of_apply_one_zero_eq_zero hσ)

/-- The lower-right entry of an upper triangular `σ = (a b; 0 d)` of `SL₂(R)` is nonzero. -/
lemma apply_one_one_ne_zero_of_apply_one_zero_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {σ : SL(2, R)} (hσ : σ 1 0 = 0) : σ 1 1 ≠ 0 :=
  right_ne_zero_of_mul_eq_one (apply_zero_zero_mul_apply_one_one_of_apply_one_zero_eq_zero hσ)

/-- For `0 < n`, the center of `SL(Fin n, A)` is the group of `n`th roots of unity. -/
noncomputable def centerMulEquivRootsOfUnityFin (n : ℕ) (hn : 0 < n)
    (A : Type*) [CommRing A] :
    Subgroup.center (SpecialLinearGroup (Fin n) A) ≃* rootsOfUnity n A :=
  (center_equiv_rootsOfUnity' (R := A) (⟨0, hn⟩ : Fin n)).trans <|
    MulEquiv.subgroupCongr <| by rw [Fintype.card_fin]

/-- The center equivalence reads off the upper-left entry of a central matrix. -/
@[simp]
theorem coe_centerMulEquivRootsOfUnityFin_apply (n : ℕ) (hn : 0 < n)
    (A : Type*) [CommRing A] (c : Subgroup.center (SpecialLinearGroup (Fin n) A)) :
    (((centerMulEquivRootsOfUnityFin n hn A c : rootsOfUnity n A) : Aˣ) : A) =
      ((c : SpecialLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A)
        (⟨0, hn⟩ : Fin n) ⟨0, hn⟩ := by
  simp [centerMulEquivRootsOfUnityFin, center_equiv_rootsOfUnity'_apply]

/-- The inverse center equivalence sends a root of unity to its scalar matrix. -/
@[simp]
theorem coe_centerMulEquivRootsOfUnityFin_symm_apply (n : ℕ) (hn : 0 < n)
    (A : Type*) [CommRing A] (ζ : rootsOfUnity n A) :
    (((centerMulEquivRootsOfUnityFin n hn A).symm ζ :
        SpecialLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A) =
      Matrix.scalar (Fin n) ((ζ : Aˣ) : A) := by
  rw [← scalar_eq_coe_self_center
    ((centerMulEquivRootsOfUnityFin n hn A).symm ζ) (⟨0, hn⟩ : Fin n)]
  congr 1
  have h := congrArg (fun ξ : rootsOfUnity n A ↦ ((ξ : Aˣ) : A))
    ((centerMulEquivRootsOfUnityFin n hn A).apply_symm_apply ζ)
  rw [coe_centerMulEquivRootsOfUnityFin_apply] at h
  exact h

/-- For `n` of even cardinality, scalar extension `SL(n, R) →* SL(n, S)` commutes with negation. -/
@[simp]
protected lemma map_neg {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [Fact (Even (Fintype.card n))] (f : R →+* S) (g : SpecialLinearGroup n R) :
    map f (-g) = -map f g :=
  Subtype.ext <| f.mapMatrix.map_neg (g : Matrix n n R)

/-- For `n` of even cardinality, `-I` maps to `-I` under scalar extension
`SL(n, R) →* SL(n, S)`. -/
lemma map_neg_one {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [Fact (Even (Fintype.card n))] (f : R →+* S) :
    map f (-1 : SpecialLinearGroup n R) = -1 := by
  rw [SpecialLinearGroup.map_neg, map_one]

/-- For `n` of even cardinality, scalar extension maps `{±I}` onto `{±I}`. -/
lemma map_zpowers_neg_one {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [Fact (Even (Fintype.card n))] (f : R →+* S) :
    (Subgroup.zpowers (-1 : SpecialLinearGroup n R)).map (map f) =
      Subgroup.zpowers (-1 : SpecialLinearGroup n S) := by
  rw [MonoidHom.map_zpowers, map_neg_one]

/-- The base-change map `SL(n, R) → GL(n, S)` commutes with negation. -/
@[simp]
lemma mapGL_neg {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [Algebra R S] [Fact (Even (Fintype.card n))] (g : SpecialLinearGroup n R) :
    mapGL S (-g) = -mapGL S g := by
  ext i j
  simp [mapGL]

/-- `-I` maps to `-I` under `SL(n, R) → GL(n, S)`. -/
lemma mapGL_neg_one {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [Algebra R S] [Fact (Even (Fintype.card n))] :
    mapGL S (-1 : SpecialLinearGroup n R) = -1 := by
  rw [mapGL_neg, map_one]

-- Not `@[simp]`: `simp` proves it from `toGL_neg` and `map_one` (`simpNF`).
/-- `-I` of `SL(n, R)` is `-I` of `GL(n, R)`. -/
lemma toGL_neg_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [Fact (Even (Fintype.card n))] :
    toGL (-1 : SpecialLinearGroup n R) = -1 :=
  Units.ext <| by simp

/-- `-I = I` in `SL(n, R)`, for a nonempty index type, exactly when `-1 = 1` in `R`. -/
lemma neg_one_eq_one_iff {n R : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R]
    [Fact (Even (Fintype.card n))] :
    (-1 : SpecialLinearGroup n R) = 1 ↔ (-1 : R) = 1 := by
  obtain ⟨i⟩ := ‹Nonempty n›
  refine ⟨fun h ↦ by simpa using congr_arg (fun g : SpecialLinearGroup n R ↦ g i i) h, fun h ↦ ?_⟩
  ext j k
  by_cases hjk : j = k <;> simp [hjk, h]

/-- `-I = I` in `SL(2, ℤ/Nℤ)` exactly when `N ∣ 2`. -/
lemma neg_one_eq_one_iff_dvd_two {N : ℕ} : (-1 : SL(2, ZMod N)) = 1 ↔ N ∣ 2 := by
  rw [neg_one_eq_one_iff, ZMod.neg_one_eq_one_iff, Nat.dvd_prime Nat.prime_two]

/-- The embedding `SL(n, R) → GL(n, R)` commutes with negation, when `n` has even cardinality, so
that `-g ∈ SL(n, R)`. -/
@[simp]
theorem toGL_neg {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [Fact (Even (Fintype.card n))] (g : SpecialLinearGroup n R) : toGL (-g) = -toGL g :=
  Units.ext <| by simp only [coe_GL_coe_matrix, coe_neg, Units.val_neg]

variable {R : Type*} [CommRing R]

/-- The lower-left entry of `g * h⁻¹` is the determinant of the bottom rows of `g` and `h`. -/
theorem mul_inv_apply_one_zero (g h : SL(2, R)) :
    (g * h⁻¹) 1 0 = g 1 0 * h 1 1 - g 1 1 * h 1 0 := by
  simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, SL2_inv_expl, sub_eq_add_neg]

/-- The upper-right entry of `g⁻¹ * h` is the determinant of the right columns of `g` and `h`,
`g 1 1 * h 0 1 - g 0 1 * h 1 1`. -/
theorem inv_mul_apply_zero_one (g h : SL(2, R)) :
    (g⁻¹ * h) 0 1 = g 1 1 * h 0 1 - g 0 1 * h 1 1 := by
  simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, SL2_inv_expl, sub_eq_add_neg]

/-- The top-left-entry rescaling is invariant under changing a lift by a central element. -/
theorem zero_zero_smul_eq_of_div_mem_center {g g' : SL(2, R)}
    (h : g / g' ∈ Subgroup.center SL(2, R)) :
    g 0 0 • (g : Matrix (Fin 2) (Fin 2) R) =
      g' 0 0 • (g' : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨t, ht, htmat⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
  have hgmat : (g : Matrix (Fin 2) (Fin 2) R) = t • (g' : Matrix (Fin 2) (Fin 2) R) := by
    have h := congrArg (fun b : SL(2, R) => (b : Matrix (Fin 2) (Fin 2) R))
      (div_mul_cancel g g')
    rw [coe_mul, ← htmat, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul] at h
    exact h.symm
  have ht2 : t ^ 2 = 1 := by simpa only [Fintype.card_fin, pow_two] using ht
  ext i j
  simp only [hgmat, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((g' 0 0 : R) * (g' i j : R)) * ht2

/-- A special linear matrix whose top-left entry rescales it to the identity is central. -/
theorem mem_center_of_zero_zero_smul_eq_one {g : SL(2, R)}
    (h : g 0 0 • (g : Matrix (Fin 2) (Fin 2) R) = 1) : g ∈ Subgroup.center SL(2, R) := by
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 0 0) h
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at h00
  refine Matrix.SpecialLinearGroup.mem_center_iff.mpr
    ⟨g 0 0, by simpa only [Fintype.card_fin, pow_two] using h00, ?_⟩
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ← h]
  simp only [smul_smul, h00, one_smul]

/-- **The centre of `SL₂` is `{±I}`** over any commutative ring without zero divisors.

`Matrix.SpecialLinearGroup.mem_center_iff` puts a central element in scalar form `r • I` with
`r ^ 2 = 1`; without zero divisors the only such scalars are `±1`, which turns that existential
into an alternative. The hypothesis is needed, not incidental — over `ZMod 8` the scalar `3`
also squares to `1`, so the centre is strictly larger than `{±I}` there.

`@[simp]` because the rewrite terminates: it takes a structured membership to a disjunction of
equalities, and nothing rewrites `γ ∈ Subgroup.center _` first — Mathlib's general
`Subgroup.mem_center_iff` is `@[to_additive]` but carries no `simp` attribute. -/
@[simp]
theorem mem_center_iff_eq_one_or_eq_neg_one [NoZeroDivisors R] {γ : SpecialLinearGroup (Fin 2) R} :
    γ ∈ Subgroup.center (SpecialLinearGroup (Fin 2) R) ↔ γ = 1 ∨ γ = -1 := by
  refine ⟨fun hγ ↦ ?_, ?_⟩
  · obtain ⟨r, hr, hscal⟩ := mem_center_iff.mp hγ
    -- `r ^ 2 = 1` has only the two roots because `R` has no zero divisors.
    rcases mul_self_eq_one_iff.mp (by simpa [pow_two] using hr) with rfl | rfl <;> [left; right] <;>
      exact Subtype.ext (by simpa [map_neg, map_one] using hscal.symm)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_center_iff.mpr fun g ↦ by rw [neg_one_mul, mul_neg_one]

/-- Over a commutative ring without zero divisors, the centre of `SL₂(R)` is the cyclic subgroup
generated by `-1` (trivial in characteristic `2`, and of order `2` otherwise). -/
theorem center_eq_zpowers_neg_one [NoZeroDivisors R] :
    Subgroup.center (SpecialLinearGroup (Fin 2) R) = Subgroup.zpowers (-1) := by
  refine le_antisymm (fun γ hγ ↦ ?_)
    (Subgroup.zpowers_le.mpr (mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl)))
  rcases mem_center_iff_eq_one_or_eq_neg_one.mp hγ with rfl | rfl
  · exact one_mem _
  · exact Subgroup.mem_zpowers _

/-- **The centre of `SL(n, R)` is finite** over a commutative ring without zero divisors: it
consists of the scalar matrices `ζ • I` with `ζ` a root of unity of order dividing the size `n`
(`Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity`), and a polynomial equation `ζ ^ n = 1` has
finitely many roots in a domain. Over the zero ring the group itself is trivial. For `SL₂` the
centre is `{±I}` (`Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one`). -/
instance finite_center {n : Type*} [Fintype n] [DecidableEq n] [NoZeroDivisors R] :
    Finite (Subgroup.center (SpecialLinearGroup n R)) := by
  cases subsingleton_or_nontrivial R
  · infer_instance
  · have := NoZeroDivisors.to_isDomain R
    have : NeZero (max (Fintype.card n) 1) := ⟨by positivity⟩
    exact Finite.of_equiv _ center_equiv_rootsOfUnity.symm.toEquiv

/-- **The order of the centre of `SL(n, R)` divides `n`** over a commutative ring without zero
divisors: the centre consists of the scalar matrices `ζ • I` with `ζ ^ n = 1`
(`Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity'`), and the `n`-th roots of unity of a domain
form a cyclic group of order dividing `n` (`TauCeti.card_rootsOfUnity_dvd`). -/
theorem card_center_dvd {n : Type*} [Fintype n] [DecidableEq n] [NoZeroDivisors R] :
    Nat.card (Subgroup.center (SpecialLinearGroup n R)) ∣ Fintype.card n := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (SpecialLinearGroup n R) := ⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    rw [Nat.card_of_subsingleton (1 : Subgroup.center (SpecialLinearGroup n R))]
    exact one_dvd _
  have := NoZeroDivisors.to_isDomain R
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
  · rw [Fintype.card_eq_zero]
    exact dvd_zero _
  · rw [Nat.card_congr (center_equiv_rootsOfUnity' i).toEquiv]
    exact TauCeti.card_rootsOfUnity_dvd _

/-- **The centre of `SL₂` has at most two elements.** Stated as a bound rather than an equality
because `1 = -1` when `R` has characteristic `2`, where the centre is trivial.

This does not imply finiteness: `Nat.card` is `0` on an infinite type, so
`≤ 2` alone would also hold for an infinite centre. Callers that need both take `finite_center`
as well. -/
theorem card_center_le_two [NoZeroDivisors R] :
    Nat.card (Subgroup.center (SpecialLinearGroup (Fin 2) R)) ≤ 2 := by
  have h : Nat.card (Subgroup.center (SpecialLinearGroup (Fin 2) R)) =
      Nat.card ({1, -1} : Set (SpecialLinearGroup (Fin 2) R)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_center_iff_eq_one_or_eq_neg_one)
  rw [h, Nat.card_coe_set_eq]
  exact (Set.ncard_insert_le _ _).trans (by simp)

/-- `-I ≠ I` in `SL(n, R)` if `(2 : R) ≠ 0`, for a nonempty index type of even cardinality. It is
stated separately from `neg_one_eq_one_iff` so that the `@[simp]` lemmas below can take
`[NeZero (2 : R)]`, which simp's discharger can settle by typeclass synthesis, rather than an
explicit hypothesis, which it cannot. -/
theorem neg_one_ne_one_of_neZero_two {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fact (Even (Fintype.card n))] [NeZero (2 : R)] : (-1 : SpecialLinearGroup n R) ≠ 1 :=
  neg_one_eq_one_iff.not.2 (TauCeti.neg_one_ne_one_of_two_ne_zero two_ne_zero)

/-- **Non-splitting of `SL₂(R)` over its centre.** Over any commutative ring `R` with
`(2 : R) ≠ 0`, the centre of `SL₂(R)` admits no complement in `SL₂(R)`: every central element
squares to `1`, whereas `!![0, -1; 1, 0]` squares to `-1 ≠ 1`, forcing `-1` into any complement. -/
theorem not_exists_isComplement'_center [NeZero (2 : R)] :
    ¬ ∃ D : Subgroup (SpecialLinearGroup (Fin 2) R),
      (Subgroup.center (SpecialLinearGroup (Fin 2) R)).IsComplement' D := by
  rintro ⟨D, hD⟩
  let S : SpecialLinearGroup (Fin 2) R := .mk !![0, -1; 1, 0] (by simp)
  have hS2 : S ^ 2 = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, sq, Matrix.mul_apply]
  obtain ⟨⟨⟨z, hz⟩, ⟨d, hd⟩⟩, hzd⟩ := (hD.existsUnique S).exists
  have hz2 : z ^ 2 = 1 := by
    obtain ⟨r, hr, hscal⟩ := mem_center_iff.mp hz
    have hr2 : r * r = 1 := by simpa [pow_two] using hr
    rw [sq]
    exact Subtype.ext (by simp [← hscal, hr2])
  have hd2 : d ^ 2 = -1 := by
    calc d ^ 2 = z ^ 2 * d ^ 2 := by rw [hz2, one_mul]
      _ = (z * d) ^ 2 := (Commute.mul_pow (Subgroup.mem_center_iff.mp hz d).symm 2).symm
      _ = S ^ 2 := congrArg (· ^ 2) hzd
      _ = -1 := hS2
  have hnegZ : (-1 : SpecialLinearGroup (Fin 2) R) ∈
      Subgroup.center (SpecialLinearGroup (Fin 2) R) :=
    Subgroup.mem_center_iff.mpr fun g ↦ by rw [neg_one_mul, mul_neg_one]
  exact neg_one_ne_one_of_neZero_two
    (Subgroup.disjoint_def.mp hD.disjoint hnegZ (hd2 ▸ pow_mem hd 2))

/-- **The centre of `SL₂` has exactly two elements** once `-I ≠ I`. `card_center_le_two` is the
bound that does not assume `-I ≠ I`; this is the value, and it is what a consumer evaluating the
centre factor of a stabiliser splitting needs. In characteristic `2` the hypothesis fails and the
centre is the singleton `{I}`. -/
theorem card_center_eq_two [NoZeroDivisors R]
    (hne : (-1 : SpecialLinearGroup (Fin 2) R) ≠ 1) :
    Nat.card (Subgroup.center (SpecialLinearGroup (Fin 2) R)) = 2 := by
  have h : Nat.card (Subgroup.center (SpecialLinearGroup (Fin 2) R)) =
      Nat.card ({1, -1} : Set (SpecialLinearGroup (Fin 2) R)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_center_iff_eq_one_or_eq_neg_one)
  rw [h, Nat.card_coe_set_eq]
  exact Set.ncard_pair (Ne.symm hne)

/-- **The centre of `SL₂` has exactly two elements** when `(2 : R) ≠ 0`, the typeclass form of
`card_center_eq_two`'s hypothesis `-I ≠ I`. -/
theorem card_center_eq_two_of_neZero [NoZeroDivisors R] [NeZero (2 : R)] :
    Nat.card (Subgroup.center (SpecialLinearGroup (Fin 2) R)) = 2 :=
  card_center_eq_two neg_one_ne_one_of_neZero_two

-- the count is between one and two, and the name says both halves: the identity is always
-- there, and the inclusion of `Γ ⊓ {±I}` into `{±I}` caps it by `card_center_le_two`
private theorem card_center_subgroupOf_pos_and_le_two [NoZeroDivisors R]
    (Γ : Subgroup (SpecialLinearGroup (Fin 2) R)) :
    0 < Nat.card ((Subgroup.center (SpecialLinearGroup (Fin 2) R)).subgroupOf Γ) ∧
      Nat.card ((Subgroup.center (SpecialLinearGroup (Fin 2) R)).subgroupOf Γ) ≤ 2 := by
  -- `subgroupOf` is `comap` along `Γ.subtype`, so the order divides the centre's outright; the
  -- ascription states the divisibility in `subgroupOf` form rather than `comap` form
  have hdvd : Nat.card ((Subgroup.center (SpecialLinearGroup (Fin 2) R)).subgroupOf Γ) ∣
      Nat.card (Subgroup.center (SpecialLinearGroup (Fin 2) R)) :=
    Subgroup.card_comap_dvd_of_injective _ Γ.subtype Γ.subtype_injective
  have hne : Nat.card ((Subgroup.center (SpecialLinearGroup (Fin 2) R)).subgroupOf Γ) ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hdvd
    exact Nat.card_pos.ne' hdvd
  have : Finite ((Subgroup.center (SpecialLinearGroup (Fin 2) R)).subgroupOf Γ) :=
    Nat.finite_of_card_ne_zero hne
  exact ⟨Nat.card_pos, (Nat.le_of_dvd Nat.card_pos hdvd).trans card_center_le_two⟩

/-- **The complementary case**: the factor is `1` exactly when `-I ∉ Γ`, i.e. when the matrix and
projective stabiliser orders agree. -/
-- Not `@[simp]`, tested: `simpNF` rejects it because the left-hand side is already reducible —
-- `Subgroup.card_eq_one` then `Subgroup.subgroupOf_eq_bot` rewrite
-- `Nat.card (center.subgroupOf Γ) = 1` to `Disjoint (center _) Γ`, so it is not in simp-normal
-- form. The `= 2` companion below has no such reduction and does carry the attribute.
-- `disjoint_center_iff_neg_one_notMem` is the simp-reachable form: it states the same fact at the
-- normal form this one reduces to, so a goal that simp has already rewritten to `Disjoint` is
-- still closed.
theorem card_center_subgroupOf_eq_one_iff [NoZeroDivisors R] [NeZero (2 : R)]
    (Γ : Subgroup (SpecialLinearGroup (Fin 2) R)) :
    Nat.card ((Subgroup.center (SpecialLinearGroup (Fin 2) R)).subgroupOf Γ) = 1 ↔
      (-1 : SpecialLinearGroup (Fin 2) R) ∉ Γ := by
  rw [Subgroup.card_eq_one]
  constructor
  · intro h hneg
    -- `-I` would be a second element, so triviality forces it out of `Γ`
    have hx := (Subgroup.eq_bot_iff_forall _).mp h (⟨-1, hneg⟩ : Γ)
      (Subgroup.mem_subgroupOf.mpr (mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl)))
    exact neg_one_ne_one_of_neZero_two (by simpa using Subtype.ext_iff.mp hx)
  · intro hneg
    refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
    rcases mem_center_iff_eq_one_or_eq_neg_one.mp (Subgroup.mem_subgroupOf.mp hx) with hx1 | hx1
    · exact Subtype.ext hx1
    · -- `x.2 : ↑x ∈ Γ`, and `hx1` identifies `↑x` with `-I`, so the membership transports
      have hm : (-1 : SpecialLinearGroup (Fin 2) R) ∈ Γ := hx1 ▸ x.property
      exact absurd hm hneg

/-- **`Γ` meets the centre only in the identity exactly when it does not contain `-I`.**
`Disjoint` of subgroups is triviality of the intersection, not emptiness — `1` lies in both
however `Γ` is chosen — so the content is that `-I` is the only other candidate. This is
`card_center_subgroupOf_eq_one_iff` restated at its simp-normal form: `simp` rewrites
`Nat.card (center.subgroupOf Γ) = 1` through `Subgroup.card_eq_one` and
`Subgroup.subgroupOf_eq_bot` into `Disjoint (center _) Γ`, and this is the rule that then
finishes the job. Stating it separately is what makes the `= 1` case simp-reachable at all,
since the cardinality form cannot itself carry `@[simp]`.

Needs `(2 : R) ≠ 0` for the same reason as the `= 2` companion: in characteristic `2` the centre
is the singleton `{I}`, so it is disjoint from every `Γ` — while `-I = I ∈ Γ` for *every* `Γ`,
including `⊥`, since `I` always lies in a subgroup. Without the hypothesis the equivalence fails
for all `Γ`, not merely for nontrivial ones. -/
@[simp]
theorem disjoint_center_iff_neg_one_notMem [NoZeroDivisors R] [NeZero (2 : R)]
    (Γ : Subgroup (SpecialLinearGroup (Fin 2) R)) :
    Disjoint (Subgroup.center (SpecialLinearGroup (Fin 2) R)) Γ ↔
      (-1 : SpecialLinearGroup (Fin 2) R) ∉ Γ := by
  rw [← Subgroup.subgroupOf_eq_bot, ← Subgroup.card_eq_one]
  exact card_center_subgroupOf_eq_one_iff Γ

/-- **A subgroup of `SL₂` contains the centre exactly when it contains `-I`**, the centre being
`{±I}` by `mem_center_iff_eq_one_or_eq_neg_one`. -/
@[simp]
theorem center_le_iff_neg_one_mem [NoZeroDivisors R]
    {Γ : Subgroup (SpecialLinearGroup (Fin 2) R)} :
    Subgroup.center (SpecialLinearGroup (Fin 2) R) ≤ Γ ↔
      (-1 : SpecialLinearGroup (Fin 2) R) ∈ Γ := by
  refine ⟨fun h ↦ h (mem_center_iff_eq_one_or_eq_neg_one.mpr (.inr rfl)), fun h g hg ↦ ?_⟩
  rcases mem_center_iff_eq_one_or_eq_neg_one.mp hg with rfl | rfl
  · exact Γ.one_mem
  · exact h

/-- The centre `{±I}` of `SL₂(R)` lies in the image of `SL₂(ℤ)`, for `R` without zero divisors. -/
theorem center_le_range_map_intCast [NoZeroDivisors R] :
    Subgroup.center (SpecialLinearGroup (Fin 2) R) ≤
      (map (Int.castRingHom R) : SL(2, ℤ) →* SpecialLinearGroup (Fin 2) R).range :=
  center_le_iff_neg_one_mem.mpr ⟨-1, by simp⟩

/-- **The `±Γ` factor of two, index form**: when `-I ∉ Γ`, the index of `Γ` in `SL₂(R)` is
twice the index of `±Γ`, the centre being `{±I}` by `mem_center_iff_eq_one_or_eq_neg_one`.

This is the conversion the general-level valence formula and the Sturm bound are stated
against: both read `k · [SL₂(ℤ) : ±Γ] / 12`, while a full-coset norm product is computed over
`Γ`-cosets, which is twice as many. -/
theorem index_eq_two_mul_index_withCenter_of_neg_one_notMem [NoZeroDivisors R]
    {Γ : Subgroup (SpecialLinearGroup (Fin 2) R)} (h : (-1 : SpecialLinearGroup (Fin 2) R) ∉ Γ) :
    Γ.index = 2 * Γ.withCenter.index :=
  Subgroup.index_eq_two_mul_index_withCenter
    (mem_center_iff_eq_one_or_eq_neg_one.mpr (.inr rfl)) h
    fun _ hc ↦ mem_center_iff_eq_one_or_eq_neg_one.mp hc

/-- **The `±Γ` factor of two, relative-index form**: `Γ` has index `2` inside `±Γ` when
`-I ∉ Γ`. The geometric reading of
`index_eq_two_mul_index_withCenter_of_neg_one_notMem`: adjoining `-I` exactly halves the
number of cosets. -/
theorem relIndex_withCenter_eq_two_of_neg_one_notMem [NoZeroDivisors R]
    {Γ : Subgroup (SpecialLinearGroup (Fin 2) R)} (h : (-1 : SpecialLinearGroup (Fin 2) R) ∉ Γ) :
    Γ.relIndex Γ.withCenter = 2 :=
  Subgroup.relIndex_withCenter_eq_two
    (mem_center_iff_eq_one_or_eq_neg_one.mpr (.inr rfl)) h
    fun _ hc ↦ mem_center_iff_eq_one_or_eq_neg_one.mp hc

/-- **The `±I` factor is `2` exactly when `-I ∈ Γ`.** The part of the centre that `Γ` contains is
`{I}` or `{±I}` according to whether `Γ` contains `-I`, so the centre factor in the stabiliser
splitting for a subgroup of `SL₂` is decided by that single membership.

Needs `-1 ≠ 1`: in characteristic `2` the centre is the singleton `{I}` and the count is always
`1`. The unindexed `card_center_subgroupOf_eq_one_or_two` needs no such hypothesis. -/
@[simp]
theorem card_center_subgroupOf_eq_two_iff [NoZeroDivisors R] [NeZero (2 : R)]
    (Γ : Subgroup (SpecialLinearGroup (Fin 2) R)) :
    Nat.card ((Subgroup.center (SpecialLinearGroup (Fin 2) R)).subgroupOf Γ) = 2 ↔
      (-1 : SpecialLinearGroup (Fin 2) R) ∈ Γ := by
  obtain ⟨hpos, hle⟩ := card_center_subgroupOf_pos_and_le_two Γ
  constructor
  · intro h
    by_contra hneg
    have h1 := (card_center_subgroupOf_eq_one_iff Γ).mpr hneg
    omega
  · intro hneg
    have h1 : Nat.card ((Subgroup.center (SpecialLinearGroup (Fin 2) R)).subgroupOf Γ) ≠ 1 :=
      fun h ↦ (card_center_subgroupOf_eq_one_iff Γ).mp h hneg
    omega

/-- **The `±I` factor is always `1` or `2`**, with no hypothesis on `R` beyond `NoZeroDivisors`:
the `= 1` case is what characteristic `2` gives, where `-I = I` and the centre is the singleton
`{I}`. This is the form for a consumer that needs only the two-way split and not the `-I ∈ Γ`
membership that decides between them. -/
theorem card_center_subgroupOf_eq_one_or_two [NoZeroDivisors R]
    (Γ : Subgroup (SpecialLinearGroup (Fin 2) R)) :
    Nat.card ((Subgroup.center (SpecialLinearGroup (Fin 2) R)).subgroupOf Γ) = 1 ∨
      Nat.card ((Subgroup.center (SpecialLinearGroup (Fin 2) R)).subgroupOf Γ) = 2 := by
  -- no `-1 ≠ 1` hypothesis: the disjunction is exactly `0 < n ≤ 2`, and when `1 = -1` the
  -- centre is a singleton so the first branch holds
  obtain ⟨hpos, hle⟩ := card_center_subgroupOf_pos_and_le_two Γ
  omega

/-- The `(1,0)` coordinate of the inverse of an `SL₂` element, from `SL2_inv_expl`. -/
@[simp]
lemma inv_apply_one_zero (M : SpecialLinearGroup (Fin 2) R) :
    (M⁻¹ : SpecialLinearGroup (Fin 2) R) 1 0 = -(M 1 0) := by
  rw [SL2_inv_expl]
  rfl

/-- The `(1,1)` coordinate of the inverse of an `SL₂` element, from `SL2_inv_expl`. -/
@[simp]
lemma inv_apply_one_one (M : SpecialLinearGroup (Fin 2) R) :
    (M⁻¹ : SpecialLinearGroup (Fin 2) R) 1 1 = M 0 0 := by
  rw [SL2_inv_expl]
  rfl

/-- The `(0,0)` coordinate of the inverse of an `SL₂` element, from `SL2_inv_expl`. -/
@[simp]
lemma inv_apply_zero_zero (M : SpecialLinearGroup (Fin 2) R) :
    (M⁻¹ : SpecialLinearGroup (Fin 2) R) 0 0 = M 1 1 := by
  rw [SL2_inv_expl]
  rfl

/-- The `(0,1)` coordinate of the inverse of an `SL₂` element, from `SL2_inv_expl`. -/
@[simp]
lemma inv_apply_zero_one (M : SpecialLinearGroup (Fin 2) R) :
    (M⁻¹ : SpecialLinearGroup (Fin 2) R) 0 1 = -(M 0 1) := by
  rw [SL2_inv_expl]
  rfl

/-- Reduction of integral determinant-one matrices modulo `d` is surjective in every finite
matrix size. For `SL₂` this is strong approximation (Shimura §1.6; Serre Ch. VII). -/
theorem map_intCast_zmod_surjective {n : Type*} [Fintype n] [DecidableEq n] :
    Function.Surjective (SpecialLinearGroup.map (n := n) (Int.castRingHom (ZMod d))) := by
  rw [← Int.quotientSpanNatEquivZMod_comp_Quotient_mk d, ← map_comp_map,
    ← toMonoidHom_mapEquiv]
  exact (mapEquiv n (Int.quotientSpanNatEquivZMod d)).surjective.comp
    (Ideal.span {(d : ℤ)}).specialLinearGroup_map_quotientMk_surjective

/-- **The Chinese remainder theorem for special linear groups**: for coprime `d` and `d'`,
`SL(n, ℤ/dd') ≃* SL(n, ℤ/d) × SL(n, ℤ/d')`, entrywise by `ZMod.chineseRemainder`. -/
def chineseRemainder (n : Type*) [Fintype n] [DecidableEq n] {d d' : ℕ} (hcop : d.Coprime d') :
    SpecialLinearGroup n (ZMod (d * d')) ≃*
      SpecialLinearGroup n (ZMod d) × SpecialLinearGroup n (ZMod d') :=
  (mapEquiv n (ZMod.chineseRemainder hcop)).trans (prodEquiv n (ZMod d) (ZMod d'))

/-- The Chinese remainder isomorphism sends the reduction modulo `d * d'` of an integral matrix to
the pair of its reductions modulo `d` and modulo `d'`. -/
@[simp]
theorem chineseRemainder_map_intCast {n : Type*} [Fintype n] [DecidableEq n] {d d' : ℕ}
    (hcop : d.Coprime d') (γ : SpecialLinearGroup n ℤ) :
    chineseRemainder n hcop (map (Int.castRingHom (ZMod (d * d'))) γ) =
      (map (Int.castRingHom (ZMod d)) γ, map (Int.castRingHom (ZMod d')) γ) := by
  ext i j <;> simp [chineseRemainder]

/-- The first component of the Chinese remainder isomorphism is reduction modulo `d`. -/
@[simp]
theorem fst_chineseRemainder {n : Type*} [Fintype n] [DecidableEq n] {d d' : ℕ}
    (hcop : d.Coprime d') (A : SpecialLinearGroup n (ZMod (d * d'))) :
    (chineseRemainder n hcop A).1 = map (ZMod.castHom (dvd_mul_right d d') (ZMod d)) A := by
  ext i j
  simp [chineseRemainder, ZMod.chineseRemainder]

/-- The second component of the Chinese remainder isomorphism is reduction modulo `d'`. -/
@[simp]
theorem snd_chineseRemainder {n : Type*} [Fintype n] [DecidableEq n] {d d' : ℕ}
    (hcop : d.Coprime d') (A : SpecialLinearGroup n (ZMod (d * d'))) :
    (chineseRemainder n hcop A).2 = map (ZMod.castHom (dvd_mul_left d' d) (ZMod d')) A := by
  ext i j
  simp [chineseRemainder, ZMod.chineseRemainder]

/-- The inverse of the Chinese remainder isomorphism glues a pair of matrices entrywise by the
inverse of `ZMod.chineseRemainder`. -/
@[simp]
theorem chineseRemainder_symm_apply_coe {n : Type*} [Fintype n] [DecidableEq n] {d d' : ℕ}
    (hcop : d.Coprime d') (p : SpecialLinearGroup n (ZMod d) × SpecialLinearGroup n (ZMod d')) :
    (((chineseRemainder n hcop).symm p : SpecialLinearGroup n (ZMod (d * d'))) :
        Matrix n n (ZMod (d * d'))) =
      Matrix.of fun i j ↦ (ZMod.chineseRemainder hcop).symm
        ((p.1 : Matrix n n (ZMod d)) i j, (p.2 : Matrix n n (ZMod d')) i j) := by
  -- Each entry unfolds through `mapEquiv` and `prodEquiv` to the right-hand side.
  ext i j
  rfl

/-- **Strong approximation for `SL₂` at two coprime moduli**: for coprime `d` and `d'`, the joint
reduction `SL₂(ℤ) → SL₂(ℤ/dℤ) × SL₂(ℤ/d'ℤ)` is surjective. So a prescribed reduction modulo `d`
and a prescribed reduction modulo `d'` are realized simultaneously by a single integral matrix. -/
theorem map_intCast_zmod_prod_surjective {d d' : ℕ} (hcop : d.Coprime d') :
    Function.Surjective
      ((map (Int.castRingHom (ZMod d))).prod (map (Int.castRingHom (ZMod d'))) :
        SL(2, ℤ) →* SL(2, ZMod d) × SL(2, ZMod d')) := by
  -- `map_intCast_zmod_surjective` is the one-modulus statement, applied here at `d * d'`: the
  -- joint reduction is reduction modulo `d * d'` followed by `chineseRemainder`.
  have h : (chineseRemainder (Fin 2) hcop).toMonoidHom.comp
      (map (Int.castRingHom (ZMod (d * d')))) =
      (map (Int.castRingHom (ZMod d))).prod (map (Int.castRingHom (ZMod d'))) := by
    ext1 γ
    exact chineseRemainder_map_intCast hcop γ
  rw [← h, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact (chineseRemainder (Fin 2) hcop).surjective.comp map_intCast_zmod_surjective

/-- **Entrywise kernel test**: `γ ∈ SL(ι, R)` lies in the kernel of base change along a ring
hom `f : R →+* S` iff it is congruent to the identity modulo `RingHom.ker f` entrywise. -/
theorem mem_ker_map_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {R S : Type*} [CommRing R]
    [CommRing S] {f : R →+* S} {γ : SpecialLinearGroup ι R} :
    γ ∈ (map f).ker ↔ ∀ i j, (γ : Matrix ι ι R) i j - (1 : Matrix ι ι R) i j ∈ RingHom.ker f := by
  rw [MonoidHom.mem_ker, SpecialLinearGroup.ext_iff]
  simp only [map_apply_coe, coe_one, ← Matrix.map_one f (map_zero _) (map_one _),
    Matrix.map_apply, RingHom.mem_ker, map_sub, sub_eq_zero]

/-- The kernels of base change on `SL(ι, -)` grow with the kernel of the ring hom:
`ker f ≤ ker g` gives `ker (map f) ≤ ker (map g)`. -/
theorem ker_map_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {R S T : Type*} [CommRing R]
    [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T} (h : RingHom.ker f ≤ RingHom.ker g) :
    (map (n := ι) f).ker ≤ (map g).ker := fun _ hγ ↦
  mem_ker_map_iff.2 fun i j ↦ h (mem_ker_map_iff.1 hγ i j)

/-- **Entrywise kernel test**: `γ ∈ SL(ι, ℤ)` lies in the principal congruence subgroup of level
`N`, the kernel of reduction modulo `N`, iff it is congruent to the identity modulo `N`
entrywise. -/
theorem mem_ker_map_intCast_zmod_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {γ : SpecialLinearGroup ι ℤ} :
    γ ∈ (map (Int.castRingHom (ZMod N))).ker ↔
      ∀ i j, (N : ℤ) ∣ (γ : Matrix ι ι ℤ) i j - if i = j then 1 else 0 := by
  simp only [mem_ker_map_iff, RingHom.mem_ker, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Matrix.one_apply]

/-- **Entrywise kernel test modulo an ideal**: `γ ∈ SL(ι, A)` lies in the principal congruence
subgroup of level `I`, the kernel of reduction modulo `I`, iff it is congruent to the identity
modulo `I` entrywise. -/
theorem mem_ker_map_quotientMk_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*}
    [CommRing A] {I : Ideal A} {γ : SpecialLinearGroup ι A} :
    γ ∈ (map (Ideal.Quotient.mk I)).ker ↔
      ∀ i j, (γ : Matrix ι ι A) i j - (1 : Matrix ι ι A) i j ∈ I := by
  rw [mem_ker_map_iff, Ideal.mk_ker]

/-- An off-diagonal entry of a matrix of `SL(ι, A)` in the kernel of reduction modulo `I` lies
in `I`. -/
theorem apply_mem_of_mem_ker_map_quotientMk {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*}
    [CommRing A] {I : Ideal A} {g : SpecialLinearGroup ι A}
    (hg : g ∈ (map (Ideal.Quotient.mk I)).ker) {i j : ι} (hij : i ≠ j) : g i j ∈ I := by
  simpa [Matrix.one_apply_ne hij] using mem_ker_map_quotientMk_iff.1 hg i j

/-- A diagonal entry of a matrix of `SL(ι, A)` in the kernel of reduction modulo `I` is congruent
to `1` modulo `I`. -/
theorem apply_self_sub_one_mem_of_mem_ker_map_quotientMk {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type*} [CommRing A] {I : Ideal A} {g : SpecialLinearGroup ι A}
    (hg : g ∈ (map (Ideal.Quotient.mk I)).ker) (i : ι) : g i i - 1 ∈ I := by
  simpa using mem_ker_map_quotientMk_iff.1 hg i i

/-- Principal congruence subgroups decrease with the level: `I ≤ J` gives `Γ(I) ≤ Γ(J)`. -/
theorem ker_map_quotientMk_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*}
    [CommRing A] {I J : Ideal A} (h : I ≤ J) :
    (map (n := ι) (Ideal.Quotient.mk I)).ker ≤ (map (Ideal.Quotient.mk J)).ker :=
  ker_map_mono (by rwa [Ideal.mk_ker, Ideal.mk_ker])

/-- A ring homomorphism `f` carrying `I` into `J` carries the principal congruence subgroup of
level `I` into that of level `J`. -/
theorem map_mem_ker_map_quotientMk {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Type*}
    [CommRing A] [CommRing B] {I : Ideal A} {J : Ideal B} {f : A →+* B} (h : I ≤ J.comap f)
    {g : SpecialLinearGroup ι A} (hg : g ∈ (map (Ideal.Quotient.mk I)).ker) :
    map f g ∈ (map (Ideal.Quotient.mk J)).ker :=
  mem_ker_map_quotientMk_iff.2 fun i j ↦ by
    simpa [Matrix.one_apply, apply_ite f] using h (mem_ker_map_quotientMk_iff.1 hg i j)

/-- The homomorphism between principal congruence subgroups induced by a ring homomorphism `f`
carrying `I` into `J`: it applies `f` to the entries. -/
def kerMap {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (h : I ≤ J.comap f) :
    (map (n := ι) (Ideal.Quotient.mk I)).ker →* (map (n := ι) (Ideal.Quotient.mk J)).ker :=
  ((map f).comp (Subgroup.subtype _)).codRestrict _ fun g ↦
    map_mem_ker_map_quotientMk h g.property

@[simp]
theorem coe_kerMap {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (h : I ≤ J.comap f)
    (g : (map (n := ι) (Ideal.Quotient.mk I)).ker) :
    (kerMap f h g : SpecialLinearGroup ι B) = map f (g : SpecialLinearGroup ι A) :=
  (rfl)

/-- The identity ring homomorphism induces the identity of a principal congruence subgroup. -/
@[simp]
theorem kerMap_id {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A] {I : Ideal A} :
    kerMap (RingHom.id A) (Ideal.comap_id I).ge =
      MonoidHom.id (map (n := ι) (Ideal.Quotient.mk I)).ker :=
  MonoidHom.ext fun g ↦ Subtype.ext <| by simp

/-- The homomorphisms between principal congruence subgroups compose according to the ring
homomorphisms. -/
@[simp]
theorem kerMap_kerMap {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C : Type*} [CommRing A]
    [CommRing B] [CommRing C] {I : Ideal A} {J : Ideal B} {K : Ideal C} (g : B →+* C) (f : A →+* B)
    (hg : J ≤ K.comap g) (hf : I ≤ J.comap f) (x : (map (n := ι) (Ideal.Quotient.mk I)).ker) :
    kerMap g hg (kerMap f hf x) = kerMap (g.comp f) (hf.trans (Ideal.comap_mono hg)) x :=
  Subtype.ext <| by simp [← map_comp_map]

section Congruence

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Reduction of special linear matrices modulo the zero ideal has trivial kernel. -/
@[simp] theorem ker_map_quotientMk_bot :
    (map (n := n) (Ideal.Quotient.mk (⊥ : Ideal R))).ker = ⊥ :=
  MonoidHom.ker_eq_bot _ (map_injective
    ((Ideal.Quotient.mk_bijective_iff_eq_bot (⊥ : Ideal R)).2 rfl).1)

/-- Every special linear matrix reduces to the identity modulo the unit ideal. -/
@[simp] theorem ker_map_quotientMk_top :
    (map (n := n) (Ideal.Quotient.mk (⊤ : Ideal R))).ker = ⊤ := by
  ext A
  simp only [mem_ker_map_quotientMk_iff, Submodule.mem_top, implies_true, Subgroup.mem_top]

/-- `-I = I` in `SL(n, R ⧸ I)`, for a nonempty index type, exactly when `2 ∈ I`. -/
theorem neg_one_eq_one_iff_two_mem [Nonempty n] [Fact (Even (Fintype.card n))] (I : Ideal R) :
    (-1 : SpecialLinearGroup n (R ⧸ I)) = 1 ↔ (2 : R) ∈ I := by
  rw [neg_one_eq_one_iff, neg_eq_iff_add_eq_zero, one_add_one_eq_two,
    ← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]

/-- A ring isomorphism `e` carries the kernel of special linear reduction modulo `I` to the
kernel of reduction modulo `I.map e`. -/
@[simp] theorem _root_.RingEquiv.map_specialLinearGroup_ker_map_quotientMk {S : Type*} [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    ((map (n := n) (Ideal.Quotient.mk I)).ker).map (map (e : R →+* S)) =
      (map (n := n) (Ideal.Quotient.mk (I.map e))).ker := by
  let q := Ideal.quotientEquiv I (I.map (e : R →+* S)) e rfl
  have hq : (q.symm : _ →+* _).comp (Ideal.Quotient.mk (I.map e)) =
      (Ideal.Quotient.mk I).comp (e.symm : S →+* R) := by
    exact Ideal.quotientMap_comp_mk (Ideal.map_comap_of_equiv e).le
  have hcomm :
      (map (n := n) (Ideal.Quotient.mk I)).comp (mapEquiv n e).symm =
        ((mapEquiv n q).symm : _ →* _).comp
          (map (n := n) (Ideal.Quotient.mk (I.map (e : R →+* S)))) := by
    simp only [symm_mapEquiv, toMonoidHom_mapEquiv, map_comp_map, hq]
  simpa only [MonoidHom.ker_comp_mulEquiv, MulEquiv.symm_symm, toMonoidHom_mapEquiv,
    MonoidHom.ker_mulEquiv_comp] using congrArg MonoidHom.ker hcomm

end Congruence

end Matrix.SpecialLinearGroup
