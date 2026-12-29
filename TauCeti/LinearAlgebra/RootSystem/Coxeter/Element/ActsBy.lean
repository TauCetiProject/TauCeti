/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Coxeter.Basic
public import TauCeti.LinearAlgebra.RootSystem.Basic
public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
public import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.LinearAlgebra.Charpoly.Comp

/-!
# From Weyl-group elements to integer matrices on the simple roots

For a base `b` of a root pairing `P`, an element `w` of the Weyl group *acts by* the integer matrix
`W` (`RootPairing.Base.ActsBy b w W`) if `w • αⱼ = ∑ₖ W k j • αₖ` for every simple root `αⱼ`.
Acting-by is multiplicative, and the simple reflection `sᵢ` acts by `reflMatrix b.cartanMatrix i`.
The action is faithful for a finite anisotropic root pairing over a domain, in particular for a
crystallographic one in characteristic zero (`RootPairing.weylGroup.eq_one_of_forall_smul_root_eq`;
the roots need not span), so the order of `w` is the order of `W`.

Every element of the Weyl group acts by some integer matrix, because every root is an integer
combination of the simple roots. When the roots span, the simple roots form a basis of the weight
space and `W` is the matrix of `w` in that basis. In general `w` acts trivially modulo the span of
the simple roots, so if the weight space is finite free, the characteristic polynomial of `w` is
that of `W` times a power of `X - 1`. So the characteristic polynomial of every Weyl-group element
on a finite free weight space has integer coefficients, and its roots are closed under Galois
conjugation.

## Main results

* `RootPairing.Base.weylGroupToMatrix`: the integral matrix representation in simple-root
  coordinates, with coefficients cast to any ring.
* `RootPairing.Base.actsBy_weylGroupToMatrix`: the integer matrix of a Weyl-group element
  describes its action on the simple roots.
* `RootPairing.Base.weylGroupToMatrix_injective`: the integer matrix representation is faithful.
* `RootPairing.Base.actsBy_wordProd`: a word in the simple reflections acts by the product of the
  corresponding reflection matrices.
* `RootPairing.Base.ActsBy.orderOf_eq`: if `w` acts by `W`, then `orderOf w = orderOf W`.
* `RootPairing.Base.exists_actsBy`: every element of the Weyl group acts by an integer matrix.
* `RootPairing.Base.ActsBy.toMatrix_weylGroupRootRep` and
  `RootPairing.Base.ActsBy.charpoly_weylGroupRootRep`: for a root system, the integer matrix of `w`
  is its matrix on the weight space in the basis of simple roots, so the two have the same
  characteristic polynomial.
* `RootPairing.Base.ActsBy.charpoly_weylGroupRootRep_eq_pow_mul`: on a finite free weight space,
  which the roots need not span, the characteristic polynomial of `w` is that of its integer matrix
  times a power of `X - 1`.
* `RootPairing.Base.exists_charpoly_weylGroupRootRep_eq_map`: the characteristic polynomial of
  every Weyl-group element on a finite free weight space has integer coefficients.
* `RootPairing.Base.exists_charpoly_weylGroupRootRep_eq_map_rat`: over a `ℚ`-algebra, the same
  characteristic polynomial has rational coefficients.
* `RootPairing.exists_map_int_eq_charpoly_weylGroupRootRep` and
  `RootPairing.exists_map_rat_eq_charpoly_weylGroupRootRep`: the same two results without choosing
  a base, for a finite reduced crystallographic root system in characteristic zero.
* `RootPairing.Base.orderOf_wordProd_of_cartanMatrix_eq`: for a base whose Cartan matrix is `A` up
  to a relabelling `e`, the Coxeter element spelled in the order `e` has the order of
  `coxeterElement A`.
* `RootPairing.Base.exists_weylGroupToMatrix_eq_reindex`: two Weyl groups whose bases have the
  same Cartan matrix up to relabelling act by the same integer matrices.
-/

public section

open Matrix Submodule TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [DecidableEq ι] [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- The Weyl-group element `w` sends the simple root `αⱼ` of `b` to `∑ₖ W k j • αₖ`. -/
def ActsBy (b : P.Base) (w : P.weylGroup) (W : Matrix b.support b.support ℤ) : Prop :=
  ∀ j : b.support, w • P.root j = ∑ k, W k j • P.root k

omit [DecidableEq ι] in
/-- The defining property of `RootPairing.Base.ActsBy`. -/
theorem actsBy_iff {b : P.Base} {w : P.weylGroup} {W : Matrix b.support b.support ℤ} :
    ActsBy b w W ↔ ∀ j : b.support, w • P.root j = ∑ k, W k j • P.root k :=
  Iff.rfl

/-- The identity of the Weyl group acts by the identity matrix. -/
theorem actsBy_one (b : P.Base) : ActsBy b 1 1 := by
  intro j
  simp [Matrix.one_apply, ite_smul]

omit [DecidableEq ι] in
/-- Acting-by is multiplicative. -/
theorem ActsBy.mul {b : P.Base} {v w : P.weylGroup} {V W : Matrix b.support b.support ℤ}
    (hv : ActsBy b v V) (hw : ActsBy b w W) : ActsBy b (v * w) (V * W) := by
  intro j
  calc (v * w) • P.root j = v • (w • P.root j) := mul_smul v w _
    _ = v • ∑ k, W k j • P.root k := by rw [hw j]
    _ = ∑ k, W k j • (v • P.root k) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => smul_comm v _ _
    _ = ∑ k, W k j • ∑ l, V l k • P.root l := Finset.sum_congr rfl fun k _ => by rw [hv k]
    _ = ∑ l, (V * W) l j • P.root l := by
        simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

/-- If `w` acts by `W`, then `w ^ k` acts by `W ^ k`. -/
theorem ActsBy.pow {b : P.Base} {w : P.weylGroup} {W : Matrix b.support b.support ℤ}
    (h : ActsBy b w W) (k : ℕ) : ActsBy b (w ^ k) (W ^ k) := by
  induction k with
  | zero => simpa using actsBy_one b
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- The simple reflection `sᵢ` acts by `reflMatrix b.cartanMatrix i`. -/
theorem actsBy_ofIdx [P.IsCrystallographic] (b : P.Base) (i : b.support) :
    ActsBy b (weylGroup.ofIdx P i) (reflMatrix b.cartanMatrix i) := by
  intro j
  rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply_root]
  simp only [reflMatrix_apply, sub_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  rw [← Int.cast_smul_eq_zsmul R (b.cartanMatrix j i), ← eq_intCast (algebraMap ℤ R),
    b.algebraMap_cartanMatrixIn_apply (S := ℤ)]

variable [P.IsCrystallographic]

/-- A word in the simple reflections acts by the product of the corresponding reflection
matrices. -/
theorem actsBy_wordProd (b : P.Base) (l : List b.support) :
    ActsBy b (wordProd P b l) (l.map (reflMatrix b.cartanMatrix)).prod := by
  induction l with
  | nil => simpa [wordProd_nil] using actsBy_one b
  | cons i l ih =>
    simpa only [wordProd_cons, List.map_cons, List.prod_cons] using
      (actsBy_ofIdx b i).mul ih

/-- An element acting trivially on the simple roots is trivial. -/
theorem ActsBy.eq_one [Finite ι] [IsDomain R] [CharZero R] {b : P.Base}
    {w : P.weylGroup} (h : ActsBy b w 1) : w = 1 := by
  have := Fintype.ofFinite ι
  have hfix : ∀ j : b.support, w • P.root j = P.root j := fun j => by
    simpa [Matrix.one_apply, ite_smul] using h j
  have hspan : ∀ x ∈ span ℤ (P.root '' b.support), w • x = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hfix ⟨j, hj⟩
    | zero => exact smul_zero w
    | add x y _ _ hx hy => rw [smul_add, hx, hy]
    | smul n x _ hx => rw [smul_comm w n x, hx]
  exact weylGroup.eq_one_of_forall_smul_root_eq fun i => hspan _ (b.root_mem_span_int i)

omit [DecidableEq ι] [P.IsCrystallographic] in
/-- The matrix by which an element acts is unique. -/
theorem ActsBy.unique [CharZero R] {b : P.Base} {w : P.weylGroup}
    {V W : Matrix b.support b.support ℤ} (hV : ActsBy b w V) (hW : ActsBy b w W) : V = W := by
  have hli : LinearIndependent ℤ (fun k : b.support => P.root k) :=
    b.linearIndepOn_root.restrict_scalars' ℤ
  ext k j
  have h0 : ∑ l, (V l j - W l j) • P.root l = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hV j, ← hW j, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 k)

omit [DecidableEq ι] [P.IsCrystallographic] in
private theorem actsBy_rootCoefficients [CharZero R] (b : P.Base) (w : P.weylGroup) :
    b.ActsBy w (fun i j ↦ b.rootCoefficients (P.weylGroupToPerm w j) i) := by
  intro j
  rw [P.weylGroup_apply_root, b.sum_rootCoefficients_smul_root]

omit [P.IsCrystallographic] in
/-- The Weyl group acts on the simple-root coordinates by integer matrices, cast to `S`. -/
noncomputable def weylGroupToMatrix [CharZero R] (b : P.Base) (S : Type*) [Ring S] :
    P.weylGroup →* Matrix b.support b.support S where
  toFun w := (Int.castRingHom S).mapMatrix (fun i j ↦
    b.rootCoefficients (P.weylGroupToPerm w j) i)
  map_one' := by
    simpa only [map_one] using congrArg (Int.castRingHom S).mapMatrix
      ((actsBy_rootCoefficients b 1).unique (actsBy_one b))
  map_mul' v w := by
    exact (congrArg (Int.castRingHom S).mapMatrix
      ((actsBy_rootCoefficients b (v * w)).unique
        ((actsBy_rootCoefficients b v).mul (actsBy_rootCoefficients b w)))).trans
      (map_mul (Int.castRingHom S).mapMatrix _ _)

omit [P.IsCrystallographic] in
/-- Each column is the simple-root coefficient vector of the corresponding transported root. -/
@[simp]
theorem weylGroupToMatrix_apply [CharZero R] (b : P.Base) (S : Type*) [Ring S]
    (w : P.weylGroup) (i j : b.support) :
    b.weylGroupToMatrix S w i j = (b.rootCoefficients (P.weylGroupToPerm w j) i : S) := by
  have h := RingHom.mapMatrix_apply (Int.castRingHom S)
    (fun p q : b.support ↦ b.rootCoefficients (P.weylGroupToPerm w q) p)
  rw [weylGroupToMatrix, MonoidHom.coe_mk, OneHom.coe_mk]
  exact (congrFun (congrFun h i) j).trans
    (Matrix.map_apply.trans (congrFun Int.coe_castRingHom _))

omit [P.IsCrystallographic] in
/-- The integer matrix of a Weyl-group element gives its action on the simple roots. -/
theorem actsBy_weylGroupToMatrix [CharZero R] (b : P.Base) (w : P.weylGroup) :
    b.ActsBy w (b.weylGroupToMatrix ℤ w) := by
  intro j
  simpa only [weylGroupToMatrix_apply, ← Int.coe_castRingHom, Int.castRingHom_int,
    RingHom.id_apply] using actsBy_rootCoefficients b w j

/-- **The integer matrix representation of the Weyl group is faithful.** -/
theorem weylGroupToMatrix_injective [CharZero R] [Finite ι] [IsDomain R] (b : P.Base) :
    Function.Injective (b.weylGroupToMatrix ℤ) := by
  intro v w h
  refine inv_mul_eq_one.1 (ActsBy.eq_one (b := b) ?_)
  have h₁ := actsBy_weylGroupToMatrix b (v⁻¹ * w)
  rwa [map_mul, ← h, ← map_mul, inv_mul_cancel, map_one] at h₁

/-- If `w` acts by the integer matrix `W`, then `w` and `W` have the same order. -/
theorem ActsBy.orderOf_eq [CharZero R] [Finite ι] [IsDomain R] {b : P.Base}
    {w : P.weylGroup} {W : Matrix b.support b.support ℤ} (h : ActsBy b w W) :
    orderOf w = orderOf W := by
  refine orderOf_eq_orderOf_iff.2 fun k => ⟨fun hk => ?_, fun hk => ?_⟩
  · exact (h.pow k).unique (by simpa [hk] using actsBy_one b)
  · exact ActsBy.eq_one (by simpa [hk] using h.pow k)

/-! ### The matrix of the reflection representation -/

omit [DecidableEq ι] [P.IsCrystallographic] in
/-- **Every element of the Weyl group acts by an integer matrix**, since it permutes the roots, and
every root is an integer combination of the simple roots. -/
theorem exists_actsBy (b : P.Base) (w : P.weylGroup) :
    ∃ W : Matrix b.support b.support ℤ, ActsBy b w W := by
  choose f hf using fun j : b.support ↦ (Submodule.mem_span_image_finset_iff_exists_fun ℤ).1
    (b.root_mem_span_int (P.weylGroupToPerm w j))
  exact ⟨fun k j ↦ f j k, fun j ↦ by rw [P.weylGroup_apply_root, ← hf j]⟩

open Polynomial in
omit [P.IsCrystallographic] in
/-- If `w` acts on the simple roots by the integer matrix `W`, and the weight space `M` is finite
free, then the characteristic polynomial of `w` on `M` is that of `W` times a power of `X - 1`. The
exponent is the difference of the ranks, which is `0` for a root system
(`RootPairing.Base.ActsBy.charpoly_weylGroupRootRep`). -/
theorem ActsBy.charpoly_weylGroupRootRep_eq_pow_mul [Module.Free R M] [Module.Finite R M]
    {b : P.Base} {w : P.weylGroup} {W : Matrix b.support b.support ℤ} (h : ActsBy b w W) :
    (P.weylGroupRootRep w).charpoly =
      (X - 1) ^ (Module.finrank R M - b.support.card) * W.charpoly.map (Int.castRingHom R) := by
  nontriviality R
  let U := Fintype.linearCombination R (fun i : b.support ↦ P.root i)
  have hli : LinearIndependent R (fun i : b.support ↦ P.root i) := b.linearIndepOn_root
  have hU : Function.Injective U := hli.fintypeLinearCombination_injective
  -- `V x` lists the coefficients of `w x - x` in the simple roots.
  obtain ⟨V, hUV⟩ := TauCeti.exists_comp_eq_of_range_le (a := P.weylGroupRootRep w - 1) (b := U) (by
    rintro _ ⟨x, rfl⟩
    rw [Fintype.range_linearCombination,
      show Set.range (fun i : b.support ↦ P.root i) = P.root '' b.support from
        (Set.image_eq_range _ _).symm, b.span_root_support]
    simpa using weylGroup.smul_sub_mem_rootSpan w x)
  have hVU : V ∘ₗ U - (-1 : R) • 1 = (W.map (Int.castRingHom R)).mulVecLin := by
    refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring (hU ?_)
    have h₁ : U (V (P.root j)) + P.root j = ∑ k, W k j • P.root k := by
      rw [← LinearMap.comp_apply, hUV, ← h j]
      simp
    simpa [U, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul, add_smul,
      Finset.sum_add_distrib, Pi.single_apply] using h₁
  have hle : Module.finrank R (b.support → R) ≤ Module.finrank R M := by
    simpa using hli.fintype_card_le_finrank
  rw [show P.weylGroupRootRep w = U ∘ₗ V - (-1 : R) • 1 by simp [hUV],
    LinearMap.charpoly_comp_sub_smul_one V U _ hle, hVU, Matrix.charpoly_mulVecLin,
    Matrix.charpoly_map]
  simp [sub_eq_add_neg]

open Polynomial in
omit [DecidableEq ι] [P.IsCrystallographic] in
/-- **The characteristic polynomials of the Weyl group are integral**: if the root pairing has a
base and the weight space is finite free, every Weyl-group element has a characteristic polynomial
on the weight space with integer coefficients. The roots need not span. -/
theorem exists_charpoly_weylGroupRootRep_eq_map [Module.Free R M] [Module.Finite R M]
    (b : P.Base) (w : P.weylGroup) :
    ∃ p : Polynomial ℤ, p.map (Int.castRingHom R) = (P.weylGroupRootRep w).charpoly := by
  classical
  obtain ⟨W, hW⟩ := b.exists_actsBy w
  exact ⟨(X - 1) ^ (Module.finrank R M - b.support.card) * W.charpoly, by
    simp [hW.charpoly_weylGroupRootRep_eq_pow_mul]⟩

omit [DecidableEq ι] [P.IsCrystallographic] in
/-- **The characteristic polynomials of the Weyl group are rational**: over a `ℚ`-algebra, if
the root pairing has a base and the weight space is finite free, every Weyl-group element has a
characteristic polynomial on the weight space with rational coefficients. -/
theorem exists_charpoly_weylGroupRootRep_eq_map_rat [Algebra ℚ R] [Module.Free R M]
    [Module.Finite R M] (b : P.Base) (w : P.weylGroup) :
    ∃ q : Polynomial ℚ, q.map (algebraMap ℚ R) = (P.weylGroupRootRep w).charpoly := by
  obtain ⟨p, hp⟩ := b.exists_charpoly_weylGroupRootRep_eq_map w
  refine ⟨p.map (Int.castRingHom ℚ), ?_⟩
  rw [Polynomial.map_map, ← hp]
  congr 1
  exact Subsingleton.elim _ _

section RootSystem

variable [P.IsRootSystem]

omit [P.IsCrystallographic] in
/-- If `w` acts by `W`, then `W`, read in `R`, is the matrix of `w` acting on the weight space in
the basis of simple roots of the root system. -/
theorem ActsBy.toMatrix_weylGroupRootRep {b : P.Base} {w : P.weylGroup}
    {W : Matrix b.support b.support ℤ} (h : ActsBy b w W) :
    LinearMap.toMatrix b.toWeightBasis b.toWeightBasis (P.weylGroupRootRep w) =
      W.map (Int.castRingHom R) := by
  ext k j
  have hj : w • P.root j = ∑ l, (W l j : R) • b.toWeightBasis l := by
    simp only [h j, Base.toWeightBasis_apply, Int.cast_smul_eq_zsmul]
  rw [LinearMap.toMatrix_apply, Base.toWeightBasis_apply, weylGroupRootRep_apply, hj,
    Module.Basis.repr_sum_self]
  simp

omit [P.IsCrystallographic] in
/-- **Integrality of the characteristic polynomial.** If `w` acts on the simple roots of a root
system by the integer matrix `W`, then the characteristic polynomial of `w` acting on the weight
space is the characteristic polynomial of `W`, with its coefficients cast to `R`. -/
theorem ActsBy.charpoly_weylGroupRootRep [Module.Free R M] [Module.Finite R M] {b : P.Base}
    {w : P.weylGroup} {W : Matrix b.support b.support ℤ} (h : ActsBy b w W) :
    (P.weylGroupRootRep w).charpoly = W.charpoly.map (Int.castRingHom R) := by
  nontriviality R
  simp [h.charpoly_weylGroupRootRep_eq_pow_mul, Module.finrank_eq_card_basis b.toWeightBasis]

end RootSystem

/-! ### Relabelling along a Dynkin numbering -/

/-- The product of the simple-reflection matrices of `b`, in the order `e`, is the Coxeter
element of `A`, relabelled. -/
theorem prod_reflMatrix_eq {n : ℕ} (b : P.Base) (A : Matrix (Fin n) (Fin n) ℤ)
    (e : b.support ≃ Fin n) (hA : ∀ i j, b.cartanMatrix i j = A (e i) (e j)) :
    (((List.finRange n).map e.symm).map (reflMatrix b.cartanMatrix)).prod =
      reindexAlgEquiv ℤ ℤ e.symm (coxeterElement A) := by
  have hC : b.cartanMatrix = A.submatrix e e := by ext i j; exact hA i j
  rw [hC, coxeterElement, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, reflMatrix_submatrix, _root_.Equiv.apply_symm_apply,
    coe_reindexAlgEquiv, reindex_apply, _root_.Equiv.symm_symm]

omit [DecidableEq ι] in
/-- **The Weyl-group Coxeter element has the order of the Coxeter element of its Cartan
matrix.** -/
theorem orderOf_wordProd_of_cartanMatrix_eq [CharZero R] [Finite ι] [IsDomain R] {n : ℕ}
    (b : P.Base)
    (A : Matrix (Fin n) (Fin n) ℤ) (e : b.support ≃ Fin n)
    (hA : ∀ i j, b.cartanMatrix i j = A (e i) (e j)) :
    orderOf (wordProd P b ((List.finRange n).map e.symm)) = orderOf (coxeterElement A) := by
  classical
  rw [(actsBy_wordProd b _).orderOf_eq, prod_reflMatrix_eq b A e hA]
  exact orderOf_injective (reindexAlgEquiv ℤ ℤ e.symm).toRingEquiv.toMulEquiv.toMonoidHom
    (reindexAlgEquiv ℤ ℤ e.symm).injective _

/-- **Weyl groups with the same Cartan matrix act by the same integer matrices.** Let `e`
identify the simple roots of a base `b` of `P` with those of a base `b₂` of `P₂`, compatibly
with their Cartan matrices; the two root pairings may have different coefficient rings. Then
the integer matrix by which an element of the Weyl group of `P` acts on the simple roots of `b`,
relabelled along `e`, is the integer matrix of an element of the Weyl group of `P₂`. -/
theorem exists_weylGroupToMatrix_eq_reindex [CharZero R] [Finite ι] [IsDomain R] [P.IsReduced]
    {ι₂ R₂ M₂ N₂ : Type*} [DecidableEq ι₂] [CommRing R₂] [CharZero R₂] [AddCommGroup M₂]
    [Module R₂ M₂] [AddCommGroup N₂] [Module R₂ N₂] {P₂ : RootPairing ι₂ R₂ M₂ N₂}
    [P₂.IsCrystallographic] (b : P.Base) (b₂ : P₂.Base) (e : b.support ≃ b₂.support)
    (he : ∀ i j, b₂.cartanMatrix (e i) (e j) = b.cartanMatrix i j) (w : P.weylGroup) :
    ∃ w₂ : P₂.weylGroup,
      b₂.weylGroupToMatrix ℤ w₂ = reindexAlgEquiv ℤ ℤ e (b.weylGroupToMatrix ℤ w) := by
  obtain ⟨l, rfl⟩ := exists_wordProd_eq P b w
  refine ⟨wordProd P₂ b₂ (l.map e), ?_⟩
  -- The Cartan matrix of `b₂` is that of `b` relabelled along `e`, and so are its simple
  -- reflection matrices (`Matrix.reflMatrix_submatrix`).
  have hC : b₂.cartanMatrix = reindex e e b.cartanMatrix := by
    ext i j; simpa using he (e.symm i) (e.symm j)
  rw [(actsBy_weylGroupToMatrix b₂ _).unique (actsBy_wordProd b₂ _),
    (actsBy_weylGroupToMatrix b _).unique (actsBy_wordProd b _), hC]
  simp [map_list_prod, Function.comp_def, reflMatrix_submatrix]

end RootPairing.Base

namespace RootPairing

/-! ### Integral characteristic polynomials without choosing a base -/

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N) [P.IsCrystallographic]
  [P.IsReduced] [P.IsRootSystem]

/-- On a finite reduced crystallographic root system in characteristic zero, the characteristic
polynomial of any Weyl-group element on `M` is the scalar extension of an integer polynomial. -/
theorem exists_map_int_eq_charpoly_weylGroupRootRep (w : P.weylGroup) :
    letI := P.finite_weight_of_isRootSystem
    ∃ p : Polynomial ℤ, p.map (algebraMap ℤ K) = (P.weylGroupRootRep w).charpoly := by
  let := P.finite_weight_of_isRootSystem
  obtain ⟨b⟩ := P.nonempty_base
  simpa only [algebraMap_int_eq] using b.exists_charpoly_weylGroupRootRep_eq_map w

/-- On a finite reduced crystallographic root system in characteristic zero, the characteristic
polynomial of any Weyl-group element on `M` is the scalar extension of a rational polynomial. -/
theorem exists_map_rat_eq_charpoly_weylGroupRootRep (w : P.weylGroup) :
    letI := P.finite_weight_of_isRootSystem
    ∃ p : Polynomial ℚ, p.map (algebraMap ℚ K) = (P.weylGroupRootRep w).charpoly := by
  let := P.finite_weight_of_isRootSystem
  obtain ⟨b⟩ := P.nonempty_base
  exact b.exists_charpoly_weylGroupRootRep_eq_map_rat w

end RootPairing

end
