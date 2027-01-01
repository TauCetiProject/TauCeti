/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Galois automorphisms fixing a splitting field of a group act through the Weyl group

Let `G` be an affine group of finite type over a field `k`, and `T` a torus in `G` which is a
maximal torus over the algebraic closure. Suppose that over an extension `K` of `k` in the algebraic
closure `G` has a split maximal torus `S`. The torus `T` need not split over `K`, so an absolute
Galois automorphism `σ` fixing `K` can act nontrivially on the characters of `T`. This file proves
that `σ` acts on them through the absolute Weyl group
(`TauCeti.HopfIdeal.toMulAut_mem_absoluteWeylGroup_of_splitMaximalTorus`).

Over the algebraic closure, some point `g` conjugates `S` to `T`. As `σ` fixes the characters of
`S`, the point `σ(g)` also conjugates `S` to `T`, and the action of `σ` on the characters of `T` is
that of a point `σ(g) g⁻¹` of the normalizer. The argument uses no reductivity, and it holds in all
characteristics.

## Main results

* `TauCeti.SplitMaximalTorus.comapOfIso_baseChange_coordinateMap_smul`: the coordinate map of a
  split torus over `K` commutes with the automorphisms of a larger field that fix `K`.
* `TauCeti.HopfIdeal.toMulAut_mem_absoluteWeylGroup_of_splitMaximalTorus`: the absolute Galois
  automorphisms fixing a splitting field of `G` act on the characters of `T` through the absolute
  Weyl group.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.10 and §21.1.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {K : Type u} [Field K] [Algebra k K]

/-- **The coordinate map of a split maximal torus over `K` commutes with the automorphisms fixing
`K`.** Let `S` be a split maximal torus of `G_K`, and let `σ` be an automorphism over `k` of an
extension `L` of `K` which fixes `K`. Regard the base change of `S` to `L` as a torus of `G_L`. Then
restriction of functions from `G_L` to this torus carries the action of `σ` on the functions on
`G_L` to the action on the coefficients of Laurent polynomials. -/
theorem SplitMaximalTorus.comapOfIso_baseChange_coordinateMap_smul {L : Type u}
    [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] {r : ℕ}
    (S : SplitMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H.obj) r) {σ : L ≃ₐ[k] L}
    (hσ : ∀ a : K, σ (algebraMap K L a) = algebraMap K L a) (x : L ⊗[k] H.obj) :
    ((S.baseChange L).comapOfIso
        (CommHopfAlgCat.baseChangeTowerIso (E := K) k L H.obj).symm).coordinateMap.hom (σ • x) =
      MonoidAlgebra.mapRingEquiv _ σ.toRingEquiv (((S.baseChange L).comapOfIso
        (CommHopfAlgCat.baseChangeTowerIso (E := K) k L H.obj).symm).coordinateMap.hom x) := by
  have h1 (h : H.obj) :=
    DiagonalizableGroup.baseChangeTowerIso_inv_comp_baseChangeMap_comp_hom_one_tmul (K := L)
      S.coordinateMap h
  rw [SplitMaximalTorus.comapOfIso_coordinateMap, SplitMaximalTorus.baseChange_coordinateMap]
  induction x using TensorProduct.inductionOn with
  | add y z hy hz => simp only [ScalarAut.smul_add_tensor, map_add, hy, hz]
  | tmul a h =>
    have hs (a : L) : a ⊗ₜ[k] h = a • (1 : L) ⊗ₜ[k] h := by simp [TensorProduct.smul_tmul']
    rw [ScalarAut.smul_tmul, hs, hs a, map_smul, map_smul, Iso.symm_hom, h1]
    induction S.coordinateMap.hom (1 ⊗ₜ h) using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, smul_add, hy, hz]
    | single m b => simp [hσ]

/-- **The absolute Galois automorphisms fixing a splitting field of `G` act through the Weyl
group.** Let `T` be a torus of `G` which is maximal over the algebraic closure, and let `K` be an
extension of `k` in the algebraic closure over which `G` has a split maximal torus. Then every
absolute Galois automorphism fixing `K` acts on the characters of `T` as an element of the absolute
Weyl group. -/
theorem HopfIdeal.toMulAut_mem_absoluteWeylGroup_of_splitMaximalTorus
    [Algebra K (AlgebraicClosure k)] [IsScalarTower k K (AlgebraicClosure k)] {r : ℕ}
    (S : SplitMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H.obj) r) {T : HopfIdeal k H.obj}
    (h : IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T))
    {σ : Field.absoluteGaloisGroup k} (hσ : ∀ a : K,
      σ • algebraMap K (AlgebraicClosure k) a = algebraMap K (AlgebraicClosure k) a) :
    MulDistribMulAction.toMulAut _ _ σ ∈
      T.absoluteWeylGroup h.of_baseChange_of_isAlgebraic.torus := by
  have hT := h.of_baseChange_of_isAlgebraic.torus
  let S' := (S.baseChange (AlgebraicClosure k)).comapOfIso
    (CommHopfAlgCat.baseChangeTowerIso (E := K) k (AlgebraicClosure k) H.obj).symm
  have hsurj := BialgHom.characterRestriction_surjective
    (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top
    (CommHopfAlgCat.mkQuotient_surjective H.obj T)
  obtain ⟨g, hg⟩ := IsMaximalTorus.exists_conjugate_eq S'.isMaximalTorus_definingIdeal h
  obtain ⟨u, hu⟩ := BialgHom.exists_isConjugationEquiv hsurj S'.surjective (g := g) (by
    rw [← S'.definingIdeal_eq_kerOfSurjective, hg]
    ext x
    rw [mem_kerOfSurjective, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff,
      CommHopfAlgCat.hom_baseChangeMap, BialgHom.characterRestriction_eq_iff, map_zero])
  rw [T.absoluteWeylGroup_def, CommHopfAlgCat.toMulAut_absoluteGaloisGroup]
  exact BialgHom.toMulAut_mem_weylGroup _ (CommHopfAlgCat.mkQuotient_surjective H.obj T)
    (S.comapOfIso_baseChange_coordinateMap_smul hσ) hu

end TauCeti
