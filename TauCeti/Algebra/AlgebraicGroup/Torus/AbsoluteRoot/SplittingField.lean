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
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.ScalarConjugation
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
    rw [mem_kerOfSurjective, BialgHom.characterRestriction_mkQuotient_eq_zero_iff])
  simp only [Field.absoluteGaloisGroup.smul_def] at hσ
  rw [T.absoluteWeylGroup_def, CommHopfAlgCat.toMulAut_absoluteGaloisGroup]
  refine BialgHom.toMulAut_mem_weylGroup _ (CommHopfAlgCat.mkQuotient_surjective H.obj T)
    (fun x ↦ ?_) hu
  -- The torus `S'` is defined over `K`, so it is its own conjugate by `σ`.
  rw [← S'.hom_scalarConj_coordinateMap_smul, S.scalarConj_comapOfIso_baseChange hσ]

end TauCeti
