/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
import TauCeti.Algebra.Homology.ComplexShape.Basic

/-!
# Additivity of relative cubical chains

Let maps `f i : Pᵢ ⟶ X` exhibit a topological pair `X` as the coproduct in `TopPair` of a family
of pairs `Pᵢ = (Xᵢ, Aᵢ)`, as for the disjoint union `∐ᵢ (Xᵢ, Aᵢ)`. Relative normalized cubical
homology carries this cofan to a coproduct cofan in every degree
(`TopPair.isColimitCofanCubicalHomologyOfIsColimit`): the maps `Hₙ(Pᵢ) ⟶ Hₙ(X)` induced by the
`f i` exhibit `Hₙ(X)` as the direct sum of the `Hₙ(Pᵢ)`. This is transported from the additivity
of relative singular homology (`TopPair.isColimitCofanSingularHomologyOfIsColimit`) along the
natural comparison of relative cubical and singular homology (`TopPair.singularCubicalHomologyIso`).

On chains this says that the map `⨁ᵢ N(Pᵢ) ⟶ N(X)` out of the coproduct of the relative cubical
chain complexes, given on the summand of `i` by `f i`, is a quasi-isomorphism
(`TopPair.quasiIso_sigmaDesc_cubicalChainComplexMap`). Chain-level comparisons over the cells of a
CW complex, such as those of Brown's twisted tensor products, assemble the cells in this form.

Given identifications `Mᵢ ≃ₗ[k] Hₙ(Pᵢ; k)`, such a coproduct cofan assembles them into an
identification `⨁ᵢ Mᵢ ≃ₗ[k] Hₙ(X; k)` (`TopPair.cubicalHomologyDirectSumEquiv`), given on the
summand of `i` by the map induced by `f i` (`TopPair.cubicalHomologyDirectSumEquiv_lof`). This is
how a computation of the relative homology over one cell, such as the homology of a fibre over the
cell, becomes the computation over all cells of a given dimension. In particular `Hₙ(X; k)` vanishes
when every `Hₙ(Pᵢ; k)` does (`TopPair.isZero_cubicalHomology_of_isColimit`).

## Main results

* `TopPair.isColimitCofanCubicalHomologyOfSingularHomology`: maps of pairs which exhibit a coproduct
  in relative singular homology do so in relative cubical homology.
* `TopPair.isColimitCofanCubicalHomologyCompOfSingularHomology`: the same for maps of pairs preceded
  by maps inducing isomorphisms on relative cubical homology.
* `TopPair.isColimitCofanCubicalHomologyOfIsColimit`: additivity of relative cubical homology.
* `TopPair.cubicalHomologyDirectSumEquiv`: the identification `⨁ᵢ Mᵢ ≃ₗ[k] Hₙ(X; k)` assembled
  from identifications `Mᵢ ≃ₗ[k] Hₙ(Pᵢ; k)`.
* `TopPair.isZero_cubicalHomology_of_isColimit`: the relative homology of a coproduct of pairs
  vanishes in every degree in which that of each summand does.
* `TopPair.quasiIso_sigmaDesc_cubicalChainComplexMap`: additivity of relative cubical chains, up to
  quasi-isomorphism.
* `TopPair.exists_d_eq_of_sum_sub_d_mem_range`, `TopPair.exists_sub_sum_sub_d_mem_range`: an
  identification `⨁ᵢ H_q(K) ≃ₗ[k] Hₙ(X; k)` whose values are represented by given chains is
  injective and surjective on chains.

## References

* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Princeton, 1952,
  Chapters I–III, the additivity axiom.
* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
-/

public section

open CategoryTheory Limits

universe u

namespace TopPair

variable (k : Type u) [Ring k]

variable {ι : Type u} {P : ι → TopPair.{u}} {X : TopPair.{u}} {f : ∀ i, P i ⟶ X}

/-- **Coproducts of relative cubical homology from relative singular homology**: if maps of
topological pairs `f i : Pᵢ ⟶ X` exhibit the relative singular homology of `X` in degree `n` as the
coproduct of that of the `Pᵢ`, they exhibit its relative normalized cubical homology in degree `n`
as the coproduct of that of the `Pᵢ`. -/
noncomputable def isColimitCofanCubicalHomologyOfSingularHomology {n : ℕ}
    (hc : IsColimit (Cofan.mk (X.singularHomology (ModuleCat.of k k) n)
      fun i ↦ (P i).singularHomologyMap (f i) (ModuleCat.of k k) n)) :
    IsColimit (Cofan.mk ((X.cubicalChainComplex k).homology n)
      fun i ↦ HomologicalComplex.homologyMap (cubicalChainComplexMap k (f i)) n) :=
  have : IsIso (Sigma.desc fun i ↦ (P i).singularHomologyMap (f i) (ModuleCat.of k k) n) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).1 ⟨hc⟩
  have : IsIso (Sigma.desc fun i ↦
      HomologicalComplex.homologyMap (cubicalChainComplexMap k (f i)) n) := by
    -- Each leg is the singular leg conjugated by the comparison isomorphisms.
    rw [show (Sigma.desc fun i ↦
        HomologicalComplex.homologyMap (cubicalChainComplexMap k (f i)) n) =
          (Sigma.mapIso fun i ↦ (singularCubicalHomologyIso k (P i) n).symm).hom ≫
            (Sigma.desc fun i ↦ (P i).singularHomologyMap (f i) (ModuleCat.of k k) n) ≫
              (singularCubicalHomologyIso k X n).hom by
      refine Sigma.hom_ext _ _ fun i ↦ ?_
      simp [homologyMap_cubicalChainComplexMap_eq]]
    infer_instance
  Cofan.isColimitOfIsIsoSigmaDesc (hc := this) _

/-- **Coproducts of relative cubical homology, up to isomorphisms of the summands.** Let the maps
of topological pairs `f i : Pᵢ ⟶ X` exhibit the relative singular homology of `X` in degree `n` as
the coproduct of that of the `Pᵢ`, and let the maps `g i : Qᵢ ⟶ Pᵢ` induce isomorphisms on relative
cubical homology in degree `n`. Then the composites `Qᵢ ⟶ Pᵢ ⟶ X` exhibit the relative cubical
homology of `X` in degree `n` as the coproduct of that of the `Qᵢ`. -/
noncomputable def isColimitCofanCubicalHomologyCompOfSingularHomology {Q : ι → TopPair.{u}}
    {g : ∀ i, Q i ⟶ P i} {n : ℕ}
    (hg : ∀ i, IsIso (HomologicalComplex.homologyMap (cubicalChainComplexMap k (g i)) n))
    (hc : IsColimit (Cofan.mk (X.singularHomology (ModuleCat.of k k) n)
      fun i ↦ (P i).singularHomologyMap (f i) (ModuleCat.of k k) n)) :
    IsColimit (Cofan.mk ((X.cubicalChainComplex k).homology n)
      fun i ↦ HomologicalComplex.homologyMap (cubicalChainComplexMap k (g i ≫ f i)) n) :=
  (Cofan.isColimitOfEquiv _ (isColimitCofanCubicalHomologyOfSingularHomology k hc) (Equiv.refl ι)
    fun i ↦ @asIso _ _ _ _ _ (hg i)).ofIsoColimit
      (Cofan.ext (Iso.refl _) fun _ ↦ (Category.comp_id _).trans
        ((congrArg (HomologicalComplex.homologyMap · n) (cubicalChainComplexMap_comp k _ _)).trans
          (HomologicalComplex.homologyMap_comp _ _ _)).symm)

/-- **Additivity of relative cubical homology.** Relative normalized cubical homology carries every
coproduct cofan of topological pairs to a coproduct cofan in every degree: if the maps
`f i : Pᵢ ⟶ X` exhibit `X` as the coproduct of the `Pᵢ` in `TopPair`, the maps
`Hₙ(Pᵢ; k) ⟶ Hₙ(X; k)` they induce exhibit `Hₙ(X; k)` as the coproduct of the `Hₙ(Pᵢ; k)`. -/
noncomputable def isColimitCofanCubicalHomologyOfIsColimit (hc : IsColimit (Cofan.mk X f))
    (n : ℕ) :
    IsColimit (Cofan.mk ((X.cubicalChainComplex k).homology n)
      fun i ↦ HomologicalComplex.homologyMap (cubicalChainComplexMap k (f i)) n) :=
  isColimitCofanCubicalHomologyOfSingularHomology k
    (isColimitCofanSingularHomologyOfIsColimit (ModuleCat.{u} k) (ModuleCat.of k k) n
      (c := Cofan.mk X f) hc)

/-- **Additivity of relative cubical chains.** If the maps `f i : Pᵢ ⟶ X` exhibit `X` as the
coproduct of the topological pairs `Pᵢ`, the map `⨁ᵢ N(Pᵢ) ⟶ N(X)` out of the coproduct of the
relative normalized cubical chain complexes, given on the summand of `i` by `f i`, is a
quasi-isomorphism. -/
theorem quasiIso_sigmaDesc_cubicalChainComplexMap (hc : IsColimit (Cofan.mk X f)) :
    QuasiIso (Sigma.desc fun i ↦ cubicalChainComplexMap k (f i)) :=
  (quasiIso_iff _).2 fun n ↦
    (TauCeti.quasiIsoAt_sigmaDesc_iff _).2 ⟨isColimitCofanCubicalHomologyOfIsColimit k hc n⟩

/-- The relative cubical homology of a coproduct of topological pairs vanishes in every degree in
which the relative homology of each summand vanishes. -/
theorem isZero_cubicalHomology_of_isColimit (hc : IsColimit (Cofan.mk X f)) {n : ℕ}
    (h : ∀ i, Limits.IsZero (((P i).cubicalChainComplex k).homology n)) :
    Limits.IsZero ((X.cubicalChainComplex k).homology n) :=
  (Limits.IsZero.iff_id_eq_zero _).2 <|
    Cofan.IsColimit.hom_ext (isColimitCofanCubicalHomologyOfIsColimit k hc n) _ _ fun i ↦
      (h i).eq_of_src _ _

section DirectSum

open scoped DirectSum

variable [DecidableEq ι] {M : ι → ModuleCat.{u} k} (n : ℕ)
  (hc : IsColimit (Cofan.mk ((X.cubicalChainComplex k).homology n)
    fun i ↦ HomologicalComplex.homologyMap (cubicalChainComplexMap k (f i)) n))
  (e : ∀ i, M i ≃ₗ[k] ((P i).cubicalChainComplex k).homology n)

/-- The map `Mᵢ ⟶ Hₙ(X; k)`: the identification of `Mᵢ` with `Hₙ(Pᵢ; k)`, followed by the map
induced by `f i`. -/
private noncomputable def cubicalHomologyLeg (i : ι) : M i ⟶ (X.cubicalChainComplex k).homology n :=
  (e i).toModuleIso.hom ≫ HomologicalComplex.homologyMap (cubicalChainComplexMap k (f i)) n

include hc in
/-- The maps `Mᵢ ⟶ Hₙ(X; k)` exhibit `Hₙ(X; k)` as a coproduct of the `Mᵢ`. -/
private noncomputable def isColimitCofanCubicalHomologyLeg :
    IsColimit (Cofan.mk ((X.cubicalChainComplex k).homology n)
      (cubicalHomologyLeg (f := f) k n e)) :=
  have : IsIso (Sigma.desc fun i ↦
      HomologicalComplex.homologyMap (cubicalChainComplexMap k (f i)) n) :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).1 ⟨hc⟩
  have : IsIso (Sigma.desc (cubicalHomologyLeg (f := f) k n e)) := by
    -- Each leg is the leg of additivity precomposed with an isomorphism.
    rw [show Sigma.desc (cubicalHomologyLeg (f := f) k n e) =
        (Sigma.mapIso fun i ↦ (e i).toModuleIso).hom ≫
          Sigma.desc fun i ↦ HomologicalComplex.homologyMap (cubicalChainComplexMap k (f i)) n from
      Sigma.hom_ext _ _ fun i ↦ by simp [cubicalHomologyLeg]]
    infer_instance
  Cofan.isColimitOfIsIsoSigmaDesc (hc := this) _

/-- **Relative cubical homology as a direct sum.** If maps of topological pairs `f i : Pᵢ ⟶ X`
exhibit `Hₙ(X; k)` as the coproduct of the `Hₙ(Pᵢ; k)`, for instance if they exhibit `X` as the
coproduct of the `Pᵢ` (`TopPair.isColimitCofanCubicalHomologyOfIsColimit`), identifications
`Mᵢ ≃ₗ[k] Hₙ(Pᵢ; k)` assemble to an identification `⨁ᵢ Mᵢ ≃ₗ[k] Hₙ(X; k)`, given on the summand
of `i` by the map induced by `f i` (`TopPair.cubicalHomologyDirectSumEquiv_lof`). -/
noncomputable def cubicalHomologyDirectSumEquiv :
    (⨁ i, M i) ≃ₗ[k] (X.cubicalChainComplex k).homology n :=
  ((ModuleCat.coproductCoconeIsColimit M).coconePointUniqueUpToIso
    (isColimitCofanCubicalHomologyLeg k n hc e)).toLinearEquiv

/-- On the summand of `i`, `TopPair.cubicalHomologyDirectSumEquiv` is the identification of `Mᵢ`
with `Hₙ(Pᵢ; k)` followed by the map induced by `f i`. -/
@[simp]
theorem cubicalHomologyDirectSumEquiv_lof (i : ι) (x : M i) :
    cubicalHomologyDirectSumEquiv k n hc e (DirectSum.lof k ι (fun i ↦ M i) i x) =
      HomologicalComplex.homologyMap (cubicalChainComplexMap k (f i)) n (e i x) :=
  ConcreteCategory.congr_hom
    ((ModuleCat.coproductCoconeIsColimit M).comp_coconePointUniqueUpToIso_hom
      (isColimitCofanCubicalHomologyLeg k n hc e) ⟨i⟩) x

end DirectSum

section DirectSumRepresentative

open TauCeti
open scoped DirectSum

variable {k} {Y : TopPair.{u}} {κ : Type*} [DecidableEq κ] {K : ChainComplex (ModuleCat.{u} k) ℕ}
  {q n : ℕ} (e : (⨁ _ : κ, K.homology q) ≃ₗ[k] (Y.cubicalChainComplex k).homology n)
  (c : κ → K.X q → ((normalizedCubicalChainComplex k).obj Y.fst).X n)

/-- **Injectivity of a direct-sum description of relative homology, on chains.** Let
`e : ⨁ᵢ H_q(K) ≃ Hₙ(X, A)` send the class of a `q`-cycle `z` of `K` in the summand of `i` to the
class represented by the chain `c i z`. If `∑ᵢ c i aᵢ` is a relative boundary, for `q`-cycles `aᵢ`
of `K`, then every `aᵢ` is a boundary. -/
theorem exists_d_eq_of_sum_sub_d_mem_range
    (hc : ∀ i (z : K.cycles q), Y.IsCubicalRepresentative k (c i (K.iCycles q z))
      (e (DirectSum.lof k κ _ i (K.homologyπ q z))))
    (s : Finset κ) (a : κ → K.X q) (ha : ∀ i, K.d q (q - 1) (a i) = 0)
    (u : ((normalizedCubicalChainComplex k).obj Y.fst).X (n + 1))
    (hu : ∑ i ∈ s, c i (a i) - ((normalizedCubicalChainComplex k).obj Y.fst).d (n + 1) n u ∈
      LinearMap.range (((normalizedCubicalChainComplex k).map Y.map).f n).hom) :
    ∀ i ∈ s, ∃ a' : K.X (q + 1), K.d (q + 1) q a' = a i := by
  classical
  intro j hj
  let z (i : κ) : K.cycles q := K.moduleCatCyclesMk (a i) (q - 1) (ChainComplex.next_nat q) (ha i)
  have hz (i : κ) : K.iCycles q (z i) = a i := K.iCycles_moduleCatCyclesMk _ _ _ _ _
  have hrep := IsCubicalRepresentative.sum (s := s) fun i _ ↦ by
    have h := hc i (z i)
    rwa [hz] at h
  have h0 := hrep.eq_zero_iff.2 ⟨u, hu⟩
  rw [← map_sum, LinearEquiv.map_eq_zero_iff] at h0
  have hj0 : K.homologyπ q (z j) = 0 := by
    simpa [DirectSum.lof_eq_of, DirectSum.of_apply, hj] using congrArg (fun x ↦ x j) h0
  obtain ⟨a', ha'⟩ := (K.moduleCat_homologyπ_eq_zero_iff (m := q + 1) (by simp) (z j)).1 hj0
  refine ⟨a', ?_⟩
  have := congrArg (K.iCycles q) ha'
  rwa [HomologicalComplex.moduleCat_iCycles_toCycles_apply, hz] at this

/-- **Surjectivity of a direct-sum description of relative homology, on chains.** Let
`e : ⨁ᵢ H_q(K) ≃ Hₙ(X, A)` send the class of a `q`-cycle `z` of `K` in the summand of `i` to the
class represented by the chain `c i z`. Every relative `n`-cycle is, up to a relative boundary,
`∑ᵢ c i aᵢ` for finitely many `q`-cycles `aᵢ` of `K`. -/
theorem exists_sub_sum_sub_d_mem_range
    (hc : ∀ i (z : K.cycles q), Y.IsCubicalRepresentative k (c i (K.iCycles q z))
      (e (DirectSum.lof k κ _ i (K.homologyπ q z))))
    (u : ((normalizedCubicalChainComplex k).obj Y.fst).X n)
    (hu : ((normalizedCubicalChainComplex k).obj Y.fst).d n (n - 1) u ∈
      LinearMap.range (((normalizedCubicalChainComplex k).map Y.map).f (n - 1)).hom) :
    ∃ (s : Finset κ) (a : κ → K.X q), (∀ i, K.d q (q - 1) (a i) = 0) ∧
      ∃ v : ((normalizedCubicalChainComplex k).obj Y.fst).X (n + 1),
        u - ∑ i ∈ s, c i (a i) - ((normalizedCubicalChainComplex k).obj Y.fst).d (n + 1) n v ∈
          LinearMap.range (((normalizedCubicalChainComplex k).map Y.map).f n).hom := by
  classical
  obtain ⟨μ, hμ⟩ := exists_isCubicalRepresentative_of_d_mem u hu
  set ν := e.symm μ
  choose z hz using fun i ↦ K.moduleCat_homologyπ_surjective q (ν i)
  have hrep := IsCubicalRepresentative.sum (s := ν.support) fun i _ ↦ hc i (z i)
  have hsum : ∑ i ∈ ν.support, e (DirectSum.lof k κ _ i (K.homologyπ q (z i))) = μ := by
    rw [← map_sum, ← e.apply_symm_apply μ]
    congr 1
    simp_rw [hz, DirectSum.lof_eq_of]
    exact DirectSum.sum_support_of ν
  rw [hsum] at hrep
  obtain ⟨v, hv⟩ := (hμ.sub hrep).eq_zero_iff.1 (sub_self μ)
  exact ⟨ν.support, fun i ↦ K.iCycles q (z i), fun i ↦ K.moduleCat_d_iCycles_apply q _ (z i), v, hv⟩

end DirectSumRepresentative

end TopPair
