/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Family.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Equivalence
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.MayerVietoris
public import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# Excision for relative cohomology with values in a local system

Let `A` and `B` be open subsets covering a space `X`, and let `L` be a local coefficient system on
`X`. The inclusion of pairs `(A, A ∩ B) ⟶ (X, B)` (`TopPair.excisionMap`) induces a
quasi-isomorphism from the relative cochains of `(X, B)` with values in `L`
(`TopPair.directCochainComplex`) to those of `(A, A ∩ B)` with values in the restriction of `L`
to `A` (`TopPair.quasiIso_directCochainComplexMap_excisionMap`), hence isomorphisms

`Hⁿ(X, B; L) ≅ Hⁿ(A, A ∩ B; L|A)`

in every degree (`TopPair.isIso_directCohomologyMap_excisionMap`). In particular, for a closed set
`K` contained in an open set `U`, restriction `Hⁿ(X, X ∖ K; L) ⟶ Hⁿ(U, U ∖ K; L|U)` is an
isomorphism (`TopPair.isIso_directCohomologyMap_excisionMap_of_isClosed_subset`): relative
cohomology modulo the complement of a closed set only sees a neighbourhood of that set. This is
the cohomological counterpart, with values in `L` itself, of excision for twisted homology
(`TopPair.isIso_twistedHomologyMap_excisionMap`), and the local-coefficient form of excision for
relative singular cohomology (`TopPair.isIso_singularCohomologyMap_excisionMap`). It is the step
that reduces the relative cohomology of the skeletal pairs of a CW complex, the cellular cochains
with values in a local system (`TauCeti.directCellularCochainComplex`), to the cohomology of discs
relative to their boundary spheres.

The proof compares two short exact sequences of cochain complexes. The first is the sequence of
the pair `(X, B)`,

`0 ⟶ C*(X, B; L) ⟶ C*(X; L) ⟶ C*(B; L) ⟶ 0`

(`TopPair.shortExact_directCochainComplexShortComplex`). The second is built on the cochains
subordinate to the cover `{B, A}` (`TauCeti.LocalCoefficientSystem.smallCochainComplex`), the
pairs of a cochain on `B` and a cochain on `A` agreeing on `B ∩ A`: projecting such a pair to its
cochain on `B` is surjective, and its kernel is the pairs whose cochain on `B` vanishes, so whose
cochain on `A` vanishes on `B ∩ A`, which are the relative cochains of `(A, A ∩ B)`:

`0 ⟶ C*(A, A ∩ B; L) ⟶ C*_{B,A}(X; L) ⟶ C*(B; L) ⟶ 0`.

Restriction of cochains maps the first sequence to the second, by the identity on `C*(B; L)` and
by restriction to the small cochains in the middle, which is a quasi-isomorphism by the
small-cochain theorem (`TauCeti.LocalCoefficientSystem.quasiIso_cochainComplexToSmall`). By the
five lemma for the long exact cohomology sequences
(`HomologicalComplex.HomologySequence.quasiIso_τ₁`), so is the map on relative cochains, which is
the one induced by the excision map.

The subspace `A ∩ B` of the pair `(A, A ∩ B)` is the preimage of `B` in `A`, while the cochains
subordinate to the cover restrict to the subset `B ∩ A` of `X`; the two have the same singular
simplices of `A`, so a cochain of `A` vanishes on one exactly when it vanishes on the other.

**Excision along an open embedding.** The inclusion `(A, A ∩ B) ⟶ (X, B)` may be replaced by any
map of pairs `f : P ⟶ Q` which is an open embedding on ambient spaces, with image `A`, whose
subspace is the full preimage of the open subspace `B` of `Q`, and with `A ∪ B` the ambient space of
`Q`: such an `f` is the excision map up to homeomorphisms of the ambient spaces and of the
subspaces, so it induces a quasi-isomorphism of relative cochains with values in a local system
(`TopPair.quasiIso_directCochainComplexMap_of_isOpenEmbedding`). This is the form in which the
characteristic maps of the cells of a CW complex are compared with the open cells.

**Cochains vanishing on two subsets.** For subsets `U` and `V` of `X`, the cochains of `X`
vanishing on the simplices of `U` and on those of `V`
(`TauCeti.LocalCoefficientSystem.smallRelativeCochainComplex`) are the kernel of the restriction
of cochains to `U ∪ V` followed by the restriction to the cochains of `U ∪ V` subordinate to its
cover by the traces of `U` and `V`. A cochain of `X` lies in it exactly when it restricts to zero
on `U` and on `V`
(`TauCeti.LocalCoefficientSystem.exists_smallRelativeCochainComplexι_f_apply_eq_iff`).
When `U` and `V` are open in `U ∪ V`, the inclusion of the relative cochains of `(X, U ∪ V)` into
these cochains is a quasi-isomorphism
(`TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToSmallRelative`), by the same
comparison of short exact sequences: both complexes are the kernels of surjections out of the
cochains of `X`, the restriction to `U ∪ V` and that restriction followed by the restriction to the
cochains subordinate to the cover, which is a quasi-isomorphism by the small-cochain theorem. This
is the excision step behind the relative cup product of an excisive couple
(`TauCeti.LocalCoefficientSystem.directRelativeCup`).

## Main definitions

* `TauCeti.LocalCoefficientSystem.smallRelativeCochainComplex`: the cochains vanishing on the
  simplices of `U` and of `V`.
* `TauCeti.LocalCoefficientSystem.directCochainComplexToSmallRelative`: the inclusion of the
  relative cochains of `(X, U ∪ V)` into them.

## Main results

* `TopPair.quasiIso_directCochainComplexMap_excisionMap`,
  `TopPair.isIso_directCohomologyMap_excisionMap`: excision for an open cover `{A, B}` of `X`.
* `TopPair.quasiIso_directCochainComplexMap_excisionMap_of_isClosed_subset`,
  `TopPair.isIso_directCohomologyMap_excisionMap_of_isClosed_subset`: excision onto an open
  neighbourhood of a closed set.
* `TopPair.quasiIso_directCochainComplexMap_of_isOpenEmbedding`,
  `TopPair.isIso_directCohomologyMap_of_isOpenEmbedding`: excision along a map of pairs which is an
  open embedding on ambient spaces, with an open subspace.
* `TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToSmallRelative`: the small-cochain
  comparison for subsets open in their union.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.1, Theorem 2.20
  (excision), Section 3.1 (excision in cohomology) and Section 3.H (local coefficients).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.LocalCoefficientSystem
open scoped Simplicial

universe u v w w₁

namespace TopPair

variable {R : Type u} [Ring R] {X : TopCat.{v}} (A B : Set X)

section Restriction

variable (L : LocalCoefficientSystem.{u, v, w} R X)

/-- A singular simplex of `A` comes from the subspace `A ∩ B` of the pair `(A, A ∩ B)` exactly when
it comes from the subset `B ∩ A` of `X`: both subspaces of `A` consist of the points of `A` lying
in `B`. -/
private lemma range_toSSet_map_interPair_map (n : ℕ) :
    Set.range ((TopCat.toSSet.map (interPair A B).map).app (Opposite.op ⦋n⦌)) =
      Set.range ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
        (Set.inter_subset_right : B ∩ A ⊆ A)))).app (Opposite.op ⦋n⦌)) := by
  have h₁ : Set.range (interPair A B).map = Subtype.val ⁻¹' B := range_ofSubset_map
  have h₂ : Set.range (TopCat.ofHom (ContinuousMap.inclusion
      (Set.inter_subset_right : B ∩ A ⊆ A))) = Subtype.val ⁻¹' B := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property.1, fun hx ↦ ⟨⟨x, hx, x.property⟩, rfl⟩⟩
  ext σ
  rw [(interPair A B).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff,
    (Topology.IsEmbedding.inclusion
      (Set.inter_subset_right : B ∩ A ⊆ A)).isInducing.mem_range_toSSet_map_app_iff, h₁, h₂]
  -- Both sides read the simplex `σ` of `A` through the same identification `toSSetObjEquiv`.
  exact Iff.rfl

/-- A cochain of `A` vanishes on the subspace `A ∩ B` of the pair `(A, A ∩ B)` exactly when it
vanishes on the subset `B ∩ A` of `X`. -/
private lemma cochainComplexPullback_interPair_map_f_eq_zero_iff {n : ℕ}
    (c : ((LocalCoefficientSystem.pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj
      L).cochainComplex.X n) :
    (cochainComplexPullback (interPair A B).map _).f n c = 0 ↔
      (subsetCochainComplexPullback L (Set.inter_subset_right : B ∩ A ⊆ A)).f n c = 0 := by
  constructor <;> intro h <;> ext ρ
  · -- `c` vanishes on the simplices of `A` coming from `A ∩ B`, which are those from `B ∩ A`.
    have hc : ∀ σ ∈ Set.range ((TopCat.toSSet.map (interPair A B).map).app (Opposite.op ⦋n⦌)),
        cochainComplexEval _ n σ c = 0 := by
      rintro _ ⟨τ, rfl⟩
      have hτ := congrArg (cochainComplexEval _ n τ) h
      rw [cochainComplexPullback_eval, map_zero] at hτ
      exact hτ
    rw [subsetCochainComplexPullback_eval, map_zero]
    exact hc _ (by rw [range_toSSet_map_interPair_map]; exact Set.mem_range_self ρ)
  · -- `c` vanishes on the simplices of `A` coming from `B ∩ A`, which are those from `A ∩ B`.
    have hc : ∀ σ ∈ Set.range ((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion
        (Set.inter_subset_right : B ∩ A ⊆ A)))).app (Opposite.op ⦋n⦌)),
        cochainComplexEval _ n σ c = 0 := by
      rintro _ ⟨τ, rfl⟩
      have hτ := congrArg (cochainComplexEval _ n τ) h
      rw [subsetCochainComplexPullback_eval, map_zero] at hτ
      exact hτ
    rw [cochainComplexPullback_eval, map_zero]
    exact hc _ (by rw [← range_toSSet_map_interPair_map]; exact Set.mem_range_self ρ)

/-- A morphism into the cochains of `A` vanishes after restriction to the subspace `A ∩ B` of the
pair `(A, A ∩ B)` exactly when it vanishes after restriction to the subset `B ∩ A` of `X`. -/
private lemma comp_cochainComplexPullback_interPair_map_eq_zero_iff
    {W : CochainComplex (ModuleCat.{max v w} R) ℕ}
    (φ : W ⟶ ((LocalCoefficientSystem.pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj
      L).cochainComplex) :
    φ ≫ cochainComplexPullback (interPair A B).map _ = 0 ↔
      φ ≫ subsetCochainComplexPullback L (Set.inter_subset_right : B ∩ A ⊆ A) = 0 := by
  constructor <;> intro h <;> ext n x : 3 <;>
    have hx := congrArg (fun g ↦ g.f n x) h <;>
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply,
      HomologicalComplex.zero_f_apply] at hx ⊢
  · exact (cochainComplexPullback_interPair_map_f_eq_zero_iff A B L _).1 hx
  · exact (cochainComplexPullback_interPair_map_f_eq_zero_iff A B L _).2 hx

end Restriction

section ShortComplex

variable (L : LocalCoefficientSystem.{u, v, max u v w} R X)

/-- The relative cochains of `(A, A ∩ B)` as cochains subordinate to the cover `{B, A}`: a relative
cochain `c` goes to the pair `(0, c)`, which agrees on `B ∩ A` because `c` vanishes there. -/
private def directCochainComplexToSmall :
    directCochainComplex.{u, v, max u w} (interPair A B)
        ((LocalCoefficientSystem.pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L) ⟶
      smallCochainComplex L B A :=
  (KernelFork.IsLimit.lift' (isLimitKernelForkSmallCochainComplexι L B A)
    (biprod.lift 0 (directCochainComplexι.{u, v, max u w} (interPair A B) _)) (by
      rw [mayerVietorisCochainComplexFromBiprod_def, biprod.lift_desc, zero_comp, zero_add,
        Preadditive.comp_neg, neg_eq_zero]
      exact (comp_cochainComplexPullback_interPair_map_eq_zero_iff A B L _).1
        (directCochainComplexι_comp_cochainComplexPullback.{u, v, max u w} _ _))).val

/-- The relative cochain `c` of `(A, A ∩ B)` goes to the pair `(0, c)`. -/
@[reassoc]
private lemma directCochainComplexToSmall_smallCochainComplexι :
    directCochainComplexToSmall A B L ≫ smallCochainComplexι L B A =
      biprod.lift 0 (directCochainComplexι.{u, v, max u w} (interPair A B) _) :=
  (KernelFork.IsLimit.lift' (isLimitKernelForkSmallCochainComplexι L B A) _ _).property

/-- The cochain on `B` of the image of a relative cochain of `(A, A ∩ B)` is zero. -/
@[reassoc]
private lemma directCochainComplexToSmall_smallCochainComplexι_fst :
    directCochainComplexToSmall A B L ≫ smallCochainComplexι L B A ≫ biprod.fst = 0 := by
  rw [directCochainComplexToSmall_smallCochainComplexι_assoc, biprod.lift_fst]

/-- The cochain on `A` of the image of a relative cochain of `(A, A ∩ B)` is that cochain. -/
@[reassoc]
private lemma directCochainComplexToSmall_smallCochainComplexι_snd :
    directCochainComplexToSmall A B L ≫ smallCochainComplexι L B A ≫ biprod.snd =
      directCochainComplexι.{u, v, max u w} (interPair A B) _ := by
  rw [directCochainComplexToSmall_smallCochainComplexι_assoc, biprod.lift_snd]

private instance : Mono (directCochainComplexToSmall A B L) :=
  mono_of_mono_fac (directCochainComplexToSmall_smallCochainComplexι_snd A B L)

/-- The cochain sequence `C*(A, A ∩ B; L) ⟶ C*_{B,A}(X; L) ⟶ C*(B; L)`: relative cochains of
`(A, A ∩ B)` as cochains subordinate to `{B, A}`, followed by the cochain on `B`. -/
private abbrev excisionShortComplex :
    ShortComplex (CochainComplex (ModuleCat.{max u v w} R) ℕ) :=
  ShortComplex.mk (directCochainComplexToSmall A B L) (smallCochainComplexι L B A ≫ biprod.fst)
    (directCochainComplexToSmall_smallCochainComplexι_fst A B L)

/-- A pair of cochains subordinate to `{B, A}` whose cochain on `B` vanishes is the image of a
relative cochain of `(A, A ∩ B)`: its cochain on `A` vanishes on `B ∩ A`. -/
private def isLimitExcisionShortComplex :
    IsLimit (KernelFork.ofι _ (excisionShortComplex A B L).zero) := by
  refine KernelFork.IsLimit.ofι' _ _ fun {W} k hk ↦ ?_
  -- The cochain on `A` of `k` restricts on `B ∩ A` to that on `B`, which is zero.
  have hA : (k ≫ smallCochainComplexι L B A ≫ biprod.snd) ≫
      subsetCochainComplexPullback L (Set.inter_subset_right : B ∩ A ⊆ A) = 0 := by
    have hk' : k ≫ smallCochainComplexι L B A ≫ biprod.fst = 0 := hk
    have h := k ≫= smallCochainComplexι_mayerVietorisCochainComplexFromBiprod L B A
    rw [comp_zero, mayerVietorisCochainComplexFromBiprod_def, biprod.desc_eq] at h
    simpa only [Preadditive.comp_add, Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
      reassoc_of% hk', zero_comp, zero_add, neg_eq_zero] using h
  let l := KernelFork.IsLimit.lift'
    (isLimitKernelForkDirectCochainComplexι.{u, v, max u w} (interPair A B) _)
    (k ≫ smallCochainComplexι L B A ≫ biprod.snd)
    ((comp_cochainComplexPullback_interPair_map_eq_zero_iff A B L _).2 hA)
  refine ⟨l.val, (cancel_mono (smallCochainComplexι L B A)).1 (biprod.hom_ext _ _ ?_ ?_)⟩
  · rw [Category.assoc, Category.assoc, directCochainComplexToSmall_smallCochainComplexι_fst,
      comp_zero, Category.assoc]
    exact hk.symm
  · rw [Category.assoc, Category.assoc, directCochainComplexToSmall_smallCochainComplexι_snd,
      Category.assoc]
    exact l.property

/-- The cochain sequence `0 ⟶ C*(A, A ∩ B; L) ⟶ C*_{B,A}(X; L) ⟶ C*(B; L) ⟶ 0` is short exact. -/
private lemma shortExact_excisionShortComplex : (excisionShortComplex A B L).ShortExact := by
  -- The cochain on `B` is onto: restricting cochains of `X` to `B` already is.
  have : Mono (TopCat.ofHom (ContinuousMap.subtypeVal B)) :=
    (TopCat.mono_iff_injective _).2 Subtype.val_injective
  have : Epi (smallCochainComplexι L B A ≫ biprod.fst) :=
    epi_of_epi_fac ((cochainComplexToSmall_smallCochainComplexι_assoc L B A biprod.fst).trans
      (biprod.lift_fst _ _))
  exact ⟨ShortComplex.exact_of_f_is_kernel _ (isLimitExcisionShortComplex A B L)⟩

/-- The excision map on relative cochains, with the restriction of `L` to `A` written as the
pullback along the inclusion `ContinuousMap.subtypeVal A`, as in the cochains subordinate to
`{B, A}`; the ambient map of `TopPair.excisionMap A B` is that inclusion by definition. -/
private def excisionCochainMap :
    directCochainComplex.{u, v, max u w} (ofSubset B) L ⟶
      directCochainComplex.{u, v, max u w} (interPair A B)
        ((LocalCoefficientSystem.pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj
          L) :=
  directCochainComplexMap.{u, v, max u w} (excisionMap A B) L

/-- The excision map on relative cochains is the restriction of cochains from `X` to `A`. -/
@[reassoc]
private lemma excisionCochainMap_comp_directCochainComplexι :
    excisionCochainMap A B L ≫ directCochainComplexι.{u, v, max u w} (interPair A B) _ =
      directCochainComplexι.{u, v, max u w} (ofSubset B) L ≫
        cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal A)) L :=
  directCochainComplexMap_comp_directCochainComplexι.{u, v, max u w} (excisionMap A B) L

/-- Restriction of cochains, from the cochain sequence of the pair `(X, B)` to that of
`(A, A ∩ B)` through the cochains subordinate to `{B, A}`: the excision map on relative cochains,
the restriction to the small cochains, and the identity of `C*(B; L)`. -/
private def excisionShortComplexHom :
    directCochainComplexShortComplex.{u, v, max u w} (ofSubset B) L ⟶
      excisionShortComplex A B L where
  τ₁ := excisionCochainMap A B L
  τ₂ := cochainComplexToSmall L B A
  τ₃ := 𝟙 _
  comm₁₂ := by
    dsimp only [excisionShortComplex, directCochainComplexShortComplex]
    refine (cancel_mono (smallCochainComplexι L B A)).1 (biprod.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, Category.assoc, directCochainComplexToSmall_smallCochainComplexι_fst,
        comp_zero]
      simp only [Category.assoc, cochainComplexToSmall_smallCochainComplexι_assoc]
      exact (directCochainComplexι_comp_cochainComplexPullback.{u, v, max u w} (ofSubset B)
        L).symm.trans (congrArg (directCochainComplexι.{u, v, max u w} (ofSubset B) L ≫ ·)
          (biprod.lift_fst _ _).symm)
    · rw [Category.assoc, Category.assoc, directCochainComplexToSmall_smallCochainComplexι_snd,
        excisionCochainMap_comp_directCochainComplexι]
      simp only [Category.assoc, cochainComplexToSmall_smallCochainComplexι_assoc]
      exact congrArg (directCochainComplexι.{u, v, max u w} (ofSubset B) L ≫ ·)
        (biprod.lift_snd _ _).symm
  comm₂₃ := by
    dsimp only [excisionShortComplex, directCochainComplexShortComplex]
    -- The subspace of `(X, B)` is included by `ContinuousMap.subtypeVal B`, by definition, so the
    -- two restrictions to `B` agree.
    exact ((cochainComplexToSmall_smallCochainComplexι_assoc L B A biprod.fst).trans
      (biprod.lift_fst _ _)).trans (Category.comp_id _).symm

end ShortComplex

section Excision

variable (L : LocalCoefficientSystem.{u, v, max u v w} R X)

/-- **Excision for relative cohomology with values in a local system**, on cochains. If `A` and
`B` are open subsets covering `X`, the inclusion of pairs `(A, A ∩ B) ⟶ (X, B)` induces a
quasi-isomorphism from the relative cochains of `(X, B)` with values in `L` to those of
`(A, A ∩ B)` with values in the restriction of `L` to `A`. -/
theorem quasiIso_directCochainComplexMap_excisionMap (hA : IsOpen A) (hB : IsOpen B)
    (h : A ∪ B = Set.univ) :
    QuasiIso (directCochainComplexMap.{u, v, max u w} (excisionMap A B) L) := by
  have := quasiIso_cochainComplexToSmall L hB hA ((Set.union_comm B A).trans h)
  exact HomologicalComplex.HomologySequence.quasiIso_τ₁ (excisionShortComplexHom A B L)
    (shortExact_directCochainComplexShortComplex.{u, v, max u w} (ofSubset B) L)
    (shortExact_excisionShortComplex A B L) this (inferInstanceAs (QuasiIso (𝟙 _)))

/-- **Excision for relative cohomology with values in a local system.** If `A` and `B` are open
subsets covering `X`, the inclusion of pairs `(A, A ∩ B) ⟶ (X, B)` induces isomorphisms
`Hⁿ(X, B; L) ⟶ Hⁿ(A, A ∩ B; L|A)` in every degree. -/
theorem isIso_directCohomologyMap_excisionMap (hA : IsOpen A) (hB : IsOpen B)
    (h : A ∪ B = Set.univ) (n : ℕ) :
    IsIso (directCohomologyMap.{u, v, max u w} (excisionMap A B) L n) := by
  have := quasiIso_directCochainComplexMap_excisionMap A B L hA hB h
  infer_instance

variable {A B}

/-- **Excision onto a neighbourhood with values in a local system**, on cochains. If `U` is open
and contains the closed set `K`, the inclusion of pairs `(U, U ∖ K) ⟶ (X, X ∖ K)` induces a
quasi-isomorphism of relative cochains with values in `L` and in its restriction to `U`. -/
theorem quasiIso_directCochainComplexMap_excisionMap_of_isClosed_subset {U K : Set X}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) :
    QuasiIso (directCochainComplexMap.{u, v, max u w} (excisionMap U Kᶜ) L) :=
  quasiIso_directCochainComplexMap_excisionMap U Kᶜ L hU hK.isOpen_compl
    (Set.compl_subset_iff_union.1 (Set.compl_subset_compl.2 hKU))

/-- **Excision onto a neighbourhood with values in a local system.** If `U` is open and contains
the closed set `K`, the inclusion of pairs `(U, U ∖ K) ⟶ (X, X ∖ K)` induces isomorphisms
`Hⁿ(X, X ∖ K; L) ⟶ Hⁿ(U, U ∖ K; L|U)` in every degree. -/
theorem isIso_directCohomologyMap_excisionMap_of_isClosed_subset {U K : Set X} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) (n : ℕ) :
    IsIso (directCohomologyMap.{u, v, max u w} (excisionMap U Kᶜ) L n) :=
  isIso_directCohomologyMap_excisionMap U Kᶜ L hU hK.isOpen_compl
    (Set.compl_subset_iff_union.1 (Set.compl_subset_compl.2 hKU)) n

end Excision

section OpenEmbedding

open Topology

variable {P Q : TopPair.{v}} (f : P ⟶ Q) (L : LocalCoefficientSystem.{u, v, max u v w} R Q.fst)

/-- A map of pairs `f : P ⟶ Q`, read as a map to the pair `(A, A ∩ B)` of the image `A` of its
ambient component and of the image `B` of the subspace of `Q`. -/
private def toInterPair : P ⟶ interPair (Set.range (Hom.fst f)) (Set.range Q.map) :=
  ofHom (TopCat.ofHom ⟨Set.rangeFactorization (Hom.fst f),
      (Hom.fst f).hom.continuous.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨⟨Hom.fst f (P.map p), _, rfl⟩, Hom.snd f p, Hom.w_apply f p⟩,
      (((Hom.fst f).hom.continuous.comp P.map.hom.continuous).subtype_mk _).subtype_mk _⟩)
    (by ext; rfl)

private lemma toInterPair_fst_apply (x : P.fst) :
    (Hom.fst (toInterPair f) x).val = Hom.fst f x :=
  rfl

private lemma toInterPair_comp_excisionMap_comp_isoOfSubsetRange_inv :
    toInterPair f ≫ excisionMap _ _ ≫ (isoOfSubsetRange Q).inv = f := by
  refine hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [Hom.fst_comp, Hom.fst_comp, TopCat.comp_app, TopCat.comp_app, isoOfSubsetRange_inv_fst_apply,
    excisionMap_fst_apply, toInterPair_fst_apply]

variable {f}

/-- When the subspace of `P` is the full preimage of that of `Q`, the map from `P` to `(A, A ∩ B)`
is surjective on subspaces. -/
private lemma surjective_snd_toInterPair
    (hsnd : ∀ x, Hom.fst f x ∈ Set.range Q.map → x ∈ Set.range P.map) :
    Function.Surjective (Hom.snd (toInterPair f)) := by
  rintro ⟨⟨_, x, rfl⟩, hx⟩
  obtain ⟨p, rfl⟩ := hsnd x hx
  exact ⟨p, rfl⟩

/-- **Excision along an open embedding with values in a local system**, on cochains. Let
`f : P ⟶ Q` be a map of pairs which is an open embedding on ambient spaces, with image `A`, and
whose subspace is the full preimage of the subspace of `Q`. If the subspace `B` of `Q` is open and
`A ∪ B` is the ambient space of `Q`, then `f` induces a quasi-isomorphism of relative cochains with
values in `L`. This is `TopPair.quasiIso_directCochainComplexMap_excisionMap` for maps of pairs
which are the inclusion `(A, A ∩ B) ⟶ (X, B)` only up to homeomorphisms. -/
theorem quasiIso_directCochainComplexMap_of_isOpenEmbedding (hf : IsOpenEmbedding (Hom.fst f))
    (hsnd : ∀ x, Hom.fst f x ∈ Set.range Q.map → x ∈ Set.range P.map)
    (hB : IsOpen (Set.range Q.map))
    (hcov : Set.range (Hom.fst f) ∪ Set.range Q.map = Set.univ) :
    QuasiIso (directCochainComplexMap.{u, v, max u w} f L) := by
  have h₁ := quasiIso_directCochainComplexMap_excisionMap.{u, v, w} _ _
    ((LocalCoefficientSystem.pullback (Hom.fst (isoOfSubsetRange Q).inv).hom).obj L)
    hf.isOpen_range hB hcov
  have h₂ : QuasiIso (directCochainComplexMap.{u, v, max u w} (isoOfSubsetRange Q).inv L) :=
    ⟨fun k ↦ (quasiIsoAt_iff_isIso_homologyMap _ k).2
      (isIso_directCohomologyMap.{u, v, max u w} (isoOfSubsetRange Q).inv L k)⟩
  have h₃ : QuasiIso (directCochainComplexMap.{u, v, max u w}
      (excisionMap (Set.range (Hom.fst f)) (Set.range Q.map) ≫ (isoOfSubsetRange Q).inv) L) := by
    rw [directCochainComplexMap_comp]
    infer_instance
  -- The ambient component of `toInterPair f` is the corestriction of `Hom.fst f` to its range,
  -- which is the homeomorphism onto the range of the embedding `Hom.fst f` by definition.
  have : IsIso (Hom.fst (toInterPair f)) :=
    (TopCat.isoOfHomeo (X := P.fst) (Y := TopCat.of (Set.range (Hom.fst f)))
      hf.isEmbedding.toHomeomorph).isIso_hom
  have : IsIso (toInterPair f) :=
    isIso_of_isIso_fst_of_surjective_snd _ (surjective_snd_toInterPair hsnd)
  have h₄ : QuasiIso (directCochainComplexMap.{u, v, max u w} (toInterPair f)
      ((LocalCoefficientSystem.pullback
        (Hom.fst (excisionMap (Set.range (Hom.fst f)) (Set.range Q.map) ≫
          (isoOfSubsetRange Q).inv)).hom).obj L)) :=
    ⟨fun k ↦ (quasiIsoAt_iff_isIso_homologyMap _ k).2
      (isIso_directCohomologyMap.{u, v, max u w} _ _ k)⟩
  rw [← toInterPair_comp_excisionMap_comp_isoOfSubsetRange_inv f, directCochainComplexMap_comp]
  infer_instance

/-- **Excision along an open embedding with values in a local system.** Under the hypotheses of
`TopPair.quasiIso_directCochainComplexMap_of_isOpenEmbedding`, `f` induces isomorphisms on relative
cohomology with values in `L` in every degree. -/
theorem isIso_directCohomologyMap_of_isOpenEmbedding (hf : IsOpenEmbedding (Hom.fst f))
    (hsnd : ∀ x, Hom.fst f x ∈ Set.range Q.map → x ∈ Set.range P.map)
    (hB : IsOpen (Set.range Q.map))
    (hcov : Set.range (Hom.fst f) ∪ Set.range Q.map = Set.univ) (n : ℕ) :
    IsIso (directCohomologyMap.{u, v, max u w} f L n) := by
  have := quasiIso_directCochainComplexMap_of_isOpenEmbedding L hf hsnd hB hcov
  infer_instance

end OpenEmbedding

end TopPair

namespace TauCeti.LocalCoefficientSystem

section SmallRelative

variable {R : Type u} [Ring R] {X : TopCat.{v}}
  (L : LocalCoefficientSystem.{u, v, max v w} R X) (U V : Set X)

/-- The restriction of cochains of `X` with values in `L` to `U ∪ V`, followed by the restriction to
the cochains of `U ∪ V` subordinate to its cover by the traces of `U` and `V`. -/
def unionCochainComplexToSmall :
    L.cochainComplex ⟶ smallCochainComplex ((pullback (X := TopCat.of ↥(U ∪ V))
      (ContinuousMap.subtypeVal (U ∪ V))).obj L) ((↑) ⁻¹' U) ((↑) ⁻¹' V) :=
  cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))) L ≫
    cochainComplexToSmall
      ((pullback (X := TopCat.of ↥(U ∪ V)) (ContinuousMap.subtypeVal (U ∪ V))).obj L) _ _

/-- The restriction to `U ∪ V` followed by the restriction to the cochains subordinate to the cover
is the pair of restrictions to the traces of `U` and of `V`. -/
@[reassoc (attr := simp)]
lemma unionCochainComplexToSmall_smallCochainComplexι :
    unionCochainComplexToSmall L U V ≫ smallCochainComplexι _ _ _ =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))) L ≫
        biprod.lift (cochainComplexPullback
            (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' U : Set ↥(U ∪ V))))
            ((pullback (X := TopCat.of ↥(U ∪ V)) (ContinuousMap.subtypeVal (U ∪ V))).obj L))
          (cochainComplexPullback
            (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' V : Set ↥(U ∪ V))))
            ((pullback (X := TopCat.of ↥(U ∪ V)) (ContinuousMap.subtypeVal (U ∪ V))).obj L)) := by
  rw [unionCochainComplexToSmall, Category.assoc, cochainComplexToSmall_smallCochainComplexι]

instance epi_unionCochainComplexToSmall : Epi (unionCochainComplexToSmall L U V) := by
  have : Mono (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))) :=
    (TopCat.mono_iff_injective _).2 Subtype.val_injective
  have : Epi (cochainComplexToSmall ((pullback (X := TopCat.of ↥(U ∪ V))
      (ContinuousMap.subtypeVal (U ∪ V))).obj L) ((↑) ⁻¹' U) ((↑) ⁻¹' V)) :=
    HomologicalComplex.epi_of_epi_f _ fun n ↦
      (ModuleCat.epi_iff_surjective _).2 (cochainComplexToSmall_f_surjective _ _ _ n)
  exact epi_comp _ _

/-- A cochain of `X` restricts to zero on the cochains of `U ∪ V` subordinate to the cover exactly
when it restricts to zero on `U` and on `V`. -/
private lemma unionCochainComplexToSmall_f_eq_zero_iff (n : ℕ) (c : L.cochainComplex.X n) :
    (unionCochainComplexToSmall L U V).f n c = 0 ↔
      (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L).f n c = 0 ∧
        (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) L).f n c = 0 := by
  rw [cochainComplexPullback_f_eq_zero_iff_of_subset L (Set.subset_union_left : U ⊆ U ∪ V),
    cochainComplexPullback_f_eq_zero_iff_of_subset L (Set.subset_union_right : V ⊆ U ∪ V)]
  -- The two components of the restriction to the cochains subordinate to the cover are the
  -- restrictions to the traces of `U` and `V`.
  have m₁ : unionCochainComplexToSmall L U V ≫ smallCochainComplexι _ _ _ ≫ biprod.fst =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))) L ≫
        cochainComplexPullback
          (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' U : Set ↥(U ∪ V))))
          ((pullback (X := TopCat.of ↥(U ∪ V)) (ContinuousMap.subtypeVal (U ∪ V))).obj L) := by
    rw [unionCochainComplexToSmall_smallCochainComplexι_assoc]
    exact congrArg (_ ≫ ·) (biprod.lift_fst _ _)
  have m₂ : unionCochainComplexToSmall L U V ≫ smallCochainComplexι _ _ _ ≫ biprod.snd =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V))) L ≫
        cochainComplexPullback
          (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' V : Set ↥(U ∪ V))))
          ((pullback (X := TopCat.of ↥(U ∪ V)) (ContinuousMap.subtypeVal (U ∪ V))).obj L) := by
    rw [unionCochainComplexToSmall_smallCochainComplexι_assoc]
    exact congrArg (_ ≫ ·) (biprod.lift_snd _ _)
  have e₁ := congrArg (fun φ ↦ φ.f n c) m₁
  have e₂ := congrArg (fun φ ↦ φ.f n c) m₂
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at e₁ e₂
  rw [← e₁, ← e₂]
  refine ⟨fun h ↦ by simp [h], fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hι : Mono ((smallCochainComplexι ((pullback (X := TopCat.of ↥(U ∪ V))
      (ContinuousMap.subtypeVal (U ∪ V))).obj L) ((↑) ⁻¹' U) ((↑) ⁻¹' V)).f n) := inferInstance
  refine (ModuleCat.mono_iff_injective _).1 hι
    ((HomologicalComplex.biprod_inl_fst_add_inr_snd_f_apply _).symm.trans ?_)
  rw [h₁, h₂, map_zero, map_zero, add_zero, map_zero]

/-- Cochains of `X` with values in `L` vanishing on the simplices of both `U` and `V`, i.e.
the cochains relative to the family `Bool.rec U V`. -/
def smallRelativeCochainComplex : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  familyRelativeCochainComplex L (Bool.rec (motive := fun _ ↦ Set X) U V)

/-- The inclusion of cochains vanishing on `U` and `V` into the cochains of `X`. -/
def smallRelativeCochainComplexι : smallRelativeCochainComplex L U V ⟶ L.cochainComplex :=
  familyRelativeCochainComplexι L (Bool.rec (motive := fun _ ↦ Set X) U V)

/-- Binary relative cochains restrict to zero on `V`. -/
@[reassoc (attr := simp)]
lemma smallRelativeCochainComplexι_comp_cochainComplexPullback_right :
    smallRelativeCochainComplexι L U V ≫
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) L = 0 :=
  familyRelativeCochainComplexι_comp_cochainComplexPullback L
    (Bool.rec (motive := fun _ ↦ Set X) U V) true

/-- Binary relative cochains restrict to zero on `U`. -/
@[reassoc (attr := simp)]
lemma smallRelativeCochainComplexι_comp_cochainComplexPullback_left :
    smallRelativeCochainComplexι L U V ≫
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L = 0 :=
  familyRelativeCochainComplexι_comp_cochainComplexPullback L
    (Bool.rec (motive := fun _ ↦ Set X) U V) false

instance mono_smallRelativeCochainComplexι : Mono (smallRelativeCochainComplexι L U V) :=
  mono_familyRelativeCochainComplexι L (Bool.rec (motive := fun _ ↦ Set X) U V)

/-- **The cochains vanishing on the simplices of `U` and of `V`**: a cochain of `X` with values in
`L` comes from `TauCeti.LocalCoefficientSystem.smallRelativeCochainComplex` exactly when it
restricts to zero on `U` and on `V`. -/
theorem exists_smallRelativeCochainComplexι_f_apply_eq_iff (n : ℕ) (c : L.cochainComplex.X n) :
    (∃ c', (smallRelativeCochainComplexι L U V).f n c' = c) ↔
      (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L).f n c = 0 ∧
        (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) L).f n c = 0 := by
  refine (exists_familyRelativeCochainComplexι_f_apply_eq_iff L
    (Bool.rec (motive := fun _ ↦ Set X) U V) n c).trans ?_
  exact ⟨fun h ↦ ⟨h false, h true⟩, fun h i ↦ by cases i; exacts [h.1, h.2]⟩

/-- The cochains vanishing on the simplices of `U` and of `V` restrict to zero on the cochains of
`U ∪ V` subordinate to the cover. -/
@[reassoc (attr := simp)]
lemma smallRelativeCochainComplexι_unionCochainComplexToSmall :
    smallRelativeCochainComplexι L U V ≫ unionCochainComplexToSmall L U V = 0 :=
  by
    ext n c : 3
    exact (unionCochainComplexToSmall_f_eq_zero_iff L U V n _).2
      ((exists_smallRelativeCochainComplexι_f_apply_eq_iff L U V n _).1 ⟨c, rfl⟩)

/-- The cochain sequence of the cochains vanishing on the simplices of `U` and of `V`, the cochains
of `X`, and the cochains of `U ∪ V` subordinate to the cover. -/
abbrev smallRelativeCochainShortComplex :
    ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk _ _ (smallRelativeCochainComplexι_unionCochainComplexToSmall L U V)

/-- The cochain sequence of the cochains vanishing on the simplices of `U` and of `V`, the cochains
of `X`, and the cochains of `U ∪ V` subordinate to the cover is short exact. -/
lemma shortExact_smallRelativeCochainShortComplex :
    (smallRelativeCochainShortComplex L U V).ShortExact where
  exact := (HomologicalComplex.exact_iff_degreewise_exact _).2 fun n ↦
    (ShortComplex.moduleCat_exact_iff _).2 fun c hc ↦
      (exists_smallRelativeCochainComplexι_f_apply_eq_iff L U V n c).2
        ((unionCochainComplexToSmall_f_eq_zero_iff L U V n c).1 hc)

/-- The inclusion of the cochains vanishing on the simplices of `U` and of `V` into the cochains of
`X` is injective in every degree. -/
theorem smallRelativeCochainComplexι_f_injective (n : ℕ) :
    Function.Injective ((smallRelativeCochainComplexι L U V).f n).hom :=
  familyRelativeCochainComplexι_f_injective L (Bool.rec (motive := fun _ ↦ Set X) U V) n

/-- The relative cochains of `(X, U ∪ V)` vanish on the simplices of `U` and of `V`. -/
@[reassoc (attr := simp)]
lemma directCochainComplexι_unionCochainComplexToSmall :
    (TopPair.ofSubset (U ∪ V)).directCochainComplexι L ≫ unionCochainComplexToSmall L U V = 0 := by
  rw [unionCochainComplexToSmall]
  exact (TopPair.directCochainComplexι_comp_cochainComplexPullback_assoc
    (TopPair.ofSubset (U ∪ V)) L _).trans zero_comp

variable {L U V} in
/-- A morphism into the cochains of `X` that restricts to zero on both `U` and `V` lifts to
the binary relative complex. -/
def smallRelativeCochainComplexLift {C : CochainComplex (ModuleCat.{max v w} R) ℕ}
    (f : C ⟶ L.cochainComplex)
    (hU : f ≫ cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L = 0)
    (hV : f ≫ cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) L = 0) :
    C ⟶ smallRelativeCochainComplex L U V :=
  familyRelativeCochainComplexLift (U := Bool.rec (motive := fun _ ↦ Set X) U V) f fun i ↦ by
    cases i
    exacts [hU, hV]

variable {L U V} in
/-- The lift to the cochains vanishing on the simplices of `U` and of `V`, read in the cochains of
`X`, is the original morphism. -/
@[reassoc (attr := simp)]
lemma smallRelativeCochainComplexLift_ι {C : CochainComplex (ModuleCat.{max v w} R) ℕ}
    (f : C ⟶ L.cochainComplex)
    (hU : f ≫ cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal U)) L = 0)
    (hV : f ≫ cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal V)) L = 0) :
    smallRelativeCochainComplexLift f hU hV ≫ smallRelativeCochainComplexι L U V = f := by
  unfold smallRelativeCochainComplexLift smallRelativeCochainComplexι
  exact familyRelativeCochainComplexLift_ι _ _

/-- **The inclusion of the relative cochains of `(X, U ∪ V)`** into the cochains vanishing on the
simplices of `U` and of `V`. -/
def directCochainComplexToSmallRelative :
    (TopPair.ofSubset (U ∪ V)).directCochainComplex L ⟶ smallRelativeCochainComplex L U V :=
  smallRelativeCochainComplexLift ((TopPair.ofSubset (U ∪ V)).directCochainComplexι L)
    (by rw [← cochainComplexPullback_comp_subsetCochainComplexPullback L
          (Set.subset_union_left (s := U) (t := V))]
        exact (TopPair.directCochainComplexι_comp_cochainComplexPullback_assoc
          (TopPair.ofSubset (U ∪ V)) L _).trans zero_comp)
    (by rw [← cochainComplexPullback_comp_subsetCochainComplexPullback L
          (Set.subset_union_right (s := U) (t := V))]
        exact (TopPair.directCochainComplexι_comp_cochainComplexPullback_assoc
          (TopPair.ofSubset (U ∪ V)) L _).trans zero_comp)

/-- In the cochains of `X`, the inclusion of the relative cochains of `(X, U ∪ V)` into the
cochains vanishing on the simplices of `U` and of `V` is the identity. -/
@[reassoc (attr := simp)]
lemma directCochainComplexToSmallRelative_smallRelativeCochainComplexι :
    directCochainComplexToSmallRelative L U V ≫ smallRelativeCochainComplexι L U V =
      (TopPair.ofSubset (U ∪ V)).directCochainComplexι L :=
  smallRelativeCochainComplexLift_ι _ _ _

/-- The map from the cochain sequence of the pair `(X, U ∪ V)` to that of the cochains vanishing on
the simplices of `U` and of `V`: the inclusion of kernels, the identity of the cochains of `X`, and
the restriction of the cochains of `U ∪ V` to those subordinate to the cover. -/
private def directSmallRelativeShortComplexHom :
    (TopPair.ofSubset (U ∪ V)).directCochainComplexShortComplex L ⟶
      smallRelativeCochainShortComplex L U V where
  τ₁ := directCochainComplexToSmallRelative L U V
  τ₂ := 𝟙 _
  τ₃ := cochainComplexToSmall _ _ _
  comm₁₂ := by
    simp only [directCochainComplexToSmallRelative_smallRelativeCochainComplexι, Category.comp_id]
  comm₂₃ := by
    -- The subspace of `(X, U ∪ V)` is included by `ContinuousMap.subtypeVal (U ∪ V)`, by
    -- definition, so both composites are `unionCochainComplexToSmall`.
    exact Category.id_comp _

/-- The inclusion of the relative cochains of `(X, U ∪ V)` into the cochains vanishing on the
simplices of `U` and of `V` is a quasi-isomorphism as soon as the restriction from `U ∪ V` to its
cochains subordinate to the cover is one: the two cochain sequences agree on the cochains of `X`. -/
theorem quasiIso_directCochainComplexToSmallRelative_of_quasiIso
    (h : QuasiIso (cochainComplexToSmall ((pullback (X := TopCat.of ↥(U ∪ V))
      (ContinuousMap.subtypeVal (U ∪ V))).obj L) ((↑) ⁻¹' U) ((↑) ⁻¹' V))) :
    QuasiIso (directCochainComplexToSmallRelative L U V) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₁ (directSmallRelativeShortComplexHom L U V)
    ((TopPair.ofSubset (U ∪ V)).shortExact_directCochainComplexShortComplex L)
    (shortExact_smallRelativeCochainShortComplex L U V) (inferInstanceAs (QuasiIso (𝟙 _))) h

end SmallRelative

section QuasiIso

variable {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max u v w} R X)
  {U V : Set X}

/-- **The small-cochain comparison for subsets open in their union**: if `U` and `V` are open in
`U ∪ V`, the inclusion of the relative cochains of `(X, U ∪ V)` with values in `L` into the cochains
vanishing on the simplices of `U` and of `V` is a quasi-isomorphism. -/
theorem quasiIso_directCochainComplexToSmallRelative
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) :
    QuasiIso (directCochainComplexToSmallRelative.{u, v, max u w} L U V) :=
  quasiIso_directCochainComplexToSmallRelative_of_quasiIso.{u, v, max u w} L U V
    (quasiIso_cochainComplexToSmall ((pullback (X := TopCat.of ↥(U ∪ V))
      (ContinuousMap.subtypeVal (U ∪ V))).obj L) hU hV (Set.eq_univ_of_forall fun x ↦ x.property))

end QuasiIso

section QuasiIsoMax

/- The ground ring lies in a universe `max v w₁` containing that of the points of `X`, and the
fibres of `L` in a universe containing that of the ground ring; this is the form in which the
relative cup products of `TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Cup.Excisive` use the
comparison. There the inclusion is `directCochainComplexToSmallRelative.{max v w₁, v, max w₁ w}`, a
different constant from the inclusion of the general statement. -/
variable {R : Type (max v w₁)} [Ring R] {X : TopCat.{v}}
  (L : LocalCoefficientSystem.{max v w₁, v, max v w₁ w} R X) {U V : Set X}

/-- `TauCeti.LocalCoefficientSystem.quasiIso_directCochainComplexToSmallRelative` for a ground ring
in a universe containing the points of `X`, as for the relative cup products. -/
theorem quasiIso_directCochainComplexToSmallRelative'
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) :
    QuasiIso (directCochainComplexToSmallRelative.{max v w₁, v, max w₁ w} L U V) :=
  quasiIso_directCochainComplexToSmallRelative_of_quasiIso.{max v w₁, v, max w₁ w} L U V
    (quasiIso_cochainComplexToSmall.{max v w₁, v, w} _ hU hV
      (Set.eq_univ_of_forall fun x ↦ x.property))

end QuasiIsoMax

end TauCeti.LocalCoefficientSystem
