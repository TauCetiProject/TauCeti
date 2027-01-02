/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.CharP.Two
public import TauCeti.AlgebraicTopology.Singular.Transfer.Relative
import Mathlib.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.End
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicTopology.LocalCoefficient.TransferSequence
import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Coefficients
import TauCeti.AlgebraicTopology.Singular.Transfer.PermutationLocalSystem
import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients

/-!
# The transfer exact sequence of a double covering in characteristic two

Let `p : E ⟶ B` be a covering map whose fibres have two points and let `A ⊆ B`. With coefficients
in a ring `S` of characteristic two the relative transfer and `p_*` form a short exact sequence of
relative singular chains

`0 ⟶ C(B, A) ⟶ C(E, p⁻¹ A) ⟶ C(B, A) ⟶ 0`.

It is the sequence of relative twisted chains of the transfer sequence of the permutation local
system of `p`. Its long exact homology sequence shows that, when the homology of `(E, p⁻¹ A)`
vanishes below degree `n`, so does that of `(B, A)`, and `p_*` is surjective in degree `n`. If
moreover `p` is the quotient covering map of an action of a group with at most two elements, then
every morphism out of `Hₙ(E, p⁻¹ A)` which is invariant under the deck transformation factors
uniquely through `p_*`.

The homological statements are made for coefficients in a module `T` over a ring `R` which is the
restriction of scalars of `S` along a ring homomorphism `R →+* S`, for instance `ℤ/2` over `ℤ`.

## Main results

* `IsCoveringMap.singularPairTransfer_comp_singularChainComplexMap_eq_zero_of_charTwo` and
  `IsCoveringMap.shortExact_singularPairTransfer`: the transfer exact sequence.
* `IsCoveringMap.isZero_singularHomology_of_isZero_preimage` and
  `IsCoveringMap.epi_singularHomologyMap_ofSubsetMap`: vanishing of the homology of the base and
  surjectivity of `p_*`.
* `IsQuotientCoveringMap.existsUnique_singularHomologyMap_comp_eq`: descent of an invariant
  morphism out of the homology of the total space.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.G, and the proof of Proposition 2B.6 for the transfer exact sequence with `ℤ/2`
  coefficients.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti.TopCat

universe u

namespace IsCoveringMap

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
  (A : Set B) (hcard : ∀ b, Nat.card ↥(p ⁻¹' {b}) = 2)

include hcard

section CharTwo

variable (S : Type u) [Ring S] [CharP S 2]

/-- For a double covering and coefficients of characteristic two, the relative transfer followed
by `p_*` vanishes. -/
theorem singularPairTransfer_comp_singularChainComplexMap_eq_zero_of_charTwo :
    hp.singularPairTransfer hfin A (ModuleCat.of S S) ≫
      TopPair.singularChainComplexMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A))
        (ModuleCat.of S S) = 0 := by
  rw [singularPairTransfer_comp_singularChainComplexMap hp hfin A _ hcard]
  exact (TopPair.toSSetPair.obj (TopPair.ofSubset A)).nsmul_id_chainComplex_eq_zero
    (ModuleCat.nsmul_id_eq_zero_iff.2 fun x ↦
      (two_nsmul x).trans (CharTwo.add_self_eq_zero (R := S) x))

/-- **The transfer exact sequence of a double covering.** Over a ring `S` of characteristic two,
the relative transfer and `p_*` form a short exact sequence
`0 ⟶ C(B, A; S) ⟶ C(E, p⁻¹ A; S) ⟶ C(B, A; S) ⟶ 0`. -/
theorem shortExact_singularPairTransfer :
    (ShortComplex.mk (hp.singularPairTransfer hfin A (ModuleCat.of S S))
      (TopPair.singularChainComplexMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A))
        (ModuleCat.of S S))
      (singularPairTransfer_comp_singularChainComplexMap_eq_zero_of_charTwo hp hfin A hcard
        S)).ShortExact := by
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    ((TopPair.ofSubset A).twistedChainComplexConstantIso (ModuleCat.of S S))
    (hp.singularPairChainComplexPermutationIso S A).symm
    ((TopPair.ofSubset A).twistedChainComplexConstantIso (ModuleCat.of S S))
    (hp.twistedChainComplexConstantIso_hom_comp_singularPairTransfer S A hfin)
    (hp.singularPairChainComplexPermutationIso_inv_comp_singularChainComplexMap S A))
    (TopPair.shortExact_twistedChainComplexCoefficientShortComplex.{u, u, u}
      (TopPair.ofSubset A)
      (hp.shortExact_permutationLocalSystemTransfer_augmentation (R := S) hfin hcard))

include hp hfin in
private theorem homology_of_charTwo {n : ℕ}
    (hvan : ∀ i < n, IsZero
      ((TopPair.ofSubset (p ⁻¹' A)).singularHomology (ModuleCat.of S S) i)) :
    (∀ i < n, IsZero ((TopPair.ofSubset A).singularHomology (ModuleCat.of S S) i)) ∧
      Epi (TopPair.singularHomologyMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A))
        (ModuleCat.of S S) n) := by
  have hS := hp.shortExact_singularPairTransfer hfin A hcard S
  have hbase : ∀ i < n,
      IsZero ((TopPair.ofSubset A).singularHomology (ModuleCat.of S S) i) := fun i hi ↦
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      (hS.exactAt_X₃_of_exactAt_X₂ (Iso.refl _)
        (fun j hj ↦ (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (hvan j hj)) hi)
  exact ⟨hbase, hS.epi_homologyMap_g n fun j hj ↦
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (hbase j (by simp at hj; omega))⟩

end CharTwo

end IsCoveringMap

namespace IsCoveringMap

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
  (A : Set B) (hcard : ∀ b, Nat.card ↥(p ⁻¹' {b}) = 2)
  {R : Type*} {S : Type u} [Ring R] [Ring S] [CharP S 2] {ψ : R →+* S} {T : ModuleCat.{u} R}
  (e : T ≅ (ModuleCat.restrictScalars ψ).obj (ModuleCat.of S S)) {n : ℕ}
  (hvan : ∀ i < n, IsZero ((TopPair.ofSubset (p ⁻¹' A)).singularHomology T i))

include hp hfin hcard e hvan

/-- For a double covering `p` and coefficients of characteristic two, if the homology of
`(E, p⁻¹ A)` vanishes below degree `n`, then so does that of `(B, A)`. -/
theorem isZero_singularHomology_of_isZero_preimage {i : ℕ} (hi : i < n) :
    IsZero ((TopPair.ofSubset A).singularHomology T i) :=
  (TopPair.isZero_singularHomology_iff_of_iso_restrictScalars e _ i).2
    ((hp.homology_of_charTwo hfin A hcard S fun j hj ↦
      (TopPair.isZero_singularHomology_iff_of_iso_restrictScalars e _ j).1 (hvan j hj)).1 i hi)

/-- For a double covering `p` and coefficients of characteristic two, if the homology of
`(E, p⁻¹ A)` vanishes below degree `n`, then `p_*` is surjective on homology in degree `n`. -/
theorem epi_singularHomologyMap_ofSubsetMap :
    Epi (TopPair.singularHomologyMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) T n) := by
  have := (hp.homology_of_charTwo hfin A hcard S fun j hj ↦
    (TopPair.isZero_singularHomology_iff_of_iso_restrictScalars e _ j).1 (hvan j hj)).2
  rw [(Iso.eq_inv_comp _).2
    (TopPair.map_singularHomologyMap_comp_singularHomologyRestrictScalarsIso_hom
    e (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) n).symm]
  infer_instance

end IsCoveringMap

namespace IsQuotientCoveringMap

variable {E B : TopCat.{u}} {p : E ⟶ B} {G : Type*} [Group G] [MulAction G E]
  (hG : IsQuotientCoveringMap p G) (A : Set B) {g : G} (huniv : ∀ x : G, x = 1 ∨ x = g)
  {R : Type*} {S : Type u} [Ring R] [Ring S] [CharP S 2] {ψ : R →+* S} {T : ModuleCat.{u} R}
  (e : T ≅ (ModuleCat.restrictScalars ψ).obj (ModuleCat.of S S)) {n : ℕ}
  (hvan : ∀ i < n, IsZero ((TopPair.ofSubset (p ⁻¹' A)).singularHomology T i))

/-- The identity element acts on relative singular chains by the identity. -/
private theorem singularChainComplexMap_one_smul (M : ModuleCat.{u} R) :
    haveI := hG.toContinuousConstSMul
    TopPair.singularChainComplexMap (TopPair.ofSubsetMap
      (TopCat.ofHom ⟨((1 : G) • ·), continuous_const_smul (1 : G)⟩)
        (hG.mapsTo_smul_preimage A 1)) M = 𝟙 _ := by
  have := hG.toContinuousConstSMul
  have key (f : E ⟶ E) (hf : Set.MapsTo f (p ⁻¹' A) (p ⁻¹' A)) (h : f = 𝟙 E) :
      TopPair.ofSubsetMap f hf = 𝟙 _ := by
    subst h
    exact TopPair.ofSubsetMap_id _
  rw [key _ _ (TopCat.ext fun x ↦ one_smul G x), TopPair.singularChainComplexMap_id]

include hG huniv in
/-- For a group `{1, g}` with `g ≠ 1`, the transfer of `p_*` of a homology class is the class plus
its image under `g`. -/
private theorem singularHomologyMap_comp_homologyMap_singularPairTransfer [Finite G] (hg : g ≠ 1)
    (M : ModuleCat.{u} R) (n : ℕ) :
    haveI := hG.toContinuousConstSMul
    TopPair.singularHomologyMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) M n ≫
        HomologicalComplex.homologyMap
          (hG.isCoveringMap.singularPairTransfer hG.finite_fiber A M) n =
      𝟙 _ + TopPair.singularHomologyMap (TopPair.ofSubsetMap
        (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) (hG.mapsTo_smul_preimage A g)) M n := by
  classical
  have := hG.toContinuousConstSMul
  have := Fintype.ofFinite G
  have h := (hG.singularChainComplexMap_comp_singularPairTransfer A M).trans
    ((Fintype.sum_eq_add (1 : G) g hg.symm fun x hx ↦ absurd (huniv x) (not_or.2 hx)).trans
      (congrArg (· + _) (hG.singularChainComplexMap_one_smul A M)))
  have h' := congrArg (HomologicalComplex.homologyMap · n) h
  simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_add,
    HomologicalComplex.homologyMap_id] at h'
  exact h'

include hG huniv in
/-- For the trivial group, `p_*` is an isomorphism on relative singular chains. -/
private theorem isIso_singularChainComplexMap_of_eq_one (hg : g = 1) :
    IsIso (TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) T) := by
  have : Unique G := ⟨⟨1⟩, fun x ↦ (huniv x).elim id fun h ↦ h.trans hg⟩
  have := hG.toContinuousConstSMul
  refine ⟨hG.isCoveringMap.singularPairTransfer hG.finite_fiber A T, ?_, ?_⟩
  · rw [hG.singularChainComplexMap_comp_singularPairTransfer A T,
      Fintype.sum_eq_single (1 : G) fun x hx ↦ absurd (Subsingleton.elim x 1) hx]
    exact hG.singularChainComplexMap_one_smul A T
  · rw [hG.isCoveringMap.singularPairTransfer_comp_singularChainComplexMap hG.finite_fiber A T
      fun b ↦ (hG.natCard_fiber b).trans Nat.card_unique, one_nsmul]

include hG huniv e hvan in
/-- For a group `{1, g}` with `g ≠ 1` and coefficients of characteristic two, if the homology of
`(E, p⁻¹ A)` vanishes below degree `n`, the sequence `Hₙ(E) ⟶ Hₙ(E) ⟶ Hₙ(B)` of `𝟙 + g_*` and
`p_*` is exact in the middle, and `p_*` is surjective in degree `n`. -/
private theorem exact_id_add_singularHomologyMap (hg : g ≠ 1)
    (hw : haveI := hG.toContinuousConstSMul
      (𝟙 _ + TopPair.singularHomologyMap (TopPair.ofSubsetMap
        (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) (hG.mapsTo_smul_preimage A g)) T n) ≫
          TopPair.singularHomologyMap
            (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) T n = 0) :
    (ShortComplex.mk _ _ hw).Exact ∧
      Epi (TopPair.singularHomologyMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) T n) := by
  have := hG.toContinuousConstSMul
  have : Finite G := Set.finite_univ_iff.1 <|
    (Set.toFinite {1, g}).subset fun x _ ↦ huniv x
  have hcard (b) : Nat.card ↥(p ⁻¹' {b}) = 2 :=
    (hG.natCard_fiber b).trans
      ((Nat.card_eq_two_iff' (1 : G)).2 ⟨g, hg, fun x hx ↦ (huniv x).resolve_left hx⟩)
  refine ⟨?_, hG.isCoveringMap.epi_singularHomologyMap_ofSubsetMap hG.finite_fiber A hcard e hvan⟩
  set τ := TopPair.ofSubsetMap (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩)
    (hG.mapsTo_smul_preimage A g)
  set q := TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)
  have hS := hG.isCoveringMap.shortExact_singularPairTransfer hG.finite_fiber A hcard S
  have hq : Epi (TopPair.singularHomologyMap q (ModuleCat.of S S) n) :=
    (hG.isCoveringMap.homology_of_charTwo hG.finite_fiber A hcard S fun j hj ↦
      (TopPair.isZero_singularHomology_iff_of_iso_restrictScalars e _ j).1 (hvan j hj)).2
  have hdeck := hG.singularHomologyMap_comp_homologyMap_singularPairTransfer A huniv hg
    (ModuleCat.of S S) n
  have htq : HomologicalComplex.homologyMap
        (hG.isCoveringMap.singularPairTransfer hG.finite_fiber A (ModuleCat.of S S)) n ≫
      TopPair.singularHomologyMap q (ModuleCat.of S S) n = 0 :=
    (HomologicalComplex.homologyMap_comp _ _ n).symm.trans <|
      (congrArg (HomologicalComplex.homologyMap · n)
        (IsCoveringMap.singularPairTransfer_comp_singularChainComplexMap_eq_zero_of_charTwo
          hG.isCoveringMap hG.finite_fiber A hcard S)).trans
            (HomologicalComplex.homologyMap_zero _ _ n)
  have hzero : (𝟙 _ + TopPair.singularHomologyMap τ (ModuleCat.of S S) n) ≫
      TopPair.singularHomologyMap q (ModuleCat.of S S) n = 0 := by
    rw [← hdeck, Category.assoc, htq, comp_zero]
  have hexS : (ShortComplex.mk _ _ hzero).Exact :=
    ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono hzero
      (TopPair.singularHomologyMap q (ModuleCat.of S S) n) _ _ (𝟙 _) hdeck.symm
      (Category.comp_id _).symm htq (hS.homology_exact₂ n)
  refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
    ((TopPair.ofSubset (p ⁻¹' A)).singularHomologyRestrictScalarsIso e n)
    ((TopPair.ofSubset (p ⁻¹' A)).singularHomologyRestrictScalarsIso e n)
    ((TopPair.ofSubset A).singularHomologyRestrictScalarsIso e n) ?_ ?_)).1
    (hexS.map (ModuleCat.restrictScalars ψ))
  · dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_f]
    rw [Functor.map_add, CategoryTheory.Functor.map_id, Preadditive.comp_add,
      Preadditive.add_comp, Category.comp_id, Category.id_comp,
      TopPair.map_singularHomologyMap_comp_singularHomologyRestrictScalarsIso_hom]
  · exact (TopPair.map_singularHomologyMap_comp_singularHomologyRestrictScalarsIso_hom e q n).symm

include hG huniv e hvan in
/-- **Descent of invariant morphisms along a double covering.** Let a group with at most the two
elements `1` and `g` act on `E` with quotient `p : E ⟶ B`, and let `A ⊆ B`. If the homology of
`(E, p⁻¹ A)` with coefficients of characteristic two vanishes below degree `n`, every morphism out
of `Hₙ(E, p⁻¹ A)` which is invariant under `g` factors uniquely through `p_*`. -/
theorem existsUnique_singularHomologyMap_comp_eq {M : ModuleCat.{u} R}
    (φ : (TopPair.ofSubset (p ⁻¹' A)).singularHomology T n ⟶ M)
    (hφ : haveI := hG.toContinuousConstSMul
      TopPair.singularHomologyMap (TopPair.ofSubsetMap
        (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) (hG.mapsTo_smul_preimage A g)) T n ≫
          φ = φ) :
    ∃! Λ : (TopPair.ofSubset A).singularHomology T n ⟶ M,
      TopPair.singularHomologyMap (TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)) T n ≫ Λ =
        φ := by
  have := hG.toContinuousConstSMul
  set q := TopPair.ofSubsetMap p (Set.mapsTo_preimage p A)
  by_cases hg : g = 1
  · have := hG.isIso_singularChainComplexMap_of_eq_one A huniv (T := T) hg
    have : IsIso (TopPair.singularHomologyMap q T n) :=
      inferInstanceAs (IsIso (HomologicalComplex.homologyMap
        (TopPair.singularChainComplexMap q T) n))
    exact ⟨inv (TopPair.singularHomologyMap q T n) ≫ φ, IsIso.hom_inv_id_assoc _ _,
      fun Λ hΛ ↦ (IsIso.eq_inv_comp _).2 hΛ⟩
  set τ := TopPair.ofSubsetMap (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩)
    (hG.mapsTo_smul_preimage A g)
  have hT : (2 : ℕ) • 𝟙 T = 0 := by
    have h := congrArg (ModuleCat.restrictScalars ψ).map
      (ModuleCat.nsmul_id_eq_zero_iff (M := ModuleCat.of S S) (e := 2) |>.2 fun x ↦
        (two_nsmul x).trans (CharTwo.add_self_eq_zero (R := S) x))
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
    have hconj : (2 : ℕ) • 𝟙 T =
        e.hom ≫ ((2 : ℕ) • 𝟙 ((ModuleCat.restrictScalars ψ).obj (ModuleCat.of S S))) ≫ e.inv := by
      rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, e.hom_inv_id]
    rw [hconj, h, zero_comp, comp_zero]
  have htwo (P : TopPair.{u}) (f : P.singularHomology T n ⟶ M) : f + f = 0 := by
    rw [← two_nsmul, ← Category.id_comp f, ← Preadditive.nsmul_comp,
      (TopPair.toSSetPair.obj P).nsmul_id_homology_eq_zero hT n, zero_comp]
  have hτq : TopPair.singularHomologyMap τ T n ≫ TopPair.singularHomologyMap q T n =
      TopPair.singularHomologyMap q T n := by
    have hcomp : τ ≫ q = q :=
      TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (TopCat.ext fun _ ↦ hG.map_smul g)
    rw [← TopPair.singularHomologyMap_comp, hcomp]
  have hw : (𝟙 _ + TopPair.singularHomologyMap τ T n) ≫
      TopPair.singularHomologyMap q T n = 0 := by
    rw [Preadditive.add_comp, Category.id_comp, hτq, ← two_nsmul,
      ← Category.comp_id (TopPair.singularHomologyMap q T n), ← Preadditive.comp_nsmul,
      (TopPair.toSSetPair.obj (TopPair.ofSubset A)).nsmul_id_homology_eq_zero hT n, comp_zero]
  obtain ⟨hex, hq⟩ := hG.exact_id_add_singularHomologyMap A huniv e hvan hg hw
  have h0 : (𝟙 _ + TopPair.singularHomologyMap τ T n) ≫ φ = 0 := by
    rw [Preadditive.add_comp, Category.id_comp, hφ, htwo _ φ]
  have : Epi (ShortComplex.mk _ _ hw).g := hq
  exact ⟨hex.desc φ h0, hex.g_desc φ h0,
    fun Λ hΛ ↦ (cancel_epi (TopPair.singularHomologyMap q T n)).1
      (hΛ.trans (hex.g_desc φ h0).symm)⟩

end IsQuotientCoveringMap
