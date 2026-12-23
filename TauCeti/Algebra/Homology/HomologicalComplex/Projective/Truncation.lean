/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Stably
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Embedding.Regrade
import TauCeti.Algebra.Homology.Embedding.Restriction.Homotopy
import TauCeti.Algebra.Homology.Embedding.TruncLE
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.Algebra.Homology.Split
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Cutting off a split exact end of a complex

Let `K` be an integer-indexed cochain complex in an abelian category which is exact in degrees
`> n`, so that the inclusion `K.truncLE n ⟶ K` of its canonical truncation, which has the cycles
`Zⁿ` in degree `n`, is a quasi-isomorphism. If moreover `K` is strictly bounded above and its terms
in degrees `> n` are projective, then its cycles in degrees `> n` are projective
(`CochainComplex.projective_cycles_of_isLE`), by descending induction along the short exact
sequences `0 ⟶ Zⁱ ⟶ Kⁱ ⟶ Zⁱ⁺¹ ⟶ 0`, and the inclusion is a homotopy equivalence
(`CochainComplex.homotopyEquivalences_ιTruncLE_of_projective`). Indeed, its cokernel is an acyclic
complex which vanishes below `n` and agrees with `K` above `n`, so its term in degree `n` is
isomorphic to the projective object `Zⁿ⁺¹`. Being a bounded above acyclic complex of projectives,
the cokernel is contractible, and the inclusion splits in each degree since the terms of the
cokernel are projective. A degreewise split monomorphism with contractible cokernel is a homotopy
equivalence.

Dually, if `K` is exact in degrees `< n`, its terms in degrees `≤ n` are projective and its
opcycles in degree `n` are projective, then the projection `K ⟶ K.truncGE n` is a homotopy
equivalence (`CochainComplex.homotopyEquivalences_πTruncGE_of_projective`). Here no bound on `K` is
needed: the kernel of the projection is an acyclic complex of projectives which vanishes above `n`.
In both cases the terms of the truncation are retracts of those of `K`
(`CochainComplex.nonempty_retract_truncLEX`, `CochainComplex.nonempty_retract_truncGEX`).

Regraded as chain complexes, these results remove an exact lower or upper end of a chain complex
up to homotopy equivalence (`ChainComplex.exists_homotopyEquiv_of_exactAt_lt` and
`ChainComplex.exists_homotopyEquiv_of_exactAt_gt`). The new complex keeps the terms on the other
side of the cut, has the cycles, respectively the opcycles, in the degree of the cut, and all of its
terms are retracts of those of `K`. For complexes of modules this preserves finite generation and
projectivity of the terms.

**Classes closed under cancellation.** Let `P` be a class of objects which is closed under
isomorphisms and contains `X` whenever it contains `X ⊞ Y` and `Y`, for instance the finitely
generated stably free modules. A retract of an object of `P` need not be in `P`. But if `K` vanishes
far enough beyond the cut, then the cycles, respectively the opcycles, at the cut are obtained from
the terms of `K` by finitely many split short exact sequences. So they are in `P` if the terms of
`K` are (`ChainComplex.prop_cycles_of_exactAt_lt` and `ChainComplex.prop_opcycles_of_exactAt_gt`),
and the terms of the new complex are in `P` too. Unlike for the homotopy equivalence, the bound is
needed at the upper end as well. For instance, let `e` be an idempotent endomorphism of a finitely
generated free module `F` whose image is not stably free. The complex `⋯ ⟶ F ⟶ F ⟶ F ⟶ 0` with
differentials alternately `e` and `1 - e`, the last one being `e`, is exact above its lowest degree,
and its opcycles `F / e(F)` there are projective but not stably free.

## Main results

* `CochainComplex.projective_cycles_of_isLE`: the cycles of a bounded above complex exact and
  projective above `n` are projective above `n`.
* `CochainComplex.homotopyEquivalences_ιTruncLE_of_projective` and
  `CochainComplex.homotopyEquivalences_πTruncGE_of_projective`: the truncation maps are homotopy
  equivalences when the removed end is split exact.
* `ChainComplex.exists_homotopyEquiv_of_exactAt_lt` and
  `ChainComplex.exists_homotopyEquiv_of_exactAt_gt`: the chain complex versions.
* `ChainComplex.exists_homotopyEquiv_prop_of_exactAt_lt`,
  `ChainComplex.exists_homotopyEquiv_prop_of_exactAt_gt` and
  `ChainComplex.exists_homotopyEquiv_prop_of_exactAt`: cutting off a split exact lower end, upper
  end or both ends of a complex which is bounded at each removed end and has terms in a class closed
  under isomorphisms and cancellation gives a complex with terms in that class.
* `ChainComplex.exists_homotopyEquiv_prop_iff_exactAt_lt`: the criterion for a bounded complex with
  terms in such a class to have a model with terms in the class which vanishes below `k`.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of rings*,
  arXiv:2009.07225v4, proof of Lemma 1.1.6, and Remark 1.1.8.
* @sqrt-of-2, [Tau Ceti PR #44576](https://github.com/TauCetiProject/TauCeti/pull/44576): the
  splitting of the cycles, the regrading step and the retract description of the truncated terms
  are adapted from it (its truncation lemmas assumed every term projective).
-/

public section

open CategoryTheory Limits

namespace CochainComplex

open HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)

/-- **Projective cycles above an exact end**: if `K` is strictly bounded above, exact in degrees
`> n` and has projective terms in degrees `> n`, then its cycles in degrees `> n` are
projective. -/
theorem projective_cycles_of_isLE (n b : ℤ) [K.IsStrictlyLE b] [K.IsLE n]
    (hP : ∀ i, n < i → Projective (K.X i)) {i : ℤ} (hi : n < i) : Projective (K.cycles i) :=
  K.projective_cycles_of_projective_homology_gt b i (fun j hj ↦ hP j (by lia))
    (fun j hj ↦ (K.exactAt_of_isLE n j (by lia)).isZero_homology.projective)

/-- If `K` is strictly bounded above, exact in degrees `> n` and has projective terms in degrees
`> n`, then the cycles in degree `n` split off `Kⁿ`. -/
theorem isSplitMono_iCycles_of_isLE (n b : ℤ) [K.IsStrictlyLE b] [K.IsLE n]
    (hP : ∀ i, n < i → Projective (K.X i)) : IsSplitMono (K.iCycles n) :=
  K.isSplitMono_iCycles_of_projective_homology_gt b n hP
    (fun j hj ↦ (K.exactAt_of_isLE n j hj).isZero_homology.projective)

/-- If the cycles in degree `n` split off `Kⁿ`, each term of the canonical truncation `K.truncLE n`
is a retract of the corresponding term of `K`. -/
theorem nonempty_retract_truncLEX (n i : ℤ) [IsSplitMono (K.iCycles n)] :
    Nonempty (Retract ((K.truncLE n).X i) (K.X i)) := by
  obtain hi | rfl | hi := lt_trichotomy i n
  · exact ⟨.ofIso (K.truncLEXIso n i hi)⟩
  · exact ⟨(Retract.ofIso (K.truncLEXIsoCycles i)).trans
      ⟨K.iCycles i, retraction (K.iCycles i), IsSplitMono.id _⟩⟩
  · exact ⟨⟨0, 0, ((K.truncLE n).isZero_of_isStrictlyLE n i hi).eq_of_src _ _⟩⟩

/-- If the projection of `Kⁿ` onto the opcycles in degree `n` splits, each term of the canonical
truncation `K.truncGE n` is a retract of the corresponding term of `K`. -/
theorem nonempty_retract_truncGEX (n i : ℤ) [IsSplitEpi (K.pOpcycles n)] :
    Nonempty (Retract ((K.truncGE n).X i) (K.X i)) := by
  obtain hi | rfl | hi := lt_trichotomy i n
  · exact ⟨⟨0, 0, ((K.truncGE n).isZero_of_isStrictlyGE n i hi).eq_of_src _ _⟩⟩
  · exact ⟨(Retract.ofIso (K.truncGEXIsoOpcycles i)).trans
      ⟨section_ (K.pOpcycles i), K.pOpcycles i, IsSplitEpi.id _⟩⟩
  · exact ⟨.ofIso (K.truncGEXIso n i hi)⟩

/-- The cokernel of the inclusion `K.truncLE n ⟶ K` has projective terms when `K` is strictly
bounded above, exact in degrees `> n` and projective in degrees `> n`. -/
private lemma projective_shortComplexTruncLE_X₃_X (n b : ℤ) [K.IsStrictlyLE b] [K.IsLE n]
    (hP : ∀ i, n < i → Projective (K.X i)) (i : ℤ) :
    Projective ((K.shortComplexTruncLE n).X₃.X i) := by
  let T := (K.shortComplexTruncLE n).X₃
  have hS (i : ℤ) := (shortExact_iff_degreewise_shortExact _).1
    (K.shortComplexTruncLE_shortExact n) i
  have hT : T.Acyclic := (K.shortComplexTruncLE_shortExact n).acyclic_X₃ inferInstance
  have hlow (i : ℤ) (hi : i < n) : IsZero (T.X i) := (hS i).isIso_f_iff.1
    (isIso_ιTruncLE_f K _ (i := (n - i).toNat) (by simp; lia)
      (by rw [ComplexShape.boundaryLE_embeddingUpIntLE_iff]; lia))
  have hP' (i : ℤ) (hi : n < i) : Projective (T.X i) := by
    have : IsIso ((K.shortComplexTruncLE n).g.f i) :=
      (hS i).isIso_g_iff.2 ((K.truncLE n).isZero_of_isStrictlyLE n i hi)
    exact Projective.of_iso (asIso ((K.shortComplexTruncLE n).g.f i)) (hP i hi)
  obtain hi | rfl | hi := lt_trichotomy i n
  · exact (hlow i hi).projective
  · -- In degree `n` the term of `T` is its object of cycles in degree `n + 1`, since `T` is
    -- acyclic and vanishes below `n`.
    have : T.IsLE i := (T.isLE_iff i).2 fun j _ ↦ hT j
    have := T.projective_cycles_of_isLE i b hP' (lt_add_one i)
    have := T.isIso_homologyπ (i - 1) i (by simp) ((hlow (i - 1) (by lia)).eq_of_src _ _)
    have := T.isIso_toCycles_of_isZero_cycles (i := i) (j := i + 1) rfl (hT (i + 1))
      ((hT i).isZero_homology.of_iso (asIso (T.homologyπ i)))
    exact Projective.of_iso (asIso (T.toCycles i (i + 1))).symm inferInstance
  · exact hP' i hi

/-- **Removing a split exact upper end**: if `K` is strictly bounded above, exact in degrees `> n`
and has projective terms in degrees `> n`, then the inclusion `K.truncLE n ⟶ K` of its canonical
truncation is a homotopy equivalence. -/
theorem homotopyEquivalences_ιTruncLE_of_projective (n b : ℤ) [K.IsStrictlyLE b] [K.IsLE n]
    (hP : ∀ i, n < i → Projective (K.X i)) :
    homotopyEquivalences C (.up ℤ) (K.ιTruncLE n) := by
  let S := K.shortComplexTruncLE n
  have hS (i : ℤ) := (shortExact_iff_degreewise_shortExact S).1
    (K.shortComplexTruncLE_shortExact n) i
  have hP₃ (i : ℤ) : Projective (S.map (eval C (.up ℤ) i)).X₃ :=
    K.projective_shortComplexTruncLE_X₃_X n b hP i
  -- The cokernel is a bounded above complex of projectives, hence K-projective.
  have : ∀ i, Projective (S.X₃.X i) := hP₃
  have := isKProjective_of_projective S.X₃ b
  exact (homotopyEquivalences_shortComplexF_iff_of_splitting S
    fun i ↦ (hS i).splittingOfProjective).2
      (IsKProjective.nonempty_homotopy_zero _ ((K.shortComplexTruncLE_shortExact n).acyclic_X₃
        inferInstance))

/-- **Removing a split exact lower end**: if `K` is exact in degrees `< n`, has projective terms in
degrees `≤ n` and projective opcycles in degree `n`, then the projection `K ⟶ K.truncGE n` onto
its canonical truncation is a homotopy equivalence. -/
theorem homotopyEquivalences_πTruncGE_of_projective (n : ℤ) [K.IsGE n]
    [Projective (K.opcycles n)] (hP : ∀ i ≤ n, Projective (K.X i)) :
    homotopyEquivalences C (.up ℤ) (K.πTruncGE n) := by
  let S := ShortComplex.mk (kernel.ι (K.πTruncGE n)) (K.πTruncGE n) (kernel.condition _)
  have hS₀ : S.ShortExact :=
    .mk' (S.exact_of_f_is_kernel (kernelIsKernel _)) inferInstance inferInstance
  have hS (i : ℤ) := (shortExact_iff_degreewise_shortExact S).1 hS₀ i
  have hπ (i : ℤ) (hi : n < i) : IsIso ((K.πTruncGE n).f i) :=
    isIso_πTruncGE_f K _ (i := (i - n).toNat) (by simp; lia)
      (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]; lia)
  -- In each degree the projection splits: it is an isomorphism above `n`, and its target is
  -- projective in degrees `≤ n`.
  have hsplit (i : ℤ) : IsSplitEpi ((K.πTruncGE n).f i) := by
    by_cases hi : n < i
    · have := hπ i hi
      infer_instance
    have : Projective ((K.truncGE n).X i) := by
      obtain hi | rfl := (not_lt.1 hi).lt_or_eq
      · exact ((K.truncGE n).isZero_of_isStrictlyGE n i hi).projective
      · exact Projective.of_iso (K.truncGEXIsoOpcycles i).symm inferInstance
    exact .mk' ⟨Projective.factorThru (𝟙 _) _, Projective.factorThru_comp _ _⟩
  let σ (i : ℤ) : (S.map (eval C (.up ℤ) i)).Splitting := .ofExactOfSection _ (hS i).exact
    (section_ ((K.πTruncGE n).f i)) (IsSplitEpi.id _) (hS i).mono_f
  -- The kernel vanishes above `n`, and below it its terms are retracts of those of `K`.
  have : S.X₁.IsStrictlyLE n := (S.X₁.isStrictlyLE_iff n).2 fun i hi ↦
    (hS i).isIso_g_iff.1 (hπ i hi)
  have (i : ℤ) : Projective (S.X₁.X i) := by
    by_cases hi : n < i
    · exact (S.X₁.isZero_of_isStrictlyLE n i hi).projective
    · have : Projective (S.map (eval C (.up ℤ) i)).X₂ := hP i (not_lt.1 hi)
      exact (Retract.mk _ _ (σ i).f_r).projective
  have := isKProjective_of_projective S.X₁ n
  rw [homotopyEquivalences_shortComplexG_iff_of_splitting S σ]
  exact IsKProjective.nonempty_homotopy_zero _ (hS₀.acyclic_X₁ inferInstance)

end CochainComplex

namespace ChainComplex

open HomologicalComplex ComplexShape

variable {C : Type*} [Category* C] [Abelian C] (K : ChainComplex C ℤ)

/-- **Removing an exact lower end of a chain complex**: if `K` vanishes below `a`, is exact in
degrees `< k` and has projective terms in degrees `< k`, then it is homotopy equivalent to a complex
which vanishes below `k` and whose terms are retracts of those of `K`. Above `k` its terms are
those of `K`, and in degree `k` it has the cycles of `K`. -/
theorem exists_homotopyEquiv_of_exactAt_lt {a : ℤ} (k : ℤ) (ha : ∀ i < a, IsZero (K.X i))
    (hK : ∀ i < k, K.ExactAt i) (hP : ∀ i < k, Projective (K.X i)) :
    ∃ L : ChainComplex C ℤ, (∀ i < k, IsZero (L.X i)) ∧
      (∀ i, Nonempty (Retract (L.X i) (K.X i))) ∧ (∀ i, k < i → Nonempty (L.X i ≅ K.X i)) ∧
        Nonempty (L.X k ≅ K.cycles k) ∧ Nonempty (HomotopyEquiv L K) := by
  -- Regrade to the cochain complex `M` with `Mʲ = K_(k-j)` and cut it above degree `0`.
  let E := regradeEquivalence C k
  let M := E.functor.obj K
  have : M.IsStrictlyLE (k - a) := (M.isStrictlyLE_iff _).2 fun i hi ↦ ha (k - i) (by lia)
  have : M.IsLE 0 := (M.isLE_iff 0).2 fun i hi ↦ by
    rw [exactAt_iff_isZero_homology]
    exact (hK (k - i) (by lia)).isZero_homology.of_iso (regradeHomologyIso k K i)
  have hMP (i : ℤ) (hi : 0 < i) : Projective (M.X i) := hP (k - i) (by lia)
  have := M.isSplitMono_iCycles_of_isLE 0 (k - a) hMP
  obtain ⟨e, -⟩ := M.homotopyEquivalences_ιTruncLE_of_projective 0 (k - a) hMP
  exact ⟨E.inverse.obj (M.truncLE 0),
    fun i hi ↦ (M.truncLE 0).isZero_of_isStrictlyLE 0 (k - i) (by lia),
    fun i ↦ (M.nonempty_retract_truncLEX 0 (k - i)).map fun r ↦
      r.trans (.ofIso ((eval C _ i).mapIso (E.unitIso.app K).symm)),
    fun i hi ↦ ⟨M.truncLEXIso 0 (k - i) ≪≫ (eval C _ i).mapIso (E.unitIso.app K).symm⟩,
    ⟨(M.truncLE 0).XIsoOfEq (sub_self k) ≪≫ M.truncLEXIsoCycles 0 ≪≫
      K.restrictionCyclesIso (embeddingUpIntDownIntSub k) 0 1 (by simp) (j' := k) (by simp)
        (k' := k - 1) (by simp) (by simp)⟩,
    ⟨(e.restriction (embeddingDownIntUpIntSub k)).trans (.ofIso (E.unitIso.app K).symm)⟩⟩

/-- **Removing an exact upper end of a chain complex**: if `K` is exact in degrees `> l`, has
projective terms in degrees `≥ l` and the cokernel `K.opcycles l` of the differential into degree
`l` is projective, then `K` is homotopy equivalent to a complex which vanishes above `l` and whose
terms are retracts of those of `K`. Below `l` its terms are those of `K`, and in degree `l` it has
the opcycles of `K`. -/
theorem exists_homotopyEquiv_of_exactAt_gt (l : ℤ) [Projective (K.opcycles l)]
    (hK : ∀ i, l < i → K.ExactAt i) (hP : ∀ i, l ≤ i → Projective (K.X i)) :
    ∃ L : ChainComplex C ℤ, (∀ i, l < i → IsZero (L.X i)) ∧
      (∀ i, Nonempty (Retract (L.X i) (K.X i))) ∧ (∀ i < l, Nonempty (L.X i ≅ K.X i)) ∧
        Nonempty (L.X l ≅ K.opcycles l) ∧ Nonempty (HomotopyEquiv L K) := by
  -- Regrade to the cochain complex `M` with `Mʲ = K_(l-j)` and cut it below degree `0`.
  let E := regradeEquivalence C l
  let M := E.functor.obj K
  have : M.IsGE 0 := (M.isGE_iff 0).2 fun i hi ↦ by
    rw [exactAt_iff_isZero_homology]
    exact (hK (l - i) (by lia)).isZero_homology.of_iso (regradeHomologyIso l K i)
  let eQ : M.opcycles 0 ≅ K.opcycles l := K.restrictionOpcyclesIso
    (embeddingUpIntDownIntSub l) (-1) 0 (by simp) (i' := l + 1) (by simp) (j' := l) (by simp)
    (by simp)
  have : Projective (M.opcycles 0) := Projective.of_iso eQ.symm inferInstance
  have hMP (i : ℤ) (hi : i ≤ 0) : Projective (M.X i) := hP (l - i) (by lia)
  obtain ⟨e, -⟩ := M.homotopyEquivalences_πTruncGE_of_projective 0 hMP
  have : IsSplitEpi (M.pOpcycles 0) :=
    .mk' ⟨Projective.factorThru (𝟙 _) _, Projective.factorThru_comp _ _⟩
  exact ⟨E.inverse.obj (M.truncGE 0),
    fun i hi ↦ (M.truncGE 0).isZero_of_isStrictlyGE 0 (l - i) (by lia),
    fun i ↦ (M.nonempty_retract_truncGEX 0 (l - i)).map fun r ↦
      r.trans (.ofIso ((eval C _ i).mapIso (E.unitIso.app K).symm)),
    fun i hi ↦ ⟨M.truncGEXIso 0 (l - i) ≪≫ (eval C _ i).mapIso (E.unitIso.app K).symm⟩,
    ⟨(M.truncGE 0).XIsoOfEq (sub_self l) ≪≫ M.truncGEXIsoOpcycles 0 ≪≫ eQ⟩,
    ⟨(e.restriction (embeddingDownIntUpIntSub l)).symm.trans (.ofIso (E.unitIso.app K).symm)⟩⟩

/-! ### Terms in a class closed under cancellation -/

section Cancellation

variable (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderCancellation]

/-- **Cycles above an exact lower end.** Let `K` vanish below `a`, be exact in degrees `< k` and
have projective terms in degrees `< k`. If its terms in degrees `≤ k` belong to a class `P` closed
under isomorphisms and cancellation, then so do its cycles in degree `k`. -/
theorem prop_cycles_of_exactAt_lt {a : ℤ} (k : ℤ) (ha : ∀ i < a, IsZero (K.X i))
    (hK : ∀ i < k, K.ExactAt i) (hproj : ∀ i < k, Projective (K.X i)) (hP : ∀ i ≤ k, P (K.X i)) :
    P (K.cycles k) := by
  -- Ascending induction on `j ≤ k`, starting from `min (a - 1) k`, below which `K` vanishes.
  suffices ∀ j, min (a - 1) k ≤ j → j ≤ k →
      P (K.cycles j) ∧ (j < k → Projective (K.cycles j)) from (this k (min_le_right _ _) le_rfl).1
  intro j hj
  induction j, hj using Int.leInduction with
  | base =>
    intro _
    have h₀ := ha (min (a - 1) k) (by lia)
    have h := h₀.of_mono (K.iCycles _)
    exact ⟨P.prop_of_iso (h₀.iso h) (hP _ (min_le_right _ _)), fun _ ↦ h.projective⟩
  | succ j _ ih =>
    intro hjk
    obtain ⟨hPj, hj⟩ := ih (by lia)
    have := hj (by lia)
    -- The sequence `0 ⟶ Zⱼ₊₁ ⟶ Kⱼ₊₁ ⟶ Zⱼ ⟶ 0` is exact, and it splits since `Zⱼ` is projective.
    let σ := (K.shortExact_mk_iCycles_toCycles (j + 1) j (by simp)
      (hK j (by lia))).splittingOfProjective
    refine ⟨P.prop_X₁_of_splitting σ (hP _ hjk) hPj, fun hj' ↦ ?_⟩
    have := hproj (j + 1) hj'
    exact (Retract.mk _ _ σ.f_r).projective

/-- If `K` is exact in degrees `> l`, has projective terms in degrees `≥ l` and projective opcycles
in degree `l`, then its opcycles in all degrees `≥ l` are projective. -/
theorem projective_opcycles_of_exactAt_gt (l : ℤ) [Projective (K.opcycles l)]
    (hK : ∀ i, l < i → K.ExactAt i) (hproj : ∀ i, l ≤ i → Projective (K.X i)) {j : ℤ}
    (hj : l ≤ j) : Projective (K.opcycles j) := by
  induction j, hj using Int.leInduction with
  | base => infer_instance
  | succ j hj ih =>
    -- The sequence `0 ⟶ Qⱼ₊₁ ⟶ Kⱼ ⟶ Qⱼ ⟶ 0` is exact, and it splits since `Qⱼ` is projective.
    let σ := (K.shortExact_mk_fromOpcycles_pOpcycles (j + 1) j (by simp)
      (hK _ (by lia))).splittingOfProjective
    have := hproj j hj
    exact (Retract.mk _ _ σ.f_r).projective

/-- **Opcycles below an exact upper end.** Let `K` vanish above `b`, be exact in degrees `> l` and
have projective terms in degrees `≥ l` and projective opcycles in degree `l`. If its terms in
degrees `≥ l` belong to a class `P` closed under isomorphisms and cancellation, then so do its
opcycles in degree `l`. -/
theorem prop_opcycles_of_exactAt_gt {b : ℤ} (l : ℤ) (hb : ∀ i, b < i → IsZero (K.X i))
    [Projective (K.opcycles l)] (hK : ∀ i, l < i → K.ExactAt i)
    (hproj : ∀ i, l ≤ i → Projective (K.X i)) (hP : ∀ i, l ≤ i → P (K.X i)) :
    P (K.opcycles l) := by
  -- Descending induction on `j ≥ l`, starting from `max (b + 1) l`, above which `K` vanishes.
  suffices ∀ j ≤ max (b + 1) l, l ≤ j → P (K.opcycles j) from this l (le_max_right _ _) le_rfl
  intro j hj
  induction j, hj using Int.leInductionDown with
  | base =>
    intro _
    have h₀ := hb (max (b + 1) l) (by lia)
    exact P.prop_of_iso (h₀.iso (h₀.of_epi (K.pOpcycles _))) (hP _ (le_max_right _ _))
  | pred j _ ih =>
    intro hl
    have := K.projective_opcycles_of_exactAt_gt l hK hproj hl
    -- The sequence `0 ⟶ Qⱼ ⟶ Kⱼ₋₁ ⟶ Qⱼ₋₁ ⟶ 0` is exact, and it splits since `Qⱼ₋₁` is projective.
    exact P.prop_X₃_of_splitting (K.shortExact_mk_fromOpcycles_pOpcycles j (j - 1) (by simp)
      (hK j (by lia))).splittingOfProjective (ih (by lia)) (hP _ hl)

/-- **Removing an exact lower end within a class.** If `K` vanishes below `a`, is exact in degrees
`< k`, has projective terms in degrees `< k` and has all its terms in a class `P` closed under
isomorphisms and cancellation, then it is homotopy equivalent to a complex with terms in `P` which
vanishes below `k` and whose terms are retracts of those of `K`. -/
theorem exists_homotopyEquiv_prop_of_exactAt_lt {a : ℤ} (k : ℤ) (ha : ∀ i < a, IsZero (K.X i))
    (hK : ∀ i < k, K.ExactAt i) (hproj : ∀ i < k, Projective (K.X i)) (hP : ∀ i, P (K.X i)) :
    ∃ L : ChainComplex C ℤ, (∀ i < k, IsZero (L.X i)) ∧
      (∀ i, Nonempty (Retract (L.X i) (K.X i))) ∧ (∀ i, P (L.X i)) ∧
        Nonempty (HomotopyEquiv L K) := by
  obtain ⟨L, hL, hLK, hLK', ⟨eZ⟩, e⟩ := K.exists_homotopyEquiv_of_exactAt_lt k ha hK hproj
  refine ⟨L, hL, hLK, fun i ↦ ?_, e⟩
  obtain hi | rfl | hi := lt_trichotomy i k
  · -- `P` holds for the zero object `K.X (min i (a - 1))`.
    exact P.prop_of_iso ((ha (min i (a - 1)) (by lia)).iso (hL i hi)) (hP _)
  · exact P.prop_of_iso eZ.symm (K.prop_cycles_of_exactAt_lt P i ha hK hproj fun j _ ↦ hP j)
  · exact P.prop_of_iso (hLK' i hi).some.symm (hP i)

/-- **Removing an exact upper end within a class.** If `K` vanishes above `b`, is exact in degrees
`> l`, has projective terms in degrees `≥ l` and projective opcycles in degree `l`, and has all its
terms in a class `P` closed under isomorphisms and cancellation, then it is homotopy equivalent to a
complex with terms in `P` which vanishes above `l` and whose terms are retracts of those of `K`. -/
theorem exists_homotopyEquiv_prop_of_exactAt_gt {b : ℤ} (l : ℤ) (hb : ∀ i, b < i → IsZero (K.X i))
    [Projective (K.opcycles l)] (hK : ∀ i, l < i → K.ExactAt i)
    (hproj : ∀ i, l ≤ i → Projective (K.X i)) (hP : ∀ i, P (K.X i)) :
    ∃ L : ChainComplex C ℤ, (∀ i, l < i → IsZero (L.X i)) ∧
      (∀ i, Nonempty (Retract (L.X i) (K.X i))) ∧ (∀ i, P (L.X i)) ∧
        Nonempty (HomotopyEquiv L K) := by
  obtain ⟨L, hL, hLK, hLK', ⟨eQ⟩, e⟩ := K.exists_homotopyEquiv_of_exactAt_gt l hK hproj
  refine ⟨L, hL, hLK, fun i ↦ ?_, e⟩
  obtain hi | rfl | hi := lt_trichotomy i l
  · exact P.prop_of_iso (hLK' i hi).some.symm (hP i)
  · exact P.prop_of_iso eQ.symm (K.prop_opcycles_of_exactAt_gt P i hb hK hproj fun j _ ↦ hP j)
  · -- `P` holds for the zero object `K.X (max i (b + 1))`.
    exact P.prop_of_iso ((hb (max i (b + 1)) (by lia)).iso (hL i hi)) (hP _)

/-- **Models within a class vanishing below `k`.** Let `K` be a bounded complex with
projective terms in degrees `< k`, all of whose terms belong to a class `P` closed under
isomorphisms and cancellation. Then `K` is exact in degrees `< k` if and only if it is homotopy
equivalent to a complex with terms in `P` which vanishes in degrees `< k` and above the upper bound
`b` of `K`. -/
theorem exists_homotopyEquiv_prop_iff_exactAt_lt {a b : ℤ} (ha : ∀ i < a, IsZero (K.X i))
    (hb : ∀ i, b < i → IsZero (K.X i)) (k : ℤ) (hproj : ∀ i < k, Projective (K.X i))
    (hP : ∀ i, P (K.X i)) :
    (∃ L : ChainComplex C ℤ, (∀ i, i < k ∨ b < i → IsZero (L.X i)) ∧ (∀ i, P (L.X i)) ∧
      Nonempty (HomotopyEquiv L K)) ↔ ∀ i < k, K.ExactAt i := by
  refine ⟨fun ⟨L, hL, _, ⟨e⟩⟩ i hi ↦ (exactAt_iff_of_quasiIsoAt e.hom i).1
    (.of_isZero (hL i (.inl hi))), fun hk ↦ ?_⟩
  obtain ⟨L, hL, hLK, hLP, e⟩ := K.exists_homotopyEquiv_prop_of_exactAt_lt P k ha hk hproj hP
  exact ⟨L, fun i hi ↦ hi.elim (hL i) fun hi ↦ (hb i hi).of_mono (hLK i).some.i, hLP, e⟩

/-- **Removing both exact ends within a class.** Let `K` be a bounded complex which is
exact in degrees `< k` and in degrees `> l`, has projective terms in degrees `< k` and in degrees
`≥ l`, and has projective opcycles in degree `l`. If its terms belong to a class `P` closed under
isomorphisms and cancellation, then `K` is homotopy equivalent to a complex with terms in `P` which
vanishes in degrees `< k` and in degrees `> l`. -/
theorem exists_homotopyEquiv_prop_of_exactAt {a b : ℤ} (k l : ℤ) (ha : ∀ i < a, IsZero (K.X i))
    (hb : ∀ i, b < i → IsZero (K.X i)) (hk : ∀ i < k, K.ExactAt i) [Projective (K.opcycles l)]
    (hl : ∀ i, l < i → K.ExactAt i) (hproj : ∀ i, i < k ∨ l ≤ i → Projective (K.X i))
    (hP : ∀ i, P (K.X i)) :
    ∃ L : ChainComplex C ℤ, (∀ i, i < k ∨ l < i → IsZero (L.X i)) ∧ (∀ i, P (L.X i)) ∧
      Nonempty (HomotopyEquiv L K) := by
  -- Cut off the upper end, then the lower end, below which the terms are still projective.
  obtain ⟨M, hM, hMK, hMP, ⟨eM⟩⟩ := K.exists_homotopyEquiv_prop_of_exactAt_gt P l hb hl
    (fun i hi ↦ hproj i (.inr hi)) hP
  obtain ⟨L, hL, hLM, hLP, ⟨eL⟩⟩ := M.exists_homotopyEquiv_prop_of_exactAt_lt P k
    (fun i hi ↦ (ha i hi).of_mono (hMK i).some.i)
    (fun i hi ↦ (exactAt_iff_of_quasiIsoAt eM.hom i).2 (hk i hi))
    (fun i hi ↦ have := hproj i (.inl hi); (hMK i).some.projective) hMP
  exact ⟨L, fun i hi ↦ hi.elim (hL i) fun hi ↦ (hM i hi).of_mono (hLM i).some.i, hLP,
    ⟨eL.trans eM⟩⟩

end Cancellation

end ChainComplex
