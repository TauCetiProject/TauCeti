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
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import TauCeti.Algebra.Homology.Contractible
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Embedding.Regrade
import TauCeti.Algebra.Homology.Embedding.Restriction.Homotopy
import TauCeti.Algebra.Homology.Embedding.TruncLE
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.Algebra.Homology.Split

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

**Splitting off a truncation.** Exactness is only needed for the homotopy equivalence. If the
projection of `Kⁿ` onto the opcycles in degree `n` splits, then so does the chain map
`K ⟶ K.truncGE n` (`CochainComplex.isSplitEpi_πTruncGE`), so `K` is the biproduct of `K.truncGE n`
and a complex which vanishes above `n` and is exact in degree `n`
(`CochainComplex.exists_iso_biprod_truncGE`).

Regraded as chain complexes, these results remove an exact lower or upper end of a chain complex
up to homotopy equivalence (`ChainComplex.exists_homotopyEquiv_of_exactAt_lt` and
`ChainComplex.exists_homotopyEquiv_of_exactAt_gt`). The new complex keeps the terms on the other
side of the cut, has the cycles, respectively the opcycles, in the degree of the cut, and all of its
terms are retracts of those of `K`. For complexes of modules this preserves finite generation and
projectivity of the terms. Similarly, a chain complex with projective terms and opcycles in two
degrees is homotopy equivalent to the biproduct of a part below, a part between and a part above
these degrees (`ChainComplex.exists_homotopyEquiv_biprod_biprod`).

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
* `CochainComplex.isSplitEpi_πTruncGE` and `CochainComplex.exists_iso_biprod_truncGE`: the
  canonical truncation splits off if the opcycles do.
* `ChainComplex.exists_homotopyEquiv_of_exactAt_lt` and
  `ChainComplex.exists_homotopyEquiv_of_exactAt_gt`: the chain complex versions.
* `ChainComplex.exists_iso_biprod_of_isSplitEpi_pOpcycles` and
  `ChainComplex.exists_homotopyEquiv_biprod_biprod`: splitting a chain complex at one degree, and at
  two degrees.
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

/-- If the projection of `Kⁿ` onto the opcycles in degree `n` splits, then so does the projection
`K ⟶ K.truncGE n` onto the canonical truncation, as a morphism of complexes. -/
theorem isSplitEpi_πTruncGE (n : ℤ) [IsSplitEpi (K.pOpcycles n)] :
    IsSplitEpi (K.πTruncGE n) := by
  have hπ (i : ℤ) (hi : n < i) : IsIso ((K.πTruncGE n).f i) :=
    isIso_πTruncGE_f K _ (i := (i - n).toNat) (by simp; lia)
      (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]; lia)
  have hs (i : ℤ) : IsSplitEpi ((K.πTruncGE n).f i) := by
    obtain hi | rfl | hi := lt_trichotomy i n
    · exact .mk' ⟨0, ((K.truncGE n).isZero_of_isStrictlyGE n i hi).eq_of_src _ _⟩
    · -- In degree `i` the projection is the projection onto the opcycles, up to isomorphism.
      have hi : (ComplexShape.embeddingUpIntGE i).f 0 = i := by simp
      dsimp only [CochainComplex.πTruncGE, HomologicalComplex.πTruncGE]
      rw [ComplexShape.Embedding.liftExtend_f _ _ _ hi,
        K.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv _ hi
          (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff])]
      infer_instance
    · have := hπ i hi
      infer_instance
  -- The sections in the single degrees commute with the differentials, since the projection is an
  -- isomorphism above `n` and its target vanishes below `n`.
  refine .mk' ⟨{ f i := section_ ((K.πTruncGE n).f i), comm' := fun i j hij ↦ ?_ }, ?_⟩
  · obtain rfl : i + 1 = j := hij
    obtain hi | hi := lt_or_ge i n
    · exact ((K.truncGE n).isZero_of_isStrictlyGE n i hi).eq_of_src _ _
    · have := hπ (i + 1) (by lia)
      rw [← cancel_mono ((K.πTruncGE n).f (i + 1)), Category.assoc, Category.assoc,
        IsSplitEpi.id, ← Hom.comm, IsSplitEpi.id_assoc, Category.comp_id]
  · ext i : 1
    exact IsSplitEpi.id _

/-- If the projection of `Kⁿ` onto the opcycles in degree `n` splits, then `K` is the biproduct of a
complex `L` which vanishes above `n` and is exact in degree `n`, and of its canonical truncation
`K.truncGE n`, with the projection `K ⟶ K.truncGE n` as second projection. -/
theorem exists_iso_biprod_truncGE (n : ℤ) [IsSplitEpi (K.pOpcycles n)] :
    ∃ L : CochainComplex C ℤ, L.IsStrictlyLE n ∧ L.ExactAt n ∧
      ∃ e : K ≅ L ⊞ K.truncGE n, e.hom ≫ biprod.snd = K.πTruncGE n := by
  have := K.isSplitEpi_πTruncGE n
  let S := ShortComplex.mk (kernel.ι (K.πTruncGE n)) (K.πTruncGE n) (kernel.condition _)
  have hS : S.ShortExact :=
    .mk' (S.exact_of_f_is_kernel (kernelIsKernel _)) inferInstance inferInstance
  let σ : S.Splitting := .ofExactOfSection _ hS.exact (section_ (K.πTruncGE n))
    (IsSplitEpi.id _) hS.mono_f
  refine ⟨S.X₁, (S.X₁.isStrictlyLE_iff n).2 fun i hi ↦ ?_, ?_, σ.isoBinaryBiproduct,
    by simp [ShortComplex.Splitting.isoBinaryBiproduct, S]⟩
  · exact ((shortExact_iff_degreewise_shortExact S).1 hS i).isIso_g_iff.1
      (isIso_πTruncGE_f K _ (i := (i - n).toNat) (by simp; lia)
        (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]; lia))
  · -- The projection is an isomorphism on homology in degree `n`, so the split monomorphism
    -- `S.f` is zero there.
    have : IsIso (homologyMap S.g n) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 (K.quasiIsoAt_πTruncGE n n le_rfl)
    have h : homologyMap S.f n = 0 := by
      rw [← cancel_mono (homologyMap S.g n), ← homologyMap_comp, S.zero, homologyMap_zero,
        zero_comp]
    rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero, ← homologyMap_id, ← σ.f_r,
      homologyMap_comp, h, zero_comp]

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
  have : IsSplitEpi (K.pOpcycles n) :=
    .mk' ⟨Projective.factorThru (𝟙 _) _, Projective.factorThru_comp _ _⟩
  obtain ⟨L, hL, hLn, e, he⟩ := K.exists_iso_biprod_truncGE n
  -- The complement `L` is an acyclic complex of projectives which vanishes above `n`, so it is
  -- contractible.
  have (i : ℤ) : Projective (L.X i) := by
    by_cases hi : n < i
    · exact (L.isZero_of_isStrictlyLE n i hi).projective
    · have := hP i (not_lt.1 hi)
      exact (Retract.mk ((biprod.inl ≫ e.inv).f i) ((e.hom ≫ biprod.fst).f i)
        (by simp [← comp_f])).projective
  have := isKProjective_of_projective L n
  have hL₀ : L.Acyclic := fun i ↦ by
    obtain hi | rfl | hi := lt_trichotomy i n
    · exact ((exactAt_biprod_iff L (K.truncGE n) i).1
        ((K.exactAt_of_isGE n i hi).of_iso e)).1
    · exact hLn
    · exact .of_isZero (L.isZero_of_isStrictlyLE n i hi)
  obtain ⟨h⟩ := IsKProjective.nonempty_homotopy_zero (𝟙 L) hL₀
  exact ⟨(HomotopyEquiv.ofIso (e ≪≫ biprod.braiding _ _)).trans h.biprodInl.symm, by
    simp [HomotopyEquiv.ofIso, he]⟩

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
    ⟨(e.restriction (embeddingDownUpSub ℤ k)).trans (.ofIso (E.unitIso.app K).symm)⟩⟩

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
    ⟨(e.restriction (embeddingDownUpSub ℤ l)).symm.trans (.ofIso (E.unitIso.app K).symm)⟩⟩

/-- **Splitting a chain complex at a degree.** If the projection of `K_l` onto the opcycles in
degree `l` splits, then `K` is the biproduct of a complex `A` which vanishes above `l` and a complex
`B` which vanishes below `l` and is exact in degree `l`. -/
theorem exists_iso_biprod_of_isSplitEpi_pOpcycles (l : ℤ) [IsSplitEpi (K.pOpcycles l)] :
    ∃ A B : ChainComplex C ℤ, (∀ i, l < i → IsZero (A.X i)) ∧ (∀ i < l, IsZero (B.X i)) ∧
      B.ExactAt l ∧ Nonempty (K ≅ A ⊞ B) := by
  let E := regradeEquivalence C l
  -- This is `E.functor.obj K`, by definition.
  let M : CochainComplex C ℤ := K.restriction (embeddingUpIntDownIntSub l)
  have hp : IsSplitEpi (M.pOpcycles 0) := by
    have h := K.pOpcycles_restrictionOpcyclesIso_hom (embeddingUpIntDownIntSub l) (-1) 0 (by simp)
      (i' := l + 1) (by simp) (j' := l) (by simp) (by simp)
    rw [← Iso.eq_comp_inv, Category.assoc] at h
    rw [h]
    infer_instance
  obtain ⟨L, hL, hL₀, e, -⟩ := M.exists_iso_biprod_truncGE 0
  have : E.inverse.Additive := by
    rw [regradeEquivalence_inverse]
    infer_instance
  have := preservesBinaryBiproducts_of_preservesBiproducts E.inverse
  refine ⟨E.inverse.obj (M.truncGE 0), E.inverse.obj L,
    fun i hi ↦ (M.truncGE 0).isZero_of_isStrictlyGE 0 (l - i) (by lia),
    fun i hi ↦ L.isZero_of_isStrictlyLE 0 (l - i) (by lia), ?_,
    ⟨E.unitIso.app K ≪≫ E.inverse.mapIso (e ≪≫ biprod.braiding _ _) ≪≫ E.inverse.mapBiprod _ _⟩⟩
  rw [exactAt_iff_isZero_homology] at hL₀ ⊢
  exact hL₀.of_iso (L.restrictionHomologyIso (embeddingDownUpSub ℤ l) (l + 1) l (l - 1)
    (by simp) (by simp) (i' := -1) (by simp) (j' := 0) (by simp) (k' := 1) (by simp) (by simp)
    (by simp))

/-- **Splitting a chain complex at two degrees.** Suppose that the terms and the opcycles of `K` in
the degrees `l` and `l'` are projective. Then `K` is homotopy equivalent to a biproduct of three
complexes `A`, `B` and `H`, where `A` is concentrated in degrees `≤ l`, `H` in the degrees `i` with
`l < i ≤ l'`, and `B` in degrees `> l'`. The terms of `A`, `B` and `H` are retracts of those of
`K`. -/
theorem exists_homotopyEquiv_biprod_biprod (l l' : ℤ) [Projective (K.opcycles l)]
    [Projective (K.opcycles l')] [Projective (K.X l)] [Projective (K.X l')] :
    ∃ A B H : ChainComplex C ℤ, (∀ i, l < i → IsZero (A.X i)) ∧ (∀ i ≤ l', IsZero (B.X i)) ∧
      (∀ i, i ≤ l ∨ l' < i → IsZero (H.X i)) ∧ (∀ i, Nonempty (Retract (A.X i) (K.X i))) ∧
      (∀ i, Nonempty (Retract (B.X i) (K.X i))) ∧ (∀ i, Nonempty (Retract (H.X i) (K.X i))) ∧
        Nonempty (HomotopyEquiv K ((A ⊞ B) ⊞ H)) := by
  -- A complex which vanishes below `j` and is exact and projective in degree `j` is homotopy
  -- equivalent to one which also vanishes in degree `j`.
  have cut (L : ChainComplex C ℤ) (j : ℤ) (h₀ : ∀ i < j, IsZero (L.X i)) (hj : L.ExactAt j)
      (hLj : Projective (L.X j)) : ∃ L' : ChainComplex C ℤ, (∀ i ≤ j, IsZero (L'.X i)) ∧
        (∀ i, Nonempty (Retract (L'.X i) (L.X i))) ∧ Nonempty (HomotopyEquiv L L') := by
    obtain ⟨L', h, h', -, -, ⟨e⟩⟩ := L.exists_homotopyEquiv_of_exactAt_lt (j + 1) h₀
      (fun i hi ↦ (Int.lt_add_one_iff.1 hi).lt_or_eq.elim (fun h ↦ .of_isZero (h₀ i h)) (· ▸ hj))
      (fun i hi ↦ (Int.lt_add_one_iff.1 hi).lt_or_eq.elim (fun h ↦ (h₀ i h).projective) (· ▸ hLj))
    exact ⟨L', fun i hi ↦ h i (Int.lt_add_one_iff.2 hi), h', ⟨e.symm⟩⟩
  have hs {L : ChainComplex C ℤ} {j : ℤ} (h : Projective (L.opcycles j)) :
      IsSplitEpi (L.pOpcycles j) :=
    .mk' ⟨Projective.factorThru (𝟙 _) _, Projective.factorThru_comp _ _⟩
  have hr {X Y : C} (r : Retract X Y) (h : Projective Y) : Projective X := r.projective
  have := hs ‹Projective (K.opcycles l)›
  obtain ⟨A, K₁, hA, hK₁, hK₁l, ⟨e⟩⟩ := K.exists_iso_biprod_of_isSplitEpi_pOpcycles l
  let rA : Retract A K := ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  let rK₁ : Retract K₁ K := ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩
  have := hs (hr (rK₁.map (opcyclesFunctor C _ l')) ‹_›)
  obtain ⟨H₁, B₁, hH₁, hB₁, hB₁l, ⟨e₁⟩⟩ := K₁.exists_iso_biprod_of_isSplitEpi_pOpcycles l'
  let rH₁ : Retract H₁ K₁ := ⟨biprod.inl ≫ e₁.inv, e₁.hom ≫ biprod.fst, by simp⟩
  let rB₁ : Retract B₁ K₁ := ⟨biprod.inr ≫ e₁.inv, e₁.hom ≫ biprod.snd, by simp⟩
  obtain ⟨H, hH, hH', ⟨eH⟩⟩ := cut H₁ l (fun i hi ↦ (hK₁ i hi).of_mono (rH₁.map (eval C _ i)).i)
    ((exactAt_biprod_iff H₁ B₁ l).1 (hK₁l.of_iso e₁)).1
    (hr ((rH₁.trans rK₁).map (eval C _ l)) ‹_›)
  obtain ⟨B, hB, hB', ⟨eB⟩⟩ := cut B₁ l' hB₁ hB₁l (hr ((rB₁.trans rK₁).map (eval C _ l')) ‹_›)
  refine ⟨A, B, H, hA, hB, fun i hi ↦ hi.elim (hH i) fun h ↦ (hH₁ i h).of_mono (hH' i).some.i,
    fun i ↦ ⟨rA.map (eval C _ i)⟩,
    fun i ↦ (hB' i).map fun r ↦ r.trans ((rB₁.trans rK₁).map (eval C _ i)),
    fun i ↦ (hH' i).map fun r ↦ r.trans ((rH₁.trans rK₁).map (eval C _ i)), ⟨?_⟩⟩
  exact (HomotopyEquiv.ofIso (e ≪≫ biprod.mapIso (.refl A) (e₁ ≪≫ biprod.braiding _ _) ≪≫
    (biprod.associator A B₁ H₁).symm)).trans (((HomotopyEquiv.refl A).biprodMap eB).biprodMap eH)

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
