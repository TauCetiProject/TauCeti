/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Embedding.Regrade
import TauCeti.Algebra.Homology.Embedding.Restriction.Homotopy
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Projective.Cycles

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
`ChainComplex.exists_homotopyEquiv_of_exactAt_gt`), keeping the other terms up to retracts. For
complexes of modules this preserves finite generation and projectivity of the terms. The splitting
of the cycles, the description of the truncated terms as retracts and the regrading argument are
adapted from [TauCetiProject/TauCeti#44576](https://github.com/TauCetiProject/TauCeti/pull/44576).

## Main results

* `HomologicalComplex.isIso_πTruncGE_f`, `HomologicalComplex.isIso_ιTruncLE_f`: away from the
  boundary, the comparison maps of the canonical truncations are isomorphisms in each degree.
* `CochainComplex.projective_cycles_of_isLE`: the cycles of a bounded above complex exact and
  projective above `n` are projective above `n`.
* `CochainComplex.homotopyEquivalences_ιTruncLE_of_projective` and
  `CochainComplex.homotopyEquivalences_πTruncGE_of_projective`: the truncation maps are homotopy
  equivalences when the removed end is split exact.
* `ChainComplex.exists_homotopyEquiv_of_exactAt_lt` and
  `ChainComplex.exists_homotopyEquiv_of_exactAt_gt`: the chain complex versions.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of rings*,
  arXiv:2009.07225v4, proof of Lemma 1.1.6.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c') (e : c.Embedding c') [∀ i', K.HasHomology i']

/-- Away from the boundary of `e`, the projection `K ⟶ K.truncGE e` onto the canonical truncation
is an isomorphism in each degree. -/
lemma isIso_πTruncGE_f [e.IsTruncGE] {i : ι} {i' : ι'} (hi' : e.f i = i')
    (hi : ¬ e.BoundaryGE i) : IsIso ((K.πTruncGE e).f i') := by
  rw [πTruncGE, e.isIso_liftExtend_f_iff _ _ hi']
  exact K.isIso_restrictionToTruncGE' e i hi

/-- Away from the boundary of `e`, the inclusion `K.truncLE e ⟶ K` of the canonical truncation is
an isomorphism in each degree. -/
lemma isIso_ιTruncLE_f [e.IsTruncLE] {i : ι} {i' : ι'} (hi' : e.f i = i')
    (hi : ¬ e.BoundaryLE i) : IsIso ((K.ιTruncLE e).f i') := by
  -- The inclusion is defined as the opposite of the projection for the opposite complex.
  have := K.op.isIso_πTruncGE_f e.op hi' (by simpa using hi)
  exact inferInstanceAs (IsIso ((K.op.πTruncGE e.op).f i').unop)

end HomologicalComplex

namespace CochainComplex

open HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)

/-- **Projective cycles above an exact end**: if `K` is strictly bounded above, exact in degrees
`> n` and has projective terms in degrees `> n`, then its cycles in degrees `> n` are
projective. -/
theorem projective_cycles_of_isLE (n b : ℤ) [K.IsStrictlyLE b] [K.IsLE n]
    (hP : ∀ i, n < i → Projective (K.X i)) {i : ℤ} (hi : n < i) : Projective (K.cycles i) := by
  -- Descending induction along the sequences `0 ⟶ Zʲ ⟶ Kʲ ⟶ Zʲ⁺¹ ⟶ 0`, starting above `b`,
  -- where the cycles vanish and so have every projective dimension.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, i + k = max i (b + 1) := ⟨(max i (b + 1) - i).toNat, by lia⟩
  have hZ : IsZero (K.cycles (i + k)) :=
    (K.isZero_of_isStrictlyLE b (i + k) (by lia)).of_mono (K.iCycles _)
  have := hZ.hasProjectiveDimensionLT_zero
  rw [projective_iff_hasProjectiveDimensionLT_one]
  exact hasProjectiveDimensionLT_cycles_of_add i k (fun l _ ↦ hP _ (by lia))
    (fun l _ ↦ K.exactAt_of_isLE n _ (by lia)) 0 (hasProjectiveDimensionLT_of_ge _ 0 _ (by lia))

/-- If `K` is strictly bounded above, exact in degrees `> n` and has projective terms in degrees
`> n`, then the cycles in degree `n` split off `Kⁿ`. -/
theorem isSplitMono_iCycles_of_isLE (n b : ℤ) [K.IsStrictlyLE b] [K.IsLE n]
    (hP : ∀ i, n < i → Projective (K.X i)) : IsSplitMono (K.iCycles n) :=
  -- The sequence `0 ⟶ Zⁿ ⟶ Kⁿ ⟶ Zⁿ⁺¹ ⟶ 0` splits since `Zⁿ⁺¹` is projective.
  have := K.projective_cycles_of_isLE n b hP (lt_add_one n)
  (K.shortExact_mk_iCycles_toCycles n (n + 1) rfl
    (K.exactAt_of_isLE n (n + 1))).splittingOfProjective.isSplitMono_f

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

/-- The cokernel of the inclusion `K.truncLE n ⟶ K` is a quotient of `K`, so it vanishes where `K`
does. -/
private lemma isStrictlyLE_shortComplexTruncLE_X₃ (n b : ℤ) [K.IsStrictlyLE b] :
    (K.shortComplexTruncLE n).X₃.IsStrictlyLE b :=
  ((K.shortComplexTruncLE n).X₃.isStrictlyLE_iff b).2 fun i hi ↦
    have := ((shortExact_iff_degreewise_shortExact _).1
      (K.shortComplexTruncLE_shortExact n) i).epi_g
    (K.isZero_of_isStrictlyLE b i hi).of_epi ((K.shortComplexTruncLE n).g.f i)

/-- The cokernel of the inclusion `K.truncLE n ⟶ K` has projective terms when `K` is strictly
bounded above, exact in degrees `> n` and projective in degrees `> n`. -/
private lemma projective_shortComplexTruncLE_X₃_X (n b : ℤ) [K.IsStrictlyLE b] [K.IsLE n]
    (hP : ∀ i, n < i → Projective (K.X i)) (i : ℤ) :
    Projective ((K.shortComplexTruncLE n).X₃.X i) := by
  let T := (K.shortComplexTruncLE n).X₃
  have hS (i : ℤ) := (shortExact_iff_degreewise_shortExact _).1
    (K.shortComplexTruncLE_shortExact n) i
  have : QuasiIso (K.shortComplexTruncLE n).f := inferInstanceAs (QuasiIso (K.ιTruncLE n))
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
    have := K.isStrictlyLE_shortComplexTruncLE_X₃ i b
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
  have := K.isStrictlyLE_shortComplexTruncLE_X₃ n b
  have : ∀ i, Projective (S.X₃.X i) := hP₃
  have := isKProjective_of_projective S.X₃ b
  have : QuasiIso S.f := inferInstanceAs (QuasiIso (K.ιTruncLE n))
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
which vanishes below `k` and whose terms are retracts of those of `K`. -/
theorem exists_homotopyEquiv_of_exactAt_lt {a : ℤ} (k : ℤ) (ha : ∀ i < a, IsZero (K.X i))
    (hK : ∀ i < k, K.ExactAt i) (hP : ∀ i < k, Projective (K.X i)) :
    ∃ L : ChainComplex C ℤ, (∀ i < k, IsZero (L.X i)) ∧
      (∀ i, Nonempty (Retract (L.X i) (K.X i))) ∧ Nonempty (HomotopyEquiv L K) := by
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
    ⟨(e.restriction (embeddingDownIntUpIntSub k)).trans (.ofIso (E.unitIso.app K).symm)⟩⟩

/-- **Removing an exact upper end of a chain complex**: if `K` is exact in degrees `> l`, has
projective terms in degrees `≥ l` and the cokernel `K.opcycles l` of the differential into degree
`l` is projective, then `K` is homotopy equivalent to a complex which vanishes above `l` and whose
terms are retracts of those of `K`. -/
theorem exists_homotopyEquiv_of_exactAt_gt (l : ℤ) [Projective (K.opcycles l)]
    (hK : ∀ i, l < i → K.ExactAt i) (hP : ∀ i, l ≤ i → Projective (K.X i)) :
    ∃ L : ChainComplex C ℤ, (∀ i, l < i → IsZero (L.X i)) ∧
      (∀ i, Nonempty (Retract (L.X i) (K.X i))) ∧ Nonempty (HomotopyEquiv L K) := by
  -- Regrade to the cochain complex `M` with `Mʲ = K_(l-j)` and cut it below degree `0`.
  let E := regradeEquivalence C l
  let M := E.functor.obj K
  have : M.IsGE 0 := (M.isGE_iff 0).2 fun i hi ↦ by
    rw [exactAt_iff_isZero_homology]
    exact (hK (l - i) (by lia)).isZero_homology.of_iso (regradeHomologyIso l K i)
  have : Projective (M.opcycles 0) := Projective.of_iso
    (K.restrictionOpcyclesIso (embeddingUpIntDownIntSub l) (-1) 0 (by simp) (i' := l + 1)
      (by simp) (j' := l) (by simp) (by simp)).symm inferInstance
  have hMP (i : ℤ) (hi : i ≤ 0) : Projective (M.X i) := hP (l - i) (by lia)
  obtain ⟨e, -⟩ := M.homotopyEquivalences_πTruncGE_of_projective 0 hMP
  have : IsSplitEpi (M.pOpcycles 0) :=
    .mk' ⟨Projective.factorThru (𝟙 _) _, Projective.factorThru_comp _ _⟩
  exact ⟨E.inverse.obj (M.truncGE 0),
    fun i hi ↦ (M.truncGE 0).isZero_of_isStrictlyGE 0 (l - i) (by lia),
    fun i ↦ (M.nonempty_retract_truncGEX 0 (l - i)).map fun r ↦
      r.trans (.ofIso ((eval C _ i).mapIso (E.unitIso.app K).symm)),
    ⟨(e.restriction (embeddingDownIntUpIntSub l)).symm.trans (.ofIso (E.unitIso.app K).symm)⟩⟩

end ChainComplex
