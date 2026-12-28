/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.MinMaxValue.Glazman
public import TauCeti.Analysis.Normed.Operator.LinearPMap.EssentialSpectrum
public import TauCeti.LinearAlgebra.LinearPMap.PointSpectralSubspace
import Mathlib.Data.EReal.Operations
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.EssentialSpectrum
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.PointMass
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null

/-!
# The min-max principle below the essential spectrum

Let `A` be a self-adjoint operator on a complex Hilbert space, with min-max values `μ_n(A)`
(`LinearPMap.minMaxValue`). Every `μ_n(A)` is at most the infimum of the essential spectrum
(`IsSelfAdjoint.minMaxValue_le_iInf_essentialSpectrum`).

If `A` is bounded below, then the spectrum of `A` below the infimum of the essential spectrum
consists of eigenvalues of finite multiplicity, and the min-max values enumerate them:

* for `c` below the essential spectrum, the number of `n` with `μ_n(A) < c` is the dimension of the
  sum of the eigenspaces of `A` at the eigenvalues less than `c`
  (`IsSelfAdjoint.encard_setOf_minMaxValue_lt_eq_finrank`);
* for `t` below the essential spectrum, the number of `n` with `μ_n(A) = t` is the multiplicity
  of `t` as an eigenvalue of `A` (`IsSelfAdjoint.encard_setOf_minMaxValue_eq`), so `μ_n(A)` is an
  eigenvalue if it is below the essential spectrum
  (`IsSelfAdjoint.exists_mem_ker_subScalar_of_minMaxValue_lt`);
* if the eigenvalues below the essential spectrum are at most `n` in number, counted with
  multiplicity, then `μ_n(A)` is the infimum of the essential spectrum
  (`IsSelfAdjoint.minMaxValue_eq_iInf_essentialSpectrum`).

As the min-max values increase with `n`, the first `n + 1` of them are therefore the `n + 1` lowest
eigenvalues, repeated by multiplicity, as long as there are that many below the essential spectrum.
The infimum over an empty essential spectrum is `⊤`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS (2009), §4.3, Theorem 4.10 and Theorem 4.12.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  Academic Press (1978), §XIII.1, Theorem XIII.1.
-/

public section

open Complex Filter LinearPMap MeasureTheory Module Set TauCeti Topology
open scoped InnerProductSpace

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-! ### The upper bound by the essential spectrum -/

/-- The min-max values of a self-adjoint operator are at most the infimum of its essential
spectrum. -/
theorem minMaxValue_le_iInf_essentialSpectrum (hA : IsSelfAdjoint A) (n : ℕ) :
    A.minMaxValue n ≤ ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal) := by
  refine le_iInf₂ fun t ht ↦ EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ le_of_lt ?_
  have htc : t < c := EReal.coe_lt_coe_iff.1 hc
  rw [hA.minMaxValue_lt_iff]
  by_contra hn
  -- Otherwise the spectral projection of a window about `t` would have finite rank.
  have hfin : FiniteDimensional ℂ ((A.spectralPVM hA).proj (Iio c) measurableSet_Iio).range :=
    Module.rank_lt_aleph0_iff.1 ((not_lt.1 hn).trans_lt Cardinal.natCast_lt_aleph0)
  have hsub : Ioo (t - (c - t)) (t + (c - t)) ⊆ Iio c := fun s hs ↦
    mem_Iio.2 (hs.2.trans_eq (add_sub_cancel t c))
  exact (hA.ofReal_mem_essentialSpectrum_iff t).1 ht (c - t) (sub_pos.2 htc)
    (Submodule.finiteDimensional_of_le
      ((A.spectralPVM hA).range_proj_mono hsub measurableSet_Ioo measurableSet_Iio))

/-! ### Spectral subspaces of finitely many spectral points -/

/-- If `B` contains only finitely many points of the spectrum, then the spectral subspace of `B` is
the sum of the eigenspaces of `A` at the eigenvalues in `B`. -/
theorem range_spectralPVM_proj_eq_pointSpectralSubspace (hA : IsSelfAdjoint A) {B : Set ℝ}
    (hB : MeasurableSet B) (hfin : {t ∈ B | (t : ℂ) ∈ A.spectrum}.Finite) :
    ((A.spectralPVM hA).proj B hB).range = A.pointSpectralSubspace B := by
  let P := A.spectralPVM hA
  set F : Set ℝ := {t ∈ B | (t : ℂ) ∈ A.spectrum}
  have hFB : F ⊆ B := fun _ ht ↦ ht.1
  -- On finite sets the spectral subspace is a finite sum of eigenspaces.
  have hle (s : Set ℝ) (hs : s.Finite) :
      (P.proj s hs.measurableSet).range ≤ A.pointSpectralSubspace s := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      rw [(P.proj_eq_zero_iff_range_eq_bot MeasurableSet.empty).1 P.proj_empty]
      exact bot_le
    | @insert a s _ hs ih =>
      refine (P.range_proj_mono (insert_eq a s).subset _
        ((measurableSet_singleton a).union hs.measurableSet)).trans ?_
      rw [P.range_proj_union (measurableSet_singleton a) hs.measurableSet]
      exact sup_le (((hA.range_spectralPVM_proj_singleton a).le.trans
        pointSpectralSubspace_singleton.ge).trans
          (pointSpectralSubspace_mono (singleton_subset_iff.2 (mem_insert a s))))
        (ih.trans (pointSpectralSubspace_mono (subset_insert a s)))
  refine le_antisymm ?_ ?_
  · have hzero : P.proj (B \ F) (hB.diff hfin.measurableSet) = 0 :=
      hA.spectralPVM_proj_eq_zero_of_forall_mem_continuousResolventSet _ fun s hs ↦
        not_not.1 fun h ↦ hs.2 ⟨hs.1, (A.mem_spectrum_iff _).2 h⟩
    refine (P.range_proj_mono (sdiff_union_of_subset hFB).symm.subset hB
      ((hB.diff hfin.measurableSet).union hfin.measurableSet)).trans ?_
    rw [P.range_proj_union (hB.diff hfin.measurableSet) hfin.measurableSet,
      (P.proj_eq_zero_iff_range_eq_bot _).1 hzero, bot_sup_eq]
    exact (hle F hfin).trans (pointSpectralSubspace_mono hFB)
  · rw [pointSpectralSubspace_eq_iSup]
    exact iSup₂_le fun t ht ↦ (hA.range_spectralPVM_proj_singleton t).ge.trans
      (P.range_proj_mono (singleton_subset_iff.2 ht) _ hB)

/-- A compact set of reals disjoint from the essential spectrum contains only finitely many points
of the spectrum. -/
theorem finite_setOf_mem_spectrum_of_isCompact (hA : IsSelfAdjoint A) {K : Set ℝ}
    (hK : IsCompact K) (hKA : ∀ t ∈ K, (t : ℂ) ∉ A.essentialSpectrum) :
    {t ∈ K | (t : ℂ) ∈ A.spectrum}.Finite := by
  by_contra hinf
  obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK fun _ ht ↦ ht.1
  refine ((hA.notMem_essentialSpectrum_iff_not_accPt x).1 (hKA x hxK)).2
    (accPt_iff_nhds.2 fun U hU ↦ ?_)
  obtain ⟨y, ⟨hyU, hy⟩, hyx⟩ :=
    accPt_iff_nhds.1 hx _ (Complex.continuous_ofReal.continuousAt.preimage_mem_nhds hU)
  exact ⟨y, ⟨hyU, hy.2⟩, fun h ↦ hyx (Complex.ofReal_injective h)⟩

section BoundedBelow

variable {γ c t : ℝ}

omit [CompleteSpace H] in
/-- A real number less than the infimum of the essential spectrum is not in it, and neither is any
smaller one. -/
private theorem ofReal_notMem_essentialSpectrum_of_lt_iInf
    (hc : (c : EReal) < ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal)) {s : ℝ}
    (hs : s ≤ c) : (s : ℂ) ∉ A.essentialSpectrum := fun h ↦
  (hc.trans_le (iInf₂_le s h)).not_ge (EReal.coe_le_coe_iff.2 hs)

/-- For an operator bounded below by `γ`, the spectral subspace of a set of reals at most `c` is
contained in that of `[γ, c]`. -/
private theorem range_spectralPVM_proj_le_range_Icc (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ) {B : Set ℝ}
    (hB : MeasurableSet B) (hBc : B ⊆ Iic c) :
    ((A.spectralPVM hA).proj B hB).range ≤
      ((A.spectralPVM hA).proj (Icc γ c) measurableSet_Icc).range := by
  have hsub : B ⊆ Iio γ ∪ Icc γ c := fun s hs ↦
    (lt_or_ge s γ).imp mem_Iio.2 fun h ↦ ⟨h, hBc hs⟩
  refine ((A.spectralPVM hA).range_proj_mono hsub hB
    (measurableSet_Iio.union measurableSet_Icc)).trans ?_
  rw [ProjValMeasure.range_proj_union _ measurableSet_Iio measurableSet_Icc,
    (ProjValMeasure.proj_eq_zero_iff_range_eq_bot _ _).1
      ((hA.spectralPVM_proj_Iio_eq_zero_iff γ).2 hγ), bot_sup_eq]

/-- **Finite rank below the essential spectrum.** If a self-adjoint operator is bounded below and
`c` is less than the infimum of its essential spectrum, then the spectral projection of every set of
reals at most `c` has finite rank. -/
theorem finiteDimensional_range_spectralPVM_proj_of_subset_Iic (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ)
    (hc : (c : EReal) < ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal)) {B : Set ℝ}
    (hB : MeasurableSet B) (hBc : B ⊆ Iic c) :
    FiniteDimensional ℂ ((A.spectralPVM hA).proj B hB).range := by
  have hK : FiniteDimensional ℂ ((A.spectralPVM hA).proj (Icc γ c) measurableSet_Icc).range :=
    hA.finiteDimensional_range_spectralPVM_proj_of_isCompact isCompact_Icc fun _ hs ↦
      ofReal_notMem_essentialSpectrum_of_lt_iInf hc hs.2
  exact Submodule.finiteDimensional_of_le (hA.range_spectralPVM_proj_le_range_Icc hγ hB hBc)

/-- **The spectral subspace below the essential spectrum.** If a self-adjoint operator `A` is
bounded below and `c` is less than the infimum of its essential spectrum, then the range
of `P_A((-∞, c))` is the sum of the eigenspaces of `A` at the eigenvalues less than `c`. -/
theorem range_spectralPVM_proj_Iio_eq_pointSpectralSubspace (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ)
    (hc : (c : EReal) < ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal)) :
    ((A.spectralPVM hA).proj (Iio c) measurableSet_Iio).range =
      A.pointSpectralSubspace (Iio c) := by
  refine hA.range_spectralPVM_proj_eq_pointSpectralSubspace measurableSet_Iio
    ((hA.finite_setOf_mem_spectrum_of_isCompact (K := Icc γ c) isCompact_Icc fun _ hs ↦
      ofReal_notMem_essentialSpectrum_of_lt_iInf hc hs.2).subset fun s hs ↦ ?_)
  have hγs : γ ≤ s := hA.realSpectrum_subset_Ici hγ (mem_realSpectrum_iff.2 hs.2)
  exact ⟨⟨hγs, le_of_lt hs.1⟩, hs.2⟩

/-! ### The min-max principle -/

/-- **The min-max principle, counting form.** Let `A` be a self-adjoint operator bounded below and
let `c` be less than the infimum of its essential spectrum. Then the number of min-max values of `A`
less than `c` is the number of eigenvalues of `A` less than `c`, counted with multiplicity: the
dimension of the sum of their eigenspaces. -/
theorem encard_setOf_minMaxValue_lt_eq_finrank (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ)
    (hc : (c : EReal) < ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal)) :
    {n : ℕ | A.minMaxValue n < c}.encard = finrank ℂ (A.pointSpectralSubspace (Iio c)) := by
  have := hA.finiteDimensional_range_spectralPVM_proj_of_subset_Iic hγ hc measurableSet_Iio
    Iio_subset_Iic_self
  rw [hA.encard_setOf_minMaxValue_lt, ← Module.finrank_eq_rank, Cardinal.toENat_nat,
    hA.range_spectralPVM_proj_Iio_eq_pointSpectralSubspace hγ hc]

/-- **The min-max principle.** For a self-adjoint operator `A` bounded below, the min-max
values `μ_n(A)` increase with `n`, are at most the infimum of the essential spectrum, and for every
`c` less than this infimum exactly as many of them are less than `c` as there are eigenvalues of `A`
less than `c`, counted with multiplicity. -/
theorem minMax_principle (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ) :
    Monotone A.minMaxValue ∧
      (∀ n, A.minMaxValue n ≤ ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal)) ∧
      ∀ c : ℝ, (c : EReal) < ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal) →
        {n : ℕ | A.minMaxValue n < c}.encard = finrank ℂ (A.pointSpectralSubspace (Iio c)) :=
  ⟨A.monotone_minMaxValue, hA.minMaxValue_le_iInf_essentialSpectrum,
    fun _ hc ↦ hA.encard_setOf_minMaxValue_lt_eq_finrank hγ hc⟩

/-- For a self-adjoint operator `A` and a real `t` outside its essential spectrum, `μ_n(A) ≤ t`
exactly when `P_A((-∞, t])` has rank more than `n`. -/
theorem minMaxValue_le_iff (hA : IsSelfAdjoint A) (ht : (t : ℂ) ∉ A.essentialSpectrum) {n : ℕ} :
    A.minMaxValue n ≤ t ↔
      (n : Cardinal) < Module.rank ℂ ((A.spectralPVM hA).proj (Iic t) measurableSet_Iic).range := by
  let P := A.spectralPVM hA
  constructor
  · intro h
    -- The spectral measure does not charge a punctured window about `t`.
    have hacc := ((hA.notMem_essentialSpectrum_iff_not_accPt t).1 ht).2
    rw [hA.accPt_ofReal_spectrum_iff] at hacc
    push Not at hacc
    obtain ⟨ε, hε, hzero⟩ := hacc
    have hlt : A.minMaxValue n < (t + ε : ℝ) :=
      h.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
    refine (hA.minMaxValue_lt_iff.1 hlt).trans_le (Submodule.rank_mono ?_)
    have hsub : Iio (t + ε) ⊆ Iic t ∪ (Ioo (t - ε) (t + ε) \ {t}) := fun s hs ↦
      (le_or_gt s t).imp mem_Iic.2 fun h ↦ ⟨⟨by linarith, hs⟩, h.ne'⟩
    refine (P.range_proj_mono hsub measurableSet_Iio (measurableSet_Iic.union
      (measurableSet_Ioo.diff (measurableSet_singleton t)))).trans ?_
    rw [P.range_proj_union measurableSet_Iic
      (measurableSet_Ioo.diff (measurableSet_singleton t)),
      (P.proj_eq_zero_iff_range_eq_bot _).1 hzero, sup_bot_eq]
  · intro h
    refine EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ le_of_lt (hA.minMaxValue_lt_iff.2 ?_)
    have htc : t < c := EReal.coe_lt_coe_iff.1 hc
    exact h.trans_le (Submodule.rank_mono
      (P.range_proj_mono (Iic_subset_Iio.2 htc) measurableSet_Iic measurableSet_Iio))

/-- The rank of `P_A((-∞, t])` is that of `P_A((-∞, t))` plus the multiplicity of `t`. -/
private theorem finrank_range_spectralPVM_proj_Iic (hA : IsSelfAdjoint A)
    (hfin : FiniteDimensional ℂ ((A.spectralPVM hA).proj (Iic t) measurableSet_Iic).range) :
    finrank ℂ ((A.spectralPVM hA).proj (Iic t) measurableSet_Iic).range =
      finrank ℂ ((A.spectralPVM hA).proj (Iio t) measurableSet_Iio).range +
        finrank ℂ (A.subScalar (t : ℂ)).ker := by
  let P := A.spectralPVM hA
  have hIio : (P.proj (Iio t) measurableSet_Iio).range ≤ (P.proj (Iic t) measurableSet_Iic).range :=
    P.range_proj_mono Iio_subset_Iic_self _ _
  have hle : (P.proj {t} (measurableSet_singleton t)).range ≤
      (P.proj (Iic t) measurableSet_Iic).range :=
    P.range_proj_mono (singleton_subset_iff.2 (mem_Iic.2 le_rfl)) _ _
  have h₁ := Submodule.finiteDimensional_of_le hIio
  have h₂ := Submodule.finiteDimensional_of_le hle
  have hsup : (P.proj (Iio t) measurableSet_Iio).range ⊔
      (P.proj {t} (measurableSet_singleton t)).range =
        (P.proj (Iic t) measurableSet_Iic).range := by
    refine le_antisymm (sup_le hIio hle) ?_
    rw [← P.range_proj_union measurableSet_Iio (measurableSet_singleton t)]
    exact P.range_proj_mono (Iio_union_right (a := t)).symm.subset _ _
  have hinf : (P.proj (Iio t) measurableSet_Iio).range ⊓
      (P.proj {t} (measurableSet_singleton t)).range = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
    -- `x` is fixed by both projections, whose product is zero.
    have hx₁ := (P.proj_apply_eq_self_iff measurableSet_Iio x).2
      ((P.mem_range_proj_iff measurableSet_Iio x).1 hx.1)
    have hx₂ := (P.proj_apply_eq_self_iff (measurableSet_singleton t) x).2
      ((P.mem_range_proj_iff (measurableSet_singleton t) x).1 hx.2)
    have h0 := P.proj_mul_eq_zero_of_disjoint measurableSet_Iio (measurableSet_singleton t)
      (disjoint_singleton_right.2 (lt_irrefl t))
    calc x = P.proj (Iio t) measurableSet_Iio (P.proj {t} (measurableSet_singleton t) x) := by
          rw [hx₂, hx₁]
      _ = 0 := congrArg (fun T : H →L[ℂ] H ↦ T x) h0
  have h := Submodule.finrank_sup_add_finrank_inf_eq (P.proj (Iio t) measurableSet_Iio).range
    (P.proj {t} (measurableSet_singleton t)).range
  rw [hinf, finrank_bot, add_zero, hsup] at h
  exact h.trans (congrArg (fun V : Submodule ℂ H ↦
    finrank ℂ (P.proj (Iio t) measurableSet_Iio).range + finrank ℂ V)
      (hA.range_spectralPVM_proj_singleton t))

/-- **The min-max principle, by multiplicity.** Let `A` be a self-adjoint operator bounded below and
let `t` be less than the infimum of its essential spectrum. Then the number of min-max values of `A`
equal to `t` is the multiplicity of `t` as an eigenvalue of `A`. -/
theorem encard_setOf_minMaxValue_eq (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ)
    (ht : (t : EReal) < ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal)) :
    {n : ℕ | A.minMaxValue n = t}.encard = finrank ℂ (A.subScalar (t : ℂ)).ker := by
  have hIic := hA.finiteDimensional_range_spectralPVM_proj_of_subset_Iic hγ ht measurableSet_Iic
    subset_rfl
  have hIio := hA.finiteDimensional_range_spectralPVM_proj_of_subset_Iic hγ ht measurableSet_Iio
    Iio_subset_Iic_self
  have hsum := hA.finrank_range_spectralPVM_proj_Iic hIic
  set a := finrank ℂ ((A.spectralPVM hA).proj (Iio t) measurableSet_Iio).range
  set m := finrank ℂ (A.subScalar (t : ℂ)).ker
  -- The indices `n` with `μ_n(A) = t` are those with `a ≤ n < a + m`.
  have hset : {n : ℕ | A.minMaxValue n = t} = (Finset.Ico a (a + m) : Set ℕ) := by
    ext n
    have h₁ : A.minMaxValue n < t ↔ n < a := by
      rw [hA.minMaxValue_lt_iff, ← Module.finrank_eq_rank, Nat.cast_lt]
    have h₂ : A.minMaxValue n ≤ t ↔ n < a + m := by
      rw [hA.minMaxValue_le_iff (ofReal_notMem_essentialSpectrum_of_lt_iInf ht le_rfl),
        ← Module.finrank_eq_rank, Nat.cast_lt, hsum]
    rw [Set.mem_ofPred_eq, Finset.coe_Ico, mem_Ico]
    exact ⟨fun h ↦ ⟨not_lt.1 fun h' ↦ (h₁.2 h').ne h, h₂.1 h.le⟩,
      fun h ↦ le_antisymm (h₂.2 h.2) (not_lt.1 fun h' ↦ h.1.not_gt (h₁.1 h'))⟩
  rw [hset, encard_coe_eq_coe_finsetCard, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- **Min-max values below the essential spectrum are eigenvalues.** If the `n`-th min-max value of
a self-adjoint operator bounded below is less than the infimum of the essential spectrum, then it is
an eigenvalue. -/
theorem exists_mem_ker_subScalar_of_minMaxValue_lt (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ) {n : ℕ}
    (hn : A.minMaxValue n < ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal)) :
    ∃ t : ℝ, A.minMaxValue n = t ∧ (A.subScalar (t : ℂ)).ker ≠ ⊥ := by
  -- The min-max value is real, since it lies between the lower bound `γ` and a real number.
  have hγn : (γ : EReal) ≤ A.minMaxValue n := by
    refine not_lt.1 fun h ↦ ?_
    rw [hA.minMaxValue_lt_iff, (ProjValMeasure.proj_eq_zero_iff_range_eq_bot _ _).1
      ((hA.spectralPVM_proj_Iio_eq_zero_iff γ).2 hγ), rank_bot] at h
    simp at h
  have htop : A.minMaxValue n ≠ ⊤ := (hn.trans_le le_top).ne
  have hbot : A.minMaxValue n ≠ ⊥ := ((EReal.bot_lt_coe γ).trans_le hγn).ne'
  have hval : ((A.minMaxValue n).toReal : EReal) = A.minMaxValue n := EReal.coe_toReal htop hbot
  refine ⟨(A.minMaxValue n).toReal, hval.symm, fun hker ↦ ?_⟩
  have h := hA.encard_setOf_minMaxValue_eq hγ (t := (A.minMaxValue n).toReal)
    (by rw [hval]; exact hn)
  rw [hker, finrank_bot, Nat.cast_zero, encard_eq_zero, hval] at h
  exact eq_empty_iff_forall_notMem.1 h n rfl

/-- **Min-max values beyond the eigenvalues.** If the eigenvalues of a self-adjoint operator bounded
below which are less than the infimum of the essential spectrum are at most `n` in number, counted
with multiplicity, then the `n`-th min-max value is this infimum. -/
theorem minMaxValue_eq_iInf_essentialSpectrum (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ) {n : ℕ}
    (hn : ∀ c : ℝ, (c : EReal) < ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal) →
      finrank ℂ (A.pointSpectralSubspace (Iio c)) ≤ n) :
    A.minMaxValue n = ⨅ (t : ℝ) (_ : (t : ℂ) ∈ A.essentialSpectrum), (t : EReal) := by
  refine (hA.minMaxValue_le_iInf_essentialSpectrum n).antisymm (not_lt.1 fun h ↦ ?_)
  obtain ⟨c, hnc, hc⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have hfin := hA.finiteDimensional_range_spectralPVM_proj_of_subset_Iic hγ hc measurableSet_Iio
    Iio_subset_Iic_self
  have hrank := hA.minMaxValue_lt_iff.1 hnc
  rw [← Module.finrank_eq_rank, Nat.cast_lt,
    hA.range_spectralPVM_proj_Iio_eq_pointSpectralSubspace hγ hc] at hrank
  exact hrank.not_ge (hn c hc)

end BoundedBelow

end IsSelfAdjoint
