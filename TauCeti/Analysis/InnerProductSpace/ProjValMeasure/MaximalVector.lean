/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralSubspace
public import TauCeti.MeasureTheory.Measure.Support.EssentialClosure
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Maximal spectral vectors

A maximal spectral vector of a projection-valued measure is a vector whose diagonal measure
has the same null sets as the entire projection-valued measure. Such a vector exists on every
separable Hilbert space, including the zero space. More generally, the sum of countably many
diagonal measures is equivalent to a single diagonal measure. The construction partitions the
spectrum using the nonzero sets of Radon–Nikodym derivatives and glues the projected vectors.

The pure point, absolutely continuous and singular continuous components of a maximal spectral
vector dominate the diagonal measures of their respective spectral subspaces. In particular,
the support of its absolutely continuous measure is the entire absolutely continuous spectrum.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, first edition, AMS, 2009,
  Section 3.3, Lemma 3.16.
-/

public section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : ProjValMeasure X H)

/-- The diagonal measure of a single vector can realise the null sets of the sum of a sequence
of diagonal measures. -/
private theorem exists_ae_diag_eq_ae_sum_nat (g : ℕ → H) :
    ∃ f : H, MeasureTheory.ae (P.diag f) =
      MeasureTheory.ae (Measure.sum (fun i ↦ P.diag (g i))) := by
  let μ : Measure X := Measure.sum (fun i ↦ P.diag (g i))
  let ν := μ.toFinite
  have hac (i : ℕ) : P.diag (g i) ≪ ν :=
    (absolutelyContinuous_sum_right i (AbsolutelyContinuous.rfl : P.diag (g i) ≪ _)).trans
      (absolutelyContinuous_toFinite μ)
  let S (i : ℕ) : Set X := {x | (P.diag (g i)).rnDeriv ν x ≠ 0}
  have hS (i : ℕ) : MeasurableSet (S i) :=
    ((measurable_rnDeriv _ _) (measurableSet_singleton 0)).compl
  have hSae (i : ℕ) : MeasureTheory.ae (P.diag (g i)) = MeasureTheory.ae (ν.restrict (S i)) := by
    rw [← withDensity_rnDeriv_eq _ _ (hac i)]
    ext s
    exact ae_withDensity_iff_ae_restrict (measurable_rnDeriv _ _)
  let A := disjointed S
  have hA (i : ℕ) : MeasurableSet (A i) := MeasurableSet.disjointed hS i
  have hAae (i : ℕ) : MeasureTheory.ae ((P.diag (g i)).restrict (A i)) =
      MeasureTheory.ae (ν.restrict (A i)) := by
    refine le_antisymm ((hac i).restrict (A i)).ae_le ?_
    have h := (hSae i).ge.absolutelyContinuous_of_ae.restrict (A i)
    rw [restrict_restrict_of_subset (disjointed_subset S i)] at h
    exact h.ae_le
  obtain ⟨f, hf⟩ := P.exists_ae_diag_eq_ae_sum_restrict hA (disjoint_disjointed S) g
  refine ⟨f, hf.trans ?_⟩
  rw [Measure.ae_sum_eq, Measure.ae_sum_eq]
  simp_rw [hAae, hSae]
  rw [← ae_restrict_iUnion_eq, ← ae_restrict_iUnion_eq, iUnion_disjointed]

/-- The diagonal measure of a single vector realises the null sets of the sum of any countable
family of diagonal measures. -/
theorem exists_ae_diag_eq_ae_sum {ι : Type*} [Countable ι] (g : ι → H) :
    ∃ f : H, MeasureTheory.ae (P.diag f) =
      MeasureTheory.ae (Measure.sum (fun i ↦ P.diag (g i))) := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, by simp⟩
  | inr h =>
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    obtain ⟨f, hf⟩ := P.exists_ae_diag_eq_ae_sum_nat (g ∘ e)
    refine ⟨f, hf.trans ?_⟩
    rw [Measure.ae_sum_eq, Measure.ae_sum_eq]
    exact he.iSup_comp (fun i ↦ MeasureTheory.ae (P.diag (g i)))

/-- A vector is maximal spectral if every diagonal measure is absolutely continuous with
respect to its diagonal measure. -/
def IsMaximalSpectralVector (ψ : H) : Prop := ∀ f : H, P.diag f ≪ P.diag ψ

/-- The defining domination property of maximal spectral vectors. -/
theorem isMaximalSpectralVector_iff (ψ : H) :
    P.IsMaximalSpectralVector ψ ↔ ∀ f : H, P.diag f ≪ P.diag ψ := Iff.rfl

/-- Maximality is equivalent to the diagonal measure having the same almost-everywhere filter
as the projection-valued measure. -/
theorem isMaximalSpectralVector_iff_ae_eq (ψ : H) :
    P.IsMaximalSpectralVector ψ ↔ MeasureTheory.ae (P.diag ψ) = P.ae := by
  constructor
  · intro h
    refine le_antisymm (P.ae_diag_le_ae ψ) fun s hs ↦ ?_
    exact (P.eventually_ae_iff (· ∈ s)).2 fun f ↦ (h f).ae_le hs
  · intro h f
    exact ((P.ae_diag_le_ae f).trans h.ge).absolutelyContinuous_of_ae

/-- A countable densely spanning family of vectors yields a maximal spectral vector. -/
theorem exists_isMaximalSpectralVector_of_dense_span {ι : Type*} [Countable ι] (g : ι → H)
    (htotal : (Submodule.span ℂ (range g)).topologicalClosure = ⊤) :
    ∃ ψ : H, P.IsMaximalSpectralVector ψ := by
  obtain ⟨ψ, hψ⟩ := P.exists_ae_diag_eq_ae_sum g
  exact ⟨ψ, (P.isMaximalSpectralVector_iff_ae_eq ψ).2
    (hψ.trans (P.ae_diag_sum_eq_ae_of_dense_span g htotal))⟩

/-- Every projection-valued measure on a separable Hilbert space has a maximal spectral vector. -/
theorem exists_isMaximalSpectralVector [TopologicalSpace.SeparableSpace H] :
    ∃ ψ : H, P.IsMaximalSpectralVector ψ := by
  let g : ℕ → H := TopologicalSpace.denseSeq H
  have hspan : Dense (Submodule.span ℂ (range g) : Set H) :=
    (TopologicalSpace.denseRange_denseSeq H).mono Submodule.subset_span
  exact P.exists_isMaximalSpectralVector_of_dense_span g
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hspan)

variable {P} {ψ : H}

/-- If a subspace is closed under domination of diagonal measures, the orthogonal projection
of a maximal spectral vector onto it dominates the diagonal measures of every vector in the
subspace. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_diag_starProjection
    (hψ : P.IsMaximalSpectralVector ψ) (U : Submodule ℂ H) [U.HasOrthogonalProjection]
    (hU : ∀ {x y : H}, x ∈ U → P.diag y ≪ P.diag x → y ∈ U)
    {x : H} (hx : x ∈ U) : P.diag x ≪ P.diag (U.starProjection ψ) := by
  let S : Set X := {t | (P.diag x).rnDeriv (P.diag ψ) t ≠ 0}
  have hS : MeasurableSet S := ((measurable_rnDeriv _ _) (measurableSet_singleton 0)).compl
  -- On the nonzero density set the two measures have the same null sets.
  have hdiag : MeasureTheory.ae (P.diag x) = MeasureTheory.ae (P.diag (P.proj S hS ψ)) := by
    rw [P.diag_proj, ← withDensity_rnDeriv_eq _ _ (hψ x)]
    ext s
    exact ae_withDensity_iff_ae_restrict (measurable_rnDeriv _ _)
  have hmem : P.proj S hS ψ ∈ U := hU hx hdiag.ge.absolutelyContinuous_of_ae
  -- Closure under domination gives invariance under the self-adjoint spectral projection.
  have hinv (y : H) (hy : y ∈ U) : P.proj S hS y ∈ U := by
    apply hU hy
    rw [P.diag_proj]
    exact absolutelyContinuous_restrict
  have hcomm : Commute (P.proj S hS) U.starProjection :=
    (Submodule.isReducing_coe_iff_commute_starProjection.1
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
        (P.isSelfAdjoint_proj S hS)).isReducing_iff_mem_invtSubmodule U |>.2 hinv)).symm
  have heq : P.proj S hS (U.starProjection ψ) = P.proj S hS ψ := by
    rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp,
      U.starProjection_eq_self_iff.2 hmem]
  refine hdiag.le.absolutelyContinuous_of_ae.trans ?_
  rw [← heq, P.diag_proj]
  exact absolutelyContinuous_restrict

variable {ν : Measure X}

/-- The pure point component of a maximal spectral vector dominates the measures of all
pure point vectors. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_diag_starProjection_ppSubspace
    (hψ : P.IsMaximalSpectralVector ψ) {x : H} (hx : x ∈ P.ppSubspace) :
    P.diag x ≪ P.diag (P.ppSubspace.starProjection ψ) := by
  refine hψ.absolutelyContinuous_diag_starProjection _ (fun hy hzy ↦ ?_) hx
  obtain ⟨S, hS, h⟩ := mem_ppSubspace_iff.1 hy
  exact mem_ppSubspace_iff.2 ⟨S, hS, hzy h⟩

/-- The absolutely continuous component of a maximal spectral vector dominates the measures of
all vectors of absolutely continuous type. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_diag_starProjection_acSubspace
    (hψ : P.IsMaximalSpectralVector ψ) {x : H} (hx : x ∈ P.acSubspace ν) :
    P.diag x ≪ P.diag ((P.acSubspace ν).starProjection ψ) :=
  hψ.absolutelyContinuous_diag_starProjection _
    (fun hy hzy ↦ mem_acSubspace_iff.2 (hzy.trans (mem_acSubspace_iff.1 hy))) hx

/-- The singular continuous component of a maximal spectral vector dominates the measures of
all vectors of singular continuous type. -/
theorem IsMaximalSpectralVector.absolutelyContinuous_diag_starProjection_scSubspace
    (hψ : P.IsMaximalSpectralVector ψ) {x : H} (hx : x ∈ P.scSubspace ν) :
    P.diag x ≪ P.diag ((P.scSubspace ν).starProjection ψ) := by
  refine hψ.absolutelyContinuous_diag_starProjection _ (fun hy hzy ↦ ?_) hx
  obtain ⟨hsing, hnull⟩ := mem_scSubspace_iff.1 hy
  let := hnull
  exact mem_scSubspace_iff.2
    ⟨hsing.mono_ac hzy .rfl, NullSingletonClass.of_absolutelyContinuous hzy⟩

/-- The absolutely continuous spectrum is the support of the absolutely continuous part of a
maximal vector's diagonal measure. -/
theorem IsMaximalSpectralVector.acSpectrum_eq_support_withDensity_rnDeriv
    [TopologicalSpace X] [(P.diag ψ).HaveLebesgueDecomposition ν]
    (hψ : P.IsMaximalSpectralVector ψ) :
    P.acSpectrum ν = (ν.withDensity ((P.diag ψ).rnDeriv ν)).support := by
  refine subset_antisymm (fun t ht ↦ ?_) (support_withDensity_rnDeriv_diag_subset_acSpectrum ψ)
  refine (mem_support_iff_forall _).2 fun U hU ↦ ?_
  obtain ⟨x, hx, hpos⟩ := mem_spectrumOf_iff.1 ht U hU
  exact ((hψ x).withDensity_rnDeriv hx).pos_mono hpos

/-- The absolutely continuous spectrum is the essential closure of the positive set of any
version of the Radon–Nikodym derivative of a maximal spectral vector's diagonal measure. -/
theorem IsMaximalSpectralVector.acSpectrum_eq_essentialClosure
    [TopologicalSpace X] [(P.diag ψ).HaveLebesgueDecomposition ν]
    (hψ : P.IsMaximalSpectralVector ψ) {h : X → ℝ≥0∞}
    (hh : h =ᵐ[ν] (P.diag ψ).rnDeriv ν) :
    P.acSpectrum ν = ν.essentialClosure {x | 0 < h x} := by
  rw [hψ.acSpectrum_eq_support_withDensity_rnDeriv (ν := ν),
    ← withDensity_congr_ae hh, essentialClosure_eq_support_restrict]
  have heq : {x | 0 < h x} = {x | h x ≠ 0} := by
    ext x
    simp only [mem_ofPred_eq, pos_iff_ne_zero]
  rw [heq]
  have hae : MeasureTheory.ae (ν.withDensity h) =
      MeasureTheory.ae (ν.restrict {x | h x ≠ 0}) := by
    ext s
    exact ae_withDensity_iff_ae_restrict' ((measurable_rnDeriv _ _).aemeasurable.congr hh.symm)
  exact subset_antisymm hae.le.absolutelyContinuous_of_ae.support_mono
    hae.ge.absolutelyContinuous_of_ae.support_mono

end TauCeti.ProjValMeasure
