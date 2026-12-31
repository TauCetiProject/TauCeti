/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.AcSpectrum
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.PpSpectrum
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.ScSpectrum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.NullPart
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# The pure point, absolutely continuous and singular continuous subspaces

Let `P` be a projection-valued measure on a measurable space `X`, with values in the operators on a
complex Hilbert space `H`, and let `ν` be a reference measure on `X`, for instance Lebesgue measure
on `ℝ`. The vectors of each spectral type form a closed subspace:

* `H_pp`, the vectors `x` whose diagonal measure `μ_x = P.diag x` is carried by a countable set;
* `H_ac`, the vectors with `μ_x ≪ ν`;
* `H_sc`, the vectors with `μ_x` mutually singular to `ν` and without point masses.

Each is invariant under every `P(B)`. If singletons are measurable and `ν` has no point masses, the
three subspaces are pairwise orthogonal and their sum is `H`, so that `H = H_pp ⊕ H_ac ⊕ H_sc`; if
moreover `ν` is `σ`-finite, the orthogonal projections onto them split `μ_x` into its atomic,
absolutely continuous and singular continuous parts.

Neither separability of `H` nor a scalar control measure is assumed, and the projections onto the
three subspaces need not be values of `P`. If singletons are measurable, `ν` has no point masses
and an s-finite measure dominates every diagonal measure, as happens when `H` is separable, then
they are values of `P` on a measurable partition of `X`.

## Main definitions

* `TauCeti.ProjValMeasure.ppSubspace`, `TauCeti.ProjValMeasure.acSubspace`,
  `TauCeti.ProjValMeasure.scSubspace`: the subspaces `H_pp`, `H_ac` and `H_sc`.

## Main results

* `TauCeti.ProjValMeasure.commute_proj_starProjection`: the orthogonal projection onto a
  subspace invariant under `P(B)` commutes with `P(B)`.
* `TauCeti.ProjValMeasure.absolutelyContinuous_diag_starProjection`: projecting a dominating
  vector onto a subspace closed under diagonal-measure domination preserves domination of
  the diagonal measures of vectors in that subspace.
* `TauCeti.ProjValMeasure.ppSpectrum_eq_empty_iff_ppSubspace_eq_bot` and its analogues: the spectrum
  of each type is empty exactly when the subspace of that type is zero.
* `TauCeti.ProjValMeasure.isClosed_ppSubspace`, `TauCeti.ProjValMeasure.isClosed_acSubspace`,
  `TauCeti.ProjValMeasure.isClosed_scSubspace`: they are closed.
* `TauCeti.ProjValMeasure.commute_proj_starProjection_ppSubspace` and its analogues: the orthogonal
  projections onto them commute with every `P(B)`.
* `TauCeti.ProjValMeasure.isOrtho_ppSubspace_acSubspace`,
  `TauCeti.ProjValMeasure.isOrtho_ppSubspace_scSubspace`,
  `TauCeti.ProjValMeasure.isOrtho_acSubspace_scSubspace`,
  `TauCeti.ProjValMeasure.ppSubspace_sup_acSubspace_sup_scSubspace`: the orthogonal decomposition.
* `TauCeti.ProjValMeasure.exists_spectralType_decomposition`: the decomposition for a
  projection-valued measure on `ℝ` relative to Lebesgue measure.
* `TauCeti.ProjValMeasure.diag_starProjection_ppSubspace` and its analogues: the diagonal measures
  of the three components of `x` are the three parts of `μ_x`.
* `TauCeti.ProjValMeasure.ppSubspace_eq_topologicalClosure_iSup`: `H_pp` is the closed span of the
  ranges of the projections `P({t})`.
* `TauCeti.ProjValMeasure.ppSubspace_eq_top_iff` and its analogues: all vectors are of one type
  exactly when the subspaces of the other two types are zero.
* `TauCeti.ProjValMeasure.range_proj_positiveSingletons`,
  `TauCeti.ProjValMeasure.exists_range_proj_eq_of_absolutelyContinuous`: with an s-finite
  control measure the three subspaces are ranges of spectral projections.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS 2009, Section 3.3, Lemma 3.14, Lemma 3.15, Theorem 3.17, (3.83) and Lemma 3.19.
-/

public section

open MeasureTheory Measure Filter Set Topology
open scoped InnerProductSpace ENNReal

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Subspaces cut out by a condition on the diagonal measure -/

section Aux

variable {P : ProjValMeasure X H}

/-- A condition on vectors that holds at `0` and passes to every vector whose diagonal measure is
absolutely continuous with respect to a countable sum of diagonal measures of vectors satisfying it
cuts out a subspace. -/
private def subspaceOf (P : ProjValMeasure X H) (p : H → Prop) (h0 : p 0)
    (hp : ∀ (g : ℕ → H) (f : H), (∀ n, p (g n)) → P.diag f ≪ Measure.sum (fun n ↦ P.diag (g n)) →
      p f) : Submodule ℂ H where
  carrier := {x | p x}
  zero_mem' := h0
  add_mem' {x y} hx hy := by
    refine hp (fun n ↦ if n = 0 then x else y) _ (fun n ↦ by split_ifs <;> assumption)
      ((P.diag_add_le x y).absolutelyContinuous.trans ?_)
    refine .mk fun B _ h ↦ ?_
    rw [Measure.sum_apply_eq_zero] at h
    simp [show P.diag x B = 0 by simpa using h 0, show P.diag y B = 0 by simpa using h 1]
  smul_mem' c x hx := by
    refine hp (fun _ ↦ x) _ (fun _ ↦ hx) ?_
    rw [P.diag_smul]
    exact (smul_absolutelyContinuous (c := ‖c‖ₑ ^ 2)).trans (absolutelyContinuous_sum_right 0 .rfl)

/-- A subspace is closed if it contains every vector whose diagonal measure is absolutely continuous
with respect to a countable sum of diagonal measures of its vectors: a limit of a sequence of
vectors has such a diagonal measure. -/
private theorem isClosed_of_forall_mem {U : Submodule ℂ H}
    (hU : ∀ (g : ℕ → H) (f : H), (∀ n, g n ∈ U) →
      P.diag f ≪ Measure.sum (fun n ↦ P.diag (g n)) → f ∈ U) : IsClosed (U : Set H) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  obtain ⟨g, hg, hgx⟩ := mem_closure_iff_seq_limit.1 hx
  refine hU g x hg (P.absolutelyContinuous_diag_sum_of_mem_topologicalClosure_span g x ?_)
  exact mem_closure_of_tendsto hgx (.of_forall fun n ↦ Submodule.subset_span ⟨n, rfl⟩)

end Aux

/-! ### Commutation and domination for orthogonal projections -/

/-- The orthogonal projection onto a subspace invariant under `P(B)` commutes with `P(B)`, which is
self-adjoint. -/
theorem commute_proj_starProjection (P : ProjValMeasure X H) {U : Submodule ℂ H}
    [U.HasOrthogonalProjection] {B : Set X} (hB : MeasurableSet B)
    (hU : ∀ x ∈ U, P.proj B hB x ∈ U) :
    Commute (P.proj B hB) U.starProjection :=
  (Submodule.isReducing_coe_iff_commute_starProjection.1
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (P.isSelfAdjoint_proj B hB)).isReducing_iff_mem_invtSubmodule U |>.2 hU)).symm

/-- If a subspace is closed under domination of diagonal measures, the orthogonal projection
of a vector onto it dominates every diagonal measure of a vector in the subspace that the
original vector dominates. -/
theorem absolutelyContinuous_diag_starProjection (P : ProjValMeasure X H) {ψ x : H}
    (h : P.diag x ≪ P.diag ψ) (U : Submodule ℂ H) [U.HasOrthogonalProjection]
    (hU : ∀ {x y : H}, x ∈ U → P.diag y ≪ P.diag x → y ∈ U)
    (hx : x ∈ U) : P.diag x ≪ P.diag (U.starProjection ψ) := by
  let S : Set X := {t | (P.diag x).rnDeriv (P.diag ψ) t ≠ 0}
  have hS : MeasurableSet S := ((measurable_rnDeriv _ _) (measurableSet_singleton 0)).compl
  -- On the nonzero density set the two measures have the same null sets.
  have hdiag : MeasureTheory.ae (P.diag x) = MeasureTheory.ae (P.diag (P.proj S hS ψ)) := by
    rw [P.diag_proj]
    exact h.ae_eq_ae_restrict_rnDeriv_ne_zero
  have hmem : P.proj S hS ψ ∈ U := hU hx hdiag.ge.absolutelyContinuous_of_ae
  -- Closure under domination gives invariance under the self-adjoint spectral projection.
  have hinv (y : H) (hy : y ∈ U) : P.proj S hS y ∈ U := by
    apply hU hy
    rw [P.diag_proj]
    exact absolutelyContinuous_restrict
  have hcomm := P.commute_proj_starProjection hS hinv
  have heq : P.proj S hS (U.starProjection ψ) = P.proj S hS ψ := by
    rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp,
      U.starProjection_eq_self_iff.2 hmem]
  refine hdiag.le.absolutelyContinuous_of_ae.trans ?_
  rw [← heq, P.diag_proj]
  exact absolutelyContinuous_restrict

/-! ### The three subspaces -/

private theorem ppAux (P : ProjValMeasure X H) (g : ℕ → H) (f : H)
    (hg : ∀ n, ∃ S : Set X, S.Countable ∧ P.diag (g n) Sᶜ = 0)
    (hf : P.diag f ≪ Measure.sum (fun n ↦ P.diag (g n))) :
    ∃ S : Set X, S.Countable ∧ P.diag f Sᶜ = 0 := by
  choose S hS hgS using hg
  refine ⟨⋃ n, S n, countable_iUnion hS, hf (Measure.sum_apply_eq_zero.2 fun n ↦ ?_)⟩
  exact measure_mono_null (compl_subset_compl.2 (subset_iUnion S n)) (hgS n)

/-- The **pure point subspace** `H_pp` of a projection-valued measure: the vectors whose diagonal
measure is carried by a countable set. -/
def ppSubspace (P : ProjValMeasure X H) : Submodule ℂ H :=
  subspaceOf P (fun x ↦ ∃ S : Set X, S.Countable ∧ P.diag x Sᶜ = 0)
    ⟨∅, countable_empty, by simp⟩ P.ppAux

private theorem acAux (P : ProjValMeasure X H) (ν : Measure X) (g : ℕ → H) (f : H)
    (hg : ∀ n, P.diag (g n) ≪ ν) (hf : P.diag f ≪ Measure.sum (fun n ↦ P.diag (g n))) :
    P.diag f ≪ ν :=
  hf.trans (absolutelyContinuous_sum_left hg)

/-- The **absolutely continuous subspace** `H_ac` of a projection-valued measure relative to a
reference measure `ν`: the vectors whose diagonal measure is absolutely continuous with respect to
`ν`. -/
def acSubspace (P : ProjValMeasure X H) (ν : Measure X) : Submodule ℂ H :=
  subspaceOf P (fun x ↦ P.diag x ≪ ν) (by simp [AbsolutelyContinuous.zero]) (P.acAux ν)

private theorem scAux (P : ProjValMeasure X H) (ν : Measure X) (g : ℕ → H) (f : H)
    (hg : ∀ n, P.diag (g n) ⟂ₘ ν ∧ NullSingletonClass (P.diag (g n)))
    (hf : P.diag f ≪ Measure.sum (fun n ↦ P.diag (g n))) :
    P.diag f ⟂ₘ ν ∧ NullSingletonClass (P.diag f) :=
  ⟨(MutuallySingular.sum_left.2 fun n ↦ (hg n).1).mono_ac hf .rfl,
    ⟨fun x ↦ hf (Measure.sum_apply_eq_zero.2 fun n ↦ (hg n).2.measure_singleton x)⟩⟩

/-- The **singular continuous subspace** `H_sc` of a projection-valued measure relative to a
reference measure `ν`: the vectors whose diagonal measure is mutually singular to `ν` and gives zero
mass to every singleton. -/
def scSubspace (P : ProjValMeasure X H) (ν : Measure X) : Submodule ℂ H :=
  subspaceOf P (fun x ↦ P.diag x ⟂ₘ ν ∧ NullSingletonClass (P.diag x))
    (by rw [P.diag_zero]; exact ⟨MutuallySingular.zero_left, ⟨fun _ ↦ rfl⟩⟩) (P.scAux ν)

variable {P : ProjValMeasure X H} {ν : Measure X} {x : H}

@[simp]
theorem mem_ppSubspace_iff :
    x ∈ P.ppSubspace ↔ ∃ S : Set X, S.Countable ∧ P.diag x Sᶜ = 0 :=
  Iff.rfl

@[simp]
theorem mem_acSubspace_iff : x ∈ P.acSubspace ν ↔ P.diag x ≪ ν :=
  Iff.rfl

@[simp]
theorem mem_scSubspace_iff :
    x ∈ P.scSubspace ν ↔ P.diag x ⟂ₘ ν ∧ NullSingletonClass (P.diag x) :=
  Iff.rfl

variable (P ν)

/-- The pure point spectrum is the support of `P` on the pure point subspace. -/
theorem spectrumOf_mem_ppSubspace [TopologicalSpace X] :
    P.spectrumOf (· ∈ P.ppSubspace) = P.ppSpectrum := by
  simp only [mem_ppSubspace_iff]

/-- The absolutely continuous spectrum is the support of `P` on the absolutely continuous
subspace. -/
theorem spectrumOf_mem_acSubspace [TopologicalSpace X] :
    P.spectrumOf (· ∈ P.acSubspace ν) = P.acSpectrum ν := by
  simp only [mem_acSubspace_iff]

/-- The singular continuous spectrum is the support of `P` on the singular continuous subspace. -/
theorem spectrumOf_mem_scSubspace [TopologicalSpace X] :
    P.spectrumOf (· ∈ P.scSubspace ν) = P.scSpectrum ν := by
  simp only [mem_scSubspace_iff]

/-- On a hereditarily Lindelöf space, the pure point spectrum is empty exactly when the
pure point subspace is zero. -/
theorem ppSpectrum_eq_empty_iff_ppSubspace_eq_bot [TopologicalSpace X]
    [HereditarilyLindelofSpace X] : P.ppSpectrum = ∅ ↔ P.ppSubspace = ⊥ := by
  rw [← spectrumOf_mem_ppSubspace, spectrumOf_eq_empty_iff, Submodule.eq_bot_iff]

/-- On a hereditarily Lindelöf space, the absolutely continuous spectrum is empty exactly when the
absolutely continuous subspace is zero. -/
theorem acSpectrum_eq_empty_iff_acSubspace_eq_bot [TopologicalSpace X]
    [HereditarilyLindelofSpace X] : P.acSpectrum ν = ∅ ↔ P.acSubspace ν = ⊥ := by
  rw [← spectrumOf_mem_acSubspace, spectrumOf_eq_empty_iff, Submodule.eq_bot_iff]

/-- On a hereditarily Lindelöf space, the singular continuous spectrum is empty exactly when the
singular continuous subspace is zero. -/
theorem scSpectrum_eq_empty_iff_scSubspace_eq_bot [TopologicalSpace X]
    [HereditarilyLindelofSpace X] : P.scSpectrum ν = ∅ ↔ P.scSubspace ν = ⊥ := by
  rw [← spectrumOf_mem_scSubspace, spectrumOf_eq_empty_iff, Submodule.eq_bot_iff]

/-! ### Closedness -/

/-- The pure point subspace is closed. -/
theorem isClosed_ppSubspace : IsClosed (P.ppSubspace : Set H) :=
  isClosed_of_forall_mem (P := P) (by simpa only [mem_ppSubspace_iff] using P.ppAux)

/-- The absolutely continuous subspace is closed. -/
theorem isClosed_acSubspace : IsClosed (P.acSubspace ν : Set H) :=
  isClosed_of_forall_mem (P := P) (by simpa only [mem_acSubspace_iff] using P.acAux ν)

/-- The singular continuous subspace is closed. -/
theorem isClosed_scSubspace : IsClosed (P.scSubspace ν : Set H) :=
  isClosed_of_forall_mem (P := P) (by simpa only [mem_scSubspace_iff] using P.scAux ν)

instance instCompleteSpacePpSubspace : CompleteSpace P.ppSubspace :=
  P.isClosed_ppSubspace.completeSpace_coe

instance instCompleteSpaceAcSubspace : CompleteSpace (P.acSubspace ν) :=
  (P.isClosed_acSubspace ν).completeSpace_coe

instance instCompleteSpaceScSubspace : CompleteSpace (P.scSubspace ν) :=
  (P.isClosed_scSubspace ν).completeSpace_coe

/-! ### Invariance -/

variable {P ν}

/-- The pure point subspace is invariant under the spectral projections. -/
theorem proj_apply_mem_ppSubspace {B : Set X} (hB : MeasurableSet B) (hx : x ∈ P.ppSubspace) :
    P.proj B hB x ∈ P.ppSubspace := by
  obtain ⟨S, hS, hxS⟩ := mem_ppSubspace_iff.1 hx
  rw [mem_ppSubspace_iff, P.diag_proj]
  exact ⟨S, hS, absolutelyContinuous_restrict hxS⟩

/-- The absolutely continuous subspace is invariant under the spectral projections. -/
theorem proj_apply_mem_acSubspace {B : Set X} (hB : MeasurableSet B) (hx : x ∈ P.acSubspace ν) :
    P.proj B hB x ∈ P.acSubspace ν := by
  rw [mem_acSubspace_iff, P.diag_proj]
  exact absolutelyContinuous_restrict.trans (mem_acSubspace_iff.1 hx)

/-- The singular continuous subspace is invariant under the spectral projections. -/
theorem proj_apply_mem_scSubspace {B : Set X} (hB : MeasurableSet B) (hx : x ∈ P.scSubspace ν) :
    P.proj B hB x ∈ P.scSubspace ν := by
  rw [mem_scSubspace_iff] at hx ⊢
  have := hx.2
  rw [P.diag_proj]
  exact ⟨hx.1.mono_ac absolutelyContinuous_restrict .rfl, inferInstance⟩

variable (P ν)

/-- The orthogonal projection onto the pure point subspace commutes with every `P(B)`. -/
theorem commute_proj_starProjection_ppSubspace (B : Set X) (hB : MeasurableSet B) :
    Commute (P.proj B hB) P.ppSubspace.starProjection :=
  P.commute_proj_starProjection hB fun _ ↦ proj_apply_mem_ppSubspace hB

/-- The orthogonal projection onto the absolutely continuous subspace commutes with every
`P(B)`. -/
theorem commute_proj_starProjection_acSubspace (B : Set X) (hB : MeasurableSet B) :
    Commute (P.proj B hB) (P.acSubspace ν).starProjection :=
  P.commute_proj_starProjection hB fun _ ↦ proj_apply_mem_acSubspace hB

/-- The orthogonal projection onto the singular continuous subspace commutes with every `P(B)`. -/
theorem commute_proj_starProjection_scSubspace (B : Set X) (hB : MeasurableSet B) :
    Commute (P.proj B hB) (P.scSubspace ν).starProjection :=
  P.commute_proj_starProjection hB fun _ ↦ proj_apply_mem_scSubspace hB

/-! ### Orthogonality -/

/-- The pure point and singular continuous subspaces are orthogonal. -/
theorem isOrtho_ppSubspace_scSubspace : P.ppSubspace ⟂ P.scSubspace ν := by
  refine Submodule.isOrtho_iff_inner_eq.2 fun x hx y hy ↦ ?_
  obtain ⟨S, hS, hx⟩ := mem_ppSubspace_iff.1 hx
  have := (mem_scSubspace_iff.1 hy).2
  exact P.inner_eq_zero_of_mutuallySingular (.of_countable hS hx)

/-- The absolutely continuous and singular continuous subspaces are orthogonal. -/
theorem isOrtho_acSubspace_scSubspace : P.acSubspace ν ⟂ P.scSubspace ν :=
  Submodule.isOrtho_iff_inner_eq.2 fun _ hx _ hy ↦
    P.inner_eq_zero_of_mutuallySingular
      ((mem_scSubspace_iff.1 hy).1.mono_ac .rfl (mem_acSubspace_iff.1 hx)).symm

/-- The pure point and absolutely continuous subspaces are orthogonal if the reference measure has
no point masses. -/
theorem isOrtho_ppSubspace_acSubspace [NullSingletonClass ν] : P.ppSubspace ⟂ P.acSubspace ν := by
  refine Submodule.isOrtho_iff_inner_eq.2 fun x hx y hy ↦ ?_
  obtain ⟨S, hS, hx⟩ := mem_ppSubspace_iff.1 hx
  exact P.inner_eq_zero_of_mutuallySingular
    (MutuallySingular.mono_ac (.of_countable hS hx) .rfl (mem_acSubspace_iff.1 hy))

/-! ### The decomposition -/

section Decomposition

variable [MeasurableSingletonClass X]

/-- Every vector is a sum of vectors of the three spectral types, obtained by projecting it with
the values of `P` on a partition adapted to its diagonal measure. -/
private theorem exists_add_add_eq (x : H) :
    ∃ y ∈ P.ppSubspace, ∃ z ∈ P.acSubspace ν, ∃ w ∈ P.scSubspace ν, y + z + w = x := by
  have hD := measurableSet_positiveSingletons (P.diag x)
  set u := P.proj _ hD.compl x with hu
  have hdiag : P.diag u = diffusePart (P.diag x) := by rw [hu, P.diag_proj, diffusePart_def]
  have : NullSingletonClass (P.diag u) := hdiag ▸ inferInstance
  obtain ⟨N, hN, hνN, hac⟩ :=
    exists_measurableSet_null_restrict_compl_absolutelyContinuous (P.diag u) ν
  refine ⟨P.proj _ hD x, mem_ppSubspace_iff.2 ⟨_, countable_positiveSingletons (P.diag x), ?_⟩,
    P.proj Nᶜ hN.compl u, ?_, P.proj N hN u, ?_, ?_⟩
  · rw [P.diag_proj, restrict_apply hD.compl, compl_inter_self, measure_empty]
  · rwa [mem_acSubspace_iff, P.diag_proj]
  · rw [mem_scSubspace_iff, P.diag_proj]
    refine ⟨⟨Nᶜ, hN.compl, ?_, by rwa [compl_compl]⟩, inferInstance⟩
    rw [restrict_apply hN.compl, compl_inter_self, measure_empty]
  · rw [add_assoc, P.proj_compl N hN]
    simp [hu, P.proj_compl _ hD]

/-- **The spectral type decomposition**: the pure point, absolutely continuous and singular
continuous subspaces span the whole space. -/
theorem ppSubspace_sup_acSubspace_sup_scSubspace :
    P.ppSubspace ⊔ P.acSubspace ν ⊔ P.scSubspace ν = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨y, hy, z, hz, w, hw, rfl⟩ := P.exists_add_add_eq ν x
  exact Submodule.add_mem_sup (Submodule.add_mem_sup hy hz) hw

variable [NullSingletonClass ν]

/-- Every vector is the sum of its orthogonal projections onto the pure point, absolutely
continuous and singular continuous subspaces. -/
theorem starProjection_add_starProjection_add_starProjection (x : H) :
    P.ppSubspace.starProjection x + (P.acSubspace ν).starProjection x +
      (P.scSubspace ν).starProjection x = x := by
  obtain ⟨y, hy, z, hz, w, hw, rfl⟩ := P.exists_add_add_eq ν x
  have h1 := P.isOrtho_ppSubspace_acSubspace ν
  have h2 := P.isOrtho_ppSubspace_scSubspace ν
  have h3 := P.isOrtho_acSubspace_scSubspace ν
  simp only [map_add, Submodule.starProjection_eq_self_iff.2 hy,
    Submodule.starProjection_eq_self_iff.2 hz, Submodule.starProjection_eq_self_iff.2 hw,
    (Submodule.starProjection_apply_eq_zero_iff _).2 (h1.symm hz),
    (Submodule.starProjection_apply_eq_zero_iff _).2 (h2.symm hw),
    (Submodule.starProjection_apply_eq_zero_iff _).2 (h1 hy),
    (Submodule.starProjection_apply_eq_zero_iff _).2 (h3.symm hw),
    (Submodule.starProjection_apply_eq_zero_iff _).2 (h2 hy),
    (Submodule.starProjection_apply_eq_zero_iff _).2 (h3 hz), add_zero, zero_add]

omit [NullSingletonClass ν] in
/-- The diagonal measure of the pure point component of `x` is the atomic part of the diagonal
measure of `x`. -/
theorem diag_starProjection_ppSubspace (x : H) :
    P.diag (P.ppSubspace.starProjection x) = atomicPart (P.diag x) := by
  -- The pure point component does not depend on the reference measure; use the zero measure.
  obtain ⟨S, hS, hpp⟩ := mem_ppSubspace_iff.1 (P.ppSubspace.starProjection_apply_mem x)
  have := (mem_scSubspace_iff.1 ((P.scSubspace 0).starProjection_apply_mem x)).2
  rw [← P.atomicPart_diag_of_spectralType (mem_acSubspace_iff.1
      ((P.acSubspace 0).starProjection_apply_mem x)) (fsc := (P.scSubspace 0).starProjection x)
    hS hpp, add_comm, ← add_assoc, P.starProjection_add_starProjection_add_starProjection 0 x]

/-- The diagonal measure of the absolutely continuous component of `x` is the absolutely continuous
part of the diagonal measure of `x`. -/
theorem diag_starProjection_acSubspace [SigmaFinite ν] (x : H) :
    P.diag ((P.acSubspace ν).starProjection x) = ν.withDensity ((P.diag x).rnDeriv ν) := by
  obtain ⟨S, hS, hpp⟩ := mem_ppSubspace_iff.1 (P.ppSubspace.starProjection_apply_mem x)
  have hsc := mem_scSubspace_iff.1 ((P.scSubspace ν).starProjection_apply_mem x)
  rw [← P.withDensity_rnDeriv_diag_of_spectralType (mem_acSubspace_iff.1
      ((P.acSubspace ν).starProjection_apply_mem x)) hsc.1 hS hpp, add_comm, ← add_assoc,
    P.starProjection_add_starProjection_add_starProjection ν x]

/-- The diagonal measure of the singular continuous component of `x` is the singular continuous
part of the diagonal measure of `x`. -/
theorem diag_starProjection_scSubspace [SigmaFinite ν] (x : H) :
    P.diag ((P.scSubspace ν).starProjection x) = singularContinuousPart (P.diag x) ν := by
  obtain ⟨S, hS, hpp⟩ := mem_ppSubspace_iff.1 (P.ppSubspace.starProjection_apply_mem x)
  have hsc := mem_scSubspace_iff.1 ((P.scSubspace ν).starProjection_apply_mem x)
  have := hsc.2
  rw [← P.singularContinuousPart_diag_of_spectralType (mem_acSubspace_iff.1
      ((P.acSubspace ν).starProjection_apply_mem x)) hsc.1 hS hpp, add_comm, ← add_assoc,
    P.starProjection_add_starProjection_add_starProjection ν x]

/-- Every vector is of pure point type exactly when the other two subspaces are zero. -/
theorem ppSubspace_eq_top_iff :
    P.ppSubspace = ⊤ ↔ P.acSubspace ν = ⊥ ∧ P.scSubspace ν = ⊥ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hac, hsc⟩ ↦ ?_⟩
  · simpa [h] using P.isOrtho_ppSubspace_acSubspace ν
  · simpa [h] using P.isOrtho_ppSubspace_scSubspace ν
  · simpa [hac, hsc] using P.ppSubspace_sup_acSubspace_sup_scSubspace ν

/-- Every vector is of absolutely continuous type exactly when the other two subspaces are zero. -/
theorem acSubspace_eq_top_iff :
    P.acSubspace ν = ⊤ ↔ P.ppSubspace = ⊥ ∧ P.scSubspace ν = ⊥ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hpp, hsc⟩ ↦ ?_⟩
  · simpa [h] using P.isOrtho_ppSubspace_acSubspace ν
  · simpa [h] using P.isOrtho_acSubspace_scSubspace ν
  · simpa [hpp, hsc] using P.ppSubspace_sup_acSubspace_sup_scSubspace ν

omit [NullSingletonClass ν] in
/-- Every vector is of singular continuous type exactly when the other two subspaces are zero. -/
theorem scSubspace_eq_top_iff :
    P.scSubspace ν = ⊤ ↔ P.ppSubspace = ⊥ ∧ P.acSubspace ν = ⊥ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hpp, hac⟩ ↦ ?_⟩
  · simpa [h] using P.isOrtho_ppSubspace_scSubspace ν
  · simpa [h] using P.isOrtho_acSubspace_scSubspace ν
  · simpa [hpp, hac] using P.ppSubspace_sup_acSubspace_sup_scSubspace ν

end Decomposition

/-- **The spectral type decomposition on the real line.** For every projection-valued measure on
`ℝ`, the vectors whose diagonal measure is carried by a countable set, is absolutely continuous, or
is singular without point masses form three closed, pairwise orthogonal subspaces, invariant under
every spectral projection, whose sum is the whole space. No separability and no control measure is
assumed. -/
theorem exists_spectralType_decomposition (P : ProjValMeasure ℝ H) :
    ∃ Hpp Hac Hsc : Submodule ℂ H,
      (∀ x, x ∈ Hpp ↔ ∃ S : Set ℝ, S.Countable ∧ P.diag x Sᶜ = 0) ∧
      (∀ x, x ∈ Hac ↔ P.diag x ≪ volume) ∧
      (∀ x, x ∈ Hsc ↔ P.diag x ⟂ₘ volume ∧ ∀ t : ℝ, P.diag x {t} = 0) ∧
      IsClosed (Hpp : Set H) ∧ IsClosed (Hac : Set H) ∧ IsClosed (Hsc : Set H) ∧
      Hpp ⟂ Hac ∧ Hpp ⟂ Hsc ∧ Hac ⟂ Hsc ∧ Hpp ⊔ Hac ⊔ Hsc = ⊤ ∧
      ∀ (B : Set ℝ) (hB : MeasurableSet B) (x : H),
        (x ∈ Hpp → P.proj B hB x ∈ Hpp) ∧ (x ∈ Hac → P.proj B hB x ∈ Hac) ∧
          (x ∈ Hsc → P.proj B hB x ∈ Hsc) :=
  ⟨P.ppSubspace, P.acSubspace volume, P.scSubspace volume, fun _ ↦ mem_ppSubspace_iff,
    fun _ ↦ mem_acSubspace_iff,
    fun _ ↦ mem_scSubspace_iff.trans (and_congr_right' ⟨fun h ↦ h.measure_singleton, .mk⟩),
    P.isClosed_ppSubspace, P.isClosed_acSubspace _, P.isClosed_scSubspace _,
    P.isOrtho_ppSubspace_acSubspace _, P.isOrtho_ppSubspace_scSubspace _,
    P.isOrtho_acSubspace_scSubspace _, P.ppSubspace_sup_acSubspace_sup_scSubspace _,
    fun _ hB _ ↦ ⟨proj_apply_mem_ppSubspace hB, proj_apply_mem_acSubspace hB,
      proj_apply_mem_scSubspace hB⟩⟩

/-! ### The pure point subspace and the point projections -/

section Singleton

variable [MeasurableSingletonClass X]

/-- The range of `P({t})` lies in the pure point subspace. -/
theorem range_proj_singleton_le_ppSubspace (t : X) :
    (P.proj {t} (measurableSet_singleton t)).range ≤ P.ppSubspace := by
  rintro _ ⟨x, rfl⟩
  refine mem_ppSubspace_iff.2 ⟨{t}, countable_singleton t, ?_⟩
  rw [ContinuousLinearMap.coe_coe, P.diag_proj,
    restrict_apply (measurableSet_singleton t).compl, compl_inter_self, measure_empty]

/-- The pure point subspace is the closed span of the ranges of the point projections `P({t})`.
The union of these ranges is in general not a subspace. -/
theorem ppSubspace_eq_topologicalClosure_iSup :
    P.ppSubspace =
      (⨆ t : X, (P.proj {t} (measurableSet_singleton t)).range).topologicalClosure := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.topologicalClosure_minimal _
    (iSup_le P.range_proj_singleton_le_ppSubspace) P.isClosed_ppSubspace)
  obtain ⟨S, hS, hx⟩ := mem_ppSubspace_iff.1 hx
  -- Enumerate `S`; then `x = P(S) x` is the sum of the vectors `P({t}) x` for `t ∈ S`.
  have hx' := (P.proj_apply_eq_self_iff hS.measurableSet x).2 hx
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [← hx', P.proj_empty]
    exact zero_mem _
  obtain ⟨d, rfl⟩ := hS.exists_eq_range hne
  set f : ℕ → Set X := disjointed fun n ↦ {d n}
  have hf (n : ℕ) : MeasurableSet (f n) :=
    MeasurableSet.disjointed (fun n ↦ measurableSet_singleton (d n)) n
  have hsum := P.hasSum_proj_of_pairwise_disjoint hf (disjoint_disjointed _) x
  rw [P.proj_congr (by rw [iUnion_disjointed, iUnion_singleton_eq_range]) _ hS.measurableSet,
    hx'] at hsum
  refine mem_closure_of_tendsto hsum (.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦ ?_)
  exact Submodule.mem_iSup_of_mem (d n)
    (P.range_proj_mono (disjointed_subset _ n) (hf n) (measurableSet_singleton _) ⟨x, rfl⟩)

/-- **The pure point projection from a control measure.** If every diagonal measure of
`P` is absolutely continuous with respect to an s-finite measure `μ`, the pure point subspace is the
range of the spectral projection of the set of points of positive `μ`-mass. -/
theorem range_proj_positiveSingletons {μ : Measure X} [SFinite μ]
    (hμ : ∀ x : H, P.diag x ≪ μ) :
    (P.proj _ (measurableSet_positiveSingletons μ)).range = P.ppSubspace := by
  ext x
  rw [mem_range_proj_iff, mem_ppSubspace_iff]
  refine ⟨fun h ↦ ⟨_, countable_positiveSingletons μ, h⟩, fun ⟨S, hS, hx⟩ ↦ ?_⟩
  -- `μ` gives no mass to the points of the countable set `S` that are not atoms of `μ`.
  have hSD : μ (S ∩ (positiveSingletons μ)ᶜ) = 0 :=
    (measure_null_iff_singleton (hS.mono inter_subset_left)).2
      fun t ht ↦ not_not.1 ((mem_positiveSingletons_iff μ t).not.1 ht.2)
  refine measure_mono_null (fun t ht ↦ ?_) (measure_union_null hx (hμ x hSD))
  by_cases hts : t ∈ S
  · exact Or.inr ⟨hts, ht⟩
  · exact Or.inl hts

/-- **Type projections from a control measure.** If every diagonal measure of `P` is
absolutely continuous with respect to an s-finite measure `μ`, the pure point, absolutely continuous
and singular continuous subspaces are the ranges of the spectral projections of a measurable
partition of `X`. Such a measure exists when `H` is separable
(`TauCeti.ProjValMeasure.exists_isFiniteMeasure_ae_eq`). -/
theorem exists_range_proj_eq_of_absolutelyContinuous [NullSingletonClass ν] {μ : Measure X}
    [SFinite μ] (hμ : ∀ x : H, P.diag x ≪ μ) :
    ∃ (Bpp Bac Bsc : Set X) (hpp : MeasurableSet Bpp) (hac : MeasurableSet Bac)
      (hsc : MeasurableSet Bsc),
      Disjoint Bpp Bac ∧ Disjoint Bpp Bsc ∧ Disjoint Bac Bsc ∧ Bpp ∪ Bac ∪ Bsc = univ ∧
      (P.proj Bpp hpp).range = P.ppSubspace ∧ (P.proj Bac hac).range = P.acSubspace ν ∧
      (P.proj Bsc hsc).range = P.scSubspace ν := by
  have hDc := countable_positiveSingletons μ
  have hD := measurableSet_positiveSingletons μ
  set D := positiveSingletons μ
  -- On `N` the measure `μ` is absolutely continuous with respect to `ν`, and `Nᶜ` is `ν`-null.
  obtain ⟨M, hM, hνM, hacM⟩ := exists_measurableSet_null_restrict_compl_absolutelyContinuous μ ν
  obtain ⟨N, hN, rfl⟩ : ∃ N, MeasurableSet N ∧ Nᶜ = M := ⟨Mᶜ, hM.compl, compl_compl M⟩
  have hacN {B : Set X} (h : ν B = 0) : μ (B ∩ N) = 0 := by
    simpa [restrict_apply' hN] using hacM h
  refine ⟨D, N \ D, Nᶜ \ D, hD, hN.diff hD, hN.compl.diff hD, disjoint_sdiff_right,
    disjoint_sdiff_right, disjoint_compl_right.mono sdiff_subset sdiff_subset, ?_, ?_, ?_, ?_⟩
  · ext t
    by_cases t ∈ D <;> by_cases t ∈ N <;> simp [*]
  · exact P.range_proj_positiveSingletons hμ
  · ext x
    rw [mem_range_proj_iff, mem_acSubspace_iff]
    refine ⟨fun h ↦ .mk fun B _ hB ↦ ?_, fun h ↦ h ?_⟩
    · refine measure_mono_null (fun t ht ↦ ?_) (measure_union_null h (hμ x (hacN hB)))
      by_cases htN : t ∈ N \ D
      · exact Or.inr ⟨ht, htN.1⟩
      · exact Or.inl htN
    · rw [Set.compl_sdiff]
      exact measure_union_null (hDc.measure_zero ν) hνM
  · ext x
    rw [mem_range_proj_iff, mem_scSubspace_iff, Set.compl_sdiff, compl_compl,
      measure_union_null_iff]
    refine ⟨fun h ↦ ⟨⟨N, hN, h.2, hνM⟩, ⟨fun t ↦ ?_⟩⟩, fun h ↦ ⟨?_, ?_⟩⟩
    · by_cases ht : t ∈ D
      · exact measure_mono_null (singleton_subset_iff.2 ht) h.1
      · exact hμ x (not_not.1 ((mem_positiveSingletons_iff μ t).not.1 ht))
    · have := h.2
      exact hDc.measure_zero _
    · obtain ⟨T, -, hxT, hνT⟩ := h.1
      refine measure_mono_null (fun t ht ↦ ?_) (measure_union_null hxT (hμ x (hacN hνT)))
      by_cases htT : t ∈ T
      · exact Or.inl htT
      · exact Or.inr ⟨htT, ht⟩

end Singleton

/-! ### The support of `P` -/

/-- The support of a projection-valued measure is the union of its pure point, absolutely continuous
and singular continuous spectra. These sets can overlap. -/
theorem spectrumOf_true_eq_union [TopologicalSpace X] [MeasurableSingletonClass X] :
    P.spectrumOf (fun _ ↦ True) = P.ppSpectrum ∪ P.acSpectrum ν ∪ P.scSpectrum ν := by
  refine Subset.antisymm (fun t ht ↦ ?_) ?_
  · by_contra hn
    simp only [mem_union, not_or, mem_spectrumOf_iff, not_forall, not_exists, not_and, not_lt,
      nonpos_iff_eq_zero] at hn
    obtain ⟨⟨⟨U, hU, hpp⟩, V, hV, hac⟩, W, hW, hsc⟩ := hn
    obtain ⟨f, -, hf⟩ := mem_spectrumOf_iff.1 ht (U ∩ V ∩ W) (inter_mem (inter_mem hU hV) hW)
    refine hf.ne' ?_
    obtain ⟨y, hy, z, hz, w, hw, rfl⟩ := P.exists_add_add_eq ν f
    have hyU : P.diag y (U ∩ V ∩ W) = 0 :=
      measure_mono_null (inter_subset_left.trans inter_subset_left)
        (hpp _ (mem_ppSubspace_iff.1 hy))
    have hzV : P.diag z (U ∩ V ∩ W) = 0 :=
      measure_mono_null (inter_subset_left.trans inter_subset_right)
        (hac _ (mem_acSubspace_iff.1 hz))
    have hwW : P.diag w (U ∩ V ∩ W) = 0 :=
      measure_mono_null inter_subset_right (hsc _ (mem_scSubspace_iff.1 hw))
    have h0 : ((2 : ℝ≥0∞) • P.diag y + (2 : ℝ≥0∞) • P.diag z) (U ∩ V ∩ W) = 0 := by
      simp [hyU, hzV]
    have hyz := (P.diag_add_le y z).absolutelyContinuous h0
    exact (P.diag_add_le (y + z) w).absolutelyContinuous (by simp [hyz, hwW])
  · refine union_subset (union_subset ?_ ?_) ?_ <;>
    exact fun t ht ↦ mem_spectrumOf_iff.2 fun U hU ↦
      (mem_spectrumOf_iff.1 ht U hU).imp fun _ h ↦ ⟨trivial, h.2⟩

end ProjValMeasure
end TauCeti
