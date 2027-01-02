/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Analysis.Fredholm.Compression
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.InnerProductSpace.Polar.CompactPerturbation
import TauCeti.Analysis.InnerProductSpace.Spectral.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Spectral.FiniteRank
import TauCeti.Analysis.Normed.Operator.Compact.Composite
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Analysis.Normed.Operator.Spectrum
import TauCeti.Topology.Algebra.Indicator

/-!
# Essentially unitary compressions

The Fredholm picture of Kasparov `(ℂ, ℂ)`-cycles leads to projections `p` and `q` on the even and
odd Hilbert spaces and an operator `T` between them whose defects `T⋆ T - p` and `T T⋆ - q` are
compact. The integer invariant of the cycle is the Fredholm index of the compression of `T`
from the range of `p` to the range of `q`. In a homotopy the compact defects vary continuously in
norm, even when the projections and the operator do not. If the index is zero, `T` differs by
a compact operator from a partial isometry with initial projection `p` and final projection `q`.

For `T = q T p`, the kernels of the compression and its adjoint contribute eigenvectors at `-1`
to the two defects. Their other nonzero spectral contributions cancel because `T` intertwines the
defects. Taking spectral projections below a common cut in `(-1, 0)` thus expresses the index as
a difference of finite ranks. These ranks are locally constant as long as the cut avoids both
spectra. At index zero, a compact correction to an isomorphism of the ranges followed by polar
decomposition gives a partial isometry with initial projection `p` and final projection `q`.

## Main declarations

* `IsStarProjection.isClosed_range_compress_of_finiteDimensional_range_cfc_indicator` gives
  closed range from a single finite-dimensional spectral subspace of the first defect.
* `IsStarProjection.index_compress_eq_finrank_range_cfc_indicator_sub` computes the index
  from two finite-dimensional spectral subspaces.
* `Continuous.isLocallyConstant_index_compress_of_essentiallyUnitary`.
* `Continuous.isLocallyConstant_index_of_essentiallyUnitary`.
* The spectral formula, local constancy and index-zero perturbation apply over both real and
  complex Hilbert spaces.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Section 17.5, for the index description of
  Kasparov theory over the scalars.
* A. S. Mishchenko and A. T. Fomenko, *The index of elliptic operators over C⋆-algebras*, for the
  finite-dimensional reduction underlying the index calculation.
-/

public section

open ContinuousLinearMap Filter Set
open scoped Topology

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

namespace IsStarProjection

section Defects

variable [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

variable {p : H →L[𝕜] H} {q : K →L[𝕜] K} {T : H →L[𝕜] K}

/-- Suppose `p` is an orthogonal projection and `(T - q T) p` is compact. If the spectral
projection of `T⋆ T - p` for a set containing `-1` has finite rank and its indicator is
continuous on the spectrum, the compression has closed range. -/
theorem isClosed_range_compress_of_finiteDimensional_range_cfc_indicator (hp : IsStarProjection p)
    (hT : IsCompactOperator ((T - q ∘L T) ∘L p)) {Ω : Set ℝ} (h₁ : -1 ∈ Ω)
    (hf : ContinuousOn (Ω.indicator (1 : ℝ → ℝ)) (spectrum ℝ (adjoint T ∘L T - p)))
    (hP : FiniteDimensional 𝕜 (cfc (Ω.indicator (1 : ℝ → ℝ)) (adjoint T ∘L T - p)).range) :
    IsClosed ((compress p q T).range : Set q.range) := by
  set A := adjoint T ∘L T - p
  set P := cfc (Ω.indicator (1 : ℝ → ℝ)) A
  set B := cfc (Ωᶜ.indicator fun x : ℝ ↦ (1 + x)⁻¹) A
  have ha : IsSelfAdjoint A := T.isPositive_adjoint_comp_self.isSelfAdjoint.sub hp.isSelfAdjoint
  have hr : B ∘L (1 + A) = 1 - P := by
    have h := TauCeti.cfc_indicator_compl_inv_mul_cfc A (fun x : ℝ ↦ 1 + x)
      (fun x _ hx ↦ (neg_eq_of_add_eq_zero_right hx) ▸ h₁) hf (by fun_prop) ha
    rwa [cfc_add A (fun _ ↦ 1) (fun x : ℝ ↦ x), cfc_const_one ℝ A ha, cfc_id' ℝ A ha,
      mul_def] at h
  have hcomp : (1 + A) ∘L p = (adjoint T ∘L T) ∘L p := by
    rw [add_comp, one_def, id_comp, sub_comp, IsIdempotentElem.comp_self hp.isIdempotentElem]
    abel
  have hc : IsCompactOperator P :=
    LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hP)
  have hBp : ((B ∘L adjoint T) ∘L T) ∘L p = (1 - P) ∘L p := by
    rw [← hr]
    simp only [comp_assoc, hcomp]
  have hs : IsCompactOperator
      (compress p p ((B ∘L adjoint T) ∘L T) - 1 : p.range →L[𝕜] p.range) := by
    rw [← hp.isIdempotentElem.compress_comp_self, hBp, hp.isIdempotentElem.compress_comp_self,
      compress_sub, hp.isIdempotentElem.compress_one_eq_one, sub_sub_cancel_left]
    exact (hc.compress p p).neg
  apply (compress p q T).isClosed_range_of_isCompactOperator_comp_sub_one
    (S := compress q p (B ∘L adjoint T))
  rw [← sub_sub_sub_cancel_left _ _ (compress p p ((B ∘L adjoint T) ∘L T))]
  exact hs.sub (hp.isIdempotentElem.isCompactOperator_compress_comp_sub hp.isIdempotentElem
    (B ∘L adjoint T) ((hT.clm_comp (B ∘L adjoint T)).clm_comp p))

/-- The spectral subspace for a set containing `-1` and excluding `0` lies in the range of `p`
and contains the kernel there. Thus compressing `T` to it preserves the kernel dimension. -/
private theorem finrank_ker_compress_defect (hp : IsStarProjection p)
    (hTp : T ∘L p = T) (hqT : q ∘L T = T) {A : H →L[𝕜] H} (hA : A = adjoint T ∘L T - p)
    {Ω : Set ℝ} (h₁ : -1 ∈ Ω) (h₀ : 0 ∉ Ω)
    (hf : ContinuousOn (Ω.indicator (1 : ℝ → ℝ)) (spectrum ℝ A))
    {Q : K →L[𝕜] K} (hPQ : T ∘L cfc (Ω.indicator (1 : ℝ → ℝ)) A = Q ∘L T) :
    Module.finrank 𝕜 (compress (cfc (Ω.indicator (1 : ℝ → ℝ)) A) Q T).ker =
      Module.finrank 𝕜 (compress p q T).ker := by
  set f := Ω.indicator (1 : ℝ → ℝ)
  set P := cfc f A
  have hsa : IsSelfAdjoint A := hA.symm ▸
    T.isPositive_adjoint_comp_self.isSelfAdjoint.sub hp.isSelfAdjoint
  have hP : P * (1 - p) = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hpx : p (p x) = p x :=
      DFunLike.congr_fun (IsIdempotentElem.comp_self hp.isIdempotentElem) x
    have hTx : T (p x) = T x := DFunLike.congr_fun hTp x
    have hx : A ((1 - p) x) = 0 := by simp [hA, hpx, hTx]
    rw [mul_apply_eq_comp, hsa.cfc_apply_of_apply_eq_smul (μ := 0) f (by rw [hx]; simp) hf]
    simp [f, h₀]
  have hpP : p * P = P := by
    rw [mul_sub, mul_one, sub_eq_zero, eq_comm] at hP
    have hsaP : IsSelfAdjoint P := cfc_predicate _ _
    simpa only [star_mul, hsaP.star_eq, hp.isSelfAdjoint.star_eq] using congrArg star hP
  have h : P.range ⊓ T.ker = p.range ⊓ T.ker := by
    refine le_antisymm (inf_le_inf_right _ ?_) fun x hx ↦ ⟨⟨x, ?_⟩, hx.2⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨P y, DFunLike.congr_fun hpP y⟩
    · have hpx : p x = x := IsIdempotentElem.apply_coe_range hp.isIdempotentElem ⟨x, hx.1⟩
      have hTx : T x = 0 := hx.2
      have hx' : A x = ((-1 : ℝ) : 𝕜) • x := by simp [hA, hTx, hpx]
      rw [coe_coe, hsa.cfc_apply_of_apply_eq_smul (μ := -1) f hx' hf]
      simp [f, h₁]
  have hPi : IsIdempotentElem P := (TauCeti.isStarProjection_cfc_indicator A Ω).isIdempotentElem
  have hPT : P.range ⊓ (Q ∘L T).ker = P.range ⊓ T.ker := by
    rw [← hPQ]
    ext x
    simp only [Submodule.mem_inf]
    refine and_congr_right fun hx ↦ ?_
    have hPx : P x = x := IsIdempotentElem.apply_coe_range hPi ⟨x, hx⟩
    rw [LinearMap.mem_ker, LinearMap.mem_ker, coe_coe, coe_coe, comp_apply, hPx]
  rw [← Submodule.finrank_map_subtype_eq P.range, ← Submodule.finrank_map_subtype_eq p.range,
    ker_compress, ker_compress, hqT, Submodule.map_comap_subtype, Submodule.map_comap_subtype,
    hPT, h]

variable [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]

/-- **The index through spectral projections of the defects.** Let `p` and `q` be orthogonal
projections and `T = q T p`. Suppose `Ω` contains `-1`, excludes `0` and has indicator continuous
on the spectrum of `T⋆ T - p`. Continuity on the spectrum of `T T⋆ - q` follows since it can
add only the points `0` and `-1`. If both spectral projections have finite rank, the compression
index is the difference of their ranks. -/
theorem index_compress_eq_finrank_range_cfc_indicator_sub (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hT : q ∘L T ∘L p = T)
    {Ω : Set ℝ} (h₁ : -1 ∈ Ω) (h₀ : 0 ∉ Ω)
    (hf : ContinuousOn (Ω.indicator (1 : ℝ → ℝ)) (spectrum ℝ (adjoint T ∘L T - p)))
    (hP : FiniteDimensional 𝕜 (cfc (Ω.indicator (1 : ℝ → ℝ)) (adjoint T ∘L T - p)).range)
    (hQ : FiniteDimensional 𝕜 (cfc (Ω.indicator (1 : ℝ → ℝ)) (T ∘L adjoint T - q)).range) :
    (compress p q T).index =
      Module.finrank 𝕜 (cfc (Ω.indicator (1 : ℝ → ℝ)) (adjoint T ∘L T - p)).range -
        (Module.finrank 𝕜 (cfc (Ω.indicator (1 : ℝ → ℝ)) (T ∘L adjoint T - q)).range : ℤ) := by
  have hTp : T ∘L p = T := by
    rw [← hT, comp_assoc, comp_assoc, IsIdempotentElem.comp_self hp.isIdempotentElem]
  have hqT : q ∘L T = T := by
    rw [← hT, ← comp_assoc, IsIdempotentElem.comp_self hq.isIdempotentElem]
  have hTq : adjoint T ∘L q = adjoint T := by
    simpa only [adjoint_comp, hq.isSelfAdjoint.adjoint_eq] using congrArg adjoint hqT
  have hpT : p ∘L adjoint T = adjoint T := by
    simpa only [adjoint_comp, hp.isSelfAdjoint.adjoint_eq] using congrArg adjoint hTp
  set A := adjoint T ∘L T - p
  set B := T ∘L adjoint T - q
  set P := cfc (Ω.indicator (1 : ℝ → ℝ)) A
  set Q := cfc (Ω.indicator (1 : ℝ → ℝ)) B
  have hAB : T ∘L A = B ∘L T := by simp only [A, B, comp_sub, sub_comp, comp_assoc, hTp, hqT]
  have ha : IsSelfAdjoint A := T.isPositive_adjoint_comp_self.isSelfAdjoint.sub hp.isSelfAdjoint
  have hb : IsSelfAdjoint B := T.isPositive_self_comp_adjoint.isSelfAdjoint.sub hq.isSelfAdjoint
  have hBA : adjoint T ∘L B = A ∘L adjoint T := by
    simpa only [adjoint_comp, ha.adjoint_eq, hb.adjoint_eq] using congrArg adjoint hAB.symm
  have hg : ContinuousOn (Ω.indicator (1 : ℝ → ℝ)) (spectrum ℝ B) := by
    have hs := T.spectrum_subset_union_spectrum_sub_comp (adjoint T) hAB hBA
    rw [show B - T ∘L adjoint T = -q by unfold B; abel] at hs
    have hfin : (spectrum ℝ (-q)).Finite := by
      rw [← spectrum.neg_eq]
      exact (hq.isIdempotentElem.finite_spectrum ℝ).neg
    have hc := (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) A).isClosed
    refine (hf.union_of_isClosed (hfin.continuousOn _) hc hfin.isClosed).mono ?_
    simp only [← spectrum.preimage_algebraMap (R := ℝ) 𝕜, ← Set.preimage_union]
    exact Set.preimage_mono hs
  have hPQ : T ∘L P = Q ∘L T := T.comp_cfc_eq_cfc_comp_of_isSelfAdjoint hAB _ hf hg ha hb
  have hQP := (adjoint T).comp_cfc_eq_cfc_comp_of_isSelfAdjoint hBA _ hg hf hb ha
  have hP' : IsStarProjection P := TauCeti.isStarProjection_cfc_indicator A Ω
  have hQ' : IsStarProjection Q := TauCeti.isStarProjection_cfc_indicator B Ω
  have hc := hp.isClosed_range_compress_of_finiteDimensional_range_cfc_indicator (q := q)
    (T := T) (by rw [hqT, sub_self, zero_comp]; exact isCompactOperator_zero) h₁ hf hP
  have hcPQ : IsClosed ((compress P Q T).range : Set Q.range) :=
    Submodule.isClosed_of_finiteDimensional _
  rw [hp.index_compress_eq_finrank_sub_finrank hq hc,
    ← finrank_ker_compress_defect hp hTp hqT rfl h₁ h₀ hf hPQ,
    ← finrank_ker_compress_defect hq hTq hpT (A := B) (by rw [adjoint_adjoint]) h₁ h₀ hg hQP,
    ← hP'.index_compress_eq_finrank_sub_finrank hQ' hcPQ,
    ContinuousLinearMap.index_eq_of_finiteDimensional]

end Defects

end IsStarProjection

namespace Continuous

variable {X : Type*} [TopologicalSpace X]

/-- **The index of an essentially unitary compression is locally constant.** Let `p t`, `q t` be
orthogonal projections and `T t = q t T t p t` operators between real or complex Hilbert spaces.
If `T⋆ T - p` and `T T⋆ - q` are compact and norm-continuous in `t`, the index of the compression
of `T t` from the range of `p t` to the range of `q t` is locally constant. -/
theorem isLocallyConstant_index_compress_of_essentiallyUnitary
    {p : X → H →L[𝕜] H} {q : X → K →L[𝕜] K} {T : X → H →L[𝕜] K}
    (hKc : Continuous fun t ↦ adjoint (T t) ∘L T t - p t)
    (hLc : Continuous fun t ↦ T t ∘L adjoint (T t) - q t)
    (hp : ∀ t, IsStarProjection (p t)) (hq : ∀ t, IsStarProjection (q t))
    (hT : ∀ t, q t ∘L T t ∘L p t = T t)
    (hK : ∀ t, IsCompactOperator (adjoint (T t) ∘L T t - p t))
    (hL : ∀ t, IsCompactOperator (T t ∘L adjoint (T t) - q t)) :
    IsLocallyConstant fun t ↦ (compress (p t) (q t) (T t)).index := by
  let := NormedAlgebra.restrictScalars ℝ 𝕜 (H →L[𝕜] H)
  let := NormedAlgebra.restrictScalars ℝ 𝕜 (K →L[𝕜] K)
  have : IsScalarTower ℝ 𝕜 (H →L[𝕜] H) := IsScalarTower.restrictScalars ℝ 𝕜 _
  have : IsScalarTower ℝ 𝕜 (K →L[𝕜] K) := IsScalarTower.restrictScalars ℝ 𝕜 _
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t₀ ↦ ?_
  have hs := ((hK t₀).finite_spectrum_norm_ge_of_isScalarTower (R := ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).union
    ((hL t₀).finite_spectrum_norm_ge_of_isScalarTower (R := ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨c, hc, hcs⟩ := (Ioo_infinite (by norm_num : (-1 : ℝ) < -(1 / 2))).exists_notMem_finset
    hs.toFinset
  rw [hs.mem_toFinset] at hcs
  have hnorm : 1 / 2 ≤ ‖c‖ := by
    rw [Real.norm_eq_abs]
    exact (le_neg.mpr hc.2.le).trans (neg_le_abs c)
  have hA : Disjoint (frontier (Iic c)) (spectrum ℝ (adjoint (T t₀) ∘L T t₀ - p t₀)) :=
    Disjoint.mono_left (frontier_Iic_subset c) <|
      Set.disjoint_singleton_left.mpr fun hx ↦ hcs (.inl ⟨hx, hnorm⟩)
  have hB : Disjoint (frontier (Iic c)) (spectrum ℝ (T t₀ ∘L adjoint (T t₀) - q t₀)) :=
    Disjoint.mono_left (frontier_Iic_subset c) <|
      Set.disjoint_singleton_left.mpr fun hx ↦ hcs (.inr ⟨hx, hnorm⟩)
  have h₁ : -1 ∈ Iic c := hc.1.le
  have h₀ : 0 ∉ Iic c := not_le.mpr (hc.2.trans (by norm_num))
  have formula (t : X)
      (hf : ContinuousOn ((Iic c).indicator (1 : ℝ → ℝ))
        (spectrum ℝ (adjoint (T t) ∘L T t - p t))) :=
    (hp t).index_compress_eq_finrank_range_cfc_indicator_sub (hq t) (hT t)
      h₁ h₀ hf
      ((hK t).finiteDimensional_range_cfc_indicator h₀)
      ((hL t).finiteDimensional_range_cfc_indicator h₀)
  filter_upwards [
    hKc.continuousAt.eventually_continuousOn_indicator_and_finrank_range_cfc_indicator_eq
      (.of_forall fun t ↦ (T t).isPositive_adjoint_comp_self.isSelfAdjoint.sub
        (hp t).isSelfAdjoint) hA,
    hLc.continuousAt.eventually_continuousOn_indicator_and_finrank_range_cfc_indicator_eq
      (.of_forall fun t ↦ (T t).isPositive_self_comp_adjoint.isSelfAdjoint.sub
        (hq t).isSelfAdjoint) hB]
    with t ⟨hf, he⟩ ⟨_, he'⟩
  rw [formula t hf, formula t₀
    (continuousOn_const.continuousOn_indicator_of_disjoint_frontier hA), he, he']

/-- If `W⋆ W - 1` and `W W⋆ - 1` are compact and norm-continuous in the parameter, the index of
`W` is locally constant. The family `W` itself need not be continuous. -/
theorem isLocallyConstant_index_of_essentiallyUnitary {W : X → H →L[𝕜] K}
    (hKc : Continuous fun t ↦ adjoint (W t) ∘L W t - 1)
    (hLc : Continuous fun t ↦ W t ∘L adjoint (W t) - 1)
    (hK : ∀ t, IsCompactOperator (adjoint (W t) ∘L W t - 1 : H →L[𝕜] H))
    (hL : ∀ t, IsCompactOperator (W t ∘L adjoint (W t) - 1 : K →L[𝕜] K)) :
    IsLocallyConstant fun t ↦ (W t).index := by
  simpa only [index_compress_one_one] using
    hKc.isLocallyConstant_index_compress_of_essentiallyUnitary hLc (p := fun _ ↦ 1)
      (q := fun _ ↦ 1) (T := W) (fun _ ↦ .one _) (fun _ ↦ .one _) (fun _ ↦ by simp [one_def]) hK hL

end Continuous

namespace IsStarProjection

/-- **An essentially unitary compression of index zero.** Let `p` and `q` be orthogonal
projections on real or complex Hilbert spaces, with `T⋆ T - p` and `T T⋆ - q` compact. If the
compression of `T` has index zero, then `T` differs by a compact operator from a partial
isometry with initial projection `p` and final projection `q`. -/
theorem
 exists_adjoint_comp_self_eq_and_comp_adjoint_eq_and_isCompactOperator_sub_of_index_compress_eq_zero
    {p : H →L[𝕜] H} {q : K →L[𝕜] K} {T : H →L[𝕜] K}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hK : IsCompactOperator (adjoint T ∘L T - p))
    (hL : IsCompactOperator (T ∘L adjoint T - q)) (h0 : (compress p q T).index = 0) :
    ∃ u : H →L[𝕜] K, adjoint u ∘L u = p ∧ u ∘L adjoint u = q ∧ IsCompactOperator (u - T) := by
  have hTp := hK.comp_one_sub_of_adjoint_comp_self_sub
    (by rw [IsIdempotentElem.comp_self hp.isIdempotentElem, sub_self]; exact isCompactOperator_zero)
  have hqT : IsCompactOperator ((1 - q) ∘L T) := by
    rw [← isCompactOperator_adjoint_iff, adjoint_comp, hq.one_sub.isSelfAdjoint.adjoint_eq]
    apply IsCompactOperator.comp_one_sub_of_adjoint_comp_self_sub _ (by
      rw [IsIdempotentElem.comp_self hq.isIdempotentElem, sub_self]
      exact isCompactOperator_zero)
    rwa [adjoint_adjoint]
  have hc : IsCompactOperator (T - q ∘L T ∘L p) := by
    rw [← sub_add_sub_cancel T (q ∘L T) (q ∘L T ∘L p), ← comp_sub]
    rw [sub_comp, one_def, id_comp] at hqT
    rw [comp_sub, one_def, comp_id] at hTp
    exact hqT.add (hTp.clm_comp q)
  have hF := hp.isIdempotentElem.isFredholm_compress_of_isCompactOperator_comp_sub
    hq.isIdempotentElem hK hL
  obtain ⟨S, hker, hrange, hS⟩ :=
    hF.exists_ker_eq_and_range_eq_and_isCompactOperator_sub_of_index_compress_eq_zero h0
  have hST : IsCompactOperator (S - T) := by
    rw [← sub_sub_sub_cancel_right S T (q ∘L T ∘L p)]
    exact hS.sub hc
  have hS' : IsCompactOperator (adjoint S ∘L S - p) := by
    rw [← sub_add_sub_cancel _ (adjoint T ∘L T) p]
    have hgram : IsCompactOperator (adjoint S ∘L S - adjoint T ∘L T) := by
      simpa only [map_sub, add_sub_cancel] using
        isCompactOperator_comp_sub_comp (adjoint T) T hST hST.adjoint
    exact hgram.add hK
  have hcl : S.range.topologicalClosure = q.range := by
    rw [hrange, hq.isIdempotentElem.isClosed_range.submodule_topologicalClosure_eq]
  obtain ⟨u, hu₀, hu₁, huS⟩ :=
    hp.exists_adjoint_comp_self_eq_and_comp_adjoint_eq_and_isCompactOperator_sub hq hker hcl hS'
  refine ⟨u, hu₀, hu₁, ?_⟩
  rw [← sub_add_sub_cancel u S T]
  exact huS.add hST

end IsStarProjection
