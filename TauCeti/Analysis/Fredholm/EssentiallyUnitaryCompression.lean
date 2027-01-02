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
import TauCeti.Analysis.Normed.Algebra.Spectrum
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
from the range of `p` to the range of `q`. On fixed Hilbert spaces this index is locally constant
for families with `T(t) = q(t) T(t) p(t)` whose two compact defects vary continuously in norm; the
projections and the operator themselves need not vary continuously. If the index is zero, `T`
differs by a compact operator from a partial isometry with initial projection `p` and final
projection `q`.

For `T = q T p`, the kernels of the compression and its adjoint contribute eigenvectors at `-1`
to the two defects. Their other nonzero spectral contributions cancel because `T` intertwines the
defects. Taking spectral projections below a common cut in `(-1, 0)` thus expresses the index as
a difference of finite ranks. A cut avoiding the spectrum of the first defect also avoids that of
the second, which adds at most `0` and `-1`. Near a parameter where both defects are compact and
norm-continuous, such a cut keeps both ranks constant. At index zero, a compact correction to an
isomorphism of the ranges followed by polar decomposition gives a partial isometry with initial
projection `p` and final projection `q`.

## Main declarations

* `IsStarProjection.isClosed_range_and_finiteDimensional_ker_compress` gives closed range and a
  finite-dimensional kernel when `T⋆ (T - q T) p` is compact and the spectral subspace of the
  first defect for a cut containing `-1`, with indicator continuous on its spectrum, is
  finite-dimensional.
* `IsStarProjection.index_compress_eq_finrank_range_cfc_indicator_sub` computes the index of the
  compression of `T = q T p` from the two finite-dimensional spectral subspaces for a cut
  containing `-1` and excluding `0`, with indicator continuous on the spectrum of the first defect.
* `ContinuousAt.eventually_index_compress_eq_of_essentiallyUnitary`: the index is constant near a
  parameter at which both defects are compact and norm-continuous.
* `Continuous.isLocallyConstant_index_compress_of_essentiallyUnitary` and
  `Continuous.isLocallyConstant_index_of_essentiallyUnitary`: local constancy for families with
  compact, norm-continuous defects.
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

/-- Suppose `p` is an orthogonal projection and `T⋆ (T - q T) p` is compact. If the spectral
projection of `T⋆ T - p` for a set containing `-1` has finite rank and its indicator is
continuous on the spectrum, the compression has closed range and finite-dimensional kernel. -/
theorem isClosed_range_and_finiteDimensional_ker_compress (hp : IsStarProjection p)
    (hT : IsCompactOperator (adjoint T ∘L ((T - q ∘L T) ∘L p))) {Ω : Set ℝ} (h₁ : -1 ∈ Ω)
    (hf : ContinuousOn (Ω.indicator (1 : ℝ → ℝ)) (spectrum ℝ (adjoint T ∘L T - p)))
    (hP : FiniteDimensional 𝕜 (cfc (Ω.indicator (1 : ℝ → ℝ)) (adjoint T ∘L T - p)).range) :
    IsClosed ((compress p q T).range : Set q.range) ∧
      FiniteDimensional 𝕜 (compress p q T).ker := by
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
    have h := congrArg (compress p p) hBp
    simp only [hp.isIdempotentElem.compress_comp_self] at h
    rw [h, compress_sub, hp.isIdempotentElem.compress_one_eq_one, sub_sub_cancel_left]
    exact (hc.compress p p).neg
  -- `compress q p (B T⋆)` is a left parametrix of the compression modulo compact operators.
  have hST : IsCompactOperator
      (compress q p (B ∘L adjoint T) ∘L compress p q T - 1 : p.range →L[𝕜] p.range) := by
    rw [← sub_sub_sub_cancel_left _ _ (compress p p ((B ∘L adjoint T) ∘L T))]
    exact hs.sub (hp.isIdempotentElem.isCompactOperator_compress_comp_sub hp.isIdempotentElem
      (B ∘L adjoint T) (by simpa only [comp_assoc, ← coe_comp] using hT.clm_comp (p ∘L B)))
  exact ⟨(compress p q T).isClosed_range_of_isCompactOperator_comp_sub_one hST,
    (compress p q T).finiteDimensional_ker_of_isCompactOperator_comp_sub_one hST⟩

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
    have hpx : p (p x) = p x := by
      simpa only [comp_apply] using
        DFunLike.congr_fun (IsIdempotentElem.comp_self hp.isIdempotentElem) x
    have hTx : T (p x) = T x := by simpa only [comp_apply] using DFunLike.congr_fun hTp x
    have hx : A ((1 - p) x) = 0 := by simp [hA, hpx, hTx]
    rw [mul_apply_eq_comp, hsa.cfc_apply_of_apply_eq_smul (μ := 0) f (by rw [hx]; simp) hf]
    simp [f, h₀]
  have hpP : p * P = P := by
    rw [mul_sub, mul_one, sub_eq_zero, eq_comm] at hP
    have hsaP : IsSelfAdjoint P := cfc_predicate _ _
    simpa only [star_mul, hsaP.star_eq, hp.isSelfAdjoint.star_eq] using congrArg star hP
  have h : P.range ⊓ T.ker = p.range ⊓ T.ker := by
    refine le_antisymm (inf_le_inf_right _ ?_) fun x hx ↦ ⟨LinearMap.mem_range.mpr ⟨x, ?_⟩, hx.2⟩
    · intro _ hx
      obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
      exact LinearMap.mem_range.mpr ⟨P y, by
        simpa only [coe_coe, mul_apply_eq_comp] using DFunLike.congr_fun hpP y⟩
    · have hpx : p x = x := IsIdempotentElem.apply_coe_range hp.isIdempotentElem ⟨x, hx.1⟩
      have hTx : T x = 0 := by simpa only [coe_coe] using LinearMap.mem_ker.mp hx.2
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
  -- Both kernels, mapped into the ambient space, are `P.range ⊓ T.ker = p.range ⊓ T.ker`.
  calc Module.finrank 𝕜 (compress P Q T).ker
      = Module.finrank 𝕜 ((compress P Q T).ker.map P.range.subtype) :=
        (Submodule.finrank_map_subtype_eq _ _).symm
    _ = Module.finrank 𝕜 (P.range ⊓ (Q ∘L T).ker : Submodule 𝕜 H) := by
        rw [ker_compress, Submodule.map_comap_subtype]
    _ = Module.finrank 𝕜 (p.range ⊓ (q ∘L T).ker : Submodule 𝕜 H) := by rw [hPT, h, hqT]
    _ = Module.finrank 𝕜 ((compress p q T).ker.map p.range.subtype) := by
        rw [ker_compress, Submodule.map_comap_subtype]
    _ = Module.finrank 𝕜 (compress p q T).ker := Submodule.finrank_map_subtype_eq _ _

variable [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]

/-- For `T = q T p` the spectrum of `T T⋆ - q` adds at most `0` and `-1` to that of `T⋆ T - p`:
`T` and `T⋆` intertwine the two defects, and the second defect minus `T T⋆` is `-q`. -/
private theorem spectrum_comp_adjoint_sub_subset (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hT : q ∘L T ∘L p = T) :
    spectrum ℝ (T ∘L adjoint T - q) ⊆ spectrum ℝ (adjoint T ∘L T - p) ∪ {0, -1} := by
  have hTp : T ∘L p = T := by
    rw [← hT, comp_assoc, comp_assoc, IsIdempotentElem.comp_self hp.isIdempotentElem]
  have hqT : q ∘L T = T := by
    rw [← hT, ← comp_assoc, IsIdempotentElem.comp_self hq.isIdempotentElem]
  have hTq : adjoint T ∘L q = adjoint T := by
    simpa only [adjoint_comp, hq.isSelfAdjoint.adjoint_eq] using congrArg adjoint hqT
  have hpT : p ∘L adjoint T = adjoint T := by
    simpa only [adjoint_comp, hp.isSelfAdjoint.adjoint_eq] using congrArg adjoint hTp
  have hAB : T ∘L (adjoint T ∘L T - p) = (T ∘L adjoint T - q) ∘L T := by
    simp only [comp_sub, sub_comp, comp_assoc, hTp, hqT]
  have hBA : adjoint T ∘L (T ∘L adjoint T - q) = (adjoint T ∘L T - p) ∘L adjoint T := by
    simp only [comp_sub, sub_comp, comp_assoc, hTq, hpT]
  have hs := T.spectrum_subset_union_spectrum_sub_comp (R := ℝ) (adjoint T) hAB hBA
  rw [show T ∘L adjoint T - q - T ∘L adjoint T = -q by abel, ← spectrum.neg_eq] at hs
  refine hs.trans (Set.union_subset_union_right _ fun x hx ↦ ?_)
  have h := hq.isIdempotentElem.spectrum_subset ℝ (Set.mem_neg.mp hx)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_eq_zero] at h ⊢
  rcases h with h | h
  · exact .inl h
  · exact .inr (by linarith)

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
    have hfin : ({0, -1} : Set ℝ).Finite := Set.toFinite _
    have hc := (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) A).isClosed
    exact (hf.union_of_isClosed (hfin.continuousOn _) hc hfin.isClosed).mono
      (spectrum_comp_adjoint_sub_subset hp hq hT)
  have hPQ : T ∘L P = Q ∘L T := T.comp_cfc_eq_cfc_comp_of_isSelfAdjoint hAB _ hf hg ha hb
  have hQP := (adjoint T).comp_cfc_eq_cfc_comp_of_isSelfAdjoint hBA _ hg hf hb ha
  have hP' : IsStarProjection P := TauCeti.isStarProjection_cfc_indicator A Ω
  have hQ' : IsStarProjection Q := TauCeti.isStarProjection_cfc_indicator B Ω
  have hc := (hp.isClosed_range_and_finiteDimensional_ker_compress (q := q) (T := T)
    (by rw [hqT, sub_self, zero_comp, comp_zero]; exact isCompactOperator_zero) h₁ hf hP).1
  have hcPQ : IsClosed ((compress P Q T).range : Set Q.range) :=
    Submodule.isClosed_of_finiteDimensional _
  -- Both compressions have the same kernels, so the same index, and the compression between the
  -- finite-dimensional spectral subspaces has index the difference of their dimensions.
  calc (compress p q T).index
      = Module.finrank 𝕜 (compress p q T).ker -
          (Module.finrank 𝕜 (compress q p (adjoint T)).ker : ℤ) :=
        hp.index_compress_eq_finrank_sub_finrank hq hc
    _ = Module.finrank 𝕜 (compress P Q T).ker -
          (Module.finrank 𝕜 (compress Q P (adjoint T)).ker : ℤ) := by
        rw [finrank_ker_compress_defect hp hTp hqT rfl h₁ h₀ hf hPQ,
          finrank_ker_compress_defect hq hTq hpT (A := B) (by rw [adjoint_adjoint]) h₁ h₀ hg hQP]
    _ = (compress P Q T).index := (hP'.index_compress_eq_finrank_sub_finrank hQ' hcPQ).symm
    _ = _ := ContinuousLinearMap.index_eq_of_finiteDimensional _

end Defects

end IsStarProjection

namespace ContinuousAt

variable {X : Type*} [TopologicalSpace X]

/-- **The index of an essentially unitary compression near a point.** Let `p t`, `q t` be
orthogonal projections and `T t = q t T t p t` near `t₀`, for operators between real or complex
Hilbert spaces. If `T⋆ T - p` and `T T⋆ - q` are norm-continuous at `t₀` and compact at `t₀`, the
index of the compression of `T t` from the range of `p t` to the range of `q t` is constant near
`t₀`. -/
theorem eventually_index_compress_eq_of_essentiallyUnitary
    {p : X → H →L[𝕜] H} {q : X → K →L[𝕜] K} {T : X → H →L[𝕜] K} {t₀ : X}
    (hKc : ContinuousAt (fun t ↦ adjoint (T t) ∘L T t - p t) t₀)
    (hLc : ContinuousAt (fun t ↦ T t ∘L adjoint (T t) - q t) t₀)
    (hp : ∀ᶠ t in 𝓝 t₀, IsStarProjection (p t)) (hq : ∀ᶠ t in 𝓝 t₀, IsStarProjection (q t))
    (hT : ∀ᶠ t in 𝓝 t₀, q t ∘L T t ∘L p t = T t)
    (hK : IsCompactOperator (adjoint (T t₀) ∘L T t₀ - p t₀))
    (hL : IsCompactOperator (T t₀ ∘L adjoint (T t₀) - q t₀)) :
    ∀ᶠ t in 𝓝 t₀, (compress (p t) (q t) (T t)).index = (compress (p t₀) (q t₀) (T t₀)).index := by
  let := NormedAlgebra.restrictScalars ℝ 𝕜 (H →L[𝕜] H)
  let := NormedAlgebra.restrictScalars ℝ 𝕜 (K →L[𝕜] K)
  have : IsScalarTower ℝ 𝕜 (H →L[𝕜] H) := IsScalarTower.restrictScalars ℝ 𝕜 _
  have : IsScalarTower ℝ 𝕜 (K →L[𝕜] K) := IsScalarTower.restrictScalars ℝ 𝕜 _
  -- A cut `c ∈ (-1, -1/2)` avoiding the finitely many large spectral values of the first defect
  -- at `t₀` also avoids the spectrum of the second defect there.
  have hs := hK.finite_spectrum_norm_ge_of_isScalarTower (R := ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨c, hc, hcs⟩ := (Ioo_infinite (by norm_num : (-1 : ℝ) < -(1 / 2))).exists_notMem_finset
    hs.toFinset
  rw [hs.mem_toFinset] at hcs
  have hnorm : 1 / 2 ≤ ‖c‖ := by
    rw [Real.norm_eq_abs]
    exact (le_neg.mpr hc.2.le).trans (neg_le_abs c)
  have hcA : c ∉ spectrum ℝ (adjoint (T t₀) ∘L T t₀ - p t₀) := fun hx ↦ hcs ⟨hx, hnorm⟩
  have hcB : c ∉ spectrum ℝ (T t₀ ∘L adjoint (T t₀) - q t₀) := fun hx ↦ by
    rcases IsStarProjection.spectrum_comp_adjoint_sub_subset hp.self_of_nhds hq.self_of_nhds
      hT.self_of_nhds hx with h | h
    · exact hcA h
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl <;> norm_num at hc
  have hA : Disjoint (frontier (Iic c)) (spectrum ℝ (adjoint (T t₀) ∘L T t₀ - p t₀)) :=
    Disjoint.mono_left (frontier_Iic_subset c) (Set.disjoint_singleton_left.mpr hcA)
  have hB : Disjoint (frontier (Iic c)) (spectrum ℝ (T t₀ ∘L adjoint (T t₀) - q t₀)) :=
    Disjoint.mono_left (frontier_Iic_subset c) (Set.disjoint_singleton_left.mpr hcB)
  have h₁ : -1 ∈ Iic c := hc.1.le
  have h₀ : 0 ∉ Iic c := not_le.mpr (hc.2.trans (by norm_num))
  have hsaA : ∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (adjoint (T t) ∘L T t - p t) :=
    hp.mono fun t ht ↦ (T t).isPositive_adjoint_comp_self.isSelfAdjoint.sub ht.isSelfAdjoint
  have hsaB : ∀ᶠ t in 𝓝 t₀, IsSelfAdjoint (T t ∘L adjoint (T t) - q t) :=
    hq.mono fun t ht ↦ (T t).isPositive_self_comp_adjoint.isSelfAdjoint.sub ht.isSelfAdjoint
  have hP₀ := hK.finiteDimensional_range_cfc_indicator h₀
  have hQ₀ := hL.finiteDimensional_range_cfc_indicator h₀
  -- Near `t₀` the cut still avoids the first spectrum, and both spectral ranks are unchanged.
  filter_upwards [hp, hq, hT,
    hKc.eventually (spectrum.eventually_disjoint_of_isClosed isClosed_frontier hA),
    (tendsto_nhdsWithin_iff.mpr ⟨hKc, hsaA⟩).eventually
      (hsaA.self_of_nhds.eventually_rank_range_cfc_indicator_eq hA),
    (tendsto_nhdsWithin_iff.mpr ⟨hLc, hsaB⟩).eventually
      (hsaB.self_of_nhds.eventually_rank_range_cfc_indicator_eq hB)]
    with t hpt hqt hTt hdisj hrA hrB
  have hfA := Module.finrank_eq_of_rank_eq (hrA.trans (Module.finrank_eq_rank 𝕜 _).symm)
  have hfB := Module.finrank_eq_of_rank_eq (hrB.trans (Module.finrank_eq_rank 𝕜 _).symm)
  rw [hpt.index_compress_eq_finrank_range_cfc_indicator_sub hqt hTt h₁ h₀
      (continuousOn_const.continuousOn_indicator_of_disjoint_frontier hdisj)
      (Module.rank_lt_aleph0_iff.mp (by rw [hrA]; exact Module.rank_lt_aleph0_iff.mpr hP₀))
      (Module.rank_lt_aleph0_iff.mp (by rw [hrB]; exact Module.rank_lt_aleph0_iff.mpr hQ₀)),
    hp.self_of_nhds.index_compress_eq_finrank_range_cfc_indicator_sub hq.self_of_nhds
      hT.self_of_nhds h₁ h₀ (continuousOn_const.continuousOn_indicator_of_disjoint_frontier hA)
      hP₀ hQ₀, hfA, hfB]

end ContinuousAt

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
    IsLocallyConstant fun t ↦ (compress (p t) (q t) (T t)).index :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun t₀ ↦
    hKc.continuousAt.eventually_index_compress_eq_of_essentiallyUnitary hLc.continuousAt
      (.of_forall hp) (.of_forall hq) (.of_forall hT) (hK t₀) (hL t₀)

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
