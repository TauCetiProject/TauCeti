/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Frame.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Unitary symplectic normal frames of pseudoholomorphic submanifolds

Let `σ` be a two-form on a manifold `N` with a compatible almost complex structure `J`, and let
`f : M → N` be a pseudoholomorphic embedding. Its image is a symplectic submanifold
(`TauCeti.SmoothTwoForm.Compatible.hasSymplecticTangentImages_of_isPseudoholomorphic`), so every
class `e` in the quotient normal space `T_(f x) N / T_x M` has a unique representative `r`
orthogonal to the submanifold. When `e` is a nowhere vanishing smooth normal field, `σ(r, J r)` is
positive, and `v = r / √σ(r, J r)` is a smooth normal field for which `(v, J v)` is a symplectic
normal frame with `σ(v, J v) = 1`
(`TauCeti.SmoothEmbedding.exists_isNormalFrame_of_isPseudoholomorphic`). When the submanifold has
codimension two this is a unitary frame of its normal line.

## Main results

* `TauCeti.SmoothTwoForm.Compatible.hasSymplecticTangentImages_of_isPseudoholomorphic`:
  pseudoholomorphic immersions have symplectic image.
* `TauCeti.SmoothEmbedding.exists_isNormalFrame_of_isPseudoholomorphic`: the unitary normal frame
  `(v, J v)` defined by a nowhere vanishing normal field.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 2.1 (compatible structures and symplectic images).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.4 (symplectic normal bundles).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E V H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N]
  {σ : SmoothTwoForm I' N} {j : SmoothAlmostComplexStructure I M}
  {J : SmoothAlmostComplexStructure I' N}

/-- **Pseudoholomorphic immersions are symplectic.** For a compatible pair `(σ, J)`, the images of
the differential of a smooth pseudoholomorphic immersion are symplectic subspaces. -/
theorem SmoothTwoForm.Compatible.hasSymplecticTangentImages_of_isPseudoholomorphic
    (hσ : σ.Compatible J) {f : M → N} (hf : ContMDiff I I' ∞ f) (hJ : IsPseudoholomorphic j J f)
    (hinj : ∀ x, Function.Injective (mfderiv I I' f x)) :
    hσ.isNondegenerate.HasSymplecticTangentImages I f :=
  ((SmoothTwoForm.IsNondegenerate.isNondegenerate_mpullback_iff hf).1
    (hσ.mpullback hf hJ hinj).isNondegenerate).1

namespace SmoothEmbedding

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Unitary symplectic normal frames.** Let `f` be a pseudoholomorphic embedding into a manifold
with a compatible pair `(σ, J)`, and let `e` be a nowhere vanishing smooth section of its normal
bundle. Then there is a smooth vector field `v` along `f` for which `(v, J v)` is a symplectic
normal frame of `f` with `σ(v, J v) = 1`. -/
theorem exists_isNormalFrame_of_isPseudoholomorphic (f : SmoothEmbedding I I' ∞ M N)
    (hσ : σ.Compatible J) (hJ : IsPseudoholomorphic j J f)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (e : Π x, f.isImmersion.NormalSpace x (by simp)) (he0 : ∀ x, e x ≠ 0)
    (he : haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
      letI := f.normalSpaceFiberBundle (by simp) hdim
      ContMDiff I (I.prod 𝓘(ℝ, P)) ∞ fun x ↦
        (⟨x, e x⟩ : TotalSpace P fun x ↦ f.isImmersion.NormalSpace x (by simp))) :
    ∃ v : Π x, TangentSpace I' (f x),
      σ.IsNormalFrame I f !![0, 1; -1, 0] ![v, fun x ↦ J (f x) (v x)] := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi := hσ.hasSymplecticTangentImages_of_isPseudoholomorphic f.contMDiff hJ
    fun x ↦ f.isImmersion.mfderiv_injective hn x
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let := f.normalSpaceFiberBundle hn hdim
  let r (x : M) : TangentSpace I' (f x) := f.symplecticNormalRepresentative hi x hn (e x)
  have hr : ContMDiff I I'.tangent ∞ fun x ↦ (⟨f x, r x⟩ : TangentBundle I' N) :=
    (f.contMDiff_symplecticNormalRepresentative hi hn (by simp) (by simp) hdim).comp he
  have hJs {v : Π x, TangentSpace I' (f x)}
      (hv : ContMDiff I I'.tangent ∞ fun x ↦ (⟨f x, v x⟩ : TangentBundle I' N)) :
      ContMDiff I I'.tangent ∞ fun x ↦ (⟨f x, J (f x) (v x)⟩ : TangentBundle I' N) :=
    ContMDiff.clm_bundle_apply (J.toEndomorphism.contMDiff.comp f.contMDiff) hv
  have hr0 (x : M) : r x ≠ 0 := fun h ↦ he0 x <|
    f.symplecticNormalRepresentative_injective hi x hn (h.trans (map_zero _).symm)
  -- `s = σ(r, J r)` is positive, and `v = r / √s`.
  let s (x : M) : ℝ := σ.eval₂ (f x) (r x) (J (f x) (r x))
  have hs0 (x : M) : 0 < s x := SmoothTwoForm.tames_iff.1 hσ.tames _ _ (hr0 x)
  have hs : ContMDiff I 𝓘(ℝ) ∞ s := fun x ↦
    (Bundle.Trivial.contMDiffAt_mk_iff.1 (SmoothBundleForm.contMDiffAt_eval₂ σ (hr x)
      (hJs hr x))).2
  have hc : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ (√(s x))⁻¹ := fun x ↦
    ((Real.contDiffAt_sqrt (hs0 x).ne').inv (Real.sqrt_pos.2 (hs0 x)).ne').contMDiffAt.comp x (hs x)
  have horth (x u) : σ.eval₂ (f x) (mfderiv I I' f x u) (r x) = 0 :=
    f.eval₂_mfderiv_symplecticNormalRepresentative hi x hn (e x) u
  have hv : ContMDiff I I'.tangent ∞ fun x ↦
      (⟨f x, (√(s x))⁻¹ • r x⟩ : TangentBundle I' N) := hc.smul_totalSpace hr
  have horth' (x u) : σ.eval₂ (f x) (mfderiv I I' f x u) (J (f x) (r x)) = 0 := by
    -- `σ(df u, J r) = -σ(J df u, r) = -σ(df (j u), r) = 0`.
    have h := SmoothTwoForm.invariant_iff.1 hσ.invariant (f x) (mfderiv I I' f x u)
      (J (f x) (r x))
    rw [← h, J.apply_apply, SmoothBundleForm.eval₂_neg_right,
      ← (isPseudoholomorphic_iff.1 hJ x).mfderiv_apply_commute, horth, neg_zero]
  have hJc (x : M) : J (f x) ((√(s x))⁻¹ • r x) = (√(s x))⁻¹ • J (f x) (r x) := map_smul _ _ _
  refine ⟨fun x ↦ (√(s x))⁻¹ • r x, SmoothTwoForm.isNormalFrame_pair_iff.2
    ⟨hv, hJs hv, fun x u ↦ ?_, fun x u ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [SmoothBundleForm.eval₂_smul_right, horth, smul_zero]
  · refine (congrArg (σ.eval₂ (f x) _) (hJc x)).trans ?_
    rw [SmoothBundleForm.eval₂_smul_right, horth', smul_zero]
  · refine (congrArg (σ.eval₂ (f x) _) (hJc x)).trans ?_
    rw [SmoothBundleForm.eval₂_smul_right, SmoothBundleForm.eval₂_smul_left,
      smul_smul, ← mul_inv, Real.mul_self_sqrt (hs0 x).le]
    exact inv_mul_cancel₀ (hs0 x).ne'

end SmoothEmbedding

end TauCeti
