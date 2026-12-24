/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.Sobolev.Map.Norm
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule
import TauCeti.Geometry.Manifold.Sobolev.Map.Opens

/-!
# Extrinsic characterization of Sobolev maps via split immersions

Let `M`, `N` and `P` be boundaryless `C¹` manifolds, `M` modelled on a finite-dimensional real
normed space with additive Haar `volume`, and `N` and `P` on real normed spaces. Let `ι : N → P`
be a `C^n` split immersion (`Manifold.IsImmersionAt`, `1 ≤ n`) along the image of a continuous map
`f : M → N`. This file gives the Sobolev counterpart of Mathlib's
`ContMDiffAt.iff_comp_isImmersionAt`:

* **Split immersions into a manifold.** `f` lies in `W^{1,p}_loc(M, N)` (`TauCeti.IsSobolevMap`)
  exactly when `ι ∘ f` lies in `W^{1,p}_loc(M, P)`
  (`TauCeti.isSobolevMap_iff_comp_of_isImmersionAt`),
  and `Df` is a weak differential of `f` (`TauCeti.HasWeakMFDerivMap`) exactly when `dι_f ∘ Df` is a
  weak differential of `ι ∘ f` (`TauCeti.hasWeakMFDerivMap_iff_comp_of_isImmersionAt`). Moreover,
  any weak differential of `ι ∘ f` descends to a weak differential of `f`
  (`TauCeti.HasWeakMFDerivMap.exists_of_comp_of_isImmersionAt`).
* **Banach-space targets.** When `P = F` is a Banach space, `f` lies in `W^{1,p}_loc(M, N)` exactly
  when `ι ∘ f` lies in the function class `W^{1,p}_loc(M; F)`
  (`TauCeti.isSobolevMap_iff_memW1pLocM_comp_immersion`), with the corresponding equivalence and
  descent for `TauCeti.HasWeakMFDerivFun`
  (`TauCeti.hasWeakMFDerivMap_iff_hasWeakMFDerivFun_comp_immersion`,
  `TauCeti.HasWeakMFDerivFun.exists_hasWeakMFDerivMap_of_comp_immersion`).
* **Differential norm.** If `dι` preserves the chosen tangent norms along the image of `f`, then
  `‖D(ι ∘ f)‖ = ‖Df‖` almost everywhere
  (`TauCeti.HasWeakMFDerivMap.mfderivNorm_ae_eq_of_comp_isImmersionAt`,
  `TauCeti.HasWeakMFDerivFun.mfderivNorm_ae_eq_of_comp_immersion`).
* **Finite-dimensional ambient space.** When the model of `P` (or `F`) is finite-dimensional,
  injectivity of `mfderiv ι` along the image of `f` suffices to obtain the split-immersion normal
  form, via `ContMDiffOn.isImmersionAt_iff_injective_mfderiv`.

Continuity of `f` is necessary for the converse directions, since an injective immersion need not
be a topological embedding. No injectivity of `ι` is assumed.

Near each `x : M`, the immersion admits a `C^n` local left inverse `r` defined on an open
neighbourhood of `ι (f x)` (`Manifold.IsImmersionAt.exists_contMDiffOn_leftInverse`). Because `f`
is continuous, `f = r ∘ (ι ∘ f)` on an open neighbourhood of `x`, so the postcomposition chain rule
(`TauCeti.IsSobolevMap.contMDiffOn_comp`, `TauCeti.HasWeakMFDerivMap.contMDiffOn_comp`) and
locality (`TauCeti.isSobolevMap_of_forall_exists_opens`,
`TauCeti.hasWeakMFDerivMap_of_forall_exists_opens`,
`TauCeti.exists_hasWeakMFDerivMap_of_iSup_eq_top`) yield the converse statements.

## References

* P. Hajłasz, *Sobolev mappings between manifolds and metric spaces*, in *Sobolev Spaces in
  Mathematics I*, Int. Math. Ser. 8, Springer, 2009, §1, p. 185.
* S. Heikkilä, P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds are
  Euclidean*, Ann. of Math. 201 (2025), proof of Proposition B.1.
-/

public section

open Function Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E H M E' H' N E'' H'' P F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {p : ℝ≥0∞} {n : ℕ∞ω} {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

/-! ### Split immersions into a manifold -/

section ManifoldTarget

variable [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless]
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]
  {ι : N → P}

omit [J.Boundaryless] [IsManifold J 1 N] [K.Boundaryless] [IsManifold K 1 P] in
private theorem continuous_comp_of_isImmersionAt (hf : Continuous f)
    (hι : ∀ x, IsImmersionAt J K n ι (f x)) : Continuous (ι ∘ f) :=
  continuous_iff_continuousAt.2 fun x ↦ (hι x).continuousAt.comp hf.continuousAt

omit [TopologicalSpace M] [J.Boundaryless] [IsManifold J 1 N] [K.Boundaryless]
  [IsManifold K 1 P] in
private theorem mfderiv_comp_mfderiv_eq_id {U : Set N} {W : Set P} {r : P → N}
    {x : M} (hxU : f x ∈ U) (hUo : IsOpen U) (hWo : IsOpen W) (hUW : MapsTo ι U W)
    (hr : ContMDiffOn K J n r W) (hι : IsImmersionAt J K n ι (f x))
    (hrι : EqOn (r ∘ ι) id U) (hn : 1 ≤ n) :
    (mfderiv K J r (ι (f x))).comp (mfderiv J K ι (f x)) = ContinuousLinearMap.id ℝ _ := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hcomp := mfderiv_comp (f x)
    ((hr.contMDiffAt (hWo.mem_nhds (hUW hxU))).mdifferentiableAt hn0)
    (hι.contMDiffAt.mdifferentiableAt hn0)
  rw [(Filter.eventuallyEq_of_mem (hUo.mem_nhds hxU) hrι).mfderiv_eq, mfderiv_id] at hcomp
  exact hcomp.symm

/-- If `ι` is a `C^n` split immersion (`1 ≤ n`) along the image of a continuous map `f : M → N`
and `ι ∘ f` lies in `W^{1,p}_loc(M, P)`, then `f` lies in `W^{1,p}_loc(M, N)`. -/
theorem IsSobolevMap.of_comp_of_isImmersionAt (h : IsSobolevMap I K p (ι ∘ f))
    (hf : Continuous f) (hι : ∀ x, IsImmersionAt J K n ι (f x)) (hn : 1 ≤ n) :
    IsSobolevMap I J p f := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact isSobolevMap_iff.2 ⟨hf, isEmptyElim⟩
  have : CompleteSpace E'' := (h.memW1pLoc x₀).completeSpace
  have : CompleteSpace E' := (hι x₀).completeSpace
  refine isSobolevMap_of_forall_exists_opens fun x ↦ ?_
  obtain ⟨U, W, r, hUo, hxU, hWo, hUW, hr, hrι⟩ := (hι x).exists_contMDiffOn_leftInverse
  let V : Opens M := ⟨f ⁻¹' U, hUo.preimage hf⟩
  have hcomp := (h.comp_subtypeVal V).contMDiffOn_comp hr hn hWo fun z ↦ hUW z.property
  have heq : r ∘ (ι ∘ f) ∘ ((↑) : V → M) = f ∘ ((↑) : V → M) := funext fun z ↦ hrι z.property
  rw [heq] at hcomp
  exact ⟨V, hxU, hcomp⟩

/-- **Extrinsic characterization through a split immersion.** For a `C^n` split immersion
`ι : N → P` (`1 ≤ n`) along the image of a continuous map `f : M → N`, `f` lies in
`W^{1,p}_loc(M, N)` if and only if `ι ∘ f` lies in `W^{1,p}_loc(M, P)`. -/
theorem isSobolevMap_iff_comp_of_isImmersionAt [CompleteSpace E'']
    (hf : Continuous f) (hι : ∀ x, IsImmersionAt J K n ι (f x)) (hn : 1 ≤ n) :
    IsSobolevMap I J p f ↔ IsSobolevMap I K p (ι ∘ f) :=
  ⟨fun h ↦ h.contMDiffOn_comp (t := {y | IsImmersionAt J K n ι y})
      (fun _ hy ↦ hy.contMDiffAt.contMDiffWithinAt) hn IsOpen.isImmersionAt hι,
    fun h ↦ h.of_comp_of_isImmersionAt hf hι hn⟩

/-- If `ι` is a `C^n` split immersion (`1 ≤ n`) along the image of a continuous map `f : M → N`
and `dι_f ∘ Df` is a weak differential of `ι ∘ f`, then `Df` is a weak differential of `f`. -/
theorem HasWeakMFDerivMap.of_comp_of_isImmersionAt
    (h : HasWeakMFDerivMap I K (ι ∘ f) fun x ↦ (mfderiv J K ι (f x)).comp (Df x))
    (hf : Continuous f) (hι : ∀ x, IsImmersionAt J K n ι (f x)) (hn : 1 ≤ n) :
    HasWeakMFDerivMap I J f Df := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact hasWeakMFDerivMap_iff.2 isEmptyElim
  have : CompleteSpace E'' := (hasWeakMFDerivMap_iff.1 h x₀).completeSpace
  have : CompleteSpace E' := (hι x₀).completeSpace
  have hιf : Continuous (ι ∘ f) := continuous_comp_of_isImmersionAt hf hι
  refine hasWeakMFDerivMap_of_forall_exists_opens hf fun x ↦ ?_
  obtain ⟨U, W, r, hUo, hxU, hWo, hUW, hr, hrι⟩ := (hι x).exists_contMDiffOn_leftInverse
  let V : Opens M := ⟨f ⁻¹' U, hUo.preimage hf⟩
  have hcomp := (h.comp_subtypeVal V).contMDiffOn_comp (hιf.comp continuous_subtypeVal) hr hn hWo
    fun z ↦ hUW z.property
  have heq : r ∘ (ι ∘ f) ∘ ((↑) : V → M) = f ∘ ((↑) : V → M) := funext fun z ↦ hrι z.property
  refine ⟨V, hxU, ?_⟩
  rw [heq] at hcomp
  dsimp only [Function.comp_apply] at hcomp
  have hD : (fun z : V ↦ (mfderiv K J r (ι (f z))).comp
      (((mfderiv J K ι (f z)).comp (Df z)).comp (mfderiv I I ((↑) : V → M) z))) =
      fun z : V ↦ (Df z).comp (mfderiv I I ((↑) : V → M) z) := funext fun z ↦ by
    have hinv := mfderiv_comp_mfderiv_eq_id (U := U) z.property hUo hWo hUW hr (hι z) hrι hn
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    exact DFunLike.congr_fun hinv (Df z (mfderiv I I ((↑) : V → M) z v))
  rw [hD] at hcomp
  exact hcomp

/-- For a `C^n` split immersion `ι : N → P` (`1 ≤ n`) along the image of a continuous map
`f : M → N`, `Df` is a weak differential of `f` if and only if `dι_f ∘ Df` is a weak differential of
`ι ∘ f`. -/
theorem hasWeakMFDerivMap_iff_comp_of_isImmersionAt [CompleteSpace E'']
    (hf : Continuous f) (hι : ∀ x, IsImmersionAt J K n ι (f x)) (hn : 1 ≤ n) :
    HasWeakMFDerivMap I J f Df ↔
      HasWeakMFDerivMap I K (ι ∘ f) fun x ↦ (mfderiv J K ι (f x)).comp (Df x) :=
  ⟨fun h ↦ h.contMDiffOn_comp hf (t := {y | IsImmersionAt J K n ι y})
      (fun _ hy ↦ hy.contMDiffAt.contMDiffWithinAt) hn IsOpen.isImmersionAt hι,
    fun h ↦ h.of_comp_of_isImmersionAt hf hι hn⟩

/-- **Descent of the weak differential.** If `ι` is a `C^n` split immersion (`1 ≤ n`) along the
image of a continuous map `f : M → N` and `D` is a weak differential of `ι ∘ f`, then there exists
a weak differential `Df` of `f` such that `D = dι_f ∘ Df` almost everywhere. -/
theorem HasWeakMFDerivMap.exists_of_comp_of_isImmersionAt
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace K (ι (f x))}
    (h : HasWeakMFDerivMap I K (ι ∘ f) D) (hf : Continuous f)
    (hι : ∀ x, IsImmersionAt J K n ι (f x)) (hn : 1 ≤ n) :
    ∃ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
      HasWeakMFDerivMap I J f Df ∧
        ∀ᶠ x in Manifold.ae I M, D x = (mfderiv J K ι (f x)).comp (Df x) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨isEmptyElim, hasWeakMFDerivMap_iff.2 isEmptyElim, .of_forall isEmptyElim⟩
  have : CompleteSpace E'' := (hasWeakMFDerivMap_iff.1 h x₀).completeSpace
  have : CompleteSpace E' := (hι x₀).completeSpace
  have hιf : Continuous (ι ∘ f) := continuous_comp_of_isImmersionAt hf hι
  choose U W r hUo hxU hWo hUW hr hrι using fun x ↦ (hι x).exists_contMDiffOn_leftInverse
  let V : M → Opens M := fun x ↦ ⟨f ⁻¹' U x, (hUo x).preimage hf⟩
  have hV_top : iSup V = ⊤ := eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxU x⟩
  have hD_loc (x : M) : HasWeakMFDerivMap I J (f ∘ ((↑) : V x → M))
      (fun z : V x ↦ (mfderiv K J (r x) (ι (f z))).comp
        ((D z).comp (mfderiv I I ((↑) : V x → M) z))) := by
    have hcomp := (h.comp_subtypeVal (V x)).contMDiffOn_comp (hιf.comp continuous_subtypeVal)
      (hr x) hn (hWo x) fun z ↦ hUW x z.property
    have heq : r x ∘ (ι ∘ f) ∘ ((↑) : V x → M) = f ∘ ((↑) : V x → M) :=
      funext fun z ↦ hrι x z.property
    rwa [heq] at hcomp
  obtain ⟨Df, hDf, -⟩ := exists_hasWeakMFDerivMap_of_iSup_eq_top hf hV_top hD_loc
  exact ⟨Df, hDf, h.ae_eq hιf ((hasWeakMFDerivMap_iff_comp_of_isImmersionAt hf hι hn).1 hDf)⟩

end ManifoldTarget

/-! ### Banach-space targets -/

section BanachTarget

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : N → F}

/-- **Extrinsic characterization in a Banach space.** For a `C^n` split immersion `ι : N → F`
(`1 ≤ n`) into a Banach space along the image of a continuous map `f : M → N`, `f` lies in
`W^{1,p}_loc(M, N)` if and only if `ι ∘ f` lies in `W^{1,p}_loc(M; F)`. -/
theorem isSobolevMap_iff_memW1pLocM_comp_immersion [CompleteSpace F]
    (hf : Continuous f) (hι : ∀ x, IsImmersionAt J 𝓘(ℝ, F) n ι (f x)) (hn : 1 ≤ n) :
    IsSobolevMap I J p f ↔ MemW1pLocM I p (ι ∘ f) :=
  (isSobolevMap_iff_comp_of_isImmersionAt hf hι hn).trans
    (isSobolevMap_iff_memW1pLocM.trans (and_iff_right (continuous_comp_of_isImmersionAt hf hι)))

/-- For a `C^n` split immersion `ι : N → F` (`1 ≤ n`) into a Banach space along the image of a
continuous map `f : M → N`, `Df` is a weak differential of `f` if and only if `dι_f ∘ Df` is a weak
differential of the Banach-valued function `ι ∘ f`. -/
theorem hasWeakMFDerivMap_iff_hasWeakMFDerivFun_comp_immersion [CompleteSpace F]
    (hf : Continuous f) (hι : ∀ x, IsImmersionAt J 𝓘(ℝ, F) n ι (f x)) (hn : 1 ≤ n) :
    HasWeakMFDerivMap I J f Df ↔
      HasWeakMFDerivFun I (ι ∘ f) fun x ↦ (mfderiv J 𝓘(ℝ, F) ι (f x)).comp (Df x) :=
  (hasWeakMFDerivMap_iff_comp_of_isImmersionAt hf hι hn).trans
    hasWeakMFDerivMap_modelWithCornersSelf_iff

/-- **Descent of the weak differential from a Banach space.** If `ι : N → F` is a `C^n` split
immersion (`1 ≤ n`) along the image of a continuous map `f : M → N` and `Du` is a weak differential
of `ι ∘ f`, then there exists a weak differential `Df` of `f` such that `Du = dι_f ∘ Df` almost
everywhere. -/
theorem HasWeakMFDerivFun.exists_hasWeakMFDerivMap_of_comp_immersion
    {Du : (x : M) → TangentSpace I x →L[ℝ] F} (h : HasWeakMFDerivFun I (ι ∘ f) Du)
    (hf : Continuous f) (hι : ∀ x, IsImmersionAt J 𝓘(ℝ, F) n ι (f x)) (hn : 1 ≤ n) :
    ∃ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
      HasWeakMFDerivMap I J f Df ∧
        ∀ᶠ x in Manifold.ae I M, Du x = (mfderiv J 𝓘(ℝ, F) ι (f x)).comp (Df x) :=
  (hasWeakMFDerivMap_modelWithCornersSelf_iff.2 h).exists_of_comp_of_isImmersionAt hf hι hn

end BanachTarget

/-! ### Preservation of the differential norm -/

section NormPreserving

variable {ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)}
  {ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)}

/-- If a `C^n` split immersion `ι : N → P` (`1 ≤ n`) has norm-preserving differential along the
image of a continuous map `f : M → N`, then any weak differential of `ι ∘ f` has the same norm as
any weak differential of `f`, almost everywhere. -/
theorem HasWeakMFDerivMap.mfderivNorm_ae_eq_of_comp_isImmersionAt
    [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless]
    [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]
    {ν'' : ∀ z : P, Seminorm ℝ (TangentSpace K z)} {ι : N → P}
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace K (ι (f x))}
    (hDf : HasWeakMFDerivMap I J f Df) (hD : HasWeakMFDerivMap I K (ι ∘ f) D)
    (hf : Continuous f) (hι : ∀ x, IsImmersionAt J K n ι (f x)) (hn : 1 ≤ n)
    (hnorm : ∀ x v, ν'' (ι (f x)) (mfderiv J K ι (f x) v) = ν' (f x) v) :
    mfderivNorm ν ν'' (ι ∘ f) D =ᶠ[Manifold.ae I M] mfderivNorm ν ν' f Df := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact .of_forall isEmptyElim
  have : CompleteSpace E'' := (hasWeakMFDerivMap_iff.1 hD x₀).completeSpace
  have hcomp := (hasWeakMFDerivMap_iff_comp_of_isImmersionAt hf hι hn).1 hDf
  filter_upwards [hD.mfderivNorm_ae_eq hcomp (continuous_comp_of_isImmersionAt hf hι)] with x hx
  exact hx.trans (mfderivNorm_comp_of_forall_eq (hnorm x))

/-- If a `C^n` split immersion `ι : N → F` (`1 ≤ n`) into a Banach space has norm-preserving
differential along the image of a continuous map `f : M → N`, then any weak differential of `ι ∘ f`
has the same norm as any weak differential of `f`, almost everywhere. -/
theorem HasWeakMFDerivFun.mfderivNorm_ae_eq_of_comp_immersion
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : N → F}
    {Du : (x : M) → TangentSpace I x →L[ℝ] F}
    (hDf : HasWeakMFDerivMap I J f Df) (hDu : HasWeakMFDerivFun I (ι ∘ f) Du)
    (hf : Continuous f) (hι : ∀ x, IsImmersionAt J 𝓘(ℝ, F) n ι (f x)) (hn : 1 ≤ n)
    (hnorm : ∀ x v, normSeminorm ℝ F (mfderiv J 𝓘(ℝ, F) ι (f x) v) = ν' (f x) v) :
    mfderivNorm (J := 𝓘(ℝ, F)) ν (fun _ ↦ normSeminorm ℝ F) (ι ∘ f) Du =ᶠ[Manifold.ae I M]
      mfderivNorm ν ν' f Df :=
  hDf.mfderivNorm_ae_eq_of_comp_isImmersionAt (K := 𝓘(ℝ, F))
    (ν'' := fun _ ↦ normSeminorm ℝ F) (hasWeakMFDerivMap_modelWithCornersSelf_iff.2 hDu)
    hf hι hn hnorm

end NormPreserving

/-! ### Finite-dimensional ambient space -/

section FiniteDimensional

variable [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless]
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]
  {ι : N → P} {t : Set N}

omit [TopologicalSpace M] in
private theorem isImmersionAt_one_of_injective_mfderiv
    (hι : ContMDiffOn J K n ι t) (hn : 1 ≤ n) (ht : IsOpen t) (hft : ∀ x, f x ∈ t)
    (hinj : ∀ x, Injective (mfderiv J K ι (f x))) (x : M) :
    IsImmersionAt J K 1 ι (f x) :=
  ((hι.of_le hn).isImmersionAt_iff_injective_mfderiv ht (hft x) le_rfl).2 (hinj x)

/-- For a `C^n` map `ι : N → P` (`1 ≤ n`) into a manifold modelled on a finite-dimensional space
whose differential is injective along the image of a continuous map `f : M → N`, `f` lies in
`W^{1,p}_loc(M, N)` if and only if `ι ∘ f` lies in `W^{1,p}_loc(M, P)`. -/
theorem isSobolevMap_iff_comp_of_injective_mfderiv
    (hf : Continuous f) (hι : ContMDiffOn J K n ι t) (hn : 1 ≤ n) (ht : IsOpen t)
    (hft : ∀ x, f x ∈ t) (hinj : ∀ x, Injective (mfderiv J K ι (f x))) :
    IsSobolevMap I J p f ↔ IsSobolevMap I K p (ι ∘ f) :=
  have : CompleteSpace E'' := FiniteDimensional.completeSpace ℝ E''
  isSobolevMap_iff_comp_of_isImmersionAt hf
    (isImmersionAt_one_of_injective_mfderiv hι hn ht hft hinj) le_rfl

/-- For a `C^n` map `ι : N → P` (`1 ≤ n`) into a manifold modelled on a finite-dimensional space
whose differential is injective along the image of a continuous map `f : M → N`, `Df` is a weak
differential of `f` if and only if `dι_f ∘ Df` is a weak differential of `ι ∘ f`. -/
theorem hasWeakMFDerivMap_iff_comp_of_injective_mfderiv
    (hf : Continuous f) (hι : ContMDiffOn J K n ι t) (hn : 1 ≤ n) (ht : IsOpen t)
    (hft : ∀ x, f x ∈ t) (hinj : ∀ x, Injective (mfderiv J K ι (f x))) :
    HasWeakMFDerivMap I J f Df ↔
      HasWeakMFDerivMap I K (ι ∘ f) fun x ↦ (mfderiv J K ι (f x)).comp (Df x) :=
  have : CompleteSpace E'' := FiniteDimensional.completeSpace ℝ E''
  hasWeakMFDerivMap_iff_comp_of_isImmersionAt hf
    (isImmersionAt_one_of_injective_mfderiv hι hn ht hft hinj) le_rfl

/-- For a `C^n` map `ι : N → F` (`1 ≤ n`) into a finite-dimensional space whose differential is
injective along the image of a continuous map `f : M → N`, `f` lies in `W^{1,p}_loc(M, N)` if and
only if `ι ∘ f` lies in `W^{1,p}_loc(M; F)`. -/
theorem isSobolevMap_iff_memW1pLocM_comp_of_injective_mfderiv
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ι : N → F}
    (hf : Continuous f) (hι : ContMDiffOn J 𝓘(ℝ, F) n ι t) (hn : 1 ≤ n) (ht : IsOpen t)
    (hft : ∀ x, f x ∈ t) (hinj : ∀ x, Injective (mfderiv J 𝓘(ℝ, F) ι (f x))) :
    IsSobolevMap I J p f ↔ MemW1pLocM I p (ι ∘ f) :=
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  isSobolevMap_iff_memW1pLocM_comp_immersion hf
    (isImmersionAt_one_of_injective_mfderiv hι hn ht hft hinj) le_rfl

/-- For a `C^n` map `ι : N → F` (`1 ≤ n`) into a finite-dimensional space whose differential is
injective along the image of a continuous map `f : M → N`, `Df` is a weak differential of `f` if and
only if `dι_f ∘ Df` is a weak differential of `ι ∘ f`. -/
theorem hasWeakMFDerivMap_iff_hasWeakMFDerivFun_comp_of_injective_mfderiv
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ι : N → F}
    (hf : Continuous f) (hι : ContMDiffOn J 𝓘(ℝ, F) n ι t) (hn : 1 ≤ n) (ht : IsOpen t)
    (hft : ∀ x, f x ∈ t) (hinj : ∀ x, Injective (mfderiv J 𝓘(ℝ, F) ι (f x))) :
    HasWeakMFDerivMap I J f Df ↔
      HasWeakMFDerivFun I (ι ∘ f) fun x ↦ (mfderiv J 𝓘(ℝ, F) ι (f x)).comp (Df x) :=
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  hasWeakMFDerivMap_iff_hasWeakMFDerivFun_comp_immersion hf
    (isImmersionAt_one_of_injective_mfderiv hι hn ht hft hinj) le_rfl

end FiniteDimensional

end TauCeti
