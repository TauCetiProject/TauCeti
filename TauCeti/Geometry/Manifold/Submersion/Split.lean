/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.NormalForm.Submersion
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Logic.Function.Const
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Split differentials and submersion normal forms

`TauCeti.IsDiffSubmersionAt` means that the manifold derivative has a continuous linear right
inverse. It is meaningful for arbitrary models with corners, without a smoothness hypothesis.
Over a complete scalar field, for a finite-dimensional target it is equivalent to surjectivity,
hence to being a regular point. Every point of a `C^n` submersion (`n ≠ 0`) is regular, so every
value is a regular value (`Manifold.IsSubmersion.isRegularValue`). Precomposing with a `C^n`
submersion (`n ≠ 0`) with boundaryless source preserves and reflects regular points
(`Manifold.IsSubmersionAt.isRegularPoint_comp_iff`), and precomposing with a surjective one
preserves and reflects regular values (`Manifold.IsSubmersion.isRegularValue_comp_iff`).

For maps between finite-dimensional real or complex manifolds with boundaryless source, a split
differential and smoothness on a neighbourhood give Mathlib's submersion normal form. The complement
can be chosen uniformly as `Fin (dim E - dim F) → 𝕜`, even when the source is empty. Consequently
a smooth map is a submersion exactly when its differentials split, a composite of submersions is a
submersion (`Manifold.IsSubmersion.comp`), and a smooth map whose composite with a smooth surjection
is a submersion is itself one; in particular, a submersion precomposed with a diffeomorphism is a
submersion. No separation or countability
hypothesis on either manifold is needed. These comparisons allow constructions using submersion
charts to be applied to maps specified by their differentials. In particular, a map between
finite-dimensional normed spaces that is `C¹` with surjective Fréchet derivative at a point has the
normal form there. For sources modelled on a Banach space, the pointwise criterion is
`ContMDiffOn.isSubmersionAt_iff_hasRightInverse_mfderiv`.

The normal form is the finite-dimensional case of the submersion theorem on Banach manifolds
(`ContMDiffOn.exists_domChart_mem_maximalAtlas_of_hasRightInverse_mfderiv`): surjective derivatives
have a right inverse, and their kernels all have dimension `dim E - dim F`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Theorem 4.12 (the rank theorem for submersions).
-/

public section

open Function Set Filter Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

section Differential

variable {𝕜 E F E' H G H' M N M' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {K : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace M'] [ChartedSpace H' M'] {f g : M → N} {x : M}

/-- A map is a differential submersion at a point if its manifold derivative admits a continuous
linear right inverse. Unlike the chart normal form, this predicate does not require smoothness. -/
def IsDiffSubmersionAt (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F G)
    (f : M → N) (x : M) : Prop :=
  (mfderiv I J f x).HasRightInverse

/-- The differential-submersion predicate is the continuous right-inverse condition. -/
theorem isDiffSubmersionAt_iff :
    IsDiffSubmersionAt I J f x ↔ (mfderiv I J f x).HasRightInverse := Iff.rfl

/-- Differential submersions depend only on the germ of the map. -/
theorem IsDiffSubmersionAt.congr_of_eventuallyEq (hf : IsDiffSubmersionAt I J f x)
    (hfg : f =ᶠ[𝓝 x] g) : IsDiffSubmersionAt I J g x := by
  rw [isDiffSubmersionAt_iff, hfg.symm.mfderiv_eq]
  -- The equal values at `x` identify the two target tangent spaces.
  exact (tangentSpaceCast J (f x) (g x)).hasRightInverse.comp hf

/-- Composites of maps with split-surjective differentials again have split-surjective
differentials. No differentiability is assumed: where a map is not differentiable its manifold
derivative is `0`, which forces the relevant tangent space to be trivial. -/
theorem IsDiffSubmersionAt.comp {g : N → M'}
    (hg : IsDiffSubmersionAt J K g (f x)) (hf : IsDiffSubmersionAt I J f x) :
    IsDiffSubmersionAt I K (g ∘ f) x := by
  by_cases hfd : MDifferentiableAt I J f x
  · by_cases hgd : MDifferentiableAt J K g (f x)
    · rw [isDiffSubmersionAt_iff, mfderiv_comp x hgd hfd]
      exact ContinuousLinearMap.HasRightInverse.comp hg hf
    · -- `mfderiv J K g (f x) = 0` has a right inverse, so the target `E'` is trivial.
      rw [isDiffSubmersionAt_iff, mfderiv_zero_of_not_mdifferentiableAt hgd] at hg
      have : Subsingleton (TangentSpace K ((g ∘ f) x)) :=
        (Function.Surjective.isConst_iff hg.surjective).mp fun a b ↦ by simp
      exact ⟨0, fun v ↦ Subsingleton.elim _ _⟩
  · -- `mfderiv I J f x = 0` has a right inverse, so `F` is trivial, and so is `E'`.
    rw [isDiffSubmersionAt_iff, mfderiv_zero_of_not_mdifferentiableAt hfd] at hf
    rw [isDiffSubmersionAt_iff] at hg
    have : Subsingleton (TangentSpace J (f x)) :=
      (Function.Surjective.isConst_iff hf.surjective).mp fun a b ↦ by simp
    have : Subsingleton (TangentSpace K ((g ∘ f) x)) :=
      Function.Surjective.subsingleton hg.surjective
    exact ⟨0, fun v ↦ Subsingleton.elim _ _⟩

/-- For finite-dimensional targets, splitting the derivative is equivalent to being a regular
point. No differentiability or finite-dimensionality of the source is needed. -/
theorem isDiffSubmersionAt_iff_isRegularPoint [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] :
    IsDiffSubmersionAt I J f x ↔ IsRegularPoint I J f x := by
  rw [isDiffSubmersionAt_iff, isRegularPoint_iff]
  exact ⟨ContinuousLinearMap.HasRightInverse.surjective,
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional⟩

section Submersion

variable {n : ℕ∞ω}

/-- A point at which a map is a `C^n` submersion, with `n ≠ 0`, is a regular point. -/
theorem _root_.Manifold.IsSubmersionAt.isRegularPoint (hf : IsSubmersionAt I J n f x)
    (hn : n ≠ 0) : IsRegularPoint I J f x :=
  isRegularPoint_iff.2 (hf.surjective_mfderiv hn)

/-- Every value of a `C^n` submersion, with `n ≠ 0`, is a regular value. -/
theorem _root_.Manifold.IsSubmersion.isRegularValue (hf : IsSubmersion I J n f) (hn : n ≠ 0)
    (y : N) : IsRegularValue I J f y :=
  isRegularValue_iff.2 fun x _ ↦ (hf.isSubmersionAt x).isRegularPoint hn

/-- **Regularity descends along a submersion.** Precomposing with a `C^n` submersion at `x`
(`n ≠ 0`, boundaryless source) preserves and reflects regularity at `x`. Where `g` is not
differentiable at `f x`, neither is `g ∘ f`, and both derivatives vanish. -/
theorem _root_.Manifold.IsSubmersionAt.isRegularPoint_comp_iff [I.Boundaryless] {g : N → M'}
    (hf : IsSubmersionAt I J n f x) (hn : n ≠ 0) :
    IsRegularPoint I K (g ∘ f) x ↔ IsRegularPoint J K g (f x) := by
  by_cases hg : MDifferentiableAt J K g (f x)
  · rw [isRegularPoint_iff, isRegularPoint_iff,
      mfderiv_comp x hg (hf.contMDiffAt.mdifferentiableAt hn)]
    exact (hf.surjective_mfderiv hn).of_comp_iff (mfderiv J K g (f x))
  · have hcomp : ¬MDifferentiableAt I K (g ∘ f) x :=
      (hf.mdifferentiableAt_comp_iff hn).not.mpr hg
    simp [isRegularPoint_iff, mfderiv_zero_of_not_mdifferentiableAt hg,
      mfderiv_zero_of_not_mdifferentiableAt hcomp, Function.Surjective]

/-- **Regular values descend along a surjective submersion.** Precomposing with a surjective `C^n`
submersion (`n ≠ 0`, boundaryless source) preserves and reflects regular values. -/
theorem _root_.Manifold.IsSubmersion.isRegularValue_comp_iff [I.Boundaryless] {g : N → M'}
    {y : M'} (hf : IsSubmersion I J n f) (hsurj : Surjective f) (hn : n ≠ 0) :
    IsRegularValue I K (g ∘ f) y ↔ IsRegularValue J K g y := by
  refine ⟨fun h ↦ isRegularValue_iff.2 fun z hz ↦ ?_, fun h ↦ isRegularValue_iff.2 fun x hx ↦
    ((hf.isSubmersionAt x).isRegularPoint_comp_iff hn).2 (h.isRegularPoint hx)⟩
  obtain ⟨x, rfl⟩ := hsurj z
  exact ((hf.isSubmersionAt x).isRegularPoint_comp_iff hn).1 (h.isRegularPoint hz)

end Submersion

end Differential

section NormalForm

variable {𝕜 E F G H M N : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
  {f : M → N} {x : M}

/-- Around a regular point `x`, a map smooth on an open neighbourhood admits a chart `φ` in the
maximal atlas of `M` sending `φ.source` into `(chartAt G (f x)).source` in which `f` reads against
the preferred target chart `chartAt G (f x)` as the first projection `(L ·).1` with standard
complement `Fin (dim E - dim F) → 𝕜`. The source model is boundaryless; neither manifold needs to
be Hausdorff or second-countable. -/
theorem _root_.ContMDiffOn.exists_domChart_mem_maximalAtlas_of_surjective_mfderiv {U : Set M}
    (hfU : ContMDiffOn I J n f U) (hU : IsOpen U) (hxU : x ∈ U) (hn : 1 ≤ n)
    (hs : Surjective (mfderiv I J f x)) :
    ∃ (φ : OpenPartialHomeomorph M H)
      (L : E ≃L[𝕜] F × (Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 F) → 𝕜)),
      x ∈ φ.source ∧ φ ∈ IsManifold.maximalAtlas I n M ∧
      φ.source ⊆ f ⁻¹' (chartAt G (f x)).source ∧
      EqOn ((chartAt G (f x)).extend J ∘ f ∘ (φ.extend I).symm) (Prod.fst ∘ L)
        (φ.extend I).target := by
  have := FiniteDimensional.completeSpace 𝕜 E
  -- Read the derivative as a map between the model spaces, which are normed.
  let D : E →L[𝕜] F := mfderiv I J f x
  -- The kernel has dimension `dim E - dim F`; one fixed standard complement lets the pointwise
  -- constructions assemble globally.
  let K : D.ker ≃L[𝕜] (Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 F) → 𝕜) :=
    ContinuousLinearEquiv.ofFinrankEq <| by
      rw [D.toLinearMap.finrank_ker_eq_sub_of_surjective hs, Module.finrank_fin_fun]
  exact hfU.exists_domChart_mem_maximalAtlas_of_hasRightInverse_mfderiv hU hxU hn
    (ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional (f := D) hs) K

/-- A map smooth on an open neighbourhood of a regular point has the submersion normal form,
with the standard vector space of dimension `dim E - dim F` as complement. The source model is
boundaryless; neither manifold needs to be Hausdorff or second-countable. -/
theorem _root_.ContMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv {U : Set M}
    (hfU : ContMDiffOn I J n f U) (hU : IsOpen U) (hxU : x ∈ U) (hn : 1 ≤ n)
    (hs : Surjective (mfderiv I J f x)) :
    IsSubmersionAtOfComplement (Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 F) → 𝕜)
      I J n f x := by
  obtain ⟨φ, L, hxφ, hφ, hsub, hEq⟩ :=
    hfU.exists_domChart_mem_maximalAtlas_of_surjective_mfderiv hU hxU hn hs
  exact IsSubmersionAtOfComplement.mk_of_charts L φ (chartAt G (f x))
    hxφ (mem_chart_source _ _) hφ (IsManifold.chart_mem_maximalAtlas _) hsub hEq

/-- A smooth map with surjective differentials is a submersion with one fixed standard
complement. This also holds for an empty source. -/
theorem _root_.ContMDiff.isSubmersionOfComplement_of_surjective_mfderiv
    (hf : ContMDiff I J n f) (hn : 1 ≤ n) (hs : ∀ x, Surjective (mfderiv I J f x)) :
    IsSubmersionOfComplement (Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 F) → 𝕜)
      I J n f := by
  rw [Manifold.isSubmersionOfComplement_iff]
  exact fun x ↦ hf.contMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv
    isOpen_univ (mem_univ x) hn (hs x)

/-- Around every point `x`, a `C^n` submersion (`1 ≤ n`) between finite-dimensional real or
complex manifolds with boundaryless source admits a chart `φ` in the maximal atlas of `M` sending
`φ.source` into `(chartAt G (f x)).source` in which `f` reads against `extChartAt J (f x)` as the
first projection `(L ·).1` with complement `Fin (dim E - dim F) → 𝕜`. -/
theorem _root_.Manifold.IsSubmersion.exists_domChart_mem_maximalAtlas_chartAt
    (hf : IsSubmersion I J n f) (hn : 1 ≤ n) (x : M) :
    ∃ (φ : OpenPartialHomeomorph M H)
      (L : E ≃L[𝕜] F × (Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 F) → 𝕜)),
      x ∈ φ.source ∧ φ ∈ IsManifold.maximalAtlas I n M ∧
      φ.source ⊆ f ⁻¹' (chartAt G (f x)).source ∧
      ∀ z ∈ φ.source, extChartAt J (f x) (f z) = (L (φ.extend I z)).1 := by
  obtain ⟨φ, L, hxφ, hφ, hsub, hEq⟩ :=
    hf.contMDiff.contMDiffOn.exists_domChart_mem_maximalAtlas_of_surjective_mfderiv
      isOpen_univ (mem_univ x) hn (hf.surjective_mfderiv (ne_of_gt (zero_lt_one.trans_le hn)) x)
  refine ⟨φ, L, hxφ, hφ, hsub, fun z hz ↦ ?_⟩
  have hz' : z ∈ (φ.extend I).source := by rwa [φ.extend_source]
  simpa only [comp_apply, (φ.extend I).left_inv hz', extChartAt] using
    hEq ((φ.extend I).map_source hz')

/-- A smooth map between finite-dimensional real or complex manifolds with boundaryless source is a
submersion exactly when every differential has a continuous linear right inverse. -/
theorem submersion_iff_split_mfderiv (hf : ContMDiff I J n f) (hn : 1 ≤ n) :
    IsSubmersion I J n f ↔ ∀ x, IsDiffSubmersionAt I J f x := by
  refine ⟨fun h x ↦ h.hasRightInverse_mfderiv (ne_of_gt (zero_lt_one.trans_le hn)) x, fun h ↦ ?_⟩
  exact (hf.isSubmersionOfComplement_of_surjective_mfderiv hn
    (fun x ↦ (isRegularPoint_iff.mp (isDiffSubmersionAt_iff_isRegularPoint.mp (h x))))).isSubmersion

/-- A smooth map `f` is a submersion when its composite `f ∘ π` with a smooth surjection `π` is
one: by the chain rule, every differential of `f` is then surjective. The source of `π` may be
modelled on any space. -/
theorem _root_.Manifold.IsSubmersion.of_comp {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {π : M' → M} (hfπ : IsSubmersion I' J n (f ∘ π))
    (hπ : ContMDiff I' I n π) (hsurj : Surjective π) (hf : ContMDiff I J n f) (hn : 1 ≤ n) :
    IsSubmersion I J n f := by
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  refine (hf.isSubmersionOfComplement_of_surjective_mfderiv hn fun y ↦ ?_).isSubmersion
  obtain ⟨x, rfl⟩ := hsurj y
  have hs := hfπ.surjective_mfderiv hn0 x
  rw [mfderiv_comp x (hf.mdifferentiableAt hn0) (hπ.mdifferentiableAt hn0),
    ContinuousLinearMap.coe_comp] at hs
  exact hs.of_comp

/-- A submersion precomposed with a diffeomorphism is a submersion. The two manifolds related by
the diffeomorphism may have different models. -/
theorem _root_.Manifold.IsSubmersion.comp_diffeomorph {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {q : M' → N} (hq : IsSubmersion I' J n q) (φ : M ≃ₘ^n⟮I, I'⟯ M')
    (hn : 1 ≤ n) : IsSubmersion I J n (q ∘ φ) :=
  IsSubmersion.of_comp (π := φ.symm) (by simpa only [comp_def, φ.apply_symm_apply] using hq)
    φ.symm.contMDiff φ.symm.surjective (hq.contMDiff.comp φ.contMDiff) hn

omit [FiniteDimensional 𝕜 F] [IsManifold J n N] in
/-- A submersion postcomposed with a diffeomorphism is a submersion: each differential of the
composite is a surjective differential followed by a linear isomorphism. The two manifolds related
by the diffeomorphism may have different models. -/
theorem _root_.Manifold.IsSubmersion.diffeomorph_comp {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E'] [TopologicalSpace H']
    {J' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold J' n M'] (hf : IsSubmersion I J n f) (Φ : N ≃ₘ^n⟮J, J'⟯ M') (hn : 1 ≤ n) :
    IsSubmersion I J' n (Φ ∘ f) := by
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  refine ((Φ.contMDiff.comp hf.contMDiff).isSubmersionOfComplement_of_surjective_mfderiv hn
    fun x ↦ ?_).isSubmersion
  rw [mfderiv_comp x (Φ.contMDiff.mdifferentiableAt hn0) (hf.contMDiff.mdifferentiableAt hn0),
    ContinuousLinearMap.coe_comp, ← Φ.mfderivToContinuousLinearEquiv_coe hn0]
  exact (Φ.mfderivToContinuousLinearEquiv hn0 _).surjective.comp (hf.surjective_mfderiv hn0 x)

omit [FiniteDimensional 𝕜 F] in
/-- **A local diffeomorphism is a submersion.** A `C^n` local diffeomorphism (`1 ≤ n`) from a
finite-dimensional manifold with boundaryless model is a submersion: each of its differentials is
a linear isomorphism. The two manifolds may have different models. -/
theorem _root_.IsLocalDiffeomorph.isSubmersion (hf : IsLocalDiffeomorph I J n f) (hn : 1 ≤ n) :
    IsSubmersion I J n f := by
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  obtain _ | ⟨⟨x⟩⟩ := isEmpty_or_nonempty M
  · exact (isSubmersionOfComplement_iff (F := PUnit.{1}).2 fun x ↦ isEmptyElim x).isSubmersion
  -- The target model is finite-dimensional, being isomorphic to `E` through a differential.
  have : FiniteDimensional 𝕜 F :=
    (hf.mfderivToContinuousLinearEquiv hn0 x).toLinearEquiv.finiteDimensional
  refine (hf.contMDiff.isSubmersionOfComplement_of_surjective_mfderiv hn fun y ↦ ?_).isSubmersion
  rw [← hf.mfderivToContinuousLinearEquiv_coe hn0 y]
  exact (hf.mfderivToContinuousLinearEquiv hn0 y).surjective

omit [FiniteDimensional 𝕜 F] [IsManifold J n N] in
/-- A composite of `C^n` submersions (`1 ≤ n`) is a submersion: each differential of the composite
is the composite of two split-surjective differentials. The source and final target are
finite-dimensional and the source is boundaryless; the intermediate model may be any space. -/
theorem _root_.Manifold.IsSubmersion.comp {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E'] [TopologicalSpace H']
    {J' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold J' n M'] {g : N → M'} (hg : IsSubmersion J J' n g) (hf : IsSubmersion I J n f)
    (hn : 1 ≤ n) : IsSubmersion I J' n (g ∘ f) := by
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  exact (submersion_iff_split_mfderiv (hg.contMDiff.comp hf.contMDiff) hn).2 fun x ↦
    (isDiffSubmersionAt_iff.2 (hg.hasRightInverse_mfderiv hn0 (f x))).comp
      (isDiffSubmersionAt_iff.2 (hf.hasRightInverse_mfderiv hn0 x))

end NormalForm

section NormedSpace

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω} {f : E → F} {x : E}

/-- A map between finite-dimensional real or complex normed spaces that is `C^n`, `1 ≤ n`, on an
open neighbourhood of `x` and has surjective derivative at `x` has the submersion normal form at
`x`. The target is finite-dimensional as a quotient of the source. -/
theorem _root_.ContDiffOn.isSubmersionAt_of_surjective_fderiv {U : Set E}
    (hf : ContDiffOn 𝕜 n f U) (hU : IsOpen U) (hxU : x ∈ U) (hn : 1 ≤ n)
    (hs : Surjective (fderiv 𝕜 f x)) : IsSubmersionAt 𝓘(𝕜, E) 𝓘(𝕜, F) n f x := by
  have : FiniteDimensional 𝕜 F := (isRegularPoint_iff_surjective_fderiv.2 hs).finiteDimensional
  have := FiniteDimensional.completeSpace 𝕜 E
  exact (hf.isSubmersionAt_iff_surjective_fderiv hU hxU hn).2 hs

/-- A map between finite-dimensional real or complex normed spaces that is `C¹` at `x` and has
surjective derivative at `x` is a `C¹` submersion at `x`. -/
theorem _root_.ContDiffAt.isSubmersionAt_of_surjective_fderiv (hf : ContDiffAt 𝕜 1 f x)
    (hs : Surjective (fderiv 𝕜 f x)) : IsSubmersionAt 𝓘(𝕜, E) 𝓘(𝕜, F) 1 f x := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUu, hU, hxU⟩ := mem_nhds_iff.1 hu
  exact (hfu.mono hUu).isSubmersionAt_of_surjective_fderiv hU hxU le_rfl hs

/-- A surjective continuous linear map from a finite-dimensional real or complex normed space is a
`C^n` submersion for every `1 ≤ n`. -/
theorem _root_.ContinuousLinearMap.isSubmersion_of_surjective {L : E →L[𝕜] F}
    (hL : Function.Surjective L) (hn : 1 ≤ n) : IsSubmersion 𝓘(𝕜, E) 𝓘(𝕜, F) n L := by
  have : FiniteDimensional 𝕜 F := Module.Finite.of_surjective (L : E →ₗ[𝕜] F) hL
  exact (L.contMDiff.isSubmersionOfComplement_of_surjective_mfderiv hn fun y ↦ by
    rwa [L.mfderiv_eq]).isSubmersion

end NormedSpace

end TauCeti
