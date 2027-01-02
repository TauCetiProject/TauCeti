/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ConstantRank.Basic
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.FiniteDimensional.RankNormalForm

/-!
# Normal forms of analytic maps of constant rank

Let `f : M → N` be an analytic map between boundaryless analytic manifolds over a complete
nontrivially normed field of characteristic zero, such as `ℚ_p`, the target being modelled on a
finite-dimensional space. If the source model is finite-dimensional as well, then near a point
`x` around which the rank of `f` does not exceed its rank `k` at `x`, `f` reads as
`(x₁, …, x_m) ↦ (x₁, …, x_k, 0, …, 0)` in analytic coordinates centred at `x` and `f x`, with
analytic inverses
(`ContMDiffOn.exists_openPartialHomeomorph_apply_eq_dite_of_omega`). For manifolds modelled on
`𝕜^m` and `𝕜^n`, a map analytic at `a` whose rank is `k` at every point near `a` has this normal
form in charts with values in `𝕜^m` and `𝕜^n` themselves
(`ContMDiffAt.exists_openPartialHomeomorph_apply_eq_dite_of_omega`). This combines the constant rank
theorem `ContMDiffOn.exists_openPartialHomeomorph_comp_eq_mfderiv_comp_of_omega`, in which `f` is
its own derivative in suitable charts, with the rank normal form of that derivative
(`LinearMap.exists_rank_normal_form`).

The two extreme ranks give Mathlib's chart-based notions. A surjective derivative at `x` forces the
rank near `x` to be maximal, and `f` is then an analytic submersion at `x`
(`ContMDiffOn.isSubmersionAt_of_surjective_mfderiv_of_omega`), with the standard complement
`𝕜^(dim E - dim F)` when the source is finite-dimensional
(`ContMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv_of_omega`), and an open map near `x`
(`ContMDiffOn.exists_isOpen_forall_isOpen_image_of_surjective_mfderiv_of_omega`). An injective
derivative at `x` makes `f` an analytic immersion at `x`
(`ContMDiffOn.isImmersionAt_of_injective_mfderiv_of_omega`). The source of a submersion may be
modelled on any Banach space. Neither manifold needs to be Hausdorff or second-countable.
Over `ℝ` and `ℂ` the corresponding smooth statements are
`ContMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv` and
`ContMDiffOn.isImmersionAt_of_hasLeftInverse_mfderiv`; the statements here hold over every complete
field of characteristic zero, where no mean value theorem is available.

The submersion and immersion charts are the analytic coordinates above, transported from the
model vector space to the model space of the manifold
(`OpenPartialHomeomorph.transHomeomorph_toHomeomorph_symm_mem_maximalAtlas`).

## References

* P. Schneider, *p-Adic Lie Groups*, Grundlehren der mathematischen Wissenschaften 344, Springer,
  2011, §9, Proposition 9.3 (local invertibility of an analytic map whose tangent map is bijective).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Theorem 4.12 (the rank theorem).
-/

public section

open Set Function Filter Manifold Module
open scoped Topology ContDiff

section Analytic

variable {𝕜 E F H G M N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {J : ModelWithCorners 𝕜 F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold I ω M] [IsManifold J ω N]
  {f : M → N} {U : Set M} {x : M}

/-- The analytic constant rank coordinates, with the derivative at the centre read as a
continuous linear map `D` of the model spaces. Its rank is the rank of `f` at `x`, and it is
surjective or injective when the manifold derivative is. -/
private theorem exists_charts_apply_eq_of_omega [CompleteSpace E]
    (hf : ContMDiffOn I J ω f U) (hU : IsOpen U) (hx : x ∈ U)
    (hrank : ∀ y ∈ U, TauCeti.mfderivRank I J f y ≤ TauCeti.mfderivRank I J f x) :
    ∃ (φ : OpenPartialHomeomorph M E) (ψ : OpenPartialHomeomorph N F) (D : E →L[𝕜] F),
      x ∈ φ.source ∧ φ.source ⊆ U ∧ φ x = 0 ∧
      ContMDiffOn I 𝓘(𝕜, E) ω φ φ.source ∧
      ContMDiffOn 𝓘(𝕜, E) I ω φ.symm φ.target ∧
      ψ (f x) = 0 ∧ ContMDiffOn J 𝓘(𝕜, F) ω ψ ψ.source ∧
      ContMDiffOn 𝓘(𝕜, F) J ω ψ.symm ψ.target ∧
      MapsTo f φ.source ψ.source ∧ (∀ y ∈ φ.source, ψ (f y) = D (φ y)) ∧
      finrank 𝕜 (LinearMap.range D.toLinearMap) = TauCeti.mfderivRank I J f x ∧
      (Surjective (mfderiv I J f x) → Surjective D) ∧
      (Injective (mfderiv I J f x) → Injective D) := by
  obtain ⟨φ, ψ, hxφ, hφU, hφx, hφ, hφi, hψx, hψ, hψi, hmap, hlin⟩ :=
    hf.exists_openPartialHomeomorph_comp_eq_mfderiv_comp_of_omega hU hx hrank
  let cI := tangentSpaceCastModel I x
  let cJ := tangentSpaceCastModel J (f x)
  refine ⟨φ, ψ, cJ.toContinuousLinearMap ∘L mfderiv I J f x ∘L cI.symm.toContinuousLinearMap,
    hxφ, hφU, hφx, hφ, hφi, hψx, hψ, hψi, hmap, fun y hy ↦ by simpa using hlin y hy, ?_,
    fun hs ↦ cJ.surjective.comp (hs.comp cI.symm.surjective),
    fun hi ↦ cJ.injective.comp (hi.comp cI.symm.injective)⟩
  rw [TauCeti.mfderivRank_def]
  exact LinearMap.finrank_range_comp_comp _ (mfderiv I J f x).toLinearMap _ cJ.injective
    cI.symm.surjective

/-- The analytic constant rank coordinates with values in `𝕜^m` and `𝕜^n`, for any presentation
`m` and `n` of the dimensions of the model spaces. -/
private theorem exists_coordinates_apply_eq_dite_of_omega [FiniteDimensional 𝕜 E] {m n : ℕ}
    (hm : finrank 𝕜 E = m) (hn : finrank 𝕜 F = n)
    (hf : ContMDiffOn I J ω f U) (hU : IsOpen U) (hx : x ∈ U)
    (hrank : ∀ y ∈ U, TauCeti.mfderivRank I J f y ≤ TauCeti.mfderivRank I J f x) :
    ∃ (φ : OpenPartialHomeomorph M (Fin m → 𝕜)) (ψ : OpenPartialHomeomorph N (Fin n → 𝕜)),
      x ∈ φ.source ∧ φ.source ⊆ U ∧ φ x = 0 ∧
      ContMDiffOn I 𝓘(𝕜, Fin m → 𝕜) ω φ φ.source ∧
      ContMDiffOn 𝓘(𝕜, Fin m → 𝕜) I ω φ.symm φ.target ∧
      ψ (f x) = 0 ∧ ContMDiffOn J 𝓘(𝕜, Fin n → 𝕜) ω ψ ψ.source ∧
      ContMDiffOn 𝓘(𝕜, Fin n → 𝕜) J ω ψ.symm ψ.target ∧
      MapsTo f φ.source ψ.source ∧
      ∀ y ∈ φ.source, ∀ j : Fin n, ψ (f y) j =
        if h : (j : ℕ) < TauCeti.mfderivRank I J f x then
          φ y ⟨j, h.trans_le (hm ▸ TauCeti.mfderivRank_le_finrank_source)⟩ else 0 := by
  subst hm hn
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨φ, ψ, D, hxφ, hφU, hφx, hφ, hφi, hψx, hψ, hψi, hmap, hD, hrk, -, -⟩ :=
    exists_charts_apply_eq_of_omega hf hU hx hrank
  -- Put the derivative into rank normal form by linear changes of coordinates.
  obtain ⟨A₀, B₀, hAB⟩ := D.toLinearMap.exists_rank_normal_form
  let A := A₀.toContinuousLinearEquiv
  let B := B₀.toContinuousLinearEquiv
  refine ⟨φ.transHomeomorph A.toHomeomorph, ψ.transHomeomorph B.toHomeomorph, hxφ, hφU,
    by simp [hφx], A.contDiff.contMDiff.comp_contMDiffOn hφ,
    hφi.comp A.symm.contDiff.contMDiff.contMDiffOn fun _ hv ↦ hv, by simp [hψx],
    B.contDiff.contMDiff.comp_contMDiffOn hψ,
    hψi.comp B.symm.contDiff.contMDiff.contMDiffOn fun _ hv ↦ hv, hmap, fun y hy j ↦ ?_⟩
  have h := hAB (φ y) j
  rw [ContinuousLinearMap.coe_coe, ← hD y hy] at h
  simpa [A, B, hrk] using h

/-- **The analytic constant rank theorem in coordinates.** Let `f : M → N` be an analytic map
between boundaryless analytic manifolds over a complete nontrivially normed field of characteristic
zero, such as `ℚ_p`, modelled on finite-dimensional spaces of dimensions `m` and `n`. If the rank of
`f` on an open neighbourhood of `x` does not exceed its rank `k` at `x`, for instance if it is
constant there, then `f` reads as `(x₁, …, x_m) ↦ (x₁, …, x_k, 0, …, 0)` in analytic coordinates
`φ` at `x` and `ψ` at `f x` with values in `𝕜^m` and `𝕜^n`, centred at zero and with analytic
inverses. The source of `φ` lies inside the prescribed open set and is mapped by `f` into the
source of `ψ`. -/
theorem ContMDiffOn.exists_openPartialHomeomorph_apply_eq_dite_of_omega [FiniteDimensional 𝕜 E]
    (hf : ContMDiffOn I J ω f U) (hU : IsOpen U) (hx : x ∈ U)
    (hrank : ∀ y ∈ U, TauCeti.mfderivRank I J f y ≤ TauCeti.mfderivRank I J f x) :
    ∃ (φ : OpenPartialHomeomorph M (Fin (finrank 𝕜 E) → 𝕜))
      (ψ : OpenPartialHomeomorph N (Fin (finrank 𝕜 F) → 𝕜)),
      x ∈ φ.source ∧ φ.source ⊆ U ∧ φ x = 0 ∧
      ContMDiffOn I 𝓘(𝕜, Fin (finrank 𝕜 E) → 𝕜) ω φ φ.source ∧
      ContMDiffOn 𝓘(𝕜, Fin (finrank 𝕜 E) → 𝕜) I ω φ.symm φ.target ∧
      ψ (f x) = 0 ∧ ContMDiffOn J 𝓘(𝕜, Fin (finrank 𝕜 F) → 𝕜) ω ψ ψ.source ∧
      ContMDiffOn 𝓘(𝕜, Fin (finrank 𝕜 F) → 𝕜) J ω ψ.symm ψ.target ∧
      MapsTo f φ.source ψ.source ∧
      ∀ y ∈ φ.source, ∀ j : Fin (finrank 𝕜 F), ψ (f y) j =
        if h : (j : ℕ) < TauCeti.mfderivRank I J f x then
          φ y ⟨j, h.trans_le TauCeti.mfderivRank_le_finrank_source⟩ else 0 :=
  exists_coordinates_apply_eq_dite_of_omega rfl rfl hf hU hx hrank

/-- **The analytic constant rank theorem on manifolds modelled on `𝕜^m` and `𝕜^n`.** Let
`f : M → N` be a map of analytic manifolds over a complete nontrivially normed field of
characteristic zero, modelled on `𝕜^m` and `𝕜^n`, analytic at `a`, whose tangent map has rank `k`
at every point near `a`. Then there are analytic charts `φ` at `a` and `ψ` at `f a`, centred at zero
and with analytic inverses, such that `f` maps the source of `φ` into the source of `ψ` and
`ψ ∘ f ∘ φ⁻¹ (x₁, …, x_m) = (x₁, …, x_k, 0, …, 0)`. The bound `k ≤ m`, which follows from the rank
hypothesis, is only needed to state the coordinate formula. -/
theorem ContMDiffAt.exists_openPartialHomeomorph_apply_eq_dite_of_omega {m n k : ℕ} (hkm : k ≤ m)
    [ChartedSpace (Fin m → 𝕜) M] [IsManifold 𝓘(𝕜, Fin m → 𝕜) ω M]
    [ChartedSpace (Fin n → 𝕜) N] [IsManifold 𝓘(𝕜, Fin n → 𝕜) ω N] {f : M → N} {a : M}
    (ha : ContMDiffAt 𝓘(𝕜, Fin m → 𝕜) 𝓘(𝕜, Fin n → 𝕜) ω f a)
    (hrank : ∀ᶠ y in 𝓝 a, TauCeti.mfderivRank 𝓘(𝕜, Fin m → 𝕜) 𝓘(𝕜, Fin n → 𝕜) f y = k) :
    ∃ (φ : OpenPartialHomeomorph M (Fin m → 𝕜)) (ψ : OpenPartialHomeomorph N (Fin n → 𝕜)),
      a ∈ φ.source ∧ f a ∈ ψ.source ∧ φ a = 0 ∧ ψ (f a) = 0 ∧
      ContMDiffOn 𝓘(𝕜, Fin m → 𝕜) 𝓘(𝕜, Fin m → 𝕜) ω φ φ.source ∧
      ContMDiffOn 𝓘(𝕜, Fin m → 𝕜) 𝓘(𝕜, Fin m → 𝕜) ω φ.symm φ.target ∧
      ContMDiffOn 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜) ω ψ ψ.source ∧
      ContMDiffOn 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜) ω ψ.symm ψ.target ∧
      MapsTo f φ.source ψ.source ∧
      ∀ y ∈ φ.source, ∀ j : Fin n,
        ψ (f y) j = if h : (j : ℕ) < k then φ y ⟨j, h.trans_le hkm⟩ else 0 := by
  -- An open neighbourhood of `a` on which `f` is analytic of rank `k`.
  obtain ⟨u, hu, hfu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 ha
  obtain ⟨U, hUs, hU, haU⟩ := mem_nhds_iff.1 (inter_mem hu hrank)
  have hk : TauCeti.mfderivRank 𝓘(𝕜, Fin m → 𝕜) 𝓘(𝕜, Fin n → 𝕜) f a = k := (hUs haU).2
  obtain ⟨φ, ψ, haφ, -, hφa, hφ, hφi, hψa, hψ, hψi, hmap, hcoord⟩ :=
    exists_coordinates_apply_eq_dite_of_omega (finrank_fin_fun 𝕜) (finrank_fin_fun 𝕜)
      (hfu.mono fun y hy ↦ (hUs hy).1) hU haU fun y hy ↦ by rw [(hUs hy).2, hk]
  refine ⟨φ, ψ, haφ, hmap haφ, hφa, hψa, hφ, hφi, hψ, hψi, hmap, fun y hy j ↦ ?_⟩
  rw [hcoord y hy j]
  subst hk
  rfl

/-- The analytic submersion normal form at a point of surjective derivative, with complement the
kernel of the derivative read in the model spaces. -/
private theorem exists_isSubmersionAtOfComplement_ker_of_omega [CompleteSpace E]
    (hf : ContMDiffOn I J ω f U) (hU : IsOpen U) (hx : x ∈ U)
    (hs : Surjective (mfderiv I J f x)) :
    ∃ D : E →L[𝕜] F, Surjective D ∧ IsSubmersionAtOfComplement D.ker I J ω f x := by
  have hrank (y : M) (_ : y ∈ U) : TauCeti.mfderivRank I J f y ≤ TauCeti.mfderivRank I J f x := by
    rw [(TauCeti.isRegularPoint_iff_mfderivRank_eq (I := I) (J := J)).1
      (TauCeti.isRegularPoint_iff.2 hs)]
    exact TauCeti.mfderivRank_le_finrank_target
  obtain ⟨φ, ψ, D, hxφ, -, -, hφ, hφi, -, hψ, hψi, hmap, hD, -, hDs, -⟩ :=
    exists_charts_apply_eq_of_omega hf hU hx hrank
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  -- Split the source model as the target model times the kernel of the derivative.
  let L := D.implicitCoordEquiv (LinearMap.range_eq_top.2 (hDs hs))
    D.ker_closedComplemented_of_finiteDimensional_range
  exact ⟨D, hDs hs, IsSubmersionAtOfComplement.mk_of_charts L
    (φ.transHomeomorph I.toHomeomorph.symm) (ψ.transHomeomorph J.toHomeomorph.symm) hxφ
    (hmap hxφ) (φ.transHomeomorph_toHomeomorph_symm_mem_maximalAtlas hφ hφi)
    (ψ.transHomeomorph_toHomeomorph_symm_mem_maximalAtlas hψ hψi) (fun y hy ↦ hmap hy)
    fun v hv ↦
      (OpenPartialHomeomorph.eqOn_extend_transHomeomorph_toHomeomorph_symm hD hv).trans
        (by simp [L])⟩

/-- **Analytic submersions from surjective derivatives.** Over a complete nontrivially normed field
of characteristic zero, such as `ℚ_p`, an analytic map from a boundaryless analytic Banach manifold
to a boundaryless analytic manifold with finite-dimensional model is an analytic submersion at
every point where its derivative is surjective. Only analyticity on an open neighbourhood of the
point is assumed: the rank near the point cannot exceed the dimension of the target. -/
theorem ContMDiffOn.isSubmersionAt_of_surjective_mfderiv_of_omega [CompleteSpace E]
    (hf : ContMDiffOn I J ω f U) (hU : IsOpen U) (hx : x ∈ U)
    (hs : Surjective (mfderiv I J f x)) :
    IsSubmersionAt I J ω f x :=
  (exists_isSubmersionAtOfComplement_ker_of_omega hf hU hx hs).choose_spec.2.isSubmersionAt

/-- **Analytic submersions with the standard complement.** If the source model is
finite-dimensional as well, the analytic submersion normal form of
`ContMDiffOn.isSubmersionAt_of_surjective_mfderiv_of_omega` can be taken with complement
`𝕜^(dim E - dim F)`. -/
theorem ContMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv_of_omega
    [FiniteDimensional 𝕜 E] (hf : ContMDiffOn I J ω f U) (hU : IsOpen U) (hx : x ∈ U)
    (hs : Surjective (mfderiv I J f x)) :
    IsSubmersionAtOfComplement (Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) I J ω f x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨D, hDs, h⟩ := exists_isSubmersionAtOfComplement_ker_of_omega hf hU hx hs
  refine (IsSubmersionAtOfComplement.congr_F (ContinuousLinearEquiv.ofFinrankEq ?_)).1 h
  rw [finrank_fin_fun]
  exact D.toLinearMap.finrank_ker_eq_sub_of_surjective hDs

/-- **Analytic submersions are open near the point.** Under the hypotheses of
`ContMDiffOn.isSubmersionAt_of_surjective_mfderiv_of_omega`, `f` maps every open set contained in
some open neighbourhood of `x` to an open set, by
`Manifold.IsSubmersionAt.exists_isOpen_forall_isOpen_image`. -/
theorem ContMDiffOn.exists_isOpen_forall_isOpen_image_of_surjective_mfderiv_of_omega
    [CompleteSpace E] (hf : ContMDiffOn I J ω f U) (hU : IsOpen U) (hx : x ∈ U)
    (hs : Surjective (mfderiv I J f x)) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∀ s ⊆ V, IsOpen s → IsOpen (f '' s) :=
  (hf.isSubmersionAt_of_surjective_mfderiv_of_omega hU hx hs).exists_isOpen_forall_isOpen_image

/-- **Analytic immersions from injective derivatives.** Over a complete nontrivially normed field
of characteristic zero, such as `ℚ_p`, an analytic map between boundaryless analytic manifolds,
the target having a finite-dimensional model, is an analytic immersion at every point where its
derivative is injective. Only analyticity on an open neighbourhood of the point is assumed: the
rank near the point cannot exceed the dimension of the source, which is finite since the
derivative embeds it into the target model. -/
theorem ContMDiffOn.isImmersionAt_of_injective_mfderiv_of_omega
    (hf : ContMDiffOn I J ω f U) (hU : IsOpen U) (hx : x ∈ U)
    (hi : Injective (mfderiv I J f x)) :
    IsImmersionAt I J ω f x := by
  have : FiniteDimensional 𝕜 E :=
    FiniteDimensional.of_injective (mfderiv I J f x).toLinearMap hi
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  have hrank (y : M) (_ : y ∈ U) : TauCeti.mfderivRank I J f y ≤ TauCeti.mfderivRank I J f x := by
    rw [TauCeti.mfderivRank_def I J f x, LinearMap.finrank_range_of_inj hi]
    exact TauCeti.mfderivRank_le_finrank_source
  obtain ⟨φ, ψ, D, hxφ, -, -, hφ, hφi, -, hψ, hψi, hmap, hD, -, -, hDi⟩ :=
    exists_charts_apply_eq_of_omega hf hU hx hrank
  -- Complete the derivative to an isomorphism with a complement of its range.
  obtain ⟨C, hC⟩ := D.range.exists_isCompl
  have : CompleteSpace C := FiniteDimensional.completeSpace 𝕜 C
  let L := D.coprodSubtypeLEquivOfIsCompl hC (LinearMap.ker_eq_bot.2 (hDi hi))
  refine (IsImmersionAtOfComplement.mk_of_charts (F := C) L
    (φ.transHomeomorph I.toHomeomorph.symm) (ψ.transHomeomorph J.toHomeomorph.symm) hxφ
    (hmap hxφ) (φ.transHomeomorph_toHomeomorph_symm_mem_maximalAtlas hφ hφi)
    (ψ.transHomeomorph_toHomeomorph_symm_mem_maximalAtlas hψ hψi) (fun y hy ↦ hmap hy)
    fun v hv ↦
      (OpenPartialHomeomorph.eqOn_extend_transHomeomorph_toHomeomorph_symm hD hv).trans (by
      rw [comp_apply, ← ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.coe_coprodSubtypeLEquivOfIsCompl]
      simp)).isImmersionAt

end Analytic
