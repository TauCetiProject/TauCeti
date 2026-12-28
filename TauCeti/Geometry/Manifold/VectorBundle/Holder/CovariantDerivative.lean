/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.FDeriv
public import TauCeti.Analysis.Holder.Product
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Inclusion
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas

/-!
# Covariant derivatives on Hölder sections and the connection norm

Let `M` be a smooth manifold without boundary modelled on a finite-dimensional real normed space
`E`, and `V → M` a smooth real vector bundle with finite-dimensional model fibre `F` and a finite
bundle atlas `A` (so `M` is compact) whose chart images are convex, for instance balls
(`TauCeti.FiniteBundleAtlas.exists_image_eq_ball`). For `α ≤ 1`, a `C^{k+1}` covariant derivative
`∇` on `V` is a bounded operator

`∇ : C^{k+1,α}(V) → C^{k,α}(T*M ⊗ V)`

from the Hölder space `TauCeti.HolderSection A (k + 1) α` of sections to the Hölder space
`TauCeti.HolderSection A.tangentHom k α` of `V`-valued one-forms, for every `k`
(`IsCovariantDerivativeOn.holderL`). It sends an element to the covariant derivative of its
underlying section (`IsCovariantDerivativeOn.toSection_holderL`): in chart `i` a section with
reading `sᵢ` is sent to `d sᵢ + Zᵢ sᵢ`, where `Zᵢ` is the connection form of `∇` in the frame of
chart `i` (`IsCovariantDerivativeOn.coord_tangentHom_eq_fderiv_add_chartZeroOrder`). The derivative
loses one order, `TauCeti.CkHolderSpaceOn.fderivL`, and the connection form is `C^{k+1}` on a
neighbourhood of the compact closure of the chart image, so it is a bounded coefficient in
`C^{k,α}` of the convex chart image (`ContinuousLinearMap.compCkHolderOn₂`). In particular `∇`
maps sections with `C^{k+1,α}` readings to one-forms with `C^{k,α}` readings
(`IsCovariantDerivativeOn.memHolderSection_tangentHom`).

Conversely, `∇` detects Hölder regularity: a differentiable section `s` is of class `C^{k+1,α}` as
soon as `∇s` is of class `C^{k,α}` (`IsCovariantDerivativeOn.memHolderSection_succ_iff`). In chart
`i` one has `d sᵢ = (∇s)ᵢ - Zᵢ sᵢ`. So `d sᵢ` is bounded, hence `sᵢ` is Lipschitz on the convex
chart image and in `C^{0,α}`, and each further order of regularity of `sᵢ` gives one of `d sᵢ`, up
to the order `k` of `∇s`.

**The connection norm.** Measuring the top derivative through `∇` instead of the charts gives an
equivalent norm: there is `C` with

`‖u‖_{C^{k+1,α}} ≤ C (‖u‖_{C^{k,α}} + ‖∇u‖_{C^{k,α}})`

for every `u ∈ C^{k+1,α}(V)`
(`IsCovariantDerivativeOn.exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL`), where
`‖u‖_{C^{k,α}}` is the norm of `u` in `C^{k,α}(V)` (`TauCeti.HolderSection.inclusionSuccL`), while
the reverse bound holds because both maps are bounded
(`IsCovariantDerivativeOn.exists_norm_inclusionSuccL_add_norm_holderL_le`). Indeed, in chart `i`
the `C^{k+1,α}` norm of `uᵢ` is its supremum norm plus the `C^{k,α}` norm of `d uᵢ`
(`TauCeti.CkHolderSpaceOn.norm_eq_norm_toBoundedContinuousFunction_add_norm_fderivL`), and
`d uᵢ = (∇u)ᵢ - Zᵢ uᵢ`. This is the Hölder counterpart of the connection norm on Sobolev sections
(`IsCovariantDerivativeOn.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevL`). By induction on
`k` the lower order part `‖u‖_{C^{k,α}}` may be replaced by a bound on the chart readings of `u`
(`IsCovariantDerivativeOn.exists_norm_le_mul_add_norm_holderL`).

## Main definitions

* `IsCovariantDerivativeOn.holderL`: a `C^{k+1}` covariant derivative as a bounded operator from
  `C^{k+1,α}` sections to `C^{k,α}` one-forms.

## Main results

* `IsCovariantDerivativeOn.toSection_holderL`: the operator is `∇` on the underlying sections.
* `IsCovariantDerivativeOn.memHolderSection_tangentHom`: `∇` maps `C^{k+1,α}` sections to
  `C^{k,α}` one-forms.
* `IsCovariantDerivativeOn.memHolderSection_succ_iff`: a section is of class `C^{k+1,α}` exactly
  when it is differentiable and its covariant derivative is of class `C^{k,α}`.
* `IsCovariantDerivativeOn.exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL`: the
  finite-chart norm of `C^{k+1,α}(V)` is bounded by the connection norm
  `‖u‖_{C^{k,α}} + ‖∇u‖_{C^{k,α}}`.
* `IsCovariantDerivativeOn.exists_norm_inclusionSuccL_add_norm_holderL_le`: the connection norm
  is bounded by the finite-chart norm, so the two norms are equivalent.
* `IsCovariantDerivativeOn.exists_norm_le_mul_add_norm_holderL`: the finite-chart norm is bounded
  by the supremum of the chart readings plus `‖∇u‖_{C^{k,α}}`.

## References

* M. E. Taylor, *Partial Differential Equations III*, Chapter 13, for Hölder spaces on compact
  manifolds defined through finitely many charts.
* D. Gilbarg and N. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 4.1, for the Hölder norms of derivatives and products on a domain.
-/

public section

noncomputable section

open Bundle Set TauCeti TauCeti.FiniteBundleAtlas
open scoped Manifold ContDiff NNReal

namespace IsCovariantDerivativeOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {cov : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x} {k : ℕ}
  (hcov : IsCovariantDerivativeOn F cov) (hs : ContMDiffCovariantDerivativeOn F (k + 1) cov univ)
  (A : FiniteBundleAtlas E M F V) (hconv : ∀ i, Convex ℝ (A.image i : Set E))
  {α : ℝ≥0} (hα : α ≤ 1)

/-! ### The connection forms as Hölder coefficients -/

include hcov hs hα in
/-- The connection form `Zᵢ` of `∇` in chart `i` is `C^{k+1}` on a neighbourhood of the compact
closure of the chart image, so it agrees there with an element of `C^{k,α}` of the chart image. -/
private theorem exists_chartZeroOrder_eq (i : Fin A.n) :
    ∃ Z : CkHolderSpaceOn k α (A.image i) (F →L[ℝ] E →L[ℝ] F),
      ∀ y : A.image i, Z y = A.chartZeroOrder cov i y :=
  -- `contDiffOn_chartZeroOrder` asks for the order `k + 1` to be at most `∞` as an instance.
  have : ENat.LEInfty ((k : ℕ∞ω) + 1) := ⟨mod_cast le_top⟩
  CkHolderSpaceOn.exists_apply_eq_of_contDiffOn_of_isCompact
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet)
    ((hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs)
    (A.isCompact_closure_image i) (A.closure_image_subset_target_inter_preimage_baseSet i)
    subset_closure hα

/-- The connection form `Zᵢ` of `∇` in chart `i`, as a coefficient in `C^{k,α}` of the chart
image. -/
private def chartZeroOrderHolder (i : Fin A.n) :
    CkHolderSpaceOn k α (A.image i) (F →L[ℝ] E →L[ℝ] F) :=
  (exists_chartZeroOrder_eq hcov hs A hα i).choose

private theorem chartZeroOrderHolder_apply (i : Fin A.n) (y : A.image i) :
    chartZeroOrderHolder (k := k) hcov hs A hα i y = A.chartZeroOrder cov i y := by
  rw [chartZeroOrderHolder]
  exact (exists_chartZeroOrder_eq hcov hs A hα i).choose_spec y

/-! ### The realization -/

/-- In chart `i`, the operator `uᵢ ↦ d uᵢ + Zᵢ uᵢ` from `C^{k+1,α}` to `C^{k,α}` of the chart
image, read on the chart image of the atlas of one-forms. -/
private def componentL (i : Fin A.n) :
    CkHolderSpaceOn (k + 1) α (A.image i) F →L[ℝ]
      CkHolderSpaceOn k α (A.tangentHom.image i) (E →L[ℝ] F) :=
  (CkHolderSpaceOn.restrictL (A.image_tangentHom i).le).comp
    (CkHolderSpaceOn.fderivL k α (A.image i) F +
      ((ContinuousLinearMap.id ℝ (F →L[ℝ] E →L[ℝ] F)).compCkHolderOn₂ (hconv i) hα
        (chartZeroOrderHolder hcov hs A hα i)).comp
        (CkHolderSpaceOn.inclusionSuccL (hconv i) hα))

private theorem componentL_apply (i : Fin A.n) (u : CkHolderSpaceOn (k + 1) α (A.image i) F)
    (y : A.tangentHom.image i) :
    componentL hcov hs A hconv hα i u y =
      CkHolderSpaceOn.fderivL k α (A.image i) F u ⟨y, (A.image_tangentHom i).le y.property⟩ +
        A.chartZeroOrder cov i y (u ⟨y, (A.image_tangentHom i).le y.property⟩) := by
  simp only [componentL, CkHolderSpaceOn.restrictL_apply, add_apply,
    ContinuousLinearMap.comp_apply, CkHolderSpaceOn.coe_add, Pi.add_apply,
    ContinuousLinearMap.compCkHolderOn₂_apply,
    ContinuousLinearMap.id_apply, CkHolderSpaceOn.inclusionSuccL_apply,
    chartZeroOrderHolder_apply]

include hcov in
/-- In chart `i`, the operator `componentL` sends the reading of an element of `C^{k+1,α}(V)` to
the reading of the covariant derivative of its underlying section. -/
private theorem componentL_apply_coe (w : HolderSection A (k + 1) α) (i : Fin A.n)
    (y : A.tangentHom.image i) :
    componentL hcov hs A hconv hα i
        ((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i) y =
      A.tangentHom.coord i (cov (HolderSection.toSection w)) y := by
  have hy : (y : E) ∈ A.image i := (A.image_tangentHom i).le y.property
  rw [componentL_apply,
    (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hy
      (HolderSection.mdifferentiableAt_toSection w _),
    CkHolderSpaceOn.fderivL_apply_eq_fderiv _ (HolderSection.coord_toSection w i),
    ← HolderSection.coord_toSection w i ⟨y, hy⟩]

-- The components are stated one chart at a time: a statement about the whole tuple would carry
-- the module structure of the finite product of the spaces `C^{k,α}` of one-forms, whose
-- consistency check unfolds the Hölder spaces and exceeds the default heartbeat budget.
include hcov in
/-- The chart components of the realization of an element of `C^{k+1,α}(V)` are those of a
`C^{k,α}` one-form. -/
private theorem componentL_mem (w : HolderSection A (k + 1) α) :
    (fun i : Fin A.tangentHom.n ↦ componentL hcov hs A hconv hα i
        ((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i)) ∈
      A.tangentHom.holderSections k α :=
  mem_holderSections_iff.2
    ⟨cov (HolderSection.toSection w), componentL_apply_coe hcov hs A hconv hα w⟩

/-- **The realization of a `C^{k+1}` covariant derivative** `∇` as a bounded operator
`C^{k+1,α}(V) → C^{k,α}(T*M ⊗ V)`, for an atlas with convex chart images and `α ≤ 1`. It sends an
element to the covariant derivative of its underlying section
(`IsCovariantDerivativeOn.toSection_holderL`); in chart `i` a section with reading `sᵢ` is sent to
`d sᵢ + Zᵢ sᵢ`, for the connection form `Zᵢ` of `∇` in chart `i`. -/
def holderL : HolderSection A (k + 1) α →L[ℝ] HolderSection A.tangentHom k α :=
  -- The charts of the atlas of one-forms are those of `A`, so `Fin A.tangentHom.n` is `Fin A.n`.
  ((ContinuousLinearMap.pi
      (φ := fun i : Fin A.tangentHom.n ↦
        CkHolderSpaceOn k α (A.tangentHom.image i) (E →L[ℝ] F)) fun i ↦
      (componentL hcov hs A hconv hα i).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun i : Fin A.n ↦ CkHolderSpaceOn (k + 1) α (A.image i) F) i)).comp
    (A.holderSections (k + 1) α).subtypeL).codRestrict
    (A.tangentHom.holderSections k α) (componentL_mem hcov hs A hconv hα)

/-- The chart components of the realization are the operators `componentL` of the charts. -/
private theorem coe_holderL_apply (w : HolderSection A (k + 1) α) (i : Fin A.tangentHom.n) :
    (hcov.holderL hs A hconv hα w :
        ∀ i : Fin A.tangentHom.n, CkHolderSpaceOn k α (A.tangentHom.image i) (E →L[ℝ] F)) i =
      componentL hcov hs A hconv hα i
        ((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i) :=
  (rfl)

/-- **The realization is the covariant derivative.** The underlying one-form of the realization
of an element of `C^{k+1,α}(V)` is the covariant derivative of its underlying section. -/
@[simp]
theorem toSection_holderL (w : HolderSection A (k + 1) α) :
    HolderSection.toSection (hcov.holderL hs A hconv hα w) = cov (HolderSection.toSection w) :=
  HolderSection.toSection_eq_iff.2 fun i y ↦ by
    rw [coe_holderL_apply, componentL_apply_coe hcov hs A hconv hα w i y]

/-- **The chart formula.** In chart `i`, the covariant derivative of the underlying section of an
element of `C^{k+1,α}(V)` reads as `d sᵢ + Zᵢ sᵢ`, for the reading `sᵢ` of the section and the
connection form `Zᵢ` of `∇` in chart `i`. -/
theorem coord_toSection_holderL (w : HolderSection A (k + 1) α) {i : Fin A.n} {y : E}
    (hy : y ∈ A.image i) :
    A.tangentHom.coord i (HolderSection.toSection (hcov.holderL hs A hconv hα w)) y =
      fderiv ℝ (A.coord i (HolderSection.toSection w)) y +
        A.chartZeroOrder cov i y (A.coord i (HolderSection.toSection w) y) := by
  rw [toSection_holderL]
  exact (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hy
    (HolderSection.mdifferentiableAt_toSection w _)

/-! ### Regularity from the covariant derivative -/

include hcov in
/-- A `C^{k+2}` covariant derivative is `C^{k+1}`. -/
private theorem contMDiffCovariantDerivativeOn_of_succ
    (hs : ContMDiffCovariantDerivativeOn F ((k + 1 : ℕ) + 1) cov univ) :
    ContMDiffCovariantDerivativeOn F (k + 1) cov univ := by
  have : ENat.LEInfty (((k + 1 : ℕ) : ℕ∞ω) + 1) := ⟨mod_cast le_top⟩
  have : ContMDiffVectorBundle (((k + 1 : ℕ) : ℕ∞ω) + 1 + 1) F V 𝓘(ℝ, E) :=
    .of_le (n := ∞) (mod_cast le_top)
  have h : CovariantDerivative.ContMDiffCovariantDerivative
      (⟨cov, hcov⟩ : CovariantDerivative 𝓘(ℝ, E) F V) (((k + 1 : ℕ) : ℕ∞ω) + 1) := ⟨hs⟩
  exact (h.of_le (m := (k : ℕ∞ω) + 1) (mod_cast (k + 1).le_succ)).contMDiff

omit [FiniteDimensional ℝ E] [T2Space M] in
include hcov in
/-- In chart `i`, the reading of a differentiable section `s` has derivative `(∇s)ᵢ - Zᵢ sᵢ`. -/
private theorem fderiv_coord_eq {s : ∀ x, V x}
    (hs : MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) fun x ↦ TotalSpace.mk' F x (s x))
    {i : Fin A.n} {y : E} (hy : y ∈ A.image i) :
    fderiv ℝ (A.coord i s) y =
      A.tangentHom.coord i (cov s) y - A.chartZeroOrder cov i y (A.coord i s y) := by
  rw [(hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hy (hs _),
    add_sub_cancel_right]

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- The reading of a differentiable section in chart `i` is differentiable on the chart image. -/
private theorem differentiableOn_coord {s : ∀ x, V x}
    (hs : MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) fun x ↦ TotalSpace.mk' F x (s x))
    (i : Fin A.n) : DifferentiableOn ℝ (A.coord i s) (A.image i) := fun y hy ↦ by
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  exact (A.differentiableAt_coord (hs x) hx).differentiableWithinAt

include hcov hs hα hconv in
/-- One order of regularity: a differentiable section of class `C^{k,α}` whose covariant derivative
is of class `C^{k,α}` is of class `C^{k+1,α}`. -/
private theorem memHolderSection_succ_of_memHolderSection {s : ∀ x, V x}
    (hd : MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) fun x ↦ TotalSpace.mk' F x (s x))
    (h : A.MemHolderSection k α s) (h' : A.tangentHom.MemHolderSection k α (cov s)) :
    A.MemHolderSection (k + 1) α s := memHolderSection_iff.2 fun i ↦ by
  obtain ⟨f, hf⟩ := memHolderSection_iff.1 h i
  obtain ⟨g, hg⟩ := memHolderSection_iff.1 h' i
  obtain ⟨Z, hZ⟩ := exists_chartZeroOrder_eq hcov hs A hα i
  refine CkHolderSpaceOn.exists_apply_eq_of_forall_fderiv_eq (differentiableOn_coord A hd i)
    (C := ‖f‖) (fun y hy ↦ hf ⟨y, hy⟩ ▸ f.norm_apply_le _)
    (CkHolderSpaceOn.restrictL (A.image_tangentHom i).ge g -
      (ContinuousLinearMap.id ℝ (F →L[ℝ] E →L[ℝ] F)).compCkHolderOn₂ (hconv i) hα Z f)
    fun y ↦ ?_
  rw [fderiv_coord_eq hcov A hd y.property, CkHolderSpaceOn.coe_sub, Pi.sub_apply,
    CkHolderSpaceOn.restrictL_apply, hg, ContinuousLinearMap.compCkHolderOn₂_apply,
    ContinuousLinearMap.id_apply, hZ, hf]

include hcov hs hα hconv in
/-- **The order zero.** There is `C` such that a differentiable section `s` with readings bounded by
`B` and with `‖(∇s)ᵢ‖ ≤ N` in every chart `i` has chart readings in `C^{0,α}` of norm at most
`C (B + N)`. -/
private theorem exists_forall_exists_eq_coord_of_norm_le :
    ∃ C : ℝ≥0, ∀ (s : ∀ x, V x) (B N : ℝ≥0),
      MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) →
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i s y‖ ≤ B) →
      (∀ i : Fin A.n, ∀ y ∈ A.image i, ‖A.tangentHom.coord i (cov s) y‖ ≤ N) →
      ∀ i, ∃ f : CkHolderSpaceOn 0 α (A.image i) F,
        (∀ y : A.image i, f y = A.coord i s y) ∧ ‖f‖ ≤ C * (B + N) := by
  have : ENat.LEInfty ((k : ℕ∞ω) + 1) := ⟨mod_cast le_top⟩
  -- The connection forms are bounded on the chart images, uniformly over the charts.
  choose c₀ hc₀ using fun i ↦ A.exists_norm_chartZeroOrder_apply_le_of_continuousOn
    ((hcov.mono (subset_univ (A.triv i).baseSet)).contDiffOn_chartZeroOrder hs).continuousOn
  obtain ⟨c, hc⟩ := Finite.exists_le fun i ↦ (c₀ i).toNNReal
  refine ⟨3 + c, fun s B N hd hB hN i ↦ ?_⟩
  obtain ⟨f, hf, hfn⟩ := CkHolderSpaceOn.exists_apply_eq_of_norm_fderiv_le (hconv i) hα
    (differentiableOn_coord A hd i) (N₀ := B) (N₁ := N + c * B) (hB i) fun y hy ↦ by
      rw [fderiv_coord_eq hcov A hd hy]
      refine (norm_sub_le _ _).trans ?_
      push_cast
      exact add_le_add (hN i y hy) ((hc₀ i y (subset_closure hy) _).trans
        (mul_le_mul ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (hc i))) (hB i y hy)
          (norm_nonneg _) c.coe_nonneg))
  refine ⟨f, hf, hfn.trans ?_⟩
  push_cast
  have : 0 ≤ (2 + c : ℝ) * N := by positivity
  linarith

include hcov hs hconv hα in
/-- The case of an atlas with convex chart images of
`IsCovariantDerivativeOn.memHolderSection_succ_iff`. -/
private theorem memHolderSection_succ_iff_of_convex {s : ∀ x, V x} :
    A.MemHolderSection (k + 1) α s ↔
      MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) ∧
        A.tangentHom.MemHolderSection k α (cov s) := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, h⟩ ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := memHolderSection_iff_exists_toSection_eq.1 h
    exact ⟨HolderSection.mdifferentiableAt_toSection w,
      hcov.toSection_holderL hs A hconv hα w ▸ memHolderSection_toSection _⟩
  refine memHolderSection_succ_of_memHolderSection hcov hs A hconv hα hd ?_ h
  induction k with
  | zero =>
    -- The readings of `s` are bounded, since `s` is continuous and `M` is compact.
    have := FiniteDimensional.proper_real E
    obtain ⟨w, hw⟩ := memHolderSection_iff_exists_toSection_eq.1
      (memHolderSection_of_forall_contDiffOn (A := A) (k := 0) (n := ∞) A (by simp) fun i ↦
        contDiffOn_zero.2 (differentiableOn_coord A hd i).continuousOn)
    obtain ⟨v, hv⟩ := memHolderSection_iff_exists_toSection_eq.1 h
    obtain ⟨C, hC⟩ := exists_forall_exists_eq_coord_of_norm_le hcov hs A hconv hα
    refine memHolderSection_iff.2 fun i ↦ (hC s ‖w‖₊ ‖v‖₊ hd (fun i y hy ↦ ?_)
      (fun i y hy ↦ ?_) i).imp fun _ hf ↦ hf.1
    · exact hw ▸ HolderSection.norm_coord_toSection_le w i ⟨y, hy⟩
    · exact hv ▸ HolderSection.norm_coord_toSection_le v i ⟨y, (A.image_tangentHom i).ge hy⟩
  | succ k ih =>
    have hs' : ContMDiffCovariantDerivativeOn F (k + 1) cov univ :=
      contMDiffCovariantDerivativeOn_of_succ hcov hs
    have hconv' : ∀ i, Convex ℝ (A.tangentHom.image i : Set E) := fun i : Fin A.n ↦ by
      simpa only [image_tangentHom] using hconv i
    obtain ⟨v, hv⟩ := memHolderSection_iff_exists_toSection_eq.1 h
    have h' : A.tangentHom.MemHolderSection k α (cov s) :=
      memHolderSection_iff_exists_toSection_eq.2
        ⟨HolderSection.inclusionSuccL _ hconv' hα v, by
          rw [HolderSection.toSection_inclusionSuccL, hv]⟩
    exact memHolderSection_succ_of_memHolderSection hcov hs' A hconv hα hd (ih hs' ⟨hd, h'⟩ h') h'

include hcov hs hα in
/-- **Hölder regularity is detected by the covariant derivative.** Let `∇` be a `C^{k+1}` covariant
derivative and `α ≤ 1`. A section `s` is of class `C^{k+1,α}` if and only if it is differentiable
and `∇s` is of class `C^{k,α}`. No Hölder regularity of `s` itself is assumed, and the chart images
of the atlas need not be convex. -/
theorem memHolderSection_succ_iff {s : ∀ x, V x} :
    A.MemHolderSection (k + 1) α s ↔
      MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) ∧
        A.tangentHom.MemHolderSection k α (cov s) := by
  -- Pass to an atlas with convex chart images.
  have := A.compactSpace
  have := FiniteDimensional.proper_real E
  obtain ⟨B, hconv⟩ :=
    FiniteBundleAtlas.exists_forall_convex_image (E := E) (M := M) (F := F) (V := V)
  have hn (l : ℕ) : (l : ℕ∞ω) + 1 ≤ ∞ := mod_cast le_top
  exact (memHolderSection_iff_of_atlas A B hα (hn (k + 1))).trans
    ((memHolderSection_succ_iff_of_convex hcov hs B hconv hα).trans
      (and_congr_right' (memHolderSection_iff_of_atlas B.tangentHom A.tangentHom hα (hn k))))

include hcov hs hα in
/-- **Hölder regularity of covariant derivatives.** For `α ≤ 1`, a `C^{k+1}` covariant derivative
maps sections with `C^{k+1,α}` readings to one-forms with `C^{k,α}` readings. -/
theorem memHolderSection_tangentHom {s : ∀ x, V x} (hsec : A.MemHolderSection (k + 1) α s) :
    A.tangentHom.MemHolderSection k α (cov s) :=
  ((hcov.memHolderSection_succ_iff hs A hα).1 hsec).2

/-! ### The connection norm -/

/-- In chart `i`, the derivative of the chart component of an element of `C^{k+1,α}(V)` is the
chart component of its covariant derivative minus the connection form applied to the chart
component: `d uᵢ = (∇u)ᵢ - Zᵢ uᵢ`. -/
private theorem fderivL_component_eq (w : HolderSection A (k + 1) α) (i : Fin A.n) :
    CkHolderSpaceOn.fderivL k α (A.image i) F
        ((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i) =
      CkHolderSpaceOn.restrictL (A.image_tangentHom i).ge
          ((hcov.holderL hs A hconv hα w :
            ∀ i : Fin A.tangentHom.n, CkHolderSpaceOn k α (A.tangentHom.image i) (E →L[ℝ] F)) i) -
        (ContinuousLinearMap.id ℝ (F →L[ℝ] E →L[ℝ] F)).compCkHolderOn₂ (hconv i) hα
          (chartZeroOrderHolder hcov hs A hα i)
          ((HolderSection.inclusionSuccL A hconv hα w :
            ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i) :=
  CkHolderSpaceOn.ext fun y ↦ by
    rw [CkHolderSpaceOn.coe_sub, Pi.sub_apply, CkHolderSpaceOn.restrictL_apply,
      coe_holderL_apply hcov hs A hconv hα w i,
      componentL_apply,
      ContinuousLinearMap.compCkHolderOn₂_apply, ContinuousLinearMap.id_apply,
      HolderSection.coe_inclusionSuccL, CkHolderSpaceOn.inclusionSuccL_apply,
      chartZeroOrderHolder_apply, add_sub_cancel_right]

include hcov hs hconv hα in
/-- **The finite-chart norm is bounded by the connection norm.** For a `C^{k+1}` covariant
derivative `∇` on a vector bundle with a finite bundle atlas whose chart images are convex, and
`α ≤ 1`, there is `C` with `‖u‖_{C^{k+1,α}} ≤ C (‖u‖_{C^{k,α}} + ‖∇u‖_{C^{k,α}})` for every
`u ∈ C^{k+1,α}(V)`, where `‖u‖_{C^{k,α}}` is the norm of `u` in `C^{k,α}(V)` and
`‖∇u‖_{C^{k,α}}` that of its covariant derivative in `C^{k,α}(T*M ⊗ V)`. -/
theorem exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL :
    ∃ C, ∀ w : HolderSection A (k + 1) α,
      ‖w‖ ≤ C * (‖HolderSection.inclusionSuccL A hconv hα w‖ +
        ‖hcov.holderL hs A hconv hα w‖) := by
  -- In chart `i` the constant is `1 + cᵢ`, for the norm `cᵢ` of multiplication by `Zᵢ`.
  set c : Fin A.n → ℝ := fun i ↦
    ‖(ContinuousLinearMap.id ℝ (F →L[ℝ] E →L[ℝ] F)).compCkHolderOn₂ (hconv i) hα
      (chartZeroOrderHolder hcov hs A hα i)‖
  have hc0 (i : Fin A.n) : 0 ≤ c i := norm_nonneg _
  have hS : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ ↦ hc0 i
  refine ⟨1 + ∑ i, c i, fun w ↦ HolderSection.norm_le_of_forall_norm_component_le w
    (mul_nonneg (add_nonneg zero_le_one hS) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    fun i ↦ ?_⟩
  have ha := HolderSection.norm_component_le (HolderSection.inclusionSuccL A hconv hα w) i
  have hb := HolderSection.norm_component_le (hcov.holderL hs A hconv hα w) i
  rw [HolderSection.coe_inclusionSuccL] at ha
  -- the supremum norm of `uᵢ` is that of its inclusion into `C^{k,α}`
  have hsup : ‖((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i)
      |>.toBoundedContinuousFunction‖ ≤ ‖HolderSection.inclusionSuccL A hconv hα w‖ := by
    refine le_trans (le_of_eq ?_)
      (CkHolderSpaceOn.norm_toBoundedContinuousFunction_le _ |>.trans ha)
    congr 1
    ext y
    simp only [CkHolderSpaceOn.coe_toBoundedContinuousFunction,
      CkHolderSpaceOn.inclusionSuccL_apply]
  -- `d uᵢ = (∇u)ᵢ - Zᵢ uᵢ`
  have hderiv : ‖CkHolderSpaceOn.fderivL k α (A.image i) F
      ((w : ∀ i : Fin A.n, CkHolderSpaceOn (k + 1) α (A.image i) F) i)‖ ≤
        ‖hcov.holderL hs A hconv hα w‖ + c i * ‖HolderSection.inclusionSuccL A hconv hα w‖ := by
    rw [fderivL_component_eq hcov hs A hconv hα w i, HolderSection.coe_inclusionSuccL]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact ((CkHolderSpaceOn.restrictL _).le_of_opNorm_le
        (CkHolderSpaceOn.norm_restrictL_le_one _) _).trans ((one_mul _).trans_le hb)
    · exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ha (hc0 i)))
  have hsum : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (fun j _ ↦ hc0 j) (Finset.mem_univ i)
  rw [CkHolderSpaceOn.norm_eq_norm_toBoundedContinuousFunction_add_norm_fderivL]
  nlinarith [mul_le_mul_of_nonneg_right hsum
      (norm_nonneg (HolderSection.inclusionSuccL A hconv hα w)),
    mul_nonneg hS (norm_nonneg (hcov.holderL hs A hconv hα w))]

include hcov hs hconv hα in
/-- **The connection norm is bounded by the finite-chart norm.** For a `C^{k+1}` covariant
derivative `∇` on a vector bundle with a finite bundle atlas whose chart images are convex, and
`α ≤ 1`, there is `C` with `‖u‖_{C^{k,α}} + ‖∇u‖_{C^{k,α}} ≤ C ‖u‖_{C^{k+1,α}}` for every
`u ∈ C^{k+1,α}(V)`.
Together with `IsCovariantDerivativeOn.exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL`,
the finite-chart and connection norms of `C^{k+1,α}(V)` are equivalent. -/
theorem exists_norm_inclusionSuccL_add_norm_holderL_le :
    ∃ C, ∀ w : HolderSection A (k + 1) α,
      ‖HolderSection.inclusionSuccL A hconv hα w‖ + ‖hcov.holderL hs A hconv hα w‖ ≤ C * ‖w‖ :=
  ⟨‖HolderSection.inclusionSuccL A hconv hα‖ + ‖hcov.holderL hs A hconv hα‖, fun w ↦ by
    rw [add_mul]
    exact add_le_add ((HolderSection.inclusionSuccL A hconv hα).le_opNorm w)
      ((hcov.holderL hs A hconv hα).le_opNorm w)⟩

include hcov hs hconv hα in
/-- A bound on the norm of `u` in `C^{k,α}(V)` by the chart readings of `u` and the norm of `∇u`
gives one on the norm of `u` in `C^{k+1,α}(V)`. -/
private theorem exists_norm_le_of_exists_norm_inclusionSuccL_le
    (h : ∃ D : ℝ≥0, ∀ (w : HolderSection A (k + 1) α) (B : ℝ≥0),
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i (HolderSection.toSection w) y‖ ≤ B) →
        ‖HolderSection.inclusionSuccL A hconv hα w‖ ≤
          D * (B + ‖hcov.holderL hs A hconv hα w‖)) :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A (k + 1) α) (B : ℝ≥0),
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i (HolderSection.toSection w) y‖ ≤ B) →
        ‖w‖ ≤ C * (B + ‖hcov.holderL hs A hconv hα w‖) := by
  obtain ⟨C, hC⟩ := hcov.exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL hs A hconv hα
  obtain ⟨D, hD⟩ := h
  refine ⟨C.toNNReal * (D + 1), fun w B hB ↦ (hC w).trans ?_⟩
  have h₁ := hD w B hB
  calc _ ≤ (C.toNNReal : ℝ) * (‖HolderSection.inclusionSuccL A hconv hα w‖ +
        ‖hcov.holderL hs A hconv hα w‖) := by gcongr; exact Real.le_coe_toNNReal C
    _ ≤ (C.toNNReal : ℝ) * ((D + 1) * (B + ‖hcov.holderL hs A hconv hα w‖)) := by
      gcongr
      linarith [B.coe_nonneg]
    _ = _ := by push_cast; ring

include hcov hs hconv hα in
/-- **The connection norm with the lower order part in the supremum norm.** For a `C^{k+1}`
covariant derivative `∇`, an atlas with convex chart images and `α ≤ 1`, there is `C` with
`‖u‖_{C^{k+1,α}} ≤ C (B + ‖∇u‖_{C^{k,α}})` for every `u ∈ C^{k+1,α}(V)` whose chart readings are
bounded by `B`. This improves
`IsCovariantDerivativeOn.exists_norm_le_mul_norm_inclusionSuccL_add_norm_holderL`, whose lower order
part is the norm of `C^{k,α}(V)`. -/
theorem exists_norm_le_mul_add_norm_holderL :
    ∃ C : ℝ≥0, ∀ (w : HolderSection A (k + 1) α) (B : ℝ≥0),
      (∀ i, ∀ y ∈ A.image i, ‖A.coord i (HolderSection.toSection w) y‖ ≤ B) →
        ‖w‖ ≤ C * (B + ‖hcov.holderL hs A hconv hα w‖) := by
  induction k with
  | zero =>
    obtain ⟨D, hD⟩ := exists_forall_exists_eq_coord_of_norm_le hcov hs A hconv hα
    refine exists_norm_le_of_exists_norm_inclusionSuccL_le hcov hs A hconv hα ⟨D, fun w B hB ↦
      HolderSection.norm_le_of_forall_norm_component_le _ (by positivity) fun i ↦ ?_⟩
    obtain ⟨f, hf, hfn⟩ := hD (HolderSection.toSection w) B ‖hcov.holderL hs A hconv hα w‖₊
      (HolderSection.mdifferentiableAt_toSection w) hB (fun i y hy ↦ by
        rw [← hcov.toSection_holderL hs A hconv hα]
        exact HolderSection.norm_coord_toSection_le (hcov.holderL hs A hconv hα w) i
          ⟨y, (A.image_tangentHom i).ge hy⟩) i
    rw [coe_nnNorm] at hfn
    convert hfn using 2
    refine CkHolderSpaceOn.ext fun y ↦ ?_
    rw [hf, ← HolderSection.coord_toSection, HolderSection.toSection_inclusionSuccL]
  | succ k ih =>
    have hs' : ContMDiffCovariantDerivativeOn F (k + 1) cov univ :=
      contMDiffCovariantDerivativeOn_of_succ hcov hs
    have hconv' : ∀ i, Convex ℝ (A.tangentHom.image i : Set E) := fun i : Fin A.n ↦ by
      simpa only [image_tangentHom] using hconv i
    obtain ⟨D, hD⟩ := ih hs'
    set j := HolderSection.inclusionSuccL (k := k) (α := α) A.tangentHom hconv' hα
    refine exists_norm_le_of_exists_norm_inclusionSuccL_le hcov hs A hconv hα
      ⟨D * (1 + ‖j‖₊), fun w B hB ↦ ?_⟩
    set w' := HolderSection.inclusionSuccL A hconv hα w
    -- The covariant derivative commutes with the inclusions.
    have hw' : hcov.holderL hs' A hconv hα w' = j (hcov.holderL hs A hconv hα w) :=
      HolderSection.ext (by simp [j, w'])
    have h := hw' ▸ j.le_opNorm (hcov.holderL hs A hconv hα w)
    have h' : 0 ≤ ‖j‖ * B := by positivity
    refine (hD w' B (by simpa [w'] using hB)).trans ?_
    push_cast
    rw [mul_assoc]
    gcongr
    linarith [norm_nonneg (hcov.holderL hs A hconv hα w)]

end IsCovariantDerivativeOn
