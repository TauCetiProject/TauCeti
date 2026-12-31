/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.SubspaceChart
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation
import TauCeti.Analysis.Calculus.Deriv.Submodule
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.TwoForm.Closed
import TauCeti.Geometry.Symplectic.Darboux.Basic
import TauCeti.RepresentationTheory.Continuous.InvariantNeighborhood

/-!
# Equivariant Darboux charts of symplectic submanifolds of a normed space

Let `S` be a subset of a normed space `X` with a symplectic chart at `0` by a finite-dimensional
subspace `ℋ`, for a continuous bilinear form `Ω` on `X`
(`TauCeti.SymplecticSubspaceChart`). Let a group `K` act on `X` by a continuous representation `ρ`
that preserves `Ω` and `ℋ`, and for which the chart is equivariant. If the operators of `ρ` on `ℋ`
form a bounded set, for instance if `K` is a finite group, or a compact group acting continuously,
then `S` has a chart in which nothing depends on the point: the domain is a convex invariant
neighbourhood of `0` in `ℋ`, the group acts by the linear symplectic maps `ρ g` of `ℋ`, and the form
is the constant form `Ω` on `ℋ`. This is an **equivariant Darboux chart**. The space `X` may have
infinite dimension, and `Ω` need not be nondegenerate on it.

In such a chart a moment map is determined by its values on `ℋ`. Suppose that the function `m` on
`X` has the derivative `Ω(T a, ·)` at every point `a` of the range of the chart and of its domain in
`ℋ`, where `T a` is the velocity at `a` of the orbit under a curve in `K`. Then `m` takes the same
value at the point of `S` with coordinate `y` as at `y ∈ ℋ`. If `m` is a quadratic function on `X`,
as for the action of the stabilizer of a connection on the space of connections, then the moment map
on `S` is exactly quadratic in the chart.

## Main definitions

* `TauCeti.SymplecticSubspaceChart.IsEquivariantDarboux`: the equivariant Darboux charts.

## Main results

* `TauCeti.SymplecticSubspaceChart.exists_isEquivariantDarboux`: existence of equivariant Darboux
  charts, with an arbitrarily small range.
* `TauCeti.SymplecticSubspaceChart.exists_isEquivariantDarboux_of_openPartialHomeomorph`: the case
  of a subset straightened by an equivariant local diffeomorphism of `X`.
* `TauCeti.SymplecticSubspaceChart.IsEquivariantDarboux.comp_apply_eq`: the moment map in an
  equivariant Darboux chart.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2, for the space of connections.
* V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984 (the equivariant Darboux theorem).
-/

public section

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.SymplecticSubspaceChart

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : X →L[ℝ] X →L[ℝ] ℝ}
  {ℋ : Submodule ℝ X} {S : Set X} {K : Type*} [Group K]

/-- A symplectic chart of a subset of `X` by a subspace `ℋ` is an **equivariant Darboux chart** for
a representation `ρ` of a group on `X` that preserves `ℋ` if its domain is convex and invariant, the
chart is equivariant, and its symplectic form is the constant form `Ω` on `ℋ`. -/
structure IsEquivariantDarboux (D : SymplecticSubspaceChart Ω ℋ S) (ρ : ContRepresentation ℝ K X)
    (hρ : ∀ g, ∀ v ∈ ℋ, ρ g v ∈ ℋ) : Prop where
  convex_source : Convex ℝ (D.source : Set ℋ)
  apply_mem_source (g : K) {y : ℋ} (hy : y ∈ D.source) :
    ρ.subrepresentation ℋ hρ g y ∈ D.source
  map_apply (g : K) {y : ℋ} (hy : y ∈ D.source) :
    D ⟨ρ.subrepresentation ℋ hρ g y, apply_mem_source g hy⟩ = ρ g (D ⟨y, hy⟩)
  eval₂_form_eq (y : D.source) (v w : ℋ) : SmoothBundleForm.eval₂ D.form y v w = Ω v w

/-- A symplectic chart as a map on the subspace, with its derivative and its form. -/
private theorem exists_contDiffOn (D : SymplecticSubspaceChart Ω ℋ S) :
    ∃ ψ : ℋ → X, ContDiffOn ℝ ∞ ψ D.source ∧ (∀ y : D.source, ψ y = D y) ∧
      ∀ (y : D.source) (v w : ℋ),
        SmoothBundleForm.eval₂ D.form y v w = Ω (fderiv ℝ ψ y v) (fderiv ℝ ψ y w) := by
  obtain ⟨ψ, hψ, hψD⟩ := D.contMDiff_toFun.exists_contDiffOn_extend
  have hψ' (y : D.source) (v : ℋ) : mfderiv 𝓘(ℝ, ℋ) 𝓘(ℝ, X) D y v = fderiv ℝ ψ y v := by
    rw [← Manifold.mfderiv_comp_subtype_val_apply_eq_fderiv ψ y v,
      show ψ ∘ Subtype.val = D.toFun from funext hψD]
  exact ⟨ψ, hψ, hψD, fun y v w ↦ (D.eval₂_form y v w).trans (by rw [hψ', hψ'])⟩

/-- The two-form `η` on `ℋ` that is the form of a chart, in the terms of the flat Darboux theorem:
it is smooth and closed on the domain. -/
private theorem exists_twoForm (D : SymplecticSubspaceChart Ω ℋ S) :
    ∃ η : ℋ → ℋ [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ η D.source ∧
      (∀ y ∈ D.source, extDeriv η y = 0) ∧
      ∀ (y : D.source) (v : Fin 2 → ℋ), η y v = SmoothBundleForm.eval₂ D.form y (v 0) (v 1) := by
  obtain ⟨ψ, hψ, -, hψ'⟩ := D.exists_contDiffOn
  refine ⟨mpullback 𝓘(ℝ, ℋ) 𝓘(ℝ, X) ψ (SmoothTwoForm.const Ω).val,
    (SmoothTwoForm.const Ω).contDiffOn_mpullback D.source.isOpen hψ.contMDiffOn, fun y hy ↦ ?_,
    fun y v ↦ ?_⟩
  · exact (SmoothTwoForm.isClosed_const Ω).extDeriv_mpullback_eq_zero
      ((hψ.contDiffAt (D.source.isOpen.mem_nhds hy)).contMDiffAt.of_le (by simp))
  · have h' : Ω (fderiv ℝ ψ y (v 1)) (fderiv ℝ ψ y (v 0)) =
        -Ω (fderiv ℝ ψ y (v 0)) (fderiv ℝ ψ y (v 1)) := by
      rw [← hψ', ← hψ']
      exact SmoothBundleForm.eval₂_swap ..
    rw [hψ', mpullback_eq_flat, SmoothTwoForm.const_eq, SmoothForm.const_toRoughForm]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_apply,
      ContinuousAlternatingMap.alternatizeBilinCLM_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
      NormedSpace.fromTangentSpace_apply, smul_eq_mul]
    -- The derivatives of `ψ` are now read in the tangent space of `X`, which is `X` by definition.
    change (2⁻¹ : ℝ) * (Ω (fderiv ℝ ψ y (v 0)) (fderiv ℝ ψ y (v 1)) -
      Ω (fderiv ℝ ψ y (v 1)) (fderiv ℝ ψ y (v 0))) = _
    rw [h']
    ring

/-- Equivariant Darboux coordinates `θ` on `ℋ` for the form of an equivariant chart. -/
private theorem exists_equivariant_diffeomorph [FiniteDimensional ℝ ℋ]
    (D : SymplecticSubspaceChart Ω ℋ S) {ρ : ContRepresentation ℝ K X}
    {σ : ContRepresentation ℝ K ℋ} (hσρ : ∀ g v, (σ g v : X) = ρ g v)
    (hσb : Bornology.IsBounded (range σ)) (hρΩ : ∀ g a b, Ω (ρ g a) (ρ g b) = Ω a b)
    (hD : ∀ g (y y' : D.source), (y' : X) = ρ g y → D y' = ρ g (D y)) :
    ∃ θ : ℋ ≃ₘ⟮𝓘(ℝ, ℋ), 𝓘(ℝ, ℋ)⟯ ℋ, θ 0 = 0 ∧ HasFDerivAt θ (.id ℝ ℋ) 0 ∧ ∀ᶠ y in 𝓝 0,
      (∀ g, θ (σ g y) = σ g (θ y)) ∧ ∃ hy : θ y ∈ D.source, ∀ v w : ℋ,
        SmoothBundleForm.eval₂ D.form ⟨θ y, hy⟩ (fderiv ℝ θ y v) (fderiv ℝ θ y w) = Ω v w := by
  have hσ0 (g : K) : σ g 0 = 0 := _root_.map_zero (σ g)
  obtain ⟨ψ, hψ, hψD, hψ'⟩ := D.exists_contDiffOn
  obtain ⟨η, hη, hdη, hηD⟩ := D.exists_twoForm
  have hη0 (v w : ℋ) : η 0 ![v, w] = Ω v w :=
    (hηD ⟨0, D.zero_mem_source⟩ ![v, w]).trans (D.eval₂_form_zero v w)
  -- An invariant neighbourhood `W` on which the chart is equivariant, so that `η` is invariant.
  obtain ⟨W, ⟨hWo, -, h0W, hWσ⟩, hWD⟩ :=
    (ContRepresentation.nhds_basis_isOpen_convex_mapsTo σ hσb hσ0).mem_iff.1
      (D.source.isOpen.mem_nhds D.zero_mem_source)
  have hdψ {y : ℋ} (hy : y ∈ W) : HasFDerivAt ψ (fderiv ℝ ψ y) y :=
    ((hψ.contDiffAt (D.source.isOpen.mem_nhds (hWD hy))).differentiableAt (by simp)).hasFDerivAt
  have hησ (g : K) (y : ℋ) (hy : y ∈ W) : (η (σ g y)).compContinuousLinearMap (σ g) = η y := by
    have h := ((hdψ (hWσ g hy)).comp y (σ g).hasFDerivAt).unique
      (((ρ g).hasFDerivAt.comp y (hdψ hy)).congr_of_eventuallyEq
        (eventually_of_mem (hWo.mem_nhds hy) fun z hz ↦ by
          rw [comp_apply, comp_apply, hψD ⟨_, hWD (hWσ g hz)⟩, hψD ⟨z, hWD hz⟩]
          exact hD g _ _ (hσρ g z)))
    ext v
    have h' (i : Fin 2) : fderiv ℝ ψ (σ g y) (σ g (v i)) = ρ g (fderiv ℝ ψ y (v i)) :=
      DFunLike.congr_fun h (v i)
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hηD ⟨σ g y, hWD (hWσ g hy)⟩,
      hηD ⟨y, hWD hy⟩, hψ', hψ', comp_apply, comp_apply, h', h', hρΩ]
  obtain ⟨θ, U, hUo, h0U, -, -, hθ0, hθ', hθσ, hθη⟩ :=
    exists_equivariant_diffeomorph_compContinuousLinearMap_fderiv_eq (r := ⊤) hσb hσ0 le_top hWo
      h0W (hη.mono hWD) (fun y hy ↦ hdη y (hWD hy))
      (fun v hv ↦ SmoothTwoForm.isNondegenerate_iff_separatingLeft.1
        D.isSymplectic_form.isNondegenerate ⟨0, D.zero_mem_source⟩ v fun w ↦
          (D.eval₂_form_zero v w).trans ((hη0 v w).symm.trans (hv w))) hησ
  refine ⟨θ, hθ0, hθ', ?_⟩
  filter_upwards [hUo.mem_nhds h0U, θ.continuous.continuousAt.preimage_mem_nhds
    (D.source.isOpen.mem_nhds (hθ0.symm ▸ D.zero_mem_source))] with y hy hyD
  refine ⟨fun g ↦ hθσ g y hy, hyD, fun v w ↦ ?_⟩
  rw [← hη0, ← hθη y hy, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    hηD ⟨θ y, hyD⟩]
  simp only [comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **Existence of equivariant Darboux charts.** Let a representation `ρ` of a group on `X` preserve
the form `Ω` and the finite-dimensional subspace `ℋ`, and let its operators on `ℋ` form a bounded
set. If a symplectic chart `D` of `S` by `ℋ` is equivariant, then `S` has an equivariant Darboux
chart by `ℋ`, with range in a given neighbourhood `N` of `0`. -/
theorem exists_isEquivariantDarboux [FiniteDimensional ℝ ℋ] (D : SymplecticSubspaceChart Ω ℋ S)
    {ρ : ContRepresentation ℝ K X} (hρ : ∀ g, ∀ v ∈ ℋ, ρ g v ∈ ℋ)
    (hρb : Bornology.IsBounded (range (ρ.subrepresentation ℋ hρ)))
    (hρΩ : ∀ g a b, Ω (ρ g a) (ρ g b) = Ω a b)
    (hD : ∀ g (y y' : D.source), (y' : X) = ρ g y → D y' = ρ g (D y))
    {N : Set X} (hN : N ∈ 𝓝 0) :
    ∃ D' : SymplecticSubspaceChart Ω ℋ S, D'.IsEquivariantDarboux ρ hρ ∧ range D' ⊆ N := by
  obtain ⟨θ, hθ0, hθ', hθ⟩ := D.exists_equivariant_diffeomorph
    (σ := ρ.subrepresentation ℋ hρ) (fun _ _ ↦ ContRepresentation.coe_subrepresentation_apply _ _)
    hρb hρΩ hD
  obtain ⟨V, hV, hVN⟩ : ∃ V ∈ 𝓝 (0 : ℋ), ∀ y ∈ V, ∀ hy : θ y ∈ D.source, D ⟨θ y, hy⟩ ∈ N := by
    obtain ⟨ψ, hψ, hψD, -⟩ := D.exists_contDiffOn
    have hψ0 : ContinuousAt ψ (θ 0) := by
      rw [hθ0]
      exact hψ.continuousOn.continuousAt (D.source.isOpen.mem_nhds D.zero_mem_source)
    refine ⟨(ψ ∘ θ) ⁻¹' N, (hψ0.comp θ.continuous.continuousAt).preimage_mem_nhds ?_,
      fun y hy hyD ↦ (hψD ⟨θ y, hyD⟩).symm ▸ hy⟩
    rwa [comp_apply, hθ0, hψD ⟨0, D.zero_mem_source⟩, D.map_zero]
  obtain ⟨U, ⟨hUo, hUc, h0U, hUσ⟩, hU⟩ := (ContRepresentation.nhds_basis_isOpen_convex_mapsTo
    (ρ.subrepresentation ℋ hρ) hρb fun g ↦ _root_.map_zero _).mem_iff.1 (inter_mem hθ hV)
  have hUD (y : ℋ) (hy : y ∈ U) : θ y ∈ D.source := (hU hy).1.2.choose
  let D' := D.compDiffeomorph θ (U := ⟨U, hUo⟩) h0U hθ0 hθ' hUD
  have hs : D'.source = ⟨U, hUo⟩ := D.source_compDiffeomorph ..
  have hD' {y : ℋ} (hy : y ∈ D'.source) : D' ⟨y, hy⟩ = D ⟨θ y, hUD y (hs.le hy)⟩ :=
    D.compDiffeomorph_apply θ ..
  have hUσ' (g : K) {y : ℋ} (hy : y ∈ D'.source) :
      ρ.subrepresentation ℋ hρ g y ∈ D'.source := hs.ge (hUσ g (hs.le hy))
  refine ⟨D', ⟨hs ▸ hUc, hUσ', fun g y hy ↦ ?_, fun ⟨y, hy⟩ v w ↦ ?_⟩, ?_⟩
  · rw [hD' (hUσ' g hy), hD' hy]
    exact hD g _ _ ((congrArg Subtype.val ((hU (hs.le hy)).1.1 g)).trans
      (ContRepresentation.coe_subrepresentation_apply _ _))
  · exact (D.eval₂_form_compDiffeomorph θ h0U hθ0 hθ' hUD hy v w).trans
      ((hU (hs.le hy)).1.2.choose_spec v w)
  · rintro _ ⟨⟨y, hy⟩, rfl⟩
    rw [hD' hy]
    exact hVN y (hU (hs.le hy)).2 _

/-- **Equivariant Darboux charts from an equivariant local diffeomorphism.** Let `φ` be a smooth
local homeomorphism of `X`, tangent to the identity at `0`, that straightens the subset
`S = φ⁻¹(ℋ)` to the finite-dimensional subspace `ℋ`, and let the continuous alternating form `Ω` be
nondegenerate on `ℋ`. Let a representation `ρ` of a group on `X`, whose operators on `ℋ` form a
bounded set, preserve `Ω`, `ℋ` and the source of `φ`, and commute with `φ` there. Then `S` has an
equivariant Darboux chart by `ℋ`, with range in a given neighbourhood `N` of `0`. -/
theorem exists_isEquivariantDarboux_of_openPartialHomeomorph [FiniteDimensional ℝ ℋ]
    (φ : OpenPartialHomeomorph X X) (hS : φ ⁻¹' ℋ = S) (hΩ : ∀ a, Ω a a = 0)
    (hnd : ∀ v : ℋ, (∀ w : ℋ, Ω v w = 0) → v = 0) (h0 : 0 ∈ φ.source) (hφ0 : φ 0 = 0)
    (hφ' : HasFDerivAt φ (.id ℝ X) 0) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφs : ContDiffOn ℝ ∞ φ.symm φ.target) {ρ : ContRepresentation ℝ K X}
    (hρ : ∀ g, ∀ v ∈ ℋ, ρ g v ∈ ℋ)
    (hρb : Bornology.IsBounded (range (ρ.subrepresentation ℋ hρ)))
    (hρΩ : ∀ g a b, Ω (ρ g a) (ρ g b) = Ω a b) (hρφ : ∀ g, ∀ a ∈ φ.source, ρ g a ∈ φ.source)
    (hφρ : ∀ g, ∀ a ∈ φ.source, φ (ρ g a) = ρ g (φ a)) {N : Set X} (hN : N ∈ 𝓝 0) :
    ∃ D : SymplecticSubspaceChart Ω ℋ S, D.IsEquivariantDarboux ρ hρ ∧ range D ⊆ N := by
  subst hS
  obtain ⟨D, hD⟩ := exists_of_openPartialHomeomorph ℋ φ hΩ hnd h0 hφ0 hφ' hφ hφs
  refine D.exists_isEquivariantDarboux hρ hρb hρΩ (fun g y y' hy ↦ ?_) hN
  refine φ.injOn (hD y').1 (hρφ g _ (hD y).1) ?_
  rw [(hD y').2, hφρ g _ (hD y).1, (hD y).2, hy]

namespace IsEquivariantDarboux

variable {D : SymplecticSubspaceChart Ω ℋ S} {ρ : ContRepresentation ℝ K X}
  {hρ : ∀ g, ∀ v ∈ ℋ, ρ g v ∈ ℋ}

/-- **The moment map in an equivariant Darboux chart.** Let `m` be a function on `X` with the
derivative `Ω (T a)` at every point `a` of the range of the chart and of its domain in `ℋ`, where
`T a` is the velocity at `a` of the orbit under a curve `c` in the group with `c 0 = 1`. Then the
value of `m` at the point of the chart with the coordinate `y ∈ ℋ` is `m y`. -/
theorem comp_apply_eq [FiniteDimensional ℝ ℋ] (h : D.IsEquivariantDarboux ρ hρ) {m : X → ℝ}
    {T : X → X} (hm : ∀ a ∈ range D ∪ (↑) '' (D.source : Set ℋ), HasFDerivAt m (Ω (T a)) a)
    {c : ℝ → K} (hc0 : c 0 = 1)
    (hc : ∀ a ∈ range D ∪ (↑) '' (D.source : Set ℋ), HasDerivAt (fun t ↦ ρ (c t) a) (T a) 0)
    (y : D.source) :
    m (D y) = m y := by
  obtain ⟨ψ, hψ, hψD, hψ'⟩ := D.exists_contDiffOn
  have hdψ {y : ℋ} (hy : y ∈ D.source) : HasFDerivAt ψ (fderiv ℝ ψ y) y :=
    ((hψ.contDiffAt (D.source.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hψr {y : ℋ} (hy : y ∈ D.source) : ψ y ∈ range D := ⟨⟨y, hy⟩, (hψD ⟨y, hy⟩).symm⟩
  have hm₁ {y : ℋ} (hy : y ∈ D.source) :
      HasFDerivAt (m ∘ ψ) ((Ω (T (ψ y))).comp (fderiv ℝ ψ y)) y :=
    (hm (ψ y) (.inl (hψr hy))).comp y (hdψ hy)
  have hm₂ {y : ℋ} (hy : y ∈ D.source) :
      HasFDerivAt (m ∘ ℋ.subtypeL) ((Ω (T y)).comp ℋ.subtypeL) y :=
    (hm y (.inr (mem_image_of_mem _ hy))).comp y ℋ.subtypeL.hasFDerivAt
  have heq : EqOn (m ∘ ψ) (m ∘ ℋ.subtypeL) D.source := by
    refine D.source.isOpen.eqOn_of_fderiv_eq h.convex_source.isPreconnected
      (fun y hy ↦ (hm₁ hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hm₂ hy).differentiableAt.differentiableWithinAt) (fun y hy ↦ ?_)
      D.zero_mem_source ?_
    · -- The infinitesimal action at `y` is a vector `w` of `ℋ`, which `dD` maps to that at `D y`.
      obtain ⟨w, hwT, hw⟩ := ℋ.exists_hasDerivAt_of_hasDerivAt_coe
        ℋ.isClosed_of_finiteDimensional (g := fun t ↦ ρ.subrepresentation ℋ hρ (c t) y) (v := T y)
        (by simpa only [ContRepresentation.coe_subrepresentation_apply] using
          hc y (.inr (mem_image_of_mem _ hy)))
      have hc0y : ρ.subrepresentation ℋ hρ (c 0) y = y := by
        rw [hc0, map_one, one_apply_eq_self]
      have hwψ : fderiv ℝ ψ y w = T (ψ y) := by
        refine (HasFDerivAt.comp_hasDerivAt 0 (by rw [hc0y]; exact hdψ hy) hw).unique ?_
        convert hc (ψ y) (.inl (hψr hy)) using 2 with t
        rw [comp_apply, hψD ⟨_, h.apply_mem_source (c t) hy⟩, h.map_apply (c t) hy,
          ← hψD ⟨y, hy⟩]
      rw [(hm₁ hy).fderiv, (hm₂ hy).fderiv]
      ext v
      have h' := (hψ' ⟨y, hy⟩ w v).symm.trans (h.eval₂_form_eq ⟨y, hy⟩ w v)
      simpa [hwψ, hwT] using h'
    · simp [hψD ⟨0, D.zero_mem_source⟩]
  simpa [hψD y] using heq y.property

end IsEquivariantDarboux

end TauCeti.SymplecticSubspaceChart
