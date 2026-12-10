/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.Chart
public import TauCeti.Geometry.Manifold.Foliation.Transversal
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.ContDiff.Shear
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Foliation charts adapted to a transversal

Let `ι : N → M` be a transversal of a foliation `F` and `φ : M → P × Q` a foliation chart of `F`
whose plaques are the slices `φ⁻¹(A × {v})`. The chart is *adapted* to `ι` when the transversal
crosses its domain exactly along the transverse slice `φ⁻¹(0 × B)`: a point `y` of the domain lies
on `ι` exactly when `(φ y).1 = 0`, and the transverse coordinate `w ↦ (φ (ι w)).2` is a partial
diffeomorphism `σ` from `ι⁻¹(U)` onto the transverse coordinates `v` with `(0, v)` in the target of
`φ`. Each plaque of an adapted chart then meets the transversal in exactly one point,
`ι (σ.symm v)`, which depends smoothly on the plaque.

This is how a transversal is read in flat coordinates. When a leafwise path is slid along the
plaques of a chain of foliation charts, its endpoint on a transversal `ι₁` is the point where the
last plaque meets `ι₁`. In a chart adapted to `ι₁` that point is `ι₁ (σ.symm v)`, a smooth function
of the transverse coordinate `v` of the plaque, so endpoint maps of slidings, whose germs are
holonomy germs, and plaque projections between transversals become maps between transverse
coordinates.

The adapted chart is built from an arbitrary foliation chart `φ` about a point `ι z`. The
transverse coordinate `ψ w = (φ (ι w)).2` has bijective differential at `z`, because the range of
the differential of `ι` is complementary to the tangent space of `F`, which `φ` flattens onto
`P × {0}` (`TauCeti.Foliation.IsFoliationChart.isLocalDiffeomorphAt_snd_comp`). By the inverse
function theorem `ψ` has a local inverse `g` near `ψ z`, and the shear
`(a, v) ↦ (a - (φ (ι (g v))).1, v)` moves the transversal onto `{0} × Q`. The shear preserves the
horizontal subspace, so after it `φ` is still a foliation chart.

## Main definitions

* `TauCeti.Foliation.IsAdaptedChart F ι φ σ`: the foliation chart `φ` of `F` is adapted to the
  transversal `ι`, with transverse coordinate `σ` on `ι`.

## Main results

* `TauCeti.Foliation.IsFoliationChart.isLocalDiffeomorphAt_snd_comp`: the transverse coordinate of
  a foliation chart is a local diffeomorphism of a transversal at every point of its domain.
* `TauCeti.Foliation.IsAdaptedChart.mem_range_iff`: a point of the domain of an adapted chart lies
  on the transversal exactly when its horizontal coordinate vanishes.
* `TauCeti.Foliation.IsAdaptedChart.preimage_plaque`: every plaque of an adapted chart meets the
  transversal in exactly one point.
* `TauCeti.Foliation.IsFoliationChart.exists_isAdaptedChart`: a foliation chart about a point of a
  transversal shrinks and shears to a chart adapted to the transversal, whose target is a ball
  centred on `{0} × Q`.
* `TauCeti.Foliation.IsTransversal.exists_isAdaptedChart`: on a manifold modelled on a
  finite-dimensional space without boundary, every interior point of a transversal lies in a
  foliation chart adapted to it.

## References

* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), 219–327,
  Section 2.
* A. Candel, L. Conlon, *Foliations I*, AMS GSM 23 (2000), Chapter 1, §1.2.
-/

public section

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace TauCeti

namespace Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ G HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] {m : ℕ∞ω}

/-- The foliation chart `φ : M → P × Q` of `F` is adapted to the map `ι : N → M`, with transverse
coordinate `σ : N → Q`: the domain of `σ` is the part `ι⁻¹(U)` of `N` that `ι` carries into the
domain `U` of `φ`, there `φ (ι w) = (0, σ w)`, and every point `(0, v)` of the target of `φ` comes
from a point of `ι`. So `ι` crosses `U` exactly along the slice `φ⁻¹(0 × Q)`
(`TauCeti.Foliation.IsAdaptedChart.mem_range_iff`) and meets each plaque `φ⁻¹(A × {v})` once, at
`ι (σ.symm v)` (`TauCeti.Foliation.IsAdaptedChart.preimage_plaque`). -/
structure IsAdaptedChart (F : Foliation I n M k) (ι : N → M)
    (φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m)
    (σ : PartialDiffeomorph J 𝓘(ℝ, Q) N Q m) : Prop extends F.IsFoliationChart φ where
  /-- The domain of the transverse coordinate is the part of `N` mapped into the chart domain. -/
  source_eq : σ.source = ι ⁻¹' φ.source
  /-- In the chart, the map `ι` has horizontal coordinate `0` and transverse coordinate `σ`. -/
  apply_eq : ∀ w ∈ σ.source, φ (ι w) = (0, σ w)
  /-- Every point of the target of the chart with horizontal coordinate `0` comes from `ι`. -/
  mem_target_of_mk_zero_mem : ∀ v : Q, ((0 : P), v) ∈ φ.target → v ∈ σ.target

namespace IsAdaptedChart

variable {F : Foliation I n M k} {ι : N → M} {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
  {σ : PartialDiffeomorph J 𝓘(ℝ, Q) N Q m}

/-- A point of `N` lies in the domain of the transverse coordinate of an adapted chart exactly
when `ι` carries it into the domain of the chart. -/
theorem mem_source_iff (h : F.IsAdaptedChart ι φ σ) {w : N} : w ∈ σ.source ↔ ι w ∈ φ.source := by
  rw [h.source_eq, mem_preimage]

/-- In an adapted chart, the transverse coordinate of a point of `ι` is `σ`. -/
theorem snd_apply (h : F.IsAdaptedChart ι φ σ) {w : N} (hw : w ∈ σ.source) :
    (φ (ι w)).2 = σ w := by
  rw [h.apply_eq w hw]

/-- The point of `ι` on the plaque of an adapted chart at the transverse coordinate `v` is mapped by
the chart to `(0, v)`. -/
theorem apply_symm_apply (h : F.IsAdaptedChart ι φ σ) {v : Q} (hv : v ∈ σ.target) :
    φ (ι (σ.symm v)) = (0, v) := by
  have hσv : σ (σ.symm v) = v := σ.right_inv hv
  rw [h.apply_eq (σ.symm v) (σ.map_target hv), hσv]

/-- In an adapted chart, `(0, v)` lies in the target of the chart exactly when `v` lies in the
target of the transverse coordinate. -/
theorem mem_target_iff (h : F.IsAdaptedChart ι φ σ) {v : Q} :
    ((0 : P), v) ∈ φ.target ↔ v ∈ σ.target := by
  refine ⟨h.mem_target_of_mk_zero_mem v, fun hv ↦ ?_⟩
  rw [← h.apply_symm_apply hv]
  exact φ.map_source (h.mem_source_iff.1 (σ.map_target hv))

/-- **The transversal crosses an adapted chart along `φ⁻¹(0 × Q)`.** A point of the domain of an
adapted chart lies on `ι` exactly when its horizontal coordinate vanishes. -/
theorem mem_range_iff (h : F.IsAdaptedChart ι φ σ) {y : M} (hy : y ∈ φ.source) :
    y ∈ range ι ↔ (φ y).1 = 0 := by
  refine ⟨?_, fun hy0 ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    rw [h.apply_eq w (h.mem_source_iff.2 hy)]
  · have hφy : φ y = (0, (φ y).2) := Prod.ext hy0 rfl
    have hv : (φ y).2 ∈ σ.target := h.mem_target_of_mk_zero_mem _ (hφy ▸ φ.map_source hy)
    refine ⟨σ.symm (φ y).2, φ.injOn (h.mem_source_iff.1 (σ.map_target hv)) hy ?_⟩
    exact (h.apply_symm_apply hv).trans hφy.symm

/-- The transversal meets the domain `U` of an adapted chart `φ` in the slice
`U ∩ φ⁻¹(0 × Q)`. -/
theorem source_inter_range (h : F.IsAdaptedChart ι φ σ) :
    φ.source ∩ range ι = {y | y ∈ φ.source ∧ (φ y).1 = 0} := by
  ext y
  exact ⟨fun hy ↦ ⟨hy.1, (h.mem_range_iff hy.1).1 hy.2⟩,
    fun hy ↦ ⟨hy.1, (h.mem_range_iff hy.1).2 hy.2⟩⟩

/-- **Each plaque of an adapted chart meets the transversal once.** The plaque at a transverse
coordinate `v` in the target of `σ` meets `ι` exactly at `ι (σ.symm v)`. -/
theorem preimage_plaque (h : F.IsAdaptedChart ι φ σ) {v : Q} (hv : v ∈ σ.target) :
    ι ⁻¹' φ.plaque v = {σ.symm v} := by
  ext w
  simp only [mem_preimage, PartialEquiv.mem_plaque, mem_singleton_iff]
  constructor
  · rintro ⟨hw, rfl⟩
    have hw' : w ∈ σ.source := h.mem_source_iff.2 hw
    have hσw : σ.symm (σ w) = w := σ.left_inv hw'
    rw [h.snd_apply hw', hσw]
  · rintro rfl
    exact ⟨h.mem_source_iff.1 (σ.map_target hv), by rw [h.apply_symm_apply hv]⟩

end IsAdaptedChart

/-! ### Existence of adapted charts -/

/-- **The transverse coordinate of a foliation chart is a local diffeomorphism on a transversal.**
If `ι` is a `C^m` transversal of `F`, `1 ≤ m`, whose source is modelled on a complete space, and
`ι z` lies in the domain of a `C^m` foliation chart `φ`, with `z` an interior point, then
`w ↦ (φ (ι w)).2` is a `C^m` local diffeomorphism at `z`. -/
theorem IsFoliationChart.isLocalDiffeomorphAt_snd_comp [CompleteSpace G] [CompleteSpace Q]
    [IsManifold J m N]
    {F : Foliation I n M k} {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} {ι : N → M}
    (hφ : F.IsFoliationChart φ) (hι : F.IsTransversal J m ι) (hm : 1 ≤ m) {z : N}
    (hz : ι z ∈ φ.source) (hIz : J.IsInteriorPoint z) :
    IsLocalDiffeomorphAt J 𝓘(ℝ, Q) m (fun w ↦ (φ (ι w)).2) z := by
  have hm0 : m ≠ 0 := (zero_lt_one.trans_le hm).ne'
  have hιz := (hι.isSmoothEmbedding.contMDiff.mdifferentiableAt hm0 (x := z)).hasMFDerivAt
  have hφz := (φ.mdifferentiableAt hm0 hz).hasMFDerivAt
  have hψ := (hasFDerivAt_snd (p := φ (ι z))).hasMFDerivAt.comp z (hφz.comp z hιz)
  set dφ := mfderiv I 𝓘(ℝ, P × Q) φ (ι z)
  set dι := mfderiv J I ι z
  -- The differential `snd ∘ dφ ∘ dι` is bijective: `dφ` is invertible and carries the tangent space
  -- of `F`, a complement of the range of `dι`, onto the kernel of `snd`.
  have hker (u : E) : u ∈ F.distribution (ι z) ↔ (dφ u : P × Q).2 = 0 := by
    have hmap := hφ.map_mfderiv_distribution _ hz
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · have hu' : (dφ u : P × Q) ∈ LinearMap.ker (LinearMap.snd ℝ P Q) := by
        rw [← hmap]
        exact Submodule.mem_map_of_mem hu
      exact hu'
    · have hu' : (dφ u : P × Q) ∈ LinearMap.ker (LinearMap.snd ℝ P Q) := hu
      rw [← hmap] at hu'
      obtain ⟨u', hu', heq⟩ := Submodule.mem_map.1 hu'
      exact (φ.isInvertible_mfderiv hm0 hz).injective heq ▸ hu'
  let D : G →L[ℝ] Q := (ContinuousLinearMap.snd ℝ P Q).comp (dφ.comp dι)
  have hinj : D.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun v hv ↦ (hι.mfderiv_mem_distribution_iff hm0 (z := z)).1 ?_
    exact (hker _).2 hv
  have hsurj : D.range = ⊤ := LinearMap.range_eq_top.2 fun q ↦ by
    obtain ⟨u, hu⟩ := (φ.isInvertible_mfderiv hm0 hz).surjective ((0 : P), q)
    obtain ⟨_, ⟨v, rfl⟩, b, hb, rfl⟩ :=
      Submodule.mem_sup.1 ((hι.isCompl z).codisjoint.eq_top ▸ Submodule.mem_top (x := u))
    refine ⟨v, ?_⟩
    have hb' := (hker b).1 hb
    have hsum := congrArg Prod.snd hu
    rw [map_add] at hsum
    -- The tangent space of `P × Q` is `P × Q`, where addition is componentwise.
    calc D v = (dφ (dι v)).2 + (dφ b).2 := by rw [hb', add_zero]; rfl
      _ = q := hsum
  have hcont : ContMDiffOn J 𝓘(ℝ, Q) m (fun w ↦ (φ (ι w)).2) (ι ⁻¹' φ.source) :=
    contDiff_snd.contMDiff.comp_contMDiffOn
      (φ.contMDiffOn.comp hι.isSmoothEmbedding.contMDiff.contMDiffOn fun _ hw ↦ hw)
  refine isLocalDiffeomorphAt_of_mfderiv_eq hcont
    (φ.open_source.preimage hι.continuous) hz hIz hm
    (e := (ContinuousLinearEquiv.ofBijective D hinj hsurj : G ≃L[ℝ] Q)) ?_
  exact (ContinuousLinearEquiv.coe_ofBijective D hinj hsurj).trans hψ.mfderiv.symm

/-- The shear `(a, v) ↦ (a - L v, v)` of `P × Q` by a continuous linear map `L : Q → P`. -/
private def shearCLM (L : Q →L[ℝ] P) : (P × Q) →L[ℝ] P × Q :=
  (ContinuousLinearMap.fst ℝ P Q - L.comp (ContinuousLinearMap.snd ℝ P Q)).prod
    (ContinuousLinearMap.snd ℝ P Q)

private theorem shearCLM_apply (L : Q →L[ℝ] P) (p : P × Q) :
    shearCLM L p = (p.1 - L p.2, p.2) :=
  rfl

/-- A shear preserves the horizontal subspace. -/
private theorem map_shearCLM_ker_snd (L : Q →L[ℝ] P) :
    (LinearMap.ker (LinearMap.snd ℝ P Q)).map (shearCLM L).toLinearMap =
      LinearMap.ker (LinearMap.snd ℝ P Q) := by
  ext ⟨a, b⟩
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.snd_apply,
    ContinuousLinearMap.coe_coe, shearCLM_apply, Prod.mk.injEq, Prod.exists]
  exact ⟨fun ⟨_, _, hb, _, hb'⟩ ↦ hb' ▸ hb, fun hb ↦ ⟨a, 0, rfl, by simp, hb.symm⟩⟩

/-- The nonlinear shear `(a, v) ↦ (a - α v, v)` by a map `α : Q → P` differentiable at `p.2` has
the linear shear by the derivative of `α` as derivative at `p`. -/
private theorem hasFDerivAt_shear {α : Q → P} {p : P × Q} (hα : DifferentiableAt ℝ α p.2) :
    HasFDerivAt (fun p : P × Q ↦ (p.1 - α p.2, p.2)) (shearCLM (fderiv ℝ α p.2)) p :=
  (hasFDerivAt_fst.sub (hα.hasFDerivAt.comp p hasFDerivAt_snd)).prodMk hasFDerivAt_snd

/-- **Shearing a foliation chart.** Following a `C^m` foliation chart `φ` by a shear
`(a, v) ↦ (a - α v, v)`, with `α` of class `C^m` on an open set `T`, gives near any point `x` of
the domain of `φ` with `(φ x).2 ∈ T` a partial diffeomorphism which still carries the tangent
spaces of `F` onto the horizontal subspace. Its domain can be taken inside any open set `O`
containing `x`. -/
private theorem IsFoliationChart.exists_eqOn_shear
    {F : Foliation I n M k} {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    (hφ : F.IsFoliationChart φ) (hm : 1 ≤ m) {α : Q → P} {T : Set Q} (hα : ContDiffOn ℝ m α T)
    (hT : IsOpen T) {O : Set M} (hO : IsOpen O) {x : M} (hx : x ∈ φ.source) (hxT : (φ x).2 ∈ T)
    (hxO : x ∈ O) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m, x ∈ Φ.source ∧
      Φ.source ⊆ φ.source ∩ φ ⁻¹' (univ ×ˢ T) ∩ O ∧
      EqOn (fun y ↦ ((φ y).1 - α (φ y).2, (φ y).2)) Φ Φ.source ∧
      ∀ y ∈ Φ.source, (F.distribution y).map (mfderiv I 𝓘(ℝ, P × Q) Φ y).toLinearMap =
        LinearMap.ker (LinearMap.snd ℝ P Q) := by
  have hm0 : m ≠ 0 := (zero_lt_one.trans_le hm).ne'
  have hUT : IsOpen ((univ : Set P) ×ˢ T) := isOpen_univ.prod hT
  have hSd : ∀ p : P × Q, p.2 ∈ T →
      HasFDerivAt (fun p : P × Q ↦ (p.1 - α p.2, p.2)) (shearCLM (fderiv ℝ α p.2)) p :=
    fun p hp ↦ hasFDerivAt_shear ((hα.differentiableOn hm0 _ hp).differentiableAt
      (hT.mem_nhds hp))
  -- The shear is a `C^m` partial homeomorphism with `C^m` inverse over `T`, hence a local
  -- diffeomorphism, and so is its composite with `φ`.
  obtain ⟨Θ, hΘ, hΘsymm, hΘsrc, hΘapp⟩ :=
    (ContinuousLinearEquiv.prodComm ℝ Q P).exists_contDiffOn_shear 0 hT hα
  have hΘS : ⇑Θ = fun p : P × Q ↦ (p.1 - α p.2, p.2) := funext fun p ↦ by simp [hΘapp]
  have hS : IsLocalDiffeomorphAt 𝓘(ℝ, P × Q) 𝓘(ℝ, P × Q) m
      (fun p : P × Q ↦ (p.1 - α p.2, p.2)) (φ x) :=
    hΘS ▸ Θ.isLocalDiffeomorphAt_of_contMDiffOn (contMDiffOn_iff_contDiffOn.2 hΘ)
      (contMDiffOn_iff_contDiffOn.2 hΘsymm) ((hΘsrc _).2 (by simpa using hxT))
  obtain ⟨Φ, hxΦ, hΦs, hΦ⟩ := ((isLocalDiffeomorphAt_of_eqOn hx (eqOn_refl _ _)).comp
    𝓘(ℝ, P × Q) (P × Q) hS).exists_partialDiffeomorph_eqOn
      ((φ.contMDiffOn.continuousOn.isOpen_inter_preimage φ.open_source hUT).inter hO)
      ⟨⟨hx, mem_univ _, hxT⟩, hxO⟩
  refine ⟨Φ, hxΦ, hΦs, hΦ, fun y hy ↦ ?_⟩
  -- The differential of `Φ` is a linear shear after that of `φ`, and linear shears preserve the
  -- horizontal subspace.
  have hyφ : y ∈ φ.source := (hΦs hy).1.1
  have hd : HasMFDerivAt I 𝓘(ℝ, P × Q) Φ y
      ((shearCLM (fderiv ℝ α (φ y).2)).comp (mfderiv I 𝓘(ℝ, P × Q) φ y)) :=
    ((hSd _ (hΦs hy).1.2.2).hasMFDerivAt.comp y
      (φ.mdifferentiableAt hm0 hyφ).hasMFDerivAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hy) fun y' hy' ↦ (hΦ hy').symm)
  rw [hd.mfderiv]
  -- The linear map underlying a composite of continuous linear maps is the composite.
  exact (Submodule.map_comp _ _ (F.distribution y)).trans
    ((congrArg _ (hφ.map_mfderiv_distribution y hyφ)).trans (map_shearCLM_ker_snd _))

/-- A point `y` of the domain of `φ` whose transverse coordinate lies in the target of a local
inverse `Ψ.symm` of the transverse coordinate of `φ` along `ι`, and whose horizontal coordinate is
that of the point `ι (Ψ.symm (φ y).2)`, is that point. -/
private theorem apply_symm_eq_of_fst_eq {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m}
    {ι : N → M} {Ψ : PartialDiffeomorph J 𝓘(ℝ, Q) N Q m} (hΨsrc : MapsTo ι Ψ.source φ.source)
    (hψΨ : EqOn (fun w ↦ (φ (ι w)).2) Ψ Ψ.source) {y : M} (hy : y ∈ φ.source)
    (hyT : (φ y).2 ∈ Ψ.target) (h1 : (φ (ι (Ψ.symm (φ y).2))).1 = (φ y).1) :
    ι (Ψ.symm (φ y).2) = y := by
  have hw : Ψ.symm (φ y).2 ∈ Ψ.source := Ψ.map_target hyT
  have hΨv : Ψ (Ψ.symm (φ y).2) = (φ y).2 := Ψ.right_inv hyT
  exact φ.injOn (hΨsrc hw) hy (Prod.ext h1 ((hψΨ hw).trans hΨv))

variable [CompleteSpace Q] [CompleteSpace G] [IsManifold J m N]

/-- **Foliation charts adapt to transversals.** Let `ι` be a `C^m` transversal of `F`, `1 ≤ m`,
whose source is modelled on a complete space, and `φ` a `C^m` foliation chart of `F` with values
in `P × Q`, `Q` complete, whose domain contains `ι z` for an interior point `z`. Then a
shear of `φ`, restricted to a neighbourhood of `ι z`, is a foliation chart adapted to `ι`, with
target a ball centred at `(0, σ z)`. -/
theorem IsFoliationChart.exists_isAdaptedChart {F : Foliation I n M k}
    {φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m} {ι : N → M}
    (hφ : F.IsFoliationChart φ) (hι : F.IsTransversal J m ι) (hm : 1 ≤ m) {z : N}
    (hz : ι z ∈ φ.source) (hIz : J.IsInteriorPoint z) :
    ∃ (φ' : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m)
      (σ : PartialDiffeomorph J 𝓘(ℝ, Q) N Q m) (r : ℝ),
      F.IsAdaptedChart ι φ' σ ∧ ι z ∈ φ'.source ∧ φ'.source ⊆ φ.source ∧ 0 < r ∧
        φ'.target = Metric.ball ((0 : P), σ z) r := by
  -- The transverse coordinate of `φ` is a partial diffeomorphism `Ψ` near `z` on the transversal.
  obtain ⟨Ψ, hzΨ, hΨsrc, hψΨ⟩ :=
    (hφ.isLocalDiffeomorphAt_snd_comp hι hm hz hIz).exists_partialDiffeomorph_eqOn
      (φ.open_source.preimage hι.continuous) hz
  -- The horizontal coordinate `α` of the transversal, as a function of the transverse one; the
  -- shear by `α` moves the transversal onto `{0} × Q`. Near `ι z` the transversal is
  -- `ι(Ψ.source)`, cut out by an open set `O`.
  have hα : ContDiffOn ℝ m (fun v ↦ (φ (ι (Ψ.symm v))).1) Ψ.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contDiff_fst.contMDiff.comp_contMDiffOn (φ.contMDiffOn.comp
      (hι.isSmoothEmbedding.contMDiff.comp_contMDiffOn Ψ.symm.contMDiffOn)
      fun v hv ↦ hΨsrc (Ψ.map_target hv))
  have hφz : (φ (ι z)).2 ∈ Ψ.target := by
    have hψz : (φ (ι z)).2 = Ψ z := hψΨ hzΨ
    rw [hψz]
    exact Ψ.map_source hzΨ
  obtain ⟨O, hO, hOΨ⟩ := hι.isSmoothEmbedding.isEmbedding.isInducing.isOpen_iff.1 Ψ.open_source
  obtain ⟨Φ, hxΦ, hΦs, hΦ, hflat⟩ :=
    hφ.exists_eqOn_shear hm hα Ψ.open_target hO hz hφz (hOΨ.symm ▸ hzΨ : z ∈ ι ⁻¹' O)
  -- Restrict to a ball, and read the transversal in the resulting chart.
  obtain ⟨φ', r, hφ', hxφ', hr, htarget, hsub, hcoe⟩ :=
    exists_isFoliationChart_of_map_mfderiv_eq_ker_snd F Φ hflat hxΦ
  have hφ'Φ (y : M) (hy : y ∈ φ'.source) :
      φ' y = ((φ y).1 - (φ (ι (Ψ.symm (φ y).2))).1, (φ y).2) := by
    rw [hcoe]
    exact (hΦ (hsub hy)).symm
  have hι' : IsOpen (ι ⁻¹' φ'.source) := φ'.open_source.preimage hι.continuous
  set σ := Ψ.restrOpen _ hι'
  have hσsrc' : σ.source = Ψ.source ∩ ι ⁻¹' φ'.source := Ψ.restrOpen_source hι'
  have hσsrc : σ.source = ι ⁻¹' φ'.source := by
    rw [hσsrc']
    exact Subset.antisymm (fun _ hw ↦ hw.2) fun w hw ↦ ⟨hOΨ ▸ (hΦs (hsub hw)).2, hw⟩
  have hσ : ∀ w ∈ σ.source, φ' (ι w) = (0, σ w) := fun w hw ↦ by
    rw [hσsrc'] at hw
    have hΨw : Ψ.symm (Ψ w) = w := Ψ.left_inv hw.1
    have hψw : (φ (ι w)).2 = Ψ w := hψΨ hw.1
    rw [hφ'Φ _ hw.2, Ψ.coe_restrOpen hι', hψw, hΨw, sub_self]
  refine ⟨φ', σ, r, ⟨hφ', hσsrc, hσ, fun v hv ↦ ?_⟩, hxφ', fun y hy ↦ (hΦs (hsub hy)).1.1, hr, ?_⟩
  · -- The point of the chart at `(0, v)` is the point `ι (Ψ.symm v)` of the transversal.
    have hy : φ'.symm (0, v) ∈ φ'.source := φ'.map_target hv
    have h0 := (hφ'Φ _ hy).symm.trans (φ'.right_inv hv)
    have hv2 : (φ (φ'.symm (0, v))).2 = v := congrArg Prod.snd h0
    have hyT : (φ (φ'.symm (0, v))).2 ∈ Ψ.target := (hΦs (hsub hy)).1.2.2
    have hιw := apply_symm_eq_of_fst_eq hΨsrc hψΨ (hΦs (hsub hy)).1.1 hyT
      (sub_eq_zero.1 (congrArg Prod.fst h0)).symm
    rw [hv2] at hyT hιw
    rw [Ψ.restrOpen_target hι']
    exact ⟨hyT, show ι (Ψ.symm v) ∈ φ'.source from hιw ▸ hy⟩
  · rw [htarget, hσ z (hσsrc ▸ hxφ')]

/-- **Adapted foliation charts exist.** On a manifold modelled on a finite-dimensional real space
without boundary, every interior point `z` of a `C^m` transversal `ι` of a `C^n` foliation `F` of
rank `k`, for `1 ≤ m ≤ n`, lies in a `C^m` foliation chart adapted to `ι`, with values in any
product `P × Q` where `P` has the leaf dimension `k` and `P × Q` has the dimension of the model;
its target is a ball centred at `(0, σ z)`. -/
theorem IsTransversal.exists_isAdaptedChart [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] {F : Foliation I n M k} {m : ℕ∞}
    [IsManifold J m N] {ι : N → M} (hι : F.IsTransversal J m ι) (hm : 1 ≤ m)
    (hmn : (m : ℕ∞ω) ≤ n) (hP : finrank ℝ P = k)
    (hPQ : finrank ℝ P + finrank ℝ Q = finrank ℝ E) {z : N} (hIz : J.IsInteriorPoint z) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) m)
      (σ : PartialDiffeomorph J 𝓘(ℝ, Q) N Q m) (r : ℝ),
      F.IsAdaptedChart ι φ σ ∧ ι z ∈ φ.source ∧ 0 < r ∧
        φ.target = Metric.ball ((0 : P), σ z) r := by
  obtain ⟨φ, -, hφ, hz, -⟩ := exists_isFoliationChart F hm hmn hP hPQ (ι z)
  obtain ⟨φ', σ, r, h, hz', -, hr, htarget⟩ :=
    hφ.exists_isAdaptedChart hι (by exact_mod_cast hm) hz hIz
  exact ⟨φ', σ, r, h, hz', hr, htarget⟩

end Foliation

end TauCeti
