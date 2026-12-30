/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Number
public import TauCeti.Geometry.Manifold.SymmetricPower.Symplectic
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.AreaFormula
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Sard.EqualDimension
import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.MovingPoints
import TauCeti.Geometry.Manifold.SymmetricPower.Diagonal
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence
import TauCeti.Geometry.Manifold.SymmetricPower.NearlySymmetric
import TauCeti.Geometry.Symplectic.Manifold.Energy
import TauCeti.MeasureTheory.Covering.DisjointCover

/-!
# The area of a holomorphic curve in the symmetric power

Let `σ` be a two-form on a complex curve `α`, for instance an area form on a Heegaard surface. It
induces a two-form `σ.symPowerForm n` on the unordered tuples of distinct points of `α`. For a map
`f` from a planar domain to `Sym α n`, the coefficient

`(σ.symPowerForm n)(∂ₓf, ∂ᵧf)`

of the pulled-back form is `TauCeti.SmoothTwoForm.symPowerDensity`; its integral is the symplectic
area, or energy, of `f`. Suppose that `σ` tames the complex structure, and that `f` is holomorphic
on a connected open set `U` and not contained in the diagonal. If almost every basepoint divisor
`V_z = {z} × Sym^{n-1}(α)` meets `f` at only finitely many parameters of `U`, this file computes the
area of `f` on `U` from its intersection numbers `n_z(f)` with these divisors:

`∫_U f^*(σ.symPowerForm n) = ∫_α n_z(f) dσ(z)`.

The same holds on every null-measurable subset of `U` that almost every `V_z` meets at only finitely
many parameters. This finiteness holds on the compact subsets of `U`, and on `U` itself if `U` is
bounded and `f` extends continuously to its closure, sending the frontier off almost every `V_z`.
Without it, the area is the integral of the number of intersections with `V_z`, counted in `ℕ∞`.

So, under these hypotheses, the area is determined by the multiplicities `n_z(f)`. If these are
constant on the regions of a decomposition of `α`, as they are for a holomorphic disk with boundary
on the tori of a Heegaard diagram, then the area of `f` is the area of its domain
`∑ᵣ n_r(f) · R_r`, and a bound on the multiplicities bounds the area.

## Proof

Off the diagonal `f` is locally an unordered tuple of holomorphic functions `g₁, …, gₙ` with
distinct values, and its density is the sum of the densities of the `gₖ`. By the area formula
(`TauCeti.RoughForm.lintegral_ofReal_abs_apply_mfderiv_eq_lintegral_encard`) each `gₖ` contributes
the area of its image, counted with multiplicity, and together they count the parameters `t` with
`z ∈ f t`. Countably many such pieces cover the parameters off the diagonal. As `U` is connected and
`f` is not contained in the diagonal, only countably many parameters are sent into the diagonal, and
they affect only a null set of `z`. By Sard's theorem almost every `z` is a regular value of all the
`gₖ`; then every intersection with `V_z` has order one, so the number of intersections is `n_z(f)`
if it is finite.

## Main declarations

* `TauCeti.SmoothTwoForm.symPowerDensity`: the coefficient of the pulled-back form.
* `TauCeti.SmoothTwoForm.symPowerDensity_eq_sum`: it is the sum of the densities of the moving
  points.
* `TauCeti.SmoothTwoForm.symPowerDensity_congr`: it depends only on the germ of the curve.
* `TauCeti.SmoothTwoForm.continuousAt_symPowerDensity` and
  `TauCeti.SmoothTwoForm.aemeasurable_symPowerDensity`: for a holomorphic curve it is continuous off
  the diagonal, and almost everywhere measurable.
* `TauCeti.SmoothTwoForm.Tames.symPowerDensity_nonneg`: it is nonnegative for holomorphic curves.
* `TauCeti.ae_forall_basepointIntersectionOrder_eq_one`: for almost every `z`, all intersections
  of a holomorphic curve with `V_z` have order one.
* `TauCeti.SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_lintegral_encard`: the area of a
  holomorphic curve as an integral of numbers of intersections.
* `SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_lintegral_basepointIntersectionNumber`:
  the area as the integral of `n_z(f)`, if almost every `V_z` meets the curve at only finitely many
  parameters.
* `TauCeti.SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_of_isCompact`: the case of a compact
  set of parameters.
* `TauCeti.SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_of_frontier`: the case of a bounded
  domain whose frontier misses almost every `V_z`.
* `TauCeti.SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_tsum_mul` and
  `TauCeti.SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_tsum_mul_of_frontier`: the area of a
  holomorphic curve is the area of its domain.
* `TauCeti.SmoothTwoForm.Tames.setLIntegral_symPowerDensity_le_mul` and
  `TauCeti.SmoothTwoForm.Tames.setLIntegral_symPowerDensity_le_mul_of_frontier`: the energy bound.

## References

* P. Ozsváth, Z. Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
  Ann. of Math. 159 (2004), Section 3 (energy bounds from the multiplicities of a domain).
-/

public section

open Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {α : Type*} [TopologicalSpace α] [T2Space α] {n : ℕ}
  [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α]

attribute [local instance] symChartedSpace isManifold_symChartedSpace_real
  Complex.finrank_real_complex_fact

local instance : IsManifold 𝓘(ℝ, ℂ) ∞ α := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›

local instance : IsManifold 𝓘(ℂ) ∞ α := IsManifold.of_ne_zero ∞ one_ne_zero ‹_›

local instance : Fact (finrank ℝ ℂ = 2 * 1) := ⟨by simp⟩

local instance : IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ (Sym α n) :=
  IsManifold.of_ne_zero ∞ (by simp) isManifold_symChartedSpace

variable {σ : SmoothTwoForm 𝓘(ℝ, ℂ) α} {f : ℂ → Sym α n}

namespace SmoothTwoForm

open Classical in
/-- The coefficient `(σ.symPowerForm n)(∂ₓf, ∂ᵧf)` at the parameter `t = x + iy` of the pullback
along `f : ℂ → Sym α n` of the two-form induced by `σ` on the symmetric power. The induced form
lives on the tuples of distinct points; the value is `0` where `f t` has a repeated point. -/
noncomputable def symPowerDensity (σ : SmoothTwoForm 𝓘(ℝ, ℂ) α) (f : ℂ → Sym α n) (t : ℂ) : ℝ :=
  -- The derivatives are tangent vectors of `Sym α n` at `f t`, and the form takes tangent vectors
  -- of the open subset `nodupSymOpens α n` at `⟨f t, h⟩`. Both tangent spaces are the model space
  -- `Fin n → ℂ` by definition.
  if h : f t ∈ nodupSymOpens α n then
    (σ.symPowerForm n).eval₂ ⟨f t, h⟩ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f t (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f t Complex.I)
  else 0

/-- At a tuple of distinct points, the density is the value of the induced form on the two partial
derivatives of the curve. -/
theorem symPowerDensity_of_mem {t : ℂ} (h : f t ∈ nodupSymOpens α n) :
    σ.symPowerDensity f t =
      (σ.symPowerForm n).eval₂ ⟨f t, h⟩ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f t (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f t Complex.I) :=
  dite_eq_left h

/-- The density vanishes at parameters sent to a tuple with a repeated point. -/
theorem symPowerDensity_of_not_nodup {t : ℂ} (h : ¬ (f t : Multiset α).Nodup) :
    σ.symPowerDensity f t = 0 :=
  dite_eq_right (mem_nodupSymOpens.not.2 h)

/-- The density at `t` depends only on the germ of the curve at `t`. -/
theorem symPowerDensity_congr {g : ℂ → Sym α n} {t : ℂ} (h : f =ᶠ[𝓝 t] g) :
    σ.symPowerDensity f t = σ.symPowerDensity g t := by
  have hfg : f t = g t := h.self_of_nhds
  by_cases hg : g t ∈ nodupSymOpens α n
  · have hf : f t ∈ nodupSymOpens α n := hfg ▸ hg
    rw [symPowerDensity_of_mem hf, symPowerDensity_of_mem hg, h.mfderiv_eq]
    exact (σ.symPowerForm n).eval₂_congr_basePoint (Subtype.ext hfg) _ _
  · rw [symPowerDensity_of_not_nodup (mem_nodupSymOpens.not.1 hg),
      symPowerDensity_of_not_nodup (mem_nodupSymOpens.not.1 (hfg ▸ hg))]

/-- **The density is a sum over the moving points.** If near `t` the curve `f` consists of the
points `g k`, differentiable at `t` and distinct there, then its density at `t` is the sum of the
coefficients `σ(∂ₓgₖ, ∂ᵧgₖ)`. -/
theorem symPowerDensity_eq_sum {g : Fin n → ℂ → α} {t : ℂ}
    (hf : ∀ᶠ s in 𝓝 t, f s = Sym.ofFn fun k ↦ g k s)
    (hg : ∀ k, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g k) t) (hinj : Injective fun k ↦ g k t) :
    σ.symPowerDensity f t = ∑ k, σ.eval₂ (g k t) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g k) t (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g k) t Complex.I) := by
  set p : injectiveTupleOpens α n := ⟨fun k ↦ g k t, mem_injectiveTupleOpens.2 hinj⟩
  have hft : f t = (ofFnNodup p : Sym α n) := hf.self_of_nhds.trans (coe_ofFnNodup p).symm
  have hofFn : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin n → ℂ) (Sym.ofFn : (Fin n → α) → Sym α n) p :=
    (Sym.contMDiffOn_ofFn_real.contMDiffAt
      (coe_injectiveTupleOpens (X := α) n ▸
        (injectiveTupleOpens α n).isOpen.mem_nhds p.property)).mdifferentiableAt (by simp)
  -- The curve is the quotient map composed with the moving ordered tuple.
  have hd (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f t v =
      mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p
        (fun k ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g k) t v) := by
    have h := (hofFn.hasMFDerivAt.comp t
      (hasMFDerivAt_pi fun k ↦ (hg k).hasMFDerivAt)).congr_of_eventuallyEq hf
    exact (DFunLike.congr_fun h.mfderiv v).trans (mfderiv_ofFnNodup_apply p _).symm
  have hmem : f t ∈ nodupSymOpens α n := hft ▸ (ofFnNodup p).property
  have hx : (⟨f t, hmem⟩ : nodupSymOpens α n) = ofFnNodup p := Subtype.ext hft
  refine (symPowerDensity_of_mem hmem).trans ?_
  refine Eq.trans ?_ (σ.eval₂_symPowerForm_mfderiv_ofFnNodup p
    (fun k ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g k) t (1 : ℂ))
    (fun k ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g k) t Complex.I))
  -- The tangent spaces of `Sym α n` at `f t` and of `nodupSymOpens α n` at `⟨f t, hmem⟩` and at
  -- `ofFnNodup p` are all `Fin n → ℂ` by definition: `hd` rewrites the vectors there, and then the
  -- point changes with the vectors fixed.
  exact (congrArg₂ (fun v w : Fin n → ℂ ↦ (σ.symPowerForm n).eval₂ ⟨f t, hmem⟩ v w) (hd _)
    (hd _)).trans ((σ.symPowerForm n).eval₂_congr_basePoint hx _ _)

end SmoothTwoForm

omit [T2Space α] in
/-- A form taming the complex structure is nonnegative on the partial derivatives `∂ₓu` and
`∂ᵧu = i ∂ₓu` of a holomorphic map. -/
private theorem eval₂_mfderiv_one_I_nonneg (hσ : σ.Tames (ofComplexManifold ℂ α)) {u : ℂ → α}
    {t : ℂ} (hu : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u t) :
    0 ≤ σ.eval₂ (u t) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) u t (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) u t Complex.I) := by
  have h := hσ.eval₂_mfderiv_apply_nonneg (isPseudoholomorphicAt_ofComplexManifold_iff.2 hu) (1 : ℂ)
  rwa [ofComplexManifold_apply (M := ℂ), smul_eq_mul, mul_one] at h

/-- The density of a curve complex differentiable at `t` is nonnegative at `t` when `σ` tames the
complex structure. -/
theorem SmoothTwoForm.Tames.symPowerDensity_nonneg (hσ : σ.Tames (ofComplexManifold ℂ α))
    {t : ℂ} (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f t) : 0 ≤ σ.symPowerDensity f t := by
  by_cases h : f t ∈ nodupSymOpens α n
  · rw [SmoothTwoForm.symPowerDensity_of_mem h]
    -- The real differential of `f` is complex linear, so it sends `i` to `i` times the image of
    -- `1`. On the open set of tuples of distinct points the complex structure is multiplication by
    -- `i` on the model space `Fin n → ℂ`. The identifications `Manifold.tangentSpaceOpenEquiv` of
    -- the tangent spaces of the open set and of `Sym α n` at `f t` are the identity of `Fin n → ℂ`.
    have hI : (ofComplexManifold (Fin n → ℂ) (Sym α n)).restrictOpen (nodupSymOpens α n) ⟨f t, h⟩
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f t (1 : ℂ)) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f t Complex.I :=
      (restrictOpen_apply _ _ _ _).trans <|
        (congrArg (fun v ↦ (Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ))
          (⟨f t, h⟩ : nodupSymOpens α n)).symm (ofComplexManifold (Fin n → ℂ) (Sym α n) (f t) v))
          (Manifold.tangentSpaceOpenEquiv_apply _ _)).trans <|
        (Manifold.tangentSpaceOpenEquiv_symm_apply _ _).trans <|
        (ofComplexManifold_apply (E := Fin n → ℂ) (M := Sym α n) (f t)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin n → ℂ) f t (1 : ℂ))).trans <|
        (hf.mfderiv_modelWithCornersSelf_smul ℝ Complex.I (1 : ℂ)).symm.trans
          (congrArg _ (mul_one Complex.I))
    exact ((hσ.symPowerForm n).eval₂_nonneg _ _).trans_eq (congrArg _ hI)
  · exact (σ.symPowerDensity_of_not_nodup (mem_nodupSymOpens.not.1 h)).ge

/-! ### Regularity of the density -/

omit [T2Space α] in
/-- The coefficient `σ(∂ₓu, ∂ᵧu)` of a holomorphic map `u` is continuous. -/
private theorem continuousOn_eval₂_mfderiv {O : Set ℂ} {u : ℂ → α} (hO : IsOpen O)
    (hu : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u O) :
    ContinuousOn (fun t ↦ σ.eval₂ (u t) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) u t (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) u t Complex.I)) O := by
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 u O := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (hu.contMDiffOn (n := 1) hO).restrictScalars ℝ
  exact (IsSmoothForm.continuousOn_apply_mfderiv (σ.isSmoothForm.of_le bot_le) hO hsm 1
    Complex.I).congr fun t _ ↦ SmoothBundleForm.eval₂_apply _ _ _ _

/-- The density of a curve holomorphic on an open set `U` is continuous at the parameters of `U`
sent to a tuple of distinct points. -/
theorem SmoothTwoForm.continuousAt_symPowerDensity {U : Set ℂ} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U) {t : ℂ} (ht : t ∈ U)
    (hnd : (f t : Multiset α).Nodup) : ContinuousAt (σ.symPowerDensity f) t := by
  obtain ⟨O, -, hO, htO, g, hg, hfg⟩ := exists_isOpen_mdifferentiableOn_ofFn_eq hU hf ht hnd
  refine ((continuousOn_finsetSum Finset.univ fun k _ ↦
    continuousOn_eval₂_mfderiv (σ := σ) hO (hg k)).continuousAt (hO.mem_nhds htO)).congr ?_
  filter_upwards [hO.mem_nhds htO] with s hs
  exact (σ.symPowerDensity_eq_sum
    (by filter_upwards [hO.mem_nhds hs] with r hr using (hfg r hr).1.symm)
    (fun k ↦ ((hg k).mdifferentiableAt
      (hO.mem_nhds hs)).restrictScalars_modelWithCornersSelf ℝ) (hfg s hs).2).symm

/-- The density of a curve holomorphic on an open set `U` is almost everywhere measurable on every
set `A ⊆ U`. -/
theorem SmoothTwoForm.aemeasurable_symPowerDensity {U A : Set ℂ} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U) (hAU : A ⊆ U) :
    AEMeasurable (σ.symPowerDensity f) (volume.restrict A) := by
  -- The density is continuous on the open set `G` of parameters of `U` sent off the diagonal, and
  -- vanishes on the rest of `U`.
  set G := U ∩ f ⁻¹' nodupSymOpens α n
  have hG : IsOpen G := hf.continuousOn.isOpen_inter_preimage hU (nodupSymOpens α n).isOpen
  have hcont : ContinuousOn (σ.symPowerDensity f) G := fun t ht ↦
    (continuousAt_symPowerDensity hU hf ht.1 (mem_nodupSymOpens.1 ht.2)).continuousWithinAt
  have hind (t : ℂ) (ht : t ∈ U) : G.indicator (σ.symPowerDensity f) t = σ.symPowerDensity f t := by
    by_cases htG : t ∈ G
    · exact indicator_of_mem htG _
    · rw [indicator_of_notMem htG,
        σ.symPowerDensity_of_not_nodup fun h ↦ htG ⟨ht, mem_nodupSymOpens.2 h⟩]
  refine ((((aemeasurable_indicator_iff hG.measurableSet).2
    (hcont.aemeasurable hG.measurableSet)).restrict (s := U)).congr ?_).mono_measure
    (Measure.restrict_mono hAU le_rfl)
  filter_upwards [ae_restrict_mem hU.measurableSet] with t ht using hind t ht

/-! ### The area formula -/

section Sheet

variable {O : Set ℂ} {g : Fin n → ℂ → α}

omit [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α] in
/-- Where a curve consists of the distinct points `g k t`, its intersections with the divisor of `z`
are the parameters at which one of the `g k` passes through `z`. -/
private theorem encard_inter_preimage_basepointDivisor
    (hfg : ∀ t ∈ O, Sym.ofFn (fun k ↦ g k t) = f t ∧ Injective fun k ↦ g k t) {A : Set ℂ}
    (hAO : A ⊆ O) (z : α) :
    ((A ∩ f ⁻¹' Sym.basepointDivisor z).encard : ℝ≥0∞) =
      ∑ k, ((A ∩ g k ⁻¹' {z}).encard : ℝ≥0∞) := by
  have hU : A ∩ f ⁻¹' Sym.basepointDivisor z = ⋃ k, A ∩ g k ⁻¹' {z} := by
    ext t
    simp only [mem_inter_iff, mem_preimage, Sym.mem_basepointDivisor, mem_iUnion, exists_and_left,
      mem_singleton_iff]
    refine and_congr_right fun ht ↦ ?_
    rw [← (hfg t (hAO ht)).1, Sym.mem_ofFn]
  have hd : Pairwise (Disjoint on fun k ↦ A ∩ g k ⁻¹' {z}) := fun i j hij ↦
    disjoint_left.2 fun t hi hj ↦ hij ((hfg t (hAO hi.1)).2 (hi.2.trans (Eq.symm hj.2)))
  simp only [hU, ← ENNReal.tsum_set_one]
  rw [tsum_iUnion_eq_tsum (fun _ ↦ (1 : ℝ≥0∞)) _ hd, tsum_fintype]

variable [LindelofSpace α] [MeasurableSpace α] [BorelSpace α]

/-- The area of a curve consisting of distinct holomorphically moving points, together with the
measurability of the number of its intersections. -/
private theorem aemeasurable_and_lintegral_eq_of_sheet (hσ : σ.Tames (ofComplexManifold ℂ α))
    (hO : IsOpen O) (hg : ∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g k) O)
    (hfg : ∀ t ∈ O, Sym.ofFn (fun k ↦ g k t) = f t ∧ Injective fun k ↦ g k t) {A : Set ℂ}
    (hA : NullMeasurableSet A) (hAO : A ⊆ O) :
    AEMeasurable (fun z ↦ ((A ∩ f ⁻¹' Sym.basepointDivisor z).encard : ℝ≥0∞))
        (σ.liouvilleMeasure 1) ∧
      ∫⁻ t in A, ENNReal.ofReal (σ.symPowerDensity f t) =
        ∫⁻ z, ((A ∩ f ⁻¹' Sym.basepointDivisor z).encard : ℝ≥0∞) ∂σ.liouvilleMeasure 1 := by
  have hsm (k : Fin n) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (g k) O := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      ((hg k).contMDiffOn (n := 1) hO).restrictScalars ℝ
  have hm (k : Fin n) : AEMeasurable (fun z ↦ ((A ∩ g k ⁻¹' {z}).encard : ℝ≥0∞))
      (σ.liouvilleMeasure 1) := by
    rw [SmoothTwoForm.liouvilleMeasure_one]
    exact RoughForm.aemeasurable_encard_inter_preimage_singleton σ.val (μ := volume)
      Complex.finrank_real_complex hO (hsm k) hA hAO
  -- Each point of the tuple sweeps out the area of its image, counted with multiplicity.
  have harea (k : Fin n) : ∫⁻ t in A, ENNReal.ofReal (σ.eval₂ (g k t)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g k) t (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g k) t Complex.I)) =
        ∫⁻ z, ((A ∩ g k ⁻¹' {z}).encard : ℝ≥0∞) ∂σ.liouvilleMeasure 1 := by
    have h := RoughForm.lintegral_ofReal_abs_apply_mfderiv_eq_lintegral_encard σ.val
      Complex.basisOneI hO (hsm k) (by rwa [Complex.addHaar_basisOneI]) hAO
    rw [SmoothTwoForm.liouvilleMeasure_one, ← h, Complex.addHaar_basisOneI]
    refine lintegral_congr_ae ((ae_restrict_mem₀ hA).mono fun t ht ↦ ?_)
    have h0 := eval₂_mfderiv_one_I_nonneg hσ ((hg k).mdifferentiableAt (hO.mem_nhds (hAO ht)))
    refine congrArg ENNReal.ofReal ((abs_of_nonneg h0).symm.trans (congrArg _ ?_))
    refine (SmoothBundleForm.eval₂_apply _ _ _ _).trans (congrArg (σ.val (g k t)) ?_)
    funext l
    fin_cases l <;> simp
  simp only [encard_inter_preimage_basepointDivisor hfg hAO]
  refine ⟨Finset.aemeasurable_fun_sum _ fun k _ ↦ hm k, ?_⟩
  rw [lintegral_finsetSum' _ fun k _ ↦ hm k]
  simp only [← harea]
  rw [← lintegral_finsetSum' _ fun k _ ↦ (((continuousOn_eval₂_mfderiv hO (hg k)).aemeasurable
    hO.measurableSet).mono_measure (Measure.restrict_mono hAO le_rfl)).ennreal_ofReal]
  refine lintegral_congr_ae ((ae_restrict_mem₀ hA).mono fun t ht ↦ ?_)
  have hgt (k : Fin n) := (hg k).mdifferentiableAt (hO.mem_nhds (hAO ht))
  dsimp only
  rw [SmoothTwoForm.symPowerDensity_eq_sum
    (by filter_upwards [hO.mem_nhds (hAO ht)] with s hs using (hfg s hs).1.symm)
    (fun k ↦ (hgt k).restrictScalars_modelWithCornersSelf ℝ) (hfg t (hAO ht)).2,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ eval₂_mfderiv_one_I_nonneg hσ (hgt k)]

variable (σ) in
/-- Almost every divisor meets a curve consisting of distinct holomorphically moving points with
intersection order one. -/
private theorem ae_basepointIntersectionOrder_eq_one_of_sheet (hO : IsOpen O)
    (hg : ∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g k) O)
    (hfg : ∀ t ∈ O, Sym.ofFn (fun k ↦ g k t) = f t ∧ Injective fun k ↦ g k t) :
    ∀ᵐ z ∂σ.liouvilleMeasure 1, ∀ w ∈ O, f w ∈ Sym.basepointDivisor z →
      basepointIntersectionOrder z f w = 1 := by
  have hgt (k : Fin n) (t : ℂ) (ht : t ∈ O) := (hg k).mdifferentiableAt (hO.mem_nhds ht)
  -- Almost no point is a critical value of one of the moving points.
  have hcrit (k : Fin n) : ∀ᵐ z ∂σ.liouvilleMeasure 1,
      z ∉ g k '' {t ∈ O | ¬ IsRegularPoint 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g k) t} := by
    rw [SmoothTwoForm.liouvilleMeasure_one]
    exact measure_eq_zero_iff_ae_notMem.1 (RoughForm.measure_eq_zero_of_isNullSet _
      (isNullSet_image_of_not_isRegularPoint rfl
        (fun t ht ↦ (hgt k t ht.1).restrictScalars_modelWithCornersSelf ℝ) fun t ht ↦ ht.2))
  filter_upwards [ae_all_iff.2 hcrit] with z hz w hw hzw
  rw [Sym.mem_basepointDivisor, ← (hfg w hw).1, Sym.mem_ofFn] at hzw
  obtain ⟨k, rfl⟩ := hzw
  refine basepointIntersectionOrder_eq_one_of_mfderiv_ne_zero
    (by filter_upwards [hO.mem_nhds hw] with s hs using (hfg s hs).1.symm)
    (fun j ↦ by filter_upwards [hO.mem_nhds hw] with s hs using hgt j s hs)
    (fun j hj ↦ (hfg w hw).2 hj) fun h0 ↦ hz k ⟨w, ⟨hw, fun hreg ↦ ?_⟩, rfl⟩
  obtain ⟨v, hv⟩ := isRegularPoint_iff.1 hreg (1 : ℂ)
  have hv' := ((hgt k w hw).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).symm.trans hv
  rw [h0] at hv'
  -- The tangent spaces of `ℂ` and `α` are `ℂ` by definition, and the zero map sends `v` to `0`, so
  -- `hv'` says that `0 = 1` in `ℂ`.
  have h01 : (0 : ℂ) = 1 := hv'
  exact zero_ne_one h01

end Sheet

section Global

variable {U A : Set ℂ}

/-- A holomorphic curve off the diagonal is covered by countably many disjoint measurable pieces on
which it consists of distinct holomorphically moving points. -/
private theorem exists_sheet_cover (hU : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U)
    (hA₀ : A.Nonempty) (hAU : A ⊆ U) (hnd : ∀ t ∈ A, (f t : Multiset α).Nodup) :
    ∃ D : ℕ → Set ℂ, (∀ i, MeasurableSet (D i)) ∧ Pairwise (Disjoint on D) ∧ A ⊆ ⋃ i, D i ∧
      ∀ i, ∃ (O : Set ℂ) (g : Fin n → ℂ → α), IsOpen O ∧ D i ⊆ O ∧
        (∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g k) O) ∧
        ∀ t ∈ O, Sym.ofFn (fun k ↦ g k t) = f t ∧ Injective fun k ↦ g k t := by
  have hloc (t : ℂ) (ht : t ∈ A) : ∃ O : Set ℂ, IsOpen O ∧ t ∈ O ∧ ∃ g : Fin n → ℂ → α,
      (∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g k) O) ∧
        ∀ s ∈ O, Sym.ofFn (fun k ↦ g k s) = f s ∧ Injective fun k ↦ g k s := by
    obtain ⟨O, -, hO, htO, g, hg⟩ :=
      exists_isOpen_mdifferentiableOn_ofFn_eq hU hf (hAU ht) (hnd t ht)
    exact ⟨O, hO, htO, g, hg⟩
  choose! O hO htO hg using hloc
  obtain ⟨D, hDm, hDd, hAD, hDO⟩ := exists_disjoint_measurableSet_cover_of_mem_nhds hA₀
    (HereditarilyLindelofSpace.isLindelof A) O (fun t ht ↦ (hO t ht).mem_nhds (htO t ht))
    fun t ht ↦ (hO t ht).measurableSet
  refine ⟨D, hDm, hDd, hAD, fun i ↦ ?_⟩
  obtain ⟨t, ht, hDt⟩ := hDO i
  obtain ⟨g, hg⟩ := hg t ht
  exact ⟨O t, g, hO t ht, hDt, hg⟩

variable [LindelofSpace α] [MeasurableSpace α] [BorelSpace α]

/-- The area of a holomorphic curve on a set of parameters sent off the diagonal. -/
private theorem lintegral_eq_of_nodup (hσ : σ.Tames (ofComplexManifold ℂ α))
    (hU : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U) (hA : NullMeasurableSet A)
    (hAU : A ⊆ U) (hnd : ∀ t ∈ A, (f t : Multiset α).Nodup) :
    ∫⁻ t in A, ENNReal.ofReal (σ.symPowerDensity f t) =
      ∫⁻ z, ((A ∩ f ⁻¹' Sym.basepointDivisor z).encard : ℝ≥0∞) ∂σ.liouvilleMeasure 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA₀
  · simp
  obtain ⟨D, hDm, hDd, hAD, hD⟩ := exists_sheet_cover hU hf hA₀ hAU hnd
  have hdisj : Pairwise (Disjoint on fun i ↦ A ∩ D i) := fun i j hij ↦
    (hDd hij).mono inter_subset_right inter_subset_right
  have hAeq : A = ⋃ i, A ∩ D i := by rw [← inter_iUnion, inter_eq_left.2 hAD]
  have hAm (i : ℕ) : NullMeasurableSet (A ∩ D i) := hA.inter (hDm i).nullMeasurableSet
  choose O g hO hDO hg hfg using hD
  have hpiece (i : ℕ) := aemeasurable_and_lintegral_eq_of_sheet hσ (hO i) (hg i) (hfg i) (hAm i)
    (inter_subset_right.trans (hDO i))
  have hcount (z : α) : ((A ∩ f ⁻¹' Sym.basepointDivisor z).encard : ℝ≥0∞) =
      ∑' i, ((A ∩ D i ∩ f ⁻¹' Sym.basepointDivisor z).encard : ℝ≥0∞) := by
    conv_lhs => rw [hAeq, iUnion_inter]
    simp only [← ENNReal.tsum_set_one]
    exact tsum_iUnion_eq_tsum (fun _ ↦ (1 : ℝ≥0∞)) _ fun i j hij ↦
      (hdisj hij).mono inter_subset_left inter_subset_left
  simp only [hcount]
  rw [lintegral_tsum fun i ↦ (hpiece i).1]
  conv_lhs => rw [hAeq]
  rw [lintegral_iUnion₀ hAm fun i j hij ↦ (hdisj hij).aedisjoint]
  exact tsum_congr fun i ↦ (hpiece i).2

omit [T2Space α] in
variable (σ) in
/-- Almost every divisor misses the points of a curve over a countable set of parameters. -/
private theorem ae_forall_notMem_of_countable (hA : A.Countable) :
    ∀ᵐ z ∂σ.liouvilleMeasure 1, ∀ t ∈ A, f t ∉ Sym.basepointDivisor z := by
  refine (ae_ball_iff hA).2 fun t _ ↦ ?_
  have hfin : {z | z ∈ f t}.Finite := (Multiset.finite_toSet (f t : Multiset α))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero (σ.liouvilleMeasure 1))]
    with z hz using mt Sym.mem_basepointDivisor.1 hz

variable (σ) in
/-- **Generic intersections have order one.** Let `f` be holomorphic on the open set `U`, and let
`A ⊆ U` contain only countably many parameters sent into the diagonal. For almost every `z`, every
intersection of `f` with the divisor of `z` at a parameter of `A` has order one. -/
theorem ae_forall_basepointIntersectionOrder_eq_one
    (hU : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U)
    (hAU : A ⊆ U) (hdiag : (A ∩ {t | ¬ (f t : Multiset α).Nodup}).Countable) :
    ∀ᵐ z ∂σ.liouvilleMeasure 1, ∀ w ∈ A, f w ∈ Sym.basepointDivisor z →
      basepointIntersectionOrder z f w = 1 := by
  set S := A ∩ {t | ¬ (f t : Multiset α).Nodup}
  rcases (A \ S).eq_empty_or_nonempty with hAS | hAS
  · filter_upwards [ae_forall_notMem_of_countable (f := f) σ hdiag] with z hz w hw hzw
    exact absurd hzw (hz w (sdiff_eq_empty.1 hAS hw))
  obtain ⟨D, -, -, hAD, hD⟩ := exists_sheet_cover hU hf hAS (sdiff_subset.trans hAU)
    fun t ht ↦ by_contra fun h ↦ ht.2 ⟨ht.1, h⟩
  have hpiece (i : ℕ) : ∀ᵐ z ∂σ.liouvilleMeasure 1, ∀ w ∈ D i, f w ∈ Sym.basepointDivisor z →
      basepointIntersectionOrder z f w = 1 := by
    obtain ⟨O, g, hO, hDO, hg, hfg⟩ := hD i
    filter_upwards [ae_basepointIntersectionOrder_eq_one_of_sheet σ hO hg hfg] with z hz w hw
      using hz w (hDO hw)
  filter_upwards [ae_forall_notMem_of_countable (f := f) σ hdiag, ae_all_iff.2 hpiece]
    with z hz hz' w hw hzw
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hAD ⟨hw, fun hS ↦ hz w hS hzw⟩)
  exact hz' i w hi hzw

/-- **The area of a holomorphic curve counts its intersections.** Let `σ` tame the complex structure
of `α`, and let `f` be holomorphic on the open set `U`. Let `A ⊆ U` be null-measurable, with only
countably many parameters sent into the diagonal. Then the area of `f` over `A` is the integral over
`α`, for the area measure of `σ`, of the number of parameters in `A` at which `f` meets the divisor
of `z`. The hypothesis on the diagonal holds on a preconnected `U` unless `f` maps `U` into the
diagonal (`TauCeti.countable_inter_setOf_not_nodup_of_isPreconnected`). -/
theorem SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_lintegral_encard
    (hσ : σ.Tames (ofComplexManifold ℂ α)) (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U) (hA : NullMeasurableSet A) (hAU : A ⊆ U)
    (hdiag : (A ∩ {t | ¬ (f t : Multiset α).Nodup}).Countable) :
    ∫⁻ t in A, ENNReal.ofReal (σ.symPowerDensity f t) =
      ∫⁻ z, ((A ∩ f ⁻¹' Sym.basepointDivisor z).encard : ℝ≥0∞) ∂σ.liouvilleMeasure 1 := by
  set S := A ∩ {t | ¬ (f t : Multiset α).Nodup}
  have hAS : (A \ S : Set ℂ) =ᵐ[volume] A := sdiff_null_ae_eq_self (hdiag.measure_zero _)
  rw [← setLIntegral_congr hAS, lintegral_eq_of_nodup (A := A \ S) hσ hU hf
    (hA.diff hdiag.measurableSet.nullMeasurableSet) (sdiff_subset.trans hAU)
    fun t ht ↦ by_contra fun h ↦ ht.2 ⟨ht.1, h⟩]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_forall_notMem_of_countable (f := f) σ hdiag] with z hz
  congr 2
  ext t
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun hS ↦ hz t hS h.2⟩, h.2⟩⟩

/-- **The area of a holomorphic curve is the integral of its multiplicities.** In the situation of
`TauCeti.SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_lintegral_encard`, if almost every
divisor meets `f` at only finitely many parameters of `A`, then the area of `f` over `A` is the
integral over `α` of the basepoint intersection number `n_z(f)` on `A`. -/
theorem SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_lintegral_basepointIntersectionNumber
    (hσ : σ.Tames (ofComplexManifold ℂ α)) (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U) (hA : NullMeasurableSet A) (hAU : A ⊆ U)
    (hdiag : (A ∩ {t | ¬ (f t : Multiset α).Nodup}).Countable)
    (hfin : ∀ᵐ z ∂σ.liouvilleMeasure 1, (A ∩ f ⁻¹' Sym.basepointDivisor z).Finite) :
    ∫⁻ t in A, ENNReal.ofReal (σ.symPowerDensity f t) =
      ∫⁻ z, (basepointIntersectionNumber z f A : ℝ≥0∞) ∂σ.liouvilleMeasure 1 := by
  rw [hσ.setLIntegral_symPowerDensity_eq_lintegral_encard hU hf hA hAU hdiag]
  refine lintegral_congr_ae ?_
  filter_upwards [hfin, ae_forall_basepointIntersectionOrder_eq_one σ hU hf hAU hdiag]
    with z hz hone
  congr 1
  rw [basepointIntersectionNumber_eq_sum hz, hz.encard_eq_coe_toFinset_card,
    Finset.sum_congr rfl fun w hw ↦ hone w (hz.mem_toFinset.1 hw).1 (hz.mem_toFinset.1 hw).2]
  simp

/-- **The area of a holomorphic curve is the area of its domain.** Let `f` and `A` be as in
`TauCeti.SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_lintegral_basepointIntersectionNumber`,
and let regions `R r` cover `α` up to null sets, with null overlaps. If `n_z(f) = D r` on `A` for
almost every `z` in `R r`, then the area of `f` over `A` is `∑ᵣ D r · σ(R r)`. -/
theorem SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_tsum_mul
    (hσ : σ.Tames (ofComplexManifold ℂ α)) (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U) (hA : NullMeasurableSet A) (hAU : A ⊆ U)
    (hdiag : (A ∩ {t | ¬ (f t : Multiset α).Nodup}).Countable)
    (hfin : ∀ᵐ z ∂σ.liouvilleMeasure 1, (A ∩ f ⁻¹' Sym.basepointDivisor z).Finite)
    {ι : Type*} [Countable ι] {R : ι → Set α}
    (hR : ∀ r, NullMeasurableSet (R r) (σ.liouvilleMeasure 1))
    (hRd : Pairwise (AEDisjoint (σ.liouvilleMeasure 1) on R))
    (hRc : ∀ᵐ z ∂σ.liouvilleMeasure 1, z ∈ ⋃ r, R r) (D : ι → ℕ∞)
    (hD : ∀ r, ∀ᵐ z ∂σ.liouvilleMeasure 1, z ∈ R r → basepointIntersectionNumber z f A = D r) :
    ∫⁻ t in A, ENNReal.ofReal (σ.symPowerDensity f t) =
      ∑' r, (D r : ℝ≥0∞) * σ.liouvilleMeasure 1 (R r) := by
  rw [hσ.setLIntegral_symPowerDensity_eq_lintegral_basepointIntersectionNumber hU hf hA hAU hdiag
      hfin, ← Measure.restrict_eq_self_of_ae_mem hRc, lintegral_iUnion₀ hR hRd]
  refine tsum_congr fun r ↦ ?_
  rw [Measure.restrict_eq_self_of_ae_mem hRc, ← setLIntegral_const]
  exact setLIntegral_congr_fun_ae₀ (hR r) ((hD r).mono fun z hz hzr ↦ by rw [hz hzr])

/-- **The energy bound.** Let `σ` tame the complex structure of `α`, let `f` be holomorphic on the
open set `U`, and let `A ⊆ U` be null-measurable, meeting almost every divisor at only finitely many
parameters. If `n_z(f) ≤ m` on `A` for almost every `z`, then the area of `f` over `A` is at most
`m` times the area of `α`. Unlike the equality
`TauCeti.SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_lintegral_basepointIntersectionNumber`,
this needs no hypothesis on the parameters sent into the diagonal. -/
theorem SmoothTwoForm.Tames.setLIntegral_symPowerDensity_le_mul
    (hσ : σ.Tames (ofComplexManifold ℂ α)) (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U) (hA : NullMeasurableSet A) (hAU : A ⊆ U)
    (hfin : ∀ᵐ z ∂σ.liouvilleMeasure 1, (A ∩ f ⁻¹' Sym.basepointDivisor z).Finite) {m : ℕ∞}
    (hm : ∀ᵐ z ∂σ.liouvilleMeasure 1, basepointIntersectionNumber z f A ≤ m) :
    ∫⁻ t in A, ENNReal.ofReal (σ.symPowerDensity f t) ≤ m * σ.liouvilleMeasure 1 univ := by
  -- The density vanishes on the diagonal, so only the parameters of `A` in the open set `G` of
  -- parameters of `U` sent off the diagonal contribute to the area.
  set G := U ∩ f ⁻¹' nodupSymOpens α n
  have hG : IsOpen G := hf.continuousOn.isOpen_inter_preimage hU (nodupSymOpens α n).isOpen
  have hzero : ∫⁻ t in A \ G, ENNReal.ofReal (σ.symPowerDensity f t) = 0 := by
    refine (setLIntegral_congr_fun_ae₀ (hA.diff hG.measurableSet.nullMeasurableSet)
      (g := fun _ ↦ 0) (ae_of_all _ fun t ht ↦ ?_)).trans lintegral_zero
    rw [σ.symPowerDensity_of_not_nodup fun h ↦ ht.2 ⟨hAU ht.1, mem_nodupSymOpens.2 h⟩,
      ENNReal.ofReal_zero]
  have hdiag : (A ∩ G ∩ {t | ¬ (f t : Multiset α).Nodup}).Countable :=
    countable_empty.mono fun t ht ↦ ht.2 (mem_nodupSymOpens.1 ht.1.2.2)
  rw [← lintegral_inter_add_sdiff _ A hG.measurableSet, hzero, add_zero,
    hσ.setLIntegral_symPowerDensity_eq_lintegral_basepointIntersectionNumber hU hf
      (hA.inter hG.measurableSet.nullMeasurableSet) (inter_subset_left.trans hAU) hdiag
      (hfin.mono fun z hz ↦ hz.subset (inter_subset_inter_left _ inter_subset_left)),
    ← lintegral_const]
  refine lintegral_mono_ae ((hfin.and hm).mono fun z hz ↦ ENat.toENNReal_le.2 (le_trans ?_ hz.2))
  -- Removing the parameters sent into the diagonal can only decrease the intersection number.
  calc basepointIntersectionNumber z f (A ∩ G)
      ≤ basepointIntersectionNumber z f (A ∩ G) + basepointIntersectionNumber z f (A \ G) :=
        le_self_add
    _ = basepointIntersectionNumber z f A := by
      rw [← basepointIntersectionNumber_union disjoint_sdiff_inter.symm
        (hz.1.subset (inter_subset_inter_left _ inter_subset_left))
        (hz.1.subset (inter_subset_inter_left _ sdiff_subset)), inter_union_sdiff]

/-- **The area over a compact set of parameters.** Let `f` be holomorphic on a connected open set
`U` and not contained in the diagonal. Its area over a compact set `K ⊆ U` is the integral over
`α` of its basepoint intersection number on `K`. -/
theorem SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_of_isCompact
    (hσ : σ.Tames (ofComplexManifold ℂ α)) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U)
    (hnd : ∃ t ∈ U, (f t : Multiset α).Nodup) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∫⁻ t in K, ENNReal.ofReal (σ.symPowerDensity f t) =
      ∫⁻ z, (basepointIntersectionNumber z f K : ℝ≥0∞) ∂σ.liouvilleMeasure 1 := by
  have hcont (w : ℂ) (hw : w ∈ U) : ContinuousAt f w :=
    hf.continuousOn.continuousAt (hU.mem_nhds hw)
  have ha (w : ℂ) (hw : w ∈ U) := analyticAt_symChartAt_of_mdifferentiableOn hU hf hw
  refine hσ.setLIntegral_symPowerDensity_eq_lintegral_basepointIntersectionNumber hU hf
    hK.measurableSet.nullMeasurableSet hKU
    ((countable_inter_setOf_not_nodup_of_isPreconnected hUc hcont (fun w hw _ ↦ ha w hw) hnd).mono
      (inter_subset_inter_left _ hKU)) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    ((finite_setOf_infinite_basepointDivisor_intersections hUc hK hKU hcont ha).measure_zero
      (σ.liouvilleMeasure 1))] with z hz using not_infinite.1 hz

section Disk

variable (hU : IsOpen U) (hUc : IsPreconnected U)
  (hUK : IsCompact (closure U)) (hfU : ContinuousOn f (closure U))
  (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U) (hnd : ∃ t ∈ U, (f t : Multiset α).Nodup)
  (hfr : ∀ᵐ z ∂σ.liouvilleMeasure 1, ∀ w ∈ frontier U, f w ∉ Sym.basepointDivisor z)

include hU hUc hUK hfU hf hfr

/-- A holomorphic disk sending its frontier off almost every divisor meets almost every divisor at
finitely many parameters. -/
private theorem ae_finite_of_frontier :
    ∀ᵐ z ∂σ.liouvilleMeasure 1, (U ∩ f ⁻¹' Sym.basepointDivisor z).Finite := by
  filter_upwards [hfr] with z hz
  exact finite_basepointDivisor_intersections_of_frontier z hU hUc hUK hfU
    (fun w hw _ ↦ analyticAt_symChartAt_of_mdifferentiableOn hU hf hw) hz

include hnd in
/-- A holomorphic disk not contained in the diagonal and sending its frontier off almost every
divisor has countably many parameters on the diagonal, and meets almost every divisor at finitely
many parameters. -/
private theorem countable_and_ae_finite_of_frontier :
    (U ∩ {t | ¬ (f t : Multiset α).Nodup}).Countable ∧
      ∀ᵐ z ∂σ.liouvilleMeasure 1, (U ∩ f ⁻¹' Sym.basepointDivisor z).Finite :=
  ⟨countable_inter_setOf_not_nodup_of_isPreconnected hUc
    (fun _ hw ↦ hf.continuousOn.continuousAt (hU.mem_nhds hw))
    (fun _ hw _ ↦ analyticAt_symChartAt_of_mdifferentiableOn hU hf hw) hnd,
    ae_finite_of_frontier hU hUc hUK hfU hf hfr⟩

variable (hσ : σ.Tames (ofComplexManifold ℂ α))
include hσ

include hnd in
/-- **The area of a holomorphic disk.** Let `U` be a bounded connected open set, and let `f` be
continuous on its closure, holomorphic on `U` and not contained in the diagonal. Suppose that `f`
maps the frontier of `U` off the divisor of almost every `z`, as it does when the boundary is sent
to tori of attaching curves. Then the area of `f` is the integral over `α` of `n_z(f)`. -/
theorem SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_of_frontier :
    ∫⁻ t in U, ENNReal.ofReal (σ.symPowerDensity f t) =
      ∫⁻ z, (basepointIntersectionNumber z f U : ℝ≥0∞) ∂σ.liouvilleMeasure 1 :=
  have h := countable_and_ae_finite_of_frontier hU hUc hUK hfU hf hnd hfr
  hσ.setLIntegral_symPowerDensity_eq_lintegral_basepointIntersectionNumber hU hf
    hU.measurableSet.nullMeasurableSet Subset.rfl h.1 h.2

include hnd in
/-- **The area of a holomorphic disk is the area of its domain.** Let `f` be as in
`TauCeti.SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_of_frontier`, and let regions `R r`
cover `α` up to null sets, with null overlaps. If `n_z(f) = D r` for almost every `z` in `R r`, then
the area of `f` is `∑ᵣ D r · σ(R r)`. -/
theorem SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_tsum_mul_of_frontier
    {ι : Type*} [Countable ι] {R : ι → Set α}
    (hR : ∀ r, NullMeasurableSet (R r) (σ.liouvilleMeasure 1))
    (hRd : Pairwise (AEDisjoint (σ.liouvilleMeasure 1) on R))
    (hRc : ∀ᵐ z ∂σ.liouvilleMeasure 1, z ∈ ⋃ r, R r) (D : ι → ℕ∞)
    (hD : ∀ r, ∀ᵐ z ∂σ.liouvilleMeasure 1, z ∈ R r → basepointIntersectionNumber z f U = D r) :
    ∫⁻ t in U, ENNReal.ofReal (σ.symPowerDensity f t) =
      ∑' r, (D r : ℝ≥0∞) * σ.liouvilleMeasure 1 (R r) :=
  have h := countable_and_ae_finite_of_frontier hU hUc hUK hfU hf hnd hfr
  hσ.setLIntegral_symPowerDensity_eq_tsum_mul hU hf hU.measurableSet.nullMeasurableSet Subset.rfl
    h.1 h.2 hR hRd hRc D hD

/-- **The energy bound for a holomorphic disk.** Let `U` and `f` be as in
`TauCeti.SmoothTwoForm.Tames.setLIntegral_symPowerDensity_eq_of_frontier`, except that `f` may be
contained in the diagonal. If `n_z(f) ≤ m` for almost every `z`, then the area of `f` is at most `m`
times the area of `α`. -/
theorem SmoothTwoForm.Tames.setLIntegral_symPowerDensity_le_mul_of_frontier {m : ℕ∞}
    (hm : ∀ᵐ z ∂σ.liouvilleMeasure 1, basepointIntersectionNumber z f U ≤ m) :
    ∫⁻ t in U, ENNReal.ofReal (σ.symPowerDensity f t) ≤ m * σ.liouvilleMeasure 1 univ :=
  hσ.setLIntegral_symPowerDensity_le_mul hU hf hU.measurableSet.nullMeasurableSet Subset.rfl
    (ae_finite_of_frontier hU hUc hUK hfU hf hfr) hm

end Disk

end Global

end TauCeti
