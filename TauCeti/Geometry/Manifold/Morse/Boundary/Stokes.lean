/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.Stable.Unstable.Integral
import TauCeti.Analysis.Calculus.BumpFunction.TruncatedIdentity
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.Calculus.DifferentialForm.LocalDegree
import TauCeti.Analysis.Calculus.DifferentialForm.PullbackLimit
import TauCeti.Geometry.Manifold.DifferentialForm.CylinderCutoff
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPullback
import TauCeti.Geometry.Manifold.DifferentialForm.SmoothPartition
import TauCeti.Geometry.Manifold.Morse.Boundary.Sign
import TauCeti.Geometry.Manifold.Morse.Stable.Breaking
import TauCeti.Geometry.Manifold.Morse.Stable.LocalModel

/-!
# Stokes' theorem for the unstable manifolds of a Morse–Smale pseudo-gradient

Let `f` be a Morse function on a compact manifold `M` and `X` an adapted pseudo-gradient satisfying
the Morse–Smale condition. For a critical point `p` of index `k + 1` and a smooth `k`-form `θ` on
`M`, this file proves

`∫_{W^u(p)} dθ = -∑_{ind q = k} n(p, q) ∫_{W^u(q)} θ`,

where `n(p, q)` is the signed number of trajectories from `p` to `q`, the coefficient of the
integral Morse boundary
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.unstableIntegral_mextDerivₗ`). The manifold need not
be orientable. The sign comes from the convention for `n(p, q)`, which orients trajectories by the
gradient direction, opposite to their direction.

The unstable manifold `W^u(p)` is not closed, and its closure is in general not a manifold with
boundary. The proof does not compactify it.

* **Localization.** The *defect* `Λ θ`, the difference of the two sides, is linear in `θ` and
  invariant under the flow. If it vanishes on the forms supported near a critical point `r`, it
  therefore vanishes on the forms supported near any point of `W^u(r)`. The unstable manifolds cover
  `M`, so by a partition of unity it is enough to show that `Λ` vanishes near every critical point.
  This is done by descending induction on the index of `r`, in the local model
  (`TauCeti.IsAdaptedPseudoGradient.LocalModel`) at `r`.
* **Collapse.** Near `r` the induction hypothesis gives the vanishing of `Λ` off `W^u(r)`. By
  dominated convergence, `Λ θ` then only depends on the restriction of `θ` to the disc `W^u(r)`. If
  `ind r < k` this restriction is zero. If `ind r > k`, no `W^u(q)` with `ind q = k` comes near `r`,
  nor does `W^u(p)` unless `r = p`, when the claim is Stokes' theorem on a vector space.
* **Local degree.** If `ind r = k`, replace `θ` by `ρ(f) (z₋)^* θ₀`, where `θ₀` is the restriction
  to `W^u(r)`, `z₋` are the coordinates of negative weight, and `ρ` is a cutoff which decreases from
  `1` to `0` slightly above the level `f r`. The derivative of this form is supported near the
  points of `W^s(r)` on one level, which `W^u(p)` meets once along each trajectory from `p` to `r`.
  There the integral is a local degree, and the signs are those of the trajectories.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.unstableIntegral_mextDerivₗ`: Stokes' theorem for
  the unstable manifolds.

## References

* F. Laudenbach, *On the Thom–Smale complex*, appendix to J.-M. Bismut and W. Zhang, *An extension
  of a theorem by Cheeger and Müller*, Astérisque **205** (1992), 219–233 (Stokes' theorem on the
  unstable manifolds, by a description of their closures).
* F. R. Harvey and H. B. Lawson, *Finite volume flows and Morse theory*, Ann. of Math. (2) **153**
  (2001), 1–25 (the boundary of the current of an unstable manifold).
-/

noncomputable section

open Filter Function Manifold MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX : IsAdaptedPseudoGradient f X} {k : ℕ}

/-! ### The defect in Stokes' theorem -/

section Integrals

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : M} {φ : MorseChart E f x}
  {o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))}
  {hk : manifoldMorseIndex 𝓘(ℝ, E) f x = k}
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
include hφ

/-- The pullback of `a g^* ζ` along the parametrization `u` of an unstable manifold. -/
private theorem mpullback_unstableParam_localPullback (hf : IsMorse 𝓘(ℝ, E) f)
    (a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), F⟯) (ζ : SmoothForm 𝓘(ℝ, F) F ℝ k)
    (c : {i // φ.weight i < 0} → ℝ) (v : Fin k → {i // φ.weight i < 0} → ℝ) :
    mpullback 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) 𝓘(ℝ, E) (hX.unstableParam φ)
        (SmoothForm.localPullback a g k ζ).val c v =
      a (hX.unstableParam φ c) *
        (ζ.val (g (hX.unstableParam φ c)) : F [⋀^Fin k]→L[ℝ] ℝ).compContinuousLinearMap
          (fderiv ℝ (g ∘ hX.unstableParam φ) c) v := by
  have hu := (hX.isSmoothEmbedding_unstableParam hφ hf).isImmersion.contMDiff
  refine (mpullback_apply _ _ c v).trans ?_
  rw [SmoothForm.localPullback_apply]
  refine congrArg (a (hX.unstableParam φ c) * ·) ((mpullback_apply _ _ c v).symm.trans ?_)
  rw [← mpullback_comp_at (hu.mdifferentiable (by simp) c)
    (g.contMDiff.mdifferentiable (by simp) _), mpullback_eq_flat]
  rfl

/-- The integral of `a g^* ζ` over an unstable manifold, on the parameter space. -/
private theorem unstableIntegral_localPullback (hf : IsMorse 𝓘(ℝ, E) f)
    (a : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), F⟯) (ζ : SmoothForm 𝓘(ℝ, F) F ℝ k)
    (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ)) :
    hX.unstableIntegral o hk (SmoothForm.localPullback a g k ζ).val =
      ((o.reindex ℝ _ (finCongr hk)).signBasis b : ℝ) * ∫ c, a (hX.unstableParam φ c) *
        (ζ.val (g (hX.unstableParam φ c)) : F [⋀^Fin k]→L[ℝ] ℝ).compContinuousLinearMap
          (fderiv ℝ (g ∘ hX.unstableParam φ) c) b ∂b.addHaar := by
  rw [IsAdaptedPseudoGradient.unstableIntegral_eq_signBasis_mul _ b]
  simp only [mpullback_unstableParam_localPullback hφ hf a g ζ _ b]

/-- The pullbacks of the constant forms along `g ∘ u` are integrable. -/
private theorem integrable_fderiv_comp_unstableParam
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = k) (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, F), F⟯)
    (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ)) (α : F [⋀^Fin k]→L[ℝ] ℝ) :
    Integrable (fun c ↦ α fun j ↦ fderiv ℝ (g ∘ hX.unstableParam φ) c (b j)) b.addHaar := by
  have hi := h.integrable_mpullback_unstableParam hφ hf hk
    ((SmoothForm.localPullback 1 g k (SmoothForm.const α)).isSmoothForm.of_le (by simp)) b
  refine hi.congr (.of_forall fun c ↦ ?_)
  dsimp only
  rw [mpullback_unstableParam_localPullback hφ hf]
  refine (one_mul _).trans ?_
  exact SmoothForm.const_apply _ _ _

end Integrals

section Defect

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
  [Fintype {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = k}]
  {p : criticalPoints 𝓘(ℝ, E) f} (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1)

/-- **The defect in Stokes' theorem**, the linear map
`θ ↦ ∫_{W^u(p)} dθ + ∑_{ind q = k} n(p, q) ∫_{W^u(q)} θ` on `k`-forms, for `ind p = k + 1`. -/
private def stokesDefect : SmoothForm 𝓘(ℝ, E) M ℝ k →ₗ[ℝ] ℝ where
  toFun θ := hX.unstableIntegral (𝔬.orientation p) hp (mextDerivₗ 𝓘(ℝ, E) k θ).val +
    ∑ q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = k},
      (hX.signedMorseBoundaryCoeff 𝔬 p q : ℝ) *
        hX.unstableIntegral (𝔬.orientation q) q.property θ.val
  map_add' θ η := by
    have hs (l : ℕ) (θ : SmoothForm 𝓘(ℝ, E) M ℝ l) : IsSmoothForm 𝓘(ℝ, E) 0 θ.val :=
      θ.isSmoothForm.of_le (by simp)
    simp only [map_add, Submodule.coe_add]
    rw [h.unstableIntegral_add (𝔬.coord_mfderiv_chart p) hf (hs _ _) (hs _ _),
      Finset.sum_congr rfl fun q _ ↦ by
        rw [h.unstableIntegral_add (𝔬.coord_mfderiv_chart q) hf (hs _ _) (hs _ _), mul_add],
      Finset.sum_add_distrib]
    ring
  map_smul' r θ := by
    simp only [map_smul, Submodule.coe_smul, IsAdaptedPseudoGradient.unstableIntegral_smul,
      RingHom.id_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- The defining formula of the defect. -/
private theorem stokesDefect_apply (θ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    stokesDefect h hf 𝔬 hp θ =
      hX.unstableIntegral (𝔬.orientation p) hp (mextDerivₗ 𝓘(ℝ, E) k θ).val +
        ∑ q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = k},
          (hX.signedMorseBoundaryCoeff 𝔬 p q : ℝ) *
            hX.unstableIntegral (𝔬.orientation q) q.property θ.val :=
  (rfl)

/-- The defect is invariant under the flow, as the integrals over the unstable manifolds are. -/
private theorem stokesDefect_mpullback_flow (t : ℝ) (θ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    stokesDefect h hf 𝔬 hp (SmoothForm.mpullback (hX.flow t) (hX.contMDiff_flow_apply t) θ) =
      stokesDefect h hf 𝔬 hp θ := by
  simp only [stokesDefect_apply, SmoothForm.mextDerivₗ_mpullback, SmoothForm.coe_mpullback]
  rw [IsAdaptedPseudoGradient.unstableIntegral_mpullback_flow (𝔬.coord_mfderiv_chart p) hf]
  simp only [IsAdaptedPseudoGradient.unstableIntegral_mpullback_flow
    (𝔬.coord_mfderiv_chart _) hf]

/-- The defect vanishes near `y` if it vanishes on the forms supported in a neighbourhood of `y`. -/
private def DefectVanishesAt (y : M) : Prop :=
  ∃ U ∈ 𝓝 y, ∀ θ : SmoothForm 𝓘(ℝ, E) M ℝ k,
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) θ.val ⊆ U → stokesDefect h hf 𝔬 hp θ = 0

variable {h hf 𝔬 hp}

/-- The points near which the defect vanishes form an open set. -/
private theorem DefectVanishesAt.eventually {y : M} (hy : DefectVanishesAt h hf 𝔬 hp y) :
    ∀ᶠ z in 𝓝 y, DefectVanishesAt h hf 𝔬 hp z := by
  obtain ⟨U, hU, hΛ⟩ := hy
  exact (eventually_mem_nhds_iff.2 hU).mono fun z hz ↦ ⟨U, hz, hΛ⟩

/-- The set of points near which the defect vanishes is invariant under the flow. -/
private theorem DefectVanishesAt.flow {y : M} (hy : DefectVanishesAt h hf 𝔬 hp y) (t : ℝ) :
    DefectVanishesAt h hf 𝔬 hp (hX.flow t y) := by
  obtain ⟨U, hU, hΛ⟩ := hy
  have hinv (z : M) : hX.flow (-t) (hX.flow t z) = z := by simp [← Flow.map_add]
  refine ⟨hX.flow (-t) ⁻¹' U, (hX.contMDiff_flow_apply (-t)).continuous.continuousAt
    |>.preimage_mem_nhds (by rwa [hinv]), fun θ hθ ↦ ?_⟩
  rw [← stokesDefect_mpullback_flow h hf 𝔬 hp t]
  refine hΛ _ ?_
  rw [SmoothForm.coe_mpullback]
  refine (RoughForm.tsupport_mpullback_subset_preimage
    (hX.contMDiff_flow_apply t).continuous _).trans fun z hz ↦ ?_
  simpa [hinv] using hθ hz

/-- The defect vanishes on the unstable manifold of a critical point at which it vanishes. -/
private theorem DefectVanishesAt.of_mem_unstableSet {r y : M}
    (hr : DefectVanishesAt h hf 𝔬 hp r) (hy : y ∈ hX.flow.unstableSet r) :
    DefectVanishesAt h hf 𝔬 hp y := by
  obtain ⟨t, ht⟩ := ((Flow.mem_unstableSet.1 hy).eventually hr.eventually).exists
  simpa [← Flow.map_add] using ht.flow (-t)

/-- The defect vanishes on the forms supported where it vanishes. -/
private theorem stokesDefect_eq_zero_of_tsupport_subset {θ : SmoothForm 𝓘(ℝ, E) M ℝ k}
    (hθ : ∀ y ∈ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) θ.val, DefectVanishesAt h hf 𝔬 hp y) :
    stokesDefect h hf 𝔬 hp θ = 0 :=
  SmoothForm.apply_eq_zero_of_forall_exists_mem_nhds _
    (s := {y | DefectVanishesAt h hf 𝔬 hp y}) (fun _ hy ↦ hy) (isClosed_tsupport _).isCompact hθ

omit [Fintype {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = k}] in
/-- **Unstable manifolds near a critical point.** A critical point `r` has a neighbourhood which
meets no unstable manifold of other critical points of index at most that of `r`. -/
private theorem exists_mem_nhds_forall_manifoldMorseIndex_lt (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {r : M} (hr : r ∈ criticalPoints 𝓘(ℝ, E) f) :
    ∃ O ∈ 𝓝 r, ∀ r' ∈ criticalPoints 𝓘(ℝ, E) f, r' ≠ r → ∀ y ∈ O, y ∈ hX.flow.unstableSet r' →
      manifoldMorseIndex 𝓘(ℝ, E) f r < manifoldMorseIndex 𝓘(ℝ, E) f r' := by
  set S : Set M := {r' ∈ criticalPoints 𝓘(ℝ, E) f | r ∉ closure (hX.flow.unstableSet r')}
  have hS : S.Finite := hf.finite_criticalPoints.subset (sep_subset _ _)
  refine ⟨(⋃ r' ∈ S, closure (hX.flow.unstableSet r'))ᶜ,
    (hS.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl.mem_nhds ?_,
    fun r' hr' hne y hy hyr ↦ ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun r' hr' ↦ hr'.2
  · have hrcl : r ∈ closure (hX.flow.unstableSet r') := by
      by_contra hcl
      exact hy (mem_biUnion (x := r') ⟨hr', hcl⟩ (subset_closure hyr))
    exact h.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf hne.symm
      ⟨r, hrcl, hX.mem_unstableSet_self hr⟩

/-- If the defect vanishes near the critical points of index larger than `ind r`, it vanishes near
the points off `W^u(r)` of a small neighbourhood of `r`. -/
private theorem defectVanishesAt_of_notMem_unstableSet {r y : M} {O : Set M}
    (hO : ∀ r' ∈ criticalPoints 𝓘(ℝ, E) f, r' ≠ r → ∀ y ∈ O, y ∈ hX.flow.unstableSet r' →
      manifoldMorseIndex 𝓘(ℝ, E) f r < manifoldMorseIndex 𝓘(ℝ, E) f r')
    (hr : ∀ r' ∈ criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f r < manifoldMorseIndex 𝓘(ℝ, E) f r' →
        DefectVanishesAt h hf 𝔬 hp r')
    (hy : y ∈ O) (hyr : y ∉ hX.flow.unstableSet r) : DefectVanishesAt h hf 𝔬 hp y := by
  obtain ⟨r', hr', hyr'⟩ := hX.exists_mem_unstableSet y
  have hr'c := mem_criticalPoints_iff_mfderiv_eq_zero.2 hr'
  have hne : r' ≠ r := by rintro rfl; exact hyr hyr'
  exact (hr r' hr'c (hO r' hr'c hne y hy hyr')).of_mem_unstableSet hyr'

end Defect

/-! ### Collapsing forms onto the unstable disc -/

section Collapse

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- A form on `E` vanishing outside a ball is bounded. -/
private theorem exists_forall_norm_le (ζ : SmoothForm 𝓘(ℝ, E) E ℝ k) {ρ : ℝ}
    (hζ : ∀ z, ρ < ‖z‖ → ζ.val z = 0) :
    ∃ D : ℝ, ∀ z, ‖(show E [⋀^Fin k]→L[ℝ] ℝ from ζ.val z)‖ ≤ D := by
  have hc : ContDiff ℝ (E := E) (F := E [⋀^Fin k]→L[ℝ] ℝ) ∞ ζ.val :=
    isSmoothForm_modelSpace_iff.1 ζ.isSmoothForm
  exact (HasCompactSupport.intro (isCompact_closedBall (0 : E) ρ) fun z hz ↦
    hζ z (by simpa using hz)).exists_bound_of_continuous hc.continuous

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- The exterior derivative of a form vanishes at the points near which the form vanishes. -/
private theorem mextDerivₗ_eq_zero_of_eventually {ζ : SmoothForm 𝓘(ℝ, E) M ℝ k} {z : M}
    (h : ∀ᶠ w in 𝓝 z, ζ.val w = 0) : (mextDerivₗ 𝓘(ℝ, E) k ζ).val z = 0 := by
  rw [mextDerivₗ_apply, mextDeriv_congr_of_eventuallyEq (η := 0) h]
  simp

variable {r : M} {φ : MorseChart E f r} {O : Set M} (m : hX.LocalModel φ O)

/-- For a form `ξ` on `E` vanishing on the shell `2 R ≤ ‖z‖ < 3 R`, near every point the cutoff is
constant with value `0` or `1`, or `ξ` vanishes. -/
private theorem IsAdaptedPseudoGradient.LocalModel.eventually_or (ξ : SmoothForm 𝓘(ℝ, E) E ℝ k)
    (hξ : ∀ z, 2 * m.R ≤ ‖z‖ → ‖z‖ < 3 * m.R → ∀ᶠ w in 𝓝 z, ξ.val w = 0) (y : M) :
    m.cutoff =ᶠ[𝓝 y] 0 ∨ m.cutoff =ᶠ[𝓝 y] 1 ∨ ∀ᶠ z in 𝓝 (m.coordMap y), ξ.val z = 0 := by
  have hR := m.R_pos
  by_cases hy : y ∈ tsupport m.cutoff
  · obtain ⟨hys, hyR⟩ := m.of_mem_tsupport_cutoff y hy
    by_cases hy2 : ‖φ.toChart y‖ < 2 * m.R
    · exact .inr <| .inl <| ((φ.isOpen_chartBall _).eventually_mem ⟨hys, hy2⟩).mono fun z hz ↦
        m.cutoff_eq_one z hz.1 hz.2
    · refine .inr <| .inr ?_
      rw [m.coordMap_eq y hys (by linarith)]
      exact hξ _ (not_lt.1 hy2) hyR
  · exact .inl (notMem_tsupport_iff_eventuallyEq.1 hy)

section Integral

variable {x : M} {φx : MorseChart E f x}
  {o : Orientation ℝ ({i // φx.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))}
  {hk : manifoldMorseIndex 𝓘(ℝ, E) f x = k}

/-- Let the maps `ψ n` collapse smaller and smaller neighbourhoods of the unstable disc at `r`. The
integrals of the localized pullbacks of `(ψ n)^* η` over every unstable manifold tend to that of
`η`: `W^u(r)` is not moved, and every point of another unstable manifold is eventually not moved. -/
private theorem IsAdaptedPseudoGradient.LocalModel.tendsto_unstableIntegral
    (hφx : ∀ y ∈ φx.toChart.source, φx.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φx.toChart y (X y)) =
      fun i ↦ -(φx.weight i * φx.coord (φx.toChart y) i))
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {ψ : ℕ → E → E} {B : ℝ}
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hB : ∀ n z, ‖fderiv ℝ (ψ n) z‖ ≤ B)
    (hψ0 : ∀ n z, φ.positivePart z = 0 → ψ n z = z)
    (hψ1 : ∀ z, φ.positivePart z ≠ 0 → ∀ᶠ n in atTop, ψ n =ᶠ[𝓝 z] id)
    (η : SmoothForm 𝓘(ℝ, E) E ℝ k) {ρ : ℝ} (hη : ∀ z, ρ < ‖z‖ → η.val z = 0) :
    Tendsto (fun n ↦ hX.unstableIntegral o hk
      (SmoothForm.localPullback m.cutoff m.coordMap k
        (SmoothForm.mpullback (ψ n) (hψ n).contMDiff η)).val) atTop
        (𝓝 (hX.unstableIntegral o hk (SmoothForm.localPullback m.cutoff m.coordMap k η).val)) := by
  have hR := m.R_pos
  let b := finBasisOfFinrankEq ℝ ({i // φx.weight i < 0} → ℝ)
    (φx.finrank_negativeWeight_fun.trans hk)
  have hu := (hX.isSmoothEmbedding_unstableParam hφx hf).isImmersion.contMDiff
  have hv : ContDiff ℝ 1 (m.coordMap ∘ hX.unstableParam φx) :=
    ((m.coordMap.contMDiff.comp hu).contDiff).of_le (by simp)
  obtain ⟨D, hD⟩ := exists_forall_norm_le η hη
  have hηc : Continuous (show E → E [⋀^Fin k]→L[ℝ] ℝ from η.val) :=
    (isSmoothForm_modelSpace_iff.1 η.isSmoothForm).continuous
  simp only [SmoothForm.localPullback_mpullback]
  rw [unstableIntegral_localPullback hφx hf _ _ _ b]
  simp only [unstableIntegral_localPullback hφx hf _ _ _ b]
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_mul_compContinuousLinearMap_fderiv (v := m.coordMap ∘ hX.unstableParam φx)
    (a := m.cutoff ∘ hX.unstableParam φx) (θ := η.val) (A := 1) (D := D) (B := B) hv b
    (integrable_fderiv_comp_unstableParam hφx h hf hk m.coordMap b)
    (m.cutoff.contMDiff.continuous.comp hu.continuous) (fun c ↦ m.abs_cutoff_le _) hηc hD
    (fun n ↦ (hψ n).of_le (by simp)) hB fun c hc ↦ ?_
  obtain ⟨hys, hyR⟩ := m.of_mem_tsupport_cutoff _ (subset_tsupport _ hc)
  have hgy := m.coordMap_eq _ hys (by linarith)
  have hyx := hX.unstableParam_mem_unstableSet hφx hf c
  by_cases hQ : φ.positivePart (φ.toChart (hX.unstableParam φx c)) = 0
  · -- the point is on `W^u(r)`, so `x = r`
    have hyr := (m.mem_unstableSet_iff _ hys (by linarith)).2 hQ
    obtain rfl : x = r := by
      by_contra hne
      exact disjoint_left.1 (Flow.disjoint_unstableSet hne) hyx hyr
    have hev := (hu.continuous.tendsto c).eventually
      ((φ.isOpen_chartBall (4 * m.R)).eventually_mem ⟨hys, by linarith⟩)
    refine .of_forall fun n ↦ hev.mono fun c' hc' ↦ ?_
    simp only [comp_apply, m.coordMap_eq _ hc'.1 hc'.2]
    exact hψ0 n _ ((m.mem_unstableSet_iff _ hc'.1 hc'.2).1
      (hX.unstableParam_mem_unstableSet hφx hf c'))
  · refine (hψ1 _ hQ).mono fun n hn ↦ ?_
    have hvc : Tendsto (m.coordMap ∘ hX.unstableParam φx) (𝓝 c)
        (𝓝 (φ.toChart (hX.unstableParam φx c))) := by
      rw [← hgy]; exact hv.continuous.tendsto c
    exact hvc.eventually hn

end Integral

section Defect

variable {h : hX.IsMorseSmale} {hf : IsMorse 𝓘(ℝ, E) f} {𝔬 : MorseOrientation f X}
  [Fintype {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = k}]
  {p : criticalPoints 𝓘(ℝ, E) f} {hp : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1}

/-- **The defect only depends on the germ along the unstable disc**, if it vanishes near the points
of `O` off `W^u(r)`. -/
private theorem IsAdaptedPseudoGradient.LocalModel.stokesDefect_congr
    (hO : ∀ y ∈ O, y ∉ hX.flow.unstableSet r → DefectVanishesAt h hf 𝔬 hp y)
    {ζ ζ' : SmoothForm 𝓘(ℝ, E) E ℝ k}
    (hζ : ∀ z, φ.positivePart z = 0 → ‖z‖ < 3 * m.R → ∀ᶠ w in 𝓝 z, ζ.val w = ζ'.val w) :
    stokesDefect h hf 𝔬 hp (SmoothForm.localPullback m.cutoff m.coordMap k ζ) =
      stokesDefect h hf 𝔬 hp (SmoothForm.localPullback m.cutoff m.coordMap k ζ') := by
  have hR := m.R_pos
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine stokesDefect_eq_zero_of_tsupport_subset fun y hy ↦ ?_
  obtain ⟨hys, hyR⟩ := m.of_mem_tsupport_cutoff y (SmoothForm.tsupport_localPullback_subset _ hy)
  refine hO y (m.mem_O y hys (by linarith)) fun hyr ↦ ?_
  have hev := hζ _ ((m.mem_unstableSet_iff y hys (by linarith)).1 hyr) hyR
  rw [← m.coordMap_eq y hys (by linarith)] at hev
  refine (notMem_tsupport_iff_eventuallyEq (α := M) (β := E [⋀^Fin k]→L[ℝ] ℝ)).2 ?_ hy
  refine ((m.coordMap.contMDiff.continuous.tendsto y).eventually hev).mono fun z hz ↦ ?_
  rw [SmoothForm.localPullback_apply, mpullback_apply_eq_zero (by simp [hz])]
  simp only [smul_zero]
  rfl

/-- **The defect only depends on the restriction to the unstable disc**, if it vanishes near the
points of `O` off `W^u(r)`: a form can be replaced by its pullback along the projection onto the
disc. -/
private theorem IsAdaptedPseudoGradient.LocalModel.stokesDefect_mpullback_sub_positivePart
    (hO : ∀ y ∈ O, y ∉ hX.flow.unstableSet r → DefectVanishesAt h hf 𝔬 hp y)
    (ζ : SmoothForm 𝓘(ℝ, E) E ℝ k) (hζ : ∀ z, m.R < ‖z‖ → ζ.val z = 0) :
    stokesDefect h hf 𝔬 hp (SmoothForm.localPullback m.cutoff m.coordMap k ζ) =
      stokesDefect h hf 𝔬 hp (SmoothForm.localPullback m.cutoff m.coordMap k
        (SmoothForm.mpullback _ φ.contDiff_sub_positivePart.contMDiff ζ)) := by
  have hR := m.R_pos
  obtain ⟨ψ, B, D, hψ, hB, hdist, h0, h1⟩ :=
    exists_seq_contDiff_eventuallyEq_sub φ.positivePart
  have hψ0 (n z) (hz : φ.positivePart z = 0) : ψ n z = z := by
    simpa [hz] using (h0 n z hz).self_of_nhds
  have hout (z : E) (hz : m.R < ‖z‖) : ∀ᶠ w in 𝓝 z, ζ.val w = 0 :=
    ((continuous_norm.tendsto z).eventually (lt_mem_nhds hz)).mono hζ
  have hdζ (z : E) (hz : m.R < ‖z‖) : (mextDerivₗ 𝓘(ℝ, E) k ζ).val z = 0 :=
    mextDerivₗ_eq_zero_of_eventually (hout z hz)
  -- For large `n` the localization commutes with the exterior derivative.
  have hd : ∀ᶠ n in atTop, mextDerivₗ 𝓘(ℝ, E) k (SmoothForm.localPullback m.cutoff m.coordMap k
      (SmoothForm.mpullback (ψ n)
        (hψ n).contMDiff ζ)) = SmoothForm.localPullback m.cutoff m.coordMap (k + 1)
        (SmoothForm.mpullback (ψ n) (hψ n).contMDiff (mextDerivₗ 𝓘(ℝ, E) k ζ)) := by
    have hlim : Tendsto (fun n : ℕ ↦ D / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    filter_upwards [hlim.eventually (gt_mem_nhds hR)] with n hn
    rw [SmoothForm.mextDerivₗ_localPullback, SmoothForm.mextDerivₗ_mpullback]
    refine m.eventually_or _ fun z hz _ ↦ ?_
    have hz' : m.R < ‖ψ n z‖ := by
      have := norm_sub_norm_le z (ψ n z)
      rw [norm_sub_rev] at this
      linarith [hdist n z]
    refine (((hψ n).continuous.tendsto z).eventually (hout _ hz')).mono fun w hw ↦ ?_
    rw [SmoothForm.coe_mpullback, mpullback_apply_eq_zero hw]
  have hd0 : mextDerivₗ 𝓘(ℝ, E) k (SmoothForm.localPullback m.cutoff m.coordMap k ζ) =
      SmoothForm.localPullback m.cutoff m.coordMap (k + 1) (mextDerivₗ 𝓘(ℝ, E) k ζ) :=
    SmoothForm.mextDerivₗ_localPullback (m.eventually_or ζ fun z hz _ ↦ hout z (by linarith))
  have hlim : Tendsto (fun n ↦ stokesDefect h hf 𝔬 hp
    (SmoothForm.localPullback m.cutoff m.coordMap k
      (SmoothForm.mpullback (ψ n) (hψ n).contMDiff ζ))) atTop
        (𝓝 (stokesDefect h hf 𝔬 hp (SmoothForm.localPullback m.cutoff m.coordMap k ζ))) := by
    simp only [stokesDefect_apply]
    refine Tendsto.add ?_ (tendsto_finsetSum _ fun q _ ↦ Tendsto.const_mul _ ?_)
    · rw [hd0]
      refine (m.tendsto_unstableIntegral (𝔬.coord_mfderiv_chart p) h hf hψ hB hψ0 h1 _
        hdζ).congr' (hd.mono fun n hn ↦
          (congrArg (fun θ ↦ hX.unstableIntegral (𝔬.orientation p) hp θ.val) hn).symm)
    · exact m.tendsto_unstableIntegral (𝔬.coord_mfderiv_chart q) h hf hψ hB hψ0 h1 _ hζ
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ ?_)
  refine (m.stokesDefect_congr hO fun z hz _ ↦ ?_).symm
  refine (h0 n z hz).eventuallyEq_nhds.mono fun w hw ↦ ?_
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  exact hw.mpullback_eq _

end Defect

end Collapse

/-! ### The level just above the critical point -/

section Level

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The cylinder basis of a basis `b` is positively oriented for the orientation of `ℝ × V` against
which trajectories are counted, when `V` is oriented by `b`. -/
private theorem trajectoryTargetOrientation_reindex {p r : M} {φ : MorseChart E f r} {k : ℕ}
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = k) (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1)
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ)) :
    (φ.trajectoryTargetOrientation (b.reindex (finCongr hr.symm)).orientation hpr).reindex ℝ _
        (finCongr hp) = b.cylinder.orientation := by
  subst hr
  rw [φ.trajectoryTargetOrientation_def, Orientation.prod_basis_orientation,
    ← Orientation.reindex_trans, ← Basis.orientation_reindex, Basis.cylinder_def]
  congr 1
  refine Basis.eq_of_apply_eq fun i ↦ ?_
  simp only [finCongr_refl, Basis.reindex_refl, Basis.reindex_apply]
  rfl

variable {r : M} {φ : MorseChart E f r} {O : Set M} (m : hX.LocalModel φ O)

section Unstable

variable {p : M} {φp : MorseChart E f p}
  (hφp : ∀ y ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
    fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
include hφp

/-- **Properness over a level near the critical point.** The points of `W^u(p)` in the chart with
height near `s₀` and small coordinates of negative weight are close to the points of
`W^u(p) ∩ W^s(r)` on the level `s₀`. A limit of such points lies on a trajectory which ends at `r`
and starts at a critical point `a ≠ r` in the closure of `W^u(p)`; so `ind r < ind a ≤ ind r + 1`,
and `a = p`. -/
private theorem IsAdaptedPseudoGradient.LocalModel.exists_mem_nhds_inter_preimage_subset
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1) {s₀ : ℝ}
    (hs₀ : f r < s₀) {U : Set ({i // φp.weight i < 0} → ℝ)} (hU : IsOpen U)
    (hsub : ∀ c, hX.unstableParam φp c ∈ hX.flow.stableSet r → f (hX.unstableParam φp c) = s₀ →
      c ∈ U) :
    ∃ N ∈ 𝓝 ((s₀, 0) : ℝ × ({i // φ.weight i < 0} → ℝ)),
      {c | hX.unstableParam φp c ∈ φ.toChart.source ∧
        ‖φ.toChart (hX.unstableParam φp c)‖ < 2 * m.R} ∩
        (φ.heightCoord ∘ m.coordMap ∘ hX.unstableParam φp) ⁻¹' N ⊆ U := by
  have hR := m.R_pos
  have hu := hX.isSmoothEmbedding_unstableParam hφp hf
  obtain ⟨U', hU', rfl⟩ := hu.isEmbedding.isInducing.isOpen_iff.1 hU
  have hK := m.isCompact_closedChartBall (ρ := 2 * m.R) (by linarith)
  set C := {y | y ∈ φ.toChart.source ∧ ‖φ.toChart y‖ ≤ 2 * m.R} ∩
    (closure (hX.flow.unstableSet p) \ U') with hCdef
  have hC : IsCompact C := hK.inter_right (isClosed_closure.sdiff hU')
  have hcont : Continuous (φ.heightCoord ∘ m.coordMap) :=
    φ.contDiff_heightCoord.continuous.comp m.coordMap.contMDiff.continuous
  refine ⟨((φ.heightCoord ∘ m.coordMap) '' C)ᶜ,
    (hC.image hcont).isClosed.isOpen_compl.mem_nhds ?_, fun c hc ↦ ?_⟩
  · rintro ⟨y, ⟨⟨hys, hyR⟩, hycl, hyU⟩, hy⟩
    rw [comp_apply, m.heightCoord_coordMap hys (by linarith), Prod.mk.injEq] at hy
    have hyst := (m.mem_stableSet_iff y hys (by linarith)).2 hy.2
    obtain ⟨a, -, hya⟩ := hX.exists_mem_unstableSet y
    have har : a ≠ r := by
      rintro rfl
      rw [hX.eq_of_mem_unstableSet_inter_stableSet ⟨hya, hyst⟩] at hy
      exact hs₀.ne hy.1
    have h₁ := h.manifoldMorseIndex_lt hf har ⟨y, hya, hyst⟩
    obtain rfl : a = p := by
      by_contra hap
      have := h.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf hap
        ⟨y, hycl, hya⟩
      omega
    obtain ⟨c, rfl⟩ := (hX.range_unstableParam hφp hf).symm ▸ hya
    exact hyU (hsub c hyst hy.1)
  · by_contra hcU
    exact hc.2 ⟨_, ⟨⟨hc.1.1, hc.1.2.le⟩,
      subset_closure (hX.unstableParam_mem_unstableSet hφp hf c), hcU⟩, rfl⟩

/-- At a point of a trajectory from `p` to `r` in the chart, the derivative along `W^u(p)` of the
height and the coordinates of negative weight is the comparison map whose sign counts the
trajectory. -/
private theorem IsAdaptedPseudoGradient.LocalModel.fderiv_heightCoord_comp (hf : IsMorse 𝓘(ℝ, E) f)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {c : {i // φp.weight i < 0} → ℝ} (hc : hX.unstableParam φp c ∈ φ.toChart.source)
    (hcR : ‖φ.toChart (hX.unstableParam φp c)‖ < 4 * m.R)
    (hcs : hX.unstableParam φp c ∈ hX.flow.stableSet r) :
    fderiv ℝ (φ.heightCoord ∘ m.coordMap ∘ hX.unstableParam φp) c =
      hX.trajectoryComparison φp φ (hX.unstableParam φp c) := by
  have hu := (hX.isSmoothEmbedding_unstableParam hφp hf).isImmersion.contMDiff
  have heq : φ.heightCoord ∘ m.coordMap ∘ hX.unstableParam φp =ᶠ[𝓝 c] fun c' ↦
      (f (hX.unstableParam φp c'), φ.negativeCoord (φ.toChart (hX.unstableParam φp c'))) :=
    ((hu.continuous.tendsto c).eventually ((φ.isOpen_chartBall _).eventually_mem ⟨hc, hcR⟩)).mono
      fun c' hc' ↦ m.heightCoord_coordMap hc'.1 hc'.2
  have hu' := (hu.mdifferentiable (by simp) c).hasMFDerivAt
  rw [hX.mfderiv_unstableParam hφp] at hu'
  have hchart : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (hX.unstableParam φp c) :=
    ((contMDiffOn_of_mem_maximalAtlas φ.mem_maximalAtlas).contMDiffAt
      (φ.toChart.open_source.mem_nhds hc)).mdifferentiableAt (by simp)
  have h₁ : HasFDerivAt (f ∘ hX.unstableParam φp) ((mvfderiv 𝓘(ℝ, E) f (hX.unstableParam φp c)).comp
      (hX.unstableFrame φp (hX.unstableParam φp c))) c := by
    have h := (hX.mdifferentiable (hX.unstableParam φp c)).hasMFDerivAt.comp c hu'
    exact hasMFDerivAt_iff_hasFDerivAt.1 h
  have h₂ : HasFDerivAt (φ.negativeCoord ∘ φ.toChart ∘ hX.unstableParam φp)
      ((hX.stableNormal φ (hX.unstableParam φp c)).comp
        (hX.unstableFrame φp (hX.unstableParam φp c))) c := by
    have h := hchart.hasMFDerivAt.comp c hu'
    have h' := φ.negativeCoord.toContinuousLinearMap.hasFDerivAt.comp c
      (hasMFDerivAt_iff_hasFDerivAt.1 h)
    refine h'.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    exact (IsAdaptedPseudoGradient.stableNormal_apply_of_zero_mem hφ
      (m.zero_mem_linearForwardTimes _ hc hcR hcs) _).symm
  rw [heq.fderiv_eq]
  refine (h₁.prodMk h₂).fderiv.trans (ContinuousLinearMap.ext fun v ↦ ?_)
  exact (IsAdaptedPseudoGradient.trajectoryComparison_apply ..).symm

/-- **Counting on a level near the critical point.** The signs of the derivatives of the height and
the coordinates of negative weight at the points of `W^u(p) ∩ W^s(r)` on the level `s₀`, slightly
above `f r`, add up to the signed number of trajectories, which is defined on the middle level: the
signs are constant along trajectories. -/
private theorem IsAdaptedPseudoGradient.LocalModel.sum_linearMapSign_eq (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    {s₀ : ℝ} (hs₀ : f r < s₀) (hs₀p : f p ≤ f r ∨ s₀ < f p)
    (hball : ∀ y ∈ hX.flow.stableSet r, f y = s₀ →
      y ∈ φ.toChart.source ∧ ‖φ.toChart y‖ < 2 * m.R)
    {s : Finset ({i // φp.weight i < 0} → ℝ)}
    (hs : ∀ c, c ∈ s ↔ hX.unstableParam φp c ∈ hX.flow.stableSet r ∧
      f (hX.unstableParam φp c) = s₀) :
    ∑ c ∈ s, op.linearMapSign (φ.trajectoryTargetOrientation o hpr)
        (fderiv ℝ (φ.heightCoord ∘ m.coordMap ∘ hX.unstableParam φp) c).toLinearMap =
      hX.signedTrajectoryCount φp φ op o hpr := by
  have hR := m.R_pos
  have hu := hX.isSmoothEmbedding_unstableParam hφp hf
  have hsign (c) (hc : c ∈ s) : op.linearMapSign (φ.trajectoryTargetOrientation o hpr)
      (fderiv ℝ (φ.heightCoord ∘ m.coordMap ∘ hX.unstableParam φp) c).toLinearMap =
      hX.trajectorySign φp φ op o hpr (hX.unstableParam φp c) := by
    obtain ⟨hcs, hfc⟩ := (hs c).1 hc
    obtain ⟨hy, hyR⟩ := hball _ hcs hfc
    rw [m.fderiv_heightCoord_comp hφp hf hφ hy (by linarith) hcs,
      IsAdaptedPseudoGradient.trajectorySign_def]
  rw [Finset.sum_congr rfl hsign, IsAdaptedPseudoGradient.signedTrajectoryCount_def,
    ← finsum_mem_coe_finset]
  have hbij : BijOn (hX.unstableParam φp) s
      ((hX.flow.unstableSet p ∩ hX.flow.stableSet r) ∩ {z | f z = s₀}) := by
    refine ⟨fun c hc ↦ ?_, hu.isEmbedding.injective.injOn, ?_⟩
    · exact ⟨⟨hX.unstableParam_mem_unstableSet hφp hf c, ((hs c).1 hc).1⟩, ((hs c).1 hc).2⟩
    · rintro y ⟨⟨hyp, hyr⟩, hy⟩
      obtain ⟨c, rfl⟩ := (hX.range_unstableParam hφp hf).symm ▸ hyp
      exact ⟨c, (hs c).2 ⟨hyr, hy⟩, rfl⟩
  refine (finsum_mem_eq_of_bijOn (g := hX.trajectorySign φp φ op o hpr) _ hbij
    fun c _ ↦ rfl).trans ?_
  have hmid : hX.morseTrajectorySlice p r = (hX.flow.unstableSet p ∩ hX.flow.stableSet r) ∩
      {z | f z = (f p + f r) / 2} := by
    ext z; simp [IsAdaptedPseudoGradient.mem_morseTrajectorySlice, and_assoc]
  rw [hmid]
  rcases hs₀p with hle | hlt
  · have hempty : hX.flow.unstableSet p ∩ hX.flow.stableSet r = ∅ :=
      eq_empty_iff_forall_notMem.2 fun y hy ↦ by
        have := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (by rintro rfl; omega) hy
        exact (this.1.trans this.2).not_ge hle
    rw [hempty, empty_inter, empty_inter]
  · refine (finsum_mem_eq_of_bijOn _ (hX.bijOn_levelPoint_midpoint hs₀ hlt) fun y hy ↦ ?_).symm
    rw [hX.levelPoint_def, IsAdaptedPseudoGradient.trajectorySign_flow hφp hφ h hf hy.1]

end Unstable

end Level

/-! ### Integrals of localized pullbacks -/

section Flat

variable {F G V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The flat pullback of a form at a point only depends on the germ of the map. -/
private theorem compContinuousLinearMap_fderiv_congr (ζ : F → F [⋀^Fin k]→L[ℝ] ℝ) {g g' : V → F}
    {c : V} (h : g =ᶠ[𝓝 c] g') :
    (ζ (g c)).compContinuousLinearMap (fderiv ℝ g c) =
      (ζ (g' c)).compContinuousLinearMap (fderiv ℝ g' c) := by
  rw [h.fderiv_eq, h.self_of_nhds]

/-- The chain rule for flat pullbacks of forms. -/
private theorem compContinuousLinearMap_fderiv_comp (ζ : G → G [⋀^Fin k]→L[ℝ] ℝ) {ψ : F → G}
    {g : V → F} {c : V} (hψ : DifferentiableAt ℝ ψ (g c)) (hg : DifferentiableAt ℝ g c) :
    ((ζ (ψ (g c))).compContinuousLinearMap (fderiv ℝ ψ (g c))).compContinuousLinearMap
        (fderiv ℝ g c) = (ζ ((ψ ∘ g) c)).compContinuousLinearMap (fderiv ℝ (ψ ∘ g) c) := by
  rw [fderiv_comp c hψ hg]
  rfl

/-- The flat pullback of a form vanishes at the points over which the form vanishes. -/
private theorem compContinuousLinearMap_apply_eq_zero (ζ : F → F [⋀^Fin k]→L[ℝ] ℝ) {x : F}
    (h : ζ x = 0) (L : V →L[ℝ] F) (b : Fin k → V) : (ζ x).compContinuousLinearMap L b = 0 := by
  rw [h]
  rfl

end Flat

section Localized

variable {r : M} {φ : MorseChart E f r} {O : Set M} (m : hX.LocalModel φ O)

/-- **Integrating a localized pullback over the unstable disc.** The integral over `W^u(r)` of
`a g^* ζ`, for `ζ` vanishing on the unstable disc off the ball of radius `2 R`, is the integral of
the restriction of `ζ` to the disc. -/
private theorem IsAdaptedPseudoGradient.LocalModel.unstableIntegral_self (hf : IsMorse 𝓘(ℝ, E) f)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {hr : manifoldMorseIndex 𝓘(ℝ, E) f r = k}
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (ζ : SmoothForm 𝓘(ℝ, E) E ℝ k)
    (hζ : ∀ c, 2 * m.R ≤ ‖φ.negativeExtend c‖ → ζ.val (φ.negativeExtend c) = 0)
    (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ)) :
    hX.unstableIntegral o hr (SmoothForm.localPullback m.cutoff m.coordMap k ζ).val =
      ((o.reindex ℝ _ (finCongr hr)).signBasis b : ℝ) *
        ∫ c, (SmoothForm.mpullback _ φ.contMDiff_negativeExtend ζ).val c b ∂b.addHaar := by
  have hR := m.R_pos
  have hu := hX.isSmoothEmbedding_unstableParam hφ hf
  have hext : Continuous φ.negativeExtend := φ.contMDiff_negativeExtend.continuous
  rw [unstableIntegral_localPullback hφ hf]
  congr 1
  refine integral_congr_ae (.of_forall fun c ↦ ?_)
  dsimp only
  rw [SmoothForm.coe_mpullback, mpullback_eq_flat]
  by_cases hc : ‖φ.negativeExtend c‖ < 4 * m.R
  · have hgu : m.coordMap ∘ hX.unstableParam φ =ᶠ[𝓝 c] φ.negativeExtend := by
      filter_upwards [hext.norm.continuousAt.eventually_lt continuousAt_const hc] with c' hc'
      have ht := m.mem_target _ hc'
      rw [comp_apply, m.unstableParam_eq c' hc', m.coordMap_eq _ (φ.toChart.map_target ht) (by
        rwa [φ.toChart.right_inv ht]), φ.toChart.right_inv ht]
    have hgc : m.coordMap (hX.unstableParam φ c) = φ.negativeExtend c := hgu.self_of_nhds
    by_cases hc2 : ‖φ.negativeExtend c‖ < 2 * m.R
    · have ht := m.mem_target _ hc
      rw [m.cutoff_eq_one (hX.unstableParam φ c) (by
        rw [m.unstableParam_eq c hc]; exact φ.toChart.map_target ht) (by
        rwa [m.unstableParam_eq c hc, φ.toChart.right_inv ht]), one_mul]
      exact congrArg (· b) (compContinuousLinearMap_fderiv_congr ζ.val hgu)
    · have h0 := hζ c (not_lt.1 hc2)
      refine (mul_eq_zero_of_right _ ?_).trans
        (compContinuousLinearMap_apply_eq_zero ζ.val h0 _ b).symm
      exact compContinuousLinearMap_apply_eq_zero ζ.val (hgc ▸ h0) _ b
  · refine Eq.trans ?_ (compContinuousLinearMap_apply_eq_zero ζ.val (hζ c (by linarith)) _ b).symm
    refine mul_eq_zero_of_left (not_not.1 fun ha ↦ hc ?_) _
    obtain ⟨hys, hyR⟩ := m.of_mem_tsupport_cutoff _ (subset_tsupport _ ha)
    have h := (m.mem_unstableSet_iff _ hys (by linarith)).1
      (hX.unstableParam_mem_unstableSet hφ hf c)
    rw [φ.positivePart_apply, sub_eq_zero] at h
    have hR' := hyR
    rw [h] at hR'
    have heq : hX.unstableParam φ (φ.negativeCoord (φ.toChart (hX.unstableParam φ c))) =
        hX.unstableParam φ c := by
      rw [m.unstableParam_eq _ (by linarith), ← h, φ.toChart.left_inv hys]
    rw [hu.isEmbedding.injective heq] at hR'
    linarith

/-- **The derivative of a localized pullback along the height.** Let `η` be a form on `ℝ × V` whose
pullback `h^* η` along the height and the coordinates of negative weight vanishes on the shell
`2 R ≤ ‖z‖ < 3 R`. The integral of `d (a g^* h^* η)` over `W^u(p)` is the integral of the pullback
of `dη` over the part of `W^u(p)` in the ball of radius `2 R` of the chart. -/
private theorem IsAdaptedPseudoGradient.LocalModel.unstableIntegral_mextDerivₗ_mpullback_heightCoord
    {p : M} {φp : MorseChart E f p}
    (hφp : ∀ y ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hf : IsMorse 𝓘(ℝ, E) f) {hp : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1}
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (η : SmoothForm 𝓘(ℝ, ℝ × ({i // φ.weight i < 0} → ℝ)) (ℝ × ({i // φ.weight i < 0} → ℝ)) ℝ k)
    (hη : ∀ z, 2 * m.R ≤ ‖z‖ → ‖z‖ < 3 * m.R → ∀ᶠ w in 𝓝 z, η.val (φ.heightCoord w) = 0)
    (b : Basis (Fin (k + 1)) ℝ ({i // φp.weight i < 0} → ℝ)) :
    hX.unstableIntegral op hp (mextDerivₗ 𝓘(ℝ, E) k (SmoothForm.localPullback m.cutoff m.coordMap k
        (SmoothForm.mpullback _ φ.contDiff_heightCoord.contMDiff η))).val =
      ((op.reindex ℝ _ (finCongr hp)).signBasis b : ℝ) *
        ∫ c in {c | hX.unstableParam φp c ∈ φ.toChart.source ∧
          ‖φ.toChart (hX.unstableParam φp c)‖ < 2 * m.R},
          ((mextDerivₗ 𝓘(ℝ, ℝ × ({i // φ.weight i < 0} → ℝ)) k η).val
            ((φ.heightCoord ∘ m.coordMap ∘ hX.unstableParam φp) c) :
              (ℝ × ({i // φ.weight i < 0} → ℝ)) [⋀^Fin (k + 1)]→L[ℝ] ℝ).compContinuousLinearMap
                (fderiv ℝ (φ.heightCoord ∘ m.coordMap ∘ hX.unstableParam φp) c) b ∂b.addHaar := by
  have hR := m.R_pos
  have hu := (hX.isSmoothEmbedding_unstableParam hφp hf).isImmersion.contMDiff
  have hgu : ContDiff ℝ ∞ (m.coordMap ∘ hX.unstableParam φp) :=
    (m.coordMap.contMDiff.comp hu).contDiff
  have hζ (z : E) (h₂ : 2 * m.R ≤ ‖z‖) (h₃ : ‖z‖ < 3 * m.R) : ∀ᶠ w in 𝓝 z,
      (SmoothForm.mpullback _ φ.contDiff_heightCoord.contMDiff η).val w = 0 :=
    (hη z h₂ h₃).mono fun w hw ↦ by rw [SmoothForm.coe_mpullback, mpullback_apply_eq_zero hw]
  have hA : MeasurableSet {c | hX.unstableParam φp c ∈ φ.toChart.source ∧
      ‖φ.toChart (hX.unstableParam φp c)‖ < 2 * m.R} :=
    ((φ.isOpen_chartBall _).preimage hu.continuous).measurableSet
  rw [SmoothForm.mextDerivₗ_localPullback (m.eventually_or _ hζ),
    unstableIntegral_localPullback hφp hf, ← integral_indicator hA]
  congr 1
  refine integral_congr_ae (.of_forall fun c ↦ ?_)
  dsimp only
  by_cases hc : c ∈ {c | hX.unstableParam φp c ∈ φ.toChart.source ∧
      ‖φ.toChart (hX.unstableParam φp c)‖ < 2 * m.R}
  · rw [indicator_of_mem hc, m.cutoff_eq_one _ hc.1 hc.2, one_mul, SmoothForm.mextDerivₗ_mpullback,
      SmoothForm.coe_mpullback, mpullback_eq_flat]
    exact congrArg (· b) (compContinuousLinearMap_fderiv_comp (mextDerivₗ _ k η).val
      (φ.contDiff_heightCoord.differentiable (by simp) _) (hgu.differentiable (by simp) c))
  · rw [indicator_of_notMem hc]
    by_cases ha : m.cutoff (hX.unstableParam φp c) = 0
    · rw [ha, zero_mul]
    · obtain ⟨hys, hyR⟩ := m.of_mem_tsupport_cutoff _ (subset_tsupport _ ha)
      refine mul_eq_zero_of_right _ (compContinuousLinearMap_apply_eq_zero (F := E)
        (mextDerivₗ 𝓘(ℝ, E) k (SmoothForm.mpullback _ φ.contDiff_heightCoord.contMDiff η)).val
        ?_ _ b)
      rw [m.coordMap_eq _ hys (by linarith)]
      exact mextDerivₗ_eq_zero_of_eventually (hζ _ (not_lt.1 fun h ↦ hc ⟨hys, h⟩) hyR)

end Localized

section Degree

/-- There is a smooth cutoff which is `1` up to `s₁` and `0` from `s₂` on. -/
private theorem exists_contDiff_eq_one_eq_zero {s₁ s₂ : ℝ} (h : s₁ < s₂) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s ≤ s₁, ρ s = 1) ∧ ∀ s, s₂ ≤ s → ρ s = 0 := by
  have h0 : 0 < s₂ - s₁ := sub_pos.2 h
  refine ⟨fun s ↦ Real.smoothTransition ((s₂ - s) / (s₂ - s₁)),
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _),
    fun s hs ↦ Real.smoothTransition.one_of_one_le ((one_le_div h0).2 (by linarith)),
    fun s hs ↦ Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith) h0.le)⟩

variable {r : M} {φ : MorseChart E f r} {O : Set M} (m : hX.LocalModel φ O) {p : M}
  {φp : MorseChart E f p}
  (hφp : ∀ y ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
    fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
include hφp hφ

/-- **The local degree formula on a level just above `r`.** The integral over the part of `W^u(p)`
in the ball of radius `2 R` of the pullback of a top form on `ℝ × V` supported near `(s₀, 0)` is the
signed number of trajectories from `p` to `r` times the integral of the form. -/
private theorem IsAdaptedPseudoGradient.LocalModel.exists_setIntegral_eq (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = k) (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1)
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ))
    (bp : Basis (Fin (k + 1)) ℝ ({i // φp.weight i < 0} → ℝ))
    (hbp : bp.orientation = op.reindex ℝ _ (finCongr hp)) {s₀ : ℝ} (hs₀ : f r < s₀)
    (hs₀p : f p ≤ f r ∨ s₀ < f p) (hball : ∀ y ∈ hX.flow.stableSet r, f y = s₀ →
      y ∈ φ.toChart.source ∧ ‖φ.toChart y‖ < 2 * m.R) :
    ∃ N ∈ 𝓝 ((s₀, 0) : ℝ × ({i // φ.weight i < 0} → ℝ)),
      ∀ η : (ℝ × ({i // φ.weight i < 0} → ℝ)) →
          (ℝ × ({i // φ.weight i < 0} → ℝ)) [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        Integrable (fun w ↦ η w b.cylinder) b.cylinder.addHaar → support η ⊆ N →
        ∫ c in {c | hX.unstableParam φp c ∈ φ.toChart.source ∧
            ‖φ.toChart (hX.unstableParam φp c)‖ < 2 * m.R},
          (η ((φ.heightCoord ∘ m.coordMap ∘ hX.unstableParam φp) c)).compContinuousLinearMap
            (fderiv ℝ (φ.heightCoord ∘ m.coordMap ∘ hX.unstableParam φp) c) bp ∂bp.addHaar =
        (hX.signedTrajectoryCount φp φ op (b.reindex (finCongr hr.symm)).orientation hpr : ℝ) *
          ∫ w, η w b.cylinder ∂b.cylinder.addHaar := by
  have hR := m.R_pos
  have hu := hX.isSmoothEmbedding_unstableParam hφp hf
  have hA := (φ.isOpen_chartBall (2 * m.R)).preimage hu.contMDiff.continuous
  have hfin : {c | hX.unstableParam φp c ∈ hX.flow.stableSet r ∧
      f (hX.unstableParam φp c) = s₀}.Finite :=
    ((h.finite_unstableSet_inter_stableSet_inter_level hf hpr s₀).preimage
      hu.isEmbedding.injective.injOn).subset fun c hc ↦
        ⟨⟨hX.unstableParam_mem_unstableSet hφp hf c, hc.1⟩, hc.2⟩
  set s := hfin.toFinset
  have hs (c) : c ∈ s ↔ hX.unstableParam φp c ∈ hX.flow.stableSet r ∧
      f (hX.unstableParam φp c) = s₀ := hfin.mem_toFinset
  have hG : ContDiff ℝ ∞ (φ.heightCoord ∘ m.coordMap ∘ hX.unstableParam φp) :=
    φ.contDiff_heightCoord.comp (m.coordMap.contMDiff.comp hu.contMDiff).contDiff
  obtain ⟨N, hN, hdeg⟩ := exists_mem_nhds_setIntegral_compContinuousLinearMap_fderiv_eq bp
    b.cylinder hA.measurableSet (z := (s₀, 0)) (s := s)
    (fun c hc ↦ hA.mem_nhds (hball _ ((hs c).1 hc).1 ((hs c).1 hc).2))
    (fun c hc ↦ by
      obtain ⟨hcs, hfc⟩ := (hs c).1 hc
      obtain ⟨hy, hyR⟩ := hball _ hcs hfc
      rw [comp_apply, comp_apply, m.heightCoord_coordMap hy (by linarith), hfc,
        (m.mem_stableSet_iff _ hy (by linarith)).1 hcs])
    (fun c _ ↦ (hG.of_le (by simp)).contDiffAt)
    (fun c hc ↦ by
      obtain ⟨hcs, hfc⟩ := (hs c).1 hc
      obtain ⟨hy, hyR⟩ := hball _ hcs hfc
      rw [m.fderiv_heightCoord_comp hφp hf hφ hy (by linarith) hcs]
      exact IsAdaptedPseudoGradient.bijective_trajectoryComparison hφp hφ h hf hpr
        ⟨hX.unstableParam_mem_unstableSet hφp hf c, hcs⟩)
    (fun U hU hsU ↦ m.exists_mem_nhds_inter_preimage_subset hφp h hf hpr hs₀ hU
      fun c hcs hfc ↦ hsU ((hs c).2 ⟨hcs, hfc⟩))
  refine ⟨N, hN, fun η hη hsupp ↦ (hdeg η hη hsupp).trans ?_⟩
  rw [← m.sum_linearMapSign_eq hφp h hf hφ hpr op _ hs₀ hs₀p hball hs]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hbp, ← trajectoryTargetOrientation_reindex hr hp hpr b, Orientation.linearMapSign_reindex]

/-- **The boundary contribution of a critical point `r` of index `k`.** Let `θ` be a `k`-form on the
unstable disc `V` at `r` supported near `0`, and `ρ` a cutoff which decreases from `1` to `0`
slightly above the level `f r`. The integral over `W^u(p)` of the derivative of the form
`ρ(f) (z₋)^* θ` is minus the signed number of trajectories from `p` to `r` times the integral of
`θ`. -/
private theorem IsAdaptedPseudoGradient.LocalModel.exists_unstableIntegral_mextDerivₗ_cylinderCutoff
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = k) (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1)
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ)) :
    ∃ s₁ s₂ ε : ℝ, f r < s₁ ∧ s₁ < s₂ ∧ 0 < ε ∧
      ∀ (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ), (∀ s ≤ s₁, ρ s = 1) → (∀ s, s₂ ≤ s → ρ s = 0) →
      ∀ θ : SmoothForm 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) ({i // φ.weight i < 0} → ℝ) ℝ k,
        (∀ v, ε < ‖v‖ → θ.val v = 0) →
        hX.unstableIntegral op hp (mextDerivₗ 𝓘(ℝ, E) k
          (SmoothForm.localPullback m.cutoff m.coordMap k
          (SmoothForm.mpullback _ φ.contDiff_heightCoord.contMDiff
            (SmoothForm.cylinderCutoff hρ θ)))).val =
        -((hX.signedTrajectoryCount φp φ op (b.reindex (finCongr hr.symm)).orientation hpr : ℝ) *
          ∫ v, θ.val v b ∂b.addHaar) := by
  have hR := m.R_pos
  obtain ⟨μ, hμ0, hμ⟩ := φ.exists_forall_lt_norm_negativeCoord_or_lt_quadratic
    (R₁ := 2 * m.R) (R₂ := 3 * m.R) (by linarith)
  obtain ⟨s₀, hs₀, hs₀μ, hs₀p⟩ : ∃ s₀, f r < s₀ ∧ s₀ < f r + μ ∧ (f p ≤ f r ∨ s₀ < f p) := by
    rcases le_or_gt (f p) (f r) with hle | hlt
    · exact ⟨f r + μ / 2, by linarith, by linarith, .inl hle⟩
    · obtain ⟨s₀, h₁, h₂⟩ := exists_between (lt_min (lt_add_of_pos_right (f r) hμ0) hlt)
      exact ⟨s₀, h₁, h₂.trans_le (min_le_left _ _), .inr (h₂.trans_le (min_le_right _ _))⟩
  obtain ⟨bp, hbp⟩ := Orientation.exists_basis_orientation_eq (op.reindex ℝ _ (finCongr hp))
    ⟨finBasisOfFinrankEq ℝ _ (φp.finrank_negativeWeight_fun.trans hp)⟩
  obtain ⟨N, hN, hdeg⟩ := m.exists_setIntegral_eq hφp hφ h hf hr hp hpr op b bp hbp hs₀ hs₀p
    fun y hy hfy ↦ m.mem_chartBall_of_mem_stableSet hμ0 hμ hy (by linarith)
  obtain ⟨ε', hε', hεN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  obtain ⟨ε, hε, hεm⟩ := exists_between
    (lt_min (lt_min hε' hμ0) (lt_min (sub_pos.2 hs₀) (sub_pos.2 hs₀μ)))
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hεm
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hεm
  refine ⟨s₀ - ε, s₀ + ε, ε, by linarith, by linarith, hε, fun ρ hρ hρ₁ hρ₂ θ hθ ↦ ?_⟩
  have hη (z : E) (hz₂ : 2 * m.R ≤ ‖z‖) (hz₃ : ‖z‖ < 3 * m.R) :
      ∀ᶠ w in 𝓝 z, (SmoothForm.cylinderCutoff hρ θ).val (φ.heightCoord w) = 0 := by
    rcases hμ z hz₂ hz₃.le with hz | hz
    · filter_upwards [(φ.negativeCoord.continuous_of_finiteDimensional.norm.tendsto z).eventually
        (lt_mem_nhds (h₂.trans hz))] with w hw
      exact SmoothForm.cylinderCutoff_apply_eq_zero_right
        (hθ _ (by rwa [φ.heightCoord_apply]))
    · filter_upwards [(φ.contDiff_quadratic.continuous.tendsto z).eventually
        (lt_mem_nhds (show s₀ + ε < φ.quadratic z by linarith))] with w hw
      exact SmoothForm.cylinderCutoff_apply_eq_zero_left
        (hρ₂ _ (by rw [φ.heightCoord_apply]; exact le_of_lt hw))
  have hsupp (w) (hw : w ∉ Metric.closedBall (s₀, (0 : {i // φ.weight i < 0} → ℝ)) ε) :
      (mextDerivₗ 𝓘(ℝ, ℝ × ({i // φ.weight i < 0} → ℝ)) k
        (SmoothForm.cylinderCutoff hρ θ)).val w = 0 :=
    SmoothForm.mextDerivₗ_cylinderCutoff_apply_eq_zero (φ.finrank_negativeWeight_fun.trans hr)
      hρ₁ hρ₂ hθ hw
  have hint : Integrable (fun w ↦ (mextDerivₗ 𝓘(ℝ, ℝ × ({i // φ.weight i < 0} → ℝ)) k
      (SmoothForm.cylinderCutoff hρ θ)).val w b.cylinder) b.cylinder.addHaar := by
    have hc := (isSmoothForm_modelSpace_iff.1 (mextDerivₗ 𝓘(ℝ, ℝ × ({i // φ.weight i < 0} → ℝ)) k
      (SmoothForm.cylinderCutoff hρ θ)).isSmoothForm).continuous
    refine Continuous.integrable_of_hasCompactSupport
      ((ContinuousAlternatingMap.apply ℝ _ ℝ b.cylinder).continuous.comp hc)
      (.intro (isCompact_closedBall (s₀, (0 : {i // φ.weight i < 0} → ℝ)) ε) fun w hw ↦ ?_)
    exact congrArg (· b.cylinder) (hsupp w hw)
  rw [m.unstableIntegral_mextDerivₗ_mpullback_heightCoord hφp hf op _ hη bp, ← hbp,
    Orientation.signBasis_orientation]
  refine (congrArg (_ * ·) (hdeg _ hint fun w hw ↦ hεN ?_)).trans ?_
  · by_contra hw'
    exact hw (hsupp w fun hw'' ↦ hw' (Metric.closedBall_subset_closedBall h₁.le hw''))
  · refine (congrArg (fun t ↦ _ * (_ * t))
      (SmoothForm.integral_mextDerivₗ_cylinderCutoff b θ hρ hρ₁ hρ₂)).trans ?_
    simp

end Degree

/-! ### Vanishing of the defect near the critical points -/

section Factor

variable {r : M} {φ : MorseChart E f r}

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The pullback along the projection onto the unstable disc is the pullback along the coordinates
of negative weight of the restriction to the disc. -/
private theorem mpullback_sub_positivePart (ζ : SmoothForm 𝓘(ℝ, E) E ℝ k) :
    SmoothForm.mpullback _ φ.contDiff_sub_positivePart.contMDiff ζ =
      SmoothForm.mpullback _ φ.contMDiff_negativeCoord
        (SmoothForm.mpullback _ φ.contMDiff_negativeExtend ζ) := by
  refine Subtype.ext <| funext fun z ↦ ?_
  have h : (fun z ↦ z - φ.positivePart z) = φ.negativeExtend ∘ φ.negativeCoord :=
    funext fun z ↦ by rw [φ.positivePart_apply, sub_sub_cancel, comp_apply]
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, h]
  exact mpullback_comp_at (φ.contMDiff_negativeCoord.mdifferentiable (by simp) z)
    (φ.contMDiff_negativeExtend.mdifferentiable (by simp) _) ζ.val

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Where `ρ = 1`, the form `ρ(Q z) (z₋)^* θ` is the pullback of `θ`. -/
private theorem mpullback_heightCoord_cylinderCutoff_apply {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (θ : SmoothForm 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) ({i // φ.weight i < 0} → ℝ) ℝ k) {z : E}
    (hz : ρ (φ.quadratic z) = 1) :
    (SmoothForm.mpullback _ φ.contDiff_heightCoord.contMDiff
      (SmoothForm.cylinderCutoff hρ θ)).val z =
      (SmoothForm.mpullback _ φ.contMDiff_negativeCoord θ).val z := by
  have h : ⇑φ.negativeCoord = Prod.snd ∘ φ.heightCoord :=
    funext fun z ↦ by rw [comp_apply, φ.heightCoord_apply]
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, h,
    mpullback_apply_congr (SmoothForm.cylinderCutoff_apply_of_eq_one (w := φ.heightCoord z)
      (by rwa [φ.heightCoord_apply]))]
  exact (mpullback_comp_at (φ.contDiff_heightCoord.contMDiff.mdifferentiable (by simp) z)
    (contDiff_snd.contMDiff.mdifferentiable (n := 1) (by simp) _) θ.val).symm

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- A form with the values of the pullback of `θ` along the coordinates of negative weight restricts
to `θ` on the unstable disc. -/
private theorem mpullback_negativeExtend_negativeCoord_apply
    (θ : SmoothForm 𝓘(ℝ, {i // φ.weight i < 0} → ℝ) ({i // φ.weight i < 0} → ℝ) ℝ k)
    {ζ : SmoothForm 𝓘(ℝ, E) E ℝ k} {c : {i // φ.weight i < 0} → ℝ}
    (hζ : ζ.val (φ.negativeExtend c) =
      (SmoothForm.mpullback _ φ.contMDiff_negativeCoord θ).val (φ.negativeExtend c)) :
    (SmoothForm.mpullback _ φ.contMDiff_negativeExtend ζ).val c = θ.val c := by
  rw [SmoothForm.coe_mpullback, mpullback_apply_congr hζ, SmoothForm.coe_mpullback,
    ← mpullback_comp_at (φ.contMDiff_negativeExtend.mdifferentiable (by simp) c)
      (φ.contMDiff_negativeCoord.mdifferentiable (by simp) _),
    show φ.negativeCoord ∘ φ.negativeExtend = id from funext φ.negativeCoord_negativeExtend]
  exact congrFun (mpullback_id θ.val) c

end Factor

variable {O : Set M}

section Cases

variable {h : hX.IsMorseSmale} {hf : IsMorse 𝓘(ℝ, E) f} {𝔬 : MorseOrientation f X}
  [Fintype {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = k}]
  {p : criticalPoints 𝓘(ℝ, E) f} {hp : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1}

/-- To see that the defect vanishes near `r`, it is enough to consider localized pullbacks of forms
on `E` supported near `0`. -/
private theorem IsAdaptedPseudoGradient.LocalModel.defectVanishesAt {r : M} {φ : MorseChart E f r}
    (m : hX.LocalModel φ O) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ m.R)
    (H : ∀ ζ : SmoothForm 𝓘(ℝ, E) E ℝ k, (∀ z, ρ < ‖z‖ → ζ.val z = 0) →
      stokesDefect h hf 𝔬 hp (SmoothForm.localPullback m.cutoff m.coordMap k ζ) = 0) :
    DefectVanishesAt h hf 𝔬 hp r := by
  refine ⟨_, (φ.isOpen_chartBall ρ).mem_nhds ⟨φ.mem_source, by rw [φ.apply_self]; simpa⟩,
    fun θ hθ ↦ ?_⟩
  have hg (y : M) (hy : m.cutoff y ≠ 0) : y ∈ φ.toChart.source ∧ m.coordMap =ᶠ[𝓝 y] φ.toChart := by
    obtain ⟨hys, hyR⟩ := m.of_mem_tsupport_cutoff y (subset_tsupport _ hy)
    exact ⟨hys, ((φ.isOpen_chartBall (4 * m.R)).eventually_mem ⟨hys, by linarith⟩).mono
      fun z hz ↦ m.coordMap_eq z hz.1 hz.2⟩
  obtain ⟨ζ, hζ, rfl⟩ := SmoothForm.exists_localPullback_eq φ.mem_maximalAtlas hg θ fun y hy ↦
    ⟨(hθ hy).1, (hθ hy).2.le, m.cutoff_eq_one y (hθ hy).1 (by linarith [(hθ hy).2])⟩
  exact H ζ hζ

/-- A localized pullback at `r` has zero integral over the unstable manifolds which miss `O`. -/
private theorem IsAdaptedPseudoGradient.LocalModel.unstableIntegral_eq_zero {r : M}
    {φ : MorseChart E f r} (m : hX.LocalModel φ O) {j : ℕ} {q : criticalPoints 𝓘(ℝ, E) f}
    {hq : manifoldMorseIndex 𝓘(ℝ, E) f q = j} (hf : IsMorse 𝓘(ℝ, E) f)
    (hO : ∀ y ∈ O, y ∉ hX.flow.unstableSet q) (ζ : SmoothForm 𝓘(ℝ, E) E ℝ j) :
    hX.unstableIntegral (𝔬.orientation q) hq
      (SmoothForm.localPullback m.cutoff m.coordMap j ζ).val = 0 := by
  refine IsAdaptedPseudoGradient.unstableIntegral_eq_zero (𝔬.coord_mfderiv_chart q) hf
    fun y hy ↦ ?_
  have ha : m.cutoff y = 0 := not_not.1 fun ha ↦ by
    obtain ⟨hys, hyR⟩ := m.of_mem_tsupport_cutoff y (subset_tsupport _ ha)
    exact hO y (m.mem_O y hys (by linarith [m.R_pos])) hy
  rw [SmoothForm.localPullback_apply, ha]
  exact zero_smul ℝ _

/-- The defect vanishes near the critical points `r ≠ p` of index larger than `k`: no unstable
manifold occurring in the defect comes near `r`. -/
private theorem defectVanishesAt_of_lt_manifoldMorseIndex {r : M} (hO : O ∈ 𝓝 r)
    (hOr : ∀ r' ∈ criticalPoints 𝓘(ℝ, E) f, r' ≠ r → ∀ y ∈ O, y ∈ hX.flow.unstableSet r' →
      manifoldMorseIndex 𝓘(ℝ, E) f r < manifoldMorseIndex 𝓘(ℝ, E) f r')
    (hr : k < manifoldMorseIndex 𝓘(ℝ, E) f r) (hrp : r ≠ p) :
    DefectVanishesAt h hf 𝔬 hp r := by
  refine ⟨O, hO, fun θ hθ ↦ ?_⟩
  have hθ0 (y) (hy : y ∉ O) : ∀ᶠ z in 𝓝 y, θ.val z = 0 :=
    (notMem_tsupport_iff_eventuallyEq (α := M) (β := E [⋀^Fin k]→L[ℝ] ℝ)).1 fun h ↦ hy (hθ h)
  rw [stokesDefect_apply, IsAdaptedPseudoGradient.unstableIntegral_eq_zero
    (𝔬.coord_mfderiv_chart p) hf fun y hy ↦ ?_, zero_add]
  · refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [IsAdaptedPseudoGradient.unstableIntegral_eq_zero (𝔬.coord_mfderiv_chart q) hf
      fun y hy ↦ ?_, mul_zero]
    refine (hθ0 y fun hyO ↦ ?_).self_of_nhds
    have hq := q.property
    have := hOr q q.val.property (by intro hqr; rw [hqr] at hq; omega) y hyO hy
    omega
  · refine mextDerivₗ_eq_zero_of_eventually (hθ0 y fun hyO ↦ ?_)
    have := hOr p p.property hrp.symm y hyO hy
    omega

/-- Near `p` only the integral over `W^u(p)` contributes to the defect, and it is the integral of
the derivative of a compactly supported form on a vector space. -/
private theorem IsAdaptedPseudoGradient.LocalModel.stokesDefect_eq_zero_self
    (m : hX.LocalModel (𝔬.chart p) O)
    (hOp : ∀ r' ∈ criticalPoints 𝓘(ℝ, E) f, r' ≠ p → ∀ y ∈ O, y ∈ hX.flow.unstableSet r' →
      manifoldMorseIndex 𝓘(ℝ, E) f p < manifoldMorseIndex 𝓘(ℝ, E) f r')
    (ζ : SmoothForm 𝓘(ℝ, E) E ℝ k) (hζ : ∀ z, m.R < ‖z‖ → ζ.val z = 0) :
    stokesDefect h hf 𝔬 hp (SmoothForm.localPullback m.cutoff m.coordMap k ζ) = 0 := by
  have hR := m.R_pos
  have hout (z : E) (hz : m.R < ‖z‖) : ∀ᶠ w in 𝓝 z, ζ.val w = 0 :=
    ((continuous_norm.tendsto z).eventually (lt_mem_nhds hz)).mono hζ
  let b := finBasisOfFinrankEq ℝ _ ((𝔬.chart p).finrank_negativeWeight_fun.trans hp)
  rw [stokesDefect_apply, Finset.sum_eq_zero fun q _ ↦ ?_, add_zero,
    SmoothForm.mextDerivₗ_localPullback (m.eventually_or ζ fun z hz _ ↦ hout z (by linarith)),
    m.unstableIntegral_self hf (𝔬.coord_mfderiv_chart p) (𝔬.orientation p) _
      (fun c hc ↦ mextDerivₗ_eq_zero_of_eventually (hout _ (by linarith))) b,
    ← SmoothForm.mextDerivₗ_mpullback]
  · refine mul_eq_zero_of_right _ ?_
    set θ := SmoothForm.mpullback _ (𝔬.chart p).contMDiff_negativeExtend ζ with hθ
    have hc : ContDiff ℝ (F := ({i // (𝔬.chart p).weight i < 0} → ℝ) [⋀^Fin k]→L[ℝ] ℝ) ∞ θ.val :=
      isSmoothForm_modelSpace_iff.1 θ.isSmoothForm
    simp only [mextDerivₗ_apply, mextDeriv_eq_extDeriv]
    refine (b.integral_extDeriv_eq_zero (hc.of_le (by simp)) ?_).2
    refine .intro (isCompact_closedBall 0
      (‖(𝔬.chart p).negativeCoord.toContinuousLinearMap‖ * m.R)) fun c hc ↦ ?_
    rw [hθ, SmoothForm.coe_mpullback]
    refine mpullback_apply_eq_zero (hζ _ (not_le.1 fun hle ↦ hc ?_))
    rw [mem_closedBall_zero_iff]
    exact (MorseChart.norm_le_mul_norm_negativeExtend _ c).trans (by gcongr)
  · have hq := q.property
    rw [m.unstableIntegral_eq_zero hf (fun y hyO hy ↦ ?_), mul_zero]
    have := hOp q q.val.property (by intro hqp; rw [hqp] at hq; omega) y hyO hy
    omega

/-- Near a critical point of index less than `k` the defect vanishes, since every `k`-form restricts
to zero on the unstable disc. -/
private theorem IsAdaptedPseudoGradient.LocalModel.stokesDefect_eq_zero_of_lt {r : M}
    {φ : MorseChart E f r} (m : hX.LocalModel φ O)
    (hO : ∀ y ∈ O, y ∉ hX.flow.unstableSet r → DefectVanishesAt h hf 𝔬 hp y)
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r < k)
    (ζ : SmoothForm 𝓘(ℝ, E) E ℝ k) (hζ : ∀ z, m.R < ‖z‖ → ζ.val z = 0) :
    stokesDefect h hf 𝔬 hp (SmoothForm.localPullback m.cutoff m.coordMap k ζ) = 0 := by
  rw [m.stokesDefect_mpullback_sub_positivePart hO ζ hζ, mpullback_sub_positivePart,
    SmoothForm.eq_zero_of_finrank_lt (by rwa [φ.finrank_negativeWeight_fun])
      (SmoothForm.mpullback _ φ.contMDiff_negativeExtend ζ), map_zero, map_zero, map_zero]

omit [Fintype {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = k}] in
/-- Measuring the signed count against a basis at the target multiplies it by the sign of the
basis. -/
private theorem signBasis_mul_signedTrajectoryCount {p r : M} {φp : MorseChart E f p}
    {φ : MorseChart E f r}
    {op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))}
    {o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r))}
    {hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1}
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = k)
    (b : Basis (Fin k) ℝ ({i // φ.weight i < 0} → ℝ)) :
    ((o.reindex ℝ _ (finCongr hr)).signBasis b : ℤ) * hX.signedTrajectoryCount φp φ op o hpr =
      hX.signedTrajectoryCount φp φ op (b.reindex (finCongr hr.symm)).orientation hpr := by
  subst hr
  have hb : b.reindex (finCongr rfl) = b := Basis.eq_of_apply_eq fun i ↦ by simp
  rw [hb]
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl <;> simp

/-- Near a critical point `r` of index `k` the defect vanishes: for a form restricting to `θ` on the
unstable disc, the boundary contribution `-n(p, r) ∫ θ` of `W^u(p)` cancels the integral over
`W^u(r)`. -/
private theorem IsAdaptedPseudoGradient.LocalModel.exists_stokesDefect_eq_zero
    {r : criticalPoints 𝓘(ℝ, E) f} (m : hX.LocalModel (𝔬.chart r) O)
    (hO : ∀ y ∈ O, y ∉ hX.flow.unstableSet r → DefectVanishesAt h hf 𝔬 hp y)
    (hOr : ∀ r' ∈ criticalPoints 𝓘(ℝ, E) f, r' ≠ r → ∀ y ∈ O, y ∈ hX.flow.unstableSet r' →
      manifoldMorseIndex 𝓘(ℝ, E) f r < manifoldMorseIndex 𝓘(ℝ, E) f r')
    (hr : manifoldMorseIndex 𝓘(ℝ, E) f r = k) :
    ∃ ρ > 0, ρ ≤ m.R ∧ ∀ ζ : SmoothForm 𝓘(ℝ, E) E ℝ k, (∀ z, ρ < ‖z‖ → ζ.val z = 0) →
      stokesDefect h hf 𝔬 hp (SmoothForm.localPullback m.cutoff m.coordMap k ζ) = 0 := by
  have hR := m.R_pos
  have hpr : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1 := by omega
  let b := finBasisOfFinrankEq ℝ _ ((𝔬.chart r).finrank_negativeWeight_fun.trans hr)
  let L := (𝔬.chart r).negativeCoord.toContinuousLinearMap
  obtain ⟨s₁, s₂, ε, hs₁, hs₁₂, hε, hI⟩ := m.exists_unstableIntegral_mextDerivₗ_cylinderCutoff
    (𝔬.coord_mfderiv_chart p) (𝔬.coord_mfderiv_chart r) h hf hr hp hpr (𝔬.orientation p) b
  obtain ⟨ρ, hρ, hρ₁, hρ₂⟩ := exists_contDiff_eq_one_eq_zero hs₁₂
  refine ⟨min m.R (ε / (‖L‖ + 1)), lt_min hR (by positivity), min_le_left _ _, fun ζ hζ ↦ ?_⟩
  set θ := SmoothForm.mpullback _ (𝔬.chart r).contMDiff_negativeExtend ζ with hθdef
  have hθ (v) (hv : ε < ‖v‖) : θ.val v = 0 := by
    rw [hθdef, SmoothForm.coe_mpullback]
    refine mpullback_apply_eq_zero (hζ _ (not_le.1 fun hle ↦ hv.not_ge ?_))
    calc ‖v‖ ≤ (‖L‖ + 1) * (ε / (‖L‖ + 1)) := (MorseChart.norm_le_mul_norm_negativeExtend _ v).trans
          (mul_le_mul (by linarith) (hle.trans (min_le_right _ _)) (norm_nonneg _) (by positivity))
      _ = ε := by field_simp
  -- Replace `ζ` by the cut-off form `h^* (ρ(s) pr₂^* θ)`.
  rw [m.stokesDefect_mpullback_sub_positivePart hO ζ fun z hz ↦
      hζ z ((min_le_left _ _).trans_lt hz), mpullback_sub_positivePart,
    m.stokesDefect_congr (ζ' := SmoothForm.mpullback _ (𝔬.chart r).contDiff_heightCoord.contMDiff
      (SmoothForm.cylinderCutoff hρ θ)) hO fun z hz _ ↦ ?_,
    stokesDefect_apply, hI ρ hρ hρ₁ hρ₂ θ hθ,
    Finset.sum_eq_single ⟨r, hr⟩ (fun q _ hq ↦ ?_) (by simp)]
  · rw [m.unstableIntegral_self hf (𝔬.coord_mfderiv_chart r) (𝔬.orientation r) _ (fun c hc ↦ ?_) b,
      IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpr]
    · have hform (c) : (SmoothForm.mpullback _ (𝔬.chart r).contMDiff_negativeExtend
          (SmoothForm.mpullback _ (𝔬.chart r).contDiff_heightCoord.contMDiff
            (SmoothForm.cylinderCutoff hρ θ))).val c = θ.val c :=
        mpullback_negativeExtend_negativeCoord_apply θ
          (mpullback_heightCoord_cylinderCutoff_apply hρ θ (hρ₁ _
            (((𝔬.chart r).quadratic_le_of_positivePart_eq_zero (by simp)).trans hs₁.le)))
      have hsign := congrArg (Int.cast (R := ℝ)) (signBasis_mul_signedTrajectoryCount (hX := hX)
        (op := 𝔬.orientation p) (o := 𝔬.orientation r) (hpr := hpr) hr b)
      push_cast at hsign
      simp only [hform]
      rw [← hsign]
      ring
    · rw [mpullback_heightCoord_cylinderCutoff_apply hρ θ (hρ₁ _
        (((𝔬.chart r).quadratic_le_of_positivePart_eq_zero (by simp)).trans hs₁.le)),
        SmoothForm.coe_mpullback]
      refine mpullback_apply_eq_zero ?_
      rw [MorseChart.negativeCoord_negativeExtend, hθdef, SmoothForm.coe_mpullback]
      exact mpullback_apply_eq_zero (hζ _ ((min_le_left _ _).trans_lt (by linarith)))
  · rw [m.unstableIntegral_eq_zero hf (fun y hyO hy ↦ ?_), mul_zero]
    have := hOr q q.val.property (fun hqr ↦ hq (Subtype.ext (Subtype.ext hqr))) y hyO hy
    have := q.property
    omega
  · filter_upwards [((𝔬.chart r).contDiff_quadratic.continuous.tendsto z).eventually
      (gt_mem_nhds (((𝔬.chart r).quadratic_le_of_positivePart_eq_zero hz).trans_lt hs₁))] with w hw
    exact (mpullback_heightCoord_cylinderCutoff_apply hρ θ (hρ₁ _ hw.le)).symm

/-- **The defect vanishes near every critical point.** -/
private theorem defectVanishesAt_of_mem_criticalPoints {r : M}
    (hr : r ∈ criticalPoints 𝓘(ℝ, E) f) : DefectVanishesAt h hf 𝔬 hp r := by
  by_contra hbad
  obtain ⟨r, ⟨hrc, hrb⟩, hmax⟩ := exists_max_image
    {r ∈ criticalPoints 𝓘(ℝ, E) f | ¬DefectVanishesAt h hf 𝔬 hp r} (manifoldMorseIndex 𝓘(ℝ, E) f)
    (hf.finite_criticalPoints.subset (sep_subset _ _)) ⟨r, hr, hbad⟩
  have hgood (r') (hr' : r' ∈ criticalPoints 𝓘(ℝ, E) f)
      (hlt : manifoldMorseIndex 𝓘(ℝ, E) f r < manifoldMorseIndex 𝓘(ℝ, E) f r') :
      DefectVanishesAt h hf 𝔬 hp r' := by
    by_contra hb
    exact hlt.not_ge (hmax r' ⟨hr', hb⟩)
  obtain ⟨O, hO, hOr⟩ := exists_mem_nhds_forall_manifoldMorseIndex_lt h hf hrc
  refine hrb ?_
  lift r to criticalPoints 𝓘(ℝ, E) f using hrc
  obtain ⟨m⟩ := hX.nonempty_localModel (𝔬.chart r) (𝔬.coord_mfderiv_chart r) hf hO
  have hoff (y) (hy : y ∈ O) (hyr : y ∉ hX.flow.unstableSet r) : DefectVanishesAt h hf 𝔬 hp y :=
    defectVanishesAt_of_notMem_unstableSet hOr hgood hy hyr
  rcases lt_trichotomy (manifoldMorseIndex 𝓘(ℝ, E) f r) k with hlt | heq | hgt
  · exact m.defectVanishesAt m.R_pos le_rfl (m.stokesDefect_eq_zero_of_lt hoff hlt)
  · obtain ⟨ρ, hρ, hρR, H⟩ := m.exists_stokesDefect_eq_zero hoff hOr heq
    exact m.defectVanishesAt hρ hρR H
  · by_cases hrp : r = p
    · subst hrp
      exact m.defectVanishesAt m.R_pos le_rfl (m.stokesDefect_eq_zero_self hOr)
    · exact defectVanishesAt_of_lt_manifoldMorseIndex hO hOr hgt fun h ↦ hrp (Subtype.ext h)

end Cases

/-- **Stokes' theorem for unstable manifolds.** Let `f` be a Morse function on a compact manifold
and `X` a Morse–Smale pseudo-gradient adapted to `f`. For a critical point `p` of index `k + 1` and
a smooth `k`-form `θ`,

`∫_{W^u(p)} dθ = -∑_{ind q = k} n(p, q) ∫_{W^u(q)} θ`,

where `n(p, q)` are the coefficients of the signed Morse boundary. -/
public theorem IsAdaptedPseudoGradient.IsMorseSmale.unstableIntegral_mextDerivₗ
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
    {p : criticalPoints 𝓘(ℝ, E) f}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1) (θ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    hX.unstableIntegral (𝔬.orientation p) hp (mextDerivₗ 𝓘(ℝ, E) k θ).val =
      -∑ᶠ q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = k},
        (hX.signedMorseBoundaryCoeff 𝔬 p q : ℝ) *
          hX.unstableIntegral (𝔬.orientation q) q.property θ.val := by
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = k}
  have hΛ : stokesDefect h hf 𝔬 hp θ = 0 := stokesDefect_eq_zero_of_tsupport_subset fun y _ ↦ by
    obtain ⟨r, hr, hy⟩ := hX.exists_mem_unstableSet y
    exact (defectVanishesAt_of_mem_criticalPoints
      (mem_criticalPoints_iff_mfderiv_eq_zero.2 hr)).of_mem_unstableSet hy
  rw [stokesDefect_apply] at hΛ
  rw [finsum_eq_sum_of_fintype]
  exact eq_neg_of_add_eq_zero_left hΛ

end TauCeti
