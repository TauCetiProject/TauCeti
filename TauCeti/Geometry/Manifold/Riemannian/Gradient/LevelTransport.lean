/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Lift
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Riemannian.Invariant
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Transport of the levels of a proper map along a segment of regular values

Let `μ : M → F` be a smooth proper map from a boundaryless manifold to a finite-dimensional real
vector space, and let `c₀, c₁ ∈ F` be joined by a segment lying in an open set `U` of values over
which every point is a regular point of `μ`, such as a chamber of regular values of a moment map.
This file constructs a smooth flow `ψ` on `M` which moves the levels over the segment along it at
unit speed: writing `c_s = c₀ + s (c₁ - c₀)`,

`μ (ψ_(b - a) x) = c_b` whenever `μ x = c_a` and `a, b ∈ [0, 1]`,

so `ψ_(b - a)` maps the level `μ⁻¹(c_a)` bijectively onto the level `μ⁻¹(c_b)`, with inverse
`ψ_(a - b)`. The flow commutes with every symmetry of `μ` that is an isometry of a chosen metric.
For a compact group acting smoothly and preserving `μ`, the flow can therefore be chosen
equivariant, `ψ_t (g • x) = g • ψ_t x`
(`TauCeti.Manifold.exists_equivariant_flow_apply_eq_add_smul`).
The map `(x, t) ↦ ψ_t x`, for `x ∈ μ⁻¹(c₀)` and `t ∈ [0, 1]`, is then an equivariant homotopy from
the level `μ⁻¹(c₀)` onto the level `μ⁻¹(c₁)` along which `μ` moves linearly, and its differential
carries each fundamental vector field of the action to itself
(`TauCeti.mfderiv_fundamentalVectorField_of_map_smul`). This is the level homotopy consumed by the
Duistermaat–Heckman variation of reduced forms
(`TauCeti.SmoothTwoForm.IsMomentMap.homotopyOperator_mpullback_apply_eq_neg`), for a moment map of
a torus action over a chamber of regular values.

The flow is that of the vector field `V = ρ(μ) gradientLift I μ (c₁ - c₀)`: the gradient lift of
the direction `c₁ - c₀` (`TauCeti.Manifold.gradientLift`), cut off by a smooth bump `ρ` on `F`
which is `1` on the segment and supported in a compact neighbourhood of it inside `U`. It is smooth
because the gradient lift is smooth near regular points, and complete because it vanishes off the
compact preimage of the support of `ρ`. Along a flow line, `μ` solves the Lipschitz equation
`y' = ρ(y) (c₁ - c₀)`, which the straight line `s ↦ c_s`, `s ∈ [0, 1]`, also solves; by uniqueness
of solutions a flow line through `μ⁻¹(c_a)` follows that line. An isometry preserving `μ` preserves
the gradient lift (`TauCeti.Manifold.mfderiv_gradientLift`) and the bump `ρ ∘ μ`, so it maps flow
lines to flow lines.

## Main results

* `TauCeti.Manifold.exists_flow_apply_eq_add_smul`: for a smooth Riemannian metric, a smooth flow
  moving the levels over the segment along it and commuting with the isometries preserving `μ`.
* `TauCeti.Manifold.exists_equivariant_flow_apply_eq_add_smul`: for a smooth action of a compact
  group preserving `μ`, a smooth equivariant flow moving the levels over the segment along it.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268, Section 2.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3.
-/

public section

open Bundle Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : M → F} {U : Set F} {c₀ c₁ : F}

/-- A smooth bump on `F` which is `1` exactly on the segment `[c₀, c₁]` and whose support is
contained, with its closure, in a compact subset of the open set `U ⊇ [c₀, c₁]`. -/
private theorem exists_bump_segment [FiniteDimensional ℝ F] (hU : IsOpen U)
    (hseg : segment ℝ c₀ c₁ ⊆ U) :
    ∃ ρ : F → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ U ∧
      ∀ z ∈ segment ℝ c₀ c₁, ρ z = 1 := by
  have hK : IsCompact (segment ℝ c₀ c₁) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hseg
  obtain ⟨ρ, hρ, -, hρs, hρ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_thickening hK.isClosed (self_subset_thickening hδ _)
  have hts : tsupport ρ ⊆ cthickening δ (segment ℝ c₀ c₁) := by
    rw [tsupport, hρs]
    exact closure_thickening_subset_cthickening δ _
  exact ⟨ρ, hρ, (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport ρ) hts,
    hts.trans hδU, fun z hz ↦ (hρ1 z).1 hz⟩

/-- A solution of `y' = ρ(y) w`, for a bump `ρ` equal to `1` on the segment `[c₀, c₀ + w]`,
which passes through the point `c₀ + a w` of the segment at time `a ∈ [0, 1]` runs along the
segment at unit speed: `y b = c₀ + b w` for every `b ∈ [0, 1]`. -/
private theorem apply_eq_add_smul_of_hasDerivAt {ρ : F → ℝ} {w : F} {C : NNReal}
    (hC : LipschitzWith C fun z ↦ ρ z • w) (hρ1 : ∀ s ∈ Icc (0 : ℝ) 1, ρ (c₀ + s • w) = 1)
    {y : ℝ → F} (hy : ∀ s, HasDerivAt y (ρ (y s) • w) s) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hya : y a = c₀ + a • w) : y b = c₀ + b • w := by
  -- The line `s ↦ c₀ + s w` solves the same equation on `[0, 1]`.
  have hz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ c₀ + s • w) (ρ (c₀ + s • w) • w) s := by
    rw [hρ1 s hs, one_smul]
    simpa using ((hasDerivAt_id s).smul_const w).const_add c₀
  rcases le_total a b with hab | hab
  · exact ODE_solution_unique (v := fun _ z ↦ ρ z • w) (fun _ ↦ hC)
      (HasDerivAt.continuousOn fun s _ ↦ hy s) (fun s _ ↦ (hy s).hasDerivWithinAt)
      (HasDerivAt.continuousOn fun s hs ↦ hz s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)
      (fun s hs ↦ (hz s ⟨ha.1.trans hs.1, hs.2.le.trans hb.2⟩).hasDerivWithinAt) hya
      ⟨hab, le_rfl⟩
  · exact ODE_solution_unique_of_mem_Icc_left (v := fun _ z ↦ ρ z • w) (s := fun _ ↦ univ)
      (fun _ _ ↦ hC.lipschitzOnWith) (HasDerivAt.continuousOn fun s _ ↦ hy s)
      (fun s _ ↦ (hy s).hasDerivWithinAt) (fun _ _ ↦ mem_univ _)
      (HasDerivAt.continuousOn fun s hs ↦ hz s ⟨hb.1.trans hs.1, hs.2.trans ha.2⟩)
      (fun s hs ↦ (hz s ⟨hb.1.trans hs.1.le, hs.2.trans ha.2⟩).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _) hya ⟨le_rfl, hab⟩

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The gradient lift of `w` cut off by `ρ ∘ μ`. -/
private def cutoffLift (μ : M → F) (ρ : F → ℝ) (w : F) (x : M) : TangentSpace I x :=
  ρ (μ x) • gradientLift I μ w x

/-- The differential of `μ` along the cut-off gradient lift is `ρ(μ x) w`. -/
private theorem mvfderiv_cutoffLift {ρ : F → ℝ} (hρU : tsupport ρ ⊆ U)
    (hreg : ∀ x, μ x ∈ U → IsRegularPoint I 𝓘(ℝ, F) μ x) (w : F) (x : M) :
    mvfderiv I μ x (cutoffLift μ ρ w x) = ρ (μ x) • w := by
  by_cases hx : μ x ∈ U
  · rw [cutoffLift, map_smul, mvfderiv_gradientLift (hreg x hx)]
  have hρ0 : ρ (μ x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hρU h)
  rw [cutoffLift, hρ0, zero_smul, zero_smul, map_zero]

/-- An isometry preserving `μ` preserves the cut-off gradient lift. -/
private theorem mfderiv_cutoffLift {ρ : F → ℝ} (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ)
    (hρU : tsupport ρ ⊆ U) (hreg : ∀ x, μ x ∈ U → IsRegularPoint I 𝓘(ℝ, F) μ x)
    {f : M → M} (hf : MDifferentiable I I f)
    (hinner : ∀ x (v w : TangentSpace I x),
      inner ℝ (mfderiv I I f x v) (mfderiv I I f x w) = inner ℝ v w)
    (hμf : μ ∘ f = μ) (w : F) (x : M) :
    mfderiv I I f x (cutoffLift μ ρ w x) = cutoffLift μ ρ w (f x) := by
  have hρf : ρ (μ (f x)) = ρ (μ x) := by rw [← comp_apply (f := μ), hμf]
  by_cases hx : μ x ∈ U
  · rw [cutoffLift, cutoffLift, map_smul, hρf, mfderiv_gradientLift (hf x) (hinner x) hμf
      (hμ.mdifferentiableAt (by simp)) (hreg x hx)]
  have hρ0 : ρ (μ x) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hρU h)
  rw [cutoffLift, cutoffLift, hρf, hρ0, zero_smul, zero_smul, map_zero]

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F]

/-- The cut-off gradient lift is smooth when `ρ ∘ μ` is supported over regular values. -/
private theorem contMDiff_cutoffLift (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ) {ρ : F → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρU : tsupport ρ ⊆ U)
    (hreg : ∀ x, μ x ∈ U → IsRegularPoint I 𝓘(ℝ, F) μ x) (w : F) :
    ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, cutoffLift μ ρ w x⟩ : TangentBundle I M)) := by
  intro x
  by_cases hx : μ x ∈ U
  · exact (hρ.contMDiff.comp hμ).contMDiffAt.smul_section
      (contMDiffAt_gradientLift hμ (hreg x hx) w)
  -- Off `U`, the bump vanishes near `μ x`, so the field is the zero section near `x`.
  have hev : ∀ᶠ y in 𝓝 x, μ y ∉ tsupport ρ :=
    hμ.continuous.continuousAt.eventually_mem ((isClosed_tsupport ρ).isOpen_compl.mem_nhds
      fun h ↦ hx (hρU h))
  refine (contMDiffAt_zeroSection (IB := I) (F := E) (E := TangentSpace I)
    (x := x)).congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_)
  simp [cutoffLift, image_eq_zero_of_notMem_tsupport hy, zeroSection]

variable [T2Space M] [BoundarylessManifold I M]

/-- **Transport of levels along a segment of regular values.** Let `μ : M → F` be a smooth proper
map from a boundaryless Riemannian manifold with a smooth metric, and let the segment
`[c₀, c₁]` lie in an open set `U` of values over which every point is a regular point of `μ`. Then
there is a smooth flow `ψ` on `M` which moves the levels over the segment along it at unit speed:
if `μ x = c₀ + a (c₁ - c₀)` and `a, b ∈ [0, 1]`, then `μ (ψ_(b - a) x) = c₀ + b (c₁ - c₀)`. In
particular `ψ_1` maps `μ⁻¹(c₀)` bijectively onto `μ⁻¹(c₁)`. The flow commutes with every
differentiable map `f` preserving `μ` whose differential preserves the inner product:
`f (ψ_t x) = ψ_t (f x)`. -/
theorem exists_flow_apply_eq_add_smul (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ) (hμp : IsProperMap μ)
    (hU : IsOpen U) (hreg : ∀ x, μ x ∈ U → IsRegularPoint I 𝓘(ℝ, F) μ x)
    (hseg : segment ℝ c₀ c₁ ⊆ U) :
    ∃ ψ : Flow ℝ M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → μ x = c₀ + a • (c₁ - c₀) →
        μ (ψ (b - a) x) = c₀ + b • (c₁ - c₀)) ∧
      ∀ f : M → M, MDifferentiable I I f →
        (∀ x (v w : TangentSpace I x),
          inner ℝ (mfderiv I I f x v) (mfderiv I I f x w) = inner ℝ v w) →
        μ ∘ f = μ → ∀ t x, f (ψ t x) = ψ t (f x) := by
  obtain ⟨ρ, hρ, hρc, hρU, hρ1⟩ := exists_bump_segment hU hseg
  set w := c₁ - c₀
  set V := cutoffLift (I := I) μ ρ w
  have hV : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)) :=
    contMDiff_cutoffLift hμ hρ hρU hreg w
  have hV1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)) :=
    hV.of_le (by simp)
  -- `V` vanishes off the compact preimage of the support of `ρ`, so it is complete.
  have hcomplete : IsCompleteVectorField V :=
    isCompleteVectorField_of_isCompact_of_eq_zero_off hV1 (hμp.isCompact_preimage hρc)
      fun x hx ↦ by simp [V, cutoffLift, image_eq_zero_of_notMem_tsupport hx]
  set ψ := globalFlow V hV1 hcomplete
  refine ⟨ψ, contMDiff_globalFlow_uncurry hcomplete (n := ⊤) le_top hV, fun x a b ha hb hx ↦ ?_,
    fun f hf hinner hμf t x ↦ ?_⟩
  · -- Along the flow line of `x`, `μ` solves `y' = ρ(y) w`, as does `t ↦ c₀ + t w`.
    obtain ⟨C, hC⟩ := (hρ.smul (contDiff_const (c := w))).lipschitzWith_of_hasCompactSupport
      (hρc.smul_right (f' := fun _ ↦ w)) (by simp)
    have hy (s : ℝ) : HasDerivAt (fun s ↦ μ (ψ (s - a) x)) (ρ (μ (ψ (s - a) x)) • w) s := by
      have h := hasDerivAt_comp_curve (hμ.mdifferentiableAt (by simp))
        (isMIntegralCurve_globalFlow hV1 hcomplete x (s - a))
      rw [mvfderiv_cutoffLift (I := I) hρU hreg] at h
      exact h.comp_sub_const s a
    exact apply_eq_add_smul_of_hasDerivAt hC
      (fun s hs ↦ hρ1 _ (by rw [segment_eq_image']; exact ⟨s, hs, rfl⟩)) hy ha hb
      (by simpa [ψ] using hx)
  · -- An isometry preserving `μ` maps flow lines of `V` to flow lines of `V`.
    have hγ : IsMIntegralCurve (fun s ↦ f (ψ s x)) V := by
      rw [isMIntegralCurve_iff_isMIntegralCurveOn]
      exact (isMIntegralCurve_iff_isMIntegralCurveOn.1 (isMIntegralCurve_globalFlow hV1 hcomplete x)
        ).map_of_mfderiv_eq (fun s _ ↦ hf _) fun s _ ↦
          mfderiv_cutoffLift hμ hρU hreg hf hinner hμf w _
    have h := globalFlow_eq_of_isMIntegralCurve hV1 hcomplete hγ t
    simpa [ψ] using h.symm

end Riemannian

/-- **Equivariant transport of levels along a segment of regular values.** Let a compact group `G`
act smoothly on a σ-compact boundaryless manifold `M`, and let `μ : M → F` be a smooth proper
`G`-invariant map. If the segment `[c₀, c₁]` lies in an open set `U` of values over which every
point is a regular point of `μ`, there is a smooth `G`-equivariant flow `ψ` on `M`,
`ψ_t (g • x) = g • ψ_t x`, which moves the levels over the segment along it at unit speed: if
`μ x = c₀ + a (c₁ - c₀)` and `a, b ∈ [0, 1]`, then `μ (ψ_(b - a) x) = c₀ + b (c₁ - c₀)`. -/
theorem exists_equivariant_flow_apply_eq_add_smul [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [FiniteDimensional ℝ F]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [ChartedSpace H' G] [IsManifold J ∞ G] [MulAction G M] [ContMDiffSMul J I ∞ G M]
    (hμ : ContMDiff I 𝓘(ℝ, F) ∞ μ) (hμp : IsProperMap μ) (hμG : ∀ (g : G) x, μ (g • x) = μ x)
    (hU : IsOpen U) (hreg : ∀ x, μ x ∈ U → IsRegularPoint I 𝓘(ℝ, F) μ x)
    (hseg : segment ℝ c₀ c₁ ⊆ U) :
    ∃ ψ : Flow ℝ M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → μ x = c₀ + a • (c₁ - c₀) →
        μ (ψ (b - a) x) = c₀ + b • (c₁ - c₀)) ∧
      ∀ (g : G) t x, ψ t (g • x) = g • ψ t x := by
  -- Choose a smooth metric for which `G` acts by isometries.
  refine of_forall_riemannianBundle_inner_mfderiv (I := I) (M := M) J G fun hinner ↦ ?_
  obtain ⟨ψ, hψ, hlevel, hcomm⟩ := exists_flow_apply_eq_add_smul hμ hμp hU hreg hseg
  refine ⟨ψ, hψ, hlevel, fun g t x ↦ (hcomm (g • ·)
    ((ContMDiffSMul.contMDiff_const_smul (I := J) (I' := I) (M := M) (n := ∞) g).mdifferentiable
      (by simp)) (hinner g) (funext fun y ↦ hμG g y) t x).symm⟩

end TauCeti.Manifold
