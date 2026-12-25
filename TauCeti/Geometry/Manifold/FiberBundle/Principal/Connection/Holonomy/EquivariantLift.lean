/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Representation
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.UniversalCover
import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential
import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.UniversalCover

/-!
# Flat connections from equivariant lifts of the universal cover

Let `P → B` be a smooth principal `G`-bundle over a connected base and let `X` be the universal
cover of `B` based at `b₀`. A flat connection on `P` with holonomy `ρ` lifts the covering projection
to a smooth horizontal map `s : X → P` with `s (γ • e) = s e · ρ(γ)⁻¹`
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift`). This file proves the
converse: every smooth lift with this equivariance is horizontal for a flat connection on `P` with
holonomy `ρ` (`TauCeti.PrincipalBundle.exists_flatHolonomy_eq`). The connection is the pullback of
the flat connection on the flat bundle of `ρ`, along the bundle map determined by `s`
(`TauCeti.PrincipalBundle.exists_equivariant_map_of_smul_eq`).

It also gives the local form of a connection for which such a lift is horizontal: near every point
it is the pullback `h^* θ` of the left Maurer–Cartan form by the coordinate `h` relative to the lift
(`TauCeti.PrincipalBundle.IsConnectionForm.apply_eq_mpullback_leftMaurerCartanForm`).

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.apply_eq_mpullback_leftMaurerCartanForm`: the local form
  of a connection along a horizontal map.
* `TauCeti.PrincipalBundle.exists_equivariant_map_of_smul_eq`: a map of principal bundles from
  equivariant lifts of the universal cover.
* `TauCeti.PrincipalBundle.exists_flatHolonomy_eq`: a flat connection with prescribed horizontal
  lift and holonomy.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §9 (flat connections and their holonomy representations).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Topology TopologicalSpace Filter
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

open TauCeti.UniversalCover

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-- **Local form of a connection along a horizontal map.** Let `A` be a connection form and `t` a
map of the total space to itself whose differential at `x` takes horizontal values. If
`y = t y · h y` for `y` near `x`, then `A` is at `x` the pullback `h^* θ` of the left Maurer–Cartan
form. The main case is `t = σ ∘ π` for a horizontal local section `σ`. -/
theorem IsConnectionForm.apply_eq_mpullback_leftMaurerCartanForm
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    {t : ManifoldTotalSpace G P → ManifoldTotalSpace G P} {h : ManifoldTotalSpace G P → G}
    {x : ManifoldTotalSpace G P} (ht : MDifferentiableAt (IB.prod IG) (IB.prod IG) t x)
    (hh : MDifferentiableAt (IB.prod IG) IG h x) (hth : ∀ᶠ y in 𝓝 x, op (h y) • t y = y)
    (hor : ∀ v, mfderiv (IB.prod IG) (IB.prod IG) t x v ∈ horizontalDistribution A (t x)) :
    A.val x = TauCeti.mpullback (IB.prod IG) IG h (leftMaurerCartanForm IG G).val x := by
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  have hw : w = ![w 0] := by
    funext i
    fin_cases i
    rfl
  -- The identity is `t · h`, so `A - h^* θ = Ad(h⁻¹) (t^* A) = 0` at `x`.
  have key := hA.mpullback_op_smul_apply_sub_mpullback_apply ht hh (w 0)
  have hid : (fun y ↦ op (h y) • t y) =ᶠ[𝓝 x] id := hth
  rw [hid.mpullback_eq, mpullback_id] at key
  have h₀ := (mpullback_apply_one (F := EG) t A.val x (w 0)).trans
    (mem_horizontalDistribution.1 (hor (w 0)))
  rw [hw]
  exact sub_eq_zero.1 (key.trans ((congrArg _ h₀).trans (map_zero _)))

variable [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] {b₀ : B}
  [PathConnectedSpace B]

omit [IsManifold IB ∞ B] in
/-- **Bundle maps from equivariant lifts.** Let `s` and `t` be smooth lifts of the covering
projection of the universal cover to the total spaces of two principal `G`-bundles, with the same
equivariance `s (γ • e) = s e · ρ(γ)⁻¹` and `t (γ • e) = t e · ρ(γ)⁻¹`. Then there is a smooth map
between the total spaces, over the identity of the base and commuting with the right actions, which
carries `s` to `t`. -/
theorem exists_equivariant_map_of_smul_eq {Q : B → Type*} [TopologicalSpace (TotalSpace G Q)]
    [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    [PrincipalBundle G Q] {ρ : FundamentalGroup B b₀ → G}
    {s : UniversalCover b₀ → ManifoldTotalSpace G P}
    {t : UniversalCover b₀ → ManifoldTotalSpace G Q}
    (hs : ContMDiff IB (IB.prod IG) ∞ s) (ht : ContMDiff IB (IB.prod IG) ∞ t)
    (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = e.proj)
    (htp : ∀ e, ManifoldTotalSpace.proj G Q (t e) = e.proj)
    (hsρ : ∀ γ e, s (γ • e) = op (ρ γ)⁻¹ • s e) (htρ : ∀ γ e, t (γ • e) = op (ρ γ)⁻¹ • t e) :
    ∃ Ψ : ManifoldTotalSpace G P → ManifoldTotalSpace G Q,
      ContMDiff (IB.prod IG) (IB.prod IG) ∞ Ψ ∧
      (∀ (g : G) x, Ψ (op g • x) = op g • Ψ x) ∧
      (∀ x, ManifoldTotalSpace.proj G Q (Ψ x) = ManifoldTotalSpace.proj G P x) ∧
      ∀ e, Ψ (s e) = t e := by
  have hex (x : ManifoldTotalSpace G P) : ∃ (e : UniversalCover b₀) (g : G), op g • s e = x := by
    obtain ⟨e, he⟩ := UniversalCover.proj_surjective (x₀ := b₀) (ManifoldTotalSpace.proj G P x)
    exact ⟨e, exists_op_smul_eq_of_proj_eq ((hsp e).trans he)⟩
  choose e g heg using hex
  set Ψ : ManifoldTotalSpace G P → ManifoldTotalSpace G Q := fun x ↦ op (g x) • t (e x)
  -- The value of `Ψ` at `s a · k` does not depend on the choices.
  have key (k : G) (a : UniversalCover b₀) : Ψ (op k • s a) = op k • t a := by
    set x := op k • s a
    have hx : op (g x) • s (e x) = op k • s a := heg x
    have hea : (e x).proj = a.proj := by
      rw [← hsp, ← hsp a, ← ManifoldTotalSpace.proj_smul (op (g x)), hx,
        ManifoldTotalSpace.proj_smul]
    obtain ⟨γ, hγ⟩ := (UniversalCover.isQuotientCoveringMap (x₀ := b₀)).apply_eq_iff_mem_orbit.1 hea
    replace hγ : γ • a = e x := hγ
    rw [← hγ, hsρ, smul_smul, ← op_mul, op_smul_eq_op_smul_iff] at hx
    simp only [Ψ]
    rw [← hγ, htρ, smul_smul, ← op_mul, hx]
  refine ⟨Ψ, fun x₁ ↦ ?_, fun k x ↦ ?_, fun x ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨ψ, h, hev⟩ := exists_localInverse_op_smul_eq (IB := IB) (IG := IG) hs hsp x₁
    obtain ⟨hh, hψ, -, -⟩ := hev.self_of_nhds
    have hsm : ContMDiffAt (IB.prod IG) (IB.prod IG) ∞
        (fun x ↦ op (h x) • t (ψ (ManifoldTotalSpace.proj G P x))) x₁ :=
      (contMDiff_op_smul (IB := IB) (IG := IG) (P := Q) (n := ∞) _).comp x₁
        (((ht _).comp x₁ (hψ.comp x₁ (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x₁))).prodMk hh)
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hev] with x hx
    rw [← key, hx.2.2.2]
  · conv_lhs => rw [← heg x, smul_smul, ← op_mul, key, op_mul, mul_smul]
  · simp only [Ψ]
    rw [ManifoldTotalSpace.proj_smul, htp, ← hsp, ← ManifoldTotalSpace.proj_smul (op (g x)), heg]
  · simpa using key 1 a

variable [T2Space B] [SigmaCompactSpace B] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
  [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}

open WithHorizontalLeafTopology in
/-- **Equivariant lifts of the universal cover are horizontal for flat connections.** Let `s` be a
smooth lift of the covering projection of the universal cover to the total space of `P` with
`s (γ • e) = s e · ρ(γ)⁻¹`, for a homomorphism `ρ : π₁(B, b₀) →* G`, and let `y₀` be its value at
the constant path. Then `P` has a flat connection for which `s` is horizontal, and whose holonomy at
`y₀` is `ρ`: the pullback of the flat connection of `ρ` along the bundle map to the flat bundle of
`ρ` that carries `s` to `e ↦ [e, 1]`. -/
theorem exists_flatHolonomy_eq (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {ρ : FundamentalGroup B b₀ →* G}
    {s : UniversalCover b₀ → ManifoldTotalSpace G P} (hs : ContMDiff IB (IB.prod IG) ∞ s)
    (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = e.proj)
    (hsρ : ∀ γ e, s (γ • e) = op (ρ γ)⁻¹ • s e) {y₀ : ManifoldTotalSpace G P}
    (hs₀ : s (basepointLift b₀) = y₀) (hy₀ : ManifoldTotalSpace.proj G P y₀ = b₀) :
    ∃ A : flatConnectionForms G P IB IG hβ, flatHolonomy hβ y₀ hy₀ A = ρ ∧
      ∀ e v, mfderiv IB (IB.prod IG) s e v ∈
        horizontalDistribution (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
          (s e) := by
  have : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
  have hcov := UniversalCover.isQuotientCoveringMap (x₀ := b₀)
  set A' := ρ.flatConnection hcov IB IG
  have hA' : IsConnectionForm A' := ρ.isConnectionForm_flatConnection hcov
  have hF' : gaugeCurvature β A' = 0 := ρ.gaugeCurvature_flatConnection hcov hβ
  have hq := ρ.isQuotientCoveringMap_flatConnection hcov (IB := IB) (IG := IG) hβ
  have hlift := eq_universalCoverLift hq _
    ((ρ.proj_flatBundleLift hcov _).trans (proj_basepointLift b₀))
    (ρ.continuous_flatBundleLift hcov IB IG) (ρ.proj_flatBundleLift hcov) rfl
  have ht : ContMDiff IB (IB.prod IG) ∞ (ρ.flatBundleLift hcov) := by
    rw [hlift]
    exact contMDiff_universalCoverLift hA' hF' hq _ _
  have hth (e v) : mfderiv IB (IB.prod IG) (ρ.flatBundleLift hcov) e v ∈
      horizontalDistribution A' (ρ.flatBundleLift hcov e) := by
    rw [hlift]
    exact mfderiv_universalCoverLift_mem hA' hF' hq _ _ e v
  obtain ⟨Ψ, hΨ, hΨg, hΨp, hΨs⟩ := exists_equivariant_map_of_smul_eq hs ht hsp
    (ρ.proj_flatBundleLift hcov) hsρ (ρ.flatBundleLift_smul hcov)
  set A : flatConnectionForms G P IB IG hβ :=
    ⟨_, mpullback_mem_flatConnectionForms hβ hA' hF' hΨ hΨg⟩
  have hA := (mem_flatConnectionForms_iff hβ).1 A.property
  refine ⟨A, ?_, fun e v ↦ ?_⟩
  · rw [flatHolonomy_eq_holonomy hβ _ A (isQuotientCoveringMap_proj hA.1 hA.2)]
    exact ρ.holonomy_mpullback_flatConnection hβ hΨ hΨg hΨp hy₀ (hs₀ ▸ hΨs _) _
  · have h := hth e v
    rw [show ρ.flatBundleLift hcov = Ψ ∘ s from (funext hΨs).symm, mem_horizontalDistribution,
      mfderiv_comp_apply e (hΨ.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))] at h
    rwa [mem_horizontalDistribution, SmoothForm.mpullback_apply_one]

end TauCeti.PrincipalBundle
