/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing.Nondegenerate
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Integration
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Level
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Duality

/-!
# Harmonic representatives of central top-degree classes

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, over a closed oriented manifold `B` of dimension `n + 1`. Fix a volume form
`vol` on `B`, positive on every positively oriented basis, such as the Riemannian volume form of a
metric.
On a closed oriented Riemannian manifold the harmonic top forms are the multiples of the volume
form by locally constant functions. With coefficients in the flat bundle `𝔷_P = P ×_Ad 𝔷`, the
harmonic top forms are accordingly the products `vol ξ = (π^* vol) ξ`
(`TauCeti.PrincipalBundle.baseFormSMul`) of `vol` with the parallel sections
`ξ ∈ H⁰(B; 𝔷_P)`, the closed central zero-forms. This file proves that every class of
`H^(n+1)(B; 𝔷_P)` is represented by exactly one such form, and applies this to the central
curvature class of a bundle over a surface.

* **Uniqueness.** If `vol ξ` is an exact central form, then `ξ = 0`
  (`TauCeti.PrincipalBundle.eq_zero_of_adCenterProjection_baseFormSMul_mem_adCenterExactForms`).
  Exact central top forms pair to zero with the parallel sections
  (`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms`), while
  for an `Ad`-invariant inner product `κ` on the Lie algebra `𝔨`, which exists as `K` is compact,
  `∫_B κ(vol ξ, ξ) = ∫_B κ(ξ, ξ) vol` is positive unless `ξ = 0`, since `κ(ξ, ξ) ≥ 0` with equality
  only where `ξ` vanishes
  (`eq_zero_of_integralTopFormₗ_adPairing_baseFormSMul_self_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle`).

* **Existence.** Every central top form is `vol ξ`, for a parallel section `ξ`, up to an exact
  central form (`TauCeti.PrincipalBundle.exists_sub_baseFormSMul_mem_adCenterExactForms`).
  Otherwise a linear functional `λ` would vanish on the exact central forms and on the forms
  `vol ξ`, but not on some central form. By the top-degree duality of `𝔷_P`
  (`TauCeti.PrincipalBundle.exists_mem_adCenterClosedForms_forall_apply_eq`), `λ = ∫_B κ(·, ξ)` on
  the central forms for a parallel section `ξ`. Then `∫_B κ(ξ, ξ) vol = λ(vol ξ) = 0`, so `ξ = 0`
  and `λ` vanishes on the central forms.

* **The harmonic representative of the central curvature.** Over a surface, call `ζ = vol ξ`, for
  a parallel section `ξ` of `𝔷_P`, a *harmonic representative* of the central curvature when it
  lies in the central-curvature level (`TauCeti.PrincipalBundle.adCenterCurvatureLevel`), that is,
  when its class is `[F^𝔷_A]`. There is exactly one
  (`TauCeti.PrincipalBundle.existsUnique_baseFormSMul_mem_adCenterCurvatureLevel`), it is the
  central curvature of some connection
  (`TauCeti.PrincipalBundle.exists_adCenterProjection_adCurvature_eq_baseFormSMul`), and it is `0`
  when `[F^𝔷_A] = 0`, for instance when `P` carries a flat connection
  (`eq_zero_of_baseFormSMul_mem_adCenterCurvatureLevel_of_adCenterCurvatureClass_eq_zero`, in
  the namespace `TauCeti.PrincipalBundle`).
  Since the level is preserved by the gauge group
  (`TauCeti.PrincipalBundle.gaugePullback_mem_adCenterCurvatureLevel_iff`), and gauge
  transformations commute with products by forms on the base
  (`TauCeti.PrincipalBundle.gaugePullback_baseFormSMul`), every gauge transformation fixes the
  section `ξ` of a harmonic representative
  (`TauCeti.PrincipalBundle.gaugePullback_eq_self_of_baseFormSMul_mem_adCenterCurvatureLevel`),
  although the gauge group can act nontrivially on `H⁰(B; 𝔷_P)` when `K` is disconnected.

For a connected `K` the harmonic representative of a central Yang–Mills connection is its constant
central curvature `X_P ⊗ vol_Σ` (Atiyah–Bott, Huebschmann).

## Main results

* `TauCeti.PrincipalBundle.eq_zero_of_adCenterProjection_baseFormSMul_mem_adCenterExactForms`:
  a parallel central section `ξ` with `vol ξ` exact vanishes.
* `TauCeti.PrincipalBundle.exists_sub_baseFormSMul_mem_adCenterExactForms`: every central top form
  is some `vol ξ` up to an exact central form.
* `TauCeti.PrincipalBundle.existsUnique_baseFormSMul_mem_adCenterCurvatureLevel`: existence and
  uniqueness of the harmonic representative of the central curvature.
* `TauCeti.PrincipalBundle.exists_adCenterProjection_adCurvature_eq_baseFormSMul`: some connection
  has harmonic central curvature.
* `TauCeti.PrincipalBundle.eq_of_baseFormSMul_mem_adCenterCurvatureLevel`: uniqueness of the
  harmonic representative of the central curvature.
* `TauCeti.PrincipalBundle.gaugePullback_eq_self_of_baseFormSMul_mem_adCenterCurvatureLevel`:
  its gauge invariance.
* `eq_zero_of_baseFormSMul_mem_adCenterCurvatureLevel_of_adCenterCurvatureClass_eq_zero`, in the
  namespace `TauCeti.PrincipalBundle`: it vanishes when the central curvature class does.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the central part of the curvature fixed
  by the topology of the bundle).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, p. 5 (the constant
  central curvature `X_P ⊗ vol_Σ`).
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless]

/-! ### Harmonic representatives of central top-degree classes -/

section TopDegree

variable [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [FiniteDimensional ℝ EG]
  [CompactSpace G]

omit [T2Space B] [FiniteDimensional ℝ EG] [CompactSpace G] in
/-- **Positivity of the `L²` pairing of sections**: for a positive definite `Ad`-invariant `κ` and a
volume form `vol` on a closed manifold of dimension `n + 1`, positive on the positively oriented
bases, a section `ξ` of the adjoint bundle with `∫_B κ(vol ξ, ξ) = ∫_B κ(ξ, ξ) vol = 0`
vanishes. -/
theorem eq_zero_of_integralTopFormₗ_adPairing_baseFormSMul_self_eq_zero
    {n : ℕ} {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
    (hκ : ∀ (g : G) (a c : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g a)
      (Lie.adjointContinuousLinearMap (I := IG) g c) = κ a c)
    (hκpos : ∀ a, a ≠ 0 → 0 < κ a a)
    (hB : Module.finrank ℝ EB = n + 1) (o : Manifold.Orientation IB B (Fin (n + 1)))
    {vol : SmoothForm IB B ℝ (n + 1)}
    (hvol : ∀ b (c : Module.Basis (Fin (n + 1)) ℝ (TangentSpace IB b)),
      c.orientation = o.orientationAt b → 0 < vol.val b c)
    {ξ : adTensorialForms G P IB IG 0}
    (hint : SmoothForm.integralTopFormₗ o (adPairing κ hκ (baseFormSMul vol ξ) ξ) = 0) :
    ξ = 0 := by
  by_contra hne
  -- The section takes a nonzero value `ξ(x₀)` at some point `x₀` of the total space.
  obtain ⟨x₀, hx₀⟩ :
      ∃ x, (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 ≠ 0 := by
    by_contra! h0
    exact hne (adTensorialForms_ext fun x v ↦ by rw [Subsingleton.elim v 0, h0]; simp)
  have hκnn (z : EG) : 0 ≤ κ z z := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · exact (hκpos z hz).le
  rw [SmoothForm.integralTopFormₗ_apply] at hint
  -- `κ(vol ξ ∧ ξ)_B = κ(ξ, ξ) vol` is a nonnegative top form, positive over `x₀`.
  refine (integralTopForm_pos o ((adPairing κ hκ (baseFormSMul vol ξ) ξ).isSmoothForm.of_le
    (by simp)) (isClosed_tsupport _).isCompact (fun b c hc ↦ ?_) ?_).ne' hint
  · obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
    rw [adPairing_baseFormSMul_left_apply]
    exact mul_nonneg (hvol _ c hc).le (hκnn _)
  · let c : Module.Basis (Fin (n + 1)) ℝ (TangentSpace IB (proj G P x₀)) :=
      Module.Basis.adjustToOrientation (R := ℝ) (M := EB) (Module.finBasisOfFinrankEq ℝ EB hB)
        (o.orientationAt (proj G P x₀))
    have hc : c.orientation = o.orientationAt (proj G P x₀) :=
      Module.Basis.orientation_adjustToOrientation (R := ℝ) (M := EB) _ _
    refine ⟨proj G P x₀, c, hc, ?_⟩
    rw [adPairing_baseFormSMul_left_apply]
    exact mul_pos (hvol _ c hc) (hκpos _ hx₀)

/-- **A harmonic top form with values in `𝔷_P` is exact only if it vanishes.** Let `B` be a closed
manifold of dimension `n + 1` with an orientation `o` and a volume form `vol`, positive on the
positively oriented bases. If `ξ ∈ H⁰(B; 𝔷_P)` is a parallel section of the central local system
and the central part of `vol ξ = (π^* vol) ξ` is an exact central form, then `ξ = 0`. -/
theorem eq_zero_of_adCenterProjection_baseFormSMul_mem_adCenterExactForms {n : ℕ}
    (hB : Module.finrank ℝ EB = n + 1) (o : Manifold.Orientation IB B (Fin (n + 1)))
    {vol : SmoothForm IB B ℝ (n + 1)}
    (hvol : ∀ b (c : Module.Basis (Fin (n + 1)) ℝ (TangentSpace IB b)),
      c.orientation = o.orientationAt b → 0 < vol.val b c)
    {ξ : adTensorialForms G P IB IG 0} (hξ : ξ ∈ adCenterClosedForms G P IB IG 0)
    (h : adCenterProjection G P IB IG (n + 1) (baseFormSMul vol ξ) ∈
      adCenterExactForms G P IB IG (n + 1)) :
    ξ = 0 := by
  -- The Lie algebra of the compact group `K` carries an `Ad`-invariant inner product.
  obtain ⟨κ, -, hκpos, hκ⟩ :
      ∃ κ : EG →L[ℝ] EG →L[ℝ] ℝ, (∀ a c, κ a c = κ c a) ∧ (∀ a, a ≠ 0 → 0 < κ a a) ∧
        ∀ (g : G) (a c : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g a)
          (Lie.adjointContinuousLinearMap (I := IG) g c) = κ a c :=
    let _ : T2Space G := IG.t2Space_of_lieGroup ∞
    Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := IG) (G := G)
  -- The exact form `p_𝔷 (vol ξ)` pairs to zero with `ξ`, and so does `vol ξ`.
  have hint := integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms hκ o h hξ
  rw [adPairing_adCenterProjection_left _ (mem_adCenterClosedForms.1 hξ).1] at hint
  exact eq_zero_of_integralTopFormₗ_adPairing_baseFormSMul_self_eq_zero
    hκ hκpos hB o hvol hint

/-- **Harmonic representatives exist.** Let `B` be a closed manifold of dimension `n + 1` with an
orientation `o` and a volume form `vol`, positive on the positively oriented bases. Every top form
`η` with central values differs from `vol ξ = (π^* vol) ξ`, for some parallel section
`ξ ∈ H⁰(B; 𝔷_P)`, by an exact central form. -/
theorem exists_sub_baseFormSMul_mem_adCenterExactForms {n : ℕ}
    (hB : Module.finrank ℝ EB = n + 1) (o : Manifold.Orientation IB B (Fin (n + 1)))
    {vol : SmoothForm IB B ℝ (n + 1)}
    (hvol : ∀ b (c : Module.Basis (Fin (n + 1)) ℝ (TangentSpace IB b)),
      c.orientation = o.orientationAt b → 0 < vol.val b c)
    {η : adTensorialForms G P IB IG (n + 1)}
    (hη : adCenterProjection G P IB IG (n + 1) η = η) :
    ∃ ξ ∈ adCenterClosedForms G P IB IG 0,
      η - baseFormSMul vol ξ ∈ adCenterExactForms G P IB IG (n + 1) := by
  -- The Lie algebra of the compact group `K` carries an `Ad`-invariant inner product.
  obtain ⟨κ, hκs, hκpos, hκ⟩ :
      ∃ κ : EG →L[ℝ] EG →L[ℝ] ℝ, (∀ a c, κ a c = κ c a) ∧ (∀ a, a ≠ 0 → 0 < κ a a) ∧
        ∀ (g : G) (a c : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g a)
          (Lie.adjointContinuousLinearMap (I := IG) g c) = κ a c :=
    let _ : T2Space G := IG.t2Space_of_lieGroup ∞
    Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := IG) (G := G)
  have hκ' (u : EG) (hu : ∀ z, κ u z = 0) : u = 0 := by
    by_contra hne
    exact (hκpos u hne).ne' (hu u)
  -- The forms `vol ξ` plus an exact central form.
  let S : Submodule ℝ (adTensorialForms G P IB IG (n + 1)) :=
    adCenterExactForms G P IB IG (n + 1) ⊔
      (adCenterClosedForms G P IB IG 0).map (baseFormSMulₗ vol)
  suffices h : η ∈ S by
    obtain ⟨e, he, _, ⟨ξ, hξ, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨ξ, hξ, by rwa [baseFormSMulₗ_apply, add_sub_cancel_right]⟩
  -- Otherwise some functional `λ` vanishes on `S` and not at `η`.
  by_contra hηS
  obtain ⟨l, hlη, hl⟩ := Submodule.exists_le_ker_of_notMem hηS
  obtain ⟨ξ, hξ, hlξ⟩ := exists_mem_adCenterClosedForms_forall_apply_eq hκ o hκs hκ' l
    fun e he ↦ hl (Submodule.mem_sup_left he)
  -- `λ = ∫_B κ(·, ξ)` on central forms, so `∫_B κ(vol ξ, ξ) = λ(vol ξ) = 0` and `ξ = 0`.
  have hvolξ : adCenterProjection G P IB IG (n + 1) (baseFormSMul vol ξ) = baseFormSMul vol ξ := by
    rw [adCenterProjection_baseFormSMul, (mem_adCenterClosedForms.1 hξ).1]
  have h0 : ξ = 0 := eq_zero_of_integralTopFormₗ_adPairing_baseFormSMul_self_eq_zero
      hκ hκpos hB o hvol <| by
    rw [← hlξ _ hvolξ]
    exact hl (Submodule.mem_sup_right ⟨ξ, hξ, baseFormSMulₗ_apply _ _⟩)
  refine hlη ?_
  rw [hlξ η hη, h0, map_zero, map_zero]

end TopDegree

/-! ### The harmonic representative of the central curvature over a surface -/

section Surface

variable [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [FiniteDimensional ℝ EG]
  [CompactSpace G]
  (hB : Module.finrank ℝ EB = 2) (o : Manifold.Orientation IB B (Fin 2))
  {vol : SmoothForm IB B ℝ 2}
  (hvol : ∀ b (c : Module.Basis (Fin 2) ℝ (TangentSpace IB b)),
    c.orientation = o.orientationAt b → 0 < vol.val b c)
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

include hB o hvol in
/-- **The harmonic representative of the central curvature is unique.** Over a closed oriented
surface with a volume form `vol`, positive on the positively oriented bases, if `vol ξ` and `vol ξ'`
both lie in the central-curvature level, for parallel sections `ξ`, `ξ'` of `𝔷_P`, then
`ξ = ξ'`. -/
theorem eq_of_baseFormSMul_mem_adCenterCurvatureLevel (hA : IsConnectionForm A)
    {ξ ξ' : adTensorialForms G P IB IG 0} (hξ : ξ ∈ adCenterClosedForms G P IB IG 0)
    (hξ' : ξ' ∈ adCenterClosedForms G P IB IG 0)
    (hξA : baseFormSMul vol ξ ∈ adCenterCurvatureLevel hβ hA)
    (hξ'A : baseFormSMul vol ξ' ∈ adCenterCurvatureLevel hβ hA) :
    ξ = ξ' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_adCenterProjection_baseFormSMul_mem_adCenterExactForms hB o hvol
    (sub_mem hξ hξ') ?_
  -- `p_𝔷 (vol (ξ - ξ'))` is the difference of `p_𝔷 (vol ξ) - F^𝔷_A` and `p_𝔷 (vol ξ') - F^𝔷_A`.
  have h := sub_mem ((mem_adCenterCurvatureLevel_iff hβ hA).1 hξA)
    ((mem_adCenterCurvatureLevel_iff hβ hA).1 hξ'A)
  rwa [sub_sub_sub_cancel_right, ← map_sub, ← baseFormSMulₗ_apply, ← baseFormSMulₗ_apply,
    ← map_sub, baseFormSMulₗ_apply] at h

include hB o hvol in
/-- **The harmonic representative of the central curvature exists and is unique.** Over a closed
oriented surface with a volume form `vol`, positive on the positively oriented bases, there is
exactly one parallel section `ξ ∈ H⁰(B; 𝔷_P)` such that `vol ξ` lies in the central-curvature
level. -/
theorem existsUnique_baseFormSMul_mem_adCenterCurvatureLevel (hA : IsConnectionForm A) :
    ∃! ξ : adTensorialForms G P IB IG 0,
      ξ ∈ adCenterClosedForms G P IB IG 0 ∧ baseFormSMul vol ξ ∈ adCenterCurvatureLevel hβ hA := by
  obtain ⟨ξ, hξ, h⟩ := exists_sub_baseFormSMul_mem_adCenterExactForms hB o hvol
    (adCenterProjection_adCenterProjection (adCurvature hβ hA))
  refine ⟨ξ, ⟨hξ, ?_⟩, fun ξ' h' ↦
    eq_of_baseFormSMul_mem_adCenterCurvatureLevel hB o hvol hβ hA h'.1 hξ h'.2 ?_⟩
  all_goals
    rw [mem_adCenterCurvatureLevel_iff, adCenterProjection_baseFormSMul,
      (mem_adCenterClosedForms.1 hξ).1, ← neg_sub]
    exact neg_mem h

include hB o hvol in
/-- **Some connection has harmonic central curvature.** Over a closed oriented surface with a
volume form `vol`, positive on the positively oriented bases, a bundle with a connection form has a
connection form `A'` whose central curvature `F^𝔷_A'` is `vol ξ`, for a parallel section
`ξ ∈ H⁰(B; 𝔷_P)`. -/
theorem exists_adCenterProjection_adCurvature_eq_baseFormSMul (hA : IsConnectionForm A) :
    ∃ ξ ∈ adCenterClosedForms G P IB IG 0,
      ∃ (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (hA' : IsConnectionForm A'),
        adCenterProjection G P IB IG 2 (adCurvature hβ hA') = baseFormSMul vol ξ := by
  obtain ⟨ξ, ⟨hξ, h⟩, -⟩ :=
    existsUnique_baseFormSMul_mem_adCenterCurvatureLevel hB o hvol hβ hA
  rw [mem_adCenterCurvatureLevel_iff, adCenterProjection_baseFormSMul,
    (mem_adCenterClosedForms.1 hξ).1] at h
  obtain ⟨A', hA', hF⟩ := (exists_adCenterProjection_adCurvature_eq_add_iff hβ hA).2 h
  exact ⟨ξ, hξ, A', hA', hF.trans (add_sub_cancel _ _)⟩

include hB o hvol in
/-- **The harmonic representative of the central curvature is gauge invariant.** If `vol ξ` lies in
the central-curvature level, for a parallel section `ξ` of `𝔷_P`, then every gauge
transformation fixes `ξ`: `Φ_u^* ξ = ξ`. -/
theorem gaugePullback_eq_self_of_baseFormSMul_mem_adCenterCurvatureLevel
    (hA : IsConnectionForm A) {ξ : adTensorialForms G P IB IG 0}
    (hξ : ξ ∈ adCenterClosedForms G P IB IG 0)
    (hξA : baseFormSMul vol ξ ∈ adCenterCurvatureLevel hβ hA) (u : gaugeGroup G P IB IG) :
    gaugePullback u ξ = ξ :=
  eq_of_baseFormSMul_mem_adCenterCurvatureLevel hB o hvol hβ hA
    (gaugePullback_mem_adCenterClosedForms u hξ) hξ
    (by rwa [← gaugePullback_baseFormSMul, gaugePullback_mem_adCenterCurvatureLevel_iff]) hξA

include hB o hvol in
/-- **The harmonic representative of a vanishing central curvature class is zero.** If
`[F^𝔷_A] = 0`, as when the bundle carries a flat connection
(`TauCeti.PrincipalBundle.adCenterCurvatureClass_eq_zero_of_gaugeCurvature_eq_zero`), and `vol ξ`
lies in the central-curvature level, for a parallel section `ξ` of `𝔷_P`, then `ξ = 0`. -/
theorem eq_zero_of_baseFormSMul_mem_adCenterCurvatureLevel_of_adCenterCurvatureClass_eq_zero
    (hA : IsConnectionForm A) (h0 : adCenterCurvatureClass hβ hA = 0)
    {ξ : adTensorialForms G P IB IG 0} (hξ : ξ ∈ adCenterClosedForms G P IB IG 0)
    (hξA : baseFormSMul vol ξ ∈ adCenterCurvatureLevel hβ hA) :
    ξ = 0 := by
  refine eq_of_baseFormSMul_mem_adCenterCurvatureLevel hB o hvol hβ hA hξ
    (zero_mem _) hξA ?_
  -- The zero form lies in the level, since `F^𝔷_A` is exact.
  rw [adCenterCurvatureClass_def, adCenterCohomology.mk_eq_zero_iff] at h0
  rw [mem_adCenterCurvatureLevel_iff, ← baseFormSMulₗ_apply, map_zero, map_zero, zero_sub]
  exact neg_mem h0

end Surface

end TauCeti.PrincipalBundle
