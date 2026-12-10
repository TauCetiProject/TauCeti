/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Smoothness of Hessian pairings along maps

On an open set where a scalar function `f` is `C^(n+2)`, the Levi–Civita covariant derivative
`∇ grad f` of its gradient is `C^n`, on a `C^(n+2)` manifold with a `C^(n+1)` metric
(`TauCeti.Manifold.contMDiffOn_leviCivitaConnection_mgradient`). Consequently, pairing the
Riemannian Hessian of `f` with two `C^n` tangent fields along a `C^n` base map gives a `C^n`
scalar function. The parameter manifold needs no dimension or regularity assumption beyond its
charts.

In particular the Hessian form itself is a `C^n` field of bilinear forms
(`TauCeti.Manifold.contMDiffOn_hessianForm`), continuous at every point where `f` is `C²`
(`TauCeti.Manifold.continuousAt_hessianForm`).

Likewise, the Hessian form pairs two tangent fields differentiable at a point to a function
differentiable there whenever `∇ grad f` is differentiable at that point
(`MDifferentiableAt.hessianForm_apply`); this holds for a function that is `C³`
at the point, on a `C³` manifold with a `C²` metric
(`TauCeti.Manifold.mdifferentiableAt_hessianForm_apply_of_contMDiffAt`).
-/

public noncomputable section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {n m k : ℕ∞ω} [IsManifold I m M]
  [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The Levi–Civita covariant derivative `∇ grad f` of the gradient of a function that is
`C^(n+2)` on an open set is `C^n` there, on a `C^(n+2)` manifold with a `C^(n+1)` metric. -/
theorem contMDiffOn_leviCivitaConnection_mgradient (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) {f : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) (n + 2) f U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ (TangentSpace I y →L[ℝ] TangentSpace I y)) y
          (leviCivitaConnection I M (mgradient I f) y)) U := by
  have h2 : n + 1 + 1 = n + 2 := by rw [add_assoc, one_add_one_eq_two]
  have : IsManifold I (n + 1 + 1) M := IsManifold.of_le (n := m) (h2 ▸ hm)
  have : IsContMDiffRiemannianBundle I (n + 1) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hk
  have hG : CMDiff[U] (n + 1) (T% (mgradient I f)) := fun y hy ↦
    (contMDiffAt_mgradient (n := n + 1)
      (by simpa only [h2] using hf.contMDiffAt (hU.mem_nhds hy))).contMDiffWithinAt
  exact contMDiffOn_leviCivitaConnection (I := I) hU hm hk hG

/-- The Hessian form of a function that is `C^(n+2)` on an open set is a `C^n` field of bilinear
forms there, on a `C^(n+2)` manifold with a `C^(n+1)` metric. -/
theorem contMDiffOn_hessianForm (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) (n + 2) f U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y
          (I.hessianForm f y)) U := by
  have : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (le_self_add.trans hk)
  obtain ⟨g, hg, heq⟩ :=
    IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := n) (F := E)
      (E := fun x : M ↦ TangentSpace I x)
  -- The metric field `g` is the metric lowering `innerSL ℝ`, which turns `∇ grad f` into `Hess f`.
  have hmetric (y : M) : g y = innerSL ℝ := by
    ext u w
    exact (heq y u w).symm
  intro y hy
  simpa only [hmetric, ← ModelWithCorners.hessianForm_def] using
    (hg y).contMDiffWithinAt.clm_bundle_comp
      (contMDiffOn_leviCivitaConnection_mgradient hm hk hU hf y hy)

/-- The Hessian form of a function that is `C²` at `x` is a field of bilinear forms continuous at
`x`, on a `C²` manifold with a `C¹` metric. -/
theorem continuousAt_hessianForm {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    ContinuousAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y
        (I.hessianForm f y)) x := by
  obtain ⟨u, hu, hfu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hf
  obtain ⟨U, hUu, hU, hxU⟩ := mem_nhds_iff.1 hu
  exact ((contMDiffOn_hessianForm (n := 0) (m := 2) (k := 1) (by simp) (by simp) hU
    (by simpa using hfu.mono hUu)).contMDiffAt (hU.mem_nhds hxU)).continuousAt

/-- Hessian pairings of a `C^(n+2)` function with `C^n` tangent fields along a `C^n` map are
`C^n`, on a `C^(n+2)` manifold with a `C^(n+1)` metric. -/
theorem contMDiffAt_hessian_pair (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) (n + 2) f U) {γ : N → M}
    {P Q : ∀ y, TangentSpace I (γ y)} {x : N} (hx : γ x ∈ U)
    (hP : ContMDiffAt J I.tangent n (fun y ↦ TotalSpace.mk' E (γ y) (P y)) x)
    (hQ : ContMDiffAt J I.tangent n (fun y ↦ TotalSpace.mk' E (γ y) (Q y)) x) :
    ContMDiffAt J 𝓘(ℝ) n (fun y ↦ hessian I f (γ y) (P y) (Q y)) x := by
  have hγ : ContMDiffAt J I n γ x := (contMDiffAt_totalSpace_iff.mp hP).1
  have : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (le_self_add.trans hk)
  have hA := contMDiffOn_leviCivitaConnection_mgradient hm hk hU hf
  have hAP := ((hA.contMDiffAt (hU.mem_nhds hx)).comp x hγ).clm_bundle_apply hP
  have heq : (fun y ↦ hessian I f (γ y) (P y) (Q y)) =
      (fun y ↦ inner ℝ (leviCivitaConnection I M (mgradient I f) (γ y) (P y)) (Q y)) := by
    funext y
    exact I.hessian_eq_inner_leviCivitaConnection_mgradient f (γ y) (P y) (Q y)
  rw [heq]
  exact ContMDiffAt.inner_bundle (IB := I) (F := E)
    (E := fun y : M ↦ TangentSpace I y) (b := γ) hAP hQ

/-- The Hessian form pairs two tangent fields differentiable at `x` to a function differentiable at
`x`, provided the Levi–Civita covariant derivative `∇ grad f` of the gradient is differentiable at
`x` as a section of the endomorphism bundle. -/
theorem _root_.MDifferentiableAt.hessianForm_apply {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ (TangentSpace I y →L[ℝ] TangentSpace I y)) y
          (leviCivitaConnection I M (mgradient I f) y)) x)
    {σ τ : Π y : M, TangentSpace I y} (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ I.hessianForm f y (σ y) (τ y)) x := by
  have hGσ : MDiffAt (T% (fun y ↦ leviCivitaConnection I M (mgradient I f) y (σ y))) x :=
    hf.clm_bundle_apply hσ
  simp only [ModelWithCorners.hessianForm_apply,
    ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient]
  exact mdifferentiableAt_inner hGσ hτ

/-- The Hessian form of a function that is `C³` at `x` pairs two tangent fields differentiable at
`x` to a function differentiable at `x`, on a `C³` manifold with a `C²` metric. -/
theorem mdifferentiableAt_hessianForm_apply_of_contMDiffAt (hm : 3 ≤ m) (hk : 2 ≤ k) {f : M → ℝ}
    {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 3 f x)
    {σ τ : Π y : M, TangentSpace I y} (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ I.hessianForm f y (σ y) (τ y)) x := by
  have : IsManifold I 3 M := .of_le hm
  -- `f` is `C³` on an open neighbourhood `U` of `x`, where `∇ grad f` is then `C¹`.
  obtain ⟨U, hU, hx, hfU⟩ := hf.contMDiffWithinAt (s := univ).contMDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ x), univ_inter] at hfU
  have h3 : (1 : ℕ∞ω) + 2 = 3 := by norm_num
  have hA := contMDiffOn_leviCivitaConnection_mgradient (n := 1) (m := m) (k := k) (h3 ▸ hm)
    (by rwa [one_add_one_eq_two]) hU (h3 ▸ hfU)
  exact ((hA.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero).hessianForm_apply hσ hτ

end TauCeti.Manifold
