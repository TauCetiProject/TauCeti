/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.Basic
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.VerticalFlow
import TauCeti.Geometry.Symplectic.Hamiltonian.CanonicalTransformation
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# Vertical Hamiltonian flow on a torus bundle

Let `Λ` be a closed lattice family on a smooth manifold `B` with finite-dimensional model.
Locally, `Λ` is the integer span of a frame of closed one-forms. The projection of the vertical
line `t ↦ (x, p - t dg_x)` in `T*B` is an integral curve of the Hamiltonian field of `g ∘ proj`
on `T*B/Λ`, even without a Hausdorff base
(`TauCeti.CotangentBundle.TorusBundle.isMIntegralCurve_hamiltonianVectorField_comp_proj_mk`).
This holds for every function `g : B → ℝ`. If `g` is not differentiable at `x` then `dg_x = 0`
by convention, and the field vanishes on the fibre over `x`.

For Hausdorff `B`, every solution on a preconnected time domain has this form, shifted by its
initial time (`TauCeti.CotangentBundle.TorusBundle.eq_mk_of_isMIntegralCurveOn_comp_proj`).
Indeed, a solution stays in its initial fibre, where the field agrees with the one obtained
from a smooth function with the same differential at `x`. Uniqueness for the smooth field then
identifies the solution with the projected line.

* `TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_proj_mk` computes the
  flow for all times from `[x, p]`. It fixes the starting point at time `t` exactly when
  `t dg_x ∈ Λ x`
  (`TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_proj_eq_iff`).
* A `C^n` symplectomorphism over `B` to a Hausdorff target, with `n ≠ 0`, transports this
  criterion (`TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_apply_eq_iff`).
  The target projection need not be a fibration. The zero section and the symplectomorphism
  give a continuous injection of `B` into the target, so `B` is Hausdorff in this case too.
* `TauCeti.CotangentBundle.TorusBundle.exists_diffeomorph_iff_eq` recovers a closed lattice
  family over a Hausdorff base from its torus bundle up to `C^n` symplectomorphisms over the
  base, for any `n ≠ 0`. The local frames may have different finite index types and the
  base model may have boundary.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the period lattice `Λ ⊂ T*B` and the torus bundle `T*B/Λ`).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

namespace TorusBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {B : Type*}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] {ι : Type*}
  {Λ : ∀ x : B, AddSubgroup (TangentSpace I x →L[ℝ] ℝ)}
  (hc : IsClosedLatticeFamily ι Λ)

/-- The projection of the vertical line `t ↦ (x, p - t dg_x)` is an integral curve of the
Hamiltonian field of `g ∘ proj` for any `g`, even without a Hausdorff base. At points of
nondifferentiability `dg_x = 0` and the curve is constant. -/
theorem isMIntegralCurve_hamiltonianVectorField_comp_proj_mk (g : B → ℝ)
    (z : CotangentBundle I B) :
    let hΛ := hc.isSmoothLatticeFamily
    letI := hΛ.finite z.proj
    IsMIntegralCurve (fun s : ℝ ↦ mk hΛ ⟨z.proj, z.snd - s • mvfderiv I g z.proj⟩)
      ((symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ)) := by
  intro hΛ
  have := hΛ.finite z.proj
  by_cases hg : MDifferentiableAt I 𝓘(ℝ) g z.proj
  case neg =>
    simp only [mvfderiv_zero_of_not_mdifferentiableAt hg, smul_zero, sub_zero]
    apply isMIntegralCurve_const
    exact (symplecticForm hΛ hc).hamiltonianVectorField_eq_zero_of_not_mdifferentiableAt
      ((mdifferentiableAt_comp_proj_iff hΛ (g := g) (y := mk hΛ z)).not.mpr
        (by rw [proj_mk]; exact hg))
  have hγ := isMIntegralCurve_hamiltonianVectorField_comp_proj (g := g) z
  rw [← congrArg (g ∘ ·) (proj_comp_mk hΛ)] at hγ
  refine (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := B)).isNondegenerate
    |>.isMIntegralCurve_comp_hamiltonianVectorField
      (isSymplectic_symplecticForm hΛ hc).isNondegenerate (contMDiff_mk hΛ)
      (mpullback_mk_symplecticForm hΛ hc)
      (fun _ ↦ ((isLocalDiffeomorph_mk hΛ).isInvertible_mfderiv (by simp) _).surjective)
      (fun _ ↦ MDifferentiableAt.comp _ ?_ ((contMDiff_proj hΛ).mdifferentiableAt (by simp))) hγ
  rw [proj_mk]
  exact hg

section Projection

variable [T2Space B]

/-- Every integral curve of the Hamiltonian field of `g ∘ proj` through `[x, p]` at `t₀` equals
`t ↦ [x, p - (t - t₀) dg_x]` on any preconnected time domain containing `t₀`. The solution
stays in one fibre, where a smooth representative of `dg_x` gives the same field. -/
theorem eq_mk_of_isMIntegralCurveOn_comp_proj [Finite ι] {g : B → ℝ}
    {γ : ℝ → TorusBundle Λ hc.isSmoothLatticeFamily} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ ((symplecticForm hc.isSmoothLatticeFamily hc).hamiltonianVectorField
      (g ∘ proj hc.isSmoothLatticeFamily)) s) (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {z : CotangentBundle I B} (hz : γ t₀ = mk hc.isSmoothLatticeFamily z) {t : ℝ} (ht : t ∈ s) :
    γ t = mk hc.isSmoothLatticeFamily ⟨z.proj, z.snd - (t - t₀) • mvfderiv I g z.proj⟩ := by
  let hΛ := hc.isSmoothLatticeFamily
  have hπ := isLagrangianTorusFibration_proj hΛ hc
  obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) z.proj 0 (mvfderiv I g z.proj)
  have hγf : IsMIntegralCurveOn γ
      ((symplecticForm hΛ hc).hamiltonianVectorField (f ∘ proj hΛ)) s := by
    intro u hu
    have hy : proj hΛ (γ u) = z.proj :=
      (hπ.apply_eq_of_isMIntegralCurveOn_hamiltonianVectorField_comp hγ hs ht₀ hu).trans
        ((congrArg (proj hΛ) hz).trans (proj_mk hΛ z))
    have he : (symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ) (γ u) =
        (symplecticForm hΛ hc).hamiltonianVectorField (f ∘ proj hΛ) (γ u) := by
      apply SmoothTwoForm.hamiltonianVectorField_eq_of_mvfderiv_eq
      have hp := (contMDiff_proj hΛ).mdifferentiableAt (x := γ u) (by simp)
      have hfg : mvfderiv I f (proj hΛ (γ u)) = mvfderiv I g (proj hΛ (γ u)) := by rw [hy, hf]
      rw [mvfderiv_comp _ (f.contMDiff.mdifferentiableAt (by simp)) hp, hfg]
      by_cases hg : MDifferentiableAt I 𝓘(ℝ) g (proj hΛ (γ u))
      · exact mvfderiv_comp _ hg hp
      rw [mvfderiv_zero_of_not_mdifferentiableAt
          ((mdifferentiableAt_comp_proj_iff hΛ (g := g) (y := γ u)).not.mpr hg),
        mvfderiv_zero_of_not_mdifferentiableAt hg, ContinuousLinearMap.zero_comp]
    rw [← he]
    exact hγ u hu
  have hδ := (isMIntegralCurve_comp_sub (dt := t₀)).2
    (isMIntegralCurve_hamiltonianVectorField_comp_proj_mk hc f z)
  rw [← hf]
  exact hγf.eqOn_of_isPreconnected (hδ.isMIntegralCurveOn s) hs ht₀
    (fun _ _ ↦ hπ.contMDiff_hamiltonianVectorField_comp (f.contMDiff.of_le (by simp)) _)
    (by simpa only [Function.comp_apply, sub_self, zero_smul, sub_zero] using hz) ht

/-- **Hamiltonian flows of functions on the base of `T*B/Λ`.** For any `g`, the Hamiltonian flow
of `g ∘ proj` is defined at every time `t` from the class of a covector `p` over `x` and moves it
to the class of `p - t dg_x`. If `g` has no derivative at `x`, then `mvfderiv I g x = 0` by
convention and the flow fixes the entire fibre. -/
theorem flowOf_hamiltonianVectorField_comp_proj_mk (g : B → ℝ) (z : CotangentBundle I B) (t : ℝ) :
    let hΛ := hc.isSmoothLatticeFamily
    letI := hΛ.finite z.proj
    (t, mk hΛ z) ∈ flowDomain ((symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ)) ∧
      flowOf ((symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ)) t (mk hΛ z) =
        mk hΛ ⟨z.proj, z.snd - t • mvfderiv I g z.proj⟩ := by
  intro hΛ
  have := hΛ.finite z.proj
  have hδ := isMIntegralCurve_hamiltonianVectorField_comp_proj_mk hc g z
  have ht : t ∈ maximalIntegralCurveInterval
      ((symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ)) (mk hΛ z) := by
    rw [hδ.maximalIntegralCurveInterval_eq_univ (by simp)]
    exact Set.mem_univ _
  obtain ⟨γ, a, c, hγ, hz, h0, ht', he⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  refine ⟨mem_flowDomain.mpr ht, (flowOf_apply _ _ _).trans (he.trans ?_)⟩
  simpa only [sub_zero] using
    eq_mk_of_isMIntegralCurveOn_comp_proj hc hγ isPreconnected_Ioo h0 hz ht'

/-- The time-`t` map of the Hamiltonian flow of `g ∘ proj` fixes a point over `b` exactly when
`t dg_b` belongs to the lattice there. This works on a base with boundary and
uses `dg_b = 0` at points of nondifferentiability. -/
theorem flowOf_hamiltonianVectorField_comp_proj_eq_iff {b : B} (g : B → ℝ)
    {y : TorusBundle Λ hc.isSmoothLatticeFamily}
    (hy : proj hc.isSmoothLatticeFamily y = b) (t : ℝ) :
    let hΛ := hc.isSmoothLatticeFamily
    letI := hΛ.finite b
    flowOf ((symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ)) t y = y ↔
      t • mvfderiv I g b ∈ Λ b := by
  intro hΛ
  have := hΛ.finite b
  obtain ⟨⟨x, p⟩, rfl⟩ := mk_surjective hΛ y
  rw [proj_mk] at hy
  change x = b at hy
  subst x
  refine (Eq.congr_left (flowOf_hamiltonianVectorField_comp_proj_mk hc g _ t).2).trans <|
    (mk_mk_eq_mk_mk_iff hΛ).trans ?_
  -- Read the displacement in the cotangent space where the lattice lives.
  have h (q : TangentSpace I b →L[ℝ] ℝ) : p - q - p ∈ Λ b ↔ q ∈ Λ b := by
    rw [sub_right_comm, sub_self, zero_sub, neg_mem_iff]
  exact h _

end Projection

variable [Finite ι]

/-- A `C^n` symplectomorphism over the base with `n ≠ 0` transports the fixed-point criterion.
No fibration data on `ρ` or boundary assumptions on either model are needed. Where `g` has no
derivative, the pullback field vanishes along the fibre, in agreement with `dg_b = 0`. -/
theorem flowOf_hamiltonianVectorField_comp_apply_eq_iff
    {F H' M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] {σ : SmoothTwoForm J M} {ρ : M → B}
    {n : ℕ∞ω} {Ψ : TorusBundle Λ hc.isSmoothLatticeFamily ≃ₘ^n⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), J⟯ M}
    (hn : n ≠ 0)
    (hΨρ : ∀ y, ρ (Ψ y) = proj hc.isSmoothLatticeFamily y)
    (hΨσ : (symplecticForm hc.isSmoothLatticeFamily hc).IsSymplectomorphism σ Ψ)
    {b : B} (g : B → ℝ)
    {y : TorusBundle Λ hc.isSmoothLatticeFamily}
    (hy : proj hc.isSmoothLatticeFamily y = b) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ ρ)) t (Ψ y) = Ψ y ↔ t • mvfderiv I g b ∈ Λ b := by
  have : T2Space B := by
    let s := Ψ ∘ mk hc.isSmoothLatticeFamily ∘ zeroSection (E →L[ℝ] ℝ)
      (fun b : B ↦ TangentSpace I b →L[ℝ] ℝ)
    have hs : Function.LeftInverse ρ s := fun b ↦ (hΨρ _).trans (proj_mk _ _)
    exact T2Space.of_injective_continuous hs.injective <|
      Ψ.continuous.comp ((continuous_mk _).comp (Trivialization.continuous_zeroSection ℝ))
  let hΛ := hc.isSmoothLatticeFamily
  have hcomp : (g ∘ ρ) ∘ Ψ = g ∘ proj hΛ := funext fun x ↦ congrArg g (hΨρ x)
  have hXY := hΨσ.mfderiv_hamiltonianVectorField_comp hn (g ∘ ρ)
  rw [hcomp] at hXY
  obtain ⟨z, rfl⟩ := mk_surjective hΛ y
  obtain ⟨ht, he⟩ := flowOf_hamiltonianVectorField_comp_proj_mk hc g z t
  have ht' := (Ψ.mem_flowDomain_apply_iff hn hXY).2 ht
  obtain ⟨γ, a, c, hγ, hy₀, h0, htc, heγ⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.mp ht')
  -- Pull the selected solution back to the torus bundle, where uniqueness is known.
  have hδ := hγ.map_of_mfderiv_eq (fun _ _ ↦ Ψ.symm.mdifferentiable hn _)
    (fun _ _ ↦ Ψ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn hXY _)
  have hδ₀ : (Ψ.symm ∘ γ) 0 = mk hΛ z :=
    (congrArg Ψ.symm hy₀).trans (Ψ.symm_apply_apply _)
  have hδt := eq_mk_of_isMIntegralCurveOn_comp_proj hc hδ isPreconnected_Ioo h0 hδ₀ htc
  rw [sub_zero] at hδt
  refine Iff.trans ?_ (flowOf_hamiltonianVectorField_comp_proj_eq_iff hc g hy t)
  rw [flowOf_apply, heγ, he, ← Ψ.symm.injective.eq_iff, Diffeomorph.coe_toEquiv,
    Ψ.symm_apply_apply]
  exact Eq.congr_left hδt

variable [T2Space B] {κ : Type*} [Finite κ]
  {Λ' : ∀ x : B, AddSubgroup (TangentSpace I x →L[ℝ] ℝ)}
  (hc' : IsClosedLatticeFamily κ Λ')

/-- **Torus bundles classify closed lattice families.** The torus bundles `T*B/Λ` and `T*B/Λ'` of
two closed lattice families admit a `C^n` symplectomorphism over `B`, for a given `n ≠ 0`, exactly
when `Λ = Λ'`. Such a map transports the time-one fixed-point criterion for lattice membership.
This works with different frame index types and with a base model with boundary. -/
theorem exists_diffeomorph_iff_eq {n : ℕ∞ω} (hn : n ≠ 0) :
    let hΛ := hc.isSmoothLatticeFamily
    let hΛ' := hc'.isSmoothLatticeFamily
    (∃ Ψ : TorusBundle Λ hΛ ≃ₘ^n⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯
          TorusBundle Λ' hΛ',
        (∀ y, proj hΛ' (Ψ y) = proj hΛ y) ∧
          (symplecticForm hΛ hc).IsSymplectomorphism (symplecticForm hΛ' hc') Ψ) ↔
      Λ = Λ' := by
  intro hΛ hΛ'
  refine ⟨fun ⟨Ψ, hΨπ, hΨσ⟩ ↦ funext fun b ↦ AddSubgroup.ext fun β ↦ ?_, ?_⟩
  · obtain ⟨g, -, hg⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) b (0 : ℝ) β
    have hp : proj hΛ (mk hΛ ⟨b, 0⟩) = b := proj_mk hΛ _
    have hfix := (flowOf_hamiltonianVectorField_comp_apply_eq_iff hc hn hΨπ hΨσ g hp 1).symm.trans
      (flowOf_hamiltonianVectorField_comp_proj_eq_iff hc' g ((hΨπ _).trans hp) 1)
    rw [one_smul, hg] at hfix
    exact hfix
  rintro rfl
  exact exists_diffeomorph_of_same_lattice hc hc' n

end TorusBundle

end CotangentBundle

end TauCeti
