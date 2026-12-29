/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lattice
import TauCeti.Geometry.Manifold.FiberBundle.Basic
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.VerticalFlow
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# The period lattice of the torus bundle `T*B/Λ` of a lattice family

Let `Λ x ≤ T*_x B` be a closed lattice family on a manifold `B`
(`TauCeti.CotangentBundle.IsClosedLatticeFamily`): near every point, `Λ` is the integer span of a
frame of one-forms which are closed there. No global frame is assumed, so `Λ` may have nontrivial
monodromy. Closedness gives smooth lattice frames
(`TauCeti.CotangentBundle.IsClosedLatticeFamily.isSmoothLatticeFamily`), and the frame at
a point supplies a finite index type there (`TauCeti.CotangentBundle.IsSmoothLatticeFamily.finite`).
With the form descended from the canonical form of `T*B`, the projection of the torus bundle
`T*B/Λ` to `B` is a regular Lagrangian torus fibration
(`TauCeti.CotangentBundle.TorusBundle.isLagrangianTorusFibration_proj`). When the base model
is boundaryless, this gives a period lattice `Λ'_b ⊆ T*_b B` at every point
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice`). This file
proves that it is the lattice family the bundle was built from:

`Λ'_b = Λ_b`

(`TauCeti.CotangentBundle.TorusBundle.periodLattice_eq`). So `T*B/Λ` is the torus bundle of its
own period lattice. This is the general form, without a global frame, of
`TauCeti.CotangentBundle.LatticeQuotient.periodLattice_eq_closure`. For a base model with boundary,
the same lattice can be read off from fixed points of the time-one maps of vertical Hamiltonian
flows. A symplectomorphism over `B` conjugates these flows. This identifies the lattice family
even when the generic period lattice construction is unavailable
(`TauCeti.CotangentBundle.TorusBundle.exists_diffeomorph_iff_eq`).

The proof computes the action of `T*_b B` on the fibre over `b`. On `T*B` the vertical line
`t ↦ (x, p - t dg_x)` is an integral curve of the Hamiltonian vector field of `g ∘ π`
(`TauCeti.CotangentBundle.isMIntegralCurve_hamiltonianVectorField_comp_proj`). This line projects
to an integral curve on `T*B/Λ`. Every solution stays in its initial fibre. There the field agrees
with the one obtained from a smooth function with the same differential at `x`, so uniqueness
for the smooth field identifies every solution with the projected line. If `g` has no derivative
at `x`, Lean sets `dg_x = 0`. Pulling back through the quotient map shows that the Hamiltonian
field vanishes throughout the fibre in this case.

The unconditional chain rule for local diffeomorphisms identifies the Hamiltonian fields under
a symplectomorphism over `B`. Pulling a solution back by its inverse reduces uniqueness to the
same calculation on `T*B/Λ`, without any fibration hypothesis on the target projection.

For a boundaryless base model, a covector `β` at `b` acts on the fibre by `[b, p] ↦ [b, p - β]`
(`TauCeti.CotangentBundle.TorusBundle.coe_fiberAction_mk`), which fixes a point exactly when
`β ∈ Λ_b` (`TauCeti.CotangentBundle.TorusBundle.mk_mk_eq_mk_mk_iff`).

## Main results

* `TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_proj_mk`: the
  Hamiltonian flow of `g ∘ proj` on `T*B/Λ` exists for all time from `[x, p]` and sends it to
  `[x, p - t dg_x]` for any `g`, with `dg_x = 0` at points of nondifferentiability.
* `TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_proj_eq_iff`: this flow
  fixes a class over `x` at time `t` exactly when `t dg_x ∈ Λ x`. The same criterion holds after
  any symplectomorphism over the base
  (`TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_apply_eq_iff`).
* `TauCeti.CotangentBundle.TorusBundle.coe_fiberAction_mk`: a covector `β` at `b` acts on the
  fibre over `b` by `[b, p] ↦ [b, p - β]`.
* `TauCeti.CotangentBundle.TorusBundle.mem_periodLattice_iff`,
  `TauCeti.CotangentBundle.TorusBundle.periodLattice_eq`: the period lattice of `T*B/Λ → B` at `b`
  is `Λ_b`.
* `TauCeti.CotangentBundle.TorusBundle.exists_diffeomorph_iff_eq`: the torus bundles of two closed
  lattice families are symplectomorphic over `B` exactly when the families are equal. Their local
  frames may have different index types, and the base model may have boundary.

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

-- Differentiability on the quotient would pull back to the cotangent bundle, where it
-- descends through the bundle projection even over a boundary point.
private theorem not_mdifferentiableAt_comp_proj {g : B → ℝ} {b : B}
    (hg : ¬ MDifferentiableAt I 𝓘(ℝ) g b) {y : TorusBundle Λ hc.isSmoothLatticeFamily}
    (hy : proj hc.isSmoothLatticeFamily y = b) :
    letI := hc.isSmoothLatticeFamily.finite b
    ¬ MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) (g ∘ proj hc.isSmoothLatticeFamily) y := by
  have := hc.isSmoothLatticeFamily.finite b
  obtain ⟨z, rfl⟩ := mk_surjective _ y
  rw [proj_mk] at hy
  intro hd
  have hp := hd.comp z ((contMDiff_mk hc.isSmoothLatticeFamily).mdifferentiableAt (by simp))
  rw [Function.comp_assoc, proj_comp_mk, mdifferentiableAt_comp_proj_iff, hy] at hp
  exact hg hp

private theorem isMIntegralCurve_hamiltonianVectorField_comp_proj_mk (g : B → ℝ)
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
      (not_mdifferentiableAt_comp_proj hc hg (proj_mk hΛ _))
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

-- An arbitrary solution stays in one fibre. Compare it there with the explicit solution for a
-- smooth representative of the differential, which is zero where the function has no derivative.
private theorem eq_mk_of_isMIntegralCurveOn_comp_proj [Finite ι] {g : B → ℝ}
    {γ : ℝ → TorusBundle Λ hc.isSmoothLatticeFamily} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ ((symplecticForm hc.isSmoothLatticeFamily hc).hamiltonianVectorField
      (g ∘ proj hc.isSmoothLatticeFamily)) s) (hs : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    {z : CotangentBundle I B} (hz : γ 0 = mk hc.isSmoothLatticeFamily z) {t : ℝ} (ht : t ∈ s) :
    γ t = mk hc.isSmoothLatticeFamily ⟨z.proj, z.snd - t • mvfderiv I g z.proj⟩ := by
  let hΛ := hc.isSmoothLatticeFamily
  have hπ := isLagrangianTorusFibration_proj hΛ hc
  obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) z.proj 0 (mvfderiv I g z.proj)
  have hγf : IsMIntegralCurveOn γ
      ((symplecticForm hΛ hc).hamiltonianVectorField (f ∘ proj hΛ)) s := by
    intro u hu
    have hy : proj hΛ (γ u) = z.proj :=
      (hπ.apply_eq_of_isMIntegralCurveOn_hamiltonianVectorField_comp hγ hs h0 hu).trans
        ((congrArg (proj hΛ) hz).trans (proj_mk hΛ z))
    have he : (symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ) (γ u) =
        (symplecticForm hΛ hc).hamiltonianVectorField (f ∘ proj hΛ) (γ u) := by
      apply SmoothTwoForm.hamiltonianVectorField_eq_of_mvfderiv_eq
      have hp := (contMDiff_proj hΛ).mdifferentiableAt (x := γ u) (by simp)
      have hfg : mvfderiv I f (proj hΛ (γ u)) = mvfderiv I g (proj hΛ (γ u)) := by rw [hy, hf]
      rw [mvfderiv_comp _ (f.contMDiff.mdifferentiableAt (by simp)) hp, hfg]
      by_cases hg : MDifferentiableAt I 𝓘(ℝ) g (proj hΛ (γ u))
      · exact mvfderiv_comp _ hg hp
      rw [mvfderiv_zero_of_not_mdifferentiableAt (not_mdifferentiableAt_comp_proj hc hg rfl),
        mvfderiv_zero_of_not_mdifferentiableAt hg, ContinuousLinearMap.zero_comp]
    rw [← he]
    exact hγ u hu
  have hδ := isMIntegralCurve_hamiltonianVectorField_comp_proj_mk hc f z
  rw [← hf]
  exact hγf.eqOn_of_isPreconnected (hδ.isMIntegralCurveOn s) hs h0
    (fun _ _ ↦ hπ.contMDiff_hamiltonianVectorField_comp (f.contMDiff.of_le (by simp)) _)
    (by simpa only [zero_smul, sub_zero] using hz) ht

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
  exact ⟨mem_flowDomain.mpr ht, (flowOf_apply _ _ _).trans <|
    he.trans (eq_mk_of_isMIntegralCurveOn_comp_proj hc hγ isPreconnected_Ioo h0 hz ht')⟩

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

variable [I.Boundaryless]

/-- **The action of `T*_b B` on a fibre of `T*B/Λ`.** A covector `β` at `b` acts on the fibre of
`T*B/Λ → B` over `b` by `[b, p] ↦ [b, p - β]`: this is the time-one map of the Hamiltonian flow of
`g ∘ proj` for any function `g` with `mvfderiv I g b = β`. -/
@[simp]
theorem coe_fiberAction_mk {b : B} (β p : E →L[ℝ] ℝ) :
    let hΛ := hc.isSmoothLatticeFamily
    letI := hΛ.finite b
    ((isLagrangianTorusFibration_proj hΛ hc).fiberAction
        (isSymplectic_symplecticForm hΛ hc).isClosed b β ⟨mk hΛ ⟨b, p⟩, proj_mk hΛ _⟩ :
          TorusBundle Λ hΛ) =
      mk hΛ ⟨b, p - β⟩ := by
  intro hΛ
  have := hΛ.finite b
  obtain ⟨g, -, hgβ⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) b (0 : ℝ) β
  rw [(isLagrangianTorusFibration_proj hΛ hc).coe_fiberAction_eq_flowOf _ b hgβ,
    (flowOf_hamiltonianVectorField_comp_proj_mk hc g _ 1).2,
    one_smul]
  exact congrArg (fun q : E →L[ℝ] ℝ ↦ mk hΛ ⟨b, p - q⟩) hgβ

/-- **The period lattice of `T*B/Λ` is `Λ`.** A covector at `b` lies in the period lattice of the
fibration `T*B/Λ → B` exactly when it lies in `Λ_b`. -/
theorem mem_periodLattice_iff (b : B) {β : E →L[ℝ] ℝ} :
    let hΛ := hc.isSmoothLatticeFamily
    letI := hΛ.finite b
    β ∈ (isLagrangianTorusFibration_proj hΛ hc).periodLattice
        (isSymplectic_symplecticForm hΛ hc).isClosed b ↔ β ∈ Λ b := by
  intro hΛ
  have := hΛ.finite b
  obtain ⟨g, -, hg⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) b (0 : ℝ) β
  have hp : proj hΛ (mk hΛ ⟨b, 0⟩) = b := proj_mk hΛ _
  rw [(isLagrangianTorusFibration_proj hΛ hc).mem_periodLattice_iff_flowOf_eq _ b hg ⟨_, hp⟩]
  have hfix := flowOf_hamiltonianVectorField_comp_proj_eq_iff hc g hp 1
  rw [one_smul, hg] at hfix
  exact hfix

/-- **The period lattice of `T*B/Λ` is `Λ`**: the torus bundle of a closed lattice family is the
torus bundle of its own period lattice. -/
@[simp]
theorem periodLattice_eq (b : B) :
    let hΛ := hc.isSmoothLatticeFamily
    letI := hΛ.finite b
    (isLagrangianTorusFibration_proj hΛ hc).periodLattice
        (isSymplectic_symplecticForm hΛ hc).isClosed b = Λ b :=
  AddSubgroup.ext fun _ ↦ mem_periodLattice_iff hc b

end Projection

variable [Finite ι]

/-- A symplectomorphism over the base transports the fixed-point criterion. No fibration data
on `ρ` or boundary assumptions on either model are needed. Where `g` has no derivative, the
pullback field vanishes along the fibre, in agreement with `dg_b = 0`. -/
theorem flowOf_hamiltonianVectorField_comp_apply_eq_iff
    {F H' M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] {σ : SmoothTwoForm J M} {ρ : M → B}
    {Ψ : TorusBundle Λ hc.isSmoothLatticeFamily ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), J⟯ M}
    (hΨρ : ∀ y, ρ (Ψ y) = proj hc.isSmoothLatticeFamily y)
    (hΨσ : SmoothForm.mpullback Ψ Ψ.contMDiff σ = symplecticForm hc.isSmoothLatticeFamily hc)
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
  have : FiniteDimensional ℝ F :=
    ((Ψ.symm.isLocalDiffeomorph (Ψ y)).finiteDimensional_iff (by simp)).2 inferInstance
  let hΛ := hc.isSmoothLatticeFamily
  have hω := (isSymplectic_symplecticForm hΛ hc).isNondegenerate
  have hσ : σ.IsNondegenerate := (Ψ.isLocalDiffeomorph.isNondegenerate_mpullback_iff
    Ψ.surjective).1 (by rw [hΨσ]; exact hω)
  have hcomp : g ∘ proj hΛ = (g ∘ ρ) ∘ Ψ := funext fun x ↦ congrArg g (hΨρ x).symm
  -- The local diffeomorphism chain rule also covers nondifferentiable Hamiltonians.
  have hXY (x : TorusBundle Λ hΛ) :
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J Ψ x
        ((symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ) x) =
      σ.hamiltonianVectorField (g ∘ ρ) (Ψ x) := by
    refine hω.map_hamiltonianVectorField_of_eval₂ hσ
      ((Ψ.isLocalDiffeomorph.isInvertible_mfderiv (by simp) x).surjective _)
      (fun u v ↦ by rw [← hΨσ, SmoothForm.eval₂_mpullback Ψ Ψ.contMDiff]) ?_
    intro u
    rw [hcomp, (Ψ.isLocalDiffeomorph x).mvfderiv_comp (by simp), ContinuousLinearMap.comp_apply]
  obtain ⟨z, rfl⟩ := mk_surjective hΛ y
  obtain ⟨ht, he⟩ := flowOf_hamiltonianVectorField_comp_proj_mk hc g z t
  have ht' := (Ψ.mem_flowDomain_apply_iff (by simp) hXY).2 ht
  obtain ⟨γ, a, c, hγ, hy₀, h0, htc, heγ⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.mp ht')
  -- Pull the selected solution back to the torus bundle, where uniqueness is known.
  have hδ := hγ.map_of_mfderiv_eq (fun _ _ ↦ Ψ.symm.mdifferentiable (by simp) _)
    (fun _ _ ↦ Ψ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq (by simp) hXY _)
  have hδ₀ : (Ψ.symm ∘ γ) 0 = mk hΛ z :=
    (congrArg Ψ.symm hy₀).trans (Ψ.symm_apply_apply _)
  have hδt := eq_mk_of_isMIntegralCurveOn_comp_proj hc hδ isPreconnected_Ioo h0 hδ₀ htc
  refine Iff.trans ?_ (flowOf_hamiltonianVectorField_comp_proj_eq_iff hc g hy t)
  rw [flowOf_apply, heγ, he, ← Ψ.symm.injective.eq_iff, Diffeomorph.coe_toEquiv,
    Ψ.symm_apply_apply]
  exact Eq.congr_left hδt

variable [T2Space B] {κ : Type*} [Finite κ]
  {Λ' : ∀ x : B, AddSubgroup (TangentSpace I x →L[ℝ] ℝ)}
  (hc' : IsClosedLatticeFamily κ Λ')

/-- **Torus bundles classify closed lattice families.** The torus bundles `T*B/Λ` and `T*B/Λ'` of
two closed lattice families are symplectomorphic over `B` exactly when `Λ = Λ'`: a fibrewise
symplectomorphism transports the time-one fixed-point criterion for lattice membership. This
works with different frame index types and with a base model with boundary. -/
theorem exists_diffeomorph_iff_eq :
    let hΛ := hc.isSmoothLatticeFamily
    let hΛ' := hc'.isSmoothLatticeFamily
    (∃ Ψ : TorusBundle Λ hΛ ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯
          TorusBundle Λ' hΛ',
        (∀ y, proj hΛ' (Ψ y) = proj hΛ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff (symplecticForm hΛ' hc') = symplecticForm hΛ hc) ↔
      Λ = Λ' := by
  intro hΛ hΛ'
  refine ⟨fun ⟨Ψ, hΨπ, hΨσ⟩ ↦ funext fun b ↦ AddSubgroup.ext fun β ↦ ?_, ?_⟩
  · obtain ⟨g, -, hg⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) b (0 : ℝ) β
    have hp : proj hΛ (mk hΛ ⟨b, 0⟩) = b := proj_mk hΛ _
    have hfix := (flowOf_hamiltonianVectorField_comp_apply_eq_iff hc hΨπ hΨσ g hp 1).symm.trans
      (flowOf_hamiltonianVectorField_comp_proj_eq_iff hc' g ((hΨπ _).trans hp) 1)
    rw [one_smul, hg] at hfix
    exact hfix
  rintro rfl
  exact exists_diffeomorph_of_same_lattice hc hc'

end TorusBundle

end CotangentBundle

end TauCeti
