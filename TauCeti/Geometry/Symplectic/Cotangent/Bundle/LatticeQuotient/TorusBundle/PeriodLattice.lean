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
to an integral curve on `T*B/Λ`. Where `g` is differentiable, the vertical flow comparison
`IsLagrangianFibration.flowOf_hamiltonianVectorField_comp_eq` identifies this trajectory with the
flow of a smooth representative of `dg_x`. Where `g` is not differentiable, Lean sets `dg_x = 0`.
Pulling back through the quotient map shows that the Hamiltonian field vanishes on the entire
fibre. Each integral curve stays in its fibre, so every such curve is constant there.

For a boundaryless base model, a covector `β` at `b` acts on the fibre by `[b, p] ↦ [b, p - β]`
(`TauCeti.CotangentBundle.TorusBundle.coe_fiberAction_mk`), which fixes a point exactly when
`β ∈ Λ_b` (`TauCeti.CotangentBundle.TorusBundle.mk_mk_eq_mk_mk_iff`).

## Main results

* `TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_proj_mk`: the
  Hamiltonian flow of `g ∘ proj` on `T*B/Λ` exists for all time from `[x, p]` and sends it to
  `[x, p - t dg_x]` for any `g`, with `dg_x = 0` at points of nondifferentiability.
* `TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_proj_eq_iff`: this flow
  fixes a class over `x` at time `t` exactly when `t dg_x ∈ Λ x`. The same criterion holds after
  a fibrewise symplectomorphism to a Lagrangian fibration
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

-- The identity and the comparison diffeomorphism both carry the bundle onto a Lagrangian
-- fibration. If the base function has no derivative at the given point, every integral
-- curve through its fibre has zero velocity.
private theorem flowOf_comp_eq_self_of_not_mdifferentiableAt [Finite ι]
    {F H' M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    {σ : SmoothTwoForm J M} {hσ : σ.IsNondegenerate} {ρ : M → B}
    (h : hσ.IsLagrangianFibration I ρ)
    {ψ : TorusBundle Λ hc.isSmoothLatticeFamily → M}
    (hψ : MDifferentiable (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) J ψ) (hs : Function.Surjective ψ)
    (hψρ : ∀ y, ρ (ψ y) = proj hc.isSmoothLatticeFamily y)
    {g : B → ℝ} {b : B} (hg : ¬ MDifferentiableAt I 𝓘(ℝ) g b) {x : M} (hx : ρ x = b) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ ρ)) t x = x := by
  have hzero (x' : M) (hx' : ρ x' = b) : σ.hamiltonianVectorField (g ∘ ρ) x' = 0 := by
    obtain ⟨y, rfl⟩ := hs x'
    apply σ.hamiltonianVectorField_eq_zero_of_not_mdifferentiableAt
    intro hd
    have hd' := hd.comp y (hψ y)
    rw [Function.comp_assoc, show ρ ∘ ψ = proj hc.isSmoothLatticeFamily from funext hψρ] at hd'
    exact not_mdifferentiableAt_comp_proj hc hg ((hψρ y).symm.trans hx') hd'
  -- The constant curve gives existence. To identify the selected value, consider any solution.
  have ht : t ∈ maximalIntegralCurveInterval (σ.hamiltonianVectorField (g ∘ ρ)) x := by
    rw [(isMIntegralCurve_const (hzero x hx)).maximalIntegralCurveInterval_eq_univ rfl]
    exact Set.mem_univ _
  obtain ⟨γ, a, c, hγ, hγx, h0, ht', he⟩ := exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  rw [flowOf_apply, he, ← hγx]
  refine hγ.apply_eq_of_mfderiv_apply_eq_zero (g := id) isPreconnected_Ioo
    (fun _ _ ↦ mdifferentiableAt_id) ?_ h0 ht'
  intro u hu
  rw [mfderiv_id, ContinuousLinearMap.id_apply]
  exact hzero _ ((h.apply_eq_of_isMIntegralCurveOn_hamiltonianVectorField_comp hγ
    isPreconnected_Ioo h0 hu).trans ((congrArg ρ hγx).trans hx))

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
  refine ⟨mem_flowDomain.mpr ?_, ?_⟩
  · have hγ := isMIntegralCurve_hamiltonianVectorField_comp_proj_mk hc g z
    rw [hγ.maximalIntegralCurveInterval_eq_univ (by simp)]
    exact Set.mem_univ _
  have hπ := isLagrangianTorusFibration_proj hΛ hc
  by_cases hg : MDifferentiableAt I 𝓘(ℝ) g z.proj
  case neg =>
    rw [mvfderiv_zero_of_not_mdifferentiableAt hg, smul_zero, sub_zero]
    exact flowOf_comp_eq_self_of_not_mdifferentiableAt hc hπ.toIsLagrangianFibration
      mdifferentiable_id Function.surjective_id (fun _ ↦ rfl) hg (proj_mk hΛ z) t
  -- Compare with a smooth pullback to identify the maximal flow without regularity near `z.proj`.
  obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) z.proj 0 (mvfderiv I g z.proj)
  rw [hπ.flowOf_hamiltonianVectorField_comp_eq (g' := f) (by rw [proj_mk]; exact hg)
    (f.contMDiff.mdifferentiableAt (by simp)) (by rw [proj_mk]; exact hf.symm)]
  have hγ := isMIntegralCurve_hamiltonianVectorField_comp_proj_mk hc f z
  have hσ := (isSymplectic_symplecticForm hΛ hc).isNondegenerate
  simpa only [zero_smul, sub_zero, hf] using hγ.flowOf_eq (fun _ ↦
    SmoothTwoForm.contMDiffAt_hamiltonianVectorField_of_isInvertible (by simp)
      (hσ.isInvertible_flat _) ((f.contMDiff.comp (contMDiff_proj hΛ)).of_le (by simp) _)) t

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

/-- A symplectomorphism over the base transports the fixed-point criterion to any
Lagrangian fibration. Neither model needs to be boundaryless. If `g` has no derivative
at `b`, the pullback field vanishes along the fibre, in agreement with `dg_b = 0`. -/
theorem flowOf_hamiltonianVectorField_comp_apply_eq_iff
    {F H' M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] {σ : SmoothTwoForm J M} {hσ : σ.IsNondegenerate} {ρ : M → B}
    (h : hσ.IsLagrangianFibration I ρ)
    {Ψ : TorusBundle Λ hc.isSmoothLatticeFamily ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), J⟯ M}
    (hΨρ : ∀ y, ρ (Ψ y) = proj hc.isSmoothLatticeFamily y)
    (hΨσ : SmoothForm.mpullback Ψ Ψ.contMDiff σ = symplecticForm hc.isSmoothLatticeFamily hc)
    {b : B} (g : B → ℝ)
    {y : TorusBundle Λ hc.isSmoothLatticeFamily}
    (hy : proj hc.isSmoothLatticeFamily y = b) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ ρ)) t (Ψ y) = Ψ y ↔ t • mvfderiv I g b ∈ Λ b := by
  have hρy := (hΨρ y).trans hy
  by_cases hg : MDifferentiableAt I 𝓘(ℝ) g b
  case neg =>
    rw [flowOf_comp_eq_self_of_not_mdifferentiableAt hc h
      (Ψ.mdifferentiable (by simp)) Ψ.surjective hΨρ hg hρy,
      mvfderiv_zero_of_not_mdifferentiableAt hg, smul_zero]
    exact iff_of_true rfl (zero_mem _)
  have : T2Space B := by
    let s := Ψ ∘ mk hc.isSmoothLatticeFamily ∘ zeroSection (E →L[ℝ] ℝ)
      (fun b : B ↦ TangentSpace I b →L[ℝ] ℝ)
    have hs : Function.LeftInverse ρ s := fun b ↦ (hΨρ _).trans (proj_mk _ _)
    exact T2Space.of_injective_continuous hs.injective <|
      Ψ.continuous.comp ((continuous_mk _).comp (Trivialization.continuous_zeroSection ℝ))
  have : FiniteDimensional ℝ F :=
    ((Ψ.symm.isLocalDiffeomorph (Ψ y)).finiteDimensional_iff (by simp)).2 inferInstance
  -- Choose a smooth representative so the two Hamiltonian vector fields are related globally.
  obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) b 0 (mvfderiv I g b)
  rw [h.flowOf_hamiltonianVectorField_comp_eq (g' := f) (by rw [hρy]; exact hg)
    (f.contMDiff.mdifferentiableAt (by simp)) (by rw [hρy]; exact hf.symm), ← hf]
  refine Iff.trans ?_ (flowOf_hamiltonianVectorField_comp_proj_eq_iff hc f hy t)
  have hΛ := (isSymplectic_symplecticForm hc.isSmoothLatticeFamily hc).isNondegenerate
  have hcomp : f ∘ proj hc.isSmoothLatticeFamily = (f ∘ ρ) ∘ Ψ :=
    funext fun x ↦ congrArg f (hΨρ x).symm
  rw [hcomp, ← Ψ.apply_flowOf (by simp)
    (h.contMDiff_hamiltonianVectorField_comp (f.contMDiff.of_le (by simp)))
    (fun x ↦ hΛ.mfderiv_hamiltonianVectorField_comp hσ Ψ.contMDiff hΨσ
      ((Ψ.isLocalDiffeomorph.isInvertible_mfderiv (by simp) x).surjective)
      ((f.contMDiff.comp h.contMDiff).mdifferentiableAt (by simp)))]
  exact Ψ.injective.eq_iff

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
    have hfix := (flowOf_hamiltonianVectorField_comp_apply_eq_iff hc
      (isLagrangianTorusFibration_proj hΛ' hc').toIsLagrangianFibration hΨπ hΨσ g hp 1).symm.trans
        (flowOf_hamiltonianVectorField_comp_proj_eq_iff hc' g ((hΨπ _).trans hp) 1)
    rw [one_smul, hg] at hfix
    exact hfix
  rintro rfl
  exact exists_diffeomorph_of_same_lattice hc hc'

end TorusBundle

end CotangentBundle

end TauCeti
