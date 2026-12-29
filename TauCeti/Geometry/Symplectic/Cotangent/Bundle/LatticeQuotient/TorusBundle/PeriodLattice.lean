/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lattice
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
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
(`TauCeti.CotangentBundle.isMIntegralCurve_hamiltonianVectorField_comp_proj`). If `g` is
differentiable at `x`, the quotient map carries this line to an integral curve on `T*B/Λ`.
The vertical flow comparison `IsLagrangianFibration.flowOf_hamiltonianVectorField_comp_eq`
identifies this trajectory with the flow of a smooth representative of `dg_x`. When the base
model is boundaryless, a covector `β` at `b` acts on the fibre by `[b, p] ↦ [b, p - β]`
(`TauCeti.CotangentBundle.TorusBundle.coe_fiberAction_mk`), which fixes a point exactly when
`β ∈ Λ_b` (`TauCeti.CotangentBundle.TorusBundle.mk_mk_eq_mk_mk_iff`).

## Main results

* `TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_proj_mk`: the
  Hamiltonian flow of `g ∘ proj` on `T*B/Λ` exists for all time from `[x, p]` and sends it to
  `[x, p - t dg_x]` when `g` is differentiable at `x`.
* `TauCeti.CotangentBundle.TorusBundle.flowOf_hamiltonianVectorField_comp_proj_eq_iff`: this flow
  fixes a class over `x` at time `t` exactly when `t dg_x ∈ Λ x`. The same criterion holds after
  a fibrewise symplectomorphism to another regular Lagrangian torus fibration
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

private theorem isMIntegralCurve_hamiltonianVectorField_comp_proj_mk {g : B → ℝ}
    (z : CotangentBundle I B) (hg : MDifferentiableAt I 𝓘(ℝ) g z.proj) :
    let hΛ := hc.isSmoothLatticeFamily
    letI := hΛ.finite z.proj
    IsMIntegralCurve (fun s : ℝ ↦ mk hΛ ⟨z.proj, z.snd - s • mvfderiv I g z.proj⟩)
      ((symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ)) := by
  intro hΛ
  have := hΛ.finite z.proj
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

/-- **Hamiltonian flows of functions on the base of `T*B/Λ`.** If `g` is differentiable at `x`, the
Hamiltonian flow of `g ∘ proj` for the descended symplectic form is defined at every time `t`
from the class of a covector `p` over `x` and moves it to the class of `p - t dg_x`. -/
theorem flowOf_hamiltonianVectorField_comp_proj_mk {g : B → ℝ} (z : CotangentBundle I B)
    (hg : MDifferentiableAt I 𝓘(ℝ) g z.proj) (t : ℝ) :
    let hΛ := hc.isSmoothLatticeFamily
    letI := hΛ.finite z.proj
    (t, mk hΛ z) ∈ flowDomain ((symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ)) ∧
      flowOf ((symplecticForm hΛ hc).hamiltonianVectorField (g ∘ proj hΛ)) t (mk hΛ z) =
        mk hΛ ⟨z.proj, z.snd - t • mvfderiv I g z.proj⟩ := by
  intro hΛ
  have := hΛ.finite z.proj
  refine ⟨mem_flowDomain.mpr ?_, ?_⟩
  · have hγ := isMIntegralCurve_hamiltonianVectorField_comp_proj_mk hc z hg
    rw [hγ.maximalIntegralCurveInterval_eq_univ (by simp)]
    exact Set.mem_univ _
  -- Compare with a smooth pullback to identify the maximal flow without regularity near `z.proj`.
  obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) z.proj 0 (mvfderiv I g z.proj)
  have hπ := isLagrangianTorusFibration_proj hΛ hc
  rw [hπ.flowOf_hamiltonianVectorField_comp_eq (g' := f) (by rw [proj_mk]; exact hg)
    (f.contMDiff.mdifferentiableAt (by simp)) (by rw [proj_mk]; exact hf.symm)]
  have hγ := isMIntegralCurve_hamiltonianVectorField_comp_proj_mk hc z
    (f.contMDiff.mdifferentiableAt (by simp))
  have hσ := (isSymplectic_symplecticForm hΛ hc).isNondegenerate
  simpa only [zero_smul, sub_zero, hf] using hγ.flowOf_eq (fun _ ↦
    SmoothTwoForm.contMDiffAt_hamiltonianVectorField_of_isInvertible (by simp)
      (hσ.isInvertible_flat _) ((f.contMDiff.comp (contMDiff_proj hΛ)).of_le (by simp) _)) t

/-- The time-`t` map of the Hamiltonian flow of `g ∘ proj` fixes a point over `b` exactly when
`t dg_b` belongs to the lattice there. This tests periods even on a base with boundary. -/
theorem flowOf_hamiltonianVectorField_comp_proj_eq_iff {b : B} {g : B → ℝ}
    (hg : MDifferentiableAt I 𝓘(ℝ) g b) {y : TorusBundle Λ hc.isSmoothLatticeFamily}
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
  refine (Eq.congr_left (flowOf_hamiltonianVectorField_comp_proj_mk hc _ hg t).2).trans <|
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
    (flowOf_hamiltonianVectorField_comp_proj_mk hc _ (g.contMDiff.mdifferentiableAt (by simp)) 1).2,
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
  have hfix := flowOf_hamiltonianVectorField_comp_proj_eq_iff hc
    (g.contMDiff.mdifferentiableAt (by simp)) hp 1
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

/-- A symplectomorphism over the base transports the fixed-point criterion to any regular
Lagrangian torus fibration. Neither model needs to be boundaryless. -/
theorem flowOf_hamiltonianVectorField_comp_apply_eq_iff
    {F H' M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [T2Space M] {σ : SmoothTwoForm J M} {hσ : σ.IsNondegenerate} {ρ : M → B}
    (h : hσ.IsLagrangianTorusFibration I ρ)
    {Ψ : TorusBundle Λ hc.isSmoothLatticeFamily ≃ₘ⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), J⟯ M}
    (hΨρ : ∀ y, ρ (Ψ y) = proj hc.isSmoothLatticeFamily y)
    (hΨσ : SmoothForm.mpullback Ψ Ψ.contMDiff σ = symplecticForm hc.isSmoothLatticeFamily hc)
    {b : B} {g : B → ℝ} (hg : MDifferentiableAt I 𝓘(ℝ) g b)
    {y : TorusBundle Λ hc.isSmoothLatticeFamily}
    (hy : proj hc.isSmoothLatticeFamily y = b) (t : ℝ) :
    flowOf (σ.hamiltonianVectorField (g ∘ ρ)) t (Ψ y) = Ψ y ↔ t • mvfderiv I g b ∈ Λ b := by
  have := h.t2Space_base
  have : FiniteDimensional ℝ F :=
    ((Ψ.symm.isLocalDiffeomorph (Ψ y)).finiteDimensional_iff (by simp)).2 inferInstance
  -- Choose a smooth representative so the two Hamiltonian vector fields are related globally.
  obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) b 0 (mvfderiv I g b)
  have hρy := (hΨρ y).trans hy
  rw [h.flowOf_hamiltonianVectorField_comp_eq (g' := f) (by rw [hρy]; exact hg)
    (f.contMDiff.mdifferentiableAt (by simp)) (by rw [hρy]; exact hf.symm), ← hf]
  refine Iff.trans ?_ (flowOf_hamiltonianVectorField_comp_proj_eq_iff hc
    (f.contMDiff.mdifferentiableAt (by simp)) hy t)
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
    have hd := g.contMDiff.mdifferentiableAt (x := b) (by simp)
    have hfix := (flowOf_hamiltonianVectorField_comp_apply_eq_iff hc
      (isLagrangianTorusFibration_proj hΛ' hc') hΨπ hΨσ hd hp 1).symm.trans
        (flowOf_hamiltonianVectorField_comp_proj_eq_iff hc' hd ((hΨπ _).trans hp) 1)
    rw [one_smul, hg] at hfix
    exact hfix
  rintro rfl
  exact exists_diffeomorph_of_same_lattice hc hc'

end TorusBundle

end CotangentBundle

end TauCeti
