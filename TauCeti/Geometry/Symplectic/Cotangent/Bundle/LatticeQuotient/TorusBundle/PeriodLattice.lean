/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.VerticalFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lattice
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-!
# The period lattice of the torus bundle `T*B/Λ` of a lattice family

Let `B` be a smooth Hausdorff manifold with finite-dimensional boundaryless model, and `Λ` a
closed lattice family on `B` (`TauCeti.CotangentBundle.IsClosedLatticeFamily`). Near every point,
`Λ` is the integer span of a frame of closed one-forms. A frame at a point supplies a finite
index type there (`TauCeti.CotangentBundle.IsSmoothLatticeFamily.finite`). No global frame is
assumed, so `Λ` may have nontrivial monodromy.

With the form descended from the canonical form of `T*B`, the projection `T*B/Λ → B` is a regular
Lagrangian torus fibration (`TauCeti.CotangentBundle.TorusBundle.isLagrangianTorusFibration_proj`).
The vertical Hamiltonian flow computed in `TorusBundle.VerticalFlow` gives its fibre action and
period lattice:

* `TauCeti.CotangentBundle.TorusBundle.coe_fiberAction_mk`: a covector `β` at `b` acts on the
  fibre over `b` by `[b, p] ↦ [b, p - β]`.
* `TauCeti.CotangentBundle.TorusBundle.mem_periodLattice_iff`,
  `TauCeti.CotangentBundle.TorusBundle.periodLattice_eq`: the period lattice at `b` is `Λ_b`.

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

variable [T2Space B] [I.Boundaryless]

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

end TorusBundle

end CotangentBundle

end TauCeti
