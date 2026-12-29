/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.PeriodLattice
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.CechClass

/-!
# Torus bundle models of a regular Lagrangian torus fibration

Let `σ` be a symplectic form on a boundaryless manifold `M` and let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
with period lattice `Λ_π` and Lagrangian class in `H¹(B; Z¹/Λ_π)`
(`IsLagrangianTorusFibration.lagrangianClass`). Every closed lattice family `Λ` on `B`
(`TauCeti.CotangentBundle.IsClosedLatticeFamily`) has a torus bundle `T*B/Λ`
(`TauCeti.CotangentBundle.TorusBundle`), a regular Lagrangian torus fibration for the form
descended from the canonical form of `T*B`. This file determines which of these torus bundles are
models of `π`, that is, symplectomorphic to `M` over `B`:

`T*B/Λ ≅ M` over `B` `↔` `Λ = Λ_π` and the Lagrangian class of `π` vanishes

(`exists_torusBundle_iff_eq_periodLatticeFamily_and_lagrangianClass_eq_zero`, in the namespace
`IsLagrangianTorusFibration`). The vanishing of the Lagrangian class identifies `π` with the torus
bundle of its own period lattice
(`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_lagrangianClass_eq_zero`); the point
here is that no other torus bundle can be a model. Indeed a fibrewise symplectomorphism preserves
the period lattice (`IsLagrangianTorusFibration.periodLattice_eq_of_comp_eq`), and the period
lattice of `T*B/Λ` is `Λ` (`TauCeti.CotangentBundle.TorusBundle.periodLattice_eq`), so a model
`T*B/Λ` of `π` has `Λ = Λ_π` (`IsLagrangianTorusFibration.eq_periodLatticeFamily_of_torusBundle`).

## Main results

* `IsLagrangianTorusFibration.eq_periodLatticeFamily_of_torusBundle`: if `T*B/Λ` is
  symplectomorphic to `M` over `B`, then `Λ` is the period lattice of `π`.
* `exists_torusBundle_iff_eq_periodLatticeFamily_and_lagrangianClass_eq_zero`, in the namespace
  `IsLagrangianTorusFibration`: `T*B/Λ` is symplectomorphic to `M` over `B` exactly when `Λ` is
  the period lattice of `π` and the Lagrangian class of `π` vanishes.

The declarations are in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the period lattice `Λ ⊂ T*B`, the torus bundle `T*B/Λ` and the Lagrangian
  class).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

open CotangentBundle

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless] [TopologicalSpace B] [ChartedSpace H' B]
  [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)
  {ι : Type*} [Finite ι] {Λ : ∀ b : B, AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}
  (hc : IsClosedLatticeFamily ι Λ)

omit [FiniteDimensional ℝ E] in
/-- **A torus bundle model of `π` is the torus bundle of its period lattice.** If a diffeomorphism
`T*B/Λ ≃ M` over `B` pulls `σ` back to the symplectic form of `T*B/Λ`, then `Λ` is the period
lattice of `π`. The inverse diffeomorphism supplies finite dimensionality of the model of `M`
at any point over `b`; the pullback identity implies that `σ` is closed. A fibrewise
symplectomorphism preserves period lattices, and the period lattice of `T*B/Λ` is `Λ`. -/
theorem eq_periodLatticeFamily_of_torusBundle
    {Ψ : TorusBundle Λ hc.isSmoothLatticeFamily ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M}
    (hΨπ : ∀ y, π (Ψ y) = TorusBundle.proj hc.isSmoothLatticeFamily y)
    (hΨσ : SmoothForm.mpullback Ψ Ψ.contMDiff σ =
      TorusBundle.symplecticForm hc.isSmoothLatticeFamily hc) (b : B) :
    letI := h.t2Space_base
    letI : FiniteDimensional ℝ E :=
      ((Ψ.symm.isLocalDiffeomorph (h.surjective b).choose).finiteDimensional_iff (by simp)).2
        inferInstance
    let hσc : σ.IsClosed := (Ψ.isLocalDiffeomorph.isClosed_mpullback_iff Ψ.surjective).1
      (hΨσ.symm ▸ (TorusBundle.isSymplectic_symplecticForm hc.isSmoothLatticeFamily hc).isClosed)
    Λ b = h.periodLatticeFamily hσc b := by
  intro hσc
  have := h.t2Space_base
  have : FiniteDimensional ℝ E :=
    ((Ψ.symm.isLocalDiffeomorph (h.surjective b).choose).finiteDimensional_iff (by simp)).2
      inferInstance
  have hΛ := TorusBundle.isLagrangianTorusFibration_proj hc.isSmoothLatticeFamily hc
  exact (TorusBundle.periodLattice_eq hc.isSmoothLatticeFamily hc b).symm.trans
    (hΛ.periodLattice_eq_of_diffeomorph hσc Ψ hΨσ (funext hΨπ) h b).symm

/-- **The torus bundle models of a regular Lagrangian torus fibration.** For a closed lattice
family `Λ` on `B`, there is a diffeomorphism `T*B/Λ ≃ M` over `B` pulling `σ` back to the
symplectic form of `T*B/Λ` exactly when `Λ` is the period lattice of `π` and the Lagrangian class
of `π` in `H¹(B; Z¹/Λ_π)` vanishes. -/
theorem exists_torusBundle_iff_eq_periodLatticeFamily_and_lagrangianClass_eq_zero :
    (∃ Ψ : TorusBundle Λ hc.isSmoothLatticeFamily ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = TorusBundle.proj hc.isSmoothLatticeFamily y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            TorusBundle.symplecticForm hc.isSmoothLatticeFamily hc) ↔
      (∀ b, Λ b = h.periodLatticeFamily hσc b) ∧ h.lagrangianClass hσc = 0 := by
  rw [← h.exists_isLagrangianMap_iff_lagrangianClass_eq_zero hσc]
  refine ⟨fun ⟨Ψ, hΨπ, hΨσ⟩ ↦ ?_, fun ⟨hΛπ, s, hsm, hs, hL⟩ ↦ ?_⟩
  · have hΛπ (b : B) : Λ b = h.periodLatticeFamily hσc b :=
      h.eq_periodLatticeFamily_of_torusBundle hc hΨπ hΨσ b
    obtain ⟨s, hsm, hs, hsσ⟩ :=
      (h.exists_lagrangian_section_iff_torusBundle hσc hc.isSmoothLatticeFamily hΛπ).2 ⟨Ψ, hΨπ, hΨσ⟩
    exact ⟨hΛπ, s, hsm, hs, (h.isLagrangianMap_iff_mpullback_eq_zero hs hsm).2 hsσ⟩
  · exact (h.exists_lagrangian_section_iff_torusBundle hσc hc.isSmoothLatticeFamily hΛπ).1
      ⟨s, hsm, hs, (h.isLagrangianMap_iff_mpullback_eq_zero hs hsm).1 hL⟩

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
