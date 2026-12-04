/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.TorusBundle.PeriodLattice
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.CechClass
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Naturality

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
  [IsManifold J ∞ B] [T2Space B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)
  {ι : Type*} [Finite ι] {Λ : ∀ b : B, AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}
  (hΛ : IsSmoothLatticeFamily ι Λ) (hc : IsClosedLatticeFamily ι Λ)

/-- **A torus bundle model of `π` is the torus bundle of its period lattice.** If a diffeomorphism
`T*B/Λ ≃ M` over `B` pulls `σ` back to the symplectic form of `T*B/Λ`, then `Λ` is the period
lattice of `π`: a fibrewise symplectomorphism preserves period lattices, and the period lattice of
`T*B/Λ` is `Λ`. -/
theorem eq_periodLatticeFamily_of_torusBundle
    {Ψ : TorusBundle Λ hΛ ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M}
    (hΨπ : ∀ y, π (Ψ y) = TorusBundle.proj hΛ y)
    (hΨσ : SmoothForm.mpullback Ψ Ψ.contMDiff σ = TorusBundle.symplecticForm hΛ hc) (b : B) :
    Λ b = h.periodLatticeFamily hσc b :=
  (TorusBundle.periodLattice_eq hΛ hc b).symm.trans
    ((TorusBundle.isLagrangianTorusFibration_proj hΛ hc).periodLattice_eq_of_comp_eq
      (TorusBundle.isSymplectic_symplecticForm hΛ hc).isClosed hσc Ψ.contMDiff hΨσ
      (fun y ↦ (Ψ.isInvertible_mfderiv (x := y) (by simp)).surjective) (funext hΨπ) h
      Ψ.injective.injOn).symm

/-- **The torus bundle models of a regular Lagrangian torus fibration.** For a closed lattice
family `Λ` on `B`, there is a diffeomorphism `T*B/Λ ≃ M` over `B` pulling `σ` back to the
symplectic form of `T*B/Λ` exactly when `Λ` is the period lattice of `π` and the Lagrangian class
of `π` in `H¹(B; Z¹/Λ_π)` vanishes. -/
theorem exists_torusBundle_iff_eq_periodLatticeFamily_and_lagrangianClass_eq_zero :
    (∃ Ψ : TorusBundle Λ hΛ ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = TorusBundle.proj hΛ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ = TorusBundle.symplecticForm hΛ hc) ↔
      (∀ b, Λ b = h.periodLatticeFamily hσc b) ∧ h.lagrangianClass hσc = 0 := by
  rw [← h.exists_isLagrangianMap_iff_lagrangianClass_eq_zero hσc]
  refine ⟨fun ⟨Ψ, hΨπ, hΨσ⟩ ↦ ?_, fun ⟨hΛπ, s, hsm, hs, hL⟩ ↦ ?_⟩
  · have hΛπ := h.eq_periodLatticeFamily_of_torusBundle hσc hΛ hc hΨπ hΨσ
    obtain ⟨s, hsm, hs, hsσ⟩ :=
      (h.exists_lagrangian_section_iff_torusBundle hσc hΛ hΛπ hc).2 ⟨Ψ, hΨπ, hΨσ⟩
    exact ⟨hΛπ, s, hsm, hs, (h.isLagrangianMap_iff_mpullback_eq_zero hs hsm).2 hsσ⟩
  · exact (h.exists_lagrangian_section_iff_torusBundle hσc hΛ hΛπ hc).1
      ⟨s, hsm, hs, (h.isLagrangianMap_iff_mpullback_eq_zero hs hsm).1 hL⟩

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
