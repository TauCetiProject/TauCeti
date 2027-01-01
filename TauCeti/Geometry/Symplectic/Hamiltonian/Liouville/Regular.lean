/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable
public import TauCeti.Geometry.Symplectic.Lagrangian.Fibration
public import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# The regular part of an integrable system is a Lagrangian torus fibration

Let `F : M → ℝⁿ` be a completely integrable system on a `2n`-dimensional manifold with a
nondegenerate two-form `σ` (`TauCeti.SmoothTwoForm.IsIntegrableSystem`), and let `U ⊆ ℝⁿ` be an
open set of regular values of `F` over which the fibres of `F` are connected and `F` is proper.
Then `F`, restricted to the open set `F⁻¹(U)` and corestricted to `U`, is a regular Lagrangian
torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
for the restriction of `σ` to `F⁻¹(U)`
(`TauCeti.SmoothTwoForm.IsIntegrableSystem.isLagrangianTorusFibration_restrictPreimage`):

* it is a submersion, since every point over `U` is a regular point of `F`;
* its fibres are Lagrangian, since the integrals Poisson-commute and there are `n` of them
  (`TauCeti.SmoothTwoForm.IsIntegrableSystem.isLagrangian_ker_mfderiv`);
* it is proper with connected fibres by hypothesis.

Connected fibres are nonempty, so `U` lies in the image of `F`. Only properness of `F` over `U` is
assumed, not properness of `F` on the whole of `M`.

This is how integrable systems enter the global theory of Lagrangian torus fibrations: when `σ` is
moreover closed, so symplectic, the fibres over `U` are tori
(`IsLagrangianTorusFibration.nonempty_homeomorph_unitAddTorus`) carrying the fibrewise action of
`T*U` and its period lattice (`IsLagrangianTorusFibration.periodLattice`), whose transport around
loops in `U` is the monodromy of the system.

## Main results

* `TauCeti.SmoothTwoForm.IsIntegrableSystem.isLagrangianTorusFibration_restrictPreimage`: the
  restriction of an integrable system over an open set of regular values with connected fibres,
  over which it is proper, is a regular Lagrangian torus fibration.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 1.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsIntegrableSystem

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Fintype ι]
  {σ : SmoothTwoForm I M} {F : M → ι → ℝ}

/-- **The regular part of an integrable system is a regular Lagrangian torus fibration.** Let `F`
be an integrable system for a nondegenerate form `σ`, and let `U` be an open set of regular values
of `F` whose fibres are connected and over which `F` is proper. Then the restriction of `F` to the
open set `F⁻¹(U)`, as a map onto `U`, is a regular Lagrangian torus fibration for the restriction
of `σ` to `F⁻¹(U)`. -/
theorem isLagrangianTorusFibration_restrictPreimage (h : σ.IsIntegrableSystem F)
    (hσ : σ.IsNondegenerate) (U : Opens (ι → ℝ))
    (hreg : ∀ c ∈ U, IsRegularValue I 𝓘(ℝ, ι → ℝ) F c)
    (hconn : ∀ c ∈ U, IsConnected (F ⁻¹' {c}))
    (hprop : IsProperMap ((U : Set (ι → ℝ)).restrictPreimage F)) :
    (hσ.mpullback_subtype_val (U.comap ⟨F, h.contMDiff.continuous⟩)).IsLagrangianTorusFibration
      𝓘(ℝ, ι → ℝ) (fun x : U.comap ⟨F, h.contMDiff.continuous⟩ ↦ (⟨F x, x.property⟩ : U)) :=
  have hFreg (x : M) (hx : F x ∈ U) : IsRegularPoint I 𝓘(ℝ, ι → ℝ) F x :=
    (hreg (F x) hx).isRegularPoint rfl
  hσ.isLagrangianTorusFibration_restrictPreimage h.contMDiff.continuous U
    (fun x hx ↦ h.contMDiff.contMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv
      isOpen_univ (mem_univ x) (by simp) (isRegularPoint_iff.1 (hFreg x hx)))
    (fun x hx ↦ h.isLagrangian_ker_mfderiv hσ (hFreg x hx)) hprop hconn

end TauCeti.SmoothTwoForm.IsIntegrableSystem
