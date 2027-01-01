/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel

import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Comoment

/-!
# Momentum maps of abelian Lie algebras and Poisson-commuting functions

Two notions describe a family of conserved quantities on a manifold `M` with a two-form `σ`:

* a momentum map `μ : M → 𝔤*` of an infinitesimal action of a Lie algebra `𝔤`
  (`TauCeti.SmoothTwoForm.IsMomentMap`);
* a smooth tuple `F : M → (ι → ℝ)` of pairwise Poisson-commuting functions, the momentum map of the
  theory of integrable systems (`TauCeti.SmoothTwoForm.IsMomentumMap`).

For an abelian Lie algebra `𝔤` with a finite basis `b`, they correspond to each other:

* if the cocycle of `μ` vanishes, in particular if `μ` is equivariant, then the components
  `b.momentumMap μ` of `μ` in the basis `b` are a smooth tuple of Poisson-commuting functions
  (`TauCeti.SmoothTwoForm.IsMomentMap.isMomentumMap_momentumMap`);
* for a symplectic form on a finite-dimensional manifold, every smooth tuple `F` of
  Poisson-commuting functions arises in this way, from the action of `𝔤` in which `b i` acts by the
  Hamiltonian vector field of `F_i` (`TauCeti.SmoothTwoForm.IsMomentumMap.exists_isMomentMap`).
  For example, `𝔤` can be `ι → ℝ` with the zero bracket and its standard basis.

## References

* V. Guillemin, S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 26.
* Á. Pelayo and S. Vu Ngoc, *Symplectic theory of completely integrable Hamiltonian systems*,
  Bull. Amer. Math. Soc. (N.S.) 48 (2011), 409–455.
-/

public section

open Module
open scoped ContDiff Manifold Matrix

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [IsLieAbelian 𝔤] {σ : SmoothTwoForm I M}
  {ι : Type*} [Fintype ι]

/-- **The components of a momentum map of an abelian Lie algebra Poisson-commute.** If the cocycle
of a momentum map `μ : M → 𝔤*` of an infinitesimal action of an abelian Lie algebra `𝔤` vanishes,
then the components of `μ` in a finite basis of `𝔤` are a smooth tuple `M → (ι → ℝ)` of pairwise
Poisson-commuting functions. The cocycle vanishes for instance when `μ` is equivariant
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentCocycle_eq_zero`). -/
theorem IsMomentMap.isMomentumMap_momentumMap {a : InfinitesimalAction 𝔤 I M}
    {μ : M → Dual ℝ 𝔤} (h : σ.IsMomentMap a μ) (hc : ∀ x, σ.momentCocycle a μ x = 0)
    (b : Basis ι ℝ 𝔤) : σ.IsMomentumMap (b.momentumMap μ) where
  contMDiff := h.contMDiff_momentumMap b
  poissonBracket_eq_zero i j x := by
    simpa only [Basis.momentumMap_apply] using
      h.poissonBracket_eq_zero (hc x) (lieAnnihilator_eq_top ℝ 𝔤 (μ x)) (b i) (b j)

/-- **Poisson-commuting functions are the components of a momentum map.** Let `σ` be a symplectic
form on a finite-dimensional manifold and let `b` be a basis of an abelian Lie algebra `𝔤`, such as
the standard basis of `ι → ℝ` with the zero bracket. A smooth tuple `F` of Poisson-commuting
functions is the tuple of components `b.momentumMap μ` of a momentum map `μ : M → 𝔤*` with vanishing
cocycle, for the infinitesimal action of `𝔤` in which `b i` acts by the Hamiltonian vector field of
`F_i`. -/
theorem IsMomentumMap.exists_isMomentMap [FiniteDimensional ℝ E] {F : M → ι → ℝ}
    (h : σ.IsMomentumMap F) (hσ : σ.IsSymplectic) (b : Basis ι ℝ 𝔤) :
    ∃ (a : InfinitesimalAction 𝔤 I M) (μ : M → Dual ℝ 𝔤), σ.IsMomentMap a μ ∧
      (∀ x, σ.momentCocycle a μ x = 0) ∧ b.momentumMap μ = F ∧
      ∀ i, a (b i) = σ.hamiltonianVectorField (F · i) := by
  have hμ (Z : 𝔤) : (fun x ↦ b.constr ℝ (F x) Z) = fun x ↦ b.equivFun Z ⬝ᵥ F x := by
    ext x
    simp only [Basis.constr_apply_fintype, smul_eq_mul, dotProduct]
  have hsmooth (Z : 𝔤) : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ b.constr ℝ (F x) Z := by
    rw [hμ]
    exact contMDiff_const.dotProduct h.contMDiff
  have hbr (Z Z' : 𝔤) : σ.poissonBracket (fun x ↦ b.constr ℝ (F x) Z)
      (fun x ↦ b.constr ℝ (F x) Z') = fun x ↦ b.constr ℝ (F x) ⁅Z, Z'⁆ := by
    ext x
    rw [hμ, hμ, trivial_lie_zero, map_zero]
    exact poissonBracket_dotProduct_eq_zero
      (mdifferentiableAt_pi_space.1 ((h.contMDiff x).mdifferentiableAt (by simp)))
      (h.poissonBracket_eq_zero · · x) _ _
  refine ⟨hσ.comomentAction _ hsmooth hbr, _, hσ.isMomentMap_comomentAction _ hsmooth hbr,
    hσ.momentCocycle_comomentAction _ hsmooth hbr, b.momentumMap_constr ℝ F, fun i ↦ ?_⟩
  simp only [IsSymplectic.comomentAction_apply, Basis.constr_basis]

end SmoothTwoForm

end TauCeti
