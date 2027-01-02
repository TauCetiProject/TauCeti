/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel

/-!
# Momentum maps of abelian Lie algebras and Poisson-commuting functions

Two notions describe a family of conserved quantities on a manifold `M` with a two-form `σ`:

* a momentum map `μ : M → 𝔤*` of an infinitesimal action of a Lie algebra `𝔤`
  (`TauCeti.SmoothTwoForm.IsMomentMap`);
* a smooth tuple `F : M → (ι → ℝ)` of pairwise Poisson-commuting functions, the momentum map of the
  theory of integrable systems (`TauCeti.SmoothTwoForm.IsMomentumMap`).

The first gives the second when `𝔤` is abelian and has a finite basis `b`: if the cocycle of `μ`
vanishes, in particular if `μ` is equivariant, then the components `b.momentumMap μ` of `μ` in the
basis `b` are a smooth tuple of Poisson-commuting functions
(`TauCeti.SmoothTwoForm.IsMomentMap.isMomentumMap_momentumMap`).

## References

* V. Guillemin, S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 26.
* Á. Pelayo and S. Vu Ngoc, *Symplectic theory of completely integrable Hamiltonian systems*,
  Bull. Amer. Math. Soc. (N.S.) 48 (2011), 409–455.
-/

public section

open Module
open scoped ContDiff Manifold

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
  contMDiff := h.contMDiff_components b
  poissonBracket_eq_zero i j x := by
    simpa only [Basis.momentumMap_apply] using
      h.poissonBracket_eq_zero (hc x) (lieAnnihilator_eq_top ℝ 𝔤 (μ x)) (b i) (b j)

end SmoothTwoForm

end TauCeti
