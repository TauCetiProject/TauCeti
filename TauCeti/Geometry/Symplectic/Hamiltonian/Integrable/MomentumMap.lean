/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Comoment

/-!
# The momentum map of a completely integrable system

A family of functions `F : M → (ι → ℝ)` is read as the map
`TauCeti.dotProductMomentumMap F : M → (ℝ^ι)*` sending `x` to `ξ ↦ ξ ⬝ᵥ F x = ∑ i, ξᵢ Fᵢ x`.
Its components are the linear combinations `ξ ⬝ᵥ F` of the functions `Fᵢ`, and its component at
the basis vector `Pi.single i 1` is `Fᵢ`. For a completely integrable system
(`TauCeti.SmoothTwoForm.IsIntegrableSystem`) this is the **momentum map** of the system, whose
components `Fᵢ` are its integrals.

The Lie algebra `ι → ℝ` carries the commutator bracket of the commutative algebra `ι → ℝ`
(`LieRing.ofAssociativeRing`), which vanishes. Mathlib does not make this bracket a global
instance, so it is a local instance here, which a consumer of the results below activates in the
same way.

When the functions `Fᵢ` are differentiable and pairwise in involution, `{Fᵢ, Fⱼ} = 0`, the
components of the momentum map satisfy the comoment identity `{μ_ξ, μ_ξ'} = μ_{⁅ξ, ξ'⁆}`, both
sides vanishing (`TauCeti.SmoothTwoForm.poissonBracket_dotProductMomentumMap_apply`). Hence, for a
symplectic form and smooth `Fᵢ`, the momentum map generates an infinitesimal action of `ι → ℝ`
(`TauCeti.SmoothTwoForm.IsSymplectic.comomentAction`) of which it is a moment map
(`TauCeti.SmoothTwoForm.IsSymplectic.isMomentMap_dotProductMomentumMap`), and its cocycle vanishes
(`TauCeti.SmoothTwoForm.IsSymplectic.momentCocycle_dotProductMomentumMap`). This action sends
`ξ` to the Hamiltonian vector field of `ξ ⬝ᵥ F`
(`TauCeti.SmoothTwoForm.IsSymplectic.comomentAction_dotProductMomentumMap_apply`), and in
particular the basis vector `Pi.single i 1` to `X_{Fᵢ}`
(`TauCeti.SmoothTwoForm.IsSymplectic.comomentAction_dotProductMomentumMap_single`).

No integrability is needed. For an integrable system on a symplectic manifold these results apply
to its momentum map
(`TauCeti.SmoothTwoForm.IsIntegrableSystem.isMomentMap_dotProductMomentumMap` and
`TauCeti.SmoothTwoForm.IsIntegrableSystem.momentCocycle_dotProductMomentumMap`). As `ι → ℝ` is
abelian, the cocycle at `x` is `(ξ, ξ') ↦ {ξ ⬝ᵥ F, ξ' ⬝ᵥ F}(x)`, so its vanishing says that the
linear combinations of the integrals Poisson-commute, as in
`TauCeti.SmoothTwoForm.IsIntegrableSystem.poissonBracket_comp_eq_zero`.

## Main definitions

* `TauCeti.dotProductMomentumMap F`: the momentum map `x ↦ (ξ ↦ ξ ⬝ᵥ F x)` of a family `F`.

## References

* Á. Pelayo and S. Vu Ngoc, *Symplectic theory of completely integrable Hamiltonian systems*,
  Bull. Amer. Math. Soc. (N.S.) 48 (2011), 409–455.
* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004 (the momentum mapping of an integrable system).
* J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition, Texts
  in Applied Mathematics 17, Springer, 1999, Chapter 11 (momentum maps).
-/

public section

noncomputable section

open scoped ContDiff Manifold Matrix

namespace TauCeti

variable {M ι : Type*} [Fintype ι]

/-- The **momentum map** of a family of functions `F : M → (ι → ℝ)`: the map `M → (ℝ^ι)*` sending
`x` to the linear form `ξ ↦ ξ ⬝ᵥ F x = ∑ i, ξᵢ Fᵢ x`
(`TauCeti.dotProductMomentumMap_apply`). For a symplectic form and pairwise Poisson-commuting
smooth `Fᵢ` it is a moment map of the infinitesimal action of `ι → ℝ` by the Hamiltonian vector
fields of the combinations `ξ ⬝ᵥ F`
(`TauCeti.SmoothTwoForm.IsSymplectic.isMomentMap_dotProductMomentumMap`). -/
def dotProductMomentumMap (F : M → ι → ℝ) (x : M) : Module.Dual ℝ (ι → ℝ) :=
  (dotProductBilin ℝ ℝ).flip (F x)

/-- The component of the momentum map at `ξ` is the linear combination `ξ ⬝ᵥ F`. -/
@[simp]
theorem dotProductMomentumMap_apply (F : M → ι → ℝ) (x : M) (ξ : ι → ℝ) :
    dotProductMomentumMap F x ξ = ξ ⬝ᵥ F x := by
  rw [dotProductMomentumMap, LinearMap.flip_apply, dotProductBilin_apply_apply]

section ContMDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {F : M → ι → ℝ}
  {n : WithTop ℕ∞}

/-- The components of the momentum map of a `C^n` family are `C^n`. -/
theorem contMDiff_dotProductMomentumMap_apply (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) n F)
    (ξ : ι → ℝ) : ContMDiff I 𝓘(ℝ) n fun x ↦ dotProductMomentumMap F x ξ := by
  simp only [dotProductMomentumMap_apply]
  exact (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ ξ)).contDiff.comp_contMDiff hF

end ContMDiff

namespace SmoothTwoForm

-- The Lie algebra `ι → ℝ` carries the commutator bracket of the commutative algebra `ι → ℝ`,
-- which vanishes identically.
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {F : M → ι → ℝ}

/-- **The components of the momentum map of a family in involution Poisson-commute.** If the
functions `Fᵢ` are differentiable and pairwise Poisson-commute, the components of their momentum map
satisfy the comoment identity `{μ_ξ, μ_ξ'} = μ_{⁅ξ, ξ'⁆}`, both sides vanishing. -/
theorem poissonBracket_dotProductMomentumMap_apply (hF : MDifferentiable I 𝓘(ℝ, ι → ℝ) F)
    (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0) (ξ ξ' : ι → ℝ) :
    σ.poissonBracket (fun x ↦ dotProductMomentumMap F x ξ)
        (fun x ↦ dotProductMomentumMap F x ξ') =
      fun x ↦ dotProductMomentumMap F x ⁅ξ, ξ'⁆ := by
  funext x
  rw [(Commute.all ξ ξ').lie_eq, map_zero]
  simp only [dotProductMomentumMap_apply]
  exact poissonBracket_dotProduct_eq_zero (mdifferentiableAt_pi_space.1 (hF x)) (hcomm · · x) ξ ξ'

namespace IsSymplectic

variable [FiniteDimensional ℝ E] (hσ : σ.IsSymplectic)
include hσ

section Involution

variable (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
  (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0)
include hF hcomm

/-- **The momentum map of a family in involution is a moment map.** For a symplectic form and
smooth functions `Fᵢ` pairwise in involution, the momentum map of `F` is a moment map of the
infinitesimal action of `ι → ℝ` that it generates as a comoment map. -/
theorem isMomentMap_dotProductMomentumMap :
    σ.IsMomentMap
      (hσ.comomentAction (dotProductMomentumMap F) (contMDiff_dotProductMomentumMap_apply hF)
        (poissonBracket_dotProductMomentumMap_apply (hF.mdifferentiable (by simp)) hcomm))
      (dotProductMomentumMap F) :=
  hσ.isMomentMap_comomentAction _ _ _

/-- The cocycle of the momentum map of a family in involution vanishes at every point: the momentum
map is infinitesimally equivariant. -/
theorem momentCocycle_dotProductMomentumMap (x : M) :
    σ.momentCocycle
      (hσ.comomentAction (dotProductMomentumMap F) (contMDiff_dotProductMomentumMap_apply hF)
        (poissonBracket_dotProductMomentumMap_apply (hF.mdifferentiable (by simp)) hcomm))
      (dotProductMomentumMap F) x = 0 :=
  hσ.momentCocycle_comomentAction _ _ _ x

end Involution

variable (hμ : ∀ ξ, ContMDiff I 𝓘(ℝ) ∞ fun x ↦ dotProductMomentumMap F x ξ)
  (hbr : ∀ ξ ξ', σ.poissonBracket (fun x ↦ dotProductMomentumMap F x ξ)
    (fun x ↦ dotProductMomentumMap F x ξ') = fun x ↦ dotProductMomentumMap F x ⁅ξ, ξ'⁆)

/-- The infinitesimal action generated by the momentum map of `F` sends `ξ` to the Hamiltonian
vector field of the combination `ξ ⬝ᵥ F`. -/
theorem comomentAction_dotProductMomentumMap_apply (ξ : ι → ℝ) :
    hσ.comomentAction (dotProductMomentumMap F) hμ hbr ξ =
      σ.hamiltonianVectorField fun x ↦ ξ ⬝ᵥ F x := by
  simp only [comomentAction_apply, dotProductMomentumMap_apply]

/-- The infinitesimal action generated by the momentum map of `F` sends the basis vector
`Pi.single i 1` to the Hamiltonian vector field of `Fᵢ`. -/
theorem comomentAction_dotProductMomentumMap_single [DecidableEq ι] (i : ι) :
    hσ.comomentAction (dotProductMomentumMap F) hμ hbr (Pi.single i 1) =
      σ.hamiltonianVectorField (F · i) := by
  simp only [comomentAction_dotProductMomentumMap_apply, single_one_dotProduct]

end IsSymplectic

namespace IsIntegrableSystem

variable [FiniteDimensional ℝ E] (h : σ.IsIntegrableSystem F) (hσ : σ.IsSymplectic)
include h hσ

/-- **The momentum map of an integrable system is a moment map** of the infinitesimal action of
`ι → ℝ` by the Hamiltonian vector fields of the combinations of its integrals. -/
theorem isMomentMap_dotProductMomentumMap :
    σ.IsMomentMap
      (hσ.comomentAction (dotProductMomentumMap F)
        (contMDiff_dotProductMomentumMap_apply h.contMDiff)
        (poissonBracket_dotProductMomentumMap_apply (h.contMDiff.mdifferentiable (by simp))
          h.poissonBracket_eq_zero))
      (dotProductMomentumMap F) :=
  hσ.isMomentMap_dotProductMomentumMap h.contMDiff h.poissonBracket_eq_zero

/-- The cocycle of the momentum map of an integrable system vanishes at every point. -/
theorem momentCocycle_dotProductMomentumMap (x : M) :
    σ.momentCocycle
      (hσ.comomentAction (dotProductMomentumMap F)
        (contMDiff_dotProductMomentumMap_apply h.contMDiff)
        (poissonBracket_dotProductMomentumMap_apply (h.contMDiff.mdifferentiable (by simp))
          h.poissonBracket_eq_zero))
      (dotProductMomentumMap F) x = 0 :=
  hσ.momentCocycle_dotProductMomentumMap h.contMDiff h.poissonBracket_eq_zero x

end IsIntegrableSystem

end SmoothTwoForm

end TauCeti
