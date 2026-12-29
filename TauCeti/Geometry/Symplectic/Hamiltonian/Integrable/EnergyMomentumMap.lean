/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The energy–momentum map

The **energy–momentum map** of a Hamiltonian `H : M → ℝ` and a first integral or momentum
`J : M → ℝ` is the map `F = (H, J) : M → ℝ²`, with values in `Fin 2 → ℝ`
(`TauCeti.energyMomentumMap`), the form in which a pair of functions is a candidate integrable
system (`TauCeti.SmoothTwoForm.IsIntegrableSystem`) on a four-dimensional phase space.

Its components are `H` and `J` (`TauCeti.energyMomentumMap_zero`,
`TauCeti.energyMomentumMap_one`), and a linear functional `ℓ` on `ℝ²` composed with it is the
combination `ℓ(e₀) H + ℓ(e₁) J` (`TauCeti.comp_energyMomentumMap`). On a normed space it is as
regular as its two components: it is `C^n` at a point exactly when `H` and `J` are
(`TauCeti.contDiffAt_energyMomentumMap_iff`), its derivative has the rows `dH` and `dJ`
(`TauCeti.hasFDerivAt_energyMomentumMap`), and it is a submersion at a point exactly when `dH` and
`dJ` are linearly independent there (`TauCeti.isRegularPoint_energyMomentumMap_iff`).

On a symplectic manifold, the components of `F` pairwise Poisson-commute wherever `{H, J}`
vanishes (`TauCeti.SmoothTwoForm.poissonBracket_energyMomentumMap_eq_zero`). So on a
four-dimensional manifold, two smooth Poisson-commuting functions whose differentials are
independent on a dense set form a completely integrable system
(`TauCeti.SmoothTwoForm.isIntegrableSystem_energyMomentumMap`).

## Main declarations

* `TauCeti.energyMomentumMap`: the energy–momentum map `(H, J)`.
* `TauCeti.isRegularPoint_energyMomentumMap_iff`: `(H, J)` is a submersion at a point exactly when
  `dH` and `dJ` are linearly independent there.
* `TauCeti.SmoothTwoForm.isIntegrableSystem_energyMomentumMap`: a criterion for `(H, J)` to be a
  completely integrable system.

## References

* R. H. Cushman and L. M. Bates, *Global Aspects of Classical Integrable Systems*, 2nd ed.,
  Birkhäuser, 2015, Chapter IV (the energy–momentum map of the spherical pendulum).
-/

public section

open Function Module
open scoped ContDiff Manifold

namespace TauCeti

variable {M : Type*}

/-- The **energy–momentum map** `(H, J) : M → ℝ²` of a Hamiltonian `H` and a first integral or
momentum `J`, with values in `Fin 2 → ℝ`: the form taken by a completely integrable system with two
integrals (`TauCeti.SmoothTwoForm.IsIntegrableSystem`). -/
def energyMomentumMap (H J : M → ℝ) (x : M) : Fin 2 → ℝ :=
  ![H x, J x]

/-- The first component of the energy–momentum map `(H, J)` is the Hamiltonian `H`. -/
@[simp]
theorem energyMomentumMap_zero (H J : M → ℝ) (x : M) : energyMomentumMap H J x 0 = H x :=
  (rfl)

/-- The second component of the energy–momentum map `(H, J)` is the momentum `J`. -/
@[simp]
theorem energyMomentumMap_one (H J : M → ℝ) (x : M) : energyMomentumMap H J x 1 = J x :=
  (rfl)

variable {H J : M → ℝ}

/-- A point has the value `c` under the energy–momentum map `(H, J)` exactly when `H` takes the
value `c 0` and `J` the value `c 1` there. -/
theorem energyMomentumMap_eq_iff {x : M} {c : Fin 2 → ℝ} :
    energyMomentumMap H J x = c ↔ H x = c 0 ∧ J x = c 1 := by
  simp [funext_iff, Fin.forall_fin_two, eq_comm]

/-- The energy–momentum map of the functions `H ∘ f` and `J ∘ f` is the energy–momentum map of `H`
and `J` composed with `f`. -/
theorem energyMomentumMap_comp {N : Type*} (f : N → M) :
    energyMomentumMap H J ∘ f = energyMomentumMap (H ∘ f) (J ∘ f) :=
  (rfl)

/-- A linear functional `ℓ` on `ℝ²` composed with the energy–momentum map `(H, J)` is the
combination `ℓ(e₀) H + ℓ(e₁) J`. -/
theorem comp_energyMomentumMap {F : Type*} [FunLike F (Fin 2 → ℝ) ℝ]
    [LinearMapClass F ℝ (Fin 2 → ℝ) ℝ] (ℓ : F) :
    ℓ ∘ energyMomentumMap H J = fun y ↦ ℓ (Pi.single 0 1) * H y + ℓ (Pi.single 1 1) * J y := by
  funext y
  have hv : energyMomentumMap H J y = H y • Pi.single 0 1 + J y • Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp
  simp [hv, mul_comm]

/-! ### Calculus on normed spaces -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H J : E → ℝ} {x : E}

/-- The energy–momentum map `(H, J)` is `C^n` at a point exactly when `H` and `J` are. -/
theorem contDiffAt_energyMomentumMap_iff {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (energyMomentumMap H J) x ↔ ContDiffAt ℝ n H x ∧ ContDiffAt ℝ n J x := by
  simp [contDiffAt_pi, Fin.forall_fin_two]

/-- The derivative of the energy–momentum map `(H, J)` has the rows `dH` and `dJ`. -/
theorem hasFDerivAt_energyMomentumMap {H' J' : E →L[ℝ] ℝ} (hH : HasFDerivAt H H' x)
    (hJ : HasFDerivAt J J' x) :
    HasFDerivAt (energyMomentumMap H J) (ContinuousLinearMap.pi ![H', J']) x := by
  refine hasFDerivAt_pi'.2 fun i ↦ ?_
  fin_cases i
  · simpa using hH
  · simpa using hJ

/-- **Regular points of an energy–momentum map.** The energy–momentum map `(H, J)` is a
submersion at a point exactly when the differentials of `H` and `J` are linearly independent
there. -/
theorem isRegularPoint_energyMomentumMap_iff {H' J' : E →L[ℝ] ℝ} (hH : HasFDerivAt H H' x)
    (hJ : HasFDerivAt J J' x) :
    IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, Fin 2 → ℝ) (energyMomentumMap H J) x ↔
      LinearIndependent ℝ ![H', J'] := by
  -- Joint surjectivity of two functionals onto `ℝ²` is linear independence of the functions.
  have hflip : flip ![⇑H', ⇑J'] = ⇑(ContinuousLinearMap.pi ![H', J']).toLinearMap := by
    funext v i
    fin_cases i <;> simp [flip]
  rw [isRegularPoint_iff_surjective_fderiv, (hasFDerivAt_energyMomentumMap hH hJ).fderiv,
    ← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top,
    ← Submodule.span_eq (LinearMap.range _), LinearMap.coe_range, ← hflip,
    span_flip_eq_top_iff_linearIndependent, LinearIndependent.pair_iff, LinearIndependent.pair_iff]
  refine forall₂_congr fun s t ↦ imp_congr_left ?_
  simp [funext_iff, ContinuousLinearMap.ext_iff]

end NormedSpace

/-! ### Integrable systems -/

section Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- The energy–momentum map `(H, J)` on a manifold is `C^n` at a point exactly when `H` and `J`
are. -/
theorem contMDiffAt_energyMomentumMap_iff {n : WithTop ℕ∞} {x : M} :
    ContMDiffAt I 𝓘(ℝ, Fin 2 → ℝ) n (energyMomentumMap H J) x ↔
      ContMDiffAt I 𝓘(ℝ) n H x ∧ ContMDiffAt I 𝓘(ℝ) n J x := by
  simp [contMDiffAt_pi_module_iff, Fin.forall_fin_two]

namespace SmoothTwoForm

variable [IsManifold I ∞ M] {σ : SmoothTwoForm I M}

/-- **The components of an energy–momentum map Poisson-commute** at every point where the
Hamiltonian `H` and the momentum `J` do. -/
theorem poissonBracket_energyMomentumMap_eq_zero {x : M} (h : σ.poissonBracket H J x = 0)
    (i j : Fin 2) :
    σ.poissonBracket (energyMomentumMap H J · i) (energyMomentumMap H J · j) x = 0 := by
  have h' : σ.poissonBracket J H x = 0 := by rw [← neg_poissonBracket, h, neg_zero]
  fin_cases i <;> fin_cases j <;> simp [h, h']

/-- **A criterion for integrability with two integrals.** On a four-dimensional manifold, the
energy–momentum map `(H, J)` of two smooth Poisson-commuting functions whose differentials are
linearly independent on a dense set is a completely integrable system. -/
theorem isIntegrableSystem_energyMomentumMap [FiniteDimensional ℝ E]
    (hH : ContMDiff I 𝓘(ℝ) ∞ H) (hJ : ContMDiff I 𝓘(ℝ) ∞ J)
    (hHJ : ∀ x, σ.poissonBracket H J x = 0)
    (hreg : Dense {x | IsRegularPoint I 𝓘(ℝ, Fin 2 → ℝ) (energyMomentumMap H J) x})
    (hE : finrank ℝ E = 4) :
    σ.IsIntegrableSystem (energyMomentumMap H J) where
  contMDiff x := contMDiffAt_energyMomentumMap_iff.2 ⟨hH x, hJ x⟩
  poissonBracket_eq_zero i j x := poissonBracket_energyMomentumMap_eq_zero (hHJ x) i j
  dense_setOf_isRegularPoint := hreg
  two_mul_card_eq_finrank := by simp [hE]

end SmoothTwoForm

end Manifold

end TauCeti
