/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The energy–momentum map

The **energy–momentum map** of a Hamiltonian `H : M → ℝ` and a first integral or momentum
`J : M → ℝ` is the map `F = (H, J) : M → ℝ²`, with values in `Fin 2 → ℝ`
(`TauCeti.energyMomentumMap`), the form in which a pair of functions is a candidate integrable
system (`TauCeti.SmoothTwoForm.IsIntegrableSystem`) on a four-dimensional phase space.

## The map with values in `ℝ × 𝔤*`

For a symmetry of higher dimension the momentum is a map `μ : M → 𝔤*` into the dual of a Lie
algebra, and the energy–momentum map is `(H, μ) : M → ℝ × 𝔤*` (`TauCeti.dualEnergyMomentumMap`).
The algebraic dual `𝔤*` carries no topology, so for a finite-dimensional `𝔤` the calculus of
`(H, μ)` is stated after a linear identification `L` of `ℝ × 𝔤*` with a normed space, for instance
by the coordinates of a basis:

* `L ∘ (H, μ)` is `C^n` at a point exactly when `H` and every component `μ_Z = ⟨μ, Z⟩` are
  (`TauCeti.contMDiffAt_comp_dualEnergyMomentumMap_iff`);
* its derivative is `v ↦ L (dH(v), dμ(v))`
  (`TauCeti.mvfderiv_comp_dualEnergyMomentumMap_apply`);
* it is a submersion at a point exactly when `c dH + dμ_Z = 0` only for `c = 0` and `Z = 0`
  (`TauCeti.isRegularPoint_comp_dualEnergyMomentumMap_iff`).

For a one-dimensional `𝔤` with basis vector `Z₀`, the identification `(e, ν) ↦ (e, ν Z₀)` of
`ℝ × 𝔤*` with `ℝ²` (`TauCeti.dualEnergyMomentumEquivFinTwo`) carries `(H, μ)` to `(H, μ_{Z₀})`
(`TauCeti.dualEnergyMomentumEquivFinTwo_comp_dualEnergyMomentumMap`).

## The map with values in `ℝ²`

The components of `F = (H, J)` are `H` and `J` (`TauCeti.energyMomentumMap_zero`,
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

* `TauCeti.dualEnergyMomentumMap`: the energy–momentum map `(H, μ)` with values in `ℝ × 𝔤*`.
* `TauCeti.isRegularPoint_comp_dualEnergyMomentumMap_iff`: the regular points of `(H, μ)`.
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

variable {M 𝔤 : Type*}

/-! ### The energy–momentum map with values in `ℝ × 𝔤*` -/

section Dual

variable [AddCommGroup 𝔤] [Module ℝ 𝔤]

/-- The **energy–momentum map** `(H, μ) : M → ℝ × 𝔤*` of a Hamiltonian `H` and a map `μ` with values
in the dual of `𝔤`, such as the momentum map of an action of a Lie algebra `𝔤`. For a
one-dimensional `𝔤` it is, up to the identification of `ℝ × 𝔤*` with `ℝ²`, the map
`TauCeti.energyMomentumMap` of `H` and a single real-valued function. -/
def dualEnergyMomentumMap (H : M → ℝ) (μ : M → Dual ℝ 𝔤) (x : M) : ℝ × Dual ℝ 𝔤 :=
  (H x, μ x)

variable {H : M → ℝ} {μ : M → Dual ℝ 𝔤}

theorem dualEnergyMomentumMap_apply (H : M → ℝ) (μ : M → Dual ℝ 𝔤) (x : M) :
    dualEnergyMomentumMap H μ x = (H x, μ x) :=
  (rfl)

/-- The first component of the energy–momentum map `(H, μ)` is the Hamiltonian `H`. -/
@[simp]
theorem dualEnergyMomentumMap_fst (H : M → ℝ) (μ : M → Dual ℝ 𝔤) (x : M) :
    (dualEnergyMomentumMap H μ x).1 = H x :=
  (rfl)

/-- The second component of the energy–momentum map `(H, μ)` is `μ`. -/
@[simp]
theorem dualEnergyMomentumMap_snd (H : M → ℝ) (μ : M → Dual ℝ 𝔤) (x : M) :
    (dualEnergyMomentumMap H μ x).2 = μ x :=
  (rfl)

/-- The level of the energy–momentum map `(H, μ)` over `(e, ν)` is the intersection of the level
`H = e` of the energy with the level `μ = ν`. -/
theorem dualEnergyMomentumMap_eq_iff {x : M} {p : ℝ × Dual ℝ 𝔤} :
    dualEnergyMomentumMap H μ x = p ↔ H x = p.1 ∧ μ x = p.2 :=
  Prod.ext_iff

/-- The energy–momentum map of `H ∘ f` and `μ ∘ f` is the energy–momentum map of `H` and `μ`
composed with `f`. -/
theorem dualEnergyMomentumMap_comp {N : Type*} (f : N → M) :
    dualEnergyMomentumMap H μ ∘ f = dualEnergyMomentumMap (H ∘ f) (μ ∘ f) :=
  (rfl)

/-! ### Calculus for a finite-dimensional Lie algebra -/

section Calculus

variable [FiniteDimensional ℝ 𝔤] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (L : (ℝ × Dual ℝ 𝔤) ≃ₗ[ℝ] F)

/-- In a basis `b` of `𝔤`, `L (H, μ)` is the combination of fixed vectors with coefficients `H` and
the components `μ_{b i}`. -/
private theorem comp_dualEnergyMomentumMap_eq_sum :
    L ∘ dualEnergyMomentumMap H μ = (fun y ↦ H y • L (1, 0)) +
      ∑ i, fun y ↦ μ y (finBasis ℝ 𝔤 i) • L (0, (finBasis ℝ 𝔤).coord i) := by
  funext y
  simp_rw [comp_apply, Pi.add_apply, Finset.sum_apply, ← map_smul, ← map_sum, ← map_add]
  refine congrArg L (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, (finBasis ℝ 𝔤).sum_dual_apply_smul_coord]

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {x : M}

/-- **Smoothness of the energy–momentum map.** For a finite-dimensional `𝔤`, the energy–momentum map
`(H, μ)`, read in a normed space through a linear identification `L`, is `C^n` at a point exactly
when `H` and every component `μ_Z` are. -/
theorem contMDiffAt_comp_dualEnergyMomentumMap_iff {n : WithTop ℕ∞} :
    ContMDiffAt I 𝓘(ℝ, F) n (L ∘ dualEnergyMomentumMap H μ) x ↔
      ContMDiffAt I 𝓘(ℝ) n H x ∧ ∀ Z, ContMDiffAt I 𝓘(ℝ) n (fun y ↦ μ y Z) x := by
  have : FiniteDimensional ℝ F := L.finiteDimensional
  refine ⟨fun h ↦ ?_, fun ⟨hH, hμ⟩ ↦ ?_⟩
  · -- `H` and `μ_Z` are linear functionals of `L ∘ (H, μ)`.
    have hφ (φ : Dual ℝ (ℝ × Dual ℝ 𝔤)) :
        ContMDiffAt I 𝓘(ℝ) n (fun y ↦ φ (dualEnergyMomentumMap H μ y)) x := by
      simpa [comp_def] using (LinearMap.toContinuousLinearMap
        (φ ∘ₗ L.symm.toLinearMap)).contDiff.contMDiff.contMDiffAt.comp x h
    exact ⟨hφ (LinearMap.fst ℝ ℝ _), fun Z ↦ hφ (Dual.eval ℝ 𝔤 Z ∘ₗ LinearMap.snd ℝ ℝ _)⟩
  · rw [comp_dualEnergyMomentumMap_eq_sum]
    exact (hH.smul contMDiffAt_const).add
      (contMDiffAt_finsetSum' fun i _ ↦ (hμ _).smul contMDiffAt_const)

/-- The energy–momentum map `(H, μ)`, read in a normed space through a linear identification `L`,
is differentiable at a point exactly when `H` and every component `μ_Z` are. -/
theorem mdifferentiableAt_comp_dualEnergyMomentumMap_iff :
    MDifferentiableAt I 𝓘(ℝ, F) (L ∘ dualEnergyMomentumMap H μ) x ↔
      MDifferentiableAt I 𝓘(ℝ) H x ∧ ∀ Z, MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ y Z) x := by
  have : FiniteDimensional ℝ F := L.finiteDimensional
  refine ⟨fun h ↦ ?_, fun ⟨hH, hμ⟩ ↦ ?_⟩
  · have hφ (φ : Dual ℝ (ℝ × Dual ℝ 𝔤)) :
        MDifferentiableAt I 𝓘(ℝ) (fun y ↦ φ (dualEnergyMomentumMap H μ y)) x := by
      simpa [comp_def] using (LinearMap.toContinuousLinearMap
        (φ ∘ₗ L.symm.toLinearMap)).mdifferentiableAt.comp x h
    exact ⟨hφ (LinearMap.fst ℝ ℝ _), fun Z ↦ hφ (Dual.eval ℝ 𝔤 Z ∘ₗ LinearMap.snd ℝ ℝ _)⟩
  · rw [comp_dualEnergyMomentumMap_eq_sum]
    exact (hH.smul mdifferentiableAt_const).add
      (MDifferentiableAt.sum fun i _ ↦ (hμ _).smul mdifferentiableAt_const)

/-- A linear functional of the derivative of `(H, μ)` is the derivative of that functional of
`(H, μ)`. -/
private theorem dual_symm_mvfderiv_apply (hH : MDifferentiableAt I 𝓘(ℝ) H x)
    (hμ : ∀ Z, MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ y Z) x) (φ : Dual ℝ (ℝ × Dual ℝ 𝔤))
    (v : TangentSpace I x) :
    φ (L.symm (mvfderiv I (L ∘ dualEnergyMomentumMap H μ) x v)) =
      mvfderiv I (fun y ↦ φ (dualEnergyMomentumMap H μ y)) x v := by
  have : FiniteDimensional ℝ F := L.finiteDimensional
  have h := (LinearMap.toContinuousLinearMap (φ ∘ₗ L.symm.toLinearMap)).mvfderiv_comp_apply
    ((mdifferentiableAt_comp_dualEnergyMomentumMap_iff L).2 ⟨hH, hμ⟩) v
  simpa [comp_def] using h.symm

/-- **The derivative of the energy–momentum map.** At a point where `H` and the components `μ_Z` are
differentiable, the derivative of `(H, μ)` in the direction `v` is `(dH(v), D)`, where
`D ∈ 𝔤*` is the derivative of `μ` in the direction `v`, given by `D Z = dμ_Z(v)`. Both sides are
read in a normed space through a linear identification `L`. -/
theorem mvfderiv_comp_dualEnergyMomentumMap_apply (hH : MDifferentiableAt I 𝓘(ℝ) H x)
    (hμ : ∀ Z, MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ y Z) x) {v : TangentSpace I x} {D : Dual ℝ 𝔤}
    (hD : ∀ Z, D Z = mvfderiv I (fun y ↦ μ y Z) x v) :
    mvfderiv I (L ∘ dualEnergyMomentumMap H μ) x v = L (mvfderiv I H x v, D) := by
  rw [← L.symm_apply_eq]
  refine Prod.ext (dual_symm_mvfderiv_apply L hH hμ (LinearMap.fst ℝ ℝ _) v)
    (LinearMap.ext fun Z ↦ ?_)
  exact (dual_symm_mvfderiv_apply L hH hμ (Dual.eval ℝ 𝔤 Z ∘ₗ LinearMap.snd ℝ ℝ _) v).trans
    (hD Z).symm

/-- A linear map `T` into `ℝ × 𝔤*` is surjective exactly when no functional `(e, ν) ↦ c e + ν Z`
except the trivial one vanishes on its image. -/
private theorem surjective_iff_forall_eq_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : W →ₗ[ℝ] ℝ × Dual ℝ 𝔤) :
    Surjective T ↔ ∀ (c : ℝ) (Z : 𝔤), (∀ v, c * (T v).1 + (T v).2 Z = 0) → c = 0 ∧ Z = 0 := by
  refine ⟨fun hT c Z h ↦ ?_, fun h ↦ LinearMap.dualMap_injective_iff.1 <|
    (injective_iff_map_eq_zero T.dualMap).2 fun ψ hψ ↦ ?_⟩
  · replace h (p : ℝ × Dual ℝ 𝔤) : c * p.1 + p.2 Z = 0 := by
      obtain ⟨v, rfl⟩ := hT p
      exact h v
    exact ⟨by simpa using h (1, 0),
      (forall_dual_apply_eq_zero_iff ℝ Z).1 fun ν ↦ by simpa using h (0, ν)⟩
  · -- Since `𝔤` is reflexive, `ψ` is the functional of `c = ψ (1, 0)` and some `Z`.
    obtain ⟨Z, hZ⟩ := (evalEquiv ℝ 𝔤).surjective (ψ ∘ₗ LinearMap.inr ℝ ℝ _)
    have hψZ (p : ℝ × Dual ℝ 𝔤) : ψ p = ψ (1, 0) * p.1 + p.2 Z := by
      have hν : p.2 Z = ψ (0, p.2) := LinearMap.congr_fun hZ p.2
      rw [hν, mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]
      simp
    obtain ⟨hc, rfl⟩ := h (ψ (1, 0)) Z fun v ↦ (hψZ (T v)).symm.trans (LinearMap.congr_fun hψ v)
    exact LinearMap.ext fun p ↦ by rw [hψZ, hc]; simp

/-- **Regular points of the energy–momentum map.** For a finite-dimensional `𝔤`, the energy–momentum
map `(H, μ)`, read in a normed space through a linear identification `L`, is a submersion at a point
exactly when the differentials of `H` and of the components of `μ` satisfy no relation
`c dH + dμ_Z = 0` there except the trivial one, `c = 0` and `Z = 0`. The differential of a function
that is not differentiable at the point is zero by convention. -/
theorem isRegularPoint_comp_dualEnergyMomentumMap_iff :
    IsRegularPoint I 𝓘(ℝ, F) (L ∘ dualEnergyMomentumMap H μ) x ↔
      ∀ (c : ℝ) (Z : 𝔤), c • mvfderiv I H x + mvfderiv I (fun y ↦ μ y Z) x = 0 →
        c = 0 ∧ Z = 0 := by
  by_cases hd : MDifferentiableAt I 𝓘(ℝ) H x ∧ ∀ Z, MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ y Z) x
  · rw [isRegularPoint_iff_surjective_mvfderiv]
    have hT := surjective_iff_forall_eq_zero (L.symm.toLinearMap ∘ₗ
      (mvfderiv I (L ∘ dualEnergyMomentumMap H μ) x).toLinearMap)
    refine ((EquivLike.comp_surjective _ L.symm).symm.trans hT).trans
      (forall₂_congr fun c Z ↦ imp_congr_left ?_)
    refine Iff.trans (forall_congr' fun v ↦ ?_) ContinuousLinearMap.ext_iff.symm
    have h₁ := dual_symm_mvfderiv_apply L hd.1 hd.2 (LinearMap.fst ℝ ℝ _) v
    have h₂ := dual_symm_mvfderiv_apply L hd.1 hd.2 (Dual.eval ℝ 𝔤 Z ∘ₗ LinearMap.snd ℝ ℝ _) v
    simp only [LinearMap.fst_apply, LinearMap.comp_apply, LinearMap.snd_apply, Dual.eval_apply,
      dualEnergyMomentumMap_fst, dualEnergyMomentumMap_snd] at h₁ h₂
    simp [h₁, h₂]
  · -- Otherwise the derivative of `H` or of some `μ_Z` with `Z ≠ 0` is zero.
    refine iff_of_false (fun hr ↦ hd <|
      (mdifferentiableAt_comp_dualEnergyMomentumMap_iff L).1 hr.mdifferentiableAt)
      fun h ↦ hd ⟨?_, fun Z ↦ ?_⟩
    · by_contra hH
      have hH0 : mvfderiv I H x = 0 := by
        simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hH]
      exact one_ne_zero (h 1 0 (by simp [hH0, mvfderiv_const])).1
    · by_contra hZ
      obtain ⟨-, rfl⟩ := h 0 Z (by simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hZ])
      exact hZ (by simpa using mdifferentiableAt_const)

end Calculus

end Dual

/-! ### The energy–momentum map with values in `ℝ²` -/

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

section FinTwo

variable [AddCommGroup 𝔤] [Module ℝ 𝔤] {μ : M → Dual ℝ 𝔤} {ι : Type*} [Unique ι]

/-- For a one-dimensional `𝔤` with basis vector `Z₀`, the identification `(e, ν) ↦ (e, ν Z₀)` of
`ℝ × 𝔤*` with `ℝ²`. -/
noncomputable def dualEnergyMomentumEquivFinTwo (b : Basis ι ℝ 𝔤) :
    (ℝ × Dual ℝ 𝔤) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr
    ((b.constr ℝ).symm.trans (LinearEquiv.funUnique ι ℝ ℝ))).trans
      (LinearEquiv.finTwoArrow ℝ ℝ).symm

@[simp]
theorem dualEnergyMomentumEquivFinTwo_apply (b : Basis ι ℝ 𝔤) (p : ℝ × Dual ℝ 𝔤) :
    dualEnergyMomentumEquivFinTwo b p = ![p.1, p.2 (b default)] :=
  (rfl)

/-- **One-dimensional Lie algebras.** For a one-dimensional `𝔤` with basis vector `Z₀`, the
energy–momentum map `(H, μ)`, read in `ℝ²` through `(e, ν) ↦ (e, ν Z₀)`, is the energy–momentum map
`TauCeti.energyMomentumMap` of `H` and the component `μ_{Z₀}`. -/
theorem dualEnergyMomentumEquivFinTwo_comp_dualEnergyMomentumMap (b : Basis ι ℝ 𝔤) :
    dualEnergyMomentumEquivFinTwo b ∘ dualEnergyMomentumMap H μ =
      energyMomentumMap H fun x ↦ μ x (b default) := by
  funext x
  rw [comp_apply, dualEnergyMomentumEquivFinTwo_apply, eq_comm, energyMomentumMap_eq_iff]
  simp

end FinTwo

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
  -- This is the case `𝔤 = ℝ`, `μ = J` of `isRegularPoint_comp_dualEnergyMomentumMap_iff`.
  let μ : E → Dual ℝ ℝ := fun y ↦ J y • LinearMap.id
  have hF : energyMomentumMap H J =
      dualEnergyMomentumEquivFinTwo (Basis.singleton Unit ℝ) ∘ dualEnergyMomentumMap H μ := by
    simp [dualEnergyMomentumEquivFinTwo_comp_dualEnergyMomentumMap, μ]
  rw [hF, isRegularPoint_comp_dualEnergyMomentumMap_iff, LinearIndependent.pair_iff]
  refine forall₂_congr fun c t ↦ imp_congr_left ?_
  -- On `E` the manifold derivative is the Fréchet derivative.
  have hc : mvfderiv 𝓘(ℝ, E) H x = H' := by
    rw [mvfderiv_eq_fderiv]
    exact hH.fderiv
  have ht : mvfderiv 𝓘(ℝ, E) (fun y ↦ μ y t) x = t • J' := by
    rw [mvfderiv_eq_fderiv]
    exact (hJ.mul_const t).fderiv
  rw [hc, ht]
  exact Iff.rfl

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
