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

The **energy–momentum map** of a Hamiltonian `H : M → ℝ` and a map `μ : M → 𝔤*` into the dual of a
real vector space, such as the momentum map of an action of a Lie algebra `𝔤`, is the map
`(H, μ) : M → ℝ × 𝔤*` (`TauCeti.energyMomentumMap`).

The algebraic dual `𝔤*` carries no topology. For a finite-dimensional `𝔤` with basis `b`, the
calculus of `(H, μ)` is therefore stated after a linear identification `L` of `ℝ × 𝔤*` with a normed
space. In terms of the components `μ_Z = ⟨μ, Z⟩`, the map `L ∘ (H, μ)` is the combination
`H L(1, 0) + ∑ᵢ μ_{bᵢ} L(0, bᵢ*)` (`TauCeti.comp_energyMomentumMap`), so it is as regular as `H` and
the `μ_{bᵢ}`: it is `C^n` at a point exactly when they are
(`TauCeti.contMDiffAt_energyMomentumMap_iff`, `TauCeti.contDiffAt_energyMomentumMap_iff`), and its
derivative is the same combination of theirs (`TauCeti.hasFDerivAt_energyMomentumMap`). It is a
submersion at a point exactly when `c dH + dμ_Z = 0` only for `c = 0` and `Z = 0`
(`TauCeti.isRegularPoint_energyMomentumMap_iff`).

On a symplectic manifold, every component `c H + μ_Z` is a first integral of `H` when `μ_Z` is
(`TauCeti.SmoothTwoForm.isFirstIntegral_energyMomentumMap`). If `H` and the `μ_{bᵢ}` pairwise
Poisson-commute, so do all linear functionals of `(H, μ)`
(`TauCeti.SmoothTwoForm.poissonBracket_energyMomentumMap_eq_zero`). So if in addition they are
smooth, `(H, μ)` is a submersion on a dense set and `dim M = 2 (dim 𝔤 + 1)`, then `(H, μ)` is a
completely integrable system (`TauCeti.SmoothTwoForm.isIntegrableSystem_energyMomentumMap`).

A single real-valued momentum `J : M → ℝ` is the case `𝔤 = ℝ`, with `μ(x) = (t ↦ t J(x))`, written
`LinearMap.toSpanSingleton ℝ ℝ (J x)`. The coordinates `(e, ν) ↦ (e, ν(1))` on `ℝ × ℝ*`
(`TauCeti.energyMomentumCoord`) turn `(H, μ)` into the map `(H, J)` with values in `Fin 2 → ℝ`, the
form in which a pair of functions is a candidate integrable system
(`TauCeti.SmoothTwoForm.IsIntegrableSystem`) on a four-dimensional phase space.

## Main declarations

* `TauCeti.energyMomentumMap`: the energy–momentum map `(H, μ)`.
* `TauCeti.energyMomentumCoord`: the coordinates of its values for `𝔤 = ℝ`.
* `TauCeti.isRegularPoint_energyMomentumMap_iff`: `(H, μ)` is a submersion at a point exactly when
  `dH` and the differentials of the components of `μ` are linearly independent there.
* `TauCeti.SmoothTwoForm.isIntegrableSystem_energyMomentumMap`: a criterion for `(H, μ)` to be a
  completely integrable system.

## References

* R. H. Cushman and L. M. Bates, *Global Aspects of Classical Integrable Systems*, 2nd ed.,
  Birkhäuser, 2015, Chapter IV (the energy–momentum map of the spherical pendulum).
-/

public section

open Function Module
open scoped ContDiff Manifold

namespace TauCeti

variable {M 𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]

/-- The **energy–momentum map** `(H, μ) : M → ℝ × 𝔤*` of a Hamiltonian `H` and a map `μ` with values
in the dual of `𝔤`, such as the momentum map of an action of a Lie algebra `𝔤`. For `𝔤 = ℝ` the
coordinates `TauCeti.energyMomentumCoord` turn it into a pair of real-valued functions. -/
def energyMomentumMap (H : M → ℝ) (μ : M → Dual ℝ 𝔤) (x : M) : ℝ × Dual ℝ 𝔤 :=
  (H x, μ x)

/-- The first component of the energy–momentum map `(H, μ)` is the Hamiltonian `H`. -/
@[simp]
theorem energyMomentumMap_fst (H : M → ℝ) (μ : M → Dual ℝ 𝔤) (x : M) :
    (energyMomentumMap H μ x).1 = H x :=
  (rfl)

/-- The second component of the energy–momentum map `(H, μ)` is `μ`. -/
@[simp]
theorem energyMomentumMap_snd (H : M → ℝ) (μ : M → Dual ℝ 𝔤) (x : M) :
    (energyMomentumMap H μ x).2 = μ x :=
  (rfl)

variable {H : M → ℝ} {μ : M → Dual ℝ 𝔤} {ι : Type*}

/-- A point has the value `(e, ν)` under the energy–momentum map `(H, μ)` exactly when `H` takes the
value `e` and `μ` the value `ν` there. -/
theorem energyMomentumMap_eq_iff {x : M} {p : ℝ × Dual ℝ 𝔤} :
    energyMomentumMap H μ x = p ↔ H x = p.1 ∧ μ x = p.2 :=
  Prod.ext_iff

/-- The energy–momentum map of `H ∘ f` and `μ ∘ f` is the energy–momentum map of `H` and `μ`
composed with `f`. -/
theorem energyMomentumMap_comp {N : Type*} (f : N → M) :
    energyMomentumMap H μ ∘ f = energyMomentumMap (H ∘ f) (μ ∘ f) :=
  (rfl)

/-- In a basis `b` of `𝔤`, a linear map `ℓ` composed with the energy–momentum map `(H, μ)` is the
combination `H ℓ(1, 0) + ∑ᵢ μ_{bᵢ} ℓ(0, bᵢ*)`. -/
theorem comp_energyMomentumMap [Fintype ι] (b : Basis ι ℝ 𝔤) {W F : Type*} [AddCommGroup W]
    [Module ℝ W] [FunLike F (ℝ × Dual ℝ 𝔤) W] [LinearMapClass F ℝ (ℝ × Dual ℝ 𝔤) W] (ℓ : F) :
    ℓ ∘ energyMomentumMap H μ =
      fun y ↦ H y • ℓ (1, 0) + ∑ i, μ y (b i) • ℓ (0, b.coord i) := by
  funext y
  simp_rw [comp_apply, ← map_smul, ← map_sum, ← map_add]
  refine congrArg ℓ (Prod.ext ?_ ?_)
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, b.sum_dual_apply_smul_coord]

/-! ### Coordinates for a single momentum -/

/-- The coordinates `(e, ν) ↦ (e, ν(1))` on `ℝ × ℝ*`, the values of the energy–momentum map for
`𝔤 = ℝ`. -/
noncomputable def energyMomentumCoord : (ℝ × Dual ℝ ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr (LinearMap.ringLmapEquivSelf ℝ ℝ ℝ)).trans
    (LinearEquiv.finTwoArrow ℝ ℝ).symm

@[simp]
theorem energyMomentumCoord_apply (p : ℝ × Dual ℝ ℝ) : energyMomentumCoord p = ![p.1, p.2 1] :=
  (rfl)

theorem energyMomentumCoord_eq_iff {p : ℝ × Dual ℝ ℝ} {c : Fin 2 → ℝ} :
    energyMomentumCoord p = c ↔ p.1 = c 0 ∧ p.2 1 = c 1 := by
  simp [funext_iff, Fin.forall_fin_two]

/-- A linear functional `ℓ` on `ℝ²`, read on `ℝ × ℝ*`, is `(e, ν) ↦ ℓ(e₀) e + ℓ(e₁) ν(1)`. -/
theorem map_energyMomentumCoord {F : Type*} [FunLike F (Fin 2 → ℝ) ℝ]
    [LinearMapClass F ℝ (Fin 2 → ℝ) ℝ] (ℓ : F) (p : ℝ × Dual ℝ ℝ) :
    ℓ (energyMomentumCoord p) = ℓ (Pi.single 0 1) * p.1 + ℓ (Pi.single 1 1) * p.2 1 := by
  have hp : energyMomentumCoord p = p.1 • Pi.single 0 1 + p.2 1 • Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (p.2 1)]

/-! ### Calculus for a finite-dimensional `𝔤` -/

section Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ} {μ : E → Dual ℝ 𝔤} {x : E}

/-- The derivative of the energy–momentum map `(H, μ)`, read in a normed space through a linear
identification `L`, is the combination `dH L(1, 0) + ∑ᵢ dμ_{bᵢ} L(0, bᵢ*)` for a basis `b` of
`𝔤`. -/
theorem hasFDerivAt_energyMomentumMap [Fintype ι] (b : Basis ι ℝ 𝔤) (L : (ℝ × Dual ℝ 𝔤) ≃ₗ[ℝ] F)
    {H' : E →L[ℝ] ℝ} {μ' : ι → E →L[ℝ] ℝ} (hH : HasFDerivAt H H' x)
    (hμ : ∀ i, HasFDerivAt (fun y ↦ μ y (b i)) (μ' i) x) :
    HasFDerivAt (L ∘ energyMomentumMap H μ)
      (H'.smulRight (L (1, 0)) + ∑ i, (μ' i).smulRight (L (0, b.coord i))) x := by
  rw [comp_energyMomentumMap b L]
  exact (hH.smul_const _).add (HasFDerivAt.fun_sum fun i _ ↦ (hμ i).smul_const _)

end NormedSpace

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {x : M}

/-- The energy–momentum map `(H, μ)`, read in a normed space through a linear identification `L`, is
`C^n` at a point exactly when `H` and the components `μ_{bᵢ}` for a finite basis `b` of `𝔤` are. -/
theorem contMDiffAt_energyMomentumMap_iff [Finite ι] (b : Basis ι ℝ 𝔤)
    (L : (ℝ × Dual ℝ 𝔤) ≃ₗ[ℝ] F) {n : WithTop ℕ∞} :
    ContMDiffAt I 𝓘(ℝ, F) n (L ∘ energyMomentumMap H μ) x ↔
      ContMDiffAt I 𝓘(ℝ) n H x ∧ ∀ i, ContMDiffAt I 𝓘(ℝ) n (fun y ↦ μ y (b i)) x := by
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ 𝔤 := b.finiteDimensional_of_finite
  have : FiniteDimensional ℝ F := L.finiteDimensional
  refine ⟨fun h ↦ ?_, fun ⟨hH, hμ⟩ ↦ ?_⟩
  · -- `H` and `μ_{bᵢ}` are linear functionals of `L ∘ (H, μ)`.
    have hφ (φ : Dual ℝ (ℝ × Dual ℝ 𝔤)) :
        ContMDiffAt I 𝓘(ℝ) n (fun y ↦ φ (energyMomentumMap H μ y)) x := by
      simpa [comp_def] using (LinearMap.toContinuousLinearMap
        (φ ∘ₗ L.symm.toLinearMap)).contDiff.contMDiff.contMDiffAt.comp x h
    exact ⟨hφ (LinearMap.fst ℝ ℝ _), fun i ↦ hφ (Dual.eval ℝ 𝔤 (b i) ∘ₗ LinearMap.snd ℝ ℝ _)⟩
  · rw [comp_energyMomentumMap b L]
    exact (hH.smul contMDiffAt_const).add
      (contMDiffAt_finsetSum fun i _ ↦ (hμ i).smul contMDiffAt_const)

/-- On a normed space, the energy–momentum map `(H, μ)`, read in a normed space through a linear
identification `L`, is `C^n` at a point exactly when `H` and the components `μ_{bᵢ}` for a finite
basis `b` of `𝔤` are. -/
theorem contDiffAt_energyMomentumMap_iff [Finite ι] (b : Basis ι ℝ 𝔤)
    (L : (ℝ × Dual ℝ 𝔤) ≃ₗ[ℝ] F) {H : E → ℝ} {μ : E → Dual ℝ 𝔤} {x : E} {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (L ∘ energyMomentumMap H μ) x ↔
      ContDiffAt ℝ n H x ∧ ∀ i, ContDiffAt ℝ n (fun y ↦ μ y (b i)) x := by
  simpa only [contMDiffAt_iff_contDiffAt] using
    contMDiffAt_energyMomentumMap_iff (I := 𝓘(ℝ, E)) (H := H) (μ := μ) (x := x) (n := n) b L

variable [FiniteDimensional ℝ 𝔤] (L : (ℝ × Dual ℝ 𝔤) ≃ₗ[ℝ] F)

/-- The energy–momentum map `(H, μ)`, read in a normed space through a linear identification `L`,
is differentiable at a point exactly when `H` and every component `μ_Z` are. -/
private theorem mdifferentiableAt_energyMomentumMap_iff :
    MDifferentiableAt I 𝓘(ℝ, F) (L ∘ energyMomentumMap H μ) x ↔
      MDifferentiableAt I 𝓘(ℝ) H x ∧ ∀ Z, MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ y Z) x := by
  have : FiniteDimensional ℝ F := L.finiteDimensional
  refine ⟨fun h ↦ ?_, fun ⟨hH, hμ⟩ ↦ ?_⟩
  · have hφ (φ : Dual ℝ (ℝ × Dual ℝ 𝔤)) :
        MDifferentiableAt I 𝓘(ℝ) (fun y ↦ φ (energyMomentumMap H μ y)) x := by
      simpa [comp_def] using (LinearMap.toContinuousLinearMap
        (φ ∘ₗ L.symm.toLinearMap)).mdifferentiableAt.comp x h
    exact ⟨hφ (LinearMap.fst ℝ ℝ _), fun Z ↦ hφ (Dual.eval ℝ 𝔤 Z ∘ₗ LinearMap.snd ℝ ℝ _)⟩
  · rw [comp_energyMomentumMap (finBasis ℝ 𝔤) L]
    have h : MDifferentiableAt I 𝓘(ℝ, F) ((fun y ↦ H y • L (1, 0)) +
        ∑ i, fun y ↦ μ y (finBasis ℝ 𝔤 i) • L (0, (finBasis ℝ 𝔤).coord i)) x :=
      (hH.smul mdifferentiableAt_const).add
        (MDifferentiableAt.sum fun i _ ↦ (hμ _).smul mdifferentiableAt_const)
    exact h.congr_of_eventuallyEq (.of_forall fun y ↦ by simp)

/-- A linear functional of the derivative of `(H, μ)` is the derivative of that functional of
`(H, μ)`. -/
private theorem dual_symm_mvfderiv_apply (hH : MDifferentiableAt I 𝓘(ℝ) H x)
    (hμ : ∀ Z, MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ y Z) x) (φ : Dual ℝ (ℝ × Dual ℝ 𝔤))
    (v : TangentSpace I x) :
    φ (L.symm (mvfderiv I (L ∘ energyMomentumMap H μ) x v)) =
      mvfderiv I (fun y ↦ φ (energyMomentumMap H μ y)) x v := by
  have : FiniteDimensional ℝ F := L.finiteDimensional
  have h := (LinearMap.toContinuousLinearMap (φ ∘ₗ L.symm.toLinearMap)).mvfderiv_comp_apply
    ((mdifferentiableAt_energyMomentumMap_iff L).2 ⟨hH, hμ⟩) v
  simpa [comp_def] using h.symm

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
theorem isRegularPoint_energyMomentumMap_iff :
    IsRegularPoint I 𝓘(ℝ, F) (L ∘ energyMomentumMap H μ) x ↔
      ∀ (c : ℝ) (Z : 𝔤), c • mvfderiv I H x + mvfderiv I (fun y ↦ μ y Z) x = 0 →
        c = 0 ∧ Z = 0 := by
  by_cases hd : MDifferentiableAt I 𝓘(ℝ) H x ∧ ∀ Z, MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ y Z) x
  · rw [isRegularPoint_iff_surjective_mvfderiv]
    have hT := surjective_iff_forall_eq_zero (L.symm.toLinearMap ∘ₗ
      (mvfderiv I (L ∘ energyMomentumMap H μ) x).toLinearMap)
    refine ((EquivLike.comp_surjective _ L.symm).symm.trans hT).trans
      (forall₂_congr fun c Z ↦ imp_congr_left ?_)
    refine Iff.trans (forall_congr' fun v ↦ ?_) ContinuousLinearMap.ext_iff.symm
    have h₁ := dual_symm_mvfderiv_apply L hd.1 hd.2 (LinearMap.fst ℝ ℝ _) v
    have h₂ := dual_symm_mvfderiv_apply L hd.1 hd.2 (Dual.eval ℝ 𝔤 Z ∘ₗ LinearMap.snd ℝ ℝ _) v
    simp only [LinearMap.fst_apply, LinearMap.comp_apply, LinearMap.snd_apply, Dual.eval_apply,
      energyMomentumMap_fst, energyMomentumMap_snd] at h₁ h₂
    simp [h₁, h₂]
  · -- Otherwise the derivative of `H` or of some `μ_Z` with `Z ≠ 0` is zero.
    refine iff_of_false (fun hr ↦ hd <|
      (mdifferentiableAt_energyMomentumMap_iff L).1 hr.mdifferentiableAt)
      fun h ↦ hd ⟨?_, fun Z ↦ ?_⟩
    · by_contra hH
      exact one_ne_zero
        (h 1 0 (by simp [mvfderiv_zero_of_not_mdifferentiableAt hH, mvfderiv_const])).1
    · by_contra hZ
      obtain ⟨-, rfl⟩ := h 0 Z (by simp [mvfderiv_zero_of_not_mdifferentiableAt hZ])
      exact hZ (by simpa using mdifferentiableAt_const)

end Calculus

/-! ### First integrals and integrable systems -/

namespace SmoothTwoForm

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-- **The components of an energy–momentum map are first integrals.** If the component `μ_Z` is a
first integral of `H`, for instance by Noether's theorem for a momentum map `μ` and an invariant
`H`, then so is every component `c H + μ_Z` of `(H, μ)`. -/
theorem isFirstIntegral_energyMomentumMap {Z : 𝔤} (hZ : σ.IsFirstIntegral H fun x ↦ μ x Z)
    (c : ℝ) : σ.IsFirstIntegral H fun x ↦
      c * (energyMomentumMap H μ x).1 + (energyMomentumMap H μ x).2 Z := by
  refine isFirstIntegral_iff.2 fun x ↦ ?_
  by_cases hx : MDifferentiableAt I 𝓘(ℝ) H x
  · have h := poissonBracket_add_left_eq_zero (isFirstIntegral_iff.1 hZ x)
      (isFirstIntegral_iff.1 ((isFirstIntegral_self H).const_smul c) x) (hx.const_smul c)
    rwa [add_comm] at h
  · -- Where `H` is not differentiable, its Hamiltonian vector field vanishes.
    rw [← neg_poissonBracket, poissonBracket_def,
      hamiltonianVectorField_eq_zero_of_not_mdifferentiableAt hx, SmoothBundleForm.eval₂_zero_left,
      neg_zero]

/-- A linear functional of the energy–momentum map `(H, μ)` Poisson-commutes with every function
with which `H` and the components `μ_{bᵢ}` do. -/
private theorem poissonBracket_comp_energyMomentumMap_left [Finite ι] (b : Basis ι ℝ 𝔤)
    {k : M → ℝ} {x : M} (hμ : ∀ i, MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ y (b i)) x)
    (hHk : σ.poissonBracket H k x = 0) (hμk : ∀ i, σ.poissonBracket (fun y ↦ μ y (b i)) k x = 0)
    (ℓ : Dual ℝ (ℝ × Dual ℝ 𝔤)) : σ.poissonBracket (ℓ ∘ energyMomentumMap H μ) k x = 0 := by
  have := Fintype.ofFinite ι
  have hℓ : ℓ ∘ energyMomentumMap H μ =
      ℓ (1, 0) • H + ∑ i, ℓ (0, b.coord i) • fun y ↦ μ y (b i) := by
    rw [comp_energyMomentumMap b ℓ]
    funext y
    simp [mul_comm]
  -- Differentiable functions which commute with `k` are closed under linear combinations.
  obtain ⟨hs, hs'⟩ := Finset.sum_induction (s := Finset.univ)
    (fun i ↦ ℓ (0, b.coord i) • fun y ↦ μ y (b i))
    (fun g ↦ MDifferentiableAt I 𝓘(ℝ) g x ∧ σ.poissonBracket g k x = 0)
    (fun f g hf hg ↦ ⟨hf.1.add hg.1, poissonBracket_add_left_eq_zero hf.2 hg.2 hg.1⟩)
    ⟨mdifferentiableAt_const, poissonBracket_const_left σ 0 k x⟩
    fun i _ ↦ ⟨(hμ i).const_smul _, by rw [poissonBracket_const_smul_left, hμk i, smul_zero]⟩
  rw [hℓ]
  exact poissonBracket_add_left_eq_zero
    (by rw [poissonBracket_const_smul_left, hHk, smul_zero]) hs' hs

/-- **The components of an energy–momentum map Poisson-commute** at every point where the
Hamiltonian `H` and the components `μ_{bᵢ}` for a finite basis `b` of `𝔤` pairwise do: any two
linear functionals of `(H, μ)` commute there. Only the `μ_{bᵢ}` need to be differentiable. -/
theorem poissonBracket_energyMomentumMap_eq_zero [Finite ι] (b : Basis ι ℝ 𝔤) {x : M}
    (hμ : ∀ i, MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ y (b i)) x)
    (hHμ : ∀ i, σ.poissonBracket H (fun y ↦ μ y (b i)) x = 0)
    (hμμ : ∀ i j, σ.poissonBracket (fun y ↦ μ y (b i)) (fun y ↦ μ y (b j)) x = 0)
    (ℓ ℓ' : Dual ℝ (ℝ × Dual ℝ 𝔤)) :
    σ.poissonBracket (ℓ ∘ energyMomentumMap H μ) (ℓ' ∘ energyMomentumMap H μ) x = 0 := by
  refine poissonBracket_comp_energyMomentumMap_left b hμ ?_ (fun i ↦ ?_) ℓ
  · rw [← neg_poissonBracket, neg_eq_zero]
    refine poissonBracket_comp_energyMomentumMap_left b hμ (poissonBracket_self σ H x)
      (fun j ↦ ?_) ℓ'
    rw [← neg_poissonBracket, hHμ j, neg_zero]
  · rw [← neg_poissonBracket, neg_eq_zero]
    exact poissonBracket_comp_energyMomentumMap_left b hμ (hHμ i) (hμμ · i) ℓ'

/-- **A criterion for integrability.** Let `b` be a basis of `𝔤`. On a manifold of
dimension `2 (dim 𝔤 + 1)`, the energy–momentum map `(H, μ)` of smooth, pairwise Poisson-commuting
functions `H` and `μ_{bᵢ}` which is a submersion on a dense set is, in linear coordinates `L` on
`ℝ × 𝔤*`, a completely integrable system. -/
theorem isIntegrableSystem_energyMomentumMap [FiniteDimensional ℝ E] (b : Basis ι ℝ 𝔤)
    {κ : Type*} [Fintype κ] (L : (ℝ × Dual ℝ 𝔤) ≃ₗ[ℝ] (κ → ℝ))
    (hH : ContMDiff I 𝓘(ℝ) ∞ H) (hμ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x ↦ μ x (b i))
    (hHμ : ∀ i x, σ.poissonBracket H (fun y ↦ μ y (b i)) x = 0)
    (hμμ : ∀ i j x, σ.poissonBracket (fun y ↦ μ y (b i)) (fun y ↦ μ y (b j)) x = 0)
    (hreg : Dense {x | IsRegularPoint I 𝓘(ℝ, κ → ℝ) (L ∘ energyMomentumMap H μ) x})
    (hE : finrank ℝ E = 2 * (finrank ℝ 𝔤 + 1)) :
    σ.IsIntegrableSystem (L ∘ energyMomentumMap H μ) := by
  -- Through `L`, the space `ℝ × 𝔤*` is finite-dimensional, so `𝔤` is and `ι` is finite.
  have : FiniteDimensional ℝ (ℝ × Dual ℝ 𝔤) := L.symm.finiteDimensional
  have : FiniteDimensional ℝ (Dual ℝ 𝔤) :=
    .of_surjective (LinearMap.snd ℝ ℝ (Dual ℝ 𝔤)) LinearMap.snd_surjective
  have : FiniteDimensional ℝ 𝔤 := (Module.finite_dual_iff ℝ).1 this
  have : Finite ι := Module.Finite.finite_basis b
  refine ⟨fun x ↦ (contMDiffAt_energyMomentumMap_iff b L).2 ⟨hH x, fun i ↦ hμ i x⟩,
    fun i j x ↦ ?_, hreg, ?_⟩
  · exact poissonBracket_energyMomentumMap_eq_zero b
      (fun k ↦ (hμ k).mdifferentiable (by simp) x) (hHμ · x) (hμμ · · x)
      ((LinearMap.proj i : (κ → ℝ) →ₗ[ℝ] ℝ) ∘ₗ L.toLinearMap)
      ((LinearMap.proj j : (κ → ℝ) →ₗ[ℝ] ℝ) ∘ₗ L.toLinearMap)
  · have hL := L.finrank_eq
    rw [finrank_prod, finrank_self, Subspace.dual_finrank_eq, finrank_fintype_fun_eq_card] at hL
    rw [hE, ← hL, add_comm]

end SmoothTwoForm

end TauCeti
