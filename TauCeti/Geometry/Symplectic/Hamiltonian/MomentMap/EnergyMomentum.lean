/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable.EnergyMomentumMap

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The energy–momentum map of a momentum map with values in `𝔤*`

The **energy–momentum map** of a Hamiltonian `H : M → ℝ` and a map `μ : M → 𝔤*`, such as the
momentum map of a Lie algebra action, is the map `(H, μ) : M → ℝ × 𝔤*`
(`TauCeti.dualEnergyMomentumMap`). It extends the energy–momentum map `(H, J) : M → ℝ²` of a
Hamiltonian and a single function (`TauCeti.energyMomentumMap`) to a Lie algebra `𝔤` of any
dimension. For a one-dimensional `𝔤` with basis vector `Z₀`, the identification
`(e, ν) ↦ (e, ν Z₀)` of `ℝ × 𝔤*` with `ℝ²` (`TauCeti.dualEnergyMomentumEquivFinTwo`) carries
`(H, μ)` to `(H, μ_{Z₀})` (`TauCeti.dualEnergyMomentumEquivFinTwo_comp_dualEnergyMomentumMap`).

The algebraic dual `𝔤*` carries no topology, so for a finite-dimensional `𝔤` the calculus of
`(H, μ)` is stated after a linear identification `L` of `ℝ × 𝔤*` with a normed space, for instance
by the coordinates of a basis. No statement depends on the choice of `L`:

* `L ∘ (H, μ)` is `C^n` at a point exactly when `H` and every component `μ_Z = ⟨μ, Z⟩` are
  (`TauCeti.contMDiffAt_comp_dualEnergyMomentumMap_iff`);
* its derivative is `v ↦ L (dH(v), dμ(v))`
  (`TauCeti.mvfderiv_comp_dualEnergyMomentumMap_apply`);
* it is a submersion at a point exactly when `c dH + dμ_Z = 0` only for `c = 0` and `Z = 0`
  (`TauCeti.isRegularPoint_comp_dualEnergyMomentumMap_iff`).

Let now `μ` be a momentum map of an infinitesimal action `Z ↦ Z_M`. If `dH` vanishes on every
`Z_M`, in particular if `H` is invariant under a group action with momentum map `μ`, then every
component `c H + μ_Z` of `(H, μ)` is a first integral of `H`
(`TauCeti.SmoothTwoForm.IsMomentMap.isFirstIntegral_dualEnergyMomentumMap`,
`TauCeti.SmoothTwoForm.IsMomentMap.isFirstIntegral_dualEnergyMomentumMap_of_smul_invariant`). For a
nondegenerate form the converse holds
(`TauCeti.SmoothTwoForm.IsMomentMap.forall_isFirstIntegral_dualEnergyMomentumMap_iff`), and the
regular points of `(H, μ)` are the points where the action is locally free and the Hamiltonian
vector field of `H` is none of the generated vectors `Z_M(x)`
(`TauCeti.SmoothTwoForm.IsMomentMap.isRegularPoint_comp_dualEnergyMomentumMap_iff`). For an
invariant `H` and a coadjoint-equivariant `μ`, the map `(H, μ)` is equivariant for the trivial
action on `ℝ` and the coadjoint action on `𝔤*`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.dualEnergyMomentumMap_smul`).

## References

* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Section 11.4 (Noether's theorem for momentum maps).
* R. H. Cushman and L. M. Bates, *Global Aspects of Classical Integrable Systems*, 2nd ed.,
  Birkhäuser, 2015 (energy–momentum maps of mechanical systems with symmetry).
-/

public section

noncomputable section

open Function Module
open scoped ContDiff Manifold

namespace TauCeti

variable {M 𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]

/-- The **energy–momentum map** `(H, μ) : M → ℝ × 𝔤*` of a Hamiltonian `H` and a map `μ` with values
in the dual of `𝔤`, such as the momentum map of an action of a Lie algebra `𝔤`. The energy–momentum
map `TauCeti.energyMomentumMap` pairs `H` with a single real-valued function instead. -/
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

/-! ### One-dimensional Lie algebras -/

section FinTwo

variable {ι : Type*} [Unique ι]

/-- For a one-dimensional `𝔤` with basis vector `Z₀`, the identification `(e, ν) ↦ (e, ν Z₀)` of
`ℝ × 𝔤*` with `ℝ²`. -/
def dualEnergyMomentumEquivFinTwo (b : Basis ι ℝ 𝔤) : (ℝ × Dual ℝ 𝔤) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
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
  rw [isRegularPoint_iff_surjective_mvfderiv]
  by_cases hd : MDifferentiableAt I 𝓘(ℝ) H x ∧ ∀ Z, MDifferentiableAt I 𝓘(ℝ) (fun y ↦ μ y Z) x
  · have hT := surjective_iff_forall_eq_zero (L.symm.toLinearMap ∘ₗ
      (mvfderiv I (L ∘ dualEnergyMomentumMap H μ) x).toLinearMap)
    refine ((EquivLike.comp_surjective _ L.symm).symm.trans hT).trans
      (forall₂_congr fun c Z ↦ imp_congr_left ?_)
    refine Iff.trans (forall_congr' fun v ↦ ?_) ContinuousLinearMap.ext_iff.symm
    have h₁ := dual_symm_mvfderiv_apply L hd.1 hd.2 (LinearMap.fst ℝ ℝ _) v
    have h₂ := dual_symm_mvfderiv_apply L hd.1 hd.2 (Dual.eval ℝ 𝔤 Z ∘ₗ LinearMap.snd ℝ ℝ _) v
    simp only [LinearMap.fst_apply, LinearMap.comp_apply, LinearMap.snd_apply, Dual.eval_apply,
      dualEnergyMomentumMap_fst, dualEnergyMomentumMap_snd] at h₁ h₂
    simp [h₁, h₂]
  · -- Otherwise the derivative is zero, and so is that of `H` or of some `μ_Z` with `Z ≠ 0`.
    refine iff_of_false (fun hs ↦ ?_) fun h ↦ hd ⟨?_, fun Z ↦ ?_⟩
    · obtain ⟨v, hv⟩ := hs (L (1, 0))
      rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt
        (mt (mdifferentiableAt_comp_dualEnergyMomentumMap_iff L).1 hd)] at hv
      exact zero_ne_one (congrArg Prod.fst (L.injective ((map_zero L).trans (by simpa using hv))))
    · by_contra hH
      have hH0 : mvfderiv I H x = 0 := by
        simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hH]
      exact one_ne_zero (h 1 0 (by simp [hH0, mvfderiv_const])).1
    · by_contra hZ
      obtain ⟨-, rfl⟩ := h 0 Z (by simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hZ])
      exact hZ (by simpa using mdifferentiableAt_const)

end Calculus

/-! ### The energy–momentum map of a momentum map -/

namespace SmoothTwoForm

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {H : M → ℝ} {μ : M → Dual ℝ 𝔤}

namespace IsMomentMap

/-- At a point `x` where `dH(Z_M) = 0`, the component `c H + μ_Z` of the energy–momentum map
Poisson-commutes with `H`. Where `H` is not differentiable the hypothesis is empty. -/
private theorem poissonBracket_dualEnergyMomentumMap_eq_zero (h : σ.IsMomentMap a μ) (c : ℝ)
    {Z : 𝔤} {x : M} (hH : MDifferentiableAt I 𝓘(ℝ) H x → mvfderiv I H x (a Z x) = 0) :
    σ.poissonBracket (fun y ↦ c * (dualEnergyMomentumMap H μ y).1 +
      (dualEnergyMomentumMap H μ y).2 Z) H x = 0 := by
  simp only [dualEnergyMomentumMap_fst, dualEnergyMomentumMap_snd]
  by_cases hx : (σ.flat x).IsInvertible
  swap
  · exact poissonBracket_eq_zero_of_not_isInvertible_flat hx _ _
  rw [← neg_poissonBracket, neg_eq_zero, σ.poissonBracket_eq_mvfderiv]
  by_cases hHx : MDifferentiableAt I 𝓘(ℝ) H x
  · have hZ : σ.hamiltonianVectorField (fun y ↦ μ y Z) x = a Z x :=
      (hamiltonianVectorField_eq_iff_of_isInvertible_flat hx).2 fun w ↦ h.eval₂_apply Z x w
    have hadd : σ.hamiltonianVectorField (fun y ↦ c * H y + μ y Z) x =
        c • σ.hamiltonianVectorField H x + a Z x := by
      rw [← hZ, ← hamiltonianVectorField_const_smul]
      exact hamiltonianVectorField_add (hHx.const_smul c) (h.mdifferentiableAt Z x)
    rw [hadd, map_add, map_smul, hH hHx, ← σ.poissonBracket_eq_mvfderiv, poissonBracket_self,
      smul_zero, add_zero]
  · simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hHx]

/-- **The components of the energy–momentum map are first integrals.** Let `μ` be a momentum map
and let `dH` vanish on the vector field `Z_M` generated by `Z`. Then the component `c H + μ_Z` of
the energy–momentum map `(H, μ)` is a first integral of `H`. -/
theorem isFirstIntegral_dualEnergyMomentumMap (h : σ.IsMomentMap a μ) (c : ℝ) {Z : 𝔤}
    (hH : ∀ x, mvfderiv I H x (a Z x) = 0) :
    σ.IsFirstIntegral H fun x ↦
      c * (dualEnergyMomentumMap H μ x).1 + (dualEnergyMomentumMap H μ x).2 Z :=
  isFirstIntegral_iff.2 fun x ↦ h.poissonBracket_dualEnergyMomentumMap_eq_zero c fun _ ↦ hH x

variable [FiniteDimensional ℝ E]

/-- **Infinitesimal invariance and first integrals.** Let `μ` be a momentum map for a nondegenerate
form. All components `c H + μ_Z` of the energy–momentum map `(H, μ)` are first integrals of `H`
exactly when `dH` vanishes on every generated vector field `Z_M`, that is, when `H` is
infinitesimally invariant. -/
theorem forall_isFirstIntegral_dualEnergyMomentumMap_iff (h : σ.IsMomentMap a μ)
    (hσ : σ.IsNondegenerate) :
    (∀ (c : ℝ) (Z : 𝔤), σ.IsFirstIntegral H fun x ↦
        c * (dualEnergyMomentumMap H μ x).1 + (dualEnergyMomentumMap H μ x).2 Z) ↔
      ∀ (Z : 𝔤) (x : M), mvfderiv I H x (a Z x) = 0 := by
  refine ⟨fun hc Z ↦ (h.poissonBracket_eq_zero_iff hσ H Z).1 (funext fun x ↦ ?_),
    fun hH c Z ↦ h.isFirstIntegral_dualEnergyMomentumMap c (hH Z)⟩
  simpa using isFirstIntegral_iff.1 (hc 0 Z) x

/-- **Regular points of the energy–momentum map of a momentum map.** Let `μ` be a momentum map of an
action of a finite-dimensional Lie algebra for a nondegenerate form. The energy–momentum map
`(H, μ)`, read in a normed space through a linear identification `L`, is a submersion at a point `x`
exactly when the action is locally free at `x` and the Hamiltonian vector of `H` at `x` is not one
of the generated vectors `Z_M(x)`. -/
theorem isRegularPoint_comp_dualEnergyMomentumMap_iff [FiniteDimensional ℝ 𝔤]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : (ℝ × Dual ℝ 𝔤) ≃ₗ[ℝ] F)
    (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate) {x : M} :
    IsRegularPoint I 𝓘(ℝ, F) (L ∘ dualEnergyMomentumMap H μ) x ↔
      a.isotropy x = ⊥ ∧ ∀ Z, σ.hamiltonianVectorField H x ≠ a Z x := by
  -- By nondegeneracy, `c dH + dμ_Z = 0` exactly when `c X_H(x) + Z_M(x) = 0`.
  have hx := hσ.isInvertible_flat x
  have key (c : ℝ) (Z : 𝔤) : c • mvfderiv I H x + mvfderiv I (fun y ↦ μ y Z) x = 0 ↔
      c • σ.hamiltonianVectorField H x + a Z x = 0 := by
    rw [← h.hamiltonianVectorField_eq hσ Z, ← map_eq_zero_iff (σ.flat x) hx.injective, map_add,
      map_smul, flat_hamiltonianVectorField_of_isInvertible hx,
      flat_hamiltonianVectorField_of_isInvertible hx]
  rw [TauCeti.isRegularPoint_comp_dualEnergyMomentumMap_iff L]
  simp only [key, LieSubalgebra.eq_bot_iff, InfinitesimalAction.mem_isotropy_iff]
  refine ⟨fun hr ↦ ⟨fun Z hZ ↦ (hr 0 Z (by simp [hZ])).2, fun Z hZ ↦ ?_⟩,
    fun ⟨hfree, hX⟩ c Z hcZ ↦ ?_⟩
  · exact one_ne_zero (hr 1 (-Z) (by simp [hZ])).1
  · obtain rfl : c = 0 := by
      by_contra hc
      refine hX (-(c⁻¹ • Z)) ?_
      rw [map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, ← smul_neg,
        ← eq_neg_of_add_eq_zero_left hcZ, inv_smul_smul₀ hc]
    exact ⟨rfl, hfree Z (by simpa using hcZ)⟩

end IsMomentMap

/-! ### Invariant Hamiltonians of group actions -/

section Group

variable {E H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H₀ G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {H : M → ℝ} {μ : M → Dual ℝ (GroupLieAlgebra I G)}

-- The coadjoint representation only needs a `C¹` Lie group.
attribute [local instance] lieGroupOne

/-- **Invariant Hamiltonians.** Let `μ` be a momentum map of an action of a Lie group. If the
Hamiltonian `H` is invariant under the group, then every component `c H + μ_ξ` of the
energy–momentum map `(H, μ)` is a first integral of `H`. -/
theorem IsMomentMap.isFirstIntegral_dualEnergyMomentumMap_of_smul_invariant [CompleteSpace E']
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hH : ∀ (g : G) x, H (g • x) = H x) (c : ℝ) (ξ : GroupLieAlgebra I G) :
    σ.IsFirstIntegral H fun x ↦
      c * (dualEnergyMomentumMap H μ x).1 + (dualEnergyMomentumMap H μ x).2 ξ := by
  refine isFirstIntegral_iff.2 fun x ↦
    h.poissonBracket_dualEnergyMomentumMap_eq_zero c fun hHx ↦ ?_
  rw [InfinitesimalAction.fundamental_apply]
  exact mvfderiv_fundamentalVectorField_eq_zero_of_smul_invariant hHx
    ((ContMDiffSMul.contMDiff_smul_const (n := ∞) x).mdifferentiableAt (by simp)) (hH · x) ξ

/-- **Conservation of the energy–momentum map for an invariant Hamiltonian.** Let `μ` be a momentum
map of an action of a Lie group and `X` a Hamiltonian vector field of an invariant function `H`.
Then the energy–momentum map `(H, μ)` is constant along every integral curve of `X` on a
preconnected set of times along which `H` is differentiable. -/
theorem IsMomentMap.dualEnergyMomentumMap_eq_of_isMIntegralCurveOn_of_smul_invariant
    [CompleteSpace E'] (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hHG : ∀ (g : G) x, H (g • x) = H x) {X : (x : M) → TangentSpace I' x}
    (hX : σ.IsHamiltonianVectorField H X) {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ X s) (hH : ∀ t ∈ s, MDifferentiableAt I' 𝓘(ℝ) H (γ t))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    dualEnergyMomentumMap H μ (γ t) = dualEnergyMomentumMap H μ (γ t₀) :=
  dualEnergyMomentumMap_eq_iff.2 ⟨hX.apply_eq_of_isMIntegralCurveOn hs hγ hH ht₀ ht,
    h.apply_eq_of_isMIntegralCurveOn_of_smul_invariant hHG hX hs hγ hH ht₀ ht⟩

/-- **Equivariance of the energy–momentum map.** For a coadjoint-equivariant momentum map `μ` and an
invariant Hamiltonian `H`, the energy–momentum map `(H, μ)` is equivariant for the trivial action on
`ℝ` and the coadjoint action on `𝔤*`. -/
theorem IsEquivariantMomentMap.dualEnergyMomentumMap_smul [CompleteSpace E']
    (h : σ.IsEquivariantMomentMap μ) (hH : ∀ (g : G) x, H (g • x) = H x) (g : G) (x : M) :
    dualEnergyMomentumMap H μ (g • x) =
      Prod.map id (Lie.coadjointRepresentation ℝ I G g) (dualEnergyMomentumMap H μ x) :=
  dualEnergyMomentumMap_eq_iff.2 ⟨hH g x, h.apply_smul g x⟩

end Group

end SmoothTwoForm

end TauCeti
