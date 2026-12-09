/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Forms with coefficients in a finite-dimensional space, componentwise

Let `F` be a finite-dimensional real normed space with a basis `b = (bᵢ)`. A smooth `F`-valued
form `φ` is determined by its real components `φⁱ = bⁱ ∘ φ`, the images of `φ` under the
coordinate functionals `bⁱ` of `b`, through `φ = ∑ᵢ φⁱ bᵢ`. This file packages that as a linear
equivalence `SmoothForm I M F k ≃ₗ[ℝ] (ι → SmoothForm I M ℝ k)`
(`TauCeti.SmoothForm.componentsEquiv`) under which the exterior derivative acts componentwise
(`TauCeti.SmoothForm.componentsEquiv_mextDerivₗ`). It reduces the de Rham theory of forms with
values in `F`, for instance in the Lie algebra of a commutative Lie group, to real de Rham theory:

* an `F`-valued form is exact exactly when each of its components is
  (`TauCeti.SmoothForm.mem_range_mextDerivₗ_iff_forall_componentsEquiv`), equivalently when its
  image `ℓ ∘ φ` under every continuous linear functional `ℓ` on `F` is exact
  (`TauCeti.SmoothForm.mem_range_mextDerivₗ_iff_forall_mapCoeff`);
* sending a closed `F`-valued form to the de Rham classes of its components
  (`TauCeti.deRhamCohomology.mkComponents`) is surjective onto `ι → Hᵏ_dR(M)`
  (`TauCeti.deRhamCohomology.mkComponents_surjective`), with kernel the exact forms in positive
  degree (`TauCeti.deRhamCohomology.mkComponents_eq_zero_iff`) and zero kernel in degree zero
  (`TauCeti.deRhamCohomology.mkComponents_zero_injective`). So the closed `F`-valued forms modulo
  the exact ones are `dim F` copies of real de Rham cohomology.

## Main definitions

* `TauCeti.SmoothForm.componentsEquiv b`: the components of `F`-valued forms in the basis `b`.
* `TauCeti.deRhamCohomology.mkComponents b k`: the de Rham classes of the components of a closed
  `F`-valued `k`-form.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §1 (forms with values in a vector space).
-/

public section

noncomputable section

open Module
open scoped Manifold

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι] (b : Basis ι ℝ F)

namespace SmoothForm

section Components

variable [IsManifold I 1 M] {k : ℕ}

/-- The **components** of `F`-valued forms in a basis `b` of `F`: the linear equivalence sending a
form `φ` to its real components `bⁱ ∘ φ`, for the coordinate functionals `bⁱ` of `b`, with inverse
`(φⁱ)ᵢ ↦ ∑ᵢ φⁱ bᵢ`. -/
def componentsEquiv : SmoothForm I M F k ≃ₗ[ℝ] (ι → SmoothForm I M ℝ k) where
  toFun φ i := mapCoeff (LinearMap.toContinuousLinearMap (b.coord i)) φ
  invFun c := ∑ i, mapCoeff ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)) (c i)
  map_add' φ ψ := funext fun i ↦ map_add _ φ ψ
  map_smul' t φ := funext fun i ↦ map_smul _ t φ
  left_inv φ := by
    -- The coordinate expansion `v = ∑ᵢ bⁱ(v) bᵢ`, as an identity of continuous linear maps.
    have h : ∑ i, ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)).comp
        (LinearMap.toContinuousLinearMap (b.coord i)) = ContinuousLinearMap.id ℝ F := by
      ext v
      simp [b.sum_repr]
    simp only [mapCoeff_mapCoeff]
    rw [← LinearMap.sum_apply, ← mapCoeff_sum_left, h, mapCoeff_id, LinearMap.id_apply]
  right_inv c := funext fun j ↦ by
    classical
    -- `bʲ(bᵢ)` is `1` for `i = j` and `0` otherwise.
    have h : ∀ i, (LinearMap.toContinuousLinearMap (b.coord j)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)) =
          (if i = j then (1 : ℝ) else 0) • ContinuousLinearMap.id ℝ ℝ := fun i ↦ by
      ext
      split_ifs with hij <;> simp [hij]
    dsimp only
    simp only [map_sum, mapCoeff_mapCoeff, h, mapCoeff_smul_left, mapCoeff_id]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [ite_eq_right hij, zero_smul, LinearMap.zero_apply]) (by simp), ite_eq_left rfl, one_smul,
      LinearMap.id_apply]

@[simp]
theorem componentsEquiv_apply (φ : SmoothForm I M F k) (i : ι) :
    componentsEquiv b φ i = mapCoeff (LinearMap.toContinuousLinearMap (b.coord i)) φ :=
  (rfl)

theorem componentsEquiv_symm_apply (c : ι → SmoothForm I M ℝ k) :
    (componentsEquiv b).symm c =
      ∑ i, mapCoeff ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)) (c i) :=
  (rfl)

variable [IsManifold I 2 M]

/-- **The exterior derivative acts componentwise**: the components of `dφ` are the exterior
derivatives of the components of `φ`. -/
theorem componentsEquiv_mextDerivₗ (φ : SmoothForm I M F k) (i : ι) :
    componentsEquiv b (mextDerivₗ I k φ) i = mextDerivₗ I k (componentsEquiv b φ i) := by
  simp

/-- The exterior derivative of the form with components `cᵢ` has components `dcᵢ`. -/
theorem mextDerivₗ_componentsEquiv_symm (c : ι → SmoothForm I M ℝ k) :
    mextDerivₗ I k ((componentsEquiv b).symm c) =
      (componentsEquiv b).symm fun i ↦ mextDerivₗ I k (c i) := by
  simp [componentsEquiv_symm_apply]

/-- **Exactness is componentwise**: an `F`-valued form is the exterior derivative of an `F`-valued
form exactly when each of its components in a basis is the exterior derivative of a real form. -/
theorem mem_range_mextDerivₗ_iff_forall_componentsEquiv {φ : SmoothForm I M F (k + 1)} :
    φ ∈ LinearMap.range (mextDerivₗ I k) ↔
      ∀ i, componentsEquiv b φ i ∈ LinearMap.range (mextDerivₗ I k) := by
  refine ⟨fun ⟨ψ, hψ⟩ i ↦ ⟨componentsEquiv b ψ i, by rw [← componentsEquiv_mextDerivₗ, hψ]⟩,
    fun h ↦ ?_⟩
  choose ψ hψ using h
  exact ⟨(componentsEquiv b).symm ψ, by
    simp only [mextDerivₗ_componentsEquiv_symm, hψ, LinearEquiv.symm_apply_apply]⟩

/-- **Exactness is tested by functionals**: a form with values in a finite-dimensional space is
exact exactly when its image under every continuous linear functional is exact. -/
theorem mem_range_mextDerivₗ_iff_forall_mapCoeff {φ : SmoothForm I M F (k + 1)} :
    φ ∈ LinearMap.range (mextDerivₗ I k) ↔
      ∀ ℓ : F →L[ℝ] ℝ, mapCoeff ℓ φ ∈ LinearMap.range (mextDerivₗ I k) :=
  ⟨fun ⟨ψ, hψ⟩ ℓ ↦ ⟨mapCoeff ℓ ψ, by rw [mextDerivₗ_mapCoeff, hψ]⟩, fun h ↦
    (mem_range_mextDerivₗ_iff_forall_componentsEquiv (Module.finBasis ℝ F)).2 fun _ ↦ h _⟩

omit [IsManifold I 1 M] in
/-- A component of a closed `F`-valued form is closed. -/
theorem componentsEquiv_mem_closedForms
    (φ : LinearMap.ker (mextDerivₗ I k : SmoothForm I M F k →ₗ[ℝ] _)) (i : ι) :
    componentsEquiv b (φ : SmoothForm I M F k) i ∈ closedForms I M k := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero, ← componentsEquiv_mextDerivₗ,
    LinearMap.mem_ker.1 φ.property, map_zero, Pi.zero_apply]

end Components

end SmoothForm

namespace deRhamCohomology

variable [IsManifold I 2 M]

variable (I) in
/-- The **de Rham classes of the components** of a closed `F`-valued `k`-form in a basis `b` of
`F`. -/
def mkComponents (k : ℕ) :
    LinearMap.ker (mextDerivₗ I k : SmoothForm I M F k →ₗ[ℝ] _) →ₗ[ℝ]
      (ι → deRhamCohomology I M k) :=
  LinearMap.pi fun i ↦ (mk I k).comp <| LinearMap.codRestrict (closedForms I M k)
    ((LinearMap.proj i).comp ((SmoothForm.componentsEquiv b).toLinearMap.comp
      (LinearMap.ker _).subtype)) fun φ ↦
        SmoothForm.componentsEquiv_mem_closedForms b φ i

@[simp]
theorem mkComponents_apply {k : ℕ}
    (φ : LinearMap.ker (mextDerivₗ I k : SmoothForm I M F k →ₗ[ℝ] _)) (i : ι) :
    mkComponents I b k φ i =
      mk I k ⟨SmoothForm.componentsEquiv b (φ : SmoothForm I M F k) i,
        SmoothForm.componentsEquiv_mem_closedForms b φ i⟩ :=
  (rfl)

/-- **Every tuple of de Rham classes is the tuple of classes of the components of a closed
`F`-valued form.** -/
theorem mkComponents_surjective (k : ℕ) : Function.Surjective (mkComponents I (M := M) b k) := by
  intro x
  choose c hc using fun i ↦ mk_surjective I k (x i)
  -- The form with the closed components `cᵢ` is closed.
  have hφ : (SmoothForm.componentsEquiv b).symm (fun i ↦ (c i : SmoothForm I M ℝ k)) ∈
      LinearMap.ker (mextDerivₗ I k) := by
    rw [LinearMap.mem_ker, SmoothForm.mextDerivₗ_componentsEquiv_symm]
    simp only [(mem_closedForms_iff_mextDerivₗ_eq_zero I _).1 (c _).property]
    exact map_eq_zero_iff _ (LinearEquiv.injective _) |>.2 rfl
  refine ⟨⟨_, hφ⟩, funext fun i ↦ ?_⟩
  rw [mkComponents_apply, ← hc i]
  congr 1
  exact Subtype.ext (by simp only [LinearEquiv.apply_symm_apply])

/-- **A closed `F`-valued form of positive degree has zero component classes exactly when it is
exact.** -/
theorem mkComponents_eq_zero_iff {k : ℕ}
    (φ : LinearMap.ker (mextDerivₗ I (k + 1) : SmoothForm I M F (k + 1) →ₗ[ℝ] _)) :
    mkComponents I b (k + 1) φ = 0 ↔
      (φ : SmoothForm I M F (k + 1)) ∈ LinearMap.range (mextDerivₗ I k) := by
  rw [SmoothForm.mem_range_mextDerivₗ_iff_forall_componentsEquiv b, funext_iff]
  simp only [mkComponents_apply, Pi.zero_apply, mk_eq_zero_iff, exactForms_succ]

/-- **In degree zero the component classes determine a closed `F`-valued form.** -/
theorem mkComponents_zero_injective : Function.Injective (mkComponents I (M := M) b 0) := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ ↦ Subtype.ext ?_
  have h : ∀ i, SmoothForm.componentsEquiv b (φ : SmoothForm I M F 0) i = 0 := fun i ↦ by
    simpa only [mkComponents_apply, Pi.zero_apply, mk_eq_zero_iff, exactForms_zero,
      Submodule.mem_bot] using congrFun hφ i
  rw [Submodule.coe_zero, ← (SmoothForm.componentsEquiv b).map_eq_zero_iff]
  exact funext h

end deRhamCohomology

end TauCeti
