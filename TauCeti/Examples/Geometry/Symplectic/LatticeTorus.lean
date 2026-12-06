/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Torus
public import TauCeti.Geometry.Manifold.Instances.AddCircle.LatticeQuotient
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Geometry.Symplectic.Manifold.Quotient
public import TauCeti.Geometry.Symplectic.StandardCompatible
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure.Integral
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Torus
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Translation

/-!
# Examples: the symplectic torus as the quotient of the plane by `ℤ²`

A discrete group acting freely and properly discontinuously by symplectomorphisms on a symplectic
manifold has a symplectic orbit space: the form descends along the orbit projection, a local
diffeomorphism, and the descent is symplectic
(`TauCeti.SmoothTwoForm.isSymplectic_addDescend_iff`). This file runs that construction on its
basic example and checks the result.

The integer lattice `ℤ² ⊆ ℝ²`, the `ℤ`-span of the standard basis of `ℝ × ℝ`
(`TauCeti.Examples.LatticeTorus.lattice`, whose elements are the points `(m, n)` with `m, n ∈ ℤ`
by `TauCeti.Examples.LatticeTorus.mem_lattice_iff`), acts on the plane by translations. It
preserves the area form `dx ∧ dy`, the standard symplectic form `TauCeti.stdSymplecticForm` of
`ℝ × ℝ` (`TauCeti.Examples.LatticeTorus.mpullback_vadd_constSmooth`). So the area form descends to
a symplectic form `ω` on the orbit space `ℝ² / ℤ²`
(`TauCeti.Examples.LatticeTorus.areaForm`, `TauCeti.Examples.LatticeTorus.isSymplectic_areaForm`).

* **The quotient is the torus `T² = (ℝ / ℤ)²`.** The map `[x, y] ↦ ([x], [y])` is a diffeomorphism
  from `ℝ² / ℤ²` to `Fin 2 → AddCircle 1` (`TauCeti.Examples.LatticeTorus.torusDiffeomorph`). It
  pulls the volume form `dt₀ ∧ dt₁` of the torus (`TauCeti.torusVolumeForm`) back to `ω`
  (`TauCeti.Examples.LatticeTorus.mpullback_torusDiffeomorph_torusVolumeForm`).
* **The descended form has area one.** The Liouville measure of `ω`, its symplectic area measure,
  gives the whole quotient mass `1`
  (`TauCeti.Examples.LatticeTorus.liouvilleMeasure_areaForm_univ`). Under the diffeomorphism above
  it is the measure of `dt₀ ∧ dt₁`, whose total mass is its integral over the torus, the product
  of the periods (`TauCeti.integralTopForm_torusVolumeForm`).

The freeness hypothesis cannot be dropped. The group `ℤˣ = {±1} ≅ ℤ/2` acts on the plane by
`x ↦ ±x`, again by symplectomorphisms, but `-1` fixes the origin, so the action is not free
(`TauCeti.Examples.LatticeTorus.not_isCancelSMul_units_int`) and the construction above does not
apply. Indeed the orbit projection is not even a local homeomorphism near the origin
(`TauCeti.Examples.LatticeTorus.not_isLocalHomeomorph_quotientMk_units_int`), so the orbit space
carries no smooth structure in which the projection is a local diffeomorphism: it is a cone, with
the image of the origin as its vertex.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotients by discrete group actions) and
  Chapter 22 (symplectic manifolds).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.2 (symplectic manifolds) and Homework 1 (symplectic tori).
-/

public section

noncomputable section

open Module MeasureTheory Set Submodule
open scoped Manifold ContDiff Topology

namespace TauCeti.Examples.LatticeTorus

/-- The plane `ℝ × ℝ` has dimension `2 * 1`, so a symplectic surface modelled on it has the
Liouville measure `|ω¹ / 1!|`. -/
local instance : Fact (finrank ℝ (ℝ × ℝ) = 2 * 1) := ⟨by simp⟩

/-! ### The integer lattice and its quotient -/

/-- The integer lattice `ℤ² ⊆ ℝ²`: the `ℤ`-span of the standard basis of `ℝ × ℝ`. -/
abbrev lattice : Submodule ℤ (ℝ × ℝ) :=
  span ℤ (range (Basis.finTwoProd ℝ))

/-- The integer lattice consists of the points `(m, n)` with integer coordinates. -/
theorem mem_lattice_iff {x : ℝ × ℝ} : x ∈ lattice ↔ ∃ m n : ℤ, x = ((m : ℝ), (n : ℝ)) := by
  rw [Basis.mem_span_iff_repr_mem]
  simp [Fin.forall_fin_two, Prod.ext_iff, eq_comm]

/-- The orbit space `ℝ² / ℤ²` of the translation action of the integer lattice on the plane. It is
a smooth manifold modelled on `ℝ × ℝ` (`TauCeti.instIsManifoldAddQuotient`). -/
abbrev Torus : Type :=
  AddAction.orbitRel.Quotient lattice (ℝ × ℝ)

/-! ### The descended area form -/

/-- **The integer lattice acts by symplectomorphisms.** Every translation by a lattice point pulls
the area form `dx ∧ dy` of the plane back to itself, as every translation of a vector space
preserves a constant symplectic form (`TauCeti.SymplecticForm.mpullback_const_add_constSmooth`). -/
theorem mpullback_vadd_constSmooth (γ : lattice) :
    SmoothForm.mpullback (γ +ᵥ ·) (contMDiff_const_vadd γ)
        (stdSymplecticForm (V := ℝ)).constSmooth =
      (stdSymplecticForm (V := ℝ)).constSmooth :=
  (stdSymplecticForm (V := ℝ)).mpullback_const_add_constSmooth (γ : ℝ × ℝ)

/-- The symplectic form `ω` of the torus `ℝ² / ℤ²`: the descent of the area form `dx ∧ dy` of the
plane, the unique two-form on the quotient whose pullback to the plane is `dx ∧ dy`
(`TauCeti.SmoothForm.eq_addDescend_iff`). -/
def areaForm : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) Torus :=
  SmoothForm.addDescend (stdSymplecticForm (V := ℝ)).constSmooth mpullback_vadd_constSmooth

/-- The form `ω` pulls back to the area form `dx ∧ dy` along the orbit projection. -/
@[simp]
theorem mpullback_mk_areaForm :
    SmoothForm.mpullback (Quotient.mk (AddAction.orbitRel lattice (ℝ × ℝ)))
        (TauCeti.isLocalDiffeomorph_addQuotientMk (n := ∞)).contMDiff areaForm =
      (stdSymplecticForm (V := ℝ)).constSmooth :=
  SmoothForm.mpullback_addQuotientMk_addDescend

/-- **The quotient of the plane by `ℤ²` is a symplectic manifold**: the descended area form is
closed and nondegenerate. -/
theorem isSymplectic_areaForm : areaForm.IsSymplectic :=
  SmoothTwoForm.isSymplectic_addDescend_iff.2 (SymplecticForm.isSymplectic_constSmooth _)

/-! ### The quotient is the torus `(ℝ / ℤ)²` -/

/-- **The quotient of the plane by `ℤ²` is the torus `T² = (ℝ / ℤ)²`**: the map
`[x, y] ↦ ([x], [y])` is a smooth diffeomorphism from `ℝ² / ℤ²` to `Fin 2 → AddCircle 1`. These are
the circle coordinates of the standard basis
(`Module.Basis.orbitRelQuotientLatticeDiffeomorph`). -/
def torusDiffeomorph :
    Torus ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)⟯
      (Fin 2 → AddCircle (1 : ℝ)) :=
  ((Basis.finTwoProd ℝ).restrictScalars ℤ).orbitRelQuotientLatticeDiffeomorph 1 ∞

/-- The diffeomorphism sends the class of `(x, y)` to the pair of angles `([x], [y])`. -/
theorem torusDiffeomorph_apply_mk (x : ℝ × ℝ) :
    torusDiffeomorph (Quotient.mk _ x) =
      ![(x.1 : AddCircle (1 : ℝ)), (x.2 : AddCircle (1 : ℝ))] := by
  funext i
  fin_cases i <;> simp [torusDiffeomorph]

/-- The diffeomorphism has derivative `v ↦ (v.1, v.2)` at every point. -/
theorem mfderiv_torusDiffeomorph_mk (x v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) torusDiffeomorph
      (Quotient.mk _ x) v = ![v.1, v.2] := by
  funext i
  rw [torusDiffeomorph, Module.Basis.mfderiv_orbitRelQuotientLatticeDiffeomorph_mk _ _ _ (by simp),
    Basis.ofZLatticeBasis_restrictScalars, one_mul]
  fin_cases i <;> simp

/-- **The descended form is the area form of the torus.** The diffeomorphism
`ℝ² / ℤ² ≃ (ℝ / ℤ)²` pulls the volume form `dt₀ ∧ dt₁` of the torus back to the descent `ω` of
`dx ∧ dy`. -/
theorem mpullback_torusDiffeomorph_torusVolumeForm :
    SmoothForm.mpullback torusDiffeomorph torusDiffeomorph.contMDiff
      (torusVolumeForm fun _ : Fin 2 ↦ (1 : ℝ)) = areaForm := by
  rw [areaForm, SmoothForm.eq_addDescend_iff]
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  -- The orbit projection has derivative the identity, so the composite of the projection and the
  -- diffeomorphism has derivative `u ↦ (u.1, u.2)`.
  have hd (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) torusDiffeomorph
        (Quotient.mk _ x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Quotient.mk (AddAction.orbitRel lattice (ℝ × ℝ))) x u) =
        ![u.1, u.2] := by
    rw [lattice.mfderiv_orbitRelQuotient_mk]
    exact mfderiv_torusDiffeomorph_mk x u
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, hd, hd]
  -- Both sides are `v.1 w.2 - v.2 w.1`. The tangent vectors are points of `ℝ × ℝ` only up to
  -- unfolding `TangentSpace`, so the coordinate formulas are chained rather than rewritten.
  refine ((SmoothBundleForm.eval₂_apply _ _ _ _).trans
    (torusVolumeForm_fin_two_apply _ _ _ _)).trans (Eq.trans ?_
      ((SymplecticForm.fromTangentSpace_constSmooth_apply _ x v w).trans
        (stdSymplecticForm_real_apply _ _)).symm)
  change v.1 * w.2 - w.1 * v.2 = v.1 * w.2 - v.2 * w.1
  ring

/-- **The torus `ℝ² / ℤ²` has symplectic area one.** The Liouville measure of the descended form
`ω` gives the whole quotient mass `1`. -/
theorem liouvilleMeasure_areaForm_univ : areaForm.liouvilleMeasure 1 univ = 1 := by
  have : Fact (finrank ℝ (Fin 2 → ℝ) = 2) := ⟨finrank_fin_fun ℝ⟩
  have : Fact (finrank ℝ (ℝ × ℝ) = 2) := ⟨by simp⟩
  -- On the torus, the measure of `dt₀ ∧ dt₁` has total mass the integral of `dt₀ ∧ dt₁`, the
  -- product of the periods, since the density of the form for the orientation of the torus is
  -- nonnegative: on the positive coordinate basis the form is `1`.
  have hτ : (RoughForm.measure (torusVolumeForm fun _ : Fin 2 ↦ (1 : ℝ)).val).real univ = 1 := by
    rw [← RoughForm.integralTopForm_eq_measureReal_univ (torusOrientation fun _ : Fin 2 ↦ (1 : ℝ))
      ((torusVolumeForm fun _ : Fin 2 ↦ (1 : ℝ)).isSmoothForm.of_le zero_le) fun x v ↦ ?_,
      integralTopForm_torusVolumeForm]
    · simp
    rw [RoughForm.toDensity_apply_eq_abs_det_mul _ (orientationAt_torusOrientation _ x).symm v]
    exact mul_nonneg (abs_nonneg _) (zero_le_one.trans (torusVolumeForm_apply_basisFun _ x).ge)
  -- The diffeomorphism carries the measure of `ω`, the pullback of `dt₀ ∧ dt₁`, to the measure of
  -- `dt₀ ∧ dt₁`.
  have hmp := (torusDiffeomorph.toHomeomorph.measurePreserving_measure_mpullback
    (torusDiffeomorph.mdifferentiable (by simp))
    (torusVolumeForm fun _ : Fin 2 ↦ (1 : ℝ)).val).measure_preimage
    (s := univ) nullMeasurableSet_univ
  rw [preimage_univ] at hmp
  rw [SmoothTwoForm.liouvilleMeasure_one, ← mpullback_torusDiffeomorph_torusVolumeForm,
    SmoothForm.coe_mpullback]
  exact hmp.trans ((ENNReal.toReal_eq_one_iff _).1 hτ)

/-! ### A non-free action: the reflection through the origin -/

/-- **The action of `ℤ/2` by `-1` is not free.** The group `ℤˣ = {±1}` acts on the plane by
`x ↦ ±x`, and `-1` fixes the origin, so the freeness hypothesis `IsCancelSMul` of the quotient
construction fails. -/
theorem not_isCancelSMul_units_int : ¬ IsCancelSMul ℤˣ (ℝ × ℝ) := fun _ ↦
  absurd (IsCancelSMul.right_cancel' (G := ℤˣ) (-1) 1 (0 : ℝ × ℝ) (by simp)) (by decide)

/-- **The quotient of the plane by `x ↦ -x` is not locally the plane at the origin.** The orbit
projection for the action of `ℤˣ = {±1}` is not a local homeomorphism: every neighbourhood of the
origin contains a pair of distinct points `x` and `-x` with the same image. So the orbit space
carries no smooth structure in which the projection is a local diffeomorphism. -/
theorem not_isLocalHomeomorph_quotientMk_units_int :
    ¬ IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel ℤˣ (ℝ × ℝ))) := by
  intro h
  obtain ⟨U, hU, hinj⟩ := isLocallyInjective_iff_nhds.1 h.isLocallyInjective 0
  -- The points `(t, 0)` and `(-t, 0)` both lie in `U` for every small `t ≠ 0`.
  have hc : Filter.Tendsto (fun t : ℝ ↦ ((t, 0) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.prodMk continuous_const).tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
  have hc' : Filter.Tendsto (fun t : ℝ ↦ ((-t, 0) : ℝ × ℝ)) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_neg.prodMk continuous_const).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht, hnt⟩, ht0⟩ :=
    (((hc.eventually hU).and (hc'.eventually hU)).and self_mem_nhdsWithin).exists
  have heq := hinj ht hnt (Quotient.sound ⟨-1, by simp⟩)
  have h1 : t = -t := congrArg Prod.fst heq
  exact ht0 (mem_singleton_iff.2 (by linarith))

end TauCeti.Examples.LatticeTorus
