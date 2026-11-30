/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Module.Hom
public import TauCeti.LinearAlgebra.Determinant.Complex.LinearMap

/-!
# Complex orientations of real maps intertwining almost complex structures

A real-linear map `F : V → W` intertwining almost complex structures `J` and `J'`
(`TauCeti.IsComplexLinearMap`) is complex linear for the induced complex vector space structures
(`TauCeti.IsComplexLinearMap.toComplexLinearMap`). Its real determinant line
`det (ker F) ⊗ (det (coker F))^*` therefore carries the complex orientation
`LinearMap.IsComplexPositiveDetLine` of the determinant lines of complex-linear maps
(`TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine`). This is how
an elliptic operator between real function spaces which is complex linear for pointwise complex
structures, such as a linearized vortex or Cauchy–Riemann operator, is oriented.

When `F` is onto, its determinant line is the real determinant line of its kernel
(`LinearMap.detLineEquivOfSurjective`). If a real isomorphism `e` from the kernel to a complex
vector space `K` turns `J` into multiplication by `i`, then an element of the determinant line of
`F` is complex positive exactly when its image in the real determinant line of `K` is complex
positive (`TauCeti.IsComplexLinearMap.isComplexPositiveDetLine_iff_of_surjective`). So
the complex orientation of a surjective complex-linear map can be read off any complex coordinates
of its kernel.

When the kernel and cokernel of `F` are finite-dimensional, complex positive elements exist and
any two differ by a positive factor, so they define an orientation of the determinant line of `F`
(`TauCeti.IsComplexLinearMap.complexDetLineOrientation`). For bijective `F` it is the orientation
given by bijectivity (`TauCeti.IsComplexLinearMap.complexDetLineOrientation_of_bijective`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section A.2.
-/

public section

noncomputable section

namespace TauCeti

open Complex

variable {V W K : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup K] [Module ℂ K] [Module ℝ K] [IsScalarTower ℝ ℂ K]
  {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W}

/-- The **complex orientation** of the determinant line of a real map `F` intertwining the almost
complex structures `J` and `J'`: the complex orientation `LinearMap.IsComplexPositiveDetLine` of
`F` regarded as a complex-linear map for the complex vector space structures induced by `J` and
`J'` (`TauCeti.IsComplexLinearMap.toComplexLinearMap`), whose underlying real map is `F`. -/
def IsComplexLinearMap.IsComplexPositiveDetLine (hF : IsComplexLinearMap J J' F) (z : F.detLine) :
    Prop :=
  letI := J.complexModule
  letI := J'.complexModule
  letI := J.complexModule_isScalarTower
  letI := J'.complexModule_isScalarTower
  hF.toComplexLinearMap.IsComplexPositiveDetLine z

/-- The complex orientation of the determinant line of `F` is that of the complex-linear map
`F`. -/
theorem IsComplexLinearMap.isComplexPositiveDetLine_iff (hF : IsComplexLinearMap J J' F)
    (z : F.detLine) :
    hF.IsComplexPositiveDetLine z ↔
      letI := J.complexModule
      letI := J'.complexModule
      letI := J.complexModule_isScalarTower
      letI := J'.complexModule_isScalarTower
      hF.toComplexLinearMap.IsComplexPositiveDetLine z :=
  Iff.rfl

/-- **Complex coordinates of the kernel read off the complex orientation.** Let `F` intertwine the
almost complex structures `J` and `J'` and be onto, and let `e` be a real isomorphism from the
kernel of `F` to a complex vector space `K` with `e (J v) = i • e v`. Then an element of the
determinant line of `F` lies in its complex orientation exactly when the corresponding element of
the real determinant line of `K`, through `LinearMap.detLineEquivOfSurjective` and `e`, is complex
positive. -/
theorem IsComplexLinearMap.isComplexPositiveDetLine_iff_of_surjective
    (hF : IsComplexLinearMap J J' F) (hsurj : Function.Surjective F)
    (e : LinearMap.ker F ≃ₗ[ℝ] K)
    (he : ∀ v w : LinearMap.ker F, (w : V) = J v → e w = I • e v) (z : F.detLine) :
    hF.IsComplexPositiveDetLine z ↔
      IsComplexPositive (LinearEquiv.detLineCongr e (F.detLineEquivOfSurjective hsurj z)) := by
  rw [hF.isComplexPositiveDetLine_iff]
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  let L := hF.toComplexLinearMap
  -- `e`, read on the complex kernel of `L`, commutes with multiplication by `i`.
  let e₁ := (L.kerRestrictScalarsEquiv ℝ).trans e
  have he₁ (v : LinearMap.ker L) : e₁ (I • v) = I • e₁ v :=
    he _ _ ((L.coe_kerRestrictScalarsEquiv_apply ℝ (I • v)).trans
      ((Submodule.coe_smul I v).trans ((J.complexModule_I_smul _).trans
        (congrArg J (L.coe_kerRestrictScalarsEquiv_apply ℝ v).symm))))
  let e₂ : LinearMap.ker L ≃ₗ[ℂ] K :=
    LinearEquiv.ofBijective (LinearMap.complexOfMapISmul e₁.toLinearMap he₁)
      (by rw [LinearMap.coe_complexOfMapISmul]; exact e₁.bijective)
  have he₂ : ((L.kerRestrictScalarsEquiv ℝ).symm.trans (e₂.restrictScalars ℝ) :
      LinearMap.ker (L.restrictScalars ℝ) ≃ₗ[ℝ] K) = e :=
    LinearEquiv.ext fun v ↦ by
      rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, LinearEquiv.ofBijective_apply,
        LinearMap.coe_complexOfMapISmul, LinearEquiv.coe_coe]
      exact congrArg e ((L.kerRestrictScalarsEquiv ℝ).apply_symm_apply v)
  refine (LinearMap.isComplexPositiveDetLine_iff_of_surjective (f := L) hsurj).trans ?_
  rw [← isComplexPositive_detLineCongr_iff e₂, ← LinearEquiv.trans_apply,
    ← LinearEquiv.detLineCongr_trans, he₂]
  -- The two sides differ only in the kernel of `L` viewed as that of `F`.
  exact Iff.rfl

/-! ### The complex orientation -/

section Orientation

variable [FiniteDimensional ℝ (LinearMap.ker F)] [FiniteDimensional ℝ (W ⧸ LinearMap.range F)]

/-- The complex kernel and cokernel of `F`, for the complex vector space structures induced by `J`
and `J'`, are finite-dimensional when the real ones are. -/
private theorem IsComplexLinearMap.finiteDimensional_ker_coker (hF : IsComplexLinearMap J J' F) :
    letI := J.complexModule
    letI := J'.complexModule
    letI := J.complexModule_isScalarTower
    letI := J'.complexModule_isScalarTower
    FiniteDimensional ℂ (LinearMap.ker hF.toComplexLinearMap) ∧
      FiniteDimensional ℂ (W ⧸ LinearMap.range hF.toComplexLinearMap) := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  let L := hF.toComplexLinearMap
  -- The real kernel and cokernel of `L` are those of `F`.
  have hker : FiniteDimensional ℝ (LinearMap.ker (L.restrictScalars ℝ)) :=
    ‹FiniteDimensional ℝ (LinearMap.ker F)›
  have hcoker : FiniteDimensional ℝ (W ⧸ LinearMap.range (L.restrictScalars ℝ)) :=
    ‹FiniteDimensional ℝ (W ⧸ LinearMap.range F)›
  have : FiniteDimensional ℝ (LinearMap.ker L) :=
    Module.Finite.equiv (L.kerRestrictScalarsEquiv ℝ).symm
  have : FiniteDimensional ℝ (W ⧸ LinearMap.range L) :=
    Module.Finite.equiv (L.cokerRestrictScalarsEquiv ℝ)
  exact ⟨Module.Finite.of_restrictScalars_finite ℝ ℂ _,
    Module.Finite.of_restrictScalars_finite ℝ ℂ _⟩

/-- The determinant line of a map `F` intertwining almost complex structures, with
finite-dimensional kernel and cokernel, has a nonzero complex positive element. -/
theorem IsComplexLinearMap.exists_isComplexPositiveDetLine (hF : IsComplexLinearMap J J' F) :
    ∃ z : F.detLine, hF.IsComplexPositiveDetLine z ∧ z ≠ 0 := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  obtain ⟨_, _⟩ := hF.finiteDimensional_ker_coker
  obtain ⟨z, hz⟩ := hF.toComplexLinearMap.exists_isComplexPositiveDetLine
  exact ⟨z, hz, hz.ne_zero⟩

/-- Two complex positive elements of the determinant line of `F` differ by a positive factor. -/
theorem IsComplexLinearMap.IsComplexPositiveDetLine.exists_pos_smul_eq
    {hF : IsComplexLinearMap J J' F} {z w : F.detLine} (hz : hF.IsComplexPositiveDetLine z)
    (hw : hF.IsComplexPositiveDetLine w) : ∃ c : ℝ, 0 < c ∧ w = c • z := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  have := hF.finiteDimensional_ker_coker.2
  rw [hF.isComplexPositiveDetLine_iff] at hz hw
  exact hz.exists_pos_smul_eq hw

/-- The **complex orientation** of the determinant line of a map `F` intertwining almost complex
structures, with finite-dimensional kernel and cokernel: the orientation given by its complex
positive elements (`TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine`). This orients the
determinant line of an operator between real Banach spaces which is complex linear for
complex structures that need not come from complex norms, such as a complex-linear Cauchy–Riemann
operator on Sobolev sections. -/
def IsComplexLinearMap.complexDetLineOrientation (hF : IsComplexLinearMap J J' F) :
    Module.Ray ℝ F.detLine :=
  rayOfNeZero ℝ hF.exists_isComplexPositiveDetLine.choose
    hF.exists_isComplexPositiveDetLine.choose_spec.2

/-- The complex orientation is the orientation of any complex positive element of the
determinant line. -/
theorem IsComplexLinearMap.complexDetLineOrientation_eq (hF : IsComplexLinearMap J J' F)
    {z : F.detLine} (hz : hF.IsComplexPositiveDetLine z) (hz0 : z ≠ 0) :
    hF.complexDetLineOrientation = rayOfNeZero ℝ z hz0 := by
  obtain ⟨c, hc, rfl⟩ := hF.exists_isComplexPositiveDetLine.choose_spec.1.exists_pos_smul_eq hz
  exact (ray_pos_smul _ hc _).symm

/-- **The complex orientation of a bijective map** is the orientation given by bijectivity, that
of the element `1` under `LinearMap.detLineEquivOfBijective`. -/
theorem IsComplexLinearMap.complexDetLineOrientation_of_bijective (hF : IsComplexLinearMap J J' F)
    (hb : Function.Bijective F) :
    hF.complexDetLineOrientation =
      rayOfNeZero ℝ ((F.detLineEquivOfBijective hb).symm 1) (by simp) := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  exact hF.complexDetLineOrientation_eq
    (hF.toComplexLinearMap.isComplexPositiveDetLine_detLineEquivOfBijective_symm_one hb) _

end Orientation

end TauCeti
