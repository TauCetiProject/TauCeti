/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Module.Hom
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.LinearAlgebra.Determinant.Augmentation
public import TauCeti.LinearAlgebra.Determinant.Complex.Complement
public import TauCeti.LinearAlgebra.Determinant.Complex.Prod
public import TauCeti.LinearAlgebra.Determinant.Sign
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Geometry.Symplectic.Finrank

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
of its kernel. In particular, if `F` is augmented by finitely many conditions `g : V → K`, with
`g ∘ J = i • g` and `F.prod g` bijective, the identification `det F ≃ det K` of the augmented map
(`LinearMap.detLineEquivOfBijectiveProd`) sends complex positive elements to complex positive
elements (`TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine.`
`isComplexPositive_detLineEquivOfBijectiveProd`).

When the kernel and cokernel of `F` are finite-dimensional, complex positive elements exist and
any two differ by a positive factor, so they define an orientation of the determinant line of `F`
(`TauCeti.IsComplexLinearMap.complexDetLineOrientation`). For bijective `F` it is the orientation
given by bijectivity (`TauCeti.IsComplexLinearMap.complexDetLineOrientation_of_bijective`), so its
sign `Module.Ray.detLineSign` is `1`
(`TauCeti.IsComplexLinearMap.detLineSign_complexDetLineOrientation_of_bijective`).
Transport along a commuting square of isomorphisms intertwining the almost complex structures
carries the complex orientation of one map to that of the other
(`TauCeti.IsComplexLinearMap.map_detLineCongr_complexDetLineOrientation`). Transport along
isomorphisms anticommuting with them multiplies complex positive elements by `(-1) ^ (k + c)`,
where `2 k` and `2 c` are the real dimensions of the kernel and the cokernel
(`TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_detLineCongr`). In
particular, negating both almost complex structures does so
(`TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_neg_neg`).

For a complex-linear map between complex modules, with the almost complex structures of
multiplication by `i`, the complex positive elements are those of the complex-linear map itself
(`TauCeti.IsComplexLinearMap.isComplexPositiveDetLine_ofComplexModule_iff`).

The direct sum of complex positive elements of the determinant lines of `F` and `G` is complex
positive for `F ⊕ G`, with the product almost complex structures
(`TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine.detLineProdMapEquiv_symm_tmul`): the
complex orientation of a direct sum is the direct sum of the complex orientations.

Isomorphisms of the kernels and of the cokernels of two such maps which intertwine the almost
complex structures carry complex positive elements to complex positive elements
(`TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine.detLineCongrKerCoker`), and so complex
orientations to complex orientations
(`TauCeti.IsComplexLinearMap.map_detLineCongrKerCoker_complexDetLineOrientation`), even when they
do not come from maps of the domains and codomains: for instance, lowering the exponent of Sobolev
spaces identifies the kernels and cokernels of an elliptic operator realized at two exponents.

A complement `H` of the range of `F` stable under `J'` identifies the determinant line with
`det (ker F) ⊗ (det H)^*` (`LinearMap.detLineEquivOfIsCompl`). The complex orientation is then the
complex orientation of the kernel tensored with the dual of that of `H`
(`TauCeti.IsComplexLinearMap.isComplexPositiveDetLine_iff_of_isCompl`). A real basis of the form
`(v₀, J v₀, …, v_(n-1), J v_(n-1))`, the complex frame of `v`
(`TauCeti.AlmostComplexStructure.complexRealFrame`), is complex positive
(`TauCeti.AlmostComplexStructure.isComplexPositive_ιMulti_complexRealFrame`), so complex frames
`(a₀, J a₀, …)` of the kernel and `(u₀, J' u₀, …)` of `H` orient the determinant line complexly
(`TauCeti.IsComplexLinearMap.isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul`). This is
how the complex orientation of an elliptic operator is read through harmonic representatives of
its kernel and cokernel.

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

/-- The complex orientation of the determinant line of `F`, read through the explicit
identification `LinearMap.detLineCongrOfEq` of the determinant lines of `F` and of the real map
underlying the complex-linear map `F`
(`TauCeti.IsComplexLinearMap.restrictScalars_toComplexLinearMap`). -/
theorem IsComplexLinearMap.isComplexPositiveDetLine_iff_detLineCongrOfEq
    (hF : IsComplexLinearMap J J' F) (z : F.detLine) :
    hF.IsComplexPositiveDetLine z ↔
      letI := J.complexModule
      letI := J'.complexModule
      letI := J.complexModule_isScalarTower
      letI := J'.complexModule_isScalarTower
      hF.toComplexLinearMap.IsComplexPositiveDetLine
        (LinearMap.detLineCongrOfEq hF.restrictScalars_toComplexLinearMap.symm z) := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  -- The real map underlying `hF.toComplexLinearMap` is `F` by definition, across the
  -- `restrictScalars` wrapper and the real module structures induced by `J` and `J'`, so the
  -- identification `detLineCongrOfEq` is the identity (`LinearMap.detLineCongrOfEq_rfl`).
  exact iff_of_eq
    (congrArg _ (LinearEquiv.congr_fun (LinearMap.detLineCongrOfEq_rfl (f := F)) z).symm)

/-- The complex orientation of the determinant line of a continuous map `F`, read through the
identification `LinearMap.detLineCongrOfEq` of the determinant lines of `F` and of the real map
underlying the continuous complex-linear map `F`
(`TauCeti.IsComplexLinearMap.toComplexContinuousLinearMap`). -/
theorem IsComplexLinearMap.isComplexPositiveDetLine_iff_toComplexContinuousLinearMap
    [TopologicalSpace V] [TopologicalSpace W] {F : V →L[ℝ] W}
    (hF : IsComplexLinearMap J J' (F : V →ₗ[ℝ] W)) (z : (F : V →ₗ[ℝ] W).detLine) :
    letI := J.complexModule
    letI := J'.complexModule
    letI := J.complexModule_isScalarTower
    letI := J'.complexModule_isScalarTower
    ∀ h : (F : V →ₗ[ℝ] W) = (hF.toComplexContinuousLinearMap : V →ₗ[ℂ] W).restrictScalars ℝ,
      hF.IsComplexPositiveDetLine z ↔
        (hF.toComplexContinuousLinearMap : V →ₗ[ℂ] W).IsComplexPositiveDetLine
          (LinearMap.detLineCongrOfEq h z) := by
  rw [hF.coe_toComplexContinuousLinearMap]
  exact fun _ ↦ hF.isComplexPositiveDetLine_iff_detLineCongrOfEq z

/-- Complex positivity in the determinant line of `F` depends only on the almost complex
structures, not on the proof that `F` intertwines them. -/
theorem IsComplexLinearMap.isComplexPositiveDetLine_congr {J₁ J₂ : AlmostComplexStructure V}
    {J₁' J₂' : AlmostComplexStructure W} (h₁ : IsComplexLinearMap J₁ J₁' F)
    (h₂ : IsComplexLinearMap J₂ J₂' F) (hJ : J₁ = J₂) (hJ' : J₁' = J₂') {z : F.detLine} :
    h₁.IsComplexPositiveDetLine z ↔ h₂.IsComplexPositiveDetLine z := by
  subst hJ hJ'
  rfl

/-- A positive multiple of a complex positive element of the determinant line of `F` is complex
positive. -/
theorem IsComplexLinearMap.IsComplexPositiveDetLine.smul {hF : IsComplexLinearMap J J' F}
    {z : F.detLine} (hz : hF.IsComplexPositiveDetLine z) {c : ℝ} (hc : 0 < c) :
    hF.IsComplexPositiveDetLine (c • z) := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  exact LinearMap.IsComplexPositiveDetLine.smul (f := hF.toComplexLinearMap) hz hc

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
        LinearMap.coe_complexOfMapISmul, LinearEquiv.coe_toLinearMap]
      exact congrArg e ((L.kerRestrictScalarsEquiv ℝ).apply_symm_apply v)
  refine (LinearMap.isComplexPositiveDetLine_iff_of_surjective (f := L) hsurj).trans ?_
  rw [← isComplexPositive_detLineCongr_iff e₂, ← LinearEquiv.trans_apply,
    ← LinearEquiv.detLineCongr_trans, he₂]
  -- The two sides differ only in the kernel of `L` viewed as that of `F`.
  exact Iff.rfl

/-- **Complex-linear conditions preserve complex orientations.** Let `F` intertwine the almost
complex structures `J` and `J'`, and let `g : V → K` be conditions with values in a
finite-dimensional complex vector space, turning `J` into multiplication by `i`. If the augmented
map `F.prod g` is bijective, the identification `det F ≃ det K`
(`LinearMap.detLineEquivOfBijectiveProd`) sends complex positive elements of the determinant line
of `F` to complex positive elements of `det K`. -/
theorem IsComplexLinearMap.IsComplexPositiveDetLine.isComplexPositive_detLineEquivOfBijectiveProd
    [FiniteDimensional ℝ K] {hF : IsComplexLinearMap J J' F} {g : V →ₗ[ℝ] K}
    (hg : ∀ v, g (J v) = I • g v) (h : Function.Bijective (F.prod g)) {z : F.detLine}
    (hz : hF.IsComplexPositiveDetLine z) :
    IsComplexPositive (F.detLineEquivOfBijectiveProd g h z) := by
  -- `F` is onto, and `g` maps its kernel isomorphically onto `K`, turning `J` into `i`.
  rw [LinearMap.detLineEquivOfBijectiveProd_eq_detLineEquivOfSurjective_trans,
    LinearEquiv.trans_apply]
  refine (hF.isComplexPositiveDetLine_iff_of_surjective _ _ (fun v w hvw ↦ ?_) z).1 hz
  simp [hvw, hg]

/-! ### Complex modules -/

section OfComplexModule

/-- Complex positivity in the determinant line of a complex-linear map is unchanged when the
complex module structures are replaced by equal ones and the map by one with the same underlying
real map. -/
private theorem isComplexPositiveDetLine_congr_module {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {m m' : Module ℂ M} {n n' : Module ℂ N} (hm : m' = m)
    (hn : n' = n) (tm : letI := m; IsScalarTower ℝ ℂ M) (tm' : letI := m'; IsScalarTower ℝ ℂ M)
    (tn : letI := n; IsScalarTower ℝ ℂ N) (tn' : letI := n'; IsScalarTower ℝ ℂ N)
    (f : letI := m; letI := n; M →ₗ[ℂ] N) (f' : letI := m'; letI := n'; M →ₗ[ℂ] N)
    (hf : (letI := m; letI := n; f.restrictScalars ℝ) =
      (letI := m'; letI := n'; f'.restrictScalars ℝ))
    (z : (letI := m; letI := n; f.restrictScalars ℝ).detLine) :
    (letI := m'; letI := n'; f'.IsComplexPositiveDetLine (LinearMap.detLineCongrOfEq hf z)) ↔
      (letI := m; letI := n; f.IsComplexPositiveDetLine z) := by
  subst hm hn
  obtain rfl : f' = f := LinearMap.restrictScalars_injective ℝ hf.symm
  simp only [LinearMap.detLineCongrOfEq_rfl, LinearEquiv.refl_apply]

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [Module ℂ M] [IsScalarTower ℝ ℂ M]
  [AddCommGroup N] [Module ℝ N] [Module ℂ N] [IsScalarTower ℝ ℂ N]

/-- **Complex modules.** For the almost complex structures of multiplication by `i` on complex
modules (`TauCeti.AlmostComplexStructure.ofComplexModule`), the complex orientation of the
determinant line of a complex-linear map `f` is its complex orientation
`LinearMap.IsComplexPositiveDetLine`. The complex structures induced by these almost complex
structures are the given ones (`TauCeti.AlmostComplexStructure.complexModule_ofComplexModule`). -/
theorem IsComplexLinearMap.isComplexPositiveDetLine_ofComplexModule_iff {f : M →ₗ[ℂ] N}
    (hf : IsComplexLinearMap (AlmostComplexStructure.ofComplexModule M)
      (AlmostComplexStructure.ofComplexModule N) (f.restrictScalars ℝ))
    (z : (f.restrictScalars ℝ).detLine) :
    hf.IsComplexPositiveDetLine z ↔ f.IsComplexPositiveDetLine z := by
  have h := isComplexPositiveDetLine_congr_module
    AlmostComplexStructure.complexModule_ofComplexModule
    AlmostComplexStructure.complexModule_ofComplexModule inferInstance
    (AlmostComplexStructure.ofComplexModule M).complexModule_isScalarTower inferInstance
    (AlmostComplexStructure.ofComplexModule N).complexModule_isScalarTower f hf.toComplexLinearMap
    hf.restrictScalars_toComplexLinearMap.symm z
  rw [hf.isComplexPositiveDetLine_iff, ← h]
  -- The real map underlying `hf.toComplexLinearMap` is `f.restrictScalars ℝ` by definition, so
  -- the identification of their determinant lines is the identity.
  exact iff_of_eq (congrArg _ (LinearEquiv.congr_fun LinearMap.detLineCongrOfEq_rfl z).symm)

end OfComplexModule

/-! ### Transport along kernels and cokernels -/

section KerCoker

variable {V₁ W₁ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
  {J₁ : AlmostComplexStructure V₁} {J₁' : AlmostComplexStructure W₁} {F₁ : V₁ →ₗ[ℝ] W₁}

/-- **Complex positivity along kernels and cokernels.** Let `F` and `F₁` intertwine almost complex
structures, and let `eK` and `eC` be real isomorphisms between their kernels and between their
cokernels which intertwine the almost complex structures: `eK (J x) = J₁ (eK x)`, and
`eC [J' y] = [J₁' y']` whenever `eC [y] = [y']`. Then the induced isomorphism of determinant lines
`LinearMap.detLineCongrKerCoker eK eC` carries complex positive elements to complex positive
elements. The isomorphisms need not come from maps of the domains and codomains. -/
theorem IsComplexLinearMap.IsComplexPositiveDetLine.detLineCongrKerCoker
    {hF : IsComplexLinearMap J J' F} (hF₁ : IsComplexLinearMap J₁ J₁' F₁)
    {eK : LinearMap.ker F ≃ₗ[ℝ] LinearMap.ker F₁}
    {eC : (W ⧸ LinearMap.range F) ≃ₗ[ℝ] W₁ ⧸ LinearMap.range F₁} {z : F.detLine}
    (hz : hF.IsComplexPositiveDetLine z)
    (hK : ∀ x y : LinearMap.ker F, (y : V) = J x → (eK y : V₁) = J₁ (eK x))
    (hC : ∀ (y : W) (y' : W₁), eC (Submodule.Quotient.mk y) = Submodule.Quotient.mk y' →
      eC (Submodule.Quotient.mk (J' y)) = Submodule.Quotient.mk (J₁' y')) :
    hF₁.IsComplexPositiveDetLine (LinearMap.detLineCongrKerCoker eK eC z) := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  let := J₁.complexModule
  let := J₁'.complexModule
  let := J₁.complexModule_isScalarTower
  let := J₁'.complexModule_isScalarTower
  rw [hF.isComplexPositiveDetLine_iff] at hz
  rw [hF₁.isComplexPositiveDetLine_iff]
  -- Read `F` and `F₁` as the real maps underlying the complex-linear maps of `hF` and `hF₁`, in
  -- whose complex structures multiplication by `i` is `J`.
  have key := LinearMap.IsComplexPositiveDetLine.detLineCongrOfEq_detLineCongrKerCoker
    (f := hF.toComplexLinearMap) (f' := hF₁.toComplexLinearMap)
    hF.restrictScalars_toComplexLinearMap.symm hF₁.restrictScalars_toComplexLinearMap.symm
    (e₁ := eK) (e₂ := eC) (y := z)
    ((congrArg hF.toComplexLinearMap.IsComplexPositiveDetLine
      (LinearEquiv.congr_fun LinearMap.detLineCongrOfEq_rfl z)).mpr hz)
    (fun x y h ↦ (hK x y (h.trans (J.complexModule_I_smul _))).trans
      (J₁.complexModule_I_smul _).symm)
    (fun y y' h ↦ by rw [J'.complexModule_I_smul, J₁'.complexModule_I_smul]; exact hC y y' h)
  -- The identification of the determinant lines of `F₁` and of the real map underlying
  -- `hF₁.toComplexLinearMap`, which is `F₁` by definition, is the identity.
  exact (congrArg hF₁.toComplexLinearMap.IsComplexPositiveDetLine
    (LinearEquiv.congr_fun LinearMap.detLineCongrOfEq_rfl _)).mp key

end KerCoker

/-! ### The complex orientation -/

section Orientation

variable [FiniteDimensional ℝ (LinearMap.ker F)] [FiniteDimensional ℝ (W ⧸ LinearMap.range F)]

/-- The complex kernel and cokernel of `F`, for the complex vector space structures induced by `J`
and `J'`, are finite-dimensional when the real ones are. -/
theorem IsComplexLinearMap.finiteDimensional_ker_coker (hF : IsComplexLinearMap J J' F) :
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
    hF.restrictScalars_toComplexLinearMap ▸ inferInstance
  have hcoker : FiniteDimensional ℝ (W ⧸ LinearMap.range (L.restrictScalars ℝ)) :=
    hF.restrictScalars_toComplexLinearMap ▸ inferInstance
  exact ⟨L.finite_ker_of_restrictScalars ℝ, L.finite_quotient_range_of_restrictScalars ℝ⟩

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

/-- **The complex orientation of a bijective map has sign `1`**: it is the orientation given by
bijectivity, whose sign `Module.Ray.detLineSign` is `1`. -/
theorem IsComplexLinearMap.detLineSign_complexDetLineOrientation_of_bijective
    (hF : IsComplexLinearMap J J' F) (hb : Function.Bijective F) :
    hF.complexDetLineOrientation.detLineSign = 1 :=
  (Module.Ray.detLineSign_eq_one_iff hb _).2 (hF.complexDetLineOrientation_of_bijective hb)

/-- **The complex orientation along kernels and cokernels.** Isomorphisms `eK` and `eC` of the
kernels and cokernels of maps `F` and `F₁` intertwining almost complex structures, which
themselves intertwine the almost complex structures as in
`TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine.detLineCongrKerCoker`, carry the complex
orientation of the determinant line of `F` to that of `F₁`. -/
theorem IsComplexLinearMap.map_detLineCongrKerCoker_complexDetLineOrientation {V₁ W₁ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    {J₁ : AlmostComplexStructure V₁} {J₁' : AlmostComplexStructure W₁} {F₁ : V₁ →ₗ[ℝ] W₁}
    [FiniteDimensional ℝ (LinearMap.ker F₁)] [FiniteDimensional ℝ (W₁ ⧸ LinearMap.range F₁)]
    (hF : IsComplexLinearMap J J' F) (hF₁ : IsComplexLinearMap J₁ J₁' F₁)
    (eK : LinearMap.ker F ≃ₗ[ℝ] LinearMap.ker F₁)
    (eC : (W ⧸ LinearMap.range F) ≃ₗ[ℝ] W₁ ⧸ LinearMap.range F₁)
    (hK : ∀ x y : LinearMap.ker F, (y : V) = J x → (eK y : V₁) = J₁ (eK x))
    (hC : ∀ (y : W) (y' : W₁), eC (Submodule.Quotient.mk y) = Submodule.Quotient.mk y' →
      eC (Submodule.Quotient.mk (J' y)) = Submodule.Quotient.mk (J₁' y')) :
    Module.Ray.map (LinearMap.detLineCongrKerCoker eK eC) hF.complexDetLineOrientation =
      hF₁.complexDetLineOrientation := by
  obtain ⟨z, hz, hz0⟩ := hF.exists_isComplexPositiveDetLine
  rw [hF.complexDetLineOrientation_eq hz hz0, Module.Ray.map_apply,
    hF₁.complexDetLineOrientation_eq (hz.detLineCongrKerCoker hF₁ hK hC)]

end Orientation

/-! ### Transport along complex-linear isomorphisms -/

section Congr

variable {V' W' : Type*} [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
  {J₁ : AlmostComplexStructure V'} {J₁' : AlmostComplexStructure W'} {G : V' →ₗ[ℝ] W'}
  (e₁ : V ≃ₗ[ℝ] V') (e₂ : W ≃ₗ[ℝ] W') (h : G ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ F)

/-- **Complex positivity is natural.** Transport of determinant lines along a commuting square
`G ∘ e₁ = e₂ ∘ F` of real isomorphisms intertwining the almost complex structures
(`LinearMap.detLineCongr`) carries complex positive elements of the determinant line of `F` to
complex positive elements of that of `G`. -/
theorem IsComplexLinearMap.IsComplexPositiveDetLine.detLineCongr {hF : IsComplexLinearMap J J' F}
    {z : F.detLine} (hz : hF.IsComplexPositiveDetLine z) (hG : IsComplexLinearMap J₁ J₁' G)
    (he₁ : ∀ v, e₁ (J v) = J₁ (e₁ v)) (he₂ : ∀ w, e₂ (J' w) = J₁' (e₂ w)) :
    hG.IsComplexPositiveDetLine (F.detLineCongr e₁ e₂ h z) := by
  let := J.complexModule
  let := J'.complexModule
  let := J₁.complexModule
  let := J₁'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  let := J₁.complexModule_isScalarTower
  let := J₁'.complexModule_isScalarTower
  rw [hF.isComplexPositiveDetLine_iff] at hz
  rw [hG.isComplexPositiveDetLine_iff]
  -- Multiplication by `i` is `J` in each of the four induced complex structures.
  exact LinearMap.IsComplexPositiveDetLine.detLineCongr (f := hF.toComplexLinearMap)
    (f' := hG.toComplexLinearMap) e₁ e₂ h hz
    (fun v ↦ by rw [J.complexModule_I_smul, J₁.complexModule_I_smul, he₁])
    (fun w ↦ by rw [J'.complexModule_I_smul, J₁'.complexModule_I_smul, he₂])

/-- **The determinant sign of a conjugate-linear transport.** Transport of determinant lines along
a commuting square `G ∘ e₁ = e₂ ∘ F` of real isomorphisms anticommuting with the almost complex
structures, `e₁ (J v) = -J₁ (e₁ v)` and `e₂ (J' w) = -J₁' (e₂ w)`, maps a complex positive element
of the determinant line of `F` to `(-1) ^ (k + c)` times a complex positive element of the
determinant line of `G`, where `2 k` and `2 c` are the real dimensions of the kernel and the
cokernel of `F`. The sign is `(-1)` to the complex index of `F`. -/
theorem IsComplexLinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_detLineCongr
    [FiniteDimensional ℝ (LinearMap.ker F)] [FiniteDimensional ℝ (W ⧸ LinearMap.range F)]
    {hF : IsComplexLinearMap J J' F} {z : F.detLine} (hz : hF.IsComplexPositiveDetLine z)
    (hG : IsComplexLinearMap J₁ J₁' G) (he₁ : ∀ v, e₁ (J v) = -J₁ (e₁ v))
    (he₂ : ∀ w, e₂ (J' w) = -J₁' (e₂ w)) :
    hG.IsComplexPositiveDetLine ((-1 : ℝ) ^ (Module.finrank ℝ (LinearMap.ker F) / 2 +
      Module.finrank ℝ (W ⧸ LinearMap.range F) / 2) • F.detLineCongr e₁ e₂ h z) := by
  let := J.complexModule
  let := J'.complexModule
  let := J₁.complexModule
  let := J₁'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  let := J₁.complexModule_isScalarTower
  let := J₁'.complexModule_isScalarTower
  let f := hF.toComplexLinearMap
  obtain ⟨_, _⟩ := hF.finiteDimensional_ker_coker
  rw [hF.isComplexPositiveDetLine_iff] at hz
  rw [hG.isComplexPositiveDetLine_iff]
  -- The real kernel and cokernel of `F` are those of `f`, of real dimension twice the complex one.
  have hk : Module.finrank ℝ (LinearMap.ker F) / 2 = Module.finrank ℂ (LinearMap.ker f) := by
    rw [← hF.restrictScalars_toComplexLinearMap, ← (f.kerRestrictScalarsEquiv ℝ).finrank_eq,
      finrank_real_eq_two_mul_finrank_complex]
    omega
  have hc : Module.finrank ℝ (W ⧸ LinearMap.range F) / 2 =
      Module.finrank ℂ (W ⧸ LinearMap.range f) := by
    rw [← hF.restrictScalars_toComplexLinearMap, (f.cokerRestrictScalarsEquiv ℝ).finrank_eq,
      finrank_real_eq_two_mul_finrank_complex]
    omega
  rw [hk, hc]
  -- Multiplication by `i` is `J` in each of the four induced complex structures.
  exact LinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_detLineCongr (f := f)
    (f' := hG.toComplexLinearMap) e₁ e₂ h hz
    (fun v ↦ by rw [J.complexModule_I_smul, J₁.complexModule_I_smul, he₁])
    (fun w ↦ by rw [J'.complexModule_I_smul, J₁'.complexModule_I_smul, he₂])

variable [FiniteDimensional ℝ (LinearMap.ker F)] [FiniteDimensional ℝ (W ⧸ LinearMap.range F)]
  [FiniteDimensional ℝ (LinearMap.ker G)] [FiniteDimensional ℝ (W' ⧸ LinearMap.range G)]

/-- **The complex orientation is natural.** Transport along a commuting square `G ∘ e₁ = e₂ ∘ F`
of real isomorphisms intertwining the almost complex structures carries the complex orientation
of the determinant line of `F` to that of `G`. -/
theorem IsComplexLinearMap.map_detLineCongr_complexDetLineOrientation
    (hF : IsComplexLinearMap J J' F) (hG : IsComplexLinearMap J₁ J₁' G)
    (he₁ : ∀ v, e₁ (J v) = J₁ (e₁ v)) (he₂ : ∀ w, e₂ (J' w) = J₁' (e₂ w)) :
    Module.Ray.map (F.detLineCongr e₁ e₂ h) hF.complexDetLineOrientation =
      hG.complexDetLineOrientation := by
  obtain ⟨z, hz, hz0⟩ := hF.exists_isComplexPositiveDetLine
  rw [hF.complexDetLineOrientation_eq hz hz0, Module.Ray.map_apply,
    hG.complexDetLineOrientation_eq (hz.detLineCongr e₁ e₂ h hG he₁ he₂)]

end Congr

/-! ### Direct sums -/

section DirectSum

variable {V' W' : Type*} [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
  {J₁ : AlmostComplexStructure V'} {J₁' : AlmostComplexStructure W'} {G : V' →ₗ[ℝ] W'}
  [FiniteDimensional ℝ (LinearMap.ker F)] [FiniteDimensional ℝ (W ⧸ LinearMap.range F)]
  [FiniteDimensional ℝ (LinearMap.ker G)] [FiniteDimensional ℝ (W' ⧸ LinearMap.range G)]

/-- **The complex orientation of a direct sum.** Let `F` and `G` intertwine almost complex
structures and have finite-dimensional kernels and cokernels. For complex positive elements `z` of
the determinant line of `F` and `w` of that of `G`, the element of the determinant line of
`F ⊕ G` corresponding to `z ⊗ w` (`LinearMap.detLineProdMapEquiv`) is complex positive for the
product almost complex structures. This is the almost complex counterpart of
`LinearMap.IsComplexPositiveDetLine.detLineCongrOfEq_detLineProdMapEquiv_symm_tmul`. -/
theorem IsComplexLinearMap.IsComplexPositiveDetLine.detLineProdMapEquiv_symm_tmul
    {hF : IsComplexLinearMap J J' F} {hG : IsComplexLinearMap J₁ J₁' G} {z : F.detLine}
    {w : G.detLine} (hz : hF.IsComplexPositiveDetLine z) (hw : hG.IsComplexPositiveDetLine w) :
    (hF.prodMap hG).IsComplexPositiveDetLine
      ((LinearMap.detLineProdMapEquiv F G).symm (z ⊗ₜ w)) := by
  let := J.complexModule
  let := J'.complexModule
  let := J₁.complexModule
  let := J₁'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  let := J₁.complexModule_isScalarTower
  let := J₁'.complexModule_isScalarTower
  obtain ⟨_, _⟩ := hF.finiteDimensional_ker_coker
  obtain ⟨_, _⟩ := hG.finiteDimensional_ker_coker
  -- Read `z` and `w` in the determinant lines of the complex-linear maps underlying `F` and `G`.
  -- The identifications are explicit: the real maps underlying them are `F` and `G` only by
  -- definition, and unfolding that inside the direct sum is expensive.
  have hf := hF.restrictScalars_toComplexLinearMap
  have hg := hG.restrictScalars_toComplexLinearMap
  have hz₀ := (hF.isComplexPositiveDetLine_iff_detLineCongrOfEq z).1 hz
  have hw₀ := (hG.isComplexPositiveDetLine_iff_detLineCongrOfEq w).1 hw
  -- Likewise the real map underlying the complex direct sum is `F.prodMap G`: both send `(v, v')`
  -- to `(F v, G v')`, through the `restrictScalars` wrapper and the module structures induced by
  -- the almost complex structures, so pointwise this holds by definition.
  have hfg : (hF.toComplexLinearMap.prodMap hG.toComplexLinearMap).restrictScalars ℝ =
      F.prodMap G :=
    LinearMap.ext fun _ ↦ rfl
  -- For the product complex module structures, their direct sum is complex positive.
  have hsum := hz₀.detLineCongrOfEq_detLineProdMapEquiv_symm_tmul
    (h := hF.toComplexLinearMap.prodMap hG.toComplexLinearMap) (by rw [hf, hg, hfg]) hw₀
  -- Multiplication by `i` in the product complex module structures is `J.prod J₁` and
  -- `J'.prod J₁'`, so the identity of `V × V'` and `W × W'` carries it to complex positivity for
  -- `hF.prodMap hG`.
  have hP : IsComplexLinearMap (AlmostComplexStructure.ofComplexModule (V × V'))
      (AlmostComplexStructure.ofComplexModule (W × W'))
      ((hF.toComplexLinearMap.prodMap hG.toComplexLinearMap).restrictScalars ℝ) :=
    (isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ by simp
  have h := ((hP.isComplexPositiveDetLine_ofComplexModule_iff _).2 hsum).detLineCongr
    (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) (G := F.prodMap G)
    (by simp only [← hfg, LinearEquiv.refl_toLinearMap, LinearMap.comp_id, LinearMap.id_comp])
    (hF.prodMap hG)
    (fun v ↦ Prod.ext (by simp [J.complexModule_I_smul]) (by simp [J₁.complexModule_I_smul]))
    (fun v ↦ Prod.ext (by simp [J'.complexModule_I_smul]) (by simp [J₁'.complexModule_I_smul]))
  rw [← LinearMap.detLineCongrOfEq_eq_detLineCongr hfg, ← LinearEquiv.trans_apply,
    LinearMap.detLineCongrOfEq_trans] at h
  -- The direct sum isomorphism is natural in the summands, so this is the direct sum of `z` and
  -- `w`.
  have e := LinearMap.detLineProdMapEquiv_detLineCongrOfEq _ _ hf hg
    ((LinearMap.detLineProdMapEquiv _ _).symm
      (LinearMap.detLineCongrOfEq hf.symm z ⊗ₜ LinearMap.detLineCongrOfEq hg.symm w))
  rw [LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul,
    LinearMap.detLineCongrOfEq_apply_detLineCongrOfEq,
    LinearMap.detLineCongrOfEq_apply_detLineCongrOfEq, ← LinearEquiv.eq_symm_apply] at e
  rwa [← e]

end DirectSum

/-! ### Negating the almost complex structures -/

/-- **Negating the almost complex structures.** A map `F` intertwining `J` and `J'` also
intertwines `-J` and `-J'` (`TauCeti.IsComplexLinearMap.neg_neg`). The identity anticommutes with
`J` and `-J`, so it carries a complex positive element `z` of the determinant line of `F` for `J`
and `J'` to `(-1) ^ (k + c)` times a complex positive element for `-J` and `-J'`, where `2 k` and
`2 c` are the real dimensions of the kernel and the cokernel of `F`. -/
theorem IsComplexLinearMap.IsComplexPositiveDetLine.neg_one_pow_smul_neg_neg
    [FiniteDimensional ℝ (LinearMap.ker F)] [FiniteDimensional ℝ (W ⧸ LinearMap.range F)]
    {hF : IsComplexLinearMap J J' F} {z : F.detLine} (hz : hF.IsComplexPositiveDetLine z) :
    hF.neg_neg.IsComplexPositiveDetLine ((-1 : ℝ) ^ (Module.finrank ℝ (LinearMap.ker F) / 2 +
      Module.finrank ℝ (W ⧸ LinearMap.range F) / 2) • z) := by
  have h := hz.neg_one_pow_smul_detLineCongr (LinearEquiv.refl ℝ V) (LinearEquiv.refl ℝ W)
    (by rw [LinearEquiv.refl_toLinearMap, LinearEquiv.refl_toLinearMap, LinearMap.comp_id,
      LinearMap.id_comp]) hF.neg_neg (fun v ↦ by simp) (fun w ↦ by simp)
  rwa [LinearMap.detLineCongr_refl, LinearEquiv.refl_apply] at h

/-! ### Reading through a complement of the range -/

section Complement

variable {K' : Type*} [AddCommGroup K'] [Module ℂ K'] [Module ℝ K'] [IsScalarTower ℝ ℂ K']
  {H : Submodule ℝ W}

/-- **Complex frames are complex positive.** Let `J` be an almost complex structure on a real
vector space `V` of dimension `2 n`. If the complex frame `(v₀, J v₀, …, v_(n-1), J v_(n-1))` of
a family `v` of `n` vectors (`TauCeti.AlmostComplexStructure.complexRealFrame`) is linearly
independent, so that it is a real basis of `V`, then it is positive for the complex orientation:
its exterior product is complex positive in the real determinant line of `V`. -/
theorem AlmostComplexStructure.isComplexPositive_ιMulti_complexRealFrame [FiniteDimensional ℝ V]
    (J : AlmostComplexStructure V) {n : ℕ} (hV : Module.finrank ℝ V = 2 * n) {v : Fin n → V}
    (hv : LinearIndependent ℝ (J.complexRealFrame v)) :
    letI := J.complexModule
    letI := J.complexModule_isScalarTower
    IsComplexPositive (exteriorPower.ιMulti ℝ _ (J.complexRealFrame v ∘ Fin.cast hV)) := by
  let := J.complexModule
  let := J.complexModule_isScalarTower
  have hn : Module.finrank ℂ V = n := by
    have h := J.finrank_real_eq_two_mul_complexFinrank
    rw [AlmostComplexStructure.complexFinrank, hV] at h
    omega
  -- The frame is a real basis, so `v` spans `V` over `ℂ` and is a complex basis.
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [← Submodule.restrictScalars_eq_top_iff ℝ, ← span_range_complexToRealFamily,
      ← J.complexRealFrame_eq_complexToRealFamily]
    exact hv.span_eq_top_of_card_eq_finrank' (by simp [hV])
  let b : Module.Basis (Fin n) ℂ V := basisOfTopLeSpanOfCardEqFinrank v hspan.ge (by simp [hn])
  simpa [b, J.complexRealFrame_eq_complexToRealFamily] using
    isComplexPositive_ιMulti_complexToRealFamily b hV

/-- **The complex orientation read through a complement of the range.** Let `F` intertwine the
almost complex structures `J` and `J'`, let `H` be a complement of the range of `F` stable under
`J'`, and let `eK` and `eH` be real isomorphisms from the kernel of `F` and from `H` to complex
vector spaces `K` and `K'` which turn `J` and `J'` into multiplication by `i`. Then an element of
the determinant line of `F` lies in its complex orientation exactly when its image in
`det K ⊗ (det K')^*`, through `LinearMap.detLineEquivOfIsCompl` and `eK`, `eH`, is complex
positive: the complex orientation of `F` is the complex orientation of its kernel tensored with
the dual of the complex orientation of `H`. For an elliptic operator on a closed manifold, with
`H` the harmonic forms representing the cokernel, this reads the complex orientation through the
harmonic forms. -/
theorem IsComplexLinearMap.isComplexPositiveDetLine_iff_of_isCompl
    (hF : IsComplexLinearMap J J' F) (hH : IsCompl (LinearMap.range F) H)
    (hHJ : ∀ y ∈ H, J' y ∈ H) (eK : LinearMap.ker F ≃ₗ[ℝ] K) (eH : H ≃ₗ[ℝ] K')
    (hK : ∀ v w : LinearMap.ker F, (w : V) = J v → eK w = I • eK v)
    (hHe : ∀ v w : H, (w : W) = J' v → eH w = I • eH v) (z : F.detLine) :
    hF.IsComplexPositiveDetLine z ↔
      IsComplexPositiveTMulDual (TensorProduct.congr eK.detLineCongr eH.detLineCongr.symm.dualMap
        (F.detLineEquivOfIsCompl hH z)) := by
  rw [hF.isComplexPositiveDetLine_iff]
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  -- In the complex structures induced by `J` and `J'`, multiplication by `i` is `J` and `J'`.
  exact LinearMap.isComplexPositiveDetLine_iff_of_isCompl (f := hF.toComplexLinearMap) hH
    (fun y hy ↦ by rw [J'.complexModule_I_smul]; exact hHJ y hy) eK eH
    (fun v w h ↦ hK v w (h.trans (J.complexModule_I_smul _)))
    (fun v w h ↦ hHe v w (h.trans (J'.complexModule_I_smul _))) z

/-- **Complex frames of the kernel and of a complement orient the determinant line.** Let `F`
intertwine the almost complex structures `J` and `J'`, with kernel of dimension `2 n`, and let `H`
be a complement of its range of dimension `2 c`, stable under `J'`. Let `a` be a family of `n`
vectors of the kernel whose complex frame `(a₀, J a₀, …)` is linearly independent, and let `u` be a
family of `c` vectors of `H`. Then the element of the determinant line corresponding under
`LinearMap.detLineEquivOfIsCompl` to `(a₀ ∧ J a₀ ∧ ⋯) ⊗ φ`, for a functional `φ` positive on
`u₀ ∧ J' u₀ ∧ ⋯`, lies in the complex orientation of `F`: complex frames of the kernel and of the
complement are complex positive. For an elliptic operator on a closed manifold, with `H` the
harmonic forms representing the cokernel, this reads the complex orientation in frames of harmonic
forms. -/
theorem IsComplexLinearMap.isComplexPositiveDetLine_detLineEquivOfIsCompl_symm_tmul
    [FiniteDimensional ℝ (LinearMap.ker F)] [FiniteDimensional ℝ H]
    (hF : IsComplexLinearMap J J' F) (hH : IsCompl (LinearMap.range F) H)
    (hHJ : ∀ y ∈ H, J' y ∈ H) {n c : ℕ} (hK : Module.finrank ℝ (LinearMap.ker F) = 2 * n)
    (hHc : Module.finrank ℝ H = 2 * c) {a : Fin n → LinearMap.ker F}
    (ha : LinearIndependent ℝ ((J.restrict (LinearMap.ker F)
      (fun _ hx ↦ hF.apply_apply_eq_zero_of_apply_eq_zero hx)).complexRealFrame a))
    {u : Fin c → H} {φ : Module.Dual ℝ (detLine ℝ H)}
    (hφ : 0 < φ (exteriorPower.ιMulti ℝ _
      ((J'.restrict H hHJ).complexRealFrame u ∘ Fin.cast hHc))) :
    hF.IsComplexPositiveDetLine ((F.detLineEquivOfIsCompl hH).symm
      (exteriorPower.ιMulti ℝ _ ((J.restrict (LinearMap.ker F)
        (fun _ hx ↦ hF.apply_apply_eq_zero_of_apply_eq_zero hx)).complexRealFrame a ∘
          Fin.cast hK) ⊗ₜ φ)) := by
  set JK := J.restrict (LinearMap.ker F) fun _ hx ↦ hF.apply_apply_eq_zero_of_apply_eq_zero hx
  set JH := J'.restrict H hHJ
  let := JK.complexModule
  let := JK.complexModule_isScalarTower
  let := JH.complexModule
  let := JH.complexModule_isScalarTower
  -- Read the kernel and `H` as complex vector spaces for the restricted structures.
  have hK' (v w : LinearMap.ker F) (h : (w : V) = J v) : w = I • v := by
    rw [JK.complexModule_I_smul]
    exact Subtype.ext (h.trans (J.coe_restrict_apply _ _ v).symm)
  have hHe (v w : H) (h : (w : W) = J' v) : w = I • v := by
    rw [JH.complexModule_I_smul]
    exact Subtype.ext (h.trans (J'.coe_restrict_apply _ _ v).symm)
  rw [hF.isComplexPositiveDetLine_iff_of_isCompl hH hHJ (LinearEquiv.refl ℝ _)
    (LinearEquiv.refl ℝ _) hK' hHe]
  simp only [LinearEquiv.apply_symm_apply, LinearEquiv.detLineCongr_refl, LinearEquiv.refl_symm,
    LinearEquiv.dualMap_refl, TensorProduct.congr_refl_refl, LinearEquiv.refl_apply]
  -- Since `φ` does not vanish on it, the frame of `H` is linearly independent.
  have hu : LinearIndependent ℝ (JH.complexRealFrame u) := by
    have h0 : exteriorPower.ιMulti ℝ _ (JH.complexRealFrame u ∘ Fin.cast hHc) ≠ 0 := by
      rintro h
      rw [h, map_zero] at hφ
      exact hφ.false
    simpa [Function.comp_def] using
      ((exteriorPower.ιMulti_ne_zero_iff _).1 h0).comp _ (Fin.cast_injective hHc.symm)
  exact (JK.isComplexPositive_ιMulti_complexRealFrame hK ha).isComplexPositiveTMulDual_tmul
    ((JH.isComplexPositive_ιMulti_complexRealFrame hHc hu).isComplexPositiveDual_iff.2 hφ)

end Complement

end TauCeti
