/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Topology.Algebra.Module.Matrix
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.Algebra.LieGroup

/-!
# Integral linear maps of the three-torus

Torus surgery removes a framed torus `D² × T²` from a four-manifold and glues it back along the
boundary three-torus `T³ = S¹ × T²`. In angle coordinates `T³ = UnitAddCircle × T²` with
`T² = UnitAddCircle × UnitAddCircle`, the coordinates being `(θ, y₁, y₂)`; the first coordinate `θ`
is the meridian coordinate of `∂D²`, the other two are the coordinates of the core torus. The
manifold structure is the product of the analytic structures of the three circles, with model
`𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))`.

An integer matrix `A ∈ M₃(ℤ)` acts on `T³ = ℝ³ / ℤ³` by `x ↦ A x`, which in coordinates reads

`(θ, y₁, y₂) ↦ (A₀₀ θ + A₀₁ y₁ + A₀₂ y₂, A₁₀ θ + A₁₁ y₁ + A₁₂ y₂, A₂₀ θ + A₂₁ y₁ + A₂₂ y₂)`

(`TauCeti.torus3Map_apply`). This is the map `Matrix.smulVecHom A UnitAddCircle` of the torus
`Fin 3 → UnitAddCircle`, transported along the identification `TauCeti.torus3EquivPi` of `T³` with
`Fin 3 → UnitAddCircle`. These maps are continuous group homomorphisms, compose as the matrices
multiply (`TauCeti.torus3Map_mul`) and are analytic (`TauCeti.contMDiff_torus3Map`). For an
invertible matrix `A ∈ GL₃(ℤ)` the map is an analytic diffeomorphism with inverse the map of `A⁻¹`
(`TauCeti.torus3Diffeomorph`); these are the linear gluings of torus surgery.

On first homology, read in the basis `(μ, α, β)` of the classes of the three coordinate circles
(`TauCeti.torus3FirstHomologyEquiv`, `H₁(T³; ℤ) ≅ ℤ³`), the map of `A` acts as `A` on column vectors
(`TauCeti.torus3FirstHomologyEquiv_singularHomologyMap_torus3Map`): the image of the class `eⱼ` of
the `j`-th coordinate circle is the `j`-th column of `A`. In particular the image of the meridian
class `μ = e₀` is the first column `A e₀`, the vector whose class up to sign is the slope of the
surgery, and the action on `H₁` has determinant `det A`
(`TauCeti.det_singularHomologyMap_torus3Map`).

## Main definitions

* `TauCeti.torus3EquivPi`: the continuous additive isomorphism `T³ ≃ₜ+ (Fin 3 → UnitAddCircle)`,
  `(θ, y₁, y₂) ↦ ![θ, y₁, y₂]`.
* `TauCeti.torus3Map A`: the continuous additive map `x ↦ A x` of `T³`, for an integer matrix `A`.
* `TauCeti.torus3Diffeomorph n`: the group homomorphism from `GL₃(ℤ)` to the group of `C^n`
  self-diffeomorphisms of `T³`, sending `A` to `torus3Map A`.
* `Matrix.GeneralLinearGroup.torus3Homeomorph`: the underlying gluing homeomorphism.
* `TauCeti.torus3FundamentalGroupMulEquiv`: winding coordinates on the based fundamental group.
* `TauCeti.torus3FirstHomologyEquiv`: the isomorphism `H₁(T³; ℤ) ≃ₗ[ℤ] ℤ³`.

## Main results

* `TauCeti.torus3Map_one`, `TauCeti.torus3Map_mul`: `A ↦ torus3Map A` is multiplicative.
* `Matrix.torus3FundamentalGroupMulEquiv_mapOfEq_torus3Map`: the induced map on winding
  vectors is multiplication by `A`.
* `TauCeti.contMDiff_torus3Map`: every map `torus3Map A` is analytic.
* `TauCeti.torus3FirstHomologyEquiv_singularHomologyMap_torus3Map`: the map of `A` acts on `H₁` by
  `A`.
* `TauCeti.det_singularHomologyMap_torus3Map`: the determinant of this action is `det A`.

## References

* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics 20, American Mathematical Society, 1999, §3.3.
-/

public section

noncomputable section

open ContinuousMap (singularHomologyMap)
open CategoryTheory Matrix TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti

/-! ### The three-torus as a product of three circles -/

/-- The identification of the three-torus `T³ = UnitAddCircle × (UnitAddCircle × UnitAddCircle)`
with the torus `Fin 3 → UnitAddCircle`, sending `(θ, y₁, y₂)` to `![θ, y₁, y₂]`. It is an
isomorphism of topological groups. -/
def torus3EquivPi :
    (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) ≃ₜ+ (Fin 3 → UnitAddCircle) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    ext i
    fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun := by fun_prop

/-- The identification `TauCeti.torus3EquivPi` sends `(θ, y₁, y₂)` to `![θ, y₁, y₂]`. -/
@[simp]
theorem torus3EquivPi_apply (x : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) :
    torus3EquivPi x = ![x.1, x.2.1, x.2.2] :=
  (rfl)

/-- The inverse of `TauCeti.torus3EquivPi` sends `v` to `(v 0, v 1, v 2)`. -/
@[simp]
theorem torus3EquivPi_symm_apply (v : Fin 3 → UnitAddCircle) :
    torus3EquivPi.symm v = (v 0, v 1, v 2) :=
  (rfl)

/-! ### The linear maps -/

/-- The map `x ↦ A x` of the three-torus `T³ = ℝ³ / ℤ³` induced by an integer matrix `A`: the map
`Matrix.smulVecHom A UnitAddCircle` of `Fin 3 → UnitAddCircle`, read through
`TauCeti.torus3EquivPi`. Its coordinates are given by `TauCeti.torus3Map_apply`. -/
def torus3Map (A : Matrix (Fin 3) (Fin 3) ℤ) :
    (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) →ₜ+
      (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) :=
  (torus3EquivPi.symm.toContinuousAddMonoidHom.comp (A.smulVecHom UnitAddCircle)).comp
    torus3EquivPi.toContinuousAddMonoidHom

/-- Read through `TauCeti.torus3EquivPi`, the map of `A` is `Matrix.smulVecHom A UnitAddCircle`. -/
theorem torus3EquivPi_torus3Map (A : Matrix (Fin 3) (Fin 3) ℤ)
    (x : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) :
    torus3EquivPi (torus3Map A x) = A.smulVecHom UnitAddCircle (torus3EquivPi x) :=
  torus3EquivPi.apply_symm_apply _

/-- **The coordinates of `torus3Map A`.** The map of `A` sends `(θ, y₁, y₂)` to
`(A₀₀ θ + A₀₁ y₁ + A₀₂ y₂, A₁₀ θ + A₁₁ y₁ + A₁₂ y₂, A₂₀ θ + A₂₁ y₁ + A₂₂ y₂)`.
On the meridian `(t, 0)`, the first column parametrizes the image, a possibly constant loop. -/
@[simp]
theorem torus3Map_apply (A : Matrix (Fin 3) (Fin 3) ℤ)
    (x : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) :
    torus3Map A x =
      (A 0 0 • x.1 + A 0 1 • x.2.1 + A 0 2 • x.2.2,
        A 1 0 • x.1 + A 1 1 • x.2.1 + A 1 2 • x.2.2,
        A 2 0 • x.1 + A 2 1 • x.2.1 + A 2 2 • x.2.2) := by
  rw [← torus3EquivPi.symm_apply_apply (torus3Map A x), torus3EquivPi_torus3Map]
  simp [Fin.sum_univ_three]

/-- The zero matrix collapses the entire three-torus to the origin. -/
@[simp]
theorem torus3Map_zero : torus3Map 0 = 0 := by
  ext x <;> simp

/-- The identity matrix induces the identity of the three-torus. -/
@[simp]
theorem torus3Map_one : torus3Map 1 = ContinuousAddMonoidHom.id _ := by
  ext x <;> simp

/-- **The maps compose as the matrices multiply**:
`torus3Map (A * B) = torus3Map A ∘ torus3Map B`. -/
theorem torus3Map_mul (A B : Matrix (Fin 3) (Fin 3) ℤ) :
    torus3Map (A * B) = (torus3Map A).comp (torus3Map B) := by
  refine ContinuousAddMonoidHom.ext fun x ↦ torus3EquivPi.injective ?_
  rw [ContinuousAddMonoidHom.comp_toFun, torus3EquivPi_torus3Map, torus3EquivPi_torus3Map,
    torus3EquivPi_torus3Map, smulVecHom_mul, ContinuousAddMonoidHom.comp_toFun]

/-- The map of `A ∈ GL₃(ℤ)` is inverse to the map of `A⁻¹`. -/
theorem torus3Map_inv_apply_torus3Map_apply (A : GL (Fin 3) ℤ)
    (x : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) :
    torus3Map ↑A⁻¹ (torus3Map A x) = x := by
  rw [← ContinuousAddMonoidHom.comp_toFun, ← torus3Map_mul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, torus3Map_one, ContinuousAddMonoidHom.id_toFun]

/-- The map of `A ∈ GL₃(ℤ)` is inverse to the map of `A⁻¹`. -/
theorem torus3Map_apply_torus3Map_inv_apply (A : GL (Fin 3) ℤ)
    (x : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) :
    torus3Map A (torus3Map ↑A⁻¹ x) = x := by
  simpa using torus3Map_inv_apply_torus3Map_apply A⁻¹ x

/-- **The linear maps of the three-torus are analytic**, indeed `C^n` for every `n`. -/
theorem contMDiff_torus3Map (A : Matrix (Fin 3) (Fin 3) ℤ) (n : ℕ∞ω) :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) n (torus3Map A) := by
  -- Each coordinate is an integer combination of the three coordinate projections.
  have h (i : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))) 𝓘(ℝ) n
      fun x : UnitAddCircle × (UnitAddCircle × UnitAddCircle) ↦
        A i 0 • x.1 + A i 1 • x.2.1 + A i 2 • x.2.2 :=
    (((contMDiff_zsmul _).comp contMDiff_fst).add
      ((contMDiff_zsmul _).comp (contMDiff_fst.comp contMDiff_snd))).add
      ((contMDiff_zsmul _).comp (contMDiff_snd.comp contMDiff_snd))
  rw [show ⇑(torus3Map A) = _ from funext (torus3Map_apply A)]
  exact (h 0).prodMk ((h 1).prodMk (h 2))

/-- The **linear diffeomorphisms of the three-torus**: the group homomorphism sending
`A ∈ GL₃(ℤ)` to the `C^n` diffeomorphism `torus3Map A` of `T³`, with inverse `torus3Map A⁻¹`. -/
def torus3Diffeomorph (n : ℕ∞ω) :
    GL (Fin 3) ℤ →* ((UnitAddCircle × (UnitAddCircle × UnitAddCircle)) ≃ₘ^n⟮
      𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ)), 𝓘(ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ))⟯
        (UnitAddCircle × (UnitAddCircle × UnitAddCircle))) where
  toFun A :=
    { toFun := torus3Map A
      invFun := torus3Map ↑A⁻¹
      left_inv := torus3Map_inv_apply_torus3Map_apply A
      right_inv := torus3Map_apply_torus3Map_inv_apply A
      contMDiff_toFun := contMDiff_torus3Map _ n
      contMDiff_invFun := contMDiff_torus3Map _ n }
  -- Both sides of each law apply `torus3Map` of a matrix, the matrix of `A * B` being `↑A * ↑B`
  -- by definition of the multiplication of units.
  map_one' := Diffeomorph.ext fun x ↦ congr($torus3Map_one x)
  map_mul' A B := Diffeomorph.ext fun x ↦ congr($(torus3Map_mul A B) x)

/-- The diffeomorphism of `A ∈ GL₃(ℤ)` is the map `torus3Map A`. -/
@[simp]
theorem coe_torus3Diffeomorph (n : ℕ∞ω) (A : GL (Fin 3) ℤ) :
    ⇑(torus3Diffeomorph n A) = torus3Map A :=
  (rfl)

/-- The inverse of the diffeomorphism of `A ∈ GL₃(ℤ)` is the map `torus3Map A⁻¹`. -/
@[simp]
theorem coe_torus3Diffeomorph_symm (n : ℕ∞ω) (A : GL (Fin 3) ℤ) :
    ⇑(torus3Diffeomorph n A).symm = torus3Map ↑A⁻¹ :=
  (rfl)

/-- The gluing homeomorphism underlying the analytic diffeomorphism of a unimodular matrix. -/
def _root_.Matrix.GeneralLinearGroup.torus3Homeomorph (A : GL (Fin 3) ℤ) :
    (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) ≃ₜ
      (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) :=
  (torus3Diffeomorph ω A).toHomeomorph

theorem _root_.Matrix.GeneralLinearGroup.torus3Homeomorph_eq_toHomeomorph (A : GL (Fin 3) ℤ) :
    A.torus3Homeomorph = (torus3Diffeomorph ω A).toHomeomorph := (rfl)

@[simp]
theorem _root_.Matrix.GeneralLinearGroup.torus3Homeomorph_apply (A : GL (Fin 3) ℤ)
    (x : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) :
    A.torus3Homeomorph x = torus3Map A x :=
  congrFun (coe_torus3Diffeomorph ω A) x

@[simp]
theorem _root_.Matrix.GeneralLinearGroup.torus3Homeomorph_symm (A : GL (Fin 3) ℤ) :
    A.torus3Homeomorph.symm = A⁻¹.torus3Homeomorph := by
  ext x : 1
  exact (congrFun (coe_torus3Diffeomorph_symm ω A) x).trans
    (A⁻¹.torus3Homeomorph_apply x).symm

-- Cancel before the evaluation rules expand the inner map into three coordinates.
@[simp↓]
theorem _root_.Matrix.GeneralLinearGroup.torus3Homeomorph_symm_apply_apply (A : GL (Fin 3) ℤ)
    (x : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) :
    A.torus3Homeomorph.symm (A.torus3Homeomorph x) = x :=
  A.torus3Homeomorph.symm_apply_apply x

@[simp↓]
theorem _root_.Matrix.GeneralLinearGroup.torus3Homeomorph_apply_symm_apply (A : GL (Fin 3) ℤ)
    (x : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) :
    A.torus3Homeomorph (A.torus3Homeomorph.symm x) = x :=
  A.torus3Homeomorph.apply_symm_apply x

/-! ### The action on the fundamental group -/

open _root_.FundamentalGroup

/-- Winding numbers in the meridian and the two core directions. -/
def torus3FundamentalGroupMulEquiv :
    FundamentalGroup (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) 0 ≃*
      (Fin 3 → Multiplicative ℤ) :=
  (homeomorphMulEquivOfEq torus3EquivPi.toHomeomorph (map_zero torus3EquivPi)).trans
    (AddCircle.piFundamentalGroupMulEquivZero (fun _ ↦ one_ne_zero))

theorem _root_.FundamentalGroup.torus3FundamentalGroupMulEquiv_apply
    (g : FundamentalGroup (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) 0) :
    torus3FundamentalGroupMulEquiv g =
      AddCircle.piFundamentalGroupMulEquivZero (fun _ : Fin 3 ↦ one_ne_zero)
        (mapOfEq torus3EquivPi.toHomeomorph.toContinuousMap
          (by exact map_zero torus3EquivPi) g) := by
  rw [torus3FundamentalGroupMulEquiv, MulEquiv.trans_apply, homeomorphMulEquivOfEq_apply]

/-- The action on based loop classes is left multiplication on winding vectors. -/
theorem _root_.Matrix.torus3FundamentalGroupMulEquiv_mapOfEq_torus3Map
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (g : FundamentalGroup (UnitAddCircle × (UnitAddCircle × UnitAddCircle)) 0) :
    torus3FundamentalGroupMulEquiv
        (mapOfEq (torus3Map A).toContinuousMap (by simp) g) =
      fun i ↦ Multiplicative.ofAdd
        ((A *ᵥ fun j ↦ (torus3FundamentalGroupMulEquiv g j).toAdd) i) := by
  simp only [torus3FundamentalGroupMulEquiv_apply]
  rw [← AddCircle.piFundamentalGroupMulEquivZero_mapOfEq_smulVecHom]
  have h : torus3EquivPi.toHomeomorph.toContinuousMap.comp (torus3Map A).toContinuousMap =
      (ContinuousMap.ofClass (A.smulVecHom UnitAddCircle)).comp
        torus3EquivPi.toHomeomorph.toContinuousMap :=
    ContinuousMap.ext (torus3EquivPi_torus3Map A)
  exact congrArg _ (mapOfEq_mapOfEq_eq_mapOfEq_mapOfEq h _ _ _ _ g)

/-! ### The action on first homology -/

/-- The first singular homology group with integer coefficients of the three-torus is `ℤ³`: the
isomorphism `TauCeti.torusFirstHomologyEquiv` of the torus `Fin 3 → UnitAddCircle`, read through
`TauCeti.torus3EquivPi`. The standard basis vector `eⱼ` corresponds to the class of the `j`-th
coordinate circle, oriented by increasing coordinate
(`TauCeti.torus3FirstHomologyEquiv_symm_apply`); `e₀` is the meridian class `μ`. -/
def torus3FirstHomologyEquiv :
    ((singularChains ℤ).obj
      (TopCat.of (UnitAddCircle × (UnitAddCircle × UnitAddCircle)))).homology 1 ≃ₗ[ℤ]
        (Fin 3 → ℤ) :=
  (HomologicalComplex.homologyMapIso
      ((singularChains ℤ).mapIso (TopCat.isoOfHomeo torus3EquivPi.toHomeomorph)) 1).toLinearEquiv
    |>.trans (torusFirstHomologyEquiv (fun _ : Fin 3 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero)

/-- The identification of `H₁(T³; ℤ)` with `ℤ³` pushes a class forward to `Fin 3 → UnitAddCircle`
along `TauCeti.torus3EquivPi` and reads it off by `TauCeti.torusFirstHomologyEquiv`. -/
theorem torus3FirstHomologyEquiv_apply
    (x : ((singularChains ℤ).obj
      (TopCat.of (UnitAddCircle × (UnitAddCircle × UnitAddCircle)))).homology 1) :
    torus3FirstHomologyEquiv x =
      torusFirstHomologyEquiv (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
        (singularHomologyMap ℤ 1 torus3EquivPi.toHomeomorph.toContinuousMap x) :=
  (rfl)

/-- **The classes of the straight loops.** The inverse of the identification of `H₁(T³; ℤ)` with
`ℤ³` sends `v` to the class of the straight loop `t ↦ (t v₀, t v₁, t v₂)` of `T³`, the image of
`TauCeti.torusLoop` under the inverse of `TauCeti.torus3EquivPi`. For `v = eⱼ` this is the `j`-th
coordinate circle, oriented by increasing coordinate. -/
theorem torus3FirstHomologyEquiv_symm_apply (v : Fin 3 → ℤ) :
    torus3FirstHomologyEquiv.symm v =
      H₁AddEquivHomology ℤ _
        (loopClass ℤ (X := TopCat.of (UnitAddCircle × (UnitAddCircle × UnitAddCircle)))
          ((torusLoop (fun _ : Fin 3 ↦ (1 : ℝ)) v).map torus3EquivPi.symm.continuous)) := by
  rw [LinearEquiv.symm_apply_eq, torus3FirstHomologyEquiv_apply,
    homologyMap_H₁AddEquivHomology_loopClass
      (TopCat.ofHom torus3EquivPi.toHomeomorph.toContinuousMap),
    loopClass_eq_of_apply_eq _ (torusLoop (fun _ : Fin 3 ↦ (1 : ℝ)) v)
      fun _ ↦ torus3EquivPi.apply_symm_apply _,
    torusFirstHomologyEquiv_loopClass]

/-- **The map of `A` acts on `H₁(T³; ℤ) ≅ ℤ³` by `A`.** Under `TauCeti.torus3FirstHomologyEquiv`,
the map induced on first homology by `torus3Map A` is multiplication of column vectors by `A`; so
the image of the class of the `j`-th coordinate circle is the `j`-th column of `A`. -/
theorem torus3FirstHomologyEquiv_singularHomologyMap_torus3Map (A : Matrix (Fin 3) (Fin 3) ℤ)
    (x : ((singularChains ℤ).obj
      (TopCat.of (UnitAddCircle × (UnitAddCircle × UnitAddCircle)))).homology 1) :
    torus3FirstHomologyEquiv (singularHomologyMap ℤ 1 (torus3Map A).toContinuousMap x) =
      A *ᵥ torus3FirstHomologyEquiv x := by
  set e := torus3EquivPi.toHomeomorph
  -- By definition, `torus3Map A` is `smulVecHom A` conjugated by `e`.
  have h : (torus3Map A).toContinuousMap =
      e.symm.toContinuousMap.comp
        ((A.smulVecHom UnitAddCircle).toContinuousMap.comp e.toContinuousMap) :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [torus3FirstHomologyEquiv_apply, torus3FirstHomologyEquiv_apply, h,
    ContinuousMap.singularHomologyMap_comp, ContinuousMap.singularHomologyMap_comp,
    Homeomorph.singularHomologyMap_apply_symm_apply]
  exact torusFirstHomologyEquiv_homologyMap_smulVecHom A one_ne_zero _

/-- Under `TauCeti.torus3FirstHomologyEquiv`, the map induced on first homology by `torus3Map A` is
the linear map `Matrix.toLin' A`. -/
theorem torus3FirstHomologyEquiv_conj_singularHomologyMap_torus3Map
    (A : Matrix (Fin 3) (Fin 3) ℤ) :
    torus3FirstHomologyEquiv.conj (singularHomologyMap ℤ 1 (torus3Map A).toContinuousMap) =
      toLin' A :=
  LinearMap.ext fun v ↦ by
    simpa using torus3FirstHomologyEquiv_singularHomologyMap_torus3Map A
      (torus3FirstHomologyEquiv.symm v)

/-- The map of `A` acts on `H₁(T³; ℤ)` with determinant `det A`. -/
theorem det_singularHomologyMap_torus3Map (A : Matrix (Fin 3) (Fin 3) ℤ) :
    LinearMap.det (singularHomologyMap ℤ 1 (torus3Map A).toContinuousMap) = A.det := by
  rw [← det_mulVecLin, ← toLin'_apply',
    ← torus3FirstHomologyEquiv_conj_singularHomologyMap_torus3Map,
    LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

end TauCeti
