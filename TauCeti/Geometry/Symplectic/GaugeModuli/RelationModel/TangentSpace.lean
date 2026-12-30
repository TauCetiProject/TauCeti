/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Unitary.Special.TangentSpace
public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Quotient
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.Deformation
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Submersion
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Basic

/-!
# The tangent spaces of the coprime relation moduli

For a primitive `r`-th root of unity `ζ`, the twisted relation set
`relationSet r ζ g ⊆ SU(r)^{2g}` of tuples `(Aⱼ, Bⱼ)ⱼ` with `∏ⱼ [Aⱼ, Bⱼ] = ζ • 1` and its quotient
`relationModuli r ζ g` by simultaneous conjugation are smooth manifolds
(`TauCeti.GaugeModuli.relationSetChartedSpace`, `TauCeti.GaugeModuli.relationModuliChartedSpace`).
This file identifies their tangent spaces at a point `x` of the relation set with the
deformation complex of `x`, as in Goldman's construction of the symplectic form of the character
variety: the tangent space of the relation set at `x` is isomorphic to the space `Z¹` of surface
cocycles, the isomorphism carries the tangent space of the conjugation orbit onto the space `B¹`
of coboundaries, and the tangent space of the moduli at the class of `x` is isomorphic to the first
deformation cohomology `H¹ = Z¹ / B¹`.

A tangent vector `v` at `x` is read through the left trivializations of its entries,
`v ↦ (Aⱼ⁻¹ dAⱼ(v), Bⱼ⁻¹ dBⱼ(v))ⱼ ∈ 𝔰𝔲(r)^{2g}`. Differentiating the relation shows that this lands
in the cocycles; it is injective since the relation set is embedded in `SU(r)^{2g}`, hence an
isomorphism, because both spaces have dimension `(2g - 1)(r² - 1)`. Differentiating simultaneous
conjugation shows that the fundamental vector fields go to the coboundaries. The quotient map is a
submersion whose fibrewise kernel is the tangent space of the orbit, which gives the statement for
the moduli.

## Main definitions

* `TauCeti.GaugeModuli.relationSetTangentEquiv`: the isomorphism of the tangent space at `x` of
  the relation set with the space `TauCeti.SpecialUnitaryDeformation.surfaceCocycles x`.
* `TauCeti.GaugeModuli.relationModuliTangentEquiv`: the isomorphism of the tangent space of the
  relation moduli at the class of `x` with the deformation cohomology
  `TauCeti.SpecialUnitaryDeformation.SurfaceH1 x`.

## Main results

* `TauCeti.GaugeModuli.relationSetTangentEquiv_fundamental`: `relationSetTangentEquiv` sends the
  fundamental vector field of `ξ` to the coboundary of the left trivialization of `ξ`.
* `TauCeti.GaugeModuli.map_orbitTangent_relationSetTangentEquiv`: `relationSetTangentEquiv` maps
  the tangent space of the orbit onto the coboundaries.
* `TauCeti.GaugeModuli.relationModuliTangentEquiv_mfderiv_mk`: the derivative of the quotient map
  followed by `relationModuliTangentEquiv` sends a tangent vector `v` of the relation set to the
  cohomology class of `relationSetTangentEquiv v`.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1.
-/

public section

noncomputable section

open Function Manifold Matrix Module MulAction
open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.GaugeModuli

variable {r g : ℕ} {ζ : ℂ}

local notation "𝓢" => Matrix.specialUnitaryGroup.model (Fin r) ℂ
local notation "𝓢ᵍ" => ModelWithCorners.pi fun _ : Fin g ↦ ModelWithCorners.prod 𝓢 𝓢
local notation "𝔰𝔲ᵣ" => LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
  (I := 𝓘(ℝ, Matrix (Fin r) (Fin r) ℂ)) (TauCeti.GLSpecialUnitary (Fin r) ℂ))
local notation "𝓡" => 𝓘(ℝ, Fin (finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ) → ℝ)
local notation "𝓜" => ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓢
  (MonoidHom.ker (toPermHom (ConjAct (specialUnitaryGroup (Fin r) ℂ)) (relationSet r ζ g))))
  (Fin (finrank ℝ (Fin g → 𝔰𝔲ᵣ × 𝔰𝔲ᵣ) - finrank ℝ 𝔰𝔲ᵣ) → ℝ)

variable (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g)

/-! ### The entries of a tangent vector -/

/-- An entry `F` of the ambient tuple that is differentiable at `x` is differentiable at `x` on the
relation set. -/
private theorem mdifferentiableAt_comp_coe_relationSet
    {F : (Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) →
      specialUnitaryGroup (Fin r) ℂ} (hF : MDifferentiableAt 𝓢ᵍ 𝓢 F x.val) :
    letI := relationSetChartedSpace g hζ
    MDifferentiableAt 𝓡 𝓢 (fun y : relationSet r ζ g ↦ F y.val) x := by
  let := relationSetChartedSpace g hζ
  exact hF.comp x ((isSmoothEmbedding_coe_relationSet g hζ).contMDiff.mdifferentiableAt
    (x := x) (by simp))

/-- The derivative at `x` on the relation set of an entry `F` of the ambient tuple that is
differentiable at `x` factors through the inclusion into `SU(r)^{2g}`. -/
private theorem mfderiv_comp_coe_relationSet
    {F : (Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) →
      specialUnitaryGroup (Fin r) ℂ} (hF : MDifferentiableAt 𝓢ᵍ 𝓢 F x.val)
    (v : letI := relationSetChartedSpace g hζ; TangentSpace 𝓡 x) :
    letI := relationSetChartedSpace g hζ
    mfderiv 𝓡 𝓢 (fun y : relationSet r ζ g ↦ F y.val) x v =
      mfderiv 𝓢ᵍ 𝓢 F x.val (mfderiv 𝓡 𝓢ᵍ Subtype.val x v) := by
  let := relationSetChartedSpace g hζ
  have hemb := (isSmoothEmbedding_coe_relationSet g hζ).contMDiff.mdifferentiableAt
    (x := x) (by simp)
  exact mfderiv_comp_apply x hF hemb v

/-- Read in the matrices, an entry `F` of the ambient tuple that is differentiable at `x` is
differentiable at `x` on the relation set. -/
private theorem mdifferentiableAt_coe_comp_coe_relationSet
    {F : (Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) →
      specialUnitaryGroup (Fin r) ℂ} (hF : MDifferentiableAt 𝓢ᵍ 𝓢 F x.val) :
    letI := relationSetChartedSpace g hζ
    MDifferentiableAt 𝓡 𝓘(ℝ, Matrix (Fin r) (Fin r) ℂ)
      (fun y : relationSet r ζ g ↦ (F y.val : Matrix (Fin r) (Fin r) ℂ)) x :=
  letI := relationSetChartedSpace g hζ
  (specialUnitaryGroup.contMDiff_val.mdifferentiableAt (x := F x.val) (by simp)).comp x
    (mdifferentiableAt_comp_coe_relationSet hζ x hF)

/-- Read in the matrices, the derivative of an entry `F` of the ambient tuple that is
differentiable at `x` is `F(x) ξ`, where `ξ ∈ 𝔰𝔲(r)` is the left trivialization of the
derivative of `F` on the relation set. -/
private theorem mfderiv_coe_comp_coe_relationSet
    {F : (Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) →
      specialUnitaryGroup (Fin r) ℂ} (hF : MDifferentiableAt 𝓢ᵍ 𝓢 F x.val)
    (v : letI := relationSetChartedSpace g hζ; TangentSpace 𝓡 x) :
    letI := relationSetChartedSpace g hζ
    mfderiv 𝓡 𝓘(ℝ, Matrix (Fin r) (Fin r) ℂ)
        (fun y : relationSet r ζ g ↦ (F y.val : Matrix (Fin r) (Fin r) ℂ)) x v =
      (F x.val : Matrix (Fin r) (Fin r) ℂ) * (specialUnitaryGroup.tangentSpaceEquiv (F x.val)
        (mfderiv 𝓡 𝓢 (fun y : relationSet r ζ g ↦ F y.val) x v) : Matrix (Fin r) (Fin r) ℂ) := by
  let := relationSetChartedSpace g hζ
  have h := mfderiv_comp_apply x
    (specialUnitaryGroup.contMDiff_val.mdifferentiableAt (x := F x.val) (by simp))
    (mdifferentiableAt_comp_coe_relationSet hζ x hF) v
  simp only [Function.comp_def] at h
  rw [h, specialUnitaryGroup.mul_tangentSpaceEquiv_apply]

/-- The left-trivialized entries `(Aⱼ⁻¹ dAⱼ(v), Bⱼ⁻¹ dBⱼ(v))ⱼ` of a tangent vector `v` at `x` of the
relation set, a first-order deformation of `x` in `𝔰𝔲(r)^{2g}`. -/
private def tangentDeformation :
    letI := relationSetChartedSpace g hζ
    TangentSpace 𝓡 x →ₗ[ℝ]
      (Fin g → specialUnitaryLieAlgebra (Fin r) × specialUnitaryLieAlgebra (Fin r)) :=
  letI := relationSetChartedSpace g hζ
  LinearMap.pi fun j ↦
    ((specialUnitaryGroup.tangentSpaceEquiv (x.val j).1).toLinearMap ∘ₗ
      (mfderiv 𝓡 𝓢 (fun y : relationSet r ζ g ↦ (y.val j).1) x).toLinearMap).prod
    ((specialUnitaryGroup.tangentSpaceEquiv (x.val j).2).toLinearMap ∘ₗ
      (mfderiv 𝓡 𝓢 (fun y : relationSet r ζ g ↦ (y.val j).2) x).toLinearMap)

private theorem tangentDeformation_apply_fst
    (v : letI := relationSetChartedSpace g hζ; TangentSpace 𝓡 x) (j : Fin g) :
    letI := relationSetChartedSpace g hζ
    (tangentDeformation hζ x v j).1 = specialUnitaryGroup.tangentSpaceEquiv (x.val j).1
      (mfderiv 𝓡 𝓢 (fun y : relationSet r ζ g ↦ (y.val j).1) x v) :=
  (rfl)

private theorem tangentDeformation_apply_snd
    (v : letI := relationSetChartedSpace g hζ; TangentSpace 𝓡 x) (j : Fin g) :
    letI := relationSetChartedSpace g hζ
    (tangentDeformation hζ x v j).2 = specialUnitaryGroup.tangentSpaceEquiv (x.val j).2
      (mfderiv 𝓡 𝓢 (fun y : relationSet r ζ g ↦ (y.val j).2) x v) :=
  (rfl)

/-- If the left trivialization of the derivative along `v` of an entry `F` of the ambient tuple
vanishes, then so does the derivative of `F` along the image of `v` in `SU(r)^{2g}`. -/
private theorem mfderiv_mfderiv_coe_relationSet_eq_zero
    {F : (Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) →
      specialUnitaryGroup (Fin r) ℂ}
    (v : letI := relationSetChartedSpace g hζ; TangentSpace 𝓡 x)
    (hv : letI := relationSetChartedSpace g hζ
      specialUnitaryGroup.tangentSpaceEquiv (F x.val)
        (mfderiv 𝓡 𝓢 (fun y : relationSet r ζ g ↦ F y.val) x v) = 0) :
    letI := relationSetChartedSpace g hζ
    mfderiv 𝓢ᵍ 𝓢 F x.val (mfderiv 𝓡 𝓢ᵍ Subtype.val x v) = 0 := by
  let := relationSetChartedSpace g hζ
  by_cases hF : MDifferentiableAt 𝓢ᵍ 𝓢 F x.val
  · rw [← mfderiv_comp_coe_relationSet hζ x hF v]
    exact (specialUnitaryGroup.tangentSpaceEquiv _).map_eq_zero_iff.1 hv
  · -- Otherwise the derivative of `F` is the junk value `0`.
    rw [mfderiv_zero_of_not_mdifferentiableAt hF, IsZeroApply.zero_apply]

/-- Left trivialization loses no tangent vector of the relation set. -/
private theorem tangentDeformation_injective :
    Injective (tangentDeformation hζ x) := by
  let := relationSetChartedSpace g hζ
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  -- The tangent vector in `SU(r)^{2g}` has vanishing entries, so it vanishes. The entries of
  -- `tangentDeformation` are by definition the left trivializations used in
  -- `mfderiv_mfderiv_coe_relationSet_eq_zero`. After `TauCeti.mfderiv_apply_fst` (resp. `_snd`),
  -- `h0` says that `fst ∘L proj j` (resp. `snd ∘L proj j`) sends the vector to `0`; that map is
  -- evaluation at the entry `(· j).1` (resp. `(· j).2`), and the zero of the product tangent space
  -- is `0` entrywise, but the vector lies in the tangent space
  -- `TangentSpace 𝓢ᵍ _`, which is the product model space only by definition, so
  -- `ContinuousLinearMap.comp_apply` does not rewrite and `rwa` checks the entry goal by unfolding.
  have hu : mfderiv 𝓡 𝓢ᵍ Subtype.val x v = 0 := by
    funext j
    refine Prod.ext ?_ ?_
    · have h0 := mfderiv_mfderiv_coe_relationSet_eq_zero hζ x (F := fun y ↦ (y j).1) v
        (congrArg Prod.fst (congrFun hv j))
      rwa [TauCeti.mfderiv_apply_fst] at h0
    · have h0 := mfderiv_mfderiv_coe_relationSet_eq_zero hζ x (F := fun y ↦ (y j).2) v
        (congrArg Prod.snd (congrFun hv j))
      rwa [TauCeti.mfderiv_apply_snd] at h0
  exact (isSmoothEmbedding_coe_relationSet g hζ).isImmersion.mfderiv_injective (by simp) x
    (hu.trans (map_zero _).symm)

/-- The entries of a point of the relation set, as matrices. -/
private def relationSetMatrices (y : relationSet r ζ g) :
    Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ :=
  fun j ↦ (((y.val j).1 : Matrix (Fin r) (Fin r) ℂ), ((y.val j).2 : Matrix (Fin r) (Fin r) ℂ))

private theorem relationSetMatrices_eq (y : relationSet r ζ g) :
    relationSetMatrices y = fun j ↦
      (((y.val j).1 : Matrix (Fin r) (Fin r) ℂ), ((y.val j).2 : Matrix (Fin r) (Fin r) ℂ)) :=
  (rfl)

/-- The entries of a point of the relation set, as matrices, are differentiable at `x`. -/
private theorem mdifferentiableAt_relationSetMatrices :
    letI := relationSetChartedSpace g hζ
    MDifferentiableAt 𝓡 𝓘(ℝ, Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ)
      relationSetMatrices x :=
  letI := relationSetChartedSpace g hζ
  mdifferentiableAt_pi_space.2 fun j ↦
    (mdifferentiableAt_coe_comp_coe_relationSet hζ x
      (TauCeti.hasMFDerivAt_apply_fst j x.val).mdifferentiableAt).prodMk_space
    (mdifferentiableAt_coe_comp_coe_relationSet hζ x
      (TauCeti.hasMFDerivAt_apply_snd j x.val).mdifferentiableAt)

/-- If a continuous linear map `L` reads off, from the entries of a point of the relation set as
matrices, an entry `F` of the ambient tuple that is differentiable at `x`, then `L` sends the image
in the matrices of a tangent vector `v` at `x` to `F(x) ξ`, where `ξ` is the left trivialization of
the derivative of `F` along `v`. -/
private theorem map_mfderiv_relationSetMatrices
    (L : (Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ) →L[ℝ]
      Matrix (Fin r) (Fin r) ℂ)
    {F : (Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) →
      specialUnitaryGroup (Fin r) ℂ} (hF : MDifferentiableAt 𝓢ᵍ 𝓢 F x.val)
    (hLF : ⇑L ∘ relationSetMatrices =
      fun y : relationSet r ζ g ↦ (F y.val : Matrix (Fin r) (Fin r) ℂ))
    (v : letI := relationSetChartedSpace g hζ; TangentSpace 𝓡 x) :
    letI := relationSetChartedSpace g hζ
    L (mfderiv 𝓡 𝓘(ℝ, Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ)
        relationSetMatrices x v) =
      (F x.val : Matrix (Fin r) (Fin r) ℂ) * (specialUnitaryGroup.tangentSpaceEquiv (F x.val)
        (mfderiv 𝓡 𝓢 (fun y : relationSet r ζ g ↦ F y.val) x v) : Matrix (Fin r) (Fin r) ℂ) := by
  let := relationSetChartedSpace g hζ
  have h := L.hasFDerivAt.hasMFDerivAt.comp x
    (mdifferentiableAt_relationSetMatrices hζ x).hasMFDerivAt
  rw [hLF] at h
  rw [← mfderiv_coe_comp_coe_relationSet hζ x hF v]
  -- `h.mfderiv` evaluated at `v` is `L` applied to the derivative of `relationSetMatrices`; that
  -- derivative lies in the tangent space `TangentSpace 𝓘(ℝ, E) _`, which is `E` only by
  -- definition, so `ContinuousLinearMap.comp_apply` does not rewrite and the step is checked by
  -- `exact`.
  exact (DFunLike.congr_fun h.mfderiv v).symm

/-- The image in the matrices of a tangent vector of the relation set at `x` is `(Aⱼ ξⱼ, Bⱼ ηⱼ)ⱼ`,
where `(ξ, η)` is its left trivialization. -/
private theorem mfderiv_relationSetMatrices
    (v : letI := relationSetChartedSpace g hζ; TangentSpace 𝓡 x) :
    letI := relationSetChartedSpace g hζ
    mfderiv 𝓡 𝓘(ℝ, Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ)
        relationSetMatrices x v =
      fun j ↦ (((x.val j).1 : Matrix (Fin r) (Fin r) ℂ) *
          ((tangentDeformation hζ x v j).1 : Matrix (Fin r) (Fin r) ℂ),
        ((x.val j).2 : Matrix (Fin r) (Fin r) ℂ) *
          ((tangentDeformation hζ x v j).2 : Matrix (Fin r) (Fin r) ℂ)) := by
  -- The two entries of the `j`-th pair are read off by `fst ∘L proj j` and `snd ∘L proj j`.
  -- Applied to a vector, these are its entries at `j`; the vector lies in the tangent space
  -- `TangentSpace 𝓘(ℝ, E) _`, which is `E` only by definition, so the steps are checked by `exact`.
  refine funext fun j ↦ Prod.ext ?_ ?_
  · exact map_mfderiv_relationSetMatrices hζ x
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj j))
      (TauCeti.hasMFDerivAt_apply_fst j x.val).mdifferentiableAt
      (by funext y; simp [relationSetMatrices_eq]) v
  · exact map_mfderiv_relationSetMatrices hζ x
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj j))
      (TauCeti.hasMFDerivAt_apply_snd j x.val).mdifferentiableAt
      (by funext y; simp [relationSetMatrices_eq]) v

/-- **Tangent vectors of the relation set are surface cocycles**: the left trivialization of a
tangent vector satisfies the linearized relation. -/
private theorem tangentDeformation_mem_surfaceCocycles
    (v : letI := relationSetChartedSpace g hζ; TangentSpace 𝓡 x) :
    tangentDeformation hζ x v ∈ SpecialUnitaryDeformation.surfaceCocycles x := by
  let := relationSetChartedSpace g hζ
  -- The matrix commutator product is constant on the relation set, so its derivative along `v`
  -- vanishes; read through the matrix entries it is `L(ξ, η) P`.
  have hconst : (matrixCommutatorProduct r g ∘ relationSetMatrices) =
      fun _ : relationSet r ζ g ↦ ζ • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    funext y
    rw [Function.comp_apply, relationSetMatrices_eq, matrixCommutatorProduct_coe]
    exact mem_relationSet.1 y.property
  have hmCP := ((contDiff_matrixCommutatorProduct (r := r) (g := g) (n := 1)).differentiable
    one_ne_zero (relationSetMatrices x)).hasFDerivAt
  have h := (hmCP.hasMFDerivAt.comp x
    (mdifferentiableAt_relationSetMatrices hζ x).hasMFDerivAt).mfderiv
  rw [hconst, mfderiv_const] at h
  -- Evaluating at `v` the zero map and the composite `fderiv ∘ mfderiv`, whose middle tangent
  -- space `TangentSpace 𝓘(ℝ, E) _` is by definition the normed space `E` itself.
  have hv : fderiv ℝ (matrixCommutatorProduct r g) (relationSetMatrices x)
      (mfderiv 𝓡 𝓘(ℝ, Fin g → Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ)
        relationSetMatrices x v) = 0 :=
    (DFunLike.congr_fun h v).symm
  rw [mfderiv_relationSetMatrices hζ x v, relationSetMatrices_eq] at hv
  have key := (fderiv_matrixCommutatorProduct_mul x.val
    (ξ := fun j ↦ ((tangentDeformation hζ x v j).1 : Matrix (Fin r) (Fin r) ℂ))
    (η := fun j ↦ ((tangentDeformation hζ x v j).2 : Matrix (Fin r) (Fin r) ℂ))
    (fun j ↦ star_coe_specialUnitaryLieAlgebra _) (fun j ↦ star_coe_specialUnitaryLieAlgebra _))
  -- `key` and `hv` differ only by beta reduction.
  have hLP := key.symm.trans hv
  -- The commutator product is unitary, so `L(ξ, η) P = 0` forces `L(ξ, η) = 0`.
  refine LinearMap.mem_ker.2 (Subtype.ext ?_)
  rw [coe_commutatorProductLinearizationSpecialUnitary_apply, ZeroMemClass.coe_zero]
  exact (Unitary.mul_left_inj (⟨_, specialUnitaryGroup_le_unitaryGroup
    (commutatorProduct g x.val).property⟩ : unitaryGroup (Fin r) ℂ)).1
      (hLP.trans (Matrix.zero_mul _).symm)

/-- **The orbit directions of an equivariant entry.** Let `F` be an entry of the ambient tuple
that is differentiable at `x` and equivariant for conjugation on the relation set, and let
`A = F(x)`. Along the fundamental vector field of `ξ` in the Lie algebra of `SU(r)`, the left
trivialization of the derivative of `F` at `x` is `Aᴴ Y A - Y`, where `Y ∈ 𝔰𝔲(r)` is the left
trivialization of `ξ` at the identity. -/
private theorem coe_tangentSpaceEquiv_mfderiv_fundamental
    {F : (Fin g → specialUnitaryGroup (Fin r) ℂ × specialUnitaryGroup (Fin r) ℂ) →
      specialUnitaryGroup (Fin r) ℂ} (hF : MDifferentiableAt 𝓢ᵍ 𝓢 F x.val)
    (hFeq : ∀ (u : ConjAct (specialUnitaryGroup (Fin r) ℂ)) (y : relationSet r ζ g),
      F (u • y).val = u • F y.val)
    (ξ : GroupLieAlgebra 𝓢 (ConjAct (specialUnitaryGroup (Fin r) ℂ))) :
    letI := relationSetChartedSpace g hζ
    haveI := isManifold_relationSet g hζ
    haveI := contMDiffSMul_conjAct_relationSet g hζ
    (specialUnitaryGroup.tangentSpaceEquiv (F x.val)
        (mfderiv 𝓡 𝓢 (fun y : relationSet r ζ g ↦ F y.val) x
          (InfinitesimalAction.fundamental 𝓢 (ConjAct (specialUnitaryGroup (Fin r) ℂ)) 𝓡
            (relationSet r ζ g) ξ x)) : Matrix (Fin r) (Fin r) ℂ) =
      star (F x.val : Matrix (Fin r) (Fin r) ℂ) *
          (specialUnitaryGroup.tangentSpaceEquiv 1 ξ : Matrix (Fin r) (Fin r) ℂ) *
          (F x.val : Matrix (Fin r) (Fin r) ℂ) -
        (specialUnitaryGroup.tangentSpaceEquiv 1 ξ : Matrix (Fin r) (Fin r) ℂ) := by
  let := relationSetChartedSpace g hζ
  have := isManifold_relationSet g hζ
  have := contMDiffSMul_conjAct_relationSet g hζ
  have horbit : MDifferentiableAt 𝓢 𝓡
      (fun u : ConjAct (specialUnitaryGroup (Fin r) ℂ) ↦ u • x) 1 :=
    (ContMDiffSMul.contMDiff_smul_const (I := 𝓢) (I' := 𝓡) (n := ∞) x).mdifferentiableAt
      (by simp)
  -- An equivariant map relates fundamental vector fields, so the derivative of `F` is the
  -- fundamental vector field of `ξ` at `A = F x`, for conjugation on `SU(r)`.
  rw [InfinitesimalAction.fundamental_apply, mfderiv_fundamentalVectorField_of_map_smul
    (mdifferentiableAt_comp_coe_relationSet hζ x hF) horbit (hFeq · x) ξ]
  -- Read in the matrices, it is the derivative of the orbit of `A`, which is `Y A - A Y`.
  have horbit' : MDifferentiableAt 𝓢 𝓢
      (fun u : ConjAct (specialUnitaryGroup (Fin r) ℂ) ↦ u • F x.val) 1 :=
    (ContMDiffSMul.contMDiff_smul_const (I := 𝓢) (I' := 𝓢) (n := ∞) (F x.val)).mdifferentiableAt
      (by simp)
  have h := mfderiv_comp_apply_of_eq 1 (specialUnitaryGroup.contMDiff_val.mdifferentiableAt
    (x := F x.val) (by simp)) horbit' (one_smul _ (F x.val)) ξ
  rw [specialUnitaryGroup.coe_tangentSpaceEquiv_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    fundamentalVectorField_apply, ← h, Function.comp_def,
    specialUnitaryGroup.mfderiv_val_conjAct_smul, Matrix.mul_sub, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, specialUnitaryGroup.star_mul_self, Matrix.one_mul]

/-- **The orbit directions are the infinitesimal conjugations.** The left trivialization at `x`
of the fundamental vector field of `ξ` in the Lie algebra of `SU(r)`, for simultaneous
conjugation, is the coboundary `δ Y` of `Y ∈ 𝔰𝔲(r)`, the left trivialization of `ξ` at the
identity. -/
private theorem tangentDeformation_fundamental
    (ξ : GroupLieAlgebra 𝓢 (ConjAct (specialUnitaryGroup (Fin r) ℂ))) :
    letI := relationSetChartedSpace g hζ
    haveI := isManifold_relationSet g hζ
    haveI := contMDiffSMul_conjAct_relationSet g hζ
    tangentDeformation hζ x (InfinitesimalAction.fundamental 𝓢
        (ConjAct (specialUnitaryGroup (Fin r) ℂ)) 𝓡 (relationSet r ζ g) ξ x) =
      commutatorProductCoboundary x.val (specialUnitaryGroup.tangentSpaceEquiv 1 ξ) := by
  funext j
  -- Conjugation acts on each entry of a tuple, so both entries are equivariant.
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [coe_fst_commutatorProductCoboundary_apply, tangentDeformation_apply_fst]
    exact coe_tangentSpaceEquiv_mfderiv_fundamental hζ x
      (TauCeti.hasMFDerivAt_apply_fst j x.val).mdifferentiableAt (fun _ _ ↦ rfl) ξ
  · rw [coe_snd_commutatorProductCoboundary_apply, tangentDeformation_apply_snd]
    exact coe_tangentSpaceEquiv_mfderiv_fundamental hζ x
      (TauCeti.hasMFDerivAt_apply_snd j x.val).mdifferentiableAt (fun _ _ ↦ rfl) ξ

/-! ### The tangent spaces of the relation set -/

/-- **The tangent spaces of the coprime relation set are the surface cocycles.** For a primitive
`r`-th root of unity `ζ`, left trivialization of the entries, `v ↦ (Aⱼ⁻¹ dAⱼ(v), Bⱼ⁻¹ dBⱼ(v))ⱼ`,
identifies the tangent space at `x` of `relationSet r ζ g`, for the atlas
`TauCeti.GaugeModuli.relationSetChartedSpace`, with the space
`TauCeti.SpecialUnitaryDeformation.surfaceCocycles x` of first-order deformations of `x` in
`𝔰𝔲(r)^{2g}` satisfying the linearized relation. -/
def relationSetTangentEquiv :
    letI := relationSetChartedSpace g hζ
    TangentSpace 𝓡 x ≃ₗ[ℝ] SpecialUnitaryDeformation.surfaceCocycles x :=
  letI := relationSetChartedSpace g hζ
  LinearEquiv.ofBijective
    ((tangentDeformation hζ x).codRestrict _ (tangentDeformation_mem_surfaceCocycles hζ x))
    (by
      have hinj : Injective ((tangentDeformation hζ x).codRestrict _
          (tangentDeformation_mem_surfaceCocycles hζ x)) := fun v w h ↦
        tangentDeformation_injective hζ x (congrArg Subtype.val h)
      -- Both spaces have dimension `(2g - 1)(r² - 1)`.
      refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
      rw [SpecialUnitaryDeformation.surfaceCocycles,
        finrank_ker_commutatorProductLinearizationSpecialUnitary
          (eq_zero_of_commute_relationSet_of_trace_eq_zero hζ x.property)]
      -- The tangent space is the model space `ℝ^d` of the atlas, `d = (2g - 1)(r² - 1)`.
      exact (Module.finrank_fin_fun ℝ).trans ((finrank_sub_finrank_specialUnitary r g).trans
        (by rw [sq])))

private theorem coe_relationSetTangentEquiv_apply
    (v : letI := relationSetChartedSpace g hζ; TangentSpace 𝓡 x) :
    letI := relationSetChartedSpace g hζ
    (relationSetTangentEquiv hζ x v : Fin g → specialUnitaryLieAlgebra (Fin r) ×
      specialUnitaryLieAlgebra (Fin r)) = tangentDeformation hζ x v :=
  (rfl)

/- The lemmas evaluating `relationSetTangentEquiv` and `relationModuliTangentEquiv` are `simp↓`, so
that they fire before `simp` visits subterms: `LieSubalgebra.finrank_toSubmodule` rewrites the
dimension inside the model space `𝓡`, after which their left-hand sides no longer match. -/

/-- The `j`-th first entry of the image under `TauCeti.GaugeModuli.relationSetTangentEquiv` of a
tangent vector `v` of the relation set is the left trivialization of the derivative of `Aⱼ` along
`v`. -/
@[simp↓]
theorem relationSetTangentEquiv_apply_fst
    (v : letI := relationSetChartedSpace g hζ; TangentSpace 𝓡 x) (j : Fin g) :
    letI := relationSetChartedSpace g hζ
    ((relationSetTangentEquiv hζ x v : Fin g → specialUnitaryLieAlgebra (Fin r) ×
      specialUnitaryLieAlgebra (Fin r)) j).1 =
      specialUnitaryGroup.tangentSpaceEquiv (x.val j).1
        (mfderiv 𝓡 𝓢 (fun y : relationSet r ζ g ↦ (y.val j).1) x v) :=
  (rfl)

/-- The `j`-th second entry of the image under `TauCeti.GaugeModuli.relationSetTangentEquiv` of a
tangent vector `v` of the relation set is the left trivialization of the derivative of `Bⱼ` along
`v`. -/
@[simp↓]
theorem relationSetTangentEquiv_apply_snd
    (v : letI := relationSetChartedSpace g hζ; TangentSpace 𝓡 x) (j : Fin g) :
    letI := relationSetChartedSpace g hζ
    ((relationSetTangentEquiv hζ x v : Fin g → specialUnitaryLieAlgebra (Fin r) ×
      specialUnitaryLieAlgebra (Fin r)) j).2 =
      specialUnitaryGroup.tangentSpaceEquiv (x.val j).2
        (mfderiv 𝓡 𝓢 (fun y : relationSet r ζ g ↦ (y.val j).2) x v) :=
  (rfl)

/-- **The orbit directions are the coboundaries.** The fundamental vector field at `x` of `ξ` in
the Lie algebra of `SU(r)`, for simultaneous conjugation, is sent by
`TauCeti.GaugeModuli.relationSetTangentEquiv` to the coboundary `δ Y`, where `Y ∈ 𝔰𝔲(r)` is the
left trivialization of `ξ` at the identity. -/
@[simp↓]
theorem relationSetTangentEquiv_fundamental
    (ξ : GroupLieAlgebra 𝓢 (ConjAct (specialUnitaryGroup (Fin r) ℂ))) :
    letI := relationSetChartedSpace g hζ
    haveI := isManifold_relationSet g hζ
    haveI := contMDiffSMul_conjAct_relationSet g hζ
    relationSetTangentEquiv hζ x (InfinitesimalAction.fundamental 𝓢
        (ConjAct (specialUnitaryGroup (Fin r) ℂ)) 𝓡 (relationSet r ζ g) ξ x) =
      SpecialUnitaryDeformation.surfaceCoboundary x (specialUnitaryGroup.tangentSpaceEquiv 1 ξ) :=
  Subtype.ext ((coe_relationSetTangentEquiv_apply hζ x _).trans
    ((tangentDeformation_fundamental hζ x ξ).trans
      (SpecialUnitaryDeformation.coe_surfaceCoboundary_apply x _).symm))

/-- **The tangent space of the conjugation orbit is the space of coboundaries.** The tangent
vectors at `x` of the conjugation orbit of `x` in the relation set correspond, under
`TauCeti.GaugeModuli.relationSetTangentEquiv`, to the surface coboundaries, the infinitesimal
conjugations of `x`. -/
theorem map_orbitTangent_relationSetTangentEquiv :
    letI := relationSetChartedSpace g hζ
    haveI := isManifold_relationSet g hζ
    haveI := contMDiffSMul_conjAct_relationSet g hζ
    ((InfinitesimalAction.fundamental 𝓢 (ConjAct (specialUnitaryGroup (Fin r) ℂ)) 𝓡
        (relationSet r ζ g)).orbitTangent x).map (relationSetTangentEquiv hζ x).toLinearMap =
      LinearMap.range (SpecialUnitaryDeformation.surfaceCoboundary x) := by
  let := relationSetChartedSpace g hζ
  have := isManifold_relationSet g hζ
  have := contMDiffSMul_conjAct_relationSet g hζ
  ext c
  simp only [Submodule.mem_map, InfinitesimalAction.mem_orbitTangent_iff, LinearMap.mem_range,
    LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨_, ⟨ξ, rfl⟩, rfl⟩
    exact ⟨_, (relationSetTangentEquiv_fundamental hζ x ξ).symm⟩
  · rintro ⟨Y, rfl⟩
    obtain ⟨ξ, rfl⟩ := (specialUnitaryGroup.tangentSpaceEquiv 1).surjective Y
    exact ⟨_, ⟨ξ, rfl⟩, relationSetTangentEquiv_fundamental hζ x ξ⟩

/-! ### The tangent spaces of the relation moduli -/

/-- **The tangent spaces of the coprime relation moduli are the deformation cohomology.** For a
primitive `r`-th root of unity `ζ` and a point `x` of the relation set, the tangent space at the
class of `x` of the smooth manifold `relationModuli r ζ g`, for the atlas
`TauCeti.GaugeModuli.relationModuliChartedSpace`, is isomorphic to the first deformation cohomology
`TauCeti.SpecialUnitaryDeformation.SurfaceH1 x = Z¹ / B¹` of `x`: the differential of the quotient
map is onto, its kernel is the tangent space of the conjugation orbit, and
`TauCeti.GaugeModuli.relationSetTangentEquiv` carries the tangent space of the relation set onto
the cocycles `Z¹` and that of the orbit onto the coboundaries `B¹`. -/
def relationModuliTangentEquiv :
    letI := relationModuliChartedSpace g hζ
    TangentSpace 𝓘(ℝ, 𝓜) (Quotient.mk _ x : relationModuli r ζ g) ≃ₗ[ℝ]
      SpecialUnitaryDeformation.SurfaceH1 x :=
  letI := relationSetChartedSpace g hζ
  haveI := isManifold_relationSet g hζ
  haveI := contMDiffSMul_conjAct_relationSet g hζ
  letI := relationModuliChartedSpace g hζ
  ((mfderiv 𝓡 𝓘(ℝ, 𝓜) (Quotient.mk _ : relationSet r ζ g → relationModuli r ζ g)
      x).toLinearMap.quotKerEquivOfSurjective
      ((isSubmersion_relationModuli_mk g hζ).surjective_mfderiv (by simp) x)).symm ≪≫ₗ
    Submodule.Quotient.equiv _ _ (relationSetTangentEquiv hζ x) (by
      rw [← map_orbitTangent_relationSetTangentEquiv hζ x, ← ker_mfderiv_relationModuli_mk hζ x])

/-- The isomorphism `TauCeti.GaugeModuli.relationModuliTangentEquiv` sends the image under the
differential of the quotient map of a tangent vector `v` of the relation set at `x` to the
cohomology class of `TauCeti.GaugeModuli.relationSetTangentEquiv hζ x v`. -/
@[simp↓]
theorem relationModuliTangentEquiv_mfderiv_mk
    (v : letI := relationSetChartedSpace g hζ; TangentSpace 𝓡 x) :
    letI := relationSetChartedSpace g hζ
    letI := relationModuliChartedSpace g hζ
    relationModuliTangentEquiv hζ x
        (mfderiv 𝓡 𝓘(ℝ, 𝓜) (Quotient.mk _ : relationSet r ζ g → relationModuli r ζ g) x v) =
      Submodule.Quotient.mk (relationSetTangentEquiv hζ x v) := by
  let := relationSetChartedSpace g hζ
  let := relationModuliChartedSpace g hζ
  have := isManifold_relationSet g hζ
  have := contMDiffSMul_conjAct_relationSet g hζ
  have h := LinearMap.quotKerEquivOfSurjective_symm_apply _
    ((isSubmersion_relationModuli_mk g hζ).surjective_mfderiv (by simp) x) v
  unfold relationModuliTangentEquiv
  rw [LinearEquiv.trans_apply, ← ContinuousLinearMap.coe_coe, h, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]

end TauCeti.GaugeModuli
