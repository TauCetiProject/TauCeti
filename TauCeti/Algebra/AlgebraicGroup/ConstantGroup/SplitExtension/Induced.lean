/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Comodule
public import TauCeti.Algebra.AlgebraicGroup.Hopf.RightTransversal.CosetSubmodule
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.FiniteIndex
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.Induced.Section
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Corestrict
import TauCeti.LinearAlgebra.TensorProduct.Map
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Induction from the normal subgroup of a split extension

Let `L` be a split extension of a finite group `Γ` by an affine group `N` over a commutative ring
`R`, in the sense of `TauCeti.ConstantGroup.IsSplitExtension`; for example `L = N ⋊ Γ`. Assume that
the coordinate ring of `L` is flat over `R`, so that induction is defined. The representation
`Ind M` of `L` induced from a representation `M` of `N` consists of the functions
`F : Γ → M` (`TauCeti.Comodule.inducedEquivPi`). The element `n` of `N` acts on the value at `γ` as
`γ * n * γ⁻¹`. The order of `Γ` is not assumed to be invertible in `R`.

Since `N` is normal of finite index, `Ind` is also left adjoint to the restriction from `L` to `N`:
`M` embeds in `Ind M` as the functions which are `0` outside `1`, and every morphism from `M` to the
restriction of a representation `V` of `L` extends uniquely to `Ind M → V`, as a trace over `Γ`. The
adjunction is stated as the isomorphism `inducedDescEquiv` of modules of morphisms, which is natural
in `M` and `V`.

## Main definitions

The names are in the namespace `TauCeti.ConstantGroup.IsSplitExtension`.

* `extendByZero`: the extension by zero of functions from `N` to `L`.
* `inducedSection`: the inclusion `M → Ind M`, a morphism of representations of `N`. It is the
  section `TauCeti.Comodule.inducedSection` given by `extendByZero`.
* `inducedDesc`: the morphism `Ind M → V` of representations of `L` given by a morphism `M → V` of
  representations of `N`.
* `inducedDescEquiv`: the resulting isomorphism between the morphisms `M → V` of representations of
  `N` and the morphisms `Ind M → V` of representations of `L`.

## Main results

* `rTensor_inducedEquivPi_corestrictCoact`: the restriction of `Ind M` to `N`.
* `coact_induced_mem_range_lTensor_cosetSubmodule`: the matrix coefficients of `Ind M` restrict to
  matrix coefficients of `M` and their conjugates on the translates of `N`.
* `inducedDesc_inducedSection`, `inducedDesc_surjective`: `inducedDesc q` extends `q`, and it is
  surjective if `q` is.
* `inducedDesc_comp`, `inducedDesc_comp_inducedMap`: naturality of `inducedDesc q` in `V` and `M`.
* `exists_leftInverse_induced_tensor`: `Ind (M ⊗ M')` is a retract of `Ind M ⊗ Ind M'`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3–I.3.4 for induction, and
  I.8.14 for the left adjoint in the case of finite group schemes.
-/

public section

open BialgHom TensorProduct WithConv TauCeti.Comodule

attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.ConstantGroup.IsSplitExtension

section ExtendByZero

variable {R C D Γ : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
  [Bialgebra R D] [Group Γ] {f : C →ₐc[R] D} {s : Γ →* WithConv (C →ₐ[R] R)}
  {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)

/-- **Extension by zero.** A function `y` on `N` gives the function on `L` which is `y` on `N` and
`0` on the other translates of `N`. -/
noncomputable def extendByZero : D →ₗ[R] C :=
  letI := Classical.decEq Γ
  h.isRightTransversal.algEquiv.symm.toLinearMap ∘ₗ LinearMap.single R (fun _ : Γ ↦ D) 1

/-- The restrictions of `extendByZero y` to the translates of `N`. -/
@[simp]
theorem restrictMulRight_extendByZero [DecidableEq Γ] (γ : Γ) (y : D) :
    f.restrictMulRight (s γ) (h.extendByZero y) = if γ = 1 then y else 0 := by
  refine (h.isRightTransversal.restrictMulRight_algEquiv_symm _ γ).trans ?_
  rw [LinearMap.single_apply]
  -- `extendByZero` uses the classical decidability of equality on `Γ`; `convert` identifies it with
  -- the given one.
  convert Pi.single_apply 1 y γ

/-- The restrictions of `extendByZero y` to the translates of `N`, as linear maps in `y`. -/
theorem restrictMulRight_comp_extendByZero [DecidableEq Γ] (γ : Γ) :
    (f.restrictMulRight (s γ)).toLinearMap ∘ₗ h.extendByZero = if γ = 1 then .id else 0 := by
  ext y
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, restrictMulRight_extendByZero]
  split_ifs <;> simp

/-- The function `extendByZero y` has the same value at the identity as `y`. -/
theorem counit_comp_extendByZero :
    Coalgebra.counit ∘ₗ h.extendByZero = Coalgebra.counit (R := R) (A := D) := by
  classical
  ext y
  rw [LinearMap.comp_apply, ← CoalgHomClass.counit_comp_apply f]
  simpa using congrArg (Coalgebra.counit (R := R)) (h.restrictMulRight_extendByZero 1 y)

variable [Finite Γ]

/-- Extension by zero commutes with the left translations by `N`. -/
theorem rTensor_comp_comul_comp_extendByZero :
    (f.toCoalgHom : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul ∘ₗ h.extendByZero =
      h.extendByZero.lTensor D ∘ₗ Coalgebra.comul := by
  classical
  refine LinearMap.ext fun y ↦ h.isRightTransversal.tensor_ext fun γ ↦ ?_
  have hγ := f.comul_restrictMulRight (s γ) (h.extendByZero y)
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.lTensor_comp_apply, h.restrictMulRight_comp_extendByZero]
  refine hγ.symm.trans ?_
  rw [restrictMulRight_extendByZero]
  split_ifs <;> simp

/-- Extension by zero commutes with the right translations by `N`, since `N` is normal. -/
theorem lTensor_comp_comul_comp_extendByZero :
    (f.toCoalgHom : C →ₗ[R] D).lTensor C ∘ₗ Coalgebra.comul ∘ₗ h.extendByZero =
      h.extendByZero.rTensor D ∘ₗ Coalgebra.comul := by
  classical
  refine LinearMap.ext fun y ↦
    TensorProduct.ext_rTensor_proj h.isRightTransversal.algEquiv.toLinearEquiv fun γ ↦ ?_
  have hρ : ρ γ⁻¹ ∘ₗ ρ γ = LinearMap.id := LinearMap.ext (ρ.inv_self_apply γ)
  -- The restriction to `(N * s γ) × N` of `(l, n) ↦ x (l * n)` is a twist by `γ` of
  -- `(m, n) ↦ x (m * n * s γ)`.
  have hγ := congrArg ((ρ γ⁻¹).lTensor D) (h.map_restrictMulRight_comul γ 1 (h.extendByZero y))
  rw [LinearMap.lTensor_map, ← LinearMap.comp_assoc, hρ, LinearMap.id_comp, mul_one, map_one,
    BialgHom.restrictMulRight_one, restrictMulRight_extendByZero] at hγ
  simp only [LinearMap.comp_apply]
  rw [AlgEquiv.toLinearEquiv_toLinearMap, h.isRightTransversal.proj_comp_toLinearMap_algEquiv,
    ← LinearMap.rTensor_comp_apply, h.restrictMulRight_comp_extendByZero]
  refine (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor ..) _).trans (hγ.trans ?_)
  split_ifs with hγ1
  · simp [hγ1, Module.End.one_eq_id]
  · simp

end ExtendByZero

variable {R C D Γ : Type*} [CommRing R] [CommSemiring C] [HopfAlgebra R C] [Module.Flat R C]
  [CommSemiring D] [Bialgebra R D] [Group Γ] [Finite Γ] {f : C →ₐc[R] D}
  {s : Γ →* WithConv (C →ₐ[R] R)} {ρ : Representation R Γ D} (h : IsSplitExtension f s ρ)
  {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R D M]

include h in
/-- **The restriction of an induced representation to `N`.** The element `n` of `N` maps the value
`F γ` of an induced function `F` to `(γ * n * γ⁻¹) • F γ`. -/
theorem rTensor_inducedEquivPi_corestrictCoact (F : induced f.toCoalgHom M) (γ : Γ) :
    (LinearMap.proj γ ∘ₗ (inducedEquivPi M h.isRightTransversal).toLinearMap).rTensor D
        (corestrictCoact f.toCoalgHom F) =
      (ρ γ⁻¹).lTensor M (coact (inducedEquivPi M h.isRightTransversal F γ)) := by
  let := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
  have hev : LinearMap.proj γ ∘ₗ (inducedEquivPi M h.isRightTransversal).toLinearMap =
      (inducedEval f.toCoalgHom).toLinearMap ∘ₗ basePointsRepresentation (H := C) _ (s γ) :=
    LinearMap.ext fun F ↦ inducedEquivPi_eq_inducedEval _ F γ
  have hρ : ρ γ⁻¹ ∘ₗ ρ γ = LinearMap.id := LinearMap.ext (ρ.inv_self_apply γ)
  have hN : (inducedEval (M := M) f.toCoalgHom).toLinearMap.rTensor D (corestrictCoact f.toCoalgHom
      (basePointsRepresentation (H := C) _ (s γ) F)) =
        coact (inducedEval f.toCoalgHom (basePointsRepresentation (H := C) _ (s γ) F)) :=
    LinearMap.congr_fun (inducedEval (M := M) f.toCoalgHom).map_coact _
  rw [hev, inducedEquivPi_eq_inducedEval, ← hN, h.corestrictCoact_basePointsRepresentation,
    LinearMap.rTensor_map, LinearMap.lTensor_map, hρ, LinearMap.rTensor_def]

include h in
/-- **Matrix coefficients of an induced representation.** Let `S` be a submodule of the
coordinate ring of `N` which is stable under `Γ`. If the coaction of `M` takes values in `M ⊗ S`,
then the coaction of `Ind M` takes values in `Ind M ⊗ f.cosetSubmodule s S`. -/
theorem coact_induced_mem_range_lTensor_cosetSubmodule {S : Submodule R D}
    (hρ : ∀ γ, S ≤ S.comap (ρ γ)) (hM : ∀ m : M, coact m ∈ LinearMap.range (S.subtype.lTensor M))
    (F : induced f.toCoalgHom M) :
    coact (R := R) (C := C) F ∈
      LinearMap.range ((f.cosetSubmodule s S).subtype.lTensor (induced f.toCoalgHom M)) := by
  have hs := h.isRightTransversal
  rw [LinearMap.lTensor_def]
  refine (hs.mem_range_map_subtype_cosetSubmodule_iff_forall_lTensor _).mpr fun δ ↦ ?_
  rw [← LinearMap.lTensor_def]
  refine (mem_range_lTensor_induced_iff hs _).mpr fun γ ↦ ?_
  rw [f.lTensor_restrictMulRight_coact, h.rTensor_inducedEquivPi_corestrictCoact]
  exact TensorProduct.lTensor_mem_range_map
    (by simpa only [Submodule.range_subtype] using Submodule.map_le_iff_le_comap.mpr (hρ γ⁻¹))
    (hM _)

variable (M) in
/-- **The inclusion `M → Ind M`.** It maps `m` to the induced function with value `m` at `1` and
value `0` at the other elements of `Γ`. It is a morphism of representations of `N`, since `N` is
normal, and a section of the evaluation `Ind M → M` at `1`. -/
noncomputable def inducedSection :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    Hom R D M (induced f.toCoalgHom M) :=
  Comodule.inducedSection h.rTensor_comp_comul_comp_extendByZero
    h.lTensor_comp_comul_comp_extendByZero h.counit_comp_extendByZero

/-- The function `inducedSection M m` has the value `m` at `1` and the value `0` at the other
elements of `Γ`. -/
theorem inducedSection_apply [DecidableEq Γ] (m : M) :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    h.inducedSection M m = (inducedEquivPi M h.isRightTransversal).symm (Pi.single 1 m) := by
  refine Subtype.ext <| h.isRightTransversal.tensor_ext fun γ ↦ ?_
  rw [inducedSection, Comodule.coe_inducedSection_apply, ← LinearMap.lTensor_comp_apply,
    h.restrictMulRight_comp_extendByZero, lTensor_restrictMulRight_inducedEquivPi_symm,
    Pi.single_apply]
  split_ifs <;> simp

/-- The values of `inducedSection M m` at the elements of `Γ`. -/
-- This takes precedence over `inducedEquivPi_apply`, which unfolds the values.
@[simp high]
theorem inducedEquivPi_inducedSection [DecidableEq Γ] (m : M) :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    inducedEquivPi M h.isRightTransversal (h.inducedSection M m) = Pi.single 1 m := by
  rw [inducedSection_apply, LinearEquiv.apply_symm_apply]

/-- The section `inducedSection` followed by the evaluation at the element `γ` of `Γ`. -/
-- This takes precedence over `inducedEval_apply`, which unfolds the evaluation.
@[simp high]
theorem inducedEval_basePointsRepresentation_inducedSection [DecidableEq Γ] (γ : Γ) (m : M) :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    inducedEval f.toCoalgHom (basePointsRepresentation (H := C) _ (s γ) (h.inducedSection M m)) =
      if γ = 1 then m else 0 := by
  let := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
  rw [← inducedEquivPi_eq_inducedEval h.isRightTransversal, inducedEquivPi_inducedSection,
    Pi.single_apply]

/-- The map `inducedSection` is a section of the evaluation at `1`. -/
-- This takes precedence over `inducedEval_apply`, which unfolds the evaluation.
@[simp high]
theorem inducedEval_inducedSection (m : M) :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    inducedEval f.toCoalgHom (h.inducedSection M m) = m :=
  Comodule.inducedEval_inducedSection _ _ _ m

variable (M) in
/-- The map `inducedSection` is a section of the evaluation at `1`, as morphisms of representations
of `N`. -/
@[simp]
theorem inducedEval_comp_inducedSection :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    (inducedEval f.toCoalgHom).comp (h.inducedSection M) = .id R D M :=
  Comodule.inducedEval_comp_inducedSection _ _ _

section Trace

variable [Fintype Γ] {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V]

/-- **Extension of morphisms to the induced representation.** A morphism `q : M → V` of
representations of `N`, where `V` is a representation of `L`, gives a morphism `Ind M → V` of
representations of `L`, the trace of `F ↦ q (F 1)`. It maps `F` to the sum of the `γ • q (F γ⁻¹)`.
It is the only morphism which restricts to `q` along `inducedSection`, see `inducedDescEquiv`. -/
noncomputable def inducedDesc (q : letI := Corestrict (M := V) f.toCoalgHom; Hom R D M V) :
    Hom R C (induced f.toCoalgHom M) V :=
  letI := Corestrict (M := V) f.toCoalgHom
  letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
  h.traceHom (q.comp (inducedEval f.toCoalgHom))

/-- The formula for `inducedDesc`. -/
theorem inducedDesc_apply (q : letI := Corestrict (M := V) f.toCoalgHom; Hom R D M V)
    (F : induced f.toCoalgHom M) : h.inducedDesc q F =
      ∑ γ, basePointsRepresentation (H := C) V (s γ)
        (q (inducedEquivPi M h.isRightTransversal F γ⁻¹)) := by
  let := Corestrict (M := V) f.toCoalgHom
  let := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
  rw [inducedDesc, traceHom_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Hom.comp_apply, inducedEquivPi_eq_inducedEval]

/-- The morphism `inducedDesc q` restricts to `q` along `inducedSection`. -/
@[simp]
theorem inducedDesc_inducedSection (q : letI := Corestrict (M := V) f.toCoalgHom; Hom R D M V)
    (m : M) :
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    h.inducedDesc q (h.inducedSection M m) = q m := by
  classical
  let := Corestrict (M := V) f.toCoalgHom
  rw [inducedDesc_apply, Finset.sum_eq_single 1 (fun γ _ hγ ↦ ?_) (by simp)]
  · rw [inv_one, inducedEquivPi_inducedSection, Pi.single_eq_same, map_one, map_one,
      one_apply_eq_self]
  · rw [inducedEquivPi_inducedSection, Pi.single_eq_of_ne (inv_ne_one.mpr hγ), map_zero, map_zero]

/-- The morphism `inducedDesc q` restricts to `q` along `inducedSection`, as morphisms of
representations of `N`. -/
@[simp]
theorem corestrictHom_inducedDesc_comp_inducedSection
    (q : letI := Corestrict (M := V) f.toCoalgHom; Hom R D M V) :
    letI := Corestrict (M := V) f.toCoalgHom
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    (corestrictHom f.toCoalgHom (h.inducedDesc q)).comp (h.inducedSection M) = q :=
  letI := Corestrict (M := V) f.toCoalgHom
  letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
  Hom.ext fun m ↦ by rw [Hom.comp_apply, corestrictHom_apply, inducedDesc_inducedSection]

/-- If `q` is surjective, then so is `inducedDesc q`. -/
theorem inducedDesc_surjective {q : letI := Corestrict (M := V) f.toCoalgHom; Hom R D M V}
    (hq : Function.Surjective q) : Function.Surjective (h.inducedDesc q) := fun v ↦ by
  obtain ⟨m, rfl⟩ := hq v
  exact ⟨_, h.inducedDesc_inducedSection q m⟩

/-- The morphism `inducedDesc q` is natural in the target. -/
theorem inducedDesc_comp {V' : Type*} [AddCommMonoid V'] [Module R V'] [Comodule R C V']
    (φ : Hom R C V V') (q : letI := Corestrict (M := V) f.toCoalgHom; Hom R D M V) :
    letI := Corestrict (M := V) f.toCoalgHom
    letI := Corestrict (M := V') f.toCoalgHom
    h.inducedDesc ((corestrictHom f.toCoalgHom φ).comp q) = φ.comp (h.inducedDesc q) := by
  let := Corestrict (M := V) f.toCoalgHom
  let := Corestrict (M := V') f.toCoalgHom
  ext F
  simp only [inducedDesc_apply, Hom.comp_apply, corestrictHom_apply, map_sum,
    Hom.map_basePointsRepresentation]

/-- The morphism `inducedDesc q` is natural in the source. -/
theorem inducedDesc_comp_inducedMap {M' : Type*} [AddCommMonoid M'] [Module R M'] [Comodule R D M']
    (q : letI := Corestrict (M := V) f.toCoalgHom; Hom R D M V) (u : Hom R D M' M) :
    letI := Corestrict (M := V) f.toCoalgHom
    h.inducedDesc (q.comp u) = (h.inducedDesc q).comp (inducedMap f.toCoalgHom u) := by
  let := Corestrict (M := V) f.toCoalgHom
  ext F
  simp only [inducedDesc_apply, Hom.comp_apply, inducedEquivPi_inducedMap]

variable (M) in
/-- The extension of `inducedSection` is the identity: each induced function `F` is the sum of the
translates by `γ` of the functions with value `F γ⁻¹` at `1` and value `0` elsewhere. -/
@[simp]
theorem inducedDesc_inducedSection_eq_id :
    h.inducedDesc (h.inducedSection M) = .id R C (induced f.toCoalgHom M) := by
  classical
  let := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
  refine Hom.ext fun F ↦ (inducedEquivPi M h.isRightTransversal).injective <| funext fun δ ↦ ?_
  have hδ (γ : Γ) (m : M) : inducedEquivPi M h.isRightTransversal
      (basePointsRepresentation (H := C) _ (s γ) (h.inducedSection M m)) δ =
        if δ * γ = 1 then m else 0 := by
    rw [inducedEquivPi_eq_inducedEval, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      inducedEval_basePointsRepresentation_inducedSection]
  rw [inducedDesc_apply, map_sum, Finset.sum_apply, Hom.id_apply]
  simp_rw [hδ, mul_eq_one_iff_inv_eq]
  simp

/-- A morphism `Ind M → V` of representations of `L` is the extension of its restriction to `M`. -/
@[simp]
theorem inducedDesc_corestrictHom_comp_inducedSection (φ : Hom R C (induced f.toCoalgHom M) V) :
    letI := Corestrict (M := V) f.toCoalgHom
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    h.inducedDesc ((corestrictHom f.toCoalgHom φ).comp (h.inducedSection M)) = φ := by
  rw [inducedDesc_comp, inducedDesc_inducedSection_eq_id, Hom.comp_id]

variable (M V) in
/-- **Induction is left adjoint to restriction.** For a representation `M` of `N` and a
representation `V` of `L`, the morphisms `M → V` of representations of `N` correspond to the
morphisms `Ind M → V` of representations of `L`. The map is `inducedDesc`, and its inverse is the
restriction along `inducedSection`. Naturality is `inducedDesc_comp` and
`inducedDesc_comp_inducedMap`. -/
noncomputable def inducedDescEquiv :
    (letI := Corestrict (M := V) f.toCoalgHom; Hom R D M V) ≃ₗ[R]
      Hom R C (induced f.toCoalgHom M) V :=
  letI := Corestrict (M := V) f.toCoalgHom
  letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
  { toFun q := h.inducedDesc q
    map_add' q q' := Hom.ext fun F ↦ by simp [inducedDesc_apply, Finset.sum_add_distrib]
    map_smul' r q := Hom.ext fun F ↦ by simp [inducedDesc_apply, Finset.smul_sum]
    invFun φ := (corestrictHom f.toCoalgHom φ).comp (h.inducedSection M)
    left_inv q := h.corestrictHom_inducedDesc_comp_inducedSection q
    right_inv φ := h.inducedDesc_corestrictHom_comp_inducedSection φ }

/-- The morphism of representations of `L` corresponding to `q` is `inducedDesc q`. -/
@[simp]
theorem inducedDescEquiv_apply (q : letI := Corestrict (M := V) f.toCoalgHom; Hom R D M V) :
    h.inducedDescEquiv M V q = h.inducedDesc q :=
  (rfl)

/-- The morphism of representations of `N` corresponding to `φ : Ind M → V` is the restriction of
`φ` along `inducedSection`. -/
@[simp]
theorem inducedDescEquiv_symm_apply (φ : Hom R C (induced f.toCoalgHom M) V) :
    letI := Corestrict (M := V) f.toCoalgHom
    letI := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
    (h.inducedDescEquiv M V).symm φ =
      (corestrictHom f.toCoalgHom φ).comp (h.inducedSection M) :=
  (rfl)

end Trace

section Tensor

attribute [local instance] TauCeti.Comodule.tensor

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] [Comodule R D M']

include h in
/-- **Induction and tensor products.** The representation induced from `M ⊗ M'` is a retract of the
tensor product of the representations induced from `M` and `M'`. -/
theorem exists_leftInverse_induced_tensor :
    ∃ (i : Hom R C (induced f.toCoalgHom (M ⊗[R] M'))
        (induced f.toCoalgHom M ⊗[R] induced f.toCoalgHom M'))
      (r : Hom R C (induced f.toCoalgHom M ⊗[R] induced f.toCoalgHom M')
        (induced f.toCoalgHom (M ⊗[R] M'))), Function.LeftInverse r i := by
  classical
  let := Fintype.ofFinite Γ
  let := Corestrict (M := induced f.toCoalgHom M) f.toCoalgHom
  let := Corestrict (M := induced f.toCoalgHom M') f.toCoalgHom
  -- As functions on `L`, the retraction maps `F ⊗ F'` to `g ↦ F g ⊗ F' g`. The section is
  -- `inducedDesc` of the tensor product of the sections `inducedSection`.
  let ψ := (h.inducedSection M).tensorMapToCorestrict (h.inducedSection M')
  let φ := (inducedEval (M := M) f.toCoalgHom).tensorMapOfCorestrict
    (inducedEval (M := M') f.toCoalgHom)
  have key (γ : Γ) (t : M ⊗[R] M') : φ (basePointsRepresentation (H := C) _ (s γ) (ψ t)) =
      if γ = 1 then t else 0 := by
    induction t with
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
      split_ifs <;> simp
    | tmul a b =>
      -- Both maps are tensor products, and the point `s γ` acts on the two factors separately.
      simp only [ψ, φ, Hom.tensorMapToCorestrict_apply, Hom.tensorMapOfCorestrict_apply,
        TensorProduct.map_tmul, Hom.coe_toLinearMap, basePointsRepresentation_tensor_tmul,
        h.inducedEval_basePointsRepresentation_inducedSection]
      split_ifs <;> simp
  let := Corestrict (M := induced f.toCoalgHom (M ⊗[R] M')) f.toCoalgHom
  -- By Frobenius reciprocity it suffices to compare the values at `1`.
  have hid : (inducedLift f.toCoalgHom φ).comp (h.inducedDesc ψ) = .id R C _ := by
    refine (inducedEquiv f.toCoalgHom).injective <| Hom.ext fun F ↦ ?_
    simp only [inducedEquiv_apply, Hom.comp_apply, corestrictHom_apply,
      CoalgHom.inducedEval_inducedLift, Hom.id_apply, inducedDesc_apply, map_sum, key]
    rw [Finset.sum_ite_eq' Finset.univ 1, ite_eq_left (Finset.mem_univ _), inv_one,
      inducedEquivPi_eq_inducedEval_of_eq_one _ _ (map_one s)]
  exact ⟨h.inducedDesc ψ, inducedLift f.toCoalgHom φ, DFunLike.congr_fun hid⟩

end Tensor

end TauCeti.ConstantGroup.IsSplitExtension
