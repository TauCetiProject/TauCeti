/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Clifford.Isomorphism
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap
import TauCeti.Geometry.Lie.Representation

/-!
# The Hodge star of the bundle of two-vectors of a `Spinᶜ` structure

Let `s` be a `Spinᶜ` structure of rank four on a real vector bundle `E → X` with fibre inner
products, with bundle of two-vectors `Λ²_s = P ×_{Spinᶜ(4)} ⋀² V`
(`TauCeti.SpinCStructure.twoFormBundle`), whose fibres are identified with `⋀² (E x)`
(`TauCeti.SpinCStructure.twoFormEquiv`). The Seiberg–Witten curvature equation `F_A⁺ = q(ψ) + η`
compares self-dual two-forms, and the quadratic two-form `q_x` takes values in
`⋀² (E x) ≃ Λ²_s x`. This file
constructs the Hodge star of `Λ²_s` as a smooth bundle map, with the self-dual part `(α + ⋆α) / 2`.

**The model.** `Spinᶜ(4)` acts on `V` by rotations `π(g)`, which preserve the orientation `o`, so
the Hodge star of `o` on `⋀² V` commutes with `⋀² π(g)`
(`TauCeti.SpinCStructure.TwoFormModel.hodgeStar_smul`), by the naturality of the Hodge star under
oriented isometries (`Orientation.hodgeStar_map`).

**The bundle map.** An equivariant linear map of model fibres descends to the associated bundle
(`TauCeti.AssociatedBundle.continuousLinearMap`). The descended Hodge star
`⋆ : Λ²_s x → Λ²_s x` (`TauCeti.SpinCStructure.hodgeStarTwoFormBundle`) is the model Hodge star in
every frame, `⋆ [p, α] = [p, ⋆α]`, and through `twoFormEquiv` it is the Hodge star of `⋀² (E x)`
for the orientation of `E x` induced by `s` from `o`
(`TauCeti.SpinCStructure.hodgeStarTwoFormBundle_twoFormEquiv`). It is an involution, and its
fixed vectors correspond to the self-dual forms `Λ⁺_x` of the fibre
(`TauCeti.SpinCStructure.hodgeStarTwoFormBundle_twoFormEquiv_eq_self_iff`). The model fixed vectors
form `SpinCStructure.TwoFormModel.selfDual`; its associated bundle
`SpinCStructure.selfDualTwoFormBundle` includes fibrewise into the full two-form bundle, and is a
`C^k` vector bundle when the principal bundle of `s` is `C^k`, for `k ≤ ∞`
(`TauCeti.SpinCStructure.contMDiffVectorBundle_selfDualTwoFormBundle`).
The model self-dual part `α ↦ (α + ⋆α) / 2` takes values in the self-dual model
(`TauCeti.SpinCStructure.TwoFormModel.selfDualPartL`), and it fixes the self-dual vectors. The
self-dual part `P⁺ α = (α + ⋆α) / 2` (`TauCeti.SpinCStructure.selfDualPartTwoFormBundle`) is its
descent, `P⁺ [p, α] = [p, (α + ⋆α) / 2]` in every frame, and through `twoFormEquiv` it is the
self-dual part of `⋀² (E x)` (`TauCeti.SpinCStructure.selfDualPartTwoFormBundle_twoFormEquiv`),
with values in `Λ⁺_x`. It is self-dual, and it fixes exactly the self-dual vectors. Since the
quadratic two-form is self-dual (`TauCeti.SpinCStructure.quadraticTwoForm_mem_selfDualForms`), the
Hodge star of `Λ²_s` fixes its values read through `twoFormEquiv`.

**Smoothness.** In every associated chart both maps are the constant model maps, so they are
`C^n` sections of the Hom bundle of `Λ²_s` for every `n`
(`TauCeti.SpinCStructure.contMDiff_hodgeStarTwoFormBundle`,
`TauCeti.SpinCStructure.contMDiff_selfDualPartTwoFormBundle`), and they send `C^n` sections of
`Λ²_s` to `C^n` sections (`ContMDiff.hodgeStarTwoFormBundle`,
`ContMDiff.selfDualPartTwoFormBundle`). As for the Clifford map
(`TauCeti.SpinCStructure.contMDiff_cliffordRestrictionTwoFormBundle`), smoothness is measured in
the charts of the associated bundles, which are those of the principal bundle `P`.

## Main definitions

* `TauCeti.SpinCStructure.TwoFormModel.hodgeStar`: the Hodge star of `o` on the model two-vectors.
* `TauCeti.SpinCStructure.TwoFormModel.selfDualPartL`: the self-dual part of the model
  two-vectors, with values in the self-dual model.
* `TauCeti.SpinCStructure.hodgeStarTwoFormBundle`: the Hodge star `Λ²_s x → Λ²_s x`.
* `TauCeti.SpinCStructure.selfDualPartTwoFormBundle`: the self-dual part `Λ²_s x → Λ²_s x`.

## Main results

* `TauCeti.SpinCStructure.TwoFormModel.finrank_selfDual`: the self-dual model has dimension
  three.
* `TauCeti.SpinCStructure.hodgeStarTwoFormBundle_twoFormEquiv`: the bundle map is the Hodge star
  of the fibre.
* `TauCeti.SpinCStructure.hodgeStarTwoFormBundle_twoFormEquiv_eq_self_iff`: its fixed vectors are
  the self-dual forms of the fibre.
* `TauCeti.SpinCStructure.selfDualPartTwoFormBundle_twoFormEquiv`,
  `TauCeti.SpinCStructure.twoFormEquiv_symm_selfDualPartTwoFormBundle_mem_selfDualForms`: the
  self-dual part is that of the fibre, with values in the self-dual forms.
* `TauCeti.SpinCStructure.contMDiff_hodgeStarTwoFormBundle`,
  `ContMDiff.hodgeStarTwoFormBundle`: the Hodge star is a smooth bundle map.
* `TauCeti.SpinCStructure.contMDiff_selfDualPartTwoFormBundle`,
  `ContMDiff.selfDualPartTwoFormBundle`: so is the self-dual part.
* `TauCeti.SpinCStructure.contMDiffVectorBundle_selfDualTwoFormBundle`: the self-dual two-form
  bundle is a `C^k` vector bundle.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §1.1.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle MulOpposite Module Module.End TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped InnerProductSpace Manifold ContDiff

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_hodgeStarModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The dimension of `V`, in the form taken by the Hodge star of two-forms. -/
local notation "hkl" => (Eq.symm (Fact.out : finrank ℝ V = 4) : 2 + 2 = finrank ℝ V)

/-! ### The model Hodge star -/

namespace TauCeti.SpinCStructure.TwoFormModel

variable (o hQ b) in
/-- **The model Hodge star**: the Hodge star of the orientation `o` on the model two-vectors,
read through `toExteriorPower`. -/
def hodgeStar : TwoFormModel hQ b ≃ₗᵢ[ℝ] TwoFormModel hQ b :=
  (toExteriorPower.trans (o.hodgeStarIsometry hkl)).trans toExteriorPower.symm

/-- The model Hodge star is the Hodge star of `o`, read through `toExteriorPower`. -/
@[simp]
theorem toExteriorPower_hodgeStar (α : TwoFormModel hQ b) :
    toExteriorPower (hodgeStar o hQ b α) = o.hodgeStar hkl (toExteriorPower α) := by
  simp [hodgeStar, Orientation.hodgeStarIsometry_apply]

/-- **The model Hodge star is an involution**: on two-vectors in dimension four, `⋆⋆α = α`. -/
@[simp]
theorem hodgeStar_hodgeStar (α : TwoFormModel hQ b) :
    hodgeStar o hQ b (hodgeStar o hQ b α) = α :=
  toExteriorPower.injective (by
    rw [toExteriorPower_hodgeStar, toExteriorPower_hodgeStar,
      o.hodgeStar_hodgeStar_of_even even_two])

/-- **`Spinᶜ` equivariance of the model Hodge star**: `⋆ (⋀² π(g) α) = ⋀² π(g) (⋆α)` for
`g ∈ Spinᶜ(4)`, since the rotation `π(g)` preserves the orientation `o`. -/
theorem hodgeStar_smul (g : SpinC) (α : TwoFormModel hQ b) :
    hodgeStar o hQ b (g • α) = g • hodgeStar o hQ b α := by
  set φ := SpinCStructure.vectorRepresentationIsometryEquiv hQ b g
  have hφ : (φ.toLinearEquiv : V →ₗ[ℝ] V) = vectorRepresentation hQ b g :=
    vectorRepresentationIsometryEquiv_toLinearMap hQ b g
  apply (toExteriorPower (hQ := hQ) (b := b)).injective
  have h := o.hodgeStar_map (k := 2) (l := 2) φ hkl hkl (toExteriorPower α)
  -- The rotation `π(g)` preserves `o`.
  rw [orientation_map_vectorRepresentationIsometryEquiv, hφ] at h
  simpa [toExteriorPower_smul] using h

variable (o hQ b) in
/-- The `+1` eigenspace of the model Hodge star for `o`. -/
def selfDual : Submodule ℝ (TwoFormModel hQ b) :=
  Module.End.eigenspace (hodgeStar o hQ b).toLinearEquiv.toLinearMap 1

/-- Membership in the self-dual model is the fixed-point equation for the model Hodge star. -/
@[simp]
theorem mem_selfDual_iff {a : TwoFormModel hQ b} :
    a ∈ selfDual o hQ b ↔ hodgeStar o hQ b a = a := by
  rw [selfDual, Module.End.mem_eigenspace_iff]
  simp only [one_smul, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv]

/-- The model Hodge star fixes each element of the self-dual model. -/
@[simp]
theorem hodgeStar_coe_selfDual (a : selfDual o hQ b) :
    hodgeStar o hQ b (a : TwoFormModel hQ b) = a :=
  mem_selfDual_iff.mp a.property

/-- The `SpinC` action preserves the self-dual submodule and its additive structure. -/
instance : DistribMulAction SpinC (selfDual o hQ b) where
  smul g a := ⟨g • a.val, by
    rw [mem_selfDual_iff, hodgeStar_smul, hodgeStar_coe_selfDual]⟩
  one_smul a := Subtype.ext (one_smul SpinC a.val)
  mul_smul g k a := Subtype.ext (mul_smul g k a.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g a d := Subtype.ext (smul_add g a.val d.val)

/-- The restricted `SpinC` action on `selfDual` agrees with the ambient action on two-forms. -/
@[simp]
theorem coe_smul_selfDual (g : SpinC) (a : selfDual o hQ b) :
    ((g • a : selfDual o hQ b) : TwoFormModel hQ b) = g • (a : TwoFormModel hQ b) :=
  rfl

/-- `χ g` and `g` act in the same way on the model self-dual two-vectors. -/
@[simp]
theorem chargeConj_smul_selfDual (g : SpinC) (α : selfDual o hQ b) :
    spinCGroup.chargeConj (realCliffordForm 4 0) hpos g • α = g • α :=
  Subtype.ext (chargeConj_smul g (α : TwoFormModel hQ b))

/-- The restricted `SpinC` action commutes with real scalar multiplication. -/
instance : SMulCommClass SpinC ℝ (selfDual o hQ b) where
  smul_comm g r a := Subtype.ext (smul_comm g r a.val)

/-- The restricted `SpinC` action is continuous in the subspace topology. -/
instance : ContinuousSMul SpinC (selfDual o hQ b) where
  continuous_smul := by
    exact (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

/-- The restricted `SpinC` action is isometric, like the action on the model two-vectors. -/
instance : IsIsometricSMul SpinC (selfDual o hQ b) where
  isometry_smul g := Isometry.of_dist_eq fun a a' ↦ by
    simp only [Subtype.dist_eq, coe_smul_selfDual, dist_smul]

/-- The self-dual model `Λ⁺` has dimension three. -/
theorem finrank_selfDual : finrank ℝ (selfDual o hQ b) = 3 := by
  rw [← o.finrank_eigenspace_hodgeStar_one_of_finrank_eq_four hkl]
  refine LinearEquiv.finrank_eq (LinearEquiv.ofSubmodules
    (toExteriorPower (hQ := hQ) (b := b)).toLinearEquiv _ _ ?_)
  ext α
  obtain ⟨α, rfl⟩ := (toExteriorPower (hQ := hQ) (b := b)).surjective α
  simp [← toExteriorPower_hodgeStar]

/-- The restricted `SpinC` action is smooth, as a continuous linear action on a finite-dimensional
space. -/
instance : ContMDiffSMul (𝓘(ℝ, realSpinLieModel 4).prod (𝓡 1)) 𝓘(ℝ, selfDual o hQ b) ∞ SpinC
    (selfDual o hQ b) :=
  ContinuousSMul.contMDiffSMul _

variable (o hQ b) in
/-- **The self-dual part of the model two-vectors**, `α ↦ (α + ⋆α) / 2`, with values in the
self-dual model `Λ⁺`. -/
def selfDualPartL : TwoFormModel hQ b →L[ℝ] selfDual o hQ b :=
  ((2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ (TwoFormModel hQ b) +
    (hodgeStar o hQ b).toContinuousLinearEquiv.toContinuousLinearMap)).codRestrict _ fun α ↦ by
      simp [add_comm]

/-- The self-dual part is `(α + ⋆α) / 2`. -/
@[simp]
theorem coe_selfDualPartL_apply (α : TwoFormModel hQ b) :
    (selfDualPartL o hQ b α : TwoFormModel hQ b) = (2⁻¹ : ℝ) • (α + hodgeStar o hQ b α) := by
  simp [selfDualPartL]

/-- **The self-dual part is a projection**: it fixes the self-dual two-vectors. -/
@[simp]
theorem selfDualPartL_coe (a : selfDual o hQ b) :
    selfDualPartL o hQ b (a : TwoFormModel hQ b) = a :=
  Subtype.ext <| by
    rw [coe_selfDualPartL_apply, hodgeStar_coe_selfDual, ← two_smul ℝ (a : TwoFormModel hQ b),
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The self-dual part is `Spinᶜ(4)`-equivariant. -/
theorem selfDualPartL_smul (g : SpinC) (α : TwoFormModel hQ b) :
    selfDualPartL o hQ b (g • α) = g • selfDualPartL o hQ b α :=
  Subtype.ext <| by
    simp only [coe_smul_selfDual, coe_selfDualPartL_apply, hodgeStar_smul, smul_add,
      smul_comm g (2⁻¹ : ℝ)]

end TauCeti.SpinCStructure.TwoFormModel

/-! ### The Hodge star on the bundle of two-vectors -/

namespace TauCeti.SpinCStructure

open TwoFormModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (o hQ b) in
/-- The self-dual two-form bundle associated to the action of `Spinᶜ(4)` on its self-dual model. -/
abbrev selfDualTwoFormBundle (s : SpinCStructure F E 4) : X → Type _ :=
  AssociatedBundle SpinC s.P (selfDual o hQ b)

/-- The self-dual two-form bundle `Λ⁺_s` of a `C^k` `Spinᶜ` structure is a `C^k` real vector
bundle. -/
instance contMDiffVectorBundle_selfDualTwoFormBundle
    {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X]
    (s : SpinCStructure F E 4) {k : ℕ∞ω} [ENat.LEInfty k]
    [ContMDiffFiberBundle k SpinC s.P IX (𝓘(ℝ, realSpinLieModel 4).prod (𝓡 1))] :
    ContMDiffVectorBundle k (selfDual o hQ b) (s.selfDualTwoFormBundle o hQ b) IX :=
  AssociatedBundle.contMDiffVectorBundle (𝓘(ℝ, realSpinLieModel 4).prod (𝓡 1))

variable (o hQ b) in
/-- The continuous linear inclusion of the self-dual fibre into the full two-form fibre. -/
def selfDualTwoFormBundleInclusion (s : SpinCStructure F E 4) {x : X} :
    s.selfDualTwoFormBundle o hQ b x →L[ℝ] s.twoFormBundle hQ b x :=
  AssociatedBundle.continuousLinearMap (selfDual o hQ b).subtypeL
    (fun _ _ ↦ rfl) x

-- Use this bridge explicitly; the principal-frame computation is the simp rule.
/-- Fibrewise inclusion is the associated-bundle descent of the model subtype map. -/
theorem selfDualTwoFormBundleInclusion_eq_continuousLinearMap
    (s : SpinCStructure F E 4) {x : X} :
    s.selfDualTwoFormBundleInclusion o hQ b (x := x) =
      AssociatedBundle.continuousLinearMap (selfDual o hQ b).subtypeL
        (fun g a ↦ (coe_smul_selfDual g a).symm) x := by
  rw [selfDualTwoFormBundleInclusion]

/-- In a principal frame, inclusion forgets the self-duality constraint on the model value. -/
@[simp]
theorem selfDualTwoFormBundleInclusion_mk (s : SpinCStructure F E 4)
    {x : X} (p : s.P x) (a : selfDual o hQ b) :
    s.selfDualTwoFormBundleInclusion o hQ b (AssociatedBundle.mk SpinC p a) =
      AssociatedBundle.mk SpinC p (a : TwoFormModel hQ b) :=
  AssociatedBundle.continuousLinearMap_mk _ (fun _ _ ↦ rfl) p a

/-- The inclusion of the self-dual two-form fibre is injective. -/
theorem selfDualTwoFormBundleInclusion_injective (s : SpinCStructure F E 4) (x : X) :
    Function.Injective (s.selfDualTwoFormBundleInclusion o hQ b (x := x)) := by
  rw [selfDualTwoFormBundleInclusion_eq_continuousLinearMap,
    AssociatedBundle.coe_continuousLinearMap (G := SpinC) (P := s.P)
      (selfDual o hQ b).subtypeL (fun _ _ ↦ rfl) x]
  exact AssociatedBundle.map_injective _ Subtype.val_injective x

/-- The inclusion of `Λ⁺_s` into the bundle of two-vectors preserves inner products. -/
theorem inner_selfDualTwoFormBundleInclusion (s : SpinCStructure F E 4) {x : X}
    (a a' : s.selfDualTwoFormBundle o hQ b x) :
    ⟪s.selfDualTwoFormBundleInclusion o hQ b a, s.selfDualTwoFormBundleInclusion o hQ b a'⟫_ℝ =
      ⟪a, a'⟫_ℝ := by
  obtain ⟨p, a, rfl⟩ := AssociatedBundle.exists_mk a
  obtain ⟨a', rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC) (F := selfDual o hQ b) p).2 a'
  rw [selfDualTwoFormBundleInclusion_mk, selfDualTwoFormBundleInclusion_mk,
    AssociatedBundle.inner_mk, AssociatedBundle.inner_mk, Submodule.coe_inner]

variable (o hQ b) in
/-- **The Hodge star on the bundle of two-vectors** `Λ²_s x → Λ²_s x` of a `Spinᶜ` structure of
rank four: the model Hodge star of `o` descended to the associated bundle, so that
`⋆ [p, α] = [p, ⋆α]` in every frame `p` (`TauCeti.SpinCStructure.hodgeStarTwoFormBundle_mk`).
Through `twoFormEquiv` it is the Hodge star of the fibre `E x` for the orientation induced by `s`
(`TauCeti.SpinCStructure.hodgeStarTwoFormBundle_twoFormEquiv`). -/
def hodgeStarTwoFormBundle (s : SpinCStructure F E 4) (x : X) :
    s.twoFormBundle hQ b x →L[ℝ] s.twoFormBundle hQ b x :=
  AssociatedBundle.continuousLinearMap
    (hodgeStar o hQ b).toContinuousLinearEquiv.toContinuousLinearMap hodgeStar_smul x

/-- **The Hodge star in a frame**: `⋆ [p, α] = [p, ⋆α]`. -/
@[simp]
theorem hodgeStarTwoFormBundle_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (α : TwoFormModel hQ b) :
    s.hodgeStarTwoFormBundle o hQ b x (AssociatedBundle.mk SpinC p α) =
      AssociatedBundle.mk SpinC p (hodgeStar o hQ b α) :=
  AssociatedBundle.continuousLinearMap_mk _ hodgeStar_smul p α

/-- The bundle Hodge star fixes every two-form in the image of the self-dual fibre. -/
@[simp]
theorem hodgeStarTwoFormBundle_selfDualTwoFormBundleInclusion (s : SpinCStructure F E 4)
    {x : X} (a : s.selfDualTwoFormBundle o hQ b x) :
    s.hodgeStarTwoFormBundle o hQ b x (s.selfDualTwoFormBundleInclusion o hQ b a) =
      s.selfDualTwoFormBundleInclusion o hQ b a := by
  obtain ⟨p, v, rfl⟩ := AssociatedBundle.exists_mk a
  simp only [selfDualTwoFormBundleInclusion_mk, hodgeStarTwoFormBundle_mk,
    hodgeStar_coe_selfDual]

-- Keep this out of the simp set: `Set.mem_range` rewrites the left-hand side to an existential.
/-- A bundle two-form comes from the self-dual fibre exactly when the Hodge star fixes it. -/
theorem mem_range_selfDualTwoFormBundleInclusion_iff (s : SpinCStructure F E 4)
    {x : X} {α : s.twoFormBundle hQ b x} :
    α ∈ Set.range (s.selfDualTwoFormBundleInclusion o hQ b) ↔
      s.hodgeStarTwoFormBundle o hQ b x α = α := by
  constructor
  · rintro ⟨a, rfl⟩
    exact hodgeStarTwoFormBundle_selfDualTwoFormBundleInclusion s a
  · obtain ⟨p, v, rfl⟩ := AssociatedBundle.exists_mk α
    rw [hodgeStarTwoFormBundle_mk]
    intro h
    have hv : v ∈ selfDual o hQ b :=
      mem_selfDual_iff.mpr ((AssociatedBundle.mk_bijective p).injective h)
    exact ⟨AssociatedBundle.mk SpinC p ⟨v, hv⟩,
      selfDualTwoFormBundleInclusion_mk s p ⟨v, hv⟩⟩

/-- **The Hodge star of `Λ²_s` is an involution.** -/
@[simp]
theorem hodgeStarTwoFormBundle_hodgeStarTwoFormBundle (s : SpinCStructure F E 4) {x : X}
    (α : s.twoFormBundle hQ b x) :
    s.hodgeStarTwoFormBundle o hQ b x (s.hodgeStarTwoFormBundle o hQ b x α) = α := by
  obtain ⟨p, α, rfl⟩ := AssociatedBundle.exists_mk α
  simp

variable (o hQ b) in
/-- **The self-dual part on the bundle of two-vectors**, `P⁺ α = (α + ⋆α) / 2`
(`TauCeti.SpinCStructure.selfDualPartTwoFormBundle_apply`): the model self-dual part
`TauCeti.SpinCStructure.TwoFormModel.selfDualPartL`, followed by the inclusion of `Λ⁺`, descended to
the associated bundle. -/
def selfDualPartTwoFormBundle (s : SpinCStructure F E 4) (x : X) :
    s.twoFormBundle hQ b x →L[ℝ] s.twoFormBundle hQ b x :=
  AssociatedBundle.continuousLinearMap ((selfDual o hQ b).subtypeL ∘L selfDualPartL o hQ b)
    (fun g α ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, selfDualPartL_smul,
        Submodule.subtypeL_apply, Submodule.subtypeL_apply, coe_smul_selfDual]) x

/-- **The self-dual part in a frame**: `P⁺ [p, α] = [p, (α + ⋆α) / 2]`. -/
@[simp]
theorem selfDualPartTwoFormBundle_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (α : TwoFormModel hQ b) :
    s.selfDualPartTwoFormBundle o hQ b x (AssociatedBundle.mk SpinC p α) =
      AssociatedBundle.mk SpinC p ((2⁻¹ : ℝ) • (α + hodgeStar o hQ b α)) := by
  rw [selfDualPartTwoFormBundle, AssociatedBundle.continuousLinearMap_mk,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, coe_selfDualPartL_apply]

/-- **The self-dual part** is `P⁺ α = (α + ⋆α) / 2`. -/
theorem selfDualPartTwoFormBundle_apply (s : SpinCStructure F E 4) {x : X}
    (α : s.twoFormBundle hQ b x) :
    s.selfDualPartTwoFormBundle o hQ b x α =
      (2⁻¹ : ℝ) • (α + s.hodgeStarTwoFormBundle o hQ b x α) := by
  obtain ⟨p, α, rfl⟩ := AssociatedBundle.exists_mk α
  rw [selfDualPartTwoFormBundle_mk, hodgeStarTwoFormBundle_mk, AssociatedBundle.mk_smul_scalar,
    AssociatedBundle.mk_add]

/-- **The self-dual part is self-dual**: `⋆ P⁺ α = P⁺ α`. -/
@[simp]
theorem hodgeStarTwoFormBundle_selfDualPartTwoFormBundle (s : SpinCStructure F E 4) {x : X}
    (α : s.twoFormBundle hQ b x) :
    s.hodgeStarTwoFormBundle o hQ b x (s.selfDualPartTwoFormBundle o hQ b x α) =
      s.selfDualPartTwoFormBundle o hQ b x α := by
  rw [selfDualPartTwoFormBundle_apply, map_smul, map_add,
    hodgeStarTwoFormBundle_hodgeStarTwoFormBundle]
  exact congrArg ((2⁻¹ : ℝ) • ·) (add_comm _ _)

/-- **The self-dual part fixes exactly the self-dual vectors**: `P⁺ α = α` if and only if
`⋆α = α`. -/
theorem selfDualPartTwoFormBundle_eq_self_iff (s : SpinCStructure F E 4) {x : X}
    {α : s.twoFormBundle hQ b x} :
    s.selfDualPartTwoFormBundle o hQ b x α = α ↔ s.hodgeStarTwoFormBundle o hQ b x α = α := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := hodgeStarTwoFormBundle_selfDualPartTwoFormBundle (o := o) s α
    rwa [h] at h'
  · rw [selfDualPartTwoFormBundle_apply, h, ← two_smul ℝ α, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **The self-dual part is a projection**: `P⁺ (P⁺ α) = P⁺ α`. -/
@[simp]
theorem selfDualPartTwoFormBundle_selfDualPartTwoFormBundle (s : SpinCStructure F E 4) {x : X}
    (α : s.twoFormBundle hQ b x) :
    s.selfDualPartTwoFormBundle o hQ b x (s.selfDualPartTwoFormBundle o hQ b x α) =
      s.selfDualPartTwoFormBundle o hQ b x α :=
  (selfDualPartTwoFormBundle_eq_self_iff s).2 (hodgeStarTwoFormBundle_selfDualPartTwoFormBundle s α)

/-- **The self-dual part absorbs the Hodge star**: `P⁺ (⋆α) = P⁺ α`. -/
@[simp]
theorem selfDualPartTwoFormBundle_hodgeStarTwoFormBundle (s : SpinCStructure F E 4) {x : X}
    (α : s.twoFormBundle hQ b x) :
    s.selfDualPartTwoFormBundle o hQ b x (s.hodgeStarTwoFormBundle o hQ b x α) =
      s.selfDualPartTwoFormBundle o hQ b x α := by
  rw [selfDualPartTwoFormBundle_apply, selfDualPartTwoFormBundle_apply,
    hodgeStarTwoFormBundle_hodgeStarTwoFormBundle (o := o) s α]
  exact congrArg ((2⁻¹ : ℝ) • ·) (add_comm _ _)

/-- **The self-dual part kills exactly the anti-self-dual vectors**: `P⁺ α = 0` if and only if
`⋆α = -α`. -/
theorem selfDualPartTwoFormBundle_eq_zero_iff (s : SpinCStructure F E 4) {x : X}
    {α : s.twoFormBundle hQ b x} :
    s.selfDualPartTwoFormBundle o hQ b x α = 0 ↔ s.hodgeStarTwoFormBundle o hQ b x α = -α := by
  rw [selfDualPartTwoFormBundle_apply, smul_eq_zero, or_iff_right (inv_ne_zero two_ne_zero),
    add_eq_zero_iff_eq_neg']

/-! ### The Hodge star of the fibres -/

variable [∀ x, Fact (finrank ℝ (E x) = 4)]

/-- The dimension `Fact` makes the fibres finite-dimensional. -/
local instance (priority := 100) finiteDimensional_hodgeStarFiber (x : X) :
    FiniteDimensional ℝ (E x) := .of_fact_finrank_eq_succ 3

/-- The dimension of the fibre `E x`, in the form taken by the Hodge star of two-forms. -/
local notation "hklE" x =>
  (Eq.symm (Fact.out : finrank ℝ (E x) = 4) : 2 + 2 = finrank ℝ (E x))

/-- The Hodge star of two-forms on the fibre `E x`, for the orientation induced by `s`. -/
local notation "⋆[" s ", " x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (s : SpinCStructure F E 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x) (hklE x)

/-- **The bundle map is the Hodge star of the fibre**: through `⋀² (E x) ≃ Λ²_s x`, the Hodge star
of `Λ²_s` is the Hodge star of `⋀² (E x)` for the orientation of `E x` induced by `s` from `o`. -/
@[simp]
theorem hodgeStarTwoFormBundle_twoFormEquiv (s : SpinCStructure F E 4) {x : X}
    (α : ⋀[ℝ]^2 (E x)) :
    s.hodgeStarTwoFormBundle o hQ b x (s.twoFormEquiv hQ b x α) =
      s.twoFormEquiv hQ b x (⋆[s, x] α) := by
  let p : s.P x := Classical.arbitrary _
  rw [twoFormEquiv_apply s p, twoFormEquiv_apply s p, hodgeStarTwoFormBundle_mk]
  congr 1
  apply (toExteriorPower (hQ := hQ) (b := b)).injective
  rw [toExteriorPower_hodgeStar, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, map_vectorFrame_hodgeStar]

/-- **The self-dual vectors of `Λ²_s` are the self-dual forms of the fibre**: `⋆ [α] = [α]` if and
only if `α ∈ Λ⁺_x`. -/
theorem hodgeStarTwoFormBundle_twoFormEquiv_eq_self_iff (s : SpinCStructure F E 4) {x : X}
    {α : ⋀[ℝ]^2 (E x)} :
    s.hodgeStarTwoFormBundle o hQ b x (s.twoFormEquiv hQ b x α) = s.twoFormEquiv hQ b x α ↔
      α ∈ s.selfDualForms o b x := by
  rw [hodgeStarTwoFormBundle_twoFormEquiv, (s.twoFormEquiv hQ b x).injective.eq_iff,
    mem_selfDualForms_iff]

/-- **The self-dual part of `Λ²_s` is the self-dual part of the fibre**: through
`⋀² (E x) ≃ Λ²_s x`, `P⁺` is `α ↦ (α + ⋆α) / 2` for the Hodge star of `⋀² (E x)`. -/
@[simp]
theorem selfDualPartTwoFormBundle_twoFormEquiv (s : SpinCStructure F E 4) {x : X}
    (α : ⋀[ℝ]^2 (E x)) :
    s.selfDualPartTwoFormBundle o hQ b x (s.twoFormEquiv hQ b x α) =
      s.twoFormEquiv hQ b x ((2⁻¹ : ℝ) • (α + ⋆[s, x] α)) := by
  rw [selfDualPartTwoFormBundle_apply, hodgeStarTwoFormBundle_twoFormEquiv, map_smul, map_add]

/-- **The self-dual part takes values in the self-dual forms**: read on `⋀² (E x)`, `P⁺ β` lies in
`Λ⁺_x`. -/
theorem twoFormEquiv_symm_selfDualPartTwoFormBundle_mem_selfDualForms
    (s : SpinCStructure F E 4) {x : X} (β : s.twoFormBundle hQ b x) :
    (s.twoFormEquiv hQ b x).symm (s.selfDualPartTwoFormBundle o hQ b x β) ∈
      s.selfDualForms o b x := by
  rw [← hodgeStarTwoFormBundle_twoFormEquiv_eq_self_iff (hQ := hQ),
    LinearEquiv.apply_symm_apply]
  exact hodgeStarTwoFormBundle_selfDualPartTwoFormBundle s β

end TauCeti.SpinCStructure

/-! ### Smoothness -/

namespace TauCeti.SpinCStructure

open TwoFormModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {n : ℕ∞ω} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]

/-- **The Hodge star is a smooth bundle map**: `x ↦ ⋆` is a `C^n` section of the bundle
`Hom (Λ²_s, Λ²_s)`, for every `n`, in the charts of the associated bundles. -/
theorem contMDiff_hodgeStarTwoFormBundle (s : SpinCStructure F E 4) :
    ContMDiff IB (IB.prod 𝓘(ℝ, TwoFormModel hQ b →L[ℝ] TwoFormModel hQ b)) n
      (fun x ↦ TotalSpace.mk' (TwoFormModel hQ b →L[ℝ] TwoFormModel hQ b) x
        (s.hodgeStarTwoFormBundle o hQ b x)) :=
  AssociatedBundle.contMDiff_continuousLinearMap _ _

/-- **The self-dual part is a smooth bundle map**: `x ↦ P⁺` is a `C^n` section of the bundle
`Hom (Λ²_s, Λ²_s)`, for every `n`. -/
theorem contMDiff_selfDualPartTwoFormBundle (s : SpinCStructure F E 4) :
    ContMDiff IB (IB.prod 𝓘(ℝ, TwoFormModel hQ b →L[ℝ] TwoFormModel hQ b)) n
      (fun x ↦ TotalSpace.mk' (TwoFormModel hQ b →L[ℝ] TwoFormModel hQ b) x
        (s.selfDualPartTwoFormBundle o hQ b x)) :=
  AssociatedBundle.contMDiff_continuousLinearMap _ _

end TauCeti.SpinCStructure

section Smooth

open TauCeti TauCeti.SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {n : ℕ∞ω} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {s : SpinCStructure F E 4} {f : M → X} {α : ∀ m, s.twoFormBundle hQ b (f m)}

/-- **The Hodge star preserves smooth sections**: for a `C^n` family `α` of two-vectors over a base
map, `⋆α` is a `C^n` family of two-vectors. -/
theorem ContMDiff.hodgeStarTwoFormBundle
    (hα : ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, α m⟩ : TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b)))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.hodgeStarTwoFormBundle o hQ b (f m) (α m)⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) :=
  hα.associatedBundleContinuousLinearMap _ _

/-- **The self-dual part preserves smooth sections**: for a `C^n` family `α` of two-vectors over a
base map, `(α + ⋆α) / 2` is a `C^n` family of two-vectors. -/
theorem ContMDiff.selfDualPartTwoFormBundle
    (hα : ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, α m⟩ : TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b)))) :
    ContMDiff IM (IB.prod 𝓘(ℝ, TwoFormModel hQ b)) n
      (fun m ↦ (⟨f m, s.selfDualPartTwoFormBundle o hQ b (f m) (α m)⟩ :
        TotalSpace (TwoFormModel hQ b) (s.twoFormBundle hQ b))) :=
  hα.associatedBundleContinuousLinearMap _ _

end Smooth
