/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.FiniteIndex
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.GeneralLinear
public import TauCeti.Algebra.HopfAlgebra.Dilatation.Fiber
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# The identity component of a smooth integral model

Let `O` be a discrete valuation ring with residue field `κ`, let `K` be a field containing `O`, and
let `𝒢` be a smooth affine `O`-model of an affine `K`-group `G`. The identity component `𝒢°` is `𝒢`
with the components of the special fiber `𝒢_κ` other than `(𝒢_κ)°` removed. It is constructed as
the dilatation of `𝒢` in the closed subgroup `(𝒢_κ)°`, so that it is affine; since `(𝒢_κ)°` is open
in `𝒢_κ`, it is an open subgroup scheme of `𝒢` and is again a smooth model of `G`, with special
fiber `(𝒢_κ)°`.

If `G` is connected, `𝒢°` has connected fibers, and a model with connected fibers maps to `𝒢°`
exactly when it maps to `𝒢`. A point of `𝒢(O)` lies in `𝒢°(O)` exactly when its reduction lies in
`(𝒢_κ)°(κ)`, so `𝒢°(O)` has finite index in `𝒢(O)`, for every residue field `κ`.

## Main declarations

* `TauCeti.IntegralModel.SmoothModel.identityComponent`: the identity component `𝒢°`, with the
  inclusion `SmoothModel.identityComponentHom` of `𝒢°` in `𝒢`, an open immersion by
  `SmoothModel.isOpenImmersion_identityComponentHom`.
* `TauCeti.IntegralModel.SmoothModel.specialFiberIdentityComponentIso`: the special fiber of `𝒢°` is
  `(𝒢_κ)°`.
* `TauCeti.IntegralModel.SmoothModel.hasConnectedFibers_identityComponent`: `𝒢°` has connected
  fibers if `G` is connected.
* `TauCeti.IntegralModel.SmoothModel.Hom.identityComponent`: functoriality.
* `TauCeti.IntegralModel.SmoothModel.nonempty_hom_identityComponent_iff`: a model with connected
  fibers maps to `𝒢°` exactly when it maps to `𝒢`.
* `TauCeti.IntegralModel.SmoothModel.hasConnectedFibers_iff_isIso_identityComponentHom`: `𝒢` has
  connected fibers exactly when `𝒢° = 𝒢`; in particular for `GL_n`
  (`SmoothModel.isIso_identityComponentHom_generalLinear`).
* `TauCeti.IntegralModel.SmoothModel.integralPoints_identityComponent_le`,
  `TauCeti.IntegralModel.SmoothModel.mem_integralPoints_identityComponent_iff`,
  `TauCeti.IntegralModel.SmoothModel.integralPoints_identityComponent_finiteIndex`: the integral
  points of `𝒢°`, a subgroup of finite index in those of `𝒢`.

## References

* `TauCetiRoadmap/ReductiveGroupsPartII/README.md`, RG2.3.1.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984),
  1.2.2–1.2.5 and 1.2.12, pp. 17–20, and Lemma 2.2.6, p. 46.
-/

public section

open AlgebraicGeometry CategoryTheory TensorProduct IsLocalRing

namespace TauCeti.IntegralModel.SmoothModel

universe u

variable {O K : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] {H : FiniteTypeCommHopfAlgCat.{u, u} K} (𝒢 : SmoothModel O K H)

omit [Field K] [Algebra O K] in
private theorem ker_algebraMap_residueField : RingHom.ker (algebraMap O (ResidueField O)) =
    Ideal.span {(IsDiscreteValuationRing.exists_irreducible O).choose} :=
  ker_residue.trans (IsDiscreteValuationRing.exists_irreducible O).choose_spec.maximalIdeal_eq

/-- The dilatation center of the identity component of the special fiber: the ideal of the
functions on `𝒢` which vanish on `(𝒢_κ)°`, at a chosen uniformizer of `O`. -/
noncomputable def identityComponentCenter :
    DilatationCenter (IsDiscreteValuationRing.exists_irreducible O).choose 𝒢.coord :=
  .ofHopfIdeal (κ := ResidueField O)
    (IsRegular.of_ne_zero (IsDiscreteValuationRing.exists_irreducible O).choose_spec.ne_zero).left
    residue_surjective
    (ker_residue.trans (IsDiscreteValuationRing.exists_irreducible O).choose_spec.maximalIdeal_eq)
    (HopfAlgebra.identityComponentHopfIdeal (k := ResidueField O) (H := 𝒢.specialFiber))

/-- A function on `𝒢` lies in the dilatation center of the identity component exactly when its
restriction to the special fiber vanishes on `(𝒢_κ)°`. -/
theorem mem_toIdeal_identityComponentCenter {x : 𝒢.coord} :
    x ∈ 𝒢.identityComponentCenter.toIdeal ↔
      (1 ⊗ₜ[O] x : ResidueField O ⊗[O] 𝒢.coord) ∈
        HopfAlgebra.identityComponentHopfIdeal (k := ResidueField O) (H := 𝒢.specialFiber) :=
  DilatationCenter.mem_toIdeal_ofHopfIdeal

omit [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] in
private theorem exists_isIdempotentElem {k : Type u} [Field k]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) : ∃ e : G, IsIdempotentElem e ∧
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := G)).toIdeal = Ideal.span {1 - e} :=
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing k G
  ⟨_, PrimeSpectrum.isIdempotentElem_connectedComponentIdempotent _,
    HopfAlgebra.identityComponentHopfIdeal_toIdeal_eq_span⟩

/-- The identity component of the special fiber is open: there is a function on `𝒢` whose
restriction to the special fiber is the indicator function of `(𝒢_κ)°`. -/
private theorem exists_lift_idempotent : ∃ f : 𝒢.coord,
    1 - f ∈ 𝒢.identityComponentCenter.toIdeal ∧ ∀ x ∈ 𝒢.identityComponentCenter.toIdeal,
      algebraMap O 𝒢.coord (IsDiscreteValuationRing.exists_irreducible O).choose ∣ f * x := by
  obtain ⟨e, he, hJ⟩ := exists_isIdempotentElem 𝒢.specialFiber
  obtain ⟨f, hf⟩ := Algebra.TensorProduct.includeRight_surjective 𝒢.coord residue_surjective e
  refine ⟨f, ?_, 𝒢.identityComponentCenter.dvd_mul_of_one_tmul_eq residue_surjective
    ker_algebraMap_residueField he hf
      fun x hx ↦ hJ.le (𝒢.mem_toIdeal_identityComponentCenter.mp hx)⟩
  refine 𝒢.mem_toIdeal_identityComponentCenter.mpr (hJ.ge ?_)
  have h : (1 ⊗ₜ[O] (1 - f) : ResidueField O ⊗[O] 𝒢.coord) = 1 - e := by
    rw [TensorProduct.tmul_sub, ← hf]
    rfl
  rw [h]
  exact Ideal.mem_span_singleton_self _

/-- The dilatation in the identity component of the special fiber is smooth. -/
instance smooth_dilatation_identityComponentCenter :
    Algebra.Smooth O 𝒢.identityComponentCenter.Dilatation :=
  have ⟨_, h1, hf⟩ := 𝒢.exists_lift_idempotent
  𝒢.identityComponentCenter.smooth_dilatation h1 hf

/-- The dilatation in the identity component of the special fiber is of finite type. -/
instance finiteType_dilatation_identityComponentCenter :
    Algebra.FiniteType O 𝒢.identityComponentCenter.Dilatation :=
  inferInstance

/-- The base change of `O[𝒢] → O[𝒢°]` to an `O`-algebra `L`, as a map of algebras. -/
private theorem coe_baseChangeMap_toDilatation (L : Type u) [CommRing L] [Algebra O L] :
    ⇑(FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.baseChangeMap (K := L)
      (FiniteTypeCommHopfAlgCat.ofHom (H := 𝒢.coord) 𝒢.identityComponentCenter.toDilatation))) =
      ⇑(Algebra.TensorProduct.map (AlgHom.id L L)
        (IsScalarTower.toAlgHom O 𝒢.coord 𝒢.identityComponentCenter.Dilatation)) := by
  funext z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, ha, hb, map_add]
  | tmul s a =>
    rw [FiniteTypeCommHopfAlgCat.baseChangeMap_apply_tmul, Algebra.TensorProduct.map_tmul,
      FiniteTypeCommHopfAlgCat.toBialgHom_ofHom, DilatationCenter.toDilatation_apply]
    rfl

variable [FaithfulSMul O K]

private theorem baseChangeMap_toDilatation_bijective : Function.Bijective
    (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.baseChangeMap (K := K)
      (FiniteTypeCommHopfAlgCat.ofHom (H := 𝒢.coord)
        𝒢.identityComponentCenter.toDilatation))) := by
  have : Module.IsTorsionFree O K := inferInstance
  have hϖ := (IsDiscreteValuationRing.exists_irreducible O).choose_spec.ne_zero
  have hu : IsUnit (algebraMap O K (IsDiscreteValuationRing.exists_irreducible O).choose) :=
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mpr hϖ).isUnit
  rw [coe_baseChangeMap_toDilatation]
  exact 𝒢.identityComponentCenter.baseChange_toDilatation_bijective K hu

/-- The generic fiber of the dilatation in the identity component of the special fiber is the
generic fiber of `𝒢`. -/
private noncomputable def dilatationGenericFiberIso :
    FiniteTypeCommHopfAlgCat.baseChange (K := K) 𝒢.coord ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := K)
        (.of O 𝒢.identityComponentCenter.Dilatation) :=
  ObjectProperty.isoMk _ (CommHopfAlgCat.isoMk
    (BialgEquiv.ofBijective _ 𝒢.baseChangeMap_toDilatation_bijective))

/-- **The identity component `𝒢°` of a smooth model**: the dilatation of `𝒢` in the identity
component of its special fiber, that is, `𝒢` with the other components of the special fiber removed.
It is the open subgroup scheme of `𝒢` with generic fiber `G` and special fiber `(𝒢_κ)°`. If `G` is
connected, this is the open subgroup whose fibers are the identity components of the fibers of `𝒢`;
if `G` is not connected, that subgroup has generic fiber `G°` and is not a model of `G`. -/
noncomputable def identityComponent : SmoothModel O K H where
  coord := .of O 𝒢.identityComponentCenter.Dilatation
  smooth := 𝒢.smooth_dilatation_identityComponentCenter
  genericFiberIso := 𝒢.dilatationGenericFiberIso.symm ≪≫ 𝒢.genericFiberIso

/-- The coordinate algebra of `𝒢°` is the dilatation of that of `𝒢` in the identity component of the
special fiber. -/
theorem identityComponent_coord :
    𝒢.identityComponent.coord = .of O 𝒢.identityComponentCenter.Dilatation :=
  (rfl)

/-- The inclusion `𝒢° → 𝒢`. -/
noncomputable def identityComponentHom : Hom 𝒢 𝒢.identityComponent :=
  CostructuredArrow.homMk
    (FiniteTypeCommHopfAlgCat.ofHom (H := 𝒢.coord) 𝒢.identityComponentCenter.toDilatation)
    (by
      exact 𝒢.dilatationGenericFiberIso.hom_inv_id_assoc 𝒢.genericFiberIso.hom)

/-- **The identity component is an open subgroup scheme.** -/
theorem isOpenImmersion_identityComponentHom : IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (FiniteTypeCommHopfAlgCat.toBialgHom (H := 𝒢.coord) (K := 𝒢.identityComponent.coord)
      𝒢.identityComponentHom.left : 𝒢.coord →+* 𝒢.identityComponent.coord))) := by
  obtain ⟨f, h1, hf⟩ := 𝒢.exists_lift_idempotent
  have h : (FiniteTypeCommHopfAlgCat.toBialgHom (H := 𝒢.coord) (K := 𝒢.identityComponent.coord)
      𝒢.identityComponentHom.left : 𝒢.coord →+* 𝒢.identityComponent.coord) =
      algebraMap 𝒢.coord 𝒢.identityComponentCenter.Dilatation :=
    RingHom.ext fun x ↦ 𝒢.identityComponentCenter.toDilatation_apply x
  rw [h]
  exact 𝒢.identityComponentCenter.isOpenImmersion_dilatation h1 hf

/-! ### The special fiber -/

/-- The inclusion of the special fiber of `𝒢°` in that of `𝒢`. -/
private noncomputable def specialFiberMap : 𝒢.specialFiber ⟶ 𝒢.identityComponent.specialFiber :=
  FiniteTypeCommHopfAlgCat.baseChangeMap 𝒢.identityComponentHom.left

private theorem specialFiberMap_surjective :
    Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.specialFiberMap) := by
  obtain ⟨f, h1, hf⟩ := 𝒢.exists_lift_idempotent
  have := 𝒢.identityComponentCenter.baseChange_toDilatation_surjective (κ := ResidueField O)
    residue_surjective h1 hf (RingHom.mem_ker.mp
      (ker_algebraMap_residueField (O := O) ▸ Ideal.mem_span_singleton_self _))
  rw [← coe_baseChangeMap_toDilatation] at this
  exact this

private theorem ker_specialFiberMap :
    HopfIdeal.kerOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.specialFiberMap)
      𝒢.specialFiberMap_surjective =
        HopfAlgebra.identityComponentHopfIdeal (k := ResidueField O) (H := 𝒢.specialFiber) := by
  obtain ⟨f, h1, hf⟩ := 𝒢.exists_lift_idempotent
  have hker := 𝒢.identityComponentCenter.ker_baseChange_toDilatation (κ := ResidueField O)
    residue_surjective ker_algebraMap_residueField h1 hf
  have hcoe (z : ResidueField O ⊗[O] 𝒢.coord) :
      FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.specialFiberMap z = _ :=
    congrFun (𝒢.coe_baseChangeMap_toDilatation (ResidueField O)) z
  ext z
  obtain ⟨a, rfl⟩ := Algebra.TensorProduct.includeRight_surjective 𝒢.coord residue_surjective z
  rw [HopfIdeal.mem_kerOfSurjective, hcoe]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle : 𝒢.identityComponentCenter.toIdeal.map (Algebra.TensorProduct.includeRight :
        𝒢.coord →ₐ[O] ResidueField O ⊗[O] 𝒢.coord).toRingHom ≤
        (HopfAlgebra.identityComponentHopfIdeal (k := ResidueField O)
          (H := 𝒢.specialFiber)).toIdeal := Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      Ideal.mem_comap.mpr (𝒢.mem_toIdeal_identityComponentCenter.mp hx)
    exact hle (hker.le h)
  · exact hker.ge (Ideal.mem_map_of_mem _ (𝒢.mem_toIdeal_identityComponentCenter.mpr h))

/-- The quotient by the kernel of a surjective map of finite-type Hopf algebras. -/
private noncomputable def quotientIsoOfSurjective {k : Type u} [Field k]
    {G G' : FiniteTypeCommHopfAlgCat.{u, u} k} (φ : G ⟶ G')
    (hφ : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom φ)) {J : HopfIdeal k G}
    (hJ : HopfIdeal.kerOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom φ) hφ = J) :
    FiniteTypeCommHopfAlgCat.quotient G J ≅ G' :=
  eqToIso (congrArg _ hJ.symm) ≪≫ ObjectProperty.isoMk _ (CommHopfAlgCat.isoMk
    (HopfIdeal.kerLiftBialgEquiv (FiniteTypeCommHopfAlgCat.toBialgHom φ) hφ))

private theorem mkQuotient_comp_quotientIsoOfSurjective_hom {k : Type u} [Field k]
    {G G' : FiniteTypeCommHopfAlgCat.{u, u} k} (φ : G ⟶ G')
    (hφ : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom φ)) {J : HopfIdeal k G}
    (hJ : HopfIdeal.kerOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom φ) hφ = J) :
    FiniteTypeCommHopfAlgCat.mkQuotient G J ≫ (quotientIsoOfSurjective φ hφ hJ).hom = φ := by
  subst hJ
  refine FiniteTypeCommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ ?_)
  simp only [quotientIsoOfSurjective, eqToIso_refl, Iso.refl_trans]
  exact (HopfIdeal.kerLiftBialgEquiv_apply _ hφ _).trans (HopfIdeal.kerLiftBialgHom_mk _ hφ x)

/-- **The special fiber of `𝒢°` is `(𝒢_κ)°`.** -/
noncomputable def specialFiberIdentityComponentIso :
    𝒢.identityComponent.specialFiber ≅
      FiniteTypeCommHopfAlgCat.identityComponent 𝒢.specialFiber :=
  (quotientIsoOfSurjective 𝒢.specialFiberMap 𝒢.specialFiberMap_surjective
    𝒢.ker_specialFiberMap).symm

/-- Under `specialFiberIdentityComponentIso`, the special fiber of the inclusion `𝒢° → 𝒢` is the
inclusion of `(𝒢_κ)°` in `𝒢_κ`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_specialFiberIdentityComponentIso_inv :
    FiniteTypeCommHopfAlgCat.mkQuotient 𝒢.specialFiber
        (HopfAlgebra.identityComponentHopfIdeal (k := ResidueField O) (H := 𝒢.specialFiber)) ≫
        𝒢.specialFiberIdentityComponentIso.inv =
      FiniteTypeCommHopfAlgCat.baseChangeMap 𝒢.identityComponentHom.left :=
  mkQuotient_comp_quotientIsoOfSurjective_hom _ _ 𝒢.ker_specialFiberMap

/-- The special fiber of `𝒢°` is geometrically connected. -/
theorem geometricallyConnected_specialFiber_identityComponent :
    geometricallyConnectedCommHopfAlgProperty (ResidueField O)
      𝒢.identityComponent.specialFiber.obj :=
  (geometricallyConnectedCommHopfAlgProperty (ResidueField O)).prop_of_iso
    ((ObjectProperty.ι _).mapIso 𝒢.specialFiberIdentityComponentIso.symm)
    (FiniteTypeCommHopfAlgCat.geometricallyConnected_identityComponent 𝒢.specialFiber)

/-- **The identity component of a model of a connected group has connected fibers.** -/
theorem hasConnectedFibers_identityComponent
    (hH : geometricallyConnectedCommHopfAlgProperty K H.obj) :
    𝒢.identityComponent.HasConnectedFibers :=
  𝒢.identityComponent.hasConnectedFibers_iff.mpr
    ⟨hH, 𝒢.geometricallyConnected_specialFiber_identityComponent⟩

/-! ### The universal property -/

section UniversalProperty

variable {𝒢} {𝒢' : SmoothModel O K H}

section HomOfCenter

variable (f : Hom 𝒢 𝒢') (hf : ∀ x ∈ 𝒢.identityComponentCenter.toIdeal,
  FiniteTypeCommHopfAlgCat.toBialgHom (H := 𝒢.coord) (K := 𝒢'.coord) f.left x ∈
    Ideal.span {(algebraMap O 𝒢'.coord (IsDiscreteValuationRing.exists_irreducible O).choose)})

/-- The coordinate map `O[𝒢°] → O[𝒢']` extending that of a morphism `𝒢' → 𝒢` whose special fiber
lands in `(𝒢_κ)°`. -/
private noncomputable def coordOfCenter : 𝒢.identityComponent.coord ⟶ 𝒢'.coord :=
  FiniteTypeCommHopfAlgCat.ofHom (K := 𝒢'.coord) (𝒢.identityComponentCenter.liftBialgHom
    (FiniteTypeCommHopfAlgCat.toBialgHom (H := 𝒢.coord) (K := 𝒢'.coord) f.left) hf)

private theorem left_comp_coordOfCenter :
    (𝒢.identityComponentHom.left : 𝒢.coord ⟶ 𝒢.identityComponent.coord) ≫ coordOfCenter f hf =
      f.left :=
  FiniteTypeCommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦
    (congrArg _ (𝒢.identityComponentCenter.toDilatation_apply x)).trans
      (𝒢.identityComponentCenter.liftBialgHom_algebraMap _ hf x))

/-- A morphism of models `𝒢' → 𝒢` whose special fiber lands in `(𝒢_κ)°` factors through `𝒢°`. -/
private noncomputable def homOfCenter : Hom 𝒢.identityComponent 𝒢' :=
  CostructuredArrow.homMk (coordOfCenter f hf) (by
    refine (Iso.eq_inv_comp 𝒢.dilatationGenericFiberIso).mpr ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine Eq.trans (congrArg (· ≫ 𝒢'.genericFiberIso.hom) ?_) (CostructuredArrow.w f)
    exact ((FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := K)).map_comp _ _).symm.trans
      (congrArg _ (left_comp_coordOfCenter f hf)))

end HomOfCenter

omit [FaithfulSMul O K] in
private theorem mem_span_of_one_tmul_eq_zero {x : 𝒢'.coord}
    (hx : (1 ⊗ₜ[O] x : ResidueField O ⊗[O] 𝒢'.coord) = 0) :
    x ∈ Ideal.span {(algebraMap O 𝒢'.coord
      (IsDiscreteValuationRing.exists_irreducible O).choose)} := by
  have h := Algebra.TensorProduct.ker_includeRight_of_surjective (T := 𝒢'.coord)
    (residue_surjective (R := O))
  rw [ker_algebraMap_residueField, Ideal.map_span, Set.image_singleton] at h
  exact h.le hx

omit [FaithfulSMul O K] in
private theorem one_tmul_map_mem (f : Hom 𝒢 𝒢') {x : 𝒢.coord}
    (hx : x ∈ 𝒢.identityComponentCenter.toIdeal) :
    (1 ⊗ₜ[O] FiniteTypeCommHopfAlgCat.toBialgHom (H := 𝒢.coord) (K := 𝒢'.coord) f.left x :
      ResidueField O ⊗[O] 𝒢'.coord) ∈
        HopfAlgebra.identityComponentHopfIdeal (k := ResidueField O) (H := 𝒢'.specialFiber) := by
  have h := HopfAlgebra.apply_mem_identityComponentHopfIdeal (k := ResidueField O)
    (FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.baseChangeMap
      (K := ResidueField O) (H := 𝒢.coord) (L := 𝒢'.coord) f.left))
    (𝒢.mem_toIdeal_identityComponentCenter.mp hx)
  rwa [FiniteTypeCommHopfAlgCat.baseChangeMap_apply_tmul] at h

/-- A morphism of models `𝒢' → 𝒢` factors through `𝒢°` if the special fiber of `𝒢'` is
connected. -/
noncomputable def homIdentityComponentOfConnected (f : Hom 𝒢 𝒢')
    (h𝒢' : geometricallyConnectedCommHopfAlgProperty (ResidueField O) 𝒢'.specialFiber.obj) :
    Hom 𝒢.identityComponent 𝒢' :=
  homOfCenter f fun x hx ↦ mem_span_of_one_tmul_eq_zero (by
    have := h𝒢'.connectedSpace
    have h := one_tmul_map_mem f hx
    rwa [HopfAlgebra.identityComponentHopfIdeal_eq_bot_iff_connectedSpace.mpr this,
      HopfIdeal.mem_bot] at h)

/-- **The identity component is functorial.** A morphism of models `𝒢' → 𝒢` restricts to a morphism
`𝒢'° → 𝒢°`. -/
noncomputable def Hom.identityComponent (f : Hom 𝒢 𝒢') :
    Hom 𝒢.identityComponent 𝒢'.identityComponent :=
  homIdentityComponentOfConnected (f ≫ 𝒢'.identityComponentHom)
    𝒢'.geometricallyConnected_specialFiber_identityComponent

/-- **The universal property of the identity component.** A model with connected fibers maps to `𝒢°`
exactly when it maps to `𝒢`. -/
theorem nonempty_hom_identityComponent_iff (h𝒢' : 𝒢'.HasConnectedFibers) :
    Nonempty (Hom 𝒢.identityComponent 𝒢') ↔ Nonempty (Hom 𝒢 𝒢') :=
  ⟨fun ⟨f⟩ ↦ ⟨𝒢.identityComponentHom ≫ f⟩,
    fun ⟨f⟩ ↦ ⟨homIdentityComponentOfConnected f h𝒢'.specialFiber⟩⟩

variable (𝒢) in
/-- **A model of a connected group has connected fibers exactly when it is its own identity
component.** -/
theorem hasConnectedFibers_iff_isIso_identityComponentHom
    (hH : geometricallyConnectedCommHopfAlgProperty K H.obj) :
    𝒢.HasConnectedFibers ↔ IsIso 𝒢.identityComponentHom := by
  refine ⟨fun h ↦ ⟨homIdentityComponentOfConnected (𝟙 𝒢.toCostructuredArrow) h.specialFiber,
    Subsingleton.elim (α := Hom 𝒢 𝒢) _ _,
    Subsingleton.elim (α := Hom 𝒢.identityComponent 𝒢.identityComponent) _ _⟩,
    fun h ↦ 𝒢.hasConnectedFibers_iff.mpr ⟨hH, ?_⟩⟩
  let e : 𝒢.coord ≅ 𝒢.identityComponent.coord :=
    (CostructuredArrow.proj _ _).mapIso (asIso 𝒢.identityComponentHom)
  exact (geometricallyConnectedCommHopfAlgProperty (ResidueField O)).prop_of_iso
    ((ObjectProperty.ι _).mapIso ((FiniteTypeCommHopfAlgCat.baseChangeFunctor
      (K := ResidueField O)).mapIso e.symm))
    𝒢.geometricallyConnected_specialFiber_identityComponent

end UniversalProperty

/-! ### Integral points -/

/-- The integral points of the identity component are integral points of the model. -/
theorem integralPoints_identityComponent_le :
    𝒢.identityComponent.integralPoints ≤ 𝒢.integralPoints :=
  𝒢.identityComponentHom.integralPoints_le

/-- The points `𝒢(O)` as a subgroup of `G(K)`, as a homomorphism with range the integral points. -/
private noncomputable def integralPointsHom :
    WithConv (𝒢.coord →ₐ[O] O) →* WithConv (H →ₐ[K] K) :=
  (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv) :
    WithConv (K ⊗[O] 𝒢.coord →ₐ[K] K) →* WithConv (H →ₐ[K] K)).comp
      (AlgHom.pointsBaseChange (k := O) (A := 𝒢.coord) K)

omit [IsDomain O] [IsDiscreteValuationRing O] [FaithfulSMul O K] in
private theorem integralPointsHom_apply (x : WithConv (𝒢.coord →ₐ[O] O)) (a : 𝒢.coord) :
    𝒢.integralPointsHom x (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a)) =
      algebraMap O K (x a) := by
  rw [integralPointsHom, MonoidHom.comp_apply, BialgHom.mapDomain_apply_apply,
    FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply, AlgHom.pointsBaseChange_apply_tmul, one_mul]

omit [IsDomain O] [IsDiscreteValuationRing O] [FaithfulSMul O K] in
private theorem range_integralPointsHom : 𝒢.integralPointsHom.range = 𝒢.integralPoints := by
  ext g
  rw [mem_integralPoints_iff_mapDomain, mem_integralPoints_iff_exists, MonoidHom.mem_range]
  refine exists_congr fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    refine WithConv.ext (AlgHom.ext fun z ↦ ?_)
    change AlgHom.pointsBaseChange (k := O) (A := 𝒢.coord) K x z = BialgHom.mapDomain _ _ z
    rw [BialgHom.mapDomain_apply_apply, integralPointsHom, MonoidHom.comp_apply,
      BialgHom.mapDomain_apply_apply, FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply]
  · refine WithConv.ext (AlgHom.ext fun z ↦ ?_)
    change 𝒢.integralPointsHom x z = g z
    rw [integralPointsHom, MonoidHom.comp_apply, BialgHom.mapDomain_apply_apply, h,
      BialgHom.mapDomain_apply_apply, FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply]

/-- **The integral points of the identity component.** Let `g ∈ 𝒢(O)`, given by an algebra map
`x : O[𝒢] → O`. Then `g` lies in `𝒢°(O)` exactly when its reduction lies in `(𝒢_κ)°(κ)`. -/
theorem mem_integralPoints_identityComponent_iff {g : WithConv (H →ₐ[K] K)}
    {x : WithConv (𝒢.coord →ₐ[O] O)}
    (hx : ∀ a, g (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a)) =
      algebraMap O K (x a)) :
    g ∈ 𝒢.identityComponent.integralPoints ↔
      AlgHom.pointsBaseChange (k := O) (A := 𝒢.coord) (ResidueField O) x ∈
        CommHopfAlgCat.quotientPointsSubgroup 𝒢.specialFiber.obj
          (HopfAlgebra.identityComponentHopfIdeal (k := ResidueField O) (H := 𝒢.specialFiber))
          (CommAlgCat.of (ResidueField O) (ResidueField O)) := by
  -- `y` is the restriction of `g` to `O[𝒢°]`, which agrees with `x` on `O[𝒢]`.
  let y : 𝒢.identityComponentCenter.Dilatation →ₐ[O] K :=
    ((g.ofConv.comp (FiniteTypeCommHopfAlgCat.toBialgHom
      𝒢.identityComponent.genericFiberIso.hom).toAlgHom).restrictScalars O).comp
        (Algebra.TensorProduct.includeRight :
          𝒢.identityComponent.coord →ₐ[O] K ⊗[O] 𝒢.identityComponent.coord)
  have hy (a : 𝒢.coord) : y (algebraMap _ _ a) = algebraMap O K (x a) := by
    rw [← hx, ← 𝒢.identityComponentHom.genericFiberIso_hom_one_tmul a]
    exact congrArg y (𝒢.identityComponentCenter.toDilatation_apply a).symm
  have hinj := FaithfulSMul.algebraMap_injective O K
  -- Both sides say that `x` sends the dilatation center into the maximal ideal.
  trans ∀ a ∈ 𝒢.identityComponentCenter.toIdeal, x a ∈
    Ideal.span {(IsDiscreteValuationRing.exists_irreducible O).choose}
  · rw [mem_integralPoints_iff]
    refine ⟨fun h a ha ↦ ?_, fun h b ↦ ?_⟩
    · obtain ⟨b, hb⟩ := 𝒢.identityComponentCenter.exists_smul_eq_algebraMap ha
      obtain ⟨c, hc⟩ := h b
      refine Ideal.mem_span_singleton.mpr ⟨c, hinj ?_⟩
      have hc' : algebraMap O K c = y b := hc
      rw [← hy, ← hb, map_smul, map_mul, hc', Algebra.smul_def]
    · have : Module.IsTorsionFree O K := inferInstance
      have hlift : y = (Algebra.ofId O K).comp
          (𝒢.identityComponentCenter.lift (C := O) x.ofConv h) :=
        𝒢.identityComponentCenter.hom_ext fun a ↦ by
          rw [hy, AlgHom.comp_apply, DilatationCenter.lift_algebraMap]
          rfl
      exact ⟨_, (DFunLike.congr_fun hlift b).symm⟩
  · rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    have key (a : 𝒢.coord) : AlgHom.pointsBaseChange (k := O) (A := 𝒢.coord) (ResidueField O) x
        (1 ⊗ₜ[O] a) = 0 ↔ x a ∈
          Ideal.span {(IsDiscreteValuationRing.exists_irreducible O).choose} := by
      rw [AlgHom.pointsBaseChange_apply_tmul, one_mul, ← ker_algebraMap_residueField,
        RingHom.mem_ker]
    refine ⟨fun h z hz ↦ ?_, fun h a ha ↦ (key a).mp
      (h _ (𝒢.mem_toIdeal_identityComponentCenter.mp ha))⟩
    obtain ⟨a, rfl⟩ := Algebra.TensorProduct.includeRight_surjective 𝒢.coord residue_surjective z
    exact (key a).mpr (h a (𝒢.mem_toIdeal_identityComponentCenter.mpr hz))

/-- **`𝒢°(O)` has finite index in `𝒢(O)`**, for every residue field: the quotient embeds in the set
of connected components of the special fiber. -/
instance integralPoints_identityComponent_finiteIndex :
    (𝒢.identityComponent.integralPoints.subgroupOf 𝒢.integralPoints).FiniteIndex := by
  let Q := CommHopfAlgCat.quotientPointsSubgroup 𝒢.specialFiber.obj
    (HopfAlgebra.identityComponentHopfIdeal (k := ResidueField O) (H := 𝒢.specialFiber))
    (CommAlgCat.of (ResidueField O) (ResidueField O))
  have hQ : Q.FiniteIndex := FiniteTypeCommHopfAlgCat.finiteIndex_identityComponentPoints _
  have h : 𝒢.identityComponent.integralPoints.comap 𝒢.integralPointsHom =
      Subgroup.comap (AlgHom.pointsBaseChange (k := O) (A := 𝒢.coord) (ResidueField O)) Q := by
    ext x
    exact 𝒢.mem_integralPoints_identityComponent_iff (𝒢.integralPointsHom_apply x)
  refine ⟨?_⟩
  change 𝒢.identityComponent.integralPoints.relIndex 𝒢.integralPoints ≠ 0
  rw [← 𝒢.range_integralPointsHom, ← Subgroup.index_comap, h, Subgroup.index_comap]
  exact fun h0 ↦ hQ.index_ne_zero (Subgroup.index_eq_zero_of_relIndex_eq_zero h0)

/-- The standard model of `GL_n` is its own identity component. -/
theorem isIso_identityComponentHom_generalLinear (n : ℕ) :
    IsIso (generalLinear O K n).identityComponentHom :=
  ((generalLinear O K n).hasConnectedFibers_iff_isIso_identityComponentHom
    (hasConnectedFibers_generalLinear O K n).genericFiber).mp
      (hasConnectedFibers_generalLinear O K n)

end TauCeti.IntegralModel.SmoothModel
