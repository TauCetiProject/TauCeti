/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.Hom
public import TauCeti.Geometry.ComplexAnalyticSpace.Gluing

import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Polynomial.Lift
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GammaSpecAdjunction

/-!
# The universal property of affine analytic models

For an ideal `I` of `ℂ[X₀, …, Xₙ₋₁]`, the affine analytic model `Ideal.toComplexAnalyticSpace I`
comes with the comparison morphism `Ideal.toSpecQuotient I` to `Spec (ℂ[X] ⧸ I)`. This file proves
its universal property: for every complex analytic space `A`, composition with the comparison is a
bijection from the morphisms of complex analytic spaces from `A` to the model to the morphisms of
locally ringed spaces over `Spec ℂ` from `A` to `Spec (ℂ[X] ⧸ I)`
(`Ideal.toComplexAnalyticSpaceHomEquiv`), natural in `A`
(`Ideal.toComplexAnalyticSpaceRepresentableBy`). So the model is the analytification of
`Spec (ℂ[X] ⧸ I)`. In Mathlib's terms, `Spec (ℂ[X] ⧸ I)` lies in the domain of definition of the
partial right adjoint of the inclusion of complex analytic spaces into locally ringed spaces over
`Spec ℂ` (`Ideal.rightAdjointObjIsDefined_specQuotient`).

Injectivity is `Ideal.hom_ext_of_comp_toSpecQuotient`. For surjectivity
(`Ideal.exists_hom_comp_toSpecQuotient_eq`), a morphism `f : A ⟶ Spec (ℂ[X] ⧸ I)` amounts to global
sections `s i` of `A`, the images of the variables, satisfying the equations in `I`. By uniqueness,
lifts glue (`TauCeti.ComplexAnalyticSpace.exists_hom_comp_eq_of_forall_exists_isOpenImmersion`), so
`A` may be replaced by a small open subspace of a local model `V(J) ⊆ U ⊆ ℂᵐ`. There the `s i` are
the restrictions of holomorphic functions `g i`, and the equations in `I` hold for the `g i` modulo
`J` (`TauCeti.closedAnalyticSubspace.exists_map_aeval_le_and_map_c_app_eq`). The holomorphic map
with coordinates `g i` then sends `V(J)` to the model of `I`, and this is the lift. Neither `I` nor
`J` is replaced by its radical, so the bijection holds for nonreduced `A` and nonreduced
`Spec (ℂ[X] ⧸ I)`.

## Main definitions

* `Ideal.toComplexAnalyticSpaceHomEquiv I A`: the bijection between morphisms from `A` to the model
  of `I` and morphisms from `A` to `Spec (ℂ[X] ⧸ I)` over `Spec ℂ`.
* `Ideal.toComplexAnalyticSpaceRepresentableBy I`: the same bijection, as a representation of the
  functor `A ↦ Hom(A, Spec (ℂ[X] ⧸ I))` on complex analytic spaces.

## References

* A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  Théorème et définition 1.1 and its proof.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.ComplexAnalyticSpace
open TopologicalSpace
open scoped Manifold ContDiff

universe u

namespace TauCeti.ComplexAnalyticSpace

open holomorphicStructureSheaf closedAnalyticSubspace TopCat.Presheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {𝓜 : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] {n : ℕ}
  {I : Ideal (MvPolynomial (Fin n) ℂ)}

local notation "𝒪" => TopCat.Sheaf.presheaf (C := CommRingCat) (holomorphicStructureSheaf 𝓜 X)

/-! ### Morphisms from a local model to the spectrum, on global sections -/

/-- The ring map `ℂ[X] → Γ(V(J))` given by pulling polynomial classes back along a morphism from a
local model to `Spec (ℂ[X] ⧸ I)`. -/
private def sectionsHom {J : Ideal ((𝒪).obj (op ⊤))}
    (f : (toOver.{u} J).left ⟶
      Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I)))) :
    MvPolynomial (Fin n) ℂ →+* (closedAnalyticSubspace J).presheaf.obj (op ⊤) :=
  (ULift.ringEquiv.toRingHom.comp ((closedAnalyticSubspace J).uliftΓIso.{u}).hom.hom).comp
    ((toSpecΓ _ ≫ LocallyRingedSpace.Γ.map f.op).hom.comp
      (ULift.ringEquiv.symm.toRingHom.comp (Ideal.Quotient.mk I)))

private theorem toSpecΓ_comp_Γ_map_apply_mk {J : Ideal ((𝒪).obj (op ⊤))}
    (f : (toOver.{u} J).left ⟶
      Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I)))) (p) :
    ((toSpecΓ _ ≫ LocallyRingedSpace.Γ.map f.op).hom (ULift.up (Ideal.Quotient.mk I p))) =
      (closedAnalyticSubspace J).uliftΓIso.{u}.inv (ULift.up (sectionsHom f p)) :=
  (((closedAnalyticSubspace J).uliftΓIso.{u}).hom_inv_id_apply _).symm

/-- Pulling back along a morphism over `Spec ℂ` sends polynomials in `I` to zero. -/
private theorem sectionsHom_eq_zero {J : Ideal ((𝒪).obj (op ⊤))}
    (f : (toOver.{u} J).left ⟶
      Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))))
    {p : MvPolynomial (Fin n) ℂ} (hp : p ∈ I) : sectionsHom f p = 0 :=
  LocallyRingedSpace.uliftΓIso_inv_up_injective.{u} _
    ((toSpecΓ_comp_Γ_map_apply_mk f p).symm.trans (by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
      exact (map_zero _).trans (map_zero _).symm))

/-- Pulling back along a morphism over `Spec ℂ` preserves constants. -/
private theorem sectionsHom_C {J : Ideal ((𝒪).obj (op ⊤))}
    (f : toOver.{u} J ⟶ Over.mk (Spec.locallyRingedSpaceMap
      (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift))) (c : ℂ) :
    sectionsHom f.left (MvPolynomial.C c) = constRingHom J c := by
  let a : CommRingCat.of (ULift.{u} ℂ) ⟶ CommRingCat.of (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I)) :=
    CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift
  -- The structure morphism of the local model pulls constants back to constant sections.
  have h₁ : toSpecΓ _ ≫ LocallyRingedSpace.Γ.map (toOver.{u} J).hom.op =
      CommRingCat.ofHom (constRingHom J).ulift ≫
        ((closedAnalyticSubspace J).uliftΓIso.{u}).inv := by
    rw [closedAnalyticSubspace.toOver_hom J]
    exact LocallyRingedSpace.Γ_map_toΓSpec_comp _ _
  -- `Spec` of the structure map of `ℂ[X] ⧸ I` is natural in the global sections.
  have h₂ : toSpecΓ _ ≫ LocallyRingedSpace.Γ.map (f.left ≫ Spec.locallyRingedSpaceMap a).op =
      a ≫ toSpecΓ _ ≫ LocallyRingedSpace.Γ.map f.left.op := by
    rw [Spec_Γ_naturality_assoc]
    exact congrArg (toSpecΓ _ ≫ ·)
      ((congrArg LocallyRingedSpace.Γ.map op_comp).trans (Functor.map_comp _ _ _))
  -- As `f` lies over `Spec ℂ`, it pulls constants back to constant sections as well.
  have h₃ : a ≫ toSpecΓ _ ≫ LocallyRingedSpace.Γ.map f.left.op =
      CommRingCat.ofHom (constRingHom J).ulift ≫ ((closedAnalyticSubspace J).uliftΓIso.{u}).inv :=
    h₂.symm.trans ((congrArg (fun k ↦ toSpecΓ _ ≫ LocallyRingedSpace.Γ.map (Quiver.Hom.op k))
      (Over.w f)).trans h₁)
  exact LocallyRingedSpace.uliftΓIso_inv_up_injective.{u} _
    ((toSpecΓ_comp_Γ_map_apply_mk f.left (MvPolynomial.C c)).symm.trans
      (ConcreteCategory.congr_hom h₃ (ULift.up c)))

/-- A morphism `m` of closed analytic subspaces followed by a morphism `f` to the spectrum pulls
polynomial classes back along `f` and then along `m`. -/
private theorem toSpecΓ_comp_Γ_map_uliftMap_comp_apply {J : Ideal ((𝒪).obj (op ⊤))}
    {Y : LocallyRingedSpace.{0}} (m : Y ⟶ closedAnalyticSubspace J)
    (f : (toOver.{u} J).left ⟶
      Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I)))) (p) :
    (toSpecΓ _ ≫ LocallyRingedSpace.Γ.map (LocallyRingedSpace.uliftMap.{u} m ≫ f).op).hom
      (ULift.up (Ideal.Quotient.mk I p)) =
        Y.uliftΓIso.{u}.inv (ULift.up (LocallyRingedSpace.Γ.map m.op (sectionsHom f p))) := by
  have h : toSpecΓ _ ≫ LocallyRingedSpace.Γ.map (LocallyRingedSpace.uliftMap.{u} m ≫ f).op =
      (toSpecΓ _ ≫ LocallyRingedSpace.Γ.map f.op) ≫
        LocallyRingedSpace.Γ.map (LocallyRingedSpace.uliftMap.{u} m).op := by
    rw [Category.assoc]
    exact congrArg (toSpecΓ _ ≫ ·)
      ((congrArg LocallyRingedSpace.Γ.map op_comp).trans (Functor.map_comp _ _ _))
  refine (ConcreteCategory.congr_hom h _).trans ?_
  exact (congrArg (LocallyRingedSpace.Γ.map (LocallyRingedSpace.uliftMap.{u} m).op)
    (toSpecΓ_comp_Γ_map_apply_mk f p)).trans
      (ConcreteCategory.congr_hom (LocallyRingedSpace.uliftΓIso_inv_comp_Γ_map_uliftMap.{u} m)
        (ULift.up (sectionsHom f p)))

/-! ### Morphisms from a local model given by holomorphic functions -/

/-- The comparison with the spectrum, on the local model underlying the affine analytic model. -/
private def localModelToSpec (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    (toOver.{u} I.toHolomorphic).left ⟶
      Spec.locallyRingedSpaceObj (CommRingCat.of (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))) :=
  (closedAnalyticSubspace I.toHolomorphic).ulift.{u}.toΓSpec ≫
    Spec.locallyRingedSpaceMap (Ideal.polynomialQuotientToLiftedSections I)

private theorem sectionsHom_localModelToSpec (p : MvPolynomial (Fin n) ℂ) :
    sectionsHom (localModelToSpec.{u} I) p =
      Ideal.polynomialQuotientToSections I (Ideal.Quotient.mk I p) :=
  LocallyRingedSpace.uliftΓIso_inv_up_injective.{u} _ ((toSpecΓ_comp_Γ_map_apply_mk _ p).symm.trans
    ((ConcreteCategory.congr_hom (LocallyRingedSpace.Γ_map_toΓSpec_comp _
      (Ideal.polynomialQuotientToLiftedSections I)) _).trans
      (ConcreteCategory.congr_hom (Ideal.polynomialQuotientToLiftedSections_def I)
        (ULift.up (Ideal.Quotient.mk I p)))))

/-- The morphism from the local model of `K` to the affine analytic model of `I` whose coordinates
are holomorphic functions `g i` satisfying the equations in `I` modulo `K`. -/
private def modelHom {K : Ideal ((𝒪).obj (op ⊤))} {g : Fin n → (𝒪).obj (op ⊤)}
    (h : I.map (MvPolynomial.aeval (R := ℂ) g).toRingHom ≤ K) :
    toOver.{u} K ⟶ (Ideal.toComplexAnalyticSpace.{u} I).obj :=
  mapOver (contMDiff_toAffineSpace g) (map_toHolomorphic_le h) ≫
    eqToHom (Ideal.toComplexAnalyticSpace_obj I).symm

private theorem modelHom_comp_toSpecQuotient_left {K : Ideal ((𝒪).obj (op ⊤))}
    {g : Fin n → (𝒪).obj (op ⊤)} (h : I.map (MvPolynomial.aeval (R := ℂ) g).toRingHom ≤ K) :
    (modelHom.{u} h ≫ Ideal.toSpecQuotient I).left =
      LocallyRingedSpace.uliftMap.{u}
        (closedAnalyticSubspace.map (contMDiff_toAffineSpace g) (map_toHolomorphic_le h)) ≫
          localModelToSpec I := by
  rw [modelHom, Over.comp_left, Over.comp_left, Ideal.toSpecQuotient_left, Over.eqToHom_left,
    mapOver_left]
  refine (Category.assoc _ _ _).trans (congrArg (LocallyRingedSpace.uliftMap.{u} _ ≫ ·) ?_)
  exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)

/-- The morphism with coordinates `g i` pulls the class of a polynomial `p` back to `p(g)`. -/
private theorem Γ_map_map_toAffineSpace {K : Ideal ((𝒪).obj (op ⊤))}
    {g : Fin n → (𝒪).obj (op ⊤)} (h : I.map (MvPolynomial.aeval (R := ℂ) g).toRingHom ≤ K)
    (p : MvPolynomial (Fin n) ℂ) :
    LocallyRingedSpace.Γ.map (closedAnalyticSubspace.map (contMDiff_toAffineSpace g)
        (map_toHolomorphic_le h)).op
          (Ideal.polynomialQuotientToSections I (Ideal.Quotient.mk I p)) =
      quotientIdealSheaf.restrictRingHom _ K (zeroLocus K) ⊤
        (MvPolynomial.aeval (R := ℂ) g p) := by
  refine (congrArg ((closedAnalyticSubspace.map (contMDiff_toAffineSpace g)
    (map_toHolomorphic_le h)).c.app (op ⊤)) (Ideal.polynomialQuotientToSections_mk I p)).trans ?_
  refine (map_c_app_restrictRingHom (contMDiff_toAffineSpace g) (map_toHolomorphic_le h) ⊤
    (polynomialToHolomorphic n p)).trans (congrArg _ ?_)
  -- `precomp … (op ⊤)` and `precompTop` agree pointwise.
  refine Eq.trans (holomorphicStructureSheaf.ext fun x ↦ ?_)
    (precompTop_toAffineSpace_polynomialToHolomorphic g p)
  exact (precomp_apply _ _ _ (contMDiff_toAffineSpace g) _ _ x).trans
    (precompTop_apply _ _ _ (contMDiff_toAffineSpace g) _ ⟨x.val, trivial⟩).symm

/-- **Local lifting.** A morphism from a local model `V(J)` to `Spec (ℂ[X] ⧸ I)` over `Spec ℂ`
factors, near each point of `V(J)`, through the affine analytic model of `I`. -/
private theorem exists_comp_toSpecQuotient_eq_mapOver_comp {J : Ideal ((𝒪).obj (op ⊤))}
    (f : toOver.{u} J ⟶ Over.mk (Spec.locallyRingedSpaceMap
      (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift))) (z : zeroLocus J) :
    ∃ (V : Opens X) (_ : z.val ∈ V)
      (l : toOver.{u} (J.map (precompTop 𝓜 V Subtype.val contMDiff_subtypeVal)) ⟶
        (Ideal.toComplexAnalyticSpace.{u} I).obj),
      l ≫ Ideal.toSpecQuotient I = mapOver contMDiff_subtypeVal le_rfl ≫ f := by
  obtain ⟨V, hzV, g, hg, hΘ⟩ := exists_map_aeval_le_and_map_c_app_eq (sectionsHom f.left)
    (sectionsHom_C f) (I := I) (fun _ hp ↦ sectionsHom_eq_zero f.left hp) z
  refine ⟨V, hzV, modelHom hg, Over.OverMorphism.ext ?_⟩
  rw [modelHom_comp_toSpecQuotient_left, Over.comp_left, mapOver_left]
  -- Both sides are morphisms to a spectrum; compare the pullbacks of polynomial classes.
  refine LocallyRingedSpace.hom_ext_of_toSpecΓ_comp_Γ_map_eq
    (CommRingCat.hom_ext (RingHom.ext fun ⟨q⟩ ↦ ?_))
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine (toSpecΓ_comp_Γ_map_uliftMap_comp_apply _ (localModelToSpec I) p).trans
    (Eq.trans ?_ (toSpecΓ_comp_Γ_map_uliftMap_comp_apply _ f.left p).symm)
  refine congrArg (fun s ↦ (closedAnalyticSubspace _).uliftΓIso.{u}.inv (ULift.up s)) ?_
  rw [sectionsHom_localModelToSpec]
  exact (Γ_map_map_toAffineSpace hg p).trans (hΘ p).symm

end TauCeti.ComplexAnalyticSpace

/-! ### The universal property -/

namespace Ideal

variable {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))

/-- **Existence in the universal property of affine analytic models.** Every morphism over
`Spec ℂ` from a complex analytic space `A` to `Spec (ℂ[X] ⧸ I)` factors through the affine analytic
model of `I`. The factorisation is unique by `Ideal.hom_ext_of_comp_toSpecQuotient`. -/
theorem exists_hom_comp_toSpecQuotient_eq {A : ComplexAnalyticSpace.{u}}
    (f : A.obj ⟶ Over.mk (Spec.locallyRingedSpaceMap
      (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift))) :
    ∃ l : A ⟶ toComplexAnalyticSpace.{u} I, l.hom ≫ toSpecQuotient I = f := by
  refine exists_hom_comp_eq_of_forall_exists_isOpenImmersion (toSpecQuotient I)
    (fun _ _ _ h ↦ hom_ext_of_comp_toSpecQuotient I h) f fun x ↦ ?_
  obtain ⟨m, U, J, -, c, hc, ⟨z⟩, rfl⟩ :=
    (isComplexAnalyticSpace_iff_exists_isOpenImmersion A.obj).mp A.property x
  obtain ⟨V, hzV, l, hl⟩ := exists_comp_toSpecQuotient_eq_mapOver_comp (c ≫ f) z
  -- The open subspace of the chart on the trace of `V` maps to `A` by an open immersion.
  let r := closedAnalyticSubspace.mapOver.{u} (J := J)
    (contMDiff_subtypeVal (I := 𝓘(ℂ, Fin m → ℂ)) (U := V)) le_rfl
  have hr : LocallyRingedSpace.IsOpenImmersion r.left := by
    have : LocallyRingedSpace.IsOpenImmersion (closedAnalyticSubspace.map (J := J)
        (contMDiff_subtypeVal (I := 𝓘(ℂ, Fin m → ℂ)) (U := V)) le_rfl) :=
      closedAnalyticSubspace.isOpenImmersion_map rfl
    rw [closedAnalyticSubspace.mapOver_left]
    -- The local models are only definitionally the universe lifts of the closed subspaces.
    exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
      (LocallyRingedSpace.uliftMap.{u} (closedAnalyticSubspace.map (J := J) _ le_rfl)))
  have hrc : LocallyRingedSpace.IsOpenImmersion (r ≫ c).left := by
    rw [Over.comp_left]
    infer_instance
  refine ⟨⟨_, A.property.of_isOpenImmersion (r ≫ c)⟩, ObjectProperty.homMk (r ≫ c),
    ObjectProperty.homMk l, hrc, ⟨ULift.up ⟨⟨z.val, hzV⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [closedAnalyticSubspace.zeroLocus_map_precompTop]
    exact z.property
  · -- The point `z` of the open subspace on `V` lies over `z` in the chart. The underlying map of
    -- `r ≫ c` applies that of `r`, then that of `c`. This holds only by definition: the local
    -- models are universe lifts of closed subspaces only up to unfolding, so
    -- `ConcreteCategory.comp_apply` does not match.
    rw [ObjectProperty.homMk_hom, Over.comp_left, LocallyRingedSpace.comp_base]
    refine congrArg c.left.base (?_ : r.left.base _ = ULift.up z)
    rw [closedAnalyticSubspace.mapOver_left]
    exact LocallyRingedSpace.uliftMap_base_apply _ _
  · exact hl.trans (Category.assoc _ _ _).symm

/-- **The universal property of affine analytic models.** Composition with the comparison is a
bijection from the morphisms from a complex analytic space `A` to the affine analytic model of `I`
to the morphisms from `A` to `Spec (ℂ[X] ⧸ I)` in locally ringed spaces over `Spec ℂ`. -/
def toComplexAnalyticSpaceHomEquiv (A : ComplexAnalyticSpace.{u}) :
    (A ⟶ toComplexAnalyticSpace.{u} I) ≃
      (A.obj ⟶ Over.mk (Spec.locallyRingedSpaceMap
        (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift))) :=
  Equiv.ofBijective (fun l ↦ l.hom ≫ toSpecQuotient I)
    ⟨fun _ _ h ↦ hom_ext_of_comp_toSpecQuotient I h, exists_hom_comp_toSpecQuotient_eq I⟩

/-- The bijection of the universal property is composition with the comparison. -/
@[simp]
theorem toComplexAnalyticSpaceHomEquiv_apply {A : ComplexAnalyticSpace.{u}}
    (l : A ⟶ toComplexAnalyticSpace.{u} I) :
    toComplexAnalyticSpaceHomEquiv I A l = l.hom ≫ toSpecQuotient I :=
  (rfl)

/-- The morphism into the affine analytic model attached to `f` lies over `f`. -/
@[reassoc (attr := simp)]
theorem toComplexAnalyticSpaceHomEquiv_symm_hom_comp_toSpecQuotient {A : ComplexAnalyticSpace.{u}}
    (f : A.obj ⟶ Over.mk (Spec.locallyRingedSpaceMap
      (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift))) :
    ((toComplexAnalyticSpaceHomEquiv I A).symm f).hom ≫ toSpecQuotient I = f :=
  (toComplexAnalyticSpaceHomEquiv I A).apply_symm_apply f

/-- The morphism into the affine analytic model attached to the composite of `l` with the comparison
is `l`. -/
@[simp]
theorem toComplexAnalyticSpaceHomEquiv_symm_comp_toSpecQuotient {A : ComplexAnalyticSpace.{u}}
    (l : A ⟶ toComplexAnalyticSpace.{u} I) :
    (toComplexAnalyticSpaceHomEquiv I A).symm (l.hom ≫ toSpecQuotient I) = l :=
  (toComplexAnalyticSpaceHomEquiv I A).symm_apply_apply l

/-- The morphism into the affine analytic model attached to the comparison is the identity. -/
@[simp]
theorem toComplexAnalyticSpaceHomEquiv_symm_toSpecQuotient :
    (toComplexAnalyticSpaceHomEquiv I _).symm (toSpecQuotient.{u} I) = 𝟙 _ :=
  (toComplexAnalyticSpaceHomEquiv I _).symm_apply_eq.mpr (Category.id_comp _).symm

/-- The morphism into the affine analytic model attached to `f` is natural in the source of `f`. -/
theorem toComplexAnalyticSpaceHomEquiv_symm_comp {A B : ComplexAnalyticSpace.{u}} (g : B ⟶ A)
    (f : A.obj ⟶ Over.mk (Spec.locallyRingedSpaceMap
      (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift))) :
    (toComplexAnalyticSpaceHomEquiv I B).symm (g.hom ≫ f) =
      g ≫ (toComplexAnalyticSpaceHomEquiv I A).symm f :=
  (toComplexAnalyticSpaceHomEquiv I B).symm_apply_eq.mpr (by simp)

/-- **The affine analytic model is the analytification of `Spec (ℂ[X] ⧸ I)`.** It represents the
functor sending a complex analytic space `A` to the morphisms from `A` to `Spec (ℂ[X] ⧸ I)` in
locally ringed spaces over `Spec ℂ`. The universal element is the comparison
(`Ideal.toComplexAnalyticSpaceRepresentableBy_homEquiv_id`). -/
def toComplexAnalyticSpaceRepresentableBy :
    (IsComplexAnalyticSpace.{u}.ι.op ⋙ yoneda.obj (Over.mk (Spec.locallyRingedSpaceMap
      (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift)))).RepresentableBy
        (toComplexAnalyticSpace.{u} I) where
  homEquiv {A} := toComplexAnalyticSpaceHomEquiv I A
  homEquiv_comp f g := by
    simp [toComplexAnalyticSpaceHomEquiv_apply]

/-- The representation by the affine analytic model is composition with the comparison. -/
@[simp]
theorem toComplexAnalyticSpaceRepresentableBy_homEquiv (A : ComplexAnalyticSpace.{u}) :
    (toComplexAnalyticSpaceRepresentableBy I).homEquiv (X := A) =
      toComplexAnalyticSpaceHomEquiv I A :=
  (rfl)

/-- The universal element of the representation by the affine analytic model is the comparison with
`Spec (ℂ[X] ⧸ I)`. -/
theorem toComplexAnalyticSpaceRepresentableBy_homEquiv_id :
    (toComplexAnalyticSpaceRepresentableBy I).homEquiv (𝟙 (toComplexAnalyticSpace.{u} I)) =
      toSpecQuotient I :=
  (toComplexAnalyticSpaceHomEquiv_apply I (𝟙 _)).trans (Category.id_comp _)

/-- `Spec (ℂ[X] ⧸ I)` lies in the domain of definition of the partial right adjoint of the inclusion
of complex analytic spaces into locally ringed spaces over `Spec ℂ`, that is, of analytification. -/
theorem rightAdjointObjIsDefined_specQuotient :
    IsComplexAnalyticSpace.{u}.ι.rightAdjointObjIsDefined (Over.mk (Spec.locallyRingedSpaceMap
      (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).ulift))) :=
  (toComplexAnalyticSpaceRepresentableBy I).isRepresentable

end Ideal
