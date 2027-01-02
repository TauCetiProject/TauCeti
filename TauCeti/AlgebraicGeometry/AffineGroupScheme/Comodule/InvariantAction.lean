/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.Quotient.HopfGalois.Torsor
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Iso
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.InvariantAction

/-!
# The action of a comodule algebra over the spectrum of an algebra of coinvariants

Let `G = Spec H` be an affine group over a ring `R`, and let `A` be a comodule algebra of `H`, so
that `G` acts on `Spec A` on the right. The corresponding left action is `g • x = x g⁻¹`. A
homomorphism `f : B → A` of `R`-algebras gives an invariant morphism `Spec A ⟶ Spec B` exactly when
its values are coinvariants. In this case `Spec A` is a scheme over `Spec B` with an action of the
base change `G_B`. The action need not be free. It is simply transitive exactly when the Galois map
`A ⊗[B] A → A ⊗[R] H` is bijective.

## Main definitions

* `TauCeti.ComoduleAlgebra.specModObjOver`: the action of `G_B` on `Spec A` over `Spec B`, described
  on points by `TauCeti.ComoduleAlgebra.specModObjOver_smul_left`.

## Main results

* `AlgHom.specModObj_smul_comp_map_iff`: the morphism of spectra of an algebra homomorphism is
  invariant if and only if the homomorphism has values in the coinvariants.
* `TauCeti.ComoduleAlgebra.isIso_leftSMul_specModObjOver_iff`: the action `specModObjOver` is simply
  transitive if and only if the Galois map is bijective.

## References

* M. Demazure and P. Gabriel, *Groupes algébriques* I, North-Holland, 1970, Chapitre III, §4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra

universe u

noncomputable section

attribute [local instance] algSpecBraided

variable (R H B A : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
  [ComoduleAlgebra R H A] [CommRing B] [Algebra R B]

/-- The isomorphism `G × X ≅ Spec (A ⊗[R] H)`, `(g, x) ↦ (x, g⁻¹)`. -/
private def prodIso :
    (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)) ⊗
      (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) ≅
      (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A) ⊗ op (CommAlgCat.of R H)) :=
  Functor.Monoidal.μIso (algSpec (CommRingCat.of R)) (op (CommAlgCat.of R H))
      (op (CommAlgCat.of R A)) ≪≫
    (algSpec (CommRingCat.of R)).mapIso
      (β_ (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)) ≪≫
        whiskerLeftIso (op (CommAlgCat.of R A)) (asIso ι[op (CommAlgCat.of R H)]))

omit [ComoduleAlgebra R H A] in
/-- Composition with `prodIso` precomposes a morphism in coordinates with `(h, a) ↦ (a, h⁻¹)`. -/
private theorem prodIso_hom_comp_map {Z : (CommAlgCat.{u} R)ᵒᵖ}
    (f : op (CommAlgCat.of R A) ⊗ op (CommAlgCat.of R H) ⟶ Z) :
    (prodIso R H A).hom ≫ (algSpec (CommRingCat.of R)).map f =
      Functor.LaxMonoidal.μ (algSpec (CommRingCat.of R)) _ _ ≫
        (algSpec (CommRingCat.of R)).map (lift (snd _ _) (fst _ _)⁻¹ ≫ f) := by
  have h : (β_ (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A))).hom ≫
      op (CommAlgCat.of R A) ◁ ι[op (CommAlgCat.of R H)] =
        lift (snd _ _) (fst (op (CommAlgCat.of R H)) (op (CommAlgCat.of R A)))⁻¹ := by
    ext1 <;> simp [Hom.inv_def]
  rw [← h]
  simp [prodIso]

attribute [local instance] specModObj

/-- `prodIso` carries the morphism of the coaction to the action. -/
private theorem prodIso_hom_comp_map_coact :
    (prodIso R H A).hom ≫
        (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (coactAlgHom R H A)).op =
      ModObj.smul (M := ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X)
        (X := (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
  (prodIso_hom_comp_map R H A _).trans (specModObj_smul R H A).symm

omit [ComoduleAlgebra R H A] in
/-- `prodIso` carries the projection to `Spec A` to the projection to `Spec A`. -/
private theorem prodIso_hom_comp_map_includeLeft :
    (prodIso R H A).hom ≫ (algSpec (CommRingCat.of R)).map (fst _ _) =
      snd ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R H)))
        ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) := by
  rw [prodIso_hom_comp_map, lift_fst, Functor.Monoidal.μ_snd]

variable {R H B A} in
/-- **Invariant morphisms of affine schemes.** The morphism `Spec A ⟶ Spec B` of a homomorphism
`f : B → A` is invariant under the action of `Spec H` on `Spec A` exactly when `f` has values in the
coinvariants. -/
theorem _root_.AlgHom.specModObj_smul_comp_map_iff (f : B →ₐ[R] A) :
    ModObj.smul (M := ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X)
        (X := (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) ≫
          (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op =
      snd _ _ ≫ (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op ↔
      ∀ b : B, f b ∈ coinvariants R H A := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  have h : (prodIso R H A).hom ≫ (algSpec (CommRingCat.of R)).map
      ((CommAlgCat.ofHom (coactAlgHom R H A)).op ≫ (CommAlgCat.ofHom f).op) =
      (prodIso R H A).hom ≫ (algSpec (CommRingCat.of R)).map
        (fst _ _ ≫ (CommAlgCat.ofHom f).op) ↔ ∀ b : B, f b ∈ coinvariants R H A := by
    rw [cancel_epi, (algSpec (CommRingCat.of R)).map_injective.eq_iff,
      ← Quiver.Hom.unop_inj.eq_iff, CommAlgCat.hom_ext_iff]
    simp only [unop_comp, Quiver.Hom.unop_op, CommAlgCat.hom_comp, CommAlgCat.hom_ofHom,
      CommAlgCat.fst_unop_hom]
    rw [← range_le_coinvariants_iff, ← SetLike.coe_subset_coe, AlgHom.coe_range,
      Set.range_subset_iff]
    simp only [SetLike.mem_coe]
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc,
    prodIso_hom_comp_map_coact, prodIso_hom_comp_map_includeLeft] at h
  -- `h` is the statement for `(algSpec _).obj (op H)`, to which the group `hopfSpec` unfolds
  exact h

variable [Algebra B A] [IsScalarTower R B A]

/-- The morphism `Spec A ⟶ Spec B` over `Spec R`. -/
private abbrev specHom : (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) ⟶
    (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R B)) :=
  (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom R B A)).op

/-- The scheme morphism under `specHom` is the spectrum of `B → A`. -/
private theorem specHom_left : (specHom R B A).left = Spec.algebraMap B A := by
  rw [algSpec_map_left_ofAlgHom, IsScalarTower.coe_toAlgHom]

/-- The action and the projection are the kernel pair of `Spec A ⟶ Spec B` exactly when the Galois
map is bijective. -/
private theorem isPullback_smul_snd_specHom_iff
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    IsPullback
      (ModObj.smul (M := ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X)
        (X := (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)))) (snd _ _)
      (specHom R B A) (specHom R B A) ↔ Function.Bijective (galoisMap B hB) := by
  -- The scheme morphisms are spectra of the coaction, of `a ↦ a ⊗ 1` and of `B → A`.
  have h : IsPullback ((algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (coactAlgHom R H A)).op)
      ((algSpec (CommRingCat.of R)).map (fst (op (CommAlgCat.of R A)) (op (CommAlgCat.of R H))))
      (specHom R B A) (specHom R B A) ↔ Function.Bijective (galoisMap B hB) := by
    have hcoact := algSpec_map_left_ofAlgHom R (coactAlgHom R H A)
    have hfst : ((algSpec (CommRingCat.of R)).map
        (fst (op (CommAlgCat.of R A)) (op (CommAlgCat.of R H)))).left =
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
      rw [show fst (op (CommAlgCat.of R A)) (op (CommAlgCat.of R H)) =
        (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft).op from
          Quiver.Hom.unop_inj (CommAlgCat.hom_ext (CommAlgCat.fst_unop_hom _ _)),
        algSpec_map_left_ofAlgHom]
      -- the ring homomorphism under `includeLeft` is `includeLeftRingHom` by definition
      rfl
    rw [IsPullback.flip_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := h.map (Over.forget _)
      rw [Over.forget_map, Over.forget_map, Over.forget_map, hcoact, hfst, specHom_left] at h'
      exact bijective_galoisMap_of_isKernelPair h'
    · refine .of_map_of_faithful (Over.forget _) ?_
      rw [Over.forget_map, Over.forget_map, Over.forget_map, hcoact, hfst, specHom_left]
      exact isPullback_SpecMap_of_bijective_galoisMap hB h
  have key : IsPullback
      ((prodIso R H A).hom ≫
        (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (coactAlgHom R H A)).op)
      ((prodIso R H A).hom ≫ (algSpec (CommRingCat.of R)).map (fst _ _))
      (specHom R B A) (specHom R B A) ↔ Function.Bijective (galoisMap B hB) :=
    .trans ⟨fun h ↦ by simpa using h.precomp_iso (prodIso R H A).symm,
      fun h ↦ h.precomp_iso (prodIso R H A)⟩ h
  rw [prodIso_hom_comp_map_coact, prodIso_hom_comp_map_includeLeft] at key
  -- `key` is the statement for `(algSpec _).obj (op H)`, to which the group `hopfSpec` unfolds
  exact key

/-- The action of `G_B = Spec H ×_{Spec R} Spec B` on `Spec A` over `Spec B`, for a comodule algebra
`A` of `H` and a homomorphism `B → A` with values in the coinvariants. A point `(g, b)` of `G_B`
acts through `g` by the action `TauCeti.ComoduleAlgebra.specModObj` of `Spec H` on `Spec A`, that
is by `g • x = x g⁻¹` in terms of the right action given by the coaction. -/
@[instance_reducible]
def specModObjOver (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    ModObj (GroupScheme.hopfSpecOver H (Spec.algebraMap R B)).X (Over.mk (Spec.algebraMap B A)) :=
  -- `Over.mk (specHom R B A).left` is `Spec A` over `Spec B` by `specHom_left`, and the structure
  -- morphism of `algSpec.obj B` is `Spec.algebraMap R B` by `algSpec_obj_hom`; both hold by `rfl`.
  Over.modObjMkLeft (specHom R B A) ((AlgHom.specModObj_smul_comp_map_iff _).2 hB)

/-- The action `specModObjOver` of `G_B` on `Spec A` is simply transitive, that is,
`(g, x) ↦ (g • x, x)` is an isomorphism over `Spec B`, exactly when the Galois map
`A ⊗[B] A → A ⊗[R] H` is bijective. -/
theorem isIso_leftSMul_specModObjOver_iff (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    letI := specModObjOver R H B A hB
    IsIso (ModObj.leftSMul (GroupScheme.hopfSpecOver H (Spec.algebraMap R B)).X
      (Over.mk (Spec.algebraMap B A))) ↔ Function.Bijective (galoisMap B hB) :=
  (Over.isIso_leftSMul_modObjMkLeft_iff (specHom R B A) _).trans
    (isPullback_smul_snd_specHom_iff R H B A hB)

/-- For the action `specModObjOver` over `Spec B`, a point `g` of `G_B` sends a point `y` of
`Spec A` to the translate of `y` by the point of `Spec H` over `Spec R` corresponding to `g`, under
the action `specModObj`. -/
@[simp]
theorem specModObjOver_smul_left (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A)
    {T : Over (Spec (.of B))}
    (g : T ⟶ (GroupScheme.hopfSpecOver H (Spec.algebraMap R B)).X)
    (y : T ⟶ Over.mk (Spec.algebraMap B A)) :
    letI := specModObjOver R H B A hB
    (g • y).left = (((Over.mapPullbackAdj (Spec.algebraMap R B)).homEquiv T
      ((hopfSpec (.of R)).obj (op (CommHopfAlgCat.of R H))).X).symm g •
        (Over.homMk y.left (by
          rw [Over.map_obj_hom, ← Over.w y, Category.assoc]
          exact congrArg _ (Spec.algebraMap_comp_algebraMap R B A).symm) :
          (Over.map (Spec.algebraMap R B)).obj T ⟶
            (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)))).left := by
  let := specModObjOver R H B A hB
  have h := Over.modObjMkLeft_smul_left (specHom R B A)
    ((AlgHom.specModObj_smul_comp_map_iff _).2 hB) g y
  refine h.trans (congrArg (fun z : (Over.map (Spec.algebraMap R B)).obj T ⟶
    (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) ↦
      (((Over.mapPullbackAdj (Spec.algebraMap R B)).homEquiv T
        ((hopfSpec (.of R)).obj (op (CommHopfAlgCat.of R H))).X).symm g • z).left)
          (Over.OverMorphism.ext ?_))
  rw [Over.comp_left, Over.mapMkIso_hom_left]
  -- `Over.map` does not change the underlying morphism
  exact Category.comp_id _

end

end TauCeti.ComoduleAlgebra
