/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.Torsor
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
import TauCeti.AlgebraicGeometry.Quotient.HopfGalois.Fppf
import TauCeti.AlgebraicGeometry.Quotient.HopfGalois.Torsor
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.InvariantAction
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.InvariantMorphism

/-!
# Torsors of comodule algebras as torsors of schemes

Let `G = Spec H` be an affine group over a ring `R`, and let `A` be a comodule algebra of `H`, so
that `G` acts on `Spec A` on the right. The corresponding left action is `g • x = x g⁻¹`. Let
`B → A` be a homomorphism of `R`-algebras with values in the coinvariants. Then `Spec A ⟶ Spec B` is
invariant, and `Spec A` is a scheme over `Spec B` with an action of the base change `G_B`.

There are two notions of a torsor in this situation. In coordinates, `A` is a torsor over `B` when
it is faithfully flat over `B` and the Galois map `A ⊗[B] A → A ⊗[R] H` is bijective
(`TauCeti.ComoduleAlgebra.IsTorsor`). In the category of schemes over `Spec B`, the scheme `Spec A`
is a torsor under `G_B` for the fppf topology when the action is simply transitive and `Spec A` has
sections fppf locally (`CategoryTheory.GrothendieckTopology.IsTorsor`). This file shows that the two
notions agree when `G` is flat and of finite presentation.

## Main definitions

* `TauCeti.ComoduleAlgebra.specModObjOver`: the action of `G_B` on `Spec A` over `Spec B`, described
  on points by `TauCeti.ComoduleAlgebra.specModObjOver_smul_left`.

## Main results

* `TauCeti.ComoduleAlgebra.isTorsor_specModObjOver_iff`: `Spec A` is an fppf torsor over `Spec B`
  under `G_B` if and only if `A` is a torsor over `B` in coordinates.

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
  [ComoduleAlgebra R H A] [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]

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

/-- The morphism `Spec A ⟶ Spec B` over `Spec R`. -/
private abbrev specHom : (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) ⟶
    (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R B)) :=
  (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom R B A)).op

/-- `Spec A ⟶ Spec B` is invariant exactly when `B` maps to the coinvariants. -/
private theorem smul_comp_specHom_iff :
    ModObj.smul (M := ((hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H))).X)
        (X := (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) ≫ specHom R B A =
      snd _ _ ≫ specHom R B A ↔ ∀ b : B, algebraMap B A b ∈ coinvariants R H A := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  have h : (prodIso R H A).hom ≫ (algSpec (CommRingCat.of R)).map
      ((CommAlgCat.ofHom (coactAlgHom R H A)).op ≫
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom R B A)).op) =
      (prodIso R H A).hom ≫ (algSpec (CommRingCat.of R)).map
        (fst _ _ ≫ (CommAlgCat.ofHom (IsScalarTower.toAlgHom R B A)).op) ↔
      ∀ b : B, algebraMap B A b ∈ coinvariants R H A := by
    rw [cancel_epi, (algSpec (CommRingCat.of R)).map_injective.eq_iff,
      ← Quiver.Hom.unop_inj.eq_iff, CommAlgCat.hom_ext_iff, AlgHom.ext_iff]
    refine forall_congr' fun b ↦ ?_
    rw [mem_coinvariants]
    simp
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc,
    prodIso_hom_comp_map_coact, prodIso_hom_comp_map_includeLeft] at h
  -- `h` is the statement for `(algSpec _).obj (op H)`, to which the group `hopfSpec` unfolds
  exact h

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
    rw [IsPullback.flip_iff]
    refine ⟨fun h ↦ bijective_galoisMap_of_isKernelPair (h.map (Over.forget _)),
      fun h ↦ ?_⟩
    have h' := isPullback_SpecMap_of_bijective_galoisMap hB h
    exact .of_map (Over.forget _) (Over.OverMorphism.ext h'.w) h'
  rw [← h]
  have h₁ := prodIso_hom_comp_map_coact R H A
  have h₂ := prodIso_hom_comp_map_includeLeft R H A
  have h₃ {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y) : f ≫ 𝟙 Y = 𝟙 X ≫ f := by simp
  exact ⟨fun h ↦ .of_iso h (prodIso R H A) (.refl _) (.refl _) (.refl _)
      ((Category.comp_id _).trans h₁.symm) ((Category.comp_id _).trans h₂.symm) (h₃ _) (h₃ _),
    fun h ↦ .of_iso h (prodIso R H A).symm (.refl _) (.refl _) (.refl _)
      ((Category.comp_id _).trans ((Iso.eq_inv_comp _).2 h₁))
      ((Category.comp_id _).trans ((Iso.eq_inv_comp _).2 h₂)) (h₃ _) (h₃ _)⟩

/-- The action of `G_B = Spec H ×_{Spec R} Spec B` on `Spec A` over `Spec B`, for a comodule algebra
`A` of `H` and a homomorphism `B → A` with values in the coinvariants. A point `(g, b)` of `G_B`
acts through `g` by the action `TauCeti.ComoduleAlgebra.specModObj` of `Spec H` on `Spec A`, that
is by `g • x = x g⁻¹` in terms of the right action given by the coaction. -/
@[instance_reducible]
def specModObjOver (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    ModObj (GroupScheme.hopfSpecOver H (Spec.algebraMap R B)).X (Over.mk (Spec.algebraMap B A)) :=
  Over.modObjMkLeft (specHom R B A) ((smul_comp_specHom_iff R H B A).2 hB)

/-- For the action `specModObjOver` over `Spec B`, a point `g` of `G_B` sends a point `y` of
`Spec A` to the translate of `y` by the point of `Spec H` over `Spec R` corresponding to `g`, under
the action `specModObj`. -/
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
  have h := Over.modObjMkLeft_smul_left (specHom R B A) ((smul_comp_specHom_iff R H B A).2 hB) g y
  refine h.trans (congrArg (fun z : (Over.map (Spec.algebraMap R B)).obj T ⟶
    (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) ↦
      (((Over.mapPullbackAdj (Spec.algebraMap R B)).homEquiv T
        ((hopfSpec (.of R)).obj (op (CommHopfAlgCat.of R H))).X).symm g • z).left)
          (Over.OverMorphism.ext ?_))
  rw [Over.comp_left, Over.mapMkIso_hom_left]
  -- `Over.map` does not change the underlying morphism
  exact Category.comp_id _

/-- **Coordinate torsors are fppf torsors.** Let `G = Spec H` be a flat affine group of finite
presentation over `R`, and `B → A` a homomorphism from an `R`-algebra to the coinvariants of a
comodule algebra of `H`. Then `Spec A` is a torsor over `Spec B` under `G_B` for the fppf topology
if and only if `A` is faithfully flat over `B` and its Galois map is bijective. -/
theorem isTorsor_specModObjOver_iff [Module.Flat R H] [Algebra.FinitePresentation R H]
    (hB : ∀ b : B, algebraMap B A b ∈ coinvariants R H A) :
    letI := specModObjOver R H B A hB
    (Scheme.fppfTopology.over (Spec (.of B))).IsTorsor
      (GroupScheme.hopfSpecOver H (Spec.algebraMap R B)) (Over.mk (Spec.algebraMap B A)) ↔
      IsTorsor R H B A := by
  let := specModObjOver R H B A hB
  have h := Scheme.fppfTopology.isTorsor_modObjMkLeft_iff (specHom R B A)
    ((smul_comp_specHom_iff R H B A).2 hB)
  refine ⟨fun hA ↦ ?_, fun hA ↦ h.2 ⟨(isPullback_smul_snd_specHom_iff R H B A hB).2
    hA.bijective_galoisMap, ?_⟩⟩
  · have : Flat (GroupScheme.hopfSpecOver H (Spec.algebraMap R B)).X.hom :=
      have := (moduleFlat_iff_flat_hopfSpec R (.of R H)).1 ‹_›
      inferInstanceAs (Flat (pullback.snd _ _))
    have := GroupScheme.flat_of_isTorsor Scheme.fppfTopology_le_fpqcTopology hA
    have := GroupScheme.surjective_of_isTorsor Scheme.fppfTopology_le_fpqcTopology hA
    exact ⟨hB, RingHom.faithfullyFlat_algebraMap_iff.1 <|
      (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap B A))).1 ⟨‹_›, ‹_›⟩,
      (isPullback_smul_snd_specHom_iff R H B A hB).1 (h.1 hA).1⟩
  · have := hA.faithfullyFlat
    exact generate_singleton_SpecMap_mem_fppfTopology_of_bijective_galoisMap hB
      hA.bijective_galoisMap

end

end TauCeti.ComoduleAlgebra
