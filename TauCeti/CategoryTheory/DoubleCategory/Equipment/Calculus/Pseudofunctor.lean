/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Fiber
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Calculus.Functor

/-!
# The pseudofunctor of restriction in an equipment

Restriction along pairs of tight arrows is contravariantly pseudofunctorial, with values in
categories of loose arrows and globular cells. Its identity and composition comparisons are the
canonical isomorphisms characterized by the cartesian restriction cells. Their coherence follows
from the coherence of pullback in the source–target cleavage, through the equivalence between
its fibers and the loose hom-categories. The bundle uses
`CategoryTheory.LocallyDiscrete.mkCatPseudofunctor`, and the coherence proofs reuse
`CategoryTheory.Functor.Cleavage` rather than unfold the chosen companions and conjoints.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Theorem 4.1 and §5.
-/

public section

universe u v w x

namespace TauCeti.IsEquipment

open CategoryTheory CategoryTheory.Bicategory Opposite PseudoDoubleCategoryStruct LooseArrow

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]
  [IsEquipment D]

/-- Composition of restrictions, as a natural isomorphism of loose hom-categories. -/
noncomputable def restrictFunctorCompIso {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) :
    restrictFunctor (h ≫ f) (k ≫ g) ≅ restrictFunctor f g ⋙ restrictFunctor h k :=
  NatIso.ofComponents (fun n ↦ (restrictCompIso h f n k g).toIso)
    (fun α ↦ by
      dsimp only [Functor.comp_map, restrictFunctor]
      simpa only [GlobularIso.toIso_hom, LooseHom.comp_def, Globular.comp_def] using
        restrictCompIso_naturality h f k g α)

@[simp]
theorem restrictFunctorCompIso_hom_app {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) (n : LooseHom c d) :
    (restrictFunctorCompIso h f k g).hom.app n = (restrictCompIso h f n k g).hom := by
  -- Match the components through the dependent functor-object types.
  erw [restrictFunctorCompIso, NatIso.ofComponents_hom_app _ _ n, GlobularIso.toIso_hom]

@[simp]
theorem restrictFunctorCompIso_inv_app {a' a c b' b d : D}
    (h : a' ⟶ a) (f : a ⟶ c) (k : b' ⟶ b) (g : b ⟶ d) (n : LooseHom c d) :
    (restrictFunctorCompIso h f k g).inv.app n = (restrictCompIso h f n k g).inv := by
  -- Match the components through the dependent functor-object types.
  erw [restrictFunctorCompIso, NatIso.ofComponents_inv_app _ _ n, GlobularIso.toIso_inv]

/-- Composition of restrictions at a specified factorization of the tight frames. -/
noncomputable def restrictFunctorCompIso' {R S T : D × D} (f : R ⟶ S) (g : S ⟶ T)
    (fg : R ⟶ T) (h : f ≫ g = fg) :
    restrictFunctor fg.1 fg.2 ≅ restrictFunctor g.1 g.2 ⋙ restrictFunctor f.1 f.2 := by
  subst fg
  exact restrictFunctorCompIso f.1 g.1 f.2 g.2

@[simp]
theorem restrictFunctorCompIso'_rfl {R S T : D × D} (f : R ⟶ S) (g : S ⟶ T) :
    restrictFunctorCompIso' f g (CategoryTheory.Prod.mkHom (f.1 ≫ g.1) (f.2 ≫ g.2)) rfl =
      restrictFunctorCompIso f.1 g.1 f.2 g.2 :=
  (rfl)

private theorem fiber_map_restrictFunctorCompIso' {R S T : D × D} (f : R ⟶ S) (g : S ⟶ T)
    (fg : R ⟶ T) (h : f ≫ g = fg) (n : LooseHom T.1 T.2) :
    (looseHomToFiber R.1 R.2).map ((restrictFunctorCompIso' f g fg h).hom.app n) =
      (srcTgtCleavage.pullbackComp' f g fg h).hom.app ((looseHomToFiber T.1 T.2).obj n) := by
  subst fg
  rcases R with ⟨a', b'⟩
  rcases S with ⟨a, b⟩
  rcases T with ⟨c, d⟩
  rcases f with ⟨h, k⟩
  rcases g with ⟨f, g⟩
  exact (congrArg Iso.hom (srcTgtCleavage_pullbackComp_app h f n k g)).symm

/-- The identity comparison of the restriction cleavage agrees with the identity
comparison on loose hom-categories. -/
@[simp]
theorem srcTgtCleavage_pullbackId_hom_app (a b : D) (n : LooseHom a b) :
    (srcTgtCleavage.pullbackId (a, b)).hom.app ((looseHomToFiber a b).obj n) =
      (looseHomToFiber a b).map ((restrictFunctorIdIso a b).hom.app n) := by
  apply Functor.Fiber.hom_ext
  rw [Functor.Cleavage.fiberInclusion_map_pullbackId_hom_app,
    restrictFunctorIdIso_hom_app]
  rfl

/-- Associativity of restriction comparisons at arbitrary factorizations. -/
@[reassoc]
theorem restrictFunctorCompIso'_assoc {R S T U : D × D} (f : R ⟶ S) (g : S ⟶ T)
    (h : T ⟶ U) (fg : R ⟶ T) (gh : S ⟶ U) (fgh : R ⟶ U)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : f ≫ gh = fgh)
    (n : LooseHom U.1 U.2) :
    (restrictFunctorCompIso' f gh fgh hfgh).hom.app n ≫
        (restrictFunctor f.1 f.2).map ((restrictFunctorCompIso' g h gh hgh).hom.app n) =
      (restrictFunctorCompIso' fg h fgh (by rw [← hfgh, ← hgh, ← hfg, Category.assoc])).hom.app n ≫
        (restrictFunctorCompIso' f g fg hfg).hom.app (restrict h.1 n h.2) := by
  have : (looseHomToFiber R.1 R.2).Faithful := by
    rw [← fiberEquivLooseHom_inverse]
    infer_instance
  -- Normalize the functor-object endpoints before rewriting dependent fiber morphisms.
  dsimp only [Functor.comp_obj, restrictFunctor]
  apply (looseHomToFiber R.1 R.2).map_injective
  erw [Functor.map_comp, Functor.map_comp, fiber_map_restrictFunctorCompIso',
    fiber_map_restrictFunctorCompIso', fiber_map_restrictFunctorCompIso',
    ← srcTgtCleavage_pullback_map,
    ← looseHomToFiber_map, fiber_map_restrictFunctorCompIso']
  exact srcTgtCleavage.pullbackComp'_hom_app_map_pullbackComp'_hom_app
    f g h fg gh fgh hfg hgh hfgh ((looseHomToFiber U.1 U.2).obj n)

/-- The comparison for restriction followed by an identity restriction satisfies the unit law. -/
@[reassoc]
theorem restrictFunctorCompIso'_comp_id {R S : D × D} (f : R ⟶ S)
    (n : LooseHom S.1 S.2) :
    (restrictFunctorCompIso' f (𝟙 S) f (Category.comp_id f)).hom.app n ≫
        (restrictFunctor f.1 f.2).map ((restrictFunctorIdIso S.1 S.2).hom.app n) = 𝟙 _ := by
  have : (looseHomToFiber R.1 R.2).Faithful := by
    rw [← fiberEquivLooseHom_inverse]
    infer_instance
  -- Normalize the functor-object endpoints before rewriting dependent fiber morphisms.
  dsimp only [Functor.comp_obj, restrictFunctor]
  apply (looseHomToFiber R.1 R.2).map_injective
  erw [Functor.map_comp, Functor.map_id, fiber_map_restrictFunctorCompIso',
    ← srcTgtCleavage_pullback_map, ← looseHomToFiber_map,
    ← srcTgtCleavage_pullbackId_hom_app]
  exact srcTgtCleavage.pullbackComp'_hom_app_map_pullbackId_hom_app
    f (Category.comp_id f) ((looseHomToFiber S.1 S.2).obj n)

/-- The comparison for identity restriction followed by restriction satisfies the unit law. -/
@[reassoc]
theorem restrictFunctorCompIso'_id_comp {R S : D × D} (f : R ⟶ S)
    (n : LooseHom S.1 S.2) :
    (restrictFunctorCompIso' (𝟙 R) f f (Category.id_comp f)).hom.app n ≫
        (restrictFunctorIdIso R.1 R.2).hom.app (restrict f.1 n f.2) = 𝟙 _ := by
  have : (looseHomToFiber R.1 R.2).Faithful := by
    rw [← fiberEquivLooseHom_inverse]
    infer_instance
  -- Normalize the functor-object endpoints before rewriting dependent fiber morphisms.
  dsimp only [Functor.comp_obj, restrictFunctor]
  apply (looseHomToFiber R.1 R.2).map_injective
  erw [Functor.map_comp, Functor.map_id, fiber_map_restrictFunctorCompIso',
    ← srcTgtCleavage_pullbackId_hom_app]
  exact srcTgtCleavage.pullbackComp'_hom_app_pullbackId_hom_app
    f (Category.id_comp f) ((looseHomToFiber S.1 S.2).obj n)

/-- The category-valued contravariant pseudofunctor of restriction along tight frames.
Its comparisons are `restrictFunctorIdIso` and `restrictFunctorCompIso`. -/
-- Expose the prescribed loose hom-categories and restriction functors so the component
-- formulas retain their concrete globular-cell types.
@[expose]
noncomputable def restrictPseudofunctor : LocallyDiscrete (D × D)ᵒᵖ ⥤ᵖ Cat.{x, w} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun S ↦ Cat.of (LooseHom S.unop.1 S.unop.2))
    (fun f ↦ restrictFunctor f.unop.1 f.unop.2)
    (fun S ↦ restrictFunctorIdIso S.unop.1 S.unop.2)
    (fun f g fg h ↦ restrictFunctorCompIso' g.unop f.unop fg.unop (by rw [← h]; rfl))
    -- Elaborate coherence against the constructor's precise dependent types, so its
    -- characteristic lemmas can infer the proof arguments by proof irrelevance.
    (fun f g h fg gh fgh hfg hgh hfgh n ↦ by
      exact restrictFunctorCompIso'_assoc h.unop g.unop f.unop gh.unop fg.unop fgh.unop
        (by rw [← hgh]; rfl) (by rw [← hfg]; rfl) (by rw [← hfgh]; rfl) n)
    (fun f n ↦ by exact restrictFunctorCompIso'_comp_id f.unop n)
    (fun f n ↦ by exact restrictFunctorCompIso'_id_comp f.unop n)

/-- The value of the restriction pseudofunctor at a pair is its loose hom-category. -/
@[simp]
theorem restrictPseudofunctor_obj (S : LocallyDiscrete (D × D)ᵒᵖ) :
    restrictPseudofunctor.obj S = Cat.of (LooseHom S.as.unop.1 S.as.unop.2) :=
  LocallyDiscrete.mkCatPseudofunctor_obj ..

/-- The action on a pair of tight frames is the restriction functor. -/
@[simp]
theorem restrictPseudofunctor_map_toFunctor {S T : LocallyDiscrete (D × D)ᵒᵖ}
    (f : S ⟶ T) :
    (restrictPseudofunctor.map f).toFunctor = restrictFunctor f.as.unop.1 f.as.unop.2 :=
  LocallyDiscrete.mkCatPseudofunctor_map_toFunctor ..

/-- The forward identity comparison is the chosen restriction cell over identity frames. -/
@[simp]
theorem restrictPseudofunctor_mapId_hom_app (S : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom S.as.unop.1 S.as.unop.2) :
    (restrictPseudofunctor.mapId S).hom.toNatTrans.app n =
      restrictCell (𝟙 S.as.unop.1) n (𝟙 S.as.unop.2) := by
  exact (LocallyDiscrete.mkCatPseudofunctor_mapId_hom_toNatTrans_app ..).trans
    (restrictFunctorIdIso_hom_app _ _ n)

/-- The inverse identity comparison is the inverse of the usual restriction unit comparison. -/
@[simp]
theorem restrictPseudofunctor_mapId_inv_app (S : LocallyDiscrete (D × D)ᵒᵖ)
    (n : LooseHom S.as.unop.1 S.as.unop.2) :
    (restrictPseudofunctor.mapId S).inv.toNatTrans.app n =
      (restrictFunctorIdIso S.as.unop.1 S.as.unop.2).inv.app n :=
  LocallyDiscrete.mkCatPseudofunctor_mapId_inv_toNatTrans_app ..

/-- The forward composition comparison is the canonical comparison of iterated restrictions. -/
@[simp]
theorem restrictPseudofunctor_mapComp_hom_app {R S T : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (n : LooseHom R.as.unop.1 R.as.unop.2) :
    (restrictPseudofunctor.mapComp f g).hom.toNatTrans.app n =
      (restrictCompIso g.as.unop.1 f.as.unop.1 n g.as.unop.2 f.as.unop.2).hom := by
  exact (LocallyDiscrete.mkCatPseudofunctor_mapComp_hom_toNatTrans_app ..).trans
    (restrictFunctorCompIso_hom_app _ _ _ _ n)

/-- The inverse composition comparison reverses the canonical iterated-restriction comparison. -/
@[simp]
theorem restrictPseudofunctor_mapComp_inv_app {R S T : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (n : LooseHom R.as.unop.1 R.as.unop.2) :
    (restrictPseudofunctor.mapComp f g).inv.toNatTrans.app n =
      (restrictCompIso g.as.unop.1 f.as.unop.1 n g.as.unop.2 f.as.unop.2).inv := by
  exact (LocallyDiscrete.mkCatPseudofunctor_mapComp_inv_toNatTrans_app ..).trans
    (restrictFunctorCompIso_inv_app _ _ _ _ n)

/-- The flexible forward comparison uses the specified factorization of the tight frames. -/
@[simp]
theorem restrictPseudofunctor_mapComp'_hom_app {R S T : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (n : LooseHom R.as.unop.1 R.as.unop.2) :
    (restrictPseudofunctor.mapComp' f g fg h).hom.toNatTrans.app n =
      (restrictFunctorCompIso' g.as.unop f.as.unop fg.as.unop (by rw [← h]; rfl)).hom.app n := by
  subst fg
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact LocallyDiscrete.mkCatPseudofunctor_mapComp_hom_toNatTrans_app ..

/-- The flexible inverse comparison uses the specified factorization of the tight frames. -/
@[simp]
theorem restrictPseudofunctor_mapComp'_inv_app {R S T : LocallyDiscrete (D × D)ᵒᵖ}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (n : LooseHom R.as.unop.1 R.as.unop.2) :
    (restrictPseudofunctor.mapComp' f g fg h).inv.toNatTrans.app n =
      (restrictFunctorCompIso' g.as.unop f.as.unop fg.as.unop (by rw [← h]; rfl)).inv.app n := by
  subst fg
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact LocallyDiscrete.mkCatPseudofunctor_mapComp_inv_toNatTrans_app ..

/-- Under the canonical fiber equivalence, restriction is pullback in the source–target
cleavage, as an equality of functors. -/
theorem restrictFunctor_comp_looseHomToFiber {a b c d : D} (f : a ⟶ c) (g : b ⟶ d) :
    restrictFunctor f g ⋙ looseHomToFiber a b =
      looseHomToFiber c d ⋙ srcTgtCleavage.pullback (CategoryTheory.Prod.mkHom f g) := by
  refine Functor.hext (fun (n : LooseHom c d) ↦ (srcTgtCleavage_obj f g n).symm) ?_
  intro n n' α
  exact heq_of_eq (srcTgtCleavage_pullback_map f g α).symm

end TauCeti.IsEquipment
