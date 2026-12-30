/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import TauCeti.Algebra.Category.CommAlgCat.TensorModule
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.MapAlgHom
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.StructureSheaf

/-!
# The sheaf of isomorphisms between two periodic systems of modules

Let `P` and `Q` be periodic systems of modules over an `O`-algebra `R`, for an EL datum
`(B, V, O_B, 𝓛)`. The isomorphisms `A ⊗ P ≃ A ⊗ Q`, for commutative `R`-algebras `A`, form a
presheaf on the affine site of `R`. This file shows that it is a sheaf for the fpqc topology, and
hence for every coarser topology `J`, and that its global sections are the isomorphisms `P ≃ Q`.
For `P = Q` it is a sheaf of groups.

The sheaf condition is descent of vectors and of homomorphisms. The vectors of `A ⊗ Q_Λ` glue
because `A ↦ A ⊗ Q_Λ` is an fpqc sheaf
(`TauCeti.CommAlgCat.existsUnique_rTensor_unop_eq_of_mem_fpqcTopology`). A homomorphism out of
`A ⊗ P` is determined by the images of the vectors `1 ⊗ m`. These images glue, and the equations
which make the glued map a homomorphism hold because they hold locally.

An algebra `A` over the `O`-algebra `R` is regarded as an algebra over `O` through
`CommAlgCat.baseAlgebra`, which files using these sheaves activate as a local instance.

## Main definitions

* `TauCeti.ELDatum.PeriodicSystem.isoPresheaf P Q`: the presheaf `A ↦ Isom(A ⊗ P, A ⊗ Q)`.
* `TauCeti.ELDatum.PeriodicSystem.isoSheaf P Q hJ`: the same as a sheaf for a topology `J` coarser
  than the fpqc topology.
* `TauCeti.ELDatum.PeriodicSystem.autSheaf P hJ`: the sheaf of groups `A ↦ Aut(A ⊗ P)`.
* `TauCeti.ELDatum.PeriodicSystem.isoPresheafSectionsEquiv P Q`: the global sections of
  `isoPresheaf P Q` are the isomorphisms `P ≃ Q`.

## Main results

* `TauCeti.ELDatum.PeriodicSystem.Hom.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology` and
  `TauCeti.ELDatum.PeriodicSystem.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology`: compatible
  families of homomorphisms, and of isomorphisms, glue uniquely along an fpqc covering sieve.
* `TauCeti.ELDatum.PeriodicSystem.isSheaf_isoPresheaf` and
  `TauCeti.ELDatum.PeriodicSystem.isSheaf_autPresheaf`: the isomorphisms form a sheaf, and the
  automorphisms form a sheaf of groups.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 21.6.4 and
  Corollary 21.6.6.
-/

public section

noncomputable section

open CategoryTheory Opposite TensorProduct

universe u w w'

namespace TauCeti.ELDatum.PeriodicSystem

attribute [local instance 10] CommAlgCat.baseAlgebra
attribute [local instance] CommAlgCat.baseScalarTower

section Descent

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]

variable {X : (CommAlgCat.{u} R)ᵒᵖ} {W : Sieve X} (hW : W ∈ CommAlgCat.fpqcTopology R X)
include hW

/-- **Compatible families of vectors of a periodic system glue** along an fpqc covering sieve. -/
theorem existsUnique_baseChangeMap_eq_of_mem_fpqcTopology {Q : PeriodicSystem.{u, u} D R}
    {Λ : D.Lattice}
    (a : ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X), W f → (Q.baseChange Y.unop).obj Λ)
    (ha : ∀ ⦃Y Z : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X) (g : Z ⟶ Y) (hf : W f),
      a (g ≫ f) (W.downward_closed hf g) = Q.baseChangeMap g.unop.hom Λ (a f hf)) :
    ∃! c : (Q.baseChange X.unop).obj Λ, ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X) (hf : W f),
      Q.baseChangeMap f.unop.hom Λ c = a f hf := by
  -- The modules are tensor products by definition (`baseChange_obj`).
  obtain ⟨c, hc, hu⟩ := CommAlgCat.existsUnique_rTensor_unop_eq_of_mem_fpqcTopology hW a
    fun Y Z f g hf ↦ (ha f g hf).trans (Q.baseChangeMap_apply g.unop.hom Λ (a f hf))
  exact ⟨c, fun Y f hf ↦ (Q.baseChangeMap_apply f.unop.hom Λ c).trans (hc f hf),
    fun d hd ↦ hu d fun Y f hf ↦ (Q.baseChangeMap_apply f.unop.hom Λ d).symm.trans (hd f hf)⟩

/-- Two vectors of a periodic system which agree along an fpqc covering sieve are equal. -/
theorem baseChange_ext_of_mem_fpqcTopology {Q : PeriodicSystem.{u, u} D R} {Λ : D.Lattice}
    {x y : (Q.baseChange X.unop).obj Λ}
    (h : ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X), W f →
      Q.baseChangeMap f.unop.hom Λ x = Q.baseChangeMap f.unop.hom Λ y) : x = y :=
  (existsUnique_baseChangeMap_eq_of_mem_fpqcTopology hW
    (fun _ f _ ↦ Q.baseChangeMap f.unop.hom Λ y) fun _ _ f g _ ↦
      (Q.baseChangeMap_baseChangeMap f.unop.hom g.unop.hom Λ y).symm).unique h fun _ _ _ ↦ rfl

/-- **Homomorphisms of periodic systems glue** along an fpqc covering sieve. -/
theorem Hom.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology {P : PeriodicSystem.{u, w} D R}
    {Q : PeriodicSystem.{u, u} D R}
    (a : ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X), W f →
      (P.baseChange Y.unop).Hom (Q.baseChange Y.unop))
    (ha : ∀ ⦃Y Z : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X) (g : Z ⟶ Y) (hf : W f),
      a (g ≫ f) (W.downward_closed hf g) = (a f hf).mapAlgHom g.unop.hom) :
    ∃! c : (P.baseChange X.unop).Hom (Q.baseChange X.unop),
      ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X) (hf : W f), c.mapAlgHom f.unop.hom = a f hf := by
  -- Glue the images of the vectors `1 ⊗ m`. The map `m ↦ c m` is linear and commutes with the
  -- structure maps because this holds along the sieve.
  have key (Λ : D.Lattice) (m : P.obj Λ) := (existsUnique_baseChangeMap_eq_of_mem_fpqcTopology hW
    (fun Y f hf ↦ (a f hf).hom Λ (P.toBaseChange Y.unop Λ m)) fun Y Z f g hf ↦ by
      rw [ha f g hf, mapAlgHom_hom_toBaseChange]).exists
  choose c hc using key
  let c' : (P.baseChange X.unop).Hom (Q.baseChange X.unop) := .liftBaseChange
    (fun Λ ↦
      { toFun := c Λ
        map_add' m m' := baseChange_ext_of_mem_fpqcTopology hW fun Y f hf ↦ by
          simp [hc _ _ f hf]
        map_smul' r m := baseChange_ext_of_mem_fpqcTopology hW fun Y f hf ↦ by
          simp [hc _ _ f hf] })
    (fun Λ b m ↦ baseChange_ext_of_mem_fpqcTopology hW fun Y f hf ↦ by
      simp [hc _ _ f hf])
    (fun b Λ Λ' h m ↦ baseChange_ext_of_mem_fpqcTopology hW fun Y f hf ↦ by
      simp [hc _ _ f hf])
  have hc' (Λ : D.Lattice) (m : P.obj Λ) : c'.hom Λ (P.toBaseChange X.unop Λ m) = c Λ m :=
    Hom.liftBaseChange_hom_toBaseChange ..
  refine ⟨c', fun Y f hf ↦ baseChange_hom_ext fun Λ m ↦ ?_, fun d hd ↦ baseChange_hom_ext fun Λ m ↦
    baseChange_ext_of_mem_fpqcTopology hW fun Y f hf ↦ ?_⟩
  · simp [hc', hc Λ m f hf]
  · simp [hc', hc Λ m f hf, ← hd f hf]

/-- **Isomorphisms of periodic systems glue** along an fpqc covering sieve. -/
theorem Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology {P Q : PeriodicSystem.{u, u} D R}
    (a : ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X), W f →
      (P.baseChange Y.unop).Iso (Q.baseChange Y.unop))
    (ha : ∀ ⦃Y Z : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X) (g : Z ⟶ Y) (hf : W f),
      a (g ≫ f) (W.downward_closed hf g) = (a f hf).mapAlgHom g.unop.hom) :
    ∃! c : (P.baseChange X.unop).Iso (Q.baseChange X.unop),
      ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X) (hf : W f), c.mapAlgHom f.unop.hom = a f hf := by
  -- Glue the homomorphisms and their inverses. The composites are identities along the sieve.
  have hext {P Q : PeriodicSystem.{u, u} D R}
      {c d : (P.baseChange X.unop).Hom (Q.baseChange X.unop)}
      (h : ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X), W f →
        c.mapAlgHom f.unop.hom = d.mapAlgHom f.unop.hom) : c = d :=
    (Hom.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology hW (fun _ f _ ↦ d.mapAlgHom f.unop.hom)
      fun _ _ f g _ ↦ (d.mapAlgHom_mapAlgHom f.unop.hom g.unop.hom).symm).unique h fun _ _ _ ↦ rfl
  obtain ⟨c, hc, -⟩ := Hom.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology hW
    (fun Y f hf ↦ (a f hf).toHom) fun Y Z f g hf ↦ by rw [ha f g hf, toHom_mapAlgHom]
  obtain ⟨d, hd, -⟩ := Hom.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology hW
    (fun Y f hf ↦ (a f hf).symm.toHom) fun Y Z f g hf ↦ by
      rw [ha f g hf, ← mapAlgHom_symm, toHom_mapAlgHom]
  refine ⟨.ofHom c d (hext fun Y f hf ↦ ?_) (hext fun Y f hf ↦ ?_),
    fun Y f hf ↦ toHom_injective ?_, fun e he ↦ toHom_injective (hext fun Y f hf ↦ ?_)⟩
  · simp [hc f hf, hd f hf]
  · simp [hc f hf, hd f hf]
  · simp [hc f hf]
  · simp [hc f hf, ← he f hf]

end Descent

section Sheaf

variable {O K B : Type*} {V : Type u} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]

variable {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}

-- The bodies are exposed so that sections of the sheaves below are isomorphisms of systems. They
-- are implicitly reducible so that `simp` and `rw` can apply the lemmas on isomorphisms to them.
/-- The presheaf `A ↦ Isom(A ⊗ P, A ⊗ Q)` of isomorphisms between two periodic systems over `R`,
on the affine site of commutative `R`-algebras. -/
@[expose, implicit_reducible]
def isoPresheaf (P Q : PeriodicSystem.{u, u} D R) : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u where
  obj X := (P.baseChange X.unop.unop).Iso (Q.baseChange X.unop.unop)
  map f := ↾(Iso.mapAlgHom f.unop.unop.hom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun e ↦ by simp
  map_comp f g := ConcreteCategory.hom_ext _ _ fun e ↦ by simp

/-- The restriction maps of `isoPresheaf P Q` are the extensions of scalars of isomorphisms. -/
@[simp]
theorem isoPresheaf_map_apply (P Q : PeriodicSystem.{u, u} D R) {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ}
    (f : X ⟶ Y) (e : (P.baseChange X.unop.unop).Iso (Q.baseChange X.unop.unop)) :
    (isoPresheaf P Q).map f e = e.mapAlgHom f.unop.unop.hom :=
  (rfl)

/-- **The isomorphisms between two periodic systems form a sheaf** for every topology coarser than
the fpqc topology. -/
theorem isSheaf_isoPresheaf (P Q : PeriodicSystem.{u, u} D R)
    (hJ : J ≤ CommAlgCat.fpqcTopology R) : Presieve.IsSheaf J (isoPresheaf P Q) :=
  Presieve.isSheaf_of_le _ hJ fun _ _ hW a ha ↦ by
    obtain ⟨c, hc, hu⟩ := Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology hW a
      fun _ _ f g hf ↦ ((Presieve.compatible_iff_sieveCompatible a).mp ha f g hf).trans
        (isoPresheaf_map_apply P Q g.op (a f hf))
    exact ⟨c, fun _ f hf ↦ (isoPresheaf_map_apply P Q f.op c).trans (hc f hf),
      fun d hd ↦ hu d fun _ f hf ↦ (isoPresheaf_map_apply P Q f.op d).symm.trans (hd f hf)⟩

-- The equations for the underlying presheaves are not simp lemmas, here and for `autSheaf`: `simp`
-- would apply them inside the types of sections, and then the lemmas on the action of the
-- automorphisms do not apply.
/-- The sheaf `A ↦ Isom(A ⊗ P, A ⊗ Q)` of isomorphisms between two periodic systems over `R`, for a
topology `J` coarser than the fpqc topology. -/
@[expose, implicit_reducible, simps -isSimp]
def isoSheaf (P Q : PeriodicSystem.{u, u} D R) (hJ : J ≤ CommAlgCat.fpqcTopology R) :
    Sheaf J (Type u) :=
  ⟨isoPresheaf P Q, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_isoPresheaf P Q hJ)⟩

/-- The restriction maps of `isoSheaf P Q hJ` are the extensions of scalars of isomorphisms. -/
@[simp]
theorem isoSheaf_obj_map_apply (P Q : PeriodicSystem.{u, u} D R)
    (hJ : J ≤ CommAlgCat.fpqcTopology R) {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ} (f : X ⟶ Y)
    (e : (P.baseChange X.unop.unop).Iso (Q.baseChange X.unop.unop)) :
    (isoSheaf P Q hJ).obj.map f e = e.mapAlgHom f.unop.unop.hom :=
  -- the underlying presheaf is `isoPresheaf P Q` by definition (`isoSheaf_obj`)
  isoPresheaf_map_apply P Q f e

/-- The presheaf of groups `A ↦ Aut(A ⊗ P)` of automorphisms of a periodic system over `R`. -/
@[expose, implicit_reducible]
def autPresheaf (P : PeriodicSystem.{u, u} D R) : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ GrpCat.{u} where
  obj X := .of ((P.baseChange X.unop.unop).Iso (P.baseChange X.unop.unop))
  map f := GrpCat.ofHom (Iso.mapAlgHomMonoidHom P f.unop.unop.hom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun e ↦ by simp
  map_comp f g := ConcreteCategory.hom_ext _ _ fun e ↦ by simp

/-- The restriction maps of `autPresheaf P` are the extensions of scalars of automorphisms. -/
@[simp]
theorem autPresheaf_map_apply (P : PeriodicSystem.{u, u} D R) {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ}
    (f : X ⟶ Y) (e : (P.baseChange X.unop.unop).Iso (P.baseChange X.unop.unop)) :
    (autPresheaf P).map f e = e.mapAlgHom f.unop.unop.hom :=
  -- the restriction map is `Iso.mapAlgHomMonoidHom` by definition of `autPresheaf`
  Iso.mapAlgHomMonoidHom_apply _ e

/-- **The automorphisms of a periodic system form a sheaf of groups** for every topology coarser
than the fpqc topology. -/
theorem isSheaf_autPresheaf (P : PeriodicSystem.{u, u} D R) (hJ : J ≤ CommAlgCat.fpqcTopology R) :
    Presheaf.IsSheaf J (autPresheaf P) := by
  -- The underlying presheaf of sets is `isoPresheaf P P`, with the same restriction maps.
  let i : autPresheaf P ⋙ forget GrpCat.{u} ≅ isoPresheaf P P :=
    NatIso.ofComponents (fun X ↦ CategoryTheory.Iso.refl ((isoPresheaf P P).obj X)) fun f ↦
      ConcreteCategory.hom_ext _ _ (autPresheaf_map_apply P f)
  exact Presheaf.isSheaf_of_isSheaf_comp J _ (forget GrpCat.{u}) <|
    (Presheaf.isSheaf_of_iso_iff i).2 (isoSheaf P P hJ).property

/-- The value of a section of the presheaf of isomorphisms over an `R`-algebra `A` at an `R`-point
`g : A → R`. -/
-- Stated for a general `A`: for `A = R` the `O`-algebra structure `CommAlgCat.baseAlgebra` agrees
-- with the given one only propositionally, and elaboration of `Iso.ofPoint` would select the given
-- one.
private def ofSection {P Q : PeriodicSystem.{u, u} D R} {A : CommAlgCat.{u} R} (g : A →ₐ[R] R)
    (e : (isoPresheaf P Q).obj (op (op A))) : P.Iso Q :=
  .ofPoint g e

private theorem ofSection_baseChange {P Q : PeriodicSystem.{u, u} D R} {A : CommAlgCat.{u} R}
    (g : A →ₐ[R] R) (e : P.Iso Q) : ofSection g (e.baseChange A) = e :=
  e.ofPoint_baseChange g

private theorem baseChange_ofSection {P Q : PeriodicSystem.{u, u} D R} {A A' : CommAlgCat.{u} R}
    (g : A →ₐ[R] R) (e : (isoPresheaf P Q).obj (op (op A))) :
    (ofSection g e).baseChange A' = Iso.mapAlgHom ((Algebra.ofId R A').comp g) e :=
  Iso.baseChange_ofPoint g e

/-- **Global sections of the sheaf of isomorphisms.** They are the isomorphisms over `R`: an
isomorphism `e : P ≃ Q` gives the family of its extensions of scalars. -/
def isoPresheafSectionsEquiv (P Q : PeriodicSystem.{u, u} D R) :
    P.Iso Q ≃ (isoPresheaf P Q).sections where
  toFun e := ⟨fun X ↦ e.baseChange X.unop.unop, fun f ↦ by
    rw [isoPresheaf_map_apply, Iso.mapAlgHom_baseChange]⟩
  -- A section is determined by its value over the initial `R`-algebra `R`.
  invFun s := ofSection (A := .of R R) (AlgHom.id R R) (s.val (op (op (.of R R))))
  left_inv e := ofSection_baseChange (A := .of R R) (AlgHom.id R R) e
  right_inv s := Subtype.ext <| funext fun X ↦
    let f := (CommAlgCat.ofHom (Algebra.ofId R X.unop.unop)).op.op
    (baseChange_ofSection (A := .of R R) _ _).trans <|
      (isoPresheaf_map_apply P Q f _).symm.trans (s.property f)

@[simp]
theorem isoPresheafSectionsEquiv_apply_val (P Q : PeriodicSystem.{u, u} D R) (e : P.Iso Q)
    (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    (isoPresheafSectionsEquiv P Q e).val X = e.baseChange X.unop.unop :=
  (rfl)

/-- The isomorphism `P ≃ Q` given by a global section `s` has the values of `s` as its extensions of
scalars. -/
@[simp]
theorem baseChange_isoPresheafSectionsEquiv_symm (P Q : PeriodicSystem.{u, u} D R)
    (s : (isoPresheaf P Q).sections) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    ((isoPresheafSectionsEquiv P Q).symm s).baseChange X.unop.unop = s.val X := by
  rw [← isoPresheafSectionsEquiv_apply_val, Equiv.apply_symm_apply]

/-- The sheaf of groups `A ↦ Aut(A ⊗ P)` of automorphisms of a periodic system over `R`, for a
topology `J` coarser than the fpqc topology. -/
@[expose, implicit_reducible, simps -isSimp]
def autSheaf (P : PeriodicSystem.{u, u} D R) (hJ : J ≤ CommAlgCat.fpqcTopology R) :
    Sheaf J GrpCat.{u} :=
  ⟨autPresheaf P, isSheaf_autPresheaf P hJ⟩

/-- The restriction maps of `autSheaf P hJ` are the extensions of scalars of automorphisms. -/
@[simp]
theorem autSheaf_obj_map_apply (P : PeriodicSystem.{u, u} D R) (hJ : J ≤ CommAlgCat.fpqcTopology R)
    {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ} (f : X ⟶ Y)
    (e : (P.baseChange X.unop.unop).Iso (P.baseChange X.unop.unop)) :
    (autSheaf P hJ).obj.map f e = e.mapAlgHom f.unop.unop.hom :=
  -- the underlying presheaf is `autPresheaf P` by definition (`autSheaf_obj`)
  autPresheaf_map_apply P f e

end Sheaf

end TauCeti.ELDatum.PeriodicSystem
