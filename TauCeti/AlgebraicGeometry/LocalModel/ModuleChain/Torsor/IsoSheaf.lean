/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.TensorModule
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.MapAlgHom
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.PresheafGroupoid
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.StructureSheaf
import TauCeti.CategoryTheory.Limits.Types.Sections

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

* `TauCeti.ELDatum.PeriodicSystem.isoGroupoid D R`: the periodic systems over `R` with the
  presheaves `A ↦ Isom(A ⊗ P, A ⊗ Q)`, as a `TauCeti.CategoryTheory.PresheafGroupoid`. This gives
  the sheaves of isomorphisms `PresheafGroupoid.isoSheaf`, the sheaves of groups
  `PresheafGroupoid.autSheaf` and the torsors `PresheafGroupoid.isoTorsor`.
* `TauCeti.ELDatum.PeriodicSystem.isoSectionsEquiv P Q`: the global sections of the presheaf of
  isomorphisms are the isomorphisms `P ≃ Q`.

## Main results

* `TauCeti.ELDatum.PeriodicSystem.Hom.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology` and
  `TauCeti.ELDatum.PeriodicSystem.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology`: compatible
  families of homomorphisms, and of isomorphisms, glue uniquely along an fpqc covering sieve.
* `TauCeti.ELDatum.PeriodicSystem.isSheaf_isoGroupoid`: the isomorphisms form sheaves.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 21.6.4 and
  Corollary 21.6.6.
-/

public section

noncomputable section

open CategoryTheory TauCeti.CategoryTheory Opposite TensorProduct

universe u v w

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

section Groupoid

variable {O K B : Type*} {V : Type v} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]

variable (D R) in
/-- The groupoid of periodic systems over `R` whose isomorphisms from `P` to `Q` are the presheaf
`A ↦ Isom(A ⊗ P, A ⊗ Q)` on the affine site of commutative `R`-algebras. The body is exposed, and
implicitly reducible, so that `simp` and `rw` can apply the lemmas on isomorphisms of periodic
systems to its sections. -/
@[expose, implicit_reducible]
def isoGroupoid :
    PresheafGroupoid.{max u v w} (CommAlgCat.{u} R)ᵒᵖ (PeriodicSystem.{u, w} D R) where
  iso P Q :=
    { obj X := (P.baseChange X.unop.unop).Iso (Q.baseChange X.unop.unop)
      map f := ↾(Iso.mapAlgHom f.unop.unop.hom)
      map_id _ := ConcreteCategory.hom_ext _ _ fun e ↦ by simp
      map_comp f g := ConcreteCategory.hom_ext _ _ fun e ↦ by simp }
  refl P X := Iso.refl (P.baseChange X.unop.unop)
  symm := Iso.symm
  trans := Iso.trans
  refl_trans := Iso.refl_trans
  trans_refl := Iso.trans_refl
  trans_assoc := Iso.trans_assoc
  self_trans_symm := Iso.self_trans_symm
  symm_trans_self := Iso.symm_trans_self
  map_trans f := Iso.mapAlgHom_trans f.unop.unop.hom

variable {P Q T : PeriodicSystem.{u, w} D R} {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ}

/-- The restriction maps of the presheaves of isomorphisms are the extensions of scalars. -/
@[simp]
theorem isoGroupoid_iso_map_apply (f : X ⟶ Y)
    (e : (P.baseChange X.unop.unop).Iso (Q.baseChange X.unop.unop)) :
    ((isoGroupoid D R).iso P Q).map f e = e.mapAlgHom f.unop.unop.hom :=
  (rfl)

@[simp]
theorem isoGroupoid_refl (P : PeriodicSystem.{u, w} D R) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    (isoGroupoid D R).refl P X = Iso.refl (P.baseChange X.unop.unop) :=
  (rfl)

@[simp]
theorem isoGroupoid_symm (e : (P.baseChange X.unop.unop).Iso (Q.baseChange X.unop.unop)) :
    (isoGroupoid D R).symm e = e.symm :=
  (rfl)

@[simp]
theorem isoGroupoid_trans (e : (P.baseChange X.unop.unop).Iso (Q.baseChange X.unop.unop))
    (e' : (Q.baseChange X.unop.unop).Iso (T.baseChange X.unop.unop)) :
    (isoGroupoid D R).trans e e' = e.trans e' :=
  (rfl)

end Groupoid

section Sheaf

variable {O K B : Type*} {V : Type u} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]

/-- **The isomorphisms between two periodic systems form a sheaf** for every topology coarser than
the fpqc topology. -/
theorem isSheaf_isoGroupoid {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}
    (hJ : J ≤ CommAlgCat.fpqcTopology R) :
    (isoGroupoid D R : PresheafGroupoid _ (PeriodicSystem.{u, u} D R)).IsSheaf J :=
  .anti hJ <| (isoGroupoid D R).isSheaf_iff.2 fun P Q _ _ hW a ha ↦ by
    obtain ⟨c, hc, hu⟩ := Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology (P := P) (Q := Q) hW a
      fun _ _ f g hf ↦ ((Presieve.compatible_iff_sieveCompatible a).1 ha f g hf).trans
        (isoGroupoid_iso_map_apply g.op (a f hf))
    exact ⟨c, fun _ f hf ↦ (isoGroupoid_iso_map_apply f.op c).trans (hc f hf),
      fun d hd ↦ hu d fun _ f hf ↦ (isoGroupoid_iso_map_apply f.op d).symm.trans (hd f hf)⟩

/-- For an `R`-algebra `A` whose structure map has the inverse `g`, the isomorphisms `P ≃ Q` are the
isomorphisms `A ⊗ P ≃ A ⊗ Q`. -/
-- Stated for a general `A`: for `A = R` the `O`-algebra structure `CommAlgCat.baseAlgebra` agrees
-- with the given one only propositionally, and elaboration of `Iso.ofPoint` would select the given
-- one.
private def isoEquivOfPoint (P Q : PeriodicSystem.{u, u} D R) {A : CommAlgCat.{u} R}
    (g : A →ₐ[R] R) (hg : (Algebra.ofId R A).comp g = .id R A) :
    P.Iso Q ≃ (P.baseChange A).Iso (Q.baseChange A) where
  toFun e := e.baseChange A
  invFun := .ofPoint g
  left_inv := Iso.ofPoint_baseChange g
  right_inv e := (Iso.baseChange_ofPoint g e).trans (by rw [hg, Iso.mapAlgHom_algHomId])

private theorem mapAlgHom_isoEquivOfPoint {P Q : PeriodicSystem.{u, u} D R}
    {A A' : CommAlgCat.{u} R} (g : A →ₐ[R] R) (hg : (Algebra.ofId R A).comp g = .id R A)
    (f : A →ₐ[R] A') (e : P.Iso Q) :
    (isoEquivOfPoint P Q g hg e).mapAlgHom f = e.baseChange A' :=
  -- `isoEquivOfPoint` maps `e` to `e.baseChange A` by definition
  e.mapAlgHom_baseChange f

/-- **Global sections of the sheaf of isomorphisms.** They are the isomorphisms over `R`: an
isomorphism `e : P ≃ Q` gives the family of its extensions of scalars. -/
def isoSectionsEquiv (P Q : PeriodicSystem.{u, u} D R) :
    P.Iso Q ≃ ((isoGroupoid D R).iso P Q).sections :=
  -- A section is determined by its value over the initial `R`-algebra `R`.
  (isoEquivOfPoint P Q (A := .of R R) (AlgHom.id R R) (AlgHom.ext fun _ ↦ rfl)).trans <|
    (((isoGroupoid D R).iso P Q).sectionsEquivOfIsInitial
      _root_.CommAlgCat.isInitialSelf.op.op).symm

@[simp]
theorem isoSectionsEquiv_apply_val (P Q : PeriodicSystem.{u, u} D R) (e : P.Iso Q)
    (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    (isoSectionsEquiv P Q e).val X = e.baseChange X.unop.unop := by
  -- the value over `A` is the restriction of the value over the initial `R`-algebra
  rw [isoSectionsEquiv, Equiv.trans_apply, Functor.sectionsEquivOfIsInitial_symm_apply_val]
  exact (isoGroupoid_iso_map_apply _ _).trans (mapAlgHom_isoEquivOfPoint (A := .of R R) _ _ _ e)

/-- The isomorphism `P ≃ Q` given by a global section `s` has the values of `s` as its extensions of
scalars. -/
@[simp]
theorem baseChange_isoSectionsEquiv_symm (P Q : PeriodicSystem.{u, u} D R)
    (s : ((isoGroupoid D R).iso P Q).sections) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    ((isoSectionsEquiv P Q).symm s).baseChange X.unop.unop = s.val X := by
  rw [← isoSectionsEquiv_apply_val, Equiv.apply_symm_apply]

end Sheaf

end TauCeti.ELDatum.PeriodicSystem
