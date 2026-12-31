/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.MapAlgHom
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Torsor.IsoSheaf
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.StructureSheaf

/-!
# The sheaf of isomorphisms between two polarized chains of modules

Let `M` and `N` be polarized chains of modules over an `O`-algebra `R`, for a PEL datum. The
isomorphisms `A ⊗ M ≃ A ⊗ N` of polarized chains, for commutative `R`-algebras `A`, form a presheaf
on the affine site of `R`. This file shows that it is a sheaf for the fpqc topology, and hence for
every coarser topology `J`, and that its global sections are the isomorphisms `M ≃ N`. For `M = N`
it is a sheaf of groups.

The isomorphisms of the chains glue by
`TauCeti.ELDatum.PeriodicSystem.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology`, and the
isomorphisms `A ⊗ L ≃ A ⊗ L'` of the lines, the similitude factors, glue by
`TauCeti.CommAlgCat.existsUnique_linearEquiv_baseChangeAlgHom_eq_of_mem_fpqcTopology`. The glued
isomorphisms carry one polarization to the other because they do so locally and the modules
`A ⊗ L'` form an fpqc sheaf.

An algebra `A` over the `O`-algebra `R` is regarded as an algebra over `O` through
`CommAlgCat.baseAlgebra`, which files using these sheaves activate as a local instance.

## Main definitions

* `TauCeti.PELDatum.PolarizedModuleChain.isoPresheaf M N`: the presheaf `A ↦ Isom(A ⊗ M, A ⊗ N)`.
* `TauCeti.PELDatum.PolarizedModuleChain.isoSheaf M N hJ`: the same as a sheaf for a topology `J`
  coarser than the fpqc topology.
* `TauCeti.PELDatum.PolarizedModuleChain.autSheaf M hJ`: the sheaf of groups `A ↦ Aut(A ⊗ M)`.
* `TauCeti.PELDatum.PolarizedModuleChain.isoPresheafSectionsEquiv M N`: the global sections of
  `isoPresheaf M N` are the isomorphisms `M ≃ N`.

## Main results

* `TauCeti.PELDatum.Polarization.baseChange_pairing_equiv_of_mem_fpqcTopology`: an isomorphism which
  carries one polarization to the other along an fpqc covering sieve does so globally.
* `TauCeti.PELDatum.PolarizedModuleChain.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology`:
  compatible families of isomorphisms of polarized chains glue uniquely along an fpqc covering
  sieve.
* `TauCeti.PELDatum.PolarizedModuleChain.isSheaf_isoPresheaf` and
  `TauCeti.PELDatum.PolarizedModuleChain.isSheaf_autPresheaf`: the isomorphisms form a sheaf, and
  the automorphisms form a sheaf of groups.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 21.6.4 and
  Corollary 21.6.6.
-/

public section

noncomputable section

open CategoryTheory Opposite TensorProduct

universe u w w' x x'

namespace TauCeti.PELDatum

open ELDatum ELDatum.PeriodicSystem

attribute [local instance 10] CommAlgCat.baseAlgebra
attribute [local instance] CommAlgCat.baseScalarTower

section Descent

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]

variable {X : (CommAlgCat.{u} R)ᵒᵖ} {W : Sieve X} (hW : W ∈ CommAlgCat.fpqcTopology R X)
include hW

/-- **An isomorphism which preserves polarizations locally preserves them.** Let `e` be an
isomorphism `A ⊗ P ≃ A ⊗ Q` of periodic systems and `u : A ⊗ L ≃ A ⊗ L'`. If along every map of an
fpqc covering sieve of `A` the extensions of scalars of `e` and `u` carry the extension of scalars
of `ψ` to that of `φ`, then `e` and `u` carry the extension of scalars of `ψ` to that of `φ`. -/
theorem Polarization.baseChange_pairing_equiv_of_mem_fpqcTopology
    {P : PeriodicSystem.{u, w} D.toELDatum R} {Q : PeriodicSystem.{u, w'} D.toELDatum R}
    [∀ Λ, Module.Finite R (P.obj Λ)] [∀ Λ, Module.Projective R (P.obj Λ)]
    [∀ Λ, Module.Finite R (Q.obj Λ)] [∀ Λ, Module.Projective R (Q.obj Λ)]
    {L L' : Type u} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    (ψ : D.Polarization P L) (φ : D.Polarization Q L')
    {e : (P.baseChange X.unop).Iso (Q.baseChange X.unop)}
    {c : X.unop ⊗[R] L ≃ₗ[X.unop] X.unop ⊗[R] L'}
    (h : ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X), W f → ∀ Λ m n,
      (φ.baseChange Y.unop).pairing Λ ((e.mapAlgHom f.unop.hom).equiv Λ m)
          ((e.mapAlgHom f.unop.hom).equiv (D.dual Λ) n) =
        c.baseChangeAlgHom f.unop.hom ((ψ.baseChange Y.unop).pairing Λ m n))
    (Λ : D.Lattice) (m : (P.baseChange X.unop).obj Λ) (n : (P.baseChange X.unop).obj (D.dual Λ)) :
    (φ.baseChange X.unop).pairing Λ (e.equiv Λ m) (e.equiv (D.dual Λ) n) =
      c ((ψ.baseChange X.unop).pairing Λ m n) :=
  CommAlgCat.rTensor_unop_ext_of_mem_fpqcTopology hW fun Y f hf ↦ by
    have hc := LinearMap.baseChangeAlgHom_rTensor f.unop.hom c.toLinearMap
      ((ψ.baseChange X.unop).pairing Λ m n)
    rw [← baseChange_pairing_baseChangeMap, ← Iso.mapAlgHom_equiv_baseChangeMap,
      ← Iso.mapAlgHom_equiv_baseChangeMap, h f hf, baseChange_pairing_baseChangeMap,
      LinearEquiv.baseChangeAlgHom_apply, hc, LinearEquiv.coe_toLinearMap]

/-- **Isomorphisms of polarized chains glue** along an fpqc covering sieve. -/
theorem PolarizedModuleChain.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology
    [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule]
    {M N : PolarizedModuleChain.{u, u, u} D R}
    (a : ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X), W f →
      (M.baseChange Y.unop).Iso (N.baseChange Y.unop))
    (ha : ∀ ⦃Y Z : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X) (g : Z ⟶ Y) (hf : W f),
      a (g ≫ f) (W.downward_closed hf g) = (a f hf).mapAlgHom g.unop.hom) :
    ∃! c : (M.baseChange X.unop).Iso (N.baseChange X.unop),
      ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X) (hf : W f), c.mapAlgHom f.unop.hom = a f hf := by
  -- Glue the isomorphisms of the chains and of the lines. The lines of the extended chains are
  -- tensor products by definition.
  obtain ⟨e, he, hue⟩ := PeriodicSystem.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology hW
    (fun Y f hf ↦ (a f hf).toIso) fun Y Z f g hf ↦
      (congrArg Iso.toIso (ha f g hf)).trans (Iso.toIso_mapAlgHom _ _)
  obtain ⟨l, hl, hul⟩ := CommAlgCat.existsUnique_linearEquiv_baseChangeAlgHom_eq_of_mem_fpqcTopology
    hW (M := M.line) (N := N.line) (fun Y f hf ↦ (a f hf).lineEquiv)
      fun Y Z f g hf ↦ (congrArg Iso.lineEquiv (ha f g hf)).trans (Iso.lineEquiv_mapAlgHom _ _)
  -- The glued isomorphisms carry one polarization to the other because the restrictions do.
  have hpairing := M.polarization.baseChange_pairing_equiv_of_mem_fpqcTopology hW N.polarization
    (e := e) (c := l) fun Y f hf ↦ by
      rw [he f hf, hl f hf]
      exact (a f hf).pairing_equiv
  refine ⟨⟨e, l, hpairing⟩, fun Y f hf ↦ Iso.ext_toIso ((Iso.toIso_mapAlgHom _ _).trans (he f hf))
    ((Iso.lineEquiv_mapAlgHom _ _).trans (hl f hf)), fun d hd ↦ ?_⟩
  exact Iso.ext_toIso
    (hue d.toIso fun Y f hf ↦ (Iso.toIso_mapAlgHom _ _).symm.trans (congrArg Iso.toIso (hd f hf)))
    (hul d.lineEquiv fun Y f hf ↦
      (Iso.lineEquiv_mapAlgHom _ _).symm.trans (congrArg Iso.lineEquiv (hd f hf)))

end Descent

namespace PolarizedModuleChain

variable {O K B : Type*} {V : Type u} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B]
  [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
  [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V}
  [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule]
  {R : Type u} [CommRing R] [Algebra O R] {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}

-- The bodies are exposed so that sections of the sheaves below are isomorphisms of polarized
-- chains. They are implicitly reducible so that `simp` and `rw` can apply the lemmas on
-- isomorphisms to them.
/-- The presheaf `A ↦ Isom(A ⊗ M, A ⊗ N)` of isomorphisms between two polarized chains over `R`, on
the affine site of commutative `R`-algebras. -/
@[expose, implicit_reducible]
def isoPresheaf (M N : PolarizedModuleChain.{u, u, u} D R) : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u where
  obj X := (M.baseChange X.unop.unop).Iso (N.baseChange X.unop.unop)
  map f := ↾(Iso.mapAlgHom f.unop.unop.hom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun e ↦ by simp
  map_comp f g := ConcreteCategory.hom_ext _ _ fun e ↦ by simp

/-- The restriction maps of `isoPresheaf M N` are the extensions of scalars of isomorphisms. -/
@[simp]
theorem isoPresheaf_map_apply (M N : PolarizedModuleChain.{u, u, u} D R)
    {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ} (f : X ⟶ Y)
    (e : (M.baseChange X.unop.unop).Iso (N.baseChange X.unop.unop)) :
    (isoPresheaf M N).map f e = e.mapAlgHom f.unop.unop.hom :=
  (rfl)

/-- **The isomorphisms between two polarized chains form a sheaf** for every topology coarser than
the fpqc topology. -/
theorem isSheaf_isoPresheaf (M N : PolarizedModuleChain.{u, u, u} D R)
    (hJ : J ≤ CommAlgCat.fpqcTopology R) : Presieve.IsSheaf J (isoPresheaf M N) :=
  Presieve.isSheaf_of_le _ hJ fun _ _ hW a ha ↦ by
    obtain ⟨c, hc, hu⟩ := Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology hW a
      fun _ _ f g hf ↦ ((Presieve.compatible_iff_sieveCompatible a).mp ha f g hf).trans
        (isoPresheaf_map_apply M N g.op (a f hf))
    exact ⟨c, fun _ f hf ↦ (isoPresheaf_map_apply M N f.op c).trans (hc f hf),
      fun d hd ↦ hu d fun _ f hf ↦ (isoPresheaf_map_apply M N f.op d).symm.trans (hd f hf)⟩

-- The equations for the underlying presheaves are not simp lemmas, here and for `autSheaf`: `simp`
-- would apply them inside the types of sections, and then the lemmas on the action of the
-- automorphisms do not apply.
/-- The sheaf `A ↦ Isom(A ⊗ M, A ⊗ N)` of isomorphisms between two polarized chains over `R`, for a
topology `J` coarser than the fpqc topology. -/
@[expose, implicit_reducible, simps -isSimp]
def isoSheaf (M N : PolarizedModuleChain.{u, u, u} D R) (hJ : J ≤ CommAlgCat.fpqcTopology R) :
    Sheaf J (Type u) :=
  ⟨isoPresheaf M N, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_isoPresheaf M N hJ)⟩

/-- The restriction maps of `isoSheaf M N hJ` are the extensions of scalars of isomorphisms. -/
@[simp]
theorem isoSheaf_obj_map_apply (M N : PolarizedModuleChain.{u, u, u} D R)
    (hJ : J ≤ CommAlgCat.fpqcTopology R) {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ} (f : X ⟶ Y)
    (e : (M.baseChange X.unop.unop).Iso (N.baseChange X.unop.unop)) :
    (isoSheaf M N hJ).obj.map f e = e.mapAlgHom f.unop.unop.hom :=
  -- the underlying presheaf is `isoPresheaf M N` by definition (`isoSheaf_obj`)
  isoPresheaf_map_apply M N f e

/-- The presheaf of groups `A ↦ Aut(A ⊗ M)` of automorphisms of a polarized chain over `R`. -/
@[expose, implicit_reducible]
def autPresheaf (M : PolarizedModuleChain.{u, u, u} D R) : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ GrpCat.{u} where
  obj X := .of ((M.baseChange X.unop.unop).Iso (M.baseChange X.unop.unop))
  map f := GrpCat.ofHom (Iso.mapAlgHomMonoidHom M f.unop.unop.hom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun e ↦ by simp
  map_comp f g := ConcreteCategory.hom_ext _ _ fun e ↦ by simp

/-- The restriction maps of `autPresheaf M` are the extensions of scalars of automorphisms. -/
@[simp]
theorem autPresheaf_map_apply (M : PolarizedModuleChain.{u, u, u} D R)
    {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ} (f : X ⟶ Y)
    (e : (M.baseChange X.unop.unop).Iso (M.baseChange X.unop.unop)) :
    (autPresheaf M).map f e = e.mapAlgHom f.unop.unop.hom :=
  -- the restriction map is `Iso.mapAlgHomMonoidHom` by definition of `autPresheaf`
  Iso.mapAlgHomMonoidHom_apply _ e

/-- **The automorphisms of a polarized chain form a sheaf of groups** for every topology coarser
than the fpqc topology. -/
theorem isSheaf_autPresheaf (M : PolarizedModuleChain.{u, u, u} D R)
    (hJ : J ≤ CommAlgCat.fpqcTopology R) : Presheaf.IsSheaf J (autPresheaf M) := by
  -- The underlying presheaf of sets is `isoPresheaf M M`, with the same restriction maps.
  let i : autPresheaf M ⋙ forget GrpCat.{u} ≅ isoPresheaf M M :=
    NatIso.ofComponents (fun X ↦ CategoryTheory.Iso.refl ((isoPresheaf M M).obj X)) fun f ↦
      ConcreteCategory.hom_ext _ _ (autPresheaf_map_apply M f)
  exact Presheaf.isSheaf_of_isSheaf_comp J _ (forget GrpCat.{u}) <|
    (Presheaf.isSheaf_of_iso_iff i).2 (isoSheaf M M hJ).property

/-- The value of a section of the presheaf of isomorphisms over an `R`-algebra `A` at an `R`-point
`g : A → R`. -/
-- Stated for a general `A`: for `A = R` the `O`-algebra structure `CommAlgCat.baseAlgebra` agrees
-- with the given one only propositionally, and elaboration of `Iso.ofPoint` would select the given
-- one.
private def ofSection {M N : PolarizedModuleChain.{u, u, u} D R} {A : CommAlgCat.{u} R}
    (g : A →ₐ[R] R) (e : (isoPresheaf M N).obj (op (op A))) : M.Iso N :=
  .ofPoint g e

private theorem ofSection_baseChange {M N : PolarizedModuleChain.{u, u, u} D R}
    {A : CommAlgCat.{u} R} (g : A →ₐ[R] R) (e : M.Iso N) : ofSection g (e.baseChange A) = e :=
  e.ofPoint_baseChange g

private theorem baseChange_ofSection {M N : PolarizedModuleChain.{u, u, u} D R}
    {A A' : CommAlgCat.{u} R} (g : A →ₐ[R] R) (e : (isoPresheaf M N).obj (op (op A))) :
    (ofSection g e).baseChange A' = Iso.mapAlgHom ((Algebra.ofId R A').comp g) e :=
  Iso.baseChange_ofPoint g e

/-- **Global sections of the sheaf of isomorphisms.** They are the isomorphisms over `R`: an
isomorphism `e : M ≃ N` gives the family of its extensions of scalars. -/
def isoPresheafSectionsEquiv (M N : PolarizedModuleChain.{u, u, u} D R) :
    M.Iso N ≃ (isoPresheaf M N).sections where
  toFun e := ⟨fun X ↦ e.baseChange X.unop.unop, fun f ↦ by
    rw [isoPresheaf_map_apply, Iso.mapAlgHom_baseChange]⟩
  -- A section is determined by its value over the initial `R`-algebra `R`.
  invFun s := ofSection (A := .of R R) (AlgHom.id R R) (s.val (op (op (.of R R))))
  left_inv e := ofSection_baseChange (A := .of R R) (AlgHom.id R R) e
  right_inv s := Subtype.ext <| funext fun X ↦
    let f := (CommAlgCat.ofHom (Algebra.ofId R X.unop.unop)).op.op
    (baseChange_ofSection (A := .of R R) _ _).trans <|
      (isoPresheaf_map_apply M N f _).symm.trans (s.property f)

@[simp]
theorem isoPresheafSectionsEquiv_apply_val (M N : PolarizedModuleChain.{u, u, u} D R)
    (e : M.Iso N) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    (isoPresheafSectionsEquiv M N e).val X = e.baseChange X.unop.unop :=
  (rfl)

/-- The isomorphism `M ≃ N` given by a global section `s` has the values of `s` as its extensions of
scalars. -/
@[simp]
theorem baseChange_isoPresheafSectionsEquiv_symm (M N : PolarizedModuleChain.{u, u, u} D R)
    (s : (isoPresheaf M N).sections) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    ((isoPresheafSectionsEquiv M N).symm s).baseChange X.unop.unop = s.val X := by
  rw [← isoPresheafSectionsEquiv_apply_val, Equiv.apply_symm_apply]

/-- The sheaf of groups `A ↦ Aut(A ⊗ M)` of automorphisms of a polarized chain over `R`, for a
topology `J` coarser than the fpqc topology. -/
@[expose, implicit_reducible, simps -isSimp]
def autSheaf (M : PolarizedModuleChain.{u, u, u} D R) (hJ : J ≤ CommAlgCat.fpqcTopology R) :
    Sheaf J GrpCat.{u} :=
  ⟨autPresheaf M, isSheaf_autPresheaf M hJ⟩

/-- The restriction maps of `autSheaf M hJ` are the extensions of scalars of automorphisms. -/
@[simp]
theorem autSheaf_obj_map_apply (M : PolarizedModuleChain.{u, u, u} D R)
    (hJ : J ≤ CommAlgCat.fpqcTopology R) {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ} (f : X ⟶ Y)
    (e : (M.baseChange X.unop.unop).Iso (M.baseChange X.unop.unop)) :
    (autSheaf M hJ).obj.map f e = e.mapAlgHom f.unop.unop.hom :=
  -- the underlying presheaf is `autPresheaf M` by definition (`autSheaf_obj`)
  autPresheaf_map_apply M f e

end PolarizedModuleChain

end TauCeti.PELDatum
