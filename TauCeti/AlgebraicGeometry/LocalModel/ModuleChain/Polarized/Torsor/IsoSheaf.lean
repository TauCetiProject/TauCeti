/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.MapAlgHom
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Torsor.IsoSheaf
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.StructureSheaf
import TauCeti.CategoryTheory.Limits.Types.Sections

/-!
# The sheaf of isomorphisms between two polarized chains of modules

Let `M` and `N` be polarized chains of modules over an `O`-algebra `R`, for a PEL datum. The
isomorphisms `A ⊗ M ≃ A ⊗ N` of polarized chains, for commutative `R`-algebras `A`, are functorial
in `A` through `TauCeti.PELDatum.PolarizedModuleChain.Iso.mapAlgHom`. This file shows that they glue
uniquely along fpqc covering sieves. So the presheaf `A ↦ Isom(A ⊗ M, A ⊗ N)` on the affine site of
`R` is a sheaf for the fpqc topology, and hence for every coarser topology. Its global sections are
the isomorphisms `M ≃ N`.

The isomorphisms of the chains glue by
`TauCeti.ELDatum.PeriodicSystem.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology`, and the
isomorphisms `A ⊗ L ≃ A ⊗ L'` of the lines, the similitude factors, glue by
`TauCeti.CommAlgCat.existsUnique_linearEquiv_mapValue_eq_of_mem_fpqcTopology`. The glued
isomorphisms carry one polarization to the other because they do so locally and the modules
`A ⊗ L'` form an fpqc sheaf.

An algebra `A` over the `O`-algebra `R` is regarded as an algebra over `O` through
`CommAlgCat.baseAlgebra`, which this file activates as a local instance.

## Main definitions

* `TauCeti.PELDatum.PolarizedModuleChain.isoGroupoid D R`: the polarized chains over `R` with the
  presheaves `A ↦ Isom(A ⊗ M, A ⊗ N)`, as a `TauCeti.CategoryTheory.PresheafGroupoid`.
* `TauCeti.PELDatum.PolarizedModuleChain.isoSectionsEquiv M N`: the global sections of the presheaf
  of isomorphisms are the isomorphisms `M ≃ N`.

## Main results

* `TauCeti.PELDatum.Polarization.baseChange_pairing_equiv_of_mem_fpqcTopology`: an isomorphism which
  carries one polarization to the other along an fpqc covering sieve does so globally.
* `TauCeti.PELDatum.PolarizedModuleChain.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology`:
  compatible families of isomorphisms of polarized chains glue uniquely along an fpqc covering
  sieve.
* `TauCeti.PELDatum.PolarizedModuleChain.isSheaf_isoGroupoid`: the isomorphisms form sheaves.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 21.6.4 and
  Corollary 21.6.6.
-/

public section

noncomputable section

open CategoryTheory TauCeti.CategoryTheory Opposite TensorProduct

universe u v w w' x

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
    {L : Type*} {L' : Type u} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    (ψ : D.Polarization P L) (φ : D.Polarization Q L')
    {e : (P.baseChange X.unop).Iso (Q.baseChange X.unop)}
    {c : X.unop ⊗[R] L ≃ₗ[X.unop] X.unop ⊗[R] L'}
    (h : ∀ ⦃Y : (CommAlgCat.{u} R)ᵒᵖ⦄ (f : Y ⟶ X), W f → ∀ Λ m n,
      (φ.baseChange Y.unop).pairing Λ ((e.mapAlgHom f.unop.hom).equiv Λ m)
          ((e.mapAlgHom f.unop.hom).equiv (D.dual Λ) n) =
        c.mapValue f.unop.hom ((ψ.baseChange Y.unop).pairing Λ m n))
    (Λ : D.Lattice) (m : (P.baseChange X.unop).obj Λ) (n : (P.baseChange X.unop).obj (D.dual Λ)) :
    (φ.baseChange X.unop).pairing Λ (e.equiv Λ m) (e.equiv (D.dual Λ) n) =
      c ((ψ.baseChange X.unop).pairing Λ m n) :=
  CommAlgCat.rTensor_unop_ext_of_mem_fpqcTopology hW fun Y f hf ↦ by
    -- move `f ⊗ id` inside the pairing and the isomorphisms, and apply the hypothesis on `Y`
    rw [← baseChange_pairing_baseChangeMap, ← Iso.mapAlgHom_equiv_baseChangeMap,
      ← Iso.mapAlgHom_equiv_baseChangeMap, h f hf]
    simp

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
  -- tensor products by definition (`baseChange_line`), and the polarization of an extended chain
  -- is the extension of scalars of the polarization by definition (`baseChange_polarization`):
  -- both `(a f hf).pairing_equiv` and the glued isomorphism `⟨e, l, hpairing⟩` use this.
  obtain ⟨e, he, hue⟩ := PeriodicSystem.Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology hW
    (fun Y f hf ↦ (a f hf).toIso) fun Y Z f g hf ↦
      (congrArg Iso.toIso (ha f g hf)).trans (Iso.toIso_mapAlgHom _ _)
  obtain ⟨l, hl, hul⟩ := CommAlgCat.existsUnique_linearEquiv_mapValue_eq_of_mem_fpqcTopology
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

section Groupoid

variable {O K B : Type*} {V : Type v} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B]
  [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
  [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V}
  [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule] {R : Type u} [CommRing R] [Algebra O R]

variable (D R) in
/-- The groupoid of polarized chains of modules over `R` whose isomorphisms from `M` to `N` are the
presheaf `A ↦ Isom(A ⊗ M, A ⊗ N)` on the affine site of commutative `R`-algebras. The body is
exposed, and implicitly reducible, so that `simp` and `rw` can apply the lemmas on isomorphisms of
polarized chains to its sections. -/
@[expose, implicit_reducible]
def isoGroupoid :
    PresheafGroupoid.{max u v w x} (CommAlgCat.{u} R)ᵒᵖ (PolarizedModuleChain.{u, w, x} D R) where
  iso M N :=
    { obj X := (M.baseChange X.unop.unop).Iso (N.baseChange X.unop.unop)
      map f := ↾(Iso.mapAlgHom f.unop.unop.hom)
      map_id _ := ConcreteCategory.hom_ext _ _ fun e ↦ by simp
      map_comp f g := ConcreteCategory.hom_ext _ _ fun e ↦ by simp }
  refl M X := Iso.refl (M.baseChange X.unop.unop)
  symm := Iso.symm
  trans := Iso.trans
  refl_trans := Iso.refl_trans
  trans_refl := Iso.trans_refl
  trans_assoc := Iso.trans_assoc
  self_trans_symm := Iso.self_trans_symm
  symm_trans_self := Iso.symm_trans_self
  map_trans f := Iso.mapAlgHom_trans f.unop.unop.hom

variable {M N T : PolarizedModuleChain.{u, w, x} D R} {X Y : (CommAlgCat.{u} R)ᵒᵖᵒᵖ}

/-- The restriction maps of the presheaves of isomorphisms are the extensions of scalars. -/
@[simp]
theorem isoGroupoid_iso_map_apply (f : X ⟶ Y)
    (e : (M.baseChange X.unop.unop).Iso (N.baseChange X.unop.unop)) :
    ((isoGroupoid D R).iso M N).map f e = e.mapAlgHom f.unop.unop.hom :=
  (rfl)

@[simp]
theorem isoGroupoid_refl (M : PolarizedModuleChain.{u, w, x} D R) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    (isoGroupoid D R).refl M X = Iso.refl (M.baseChange X.unop.unop) :=
  (rfl)

@[simp]
theorem isoGroupoid_symm (e : (M.baseChange X.unop.unop).Iso (N.baseChange X.unop.unop)) :
    (isoGroupoid D R).symm e = e.symm :=
  (rfl)

@[simp]
theorem isoGroupoid_trans (e : (M.baseChange X.unop.unop).Iso (N.baseChange X.unop.unop))
    (e' : (N.baseChange X.unop.unop).Iso (T.baseChange X.unop.unop)) :
    (isoGroupoid D R).trans e e' = e.trans e' :=
  (rfl)

end Groupoid

section Sheaf

variable {O K B : Type*} {V : Type u} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B]
  [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
  [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V}
  [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule] {R : Type u} [CommRing R] [Algebra O R]

/-- **The isomorphisms between two polarized chains form a sheaf** for every topology coarser than
the fpqc topology. -/
theorem isSheaf_isoGroupoid {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}
    (hJ : J ≤ CommAlgCat.fpqcTopology R) :
    (isoGroupoid D R : PresheafGroupoid _ (PolarizedModuleChain.{u, u, u} D R)).IsSheaf J :=
  .anti hJ <| (isoGroupoid D R).isSheaf_iff.2 fun M N _ _ hW a ha ↦ by
    obtain ⟨c, hc, hu⟩ := Iso.existsUnique_mapAlgHom_eq_of_mem_fpqcTopology (M := M) (N := N) hW a
      fun _ _ f g hf ↦ ((Presieve.compatible_iff_sieveCompatible a).1 ha f g hf).trans
        (isoGroupoid_iso_map_apply g.op (a f hf))
    exact ⟨c, fun _ f hf ↦ (isoGroupoid_iso_map_apply f.op c).trans (hc f hf),
      fun d hd ↦ hu d fun _ f hf ↦ (isoGroupoid_iso_map_apply f.op d).symm.trans (hd f hf)⟩

/-- For an `R`-algebra `A` whose structure map has the inverse `g`, the isomorphisms `M ≃ N` are the
isomorphisms `A ⊗ M ≃ A ⊗ N`. -/
-- Stated for a general `A`: for `A = R` the `O`-algebra structure `CommAlgCat.baseAlgebra` agrees
-- with the given one only propositionally, and elaboration of `Iso.ofPoint` would select the given
-- one.
private def isoEquivOfPoint (M N : PolarizedModuleChain.{u, u, u} D R) {A : CommAlgCat.{u} R}
    (g : A →ₐ[R] R) (hg : (Algebra.ofId R A).comp g = .id R A) :
    M.Iso N ≃ (M.baseChange A).Iso (N.baseChange A) where
  toFun e := e.baseChange A
  invFun := .ofPoint g
  left_inv := Iso.ofPoint_baseChange g
  right_inv e := (Iso.baseChange_ofPoint g e).trans (by rw [hg, Iso.mapAlgHom_algHomId])

private theorem mapAlgHom_isoEquivOfPoint {M N : PolarizedModuleChain.{u, u, u} D R}
    {A A' : CommAlgCat.{u} R} (g : A →ₐ[R] R) (hg : (Algebra.ofId R A).comp g = .id R A)
    (f : A →ₐ[R] A') (e : M.Iso N) :
    (isoEquivOfPoint M N g hg e).mapAlgHom f = e.baseChange A' :=
  -- `isoEquivOfPoint` maps `e` to `e.baseChange A` by definition
  e.mapAlgHom_baseChange f

/-- **Global sections of the sheaf of isomorphisms.** They are the isomorphisms over `R`: an
isomorphism `e : M ≃ N` gives the family of its extensions of scalars. -/
def isoSectionsEquiv (M N : PolarizedModuleChain.{u, u, u} D R) :
    M.Iso N ≃ ((isoGroupoid D R).iso M N).sections :=
  -- A section is determined by its value over the initial `R`-algebra `R`.
  (isoEquivOfPoint M N (A := .of R R) (AlgHom.id R R) (AlgHom.ext fun _ ↦ rfl)).trans <|
    (((isoGroupoid D R).iso M N).sectionsEquivOfIsInitial
      _root_.CommAlgCat.isInitialSelf.op.op).symm

@[simp]
theorem isoSectionsEquiv_apply_val (M N : PolarizedModuleChain.{u, u, u} D R) (e : M.Iso N)
    (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    (isoSectionsEquiv M N e).val X = e.baseChange X.unop.unop := by
  -- the value over `A` is the restriction of the value over the initial `R`-algebra
  rw [isoSectionsEquiv, Equiv.trans_apply, Functor.sectionsEquivOfIsInitial_symm_apply_val]
  exact (isoGroupoid_iso_map_apply _ _).trans (mapAlgHom_isoEquivOfPoint (A := .of R R) _ _ _ e)

/-- The isomorphism `M ≃ N` given by a global section `s` has the values of `s` as its extensions of
scalars. -/
@[simp]
theorem baseChange_isoSectionsEquiv_symm (M N : PolarizedModuleChain.{u, u, u} D R)
    (s : ((isoGroupoid D R).iso M N).sections) (X : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    ((isoSectionsEquiv M N).symm s).baseChange X.unop.unop = s.val X := by
  rw [← isoSectionsEquiv_apply_val, Equiv.apply_symm_apply]

end Sheaf

end PolarizedModuleChain

end TauCeti.PELDatum
