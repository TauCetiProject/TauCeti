/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Module.AuslanderReiten.Defect.Basic
public import TauCeti.Algebra.Module.AuslanderReiten.TensorCokernel
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Exact.Stable.Injective

/-!
# Defect functors of module maps and their descent to stable categories

Let `R` be a commutative ring and `A` an `R`-algebra. The covariant defect of a map `f` of
`A`-modules is a functor from `A`-modules to `R`-modules, and so is the `Q`-valued dual of the
contravariant defect of a map `g`. The covariant defect of a monomorphism vanishes on injective
modules, so it descends to modules modulo injectives. The dual contravariant defect of an
epimorphism vanishes on projective modules, so it descends to modules modulo projectives.
A commutative square between two monomorphisms, respectively two epimorphisms, induces a natural
transformation between the stable defect functors.

## Main definitions

* `ModuleCat.covariantDefectFunctor` and `ModuleCat.dualContravariantDefectFunctor`: the defect
  functors of a map of modules.
* `ModuleCat.stableCovariantDefect`: the covariant defect of a monomorphism on modules modulo
  injectives.
* `ModuleCat.stableDualContravariantDefect`: the dual contravariant defect of an epimorphism on
  modules modulo projectives.
* `ModuleCat.stableCovariantDefectNatTrans` and `ModuleCat.stableDualContravariantDefectNatTrans`:
  the transformations induced by a commutative square.

## References

* H. Krause, *A short proof for Auslander's defect formula*, Linear Algebra Appl. **365** (2003),
  267–270.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits LinearMap TauCeti

open scoped ModuleCat.Algebra

universe t u v w

namespace ModuleCat

variable (R : Type v) [CommRing R] {A : Type u} [Ring A] [Algebra R A]

section Covariant

variable {L M : ModuleCat.{t} A} (f : L ⟶ M)

/-- The covariant defect functor of `f` sends a module `Y` to the cokernel of
`Hom(f, Y)` and acts on morphisms by postcomposition. -/
@[expose]
def covariantDefectFunctor : ModuleCat.{t} A ⥤ ModuleCat.{t} R where
  obj Y := of R (covariantDefect R f.hom Y)
  map g := ofHom (homCokernelMap R f.hom g.hom)
  map_id _ := by simp
  map_comp g h := by simp [homCokernelMap_comp]

/-- The object of the covariant defect functor is the cokernel of precomposition with `f`. -/
@[simp]
theorem covariantDefectFunctor_obj (Y : ModuleCat.{t} A) :
    (covariantDefectFunctor R f).obj Y = of R (covariantDefect R f.hom Y) :=
  (rfl)

/-- The covariant defect functor acts by postcomposition on cokernels. -/
@[simp]
theorem covariantDefectFunctor_map {Y Y' : ModuleCat.{t} A} (a : Y ⟶ Y') :
    (covariantDefectFunctor R f).map a =
      eqToHom (covariantDefectFunctor_obj R f Y) ≫ ofHom (homCokernelMap R f.hom a.hom) ≫
        eqToHom (covariantDefectFunctor_obj R f Y').symm :=
  (rfl)

/-- On a quotient class, the covariant defect functor postcomposes its representative. -/
@[simp↓]
theorem covariantDefectFunctor_map_mk {Y Y' : ModuleCat.{t} A} (a : Y ⟶ Y')
    (x : L →ₗ[A] Y) :
    (eqToHom (covariantDefectFunctor_obj R f Y).symm ≫ (covariantDefectFunctor R f).map a ≫
      eqToHom (covariantDefectFunctor_obj R f Y')).hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (a.hom ∘ₗ x) := by
  exact homCokernelMap_mk f.hom a.hom x

instance : (covariantDefectFunctor R f).Additive where
  map_add := by
    intro X Y g h
    unfold covariantDefectFunctor
    apply ModuleCat.hom_ext
    simp only [hom_add, hom_ofHom]
    ext x
    simp [LinearMap.add_comp, Submodule.Quotient.mk_add]

variable [Mono f]

/-- The covariant defect of a monomorphism vanishes on injective modules. -/
theorem isZero_covariantDefectFunctor_obj (I : ModuleCat.{t} A) [Injective I] :
    IsZero ((covariantDefectFunctor R f).obj I) := by
  have h : Function.Surjective (f.hom.lcomp R I) := fun x ↦
    ⟨(Injective.factorThru (ofHom x) f).hom, congrArg Hom.hom
      (Injective.comp_factorThru (ofHom x) f)⟩
  have : Subsingleton (covariantDefect R f.hom I) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr h)
  exact ModuleCat.isZero_of_subsingleton (of R (covariantDefect R f.hom I))

/-- The covariant defect of a monomorphism, acting on modules modulo maps through injectives. -/
@[expose]
def stableCovariantDefect :
    (ExactStructure.abelian (ModuleCat.{t} A)).InjectiveStableCategory ⥤
      ModuleCat.{t} R :=
  (ExactStructure.abelian _).injectiveStableIdeal.lift (covariantDefectFunctor R f) (by
    intro X Y g hg
    rw [ExactStructure.mem_injectiveStableIdeal_iff, ObjectProperty.factorsThrough_iff] at hg
    obtain ⟨I, hI, a, b, rfl⟩ := hg
    have : Injective I := (ExactStructure.abelian_isInjective_iff I).1 hI
    have hzero := isZero_covariantDefectFunctor_obj R f I
    rw [Functor.mem_kerIdeal_hom, Functor.map_comp,
      hzero.eq_of_src ((covariantDefectFunctor R f).map b) 0, Limits.comp_zero])

/-- The stable covariant defect is additive, as the functor it is induced from. -/
instance : (stableCovariantDefect R f).Additive := by
  unfold stableCovariantDefect
  infer_instance

/-- The stable covariant defect on the class of a module is its covariant defect. -/
@[simp]
theorem stableCovariantDefect_obj
    (Y : (ExactStructure.abelian (ModuleCat.{t} A)).InjectiveStableCategory) :
    (stableCovariantDefect R f).obj Y = of R (covariantDefect R f.hom Y.as) :=
  (rfl)

/-- The stable covariant defect acts on representatives by postcomposition. -/
@[simp]
theorem stableCovariantDefect_map {Y Y' : ModuleCat.{t} A} (a : Y ⟶ Y') :
    (stableCovariantDefect R f).map ((ExactStructure.abelian _).injectiveStableFunctor.map a) =
      eqToHom (stableCovariantDefect_obj R f _) ≫ ofHom (homCokernelMap R f.hom a.hom) ≫
        eqToHom (stableCovariantDefect_obj R f _).symm :=
  (rfl)

/-- The stable covariant defect is induced by the covariant defect along the quotient functor. -/
theorem injectiveStableFunctor_comp_stableCovariantDefect :
    (ExactStructure.abelian (ModuleCat.{t} A)).injectiveStableFunctor ⋙
        stableCovariantDefect R f = covariantDefectFunctor R f := by
  unfold stableCovariantDefect
  exact CategoryTheory.Quotient.lift_spec _ _ _

end Covariant

section Contravariant

variable (Q : Type w) [AddCommGroup Q] [Module R Q]
variable {M N : ModuleCat.{t} A} (g : M ⟶ N)

/-- The dual contravariant defect functor of `g` sends a module `X` to the `Q`-valued dual of the
cokernel of `Hom(X, g)`. On morphisms it acts by the dual of precomposition. -/
@[expose]
def dualContravariantDefectFunctor : ModuleCat.{t} A ⥤ ModuleCat.{max t w} R where
  obj X := of R (contravariantDefect R g.hom X →ₗ[R] Q)
  map a := ofHom ((contravariantDefectComap R g.hom a.hom).lcomp R Q)
  map_id _ := by
    ext χ x
    simp [lcomp_apply']
  map_comp a b := by
    ext χ x
    simp [lcomp_apply', contravariantDefectComap_comp]

/-- The object of the dual contravariant defect functor is the dual of the defining cokernel. -/
@[simp]
theorem dualContravariantDefectFunctor_obj (X : ModuleCat.{t} A) :
    (dualContravariantDefectFunctor R Q g).obj X =
      of R (contravariantDefect R g.hom X →ₗ[R] Q) :=
  (rfl)

/-- The dual contravariant defect functor acts by dualizing precomposition. -/
@[simp]
theorem dualContravariantDefectFunctor_map {X X' : ModuleCat.{t} A} (a : X ⟶ X') :
    (dualContravariantDefectFunctor R Q g).map a =
      eqToHom (dualContravariantDefectFunctor_obj R Q g X) ≫
        ofHom ((contravariantDefectComap R g.hom a.hom).lcomp R Q) ≫
          eqToHom (dualContravariantDefectFunctor_obj R Q g X').symm :=
  (rfl)

/-- On a linear form, the dual contravariant defect functor composes with the defect comap. -/
@[simp↓]
theorem dualContravariantDefectFunctor_map_apply {X X' : ModuleCat.{t} A} (a : X ⟶ X')
    (χ : contravariantDefect R g.hom X →ₗ[R] Q) :
    (eqToHom (dualContravariantDefectFunctor_obj R Q g X).symm ≫
      (dualContravariantDefectFunctor R Q g).map a ≫
        eqToHom (dualContravariantDefectFunctor_obj R Q g X')).hom χ =
      χ ∘ₗ contravariantDefectComap R g.hom a.hom :=
  (rfl)

instance : (dualContravariantDefectFunctor R Q g).Additive where
  map_add := by
    intro X Y a b
    unfold dualContravariantDefectFunctor
    apply ModuleCat.hom_ext
    simp only [hom_add, hom_ofHom]
    ext χ x
    simp [lcomp_apply', LinearMap.comp_add, Submodule.Quotient.mk_add]

variable [Epi g]

/-- The dual contravariant defect of an epimorphism vanishes on projective modules. -/
theorem isZero_dualContravariantDefectFunctor_obj (P : ModuleCat.{t} A) [Projective P] :
    IsZero ((dualContravariantDefectFunctor R Q g).obj P) := by
  have h : Function.Surjective (g.hom.compRight R :
      (P →ₗ[A] M) →ₗ[R] (P →ₗ[A] N)) := fun x ↦
    ⟨(Projective.factorThru (ofHom x) g).hom, congrArg Hom.hom
      (Projective.factorThru_comp (ofHom x) g)⟩
  have : Subsingleton (contravariantDefect R g.hom P) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr h)
  exact ModuleCat.isZero_of_subsingleton (of R (contravariantDefect R g.hom P →ₗ[R] Q))

/-- The dual contravariant defect of an epimorphism, acting on modules modulo maps through
projectives. -/
@[expose]
def stableDualContravariantDefect :
    (ExactStructure.abelian (ModuleCat.{t} A)).ProjectiveStableCategory ⥤
      ModuleCat.{max t w} R :=
  (ExactStructure.abelian _).projectiveStableIdeal.lift (dualContravariantDefectFunctor R Q g) (by
    intro X Y a ha
    rw [ExactStructure.mem_projectiveStableIdeal_iff, ObjectProperty.factorsThrough_iff] at ha
    obtain ⟨P, hP, b, c, rfl⟩ := ha
    have : Projective P := (ExactStructure.abelian_isProjective_iff P).1 hP
    have hzero := isZero_dualContravariantDefectFunctor_obj R Q g P
    rw [Functor.mem_kerIdeal_hom, Functor.map_comp,
      hzero.eq_of_tgt ((dualContravariantDefectFunctor R Q g).map b) 0, Limits.zero_comp])


/-- The stable dual contravariant defect is additive, as the functor it is induced from. -/
instance : (stableDualContravariantDefect R Q g).Additive := by
  unfold stableDualContravariantDefect
  infer_instance

/-- The stable dual contravariant defect on the class of a module is its dual contravariant
defect. -/
@[simp]
theorem stableDualContravariantDefect_obj
    (X : (ExactStructure.abelian (ModuleCat.{t} A)).ProjectiveStableCategory) :
    (stableDualContravariantDefect R Q g).obj X =
      of R (contravariantDefect R g.hom X.as →ₗ[R] Q) :=
  (rfl)

/-- The stable dual contravariant defect acts on representatives by the dual of precomposition. -/
@[simp]
theorem stableDualContravariantDefect_map {X X' : ModuleCat.{t} A} (a : X ⟶ X') :
    (stableDualContravariantDefect R Q g).map
        ((ExactStructure.abelian _).projectiveStableFunctor.map a) =
      eqToHom (stableDualContravariantDefect_obj R Q g _) ≫
        ofHom ((contravariantDefectComap R g.hom a.hom).lcomp R Q) ≫
          eqToHom (stableDualContravariantDefect_obj R Q g _).symm :=
  (rfl)

/-- The stable dual contravariant defect is induced by the dual contravariant defect along the
quotient functor. -/
theorem projectiveStableFunctor_comp_stableDualContravariantDefect :
    (ExactStructure.abelian (ModuleCat.{t} A)).projectiveStableFunctor ⋙
        stableDualContravariantDefect R Q g = dualContravariantDefectFunctor R Q g := by
  unfold stableDualContravariantDefect
  exact CategoryTheory.Quotient.lift_spec _ _ _

end Contravariant

section Squares

section Covariant

variable {L M L' M' : ModuleCat.{t} A} {f : L ⟶ M} {f' : L' ⟶ M'} [Mono f] [Mono f']
  {a : L ⟶ L'} {b : M ⟶ M'}

/-- A commutative square from a monomorphism `f` to a monomorphism `f'` acts contravariantly on
the stable covariant defects, by precomposition with its component on the sources. -/
def stableCovariantDefectNatTrans (h : f ≫ b = a ≫ f') :
    stableCovariantDefect R f' ⟶ stableCovariantDefect R f := by
  refine ⟨fun Y ↦ ofHom (covariantDefectMap R (congrArg Hom.hom h) Y.as), ?_⟩
  intro Y Y' c
  obtain ⟨c₀, rfl⟩ := (ExactStructure.abelian _).injectiveStableFunctor.map_surjective c
  rw [stableCovariantDefect_map, stableCovariantDefect_map]
  apply ModuleCat.hom_ext
  -- Expose the cokernel carriers for quotient extensionality after passing to linear maps.
  change covariantDefectMap R (congrArg Hom.hom h) _ ∘ₗ homCokernelMap R f'.hom c₀.hom =
    homCokernelMap R f.hom c₀.hom ∘ₗ covariantDefectMap R (congrArg Hom.hom h) _
  ext x
  simp [LinearMap.comp_assoc]

/-- The map of stable covariant defects on an object is precomposition with the component of
the commutative square on the sources. -/
@[simp]
theorem stableCovariantDefectNatTrans_app (h : f ≫ b = a ≫ f')
    (Y : (ExactStructure.abelian (ModuleCat.{t} A)).InjectiveStableCategory) :
    (stableCovariantDefectNatTrans R h).app Y =
      eqToHom (stableCovariantDefect_obj R f' Y) ≫
        ofHom (covariantDefectMap R (congrArg Hom.hom h) Y.as) ≫
          eqToHom (stableCovariantDefect_obj R f Y).symm :=
  (rfl)

/-- The identity square acts as the identity on stable covariant defects. -/
@[simp]
theorem stableCovariantDefectNatTrans_id (h : f ≫ 𝟙 M = 𝟙 L ≫ f) :
    stableCovariantDefectNatTrans R h = 𝟙 (stableCovariantDefect R f) := by
  ext Y : 2
  rw [stableCovariantDefectNatTrans_app, NatTrans.id_app]
  apply ModuleCat.hom_ext
  -- The object equalities are definitional, so the transports are identities.
  change covariantDefectMap R (congrArg Hom.hom h) Y.as = LinearMap.id
  exact covariantDefectMap_id R (congrArg Hom.hom h) Y.as

/-- Composing squares composes the transformations of stable covariant defects in the reverse
order. -/
theorem stableCovariantDefectNatTrans_comp {L'' M'' : ModuleCat.{t} A} {f'' : L'' ⟶ M''}
    [Mono f''] {a' : L' ⟶ L''} {b' : M' ⟶ M''} (h : f ≫ b = a ≫ f') (h' : f' ≫ b' = a' ≫ f'')
    (h'' : f ≫ b ≫ b' = (a ≫ a') ≫ f'') :
    stableCovariantDefectNatTrans R h'' =
      stableCovariantDefectNatTrans R h' ≫ stableCovariantDefectNatTrans R h := by
  ext Y : 2
  rw [stableCovariantDefectNatTrans_app, NatTrans.comp_app, stableCovariantDefectNatTrans_app,
    stableCovariantDefectNatTrans_app]
  apply ModuleCat.hom_ext
  -- The object equalities are definitional, so the transports are identities.
  change covariantDefectMap R (congrArg Hom.hom h'') Y.as =
    covariantDefectMap R (congrArg Hom.hom h) Y.as ∘ₗ
      covariantDefectMap R (congrArg Hom.hom h') Y.as
  exact covariantDefectMap_comp R (congrArg Hom.hom h) (congrArg Hom.hom h')
    (congrArg Hom.hom h'') Y.as

end Covariant

section Contravariant

variable (Q : Type w) [AddCommGroup Q] [Module R Q]
variable {M N M' N' : ModuleCat.{t} A} {g : M ⟶ N} {g' : M' ⟶ N'} [Epi g] [Epi g']
  {b : M ⟶ M'} {c : N ⟶ N'}

/-- A commutative square from an epimorphism `g` to an epimorphism `g'` acts contravariantly on
the stable dual contravariant defects, by dualizing postcomposition with its component on the
targets. -/
def stableDualContravariantDefectNatTrans (h : g ≫ c = b ≫ g') :
    stableDualContravariantDefect R Q g' ⟶ stableDualContravariantDefect R Q g := by
  refine ⟨fun X ↦ ofHom (lcomp R Q (contravariantDefectMap R (congrArg Hom.hom h) X.as)), ?_⟩
  intro X X' d
  obtain ⟨d₀, rfl⟩ := (ExactStructure.abelian _).projectiveStableFunctor.map_surjective d
  rw [stableDualContravariantDefect_map, stableDualContravariantDefect_map]
  apply ModuleCat.hom_ext
  -- Read the composites on the duals of the defining cokernels for quotient extensionality.
  change lcomp R Q (contravariantDefectMap R (congrArg Hom.hom h) X'.as) ∘ₗ
      lcomp R Q (contravariantDefectComap R g'.hom d₀.hom) =
    lcomp R Q (contravariantDefectComap R g.hom d₀.hom) ∘ₗ
      lcomp R Q (contravariantDefectMap R (congrArg Hom.hom h) X.as)
  ext χ x
  simp [lcomp_apply', LinearMap.comp_assoc]

/-- The map of stable dual contravariant defects evaluates a functional on the defect map
induced by the component of the commutative square on the targets. -/
@[simp]
theorem stableDualContravariantDefectNatTrans_app (h : g ≫ c = b ≫ g')
    (X : (ExactStructure.abelian (ModuleCat.{t} A)).ProjectiveStableCategory) :
    (stableDualContravariantDefectNatTrans R Q h).app X =
      eqToHom (stableDualContravariantDefect_obj R Q g' X) ≫
        ofHom ((contravariantDefectMap R (congrArg Hom.hom h) X.as).lcomp R Q) ≫
          eqToHom (stableDualContravariantDefect_obj R Q g X).symm :=
  (rfl)

/-- The identity square acts as the identity on stable dual contravariant defects. -/
@[simp]
theorem stableDualContravariantDefectNatTrans_id (h : g ≫ 𝟙 N = 𝟙 M ≫ g) :
    stableDualContravariantDefectNatTrans R Q h = 𝟙 (stableDualContravariantDefect R Q g) := by
  ext X : 2
  rw [stableDualContravariantDefectNatTrans_app, NatTrans.id_app]
  apply ModuleCat.hom_ext
  -- The object equalities are definitional, so the transports are identities.
  change (contravariantDefectMap R (congrArg Hom.hom h) X.as).lcomp R Q = LinearMap.id
  rw [contravariantDefectMap_id R (congrArg Hom.hom h) X.as]
  rfl

/-- Composing squares composes the transformations of stable dual contravariant defects in the
reverse order. -/
theorem stableDualContravariantDefectNatTrans_comp {M'' N'' : ModuleCat.{t} A} {g'' : M'' ⟶ N''}
    [Epi g''] {b' : M' ⟶ M''} {c' : N' ⟶ N''} (h : g ≫ c = b ≫ g') (h' : g' ≫ c' = b' ≫ g'')
    (h'' : g ≫ c ≫ c' = (b ≫ b') ≫ g'') :
    stableDualContravariantDefectNatTrans R Q h'' =
      stableDualContravariantDefectNatTrans R Q h' ≫
        stableDualContravariantDefectNatTrans R Q h := by
  ext X : 2
  rw [stableDualContravariantDefectNatTrans_app, NatTrans.comp_app,
    stableDualContravariantDefectNatTrans_app, stableDualContravariantDefectNatTrans_app]
  apply ModuleCat.hom_ext
  -- The object equalities are definitional, so the transports are identities.
  change (contravariantDefectMap R (congrArg Hom.hom h'') X.as).lcomp R Q =
    (contravariantDefectMap R (congrArg Hom.hom h) X.as).lcomp R Q ∘ₗ
      (contravariantDefectMap R (congrArg Hom.hom h') X.as).lcomp R Q
  rw [contravariantDefectMap_comp R (congrArg Hom.hom h) (congrArg Hom.hom h')
    (congrArg Hom.hom h'') X.as]
  rfl

end Contravariant

end Squares

end ModuleCat
