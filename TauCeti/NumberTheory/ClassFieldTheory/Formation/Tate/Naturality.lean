/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.GenericCorestriction
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Nakayama.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Theorem
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.TrivialCorestrictionTrans
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.TrivialRestrictionTrans
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Corestriction
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Functoriality
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Restriction.AllDegrees

/-!
# Restriction and corestriction of the Tate isomorphism of a class formation

Restriction to an intermediate ground field preserves cup product with a degree-two class.
Since the fundamental class restricts to the fundamental class of the smaller layer, the Tate
isomorphism commutes with restriction in every integer degree. In degree minus two this is the
square relating inclusion of ground levels to transfer of abelianized Galois groups.

Dually, the projection formula `cor (x ∪ res u) = cor x ∪ u` shows that corestriction from an
intermediate ground field carries cup product with the restricted fundamental class to cup product
with the fundamental class, so the Tate isomorphism also commutes with corestriction in every
integer degree. In degree minus two this is the square relating the norm between ground levels to
inclusion of Galois groups.

The range comparisons identify a layer's Galois group with its image in the larger group. The
restriction and corestriction maps defined branchwise by degree agree with generic Tate
restriction and corestriction through these comparisons, so the generic cup-product restriction
law and projection formula apply to the existing finite-layer maps.

## Main statements

* `TauCeti.ClassFieldTheory.LayerRestriction.cupClass_res`,
  `TauCeti.ClassFieldTheory.ClassFormation.tateIso_res`: compatibility with restriction.
* `TauCeti.ClassFieldTheory.LayerRestriction.cupClass_cor`,
  `TauCeti.ClassFieldTheory.ClassFormation.tateIso_cor`: compatibility with corestriction.
* `TauCeti.ClassFieldTheory.ClassFormation.tateIso_res_trans`: compatibility with restriction
  along a tower of ground fields.
* `TauCeti.ClassFieldTheory.ClassFormation.tateIso_cor_trans`: compatibility with corestriction
  along a tower of ground fields.
* `TauCeti.ClassFieldTheory.ClassFormation.tateNakayamaIso_res` and
  `TauCeti.ClassFieldTheory.ClassFormation.tateNakayamaIso_cor`: compatibility of the
  Tate–Nakayama isomorphism with restriction and with corestriction, for coefficients in a flat
  integral representation.

## References

* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), §1.7.
* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §4, Theorem 1 and §5.
* J.-P. Serre, *Local Fields*, Chapter XI, §3.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

namespace LayerRestriction

variable {small big : NormalLayer G}

attribute [local instance] instFintypeRange Subgroup.fintypeOfFinite

-- The range comparison preserves the tensor product and its left unitor.
private theorem tateRangeIso_hom_cupClass (T : LayerRestriction small big) (F : Formation G)
    (u : small.H F 2) (r : ℤ) (x : small.TrivialTateH r) :
    (T.tateRangeIso F (r + 2)).hom (cupClass F small u r x) =
      (tateCohomologyFunctor (r + 2)).map
        (Rep.resMap T.galHom.range.subtype (λ_ (big.rep F)).hom)
        (TauCeti.TateCohomology.cup
          (Rep.res T.galHom.range.subtype (Rep.trivial ℤ big.Gal ℤ))
          (Rep.res T.galHom.range.subtype (big.rep F)) r 2 (r + 2) rfl
          ((T.trivialTateRangeIso r).hom x)
          ((T.tateRangeIso F 2).hom ((small.tateHIsoH F 2).inv u))) := by
  have hφ := T.isIntertwiningMap_repIso_range F
  have h₀ := T.isIntertwiningMap_trivial_range
  have hl := TauCeti.TateCohomology.tateCohomologyFunctor_map_comp_map_toRes (h₀.tensor hφ) hφ
    (λ_ (small.rep F)).hom (Rep.resMap T.galHom.range.subtype (λ_ (big.rep F)).hom)
    (TensorProduct.ext' fun n c ↦ by
      -- Restriction preserves tensor carriers, but the two representations are not syntactically
      -- equal. Presenting the unitors as tensor linear maps lets their application lemmas fire.
      change (Representation.equivOfIso (T.repIso F)).toLinearEquiv
          (TensorProduct.lid ℤ (small.rep F).V (n ⊗ₜ[ℤ] c)) =
        TensorProduct.lid ℤ (big.rep F).V
          (n ⊗ₜ[ℤ] (Representation.equivOfIso (T.repIso F)).toLinearEquiv c)
      simp) (r + 2)
  rw [cupClass_apply, tateRangeIso_hom, ← ModuleCat.comp_apply, hl, ModuleCat.comp_apply,
    trivialTateRangeIso_hom, tateRangeIso_hom]
  exact congrArg _ (TauCeti.TateCohomology.map_cup_toRes h₀ hφ r 2 (r + 2) rfl x _)

-- Degree-two Tate restriction is ordinary restriction, read through `tateHIsoH`.
private theorem tateRes_tateHIsoH_inv (T : LayerRestriction small big) (F : Formation G)
    (u : big.H F 2) :
    T.tateRes F 2 ((big.tateHIsoH F 2).inv u) =
      (small.tateHIsoH F 2).inv (T.cohomologyRes F 2 u) := by
  apply (small.tateHIsoH F 2).toLinearEquiv.injective
  exact (ConcreteCategory.congr_hom (T.tateRes_comp_tateHIsoH_hom F 2) _).trans
    ((congrArg (T.cohomologyRes F 2) ((big.tateHIsoH F 2).inv_hom_id_apply u)).trans
      ((small.tateHIsoH F 2).inv_hom_id_apply _).symm)

/-- Restricting cup product with a degree-two layer class gives cup product of the restricted
classes, in every integer degree. -/
@[simp]
theorem cupClass_res (T : LayerRestriction small big) (F : Formation G) (u : big.H F 2)
    (r : ℤ) (x : big.TrivialTateH r) :
    T.tateRes F (r + 2) (cupClass F big u r x) =
      cupClass F small (T.cohomologyRes F 2 u) r (T.trivialTateRes r x) := by
  apply (ConcreteCategory.bijective_of_isIso (T.tateRangeIso F (r + 2)).hom).injective
  rw [tateRangeIso_hom_cupClass, ← tateRes_tateHIsoH_inv]
  simp only [tateRes_eq_res, trivialTateRes_eq_res, ModuleCat.comp_apply,
    Iso.inv_hom_id_apply]
  rw [cupClass_apply]
  have hnat := TauCeti.TateCohomology.res_natural (λ_ (big.rep F)).hom T.galHom.range (r + 2)
  have hcup := TauCeti.TateCohomology.cup_res
    (Rep.trivial ℤ big.Gal ℤ) (big.rep F) T.galHom.range rfl x
      ((big.tateHIsoH F 2).inv u)
  exact (ConcreteCategory.congr_hom hnat _).trans (congrArg _ hcup)

/-- **The projection formula for layer classes**: corestricting cup product with the restriction
of a degree-two class `u` of the larger layer is cup product with `u` of the corestricted class,
in every integer degree. -/
@[simp]
theorem cupClass_cor (T : LayerRestriction small big) (F : Formation G) (u : big.H F 2)
    (r : ℤ) (x : small.TrivialTateH r) :
    T.tateCor F (r + 2) (cupClass F small (T.cohomologyRes F 2 u) r x) =
      cupClass F big u r (T.trivialTateCor r x) := by
  rw [tateCor_eq_cor, ModuleCat.comp_apply, tateRangeIso_hom_cupClass, ← tateRes_tateHIsoH_inv,
    tateRes_eq_res, ModuleCat.comp_apply, Iso.inv_hom_id_apply, trivialTateCor_eq_cor,
    ModuleCat.comp_apply, cupClass_apply]
  have hnat := TauCeti.TateCohomology.cor_natural (λ_ (big.rep F)).hom T.galHom.range (r + 2)
  have hcup := TauCeti.TateCohomology.cup_projection
    (Rep.trivial ℤ big.Gal ℤ) (big.rep F) T.galHom.range rfl ((T.trivialTateRangeIso r).hom x)
      ((big.tateHIsoH F 2).inv u)
  exact (ConcreteCategory.congr_hom hnat _).trans (congrArg _ hcup)

end LayerRestriction

namespace ClassFormation

variable {F : Formation G} {small big : NormalLayer G}

/-- The Tate isomorphism of a class formation commutes with restriction to an intermediate
ground field, in every integer degree. -/
-- Not `@[simp]`: the existing cup-product rules already prove this, so `simpNF` rejects it.
theorem tateIso_res (cf : ClassFormation F) (T : LayerRestriction small big) (r : ℤ)
    (x : big.TrivialTateH r) :
    T.tateRes F (r + 2) (cf.tateIso big r x) =
      cf.tateIso small r (T.trivialTateRes r x) := by
  simp [tateIso_apply]

/-- The Tate isomorphism commutes with iterated restriction along a tower of ground fields. -/
theorem tateIso_res_trans (cf : ClassFormation F) {a b c : NormalLayer G}
    (T : LayerRestriction a b) (T' : LayerRestriction b c) (r : ℤ)
    (x : c.TrivialTateH r) :
    T.tateRes F (r + 2) (T'.tateRes F (r + 2) (cf.tateIso c r x)) =
      cf.tateIso a r (T.trivialTateRes r (T'.trivialTateRes r x)) := by
  simpa only [T.tateRes_trans T' F (r + 2), T.trivialTateRes_trans T' r,
    ModuleCat.comp_apply] using cf.tateIso_res (T.trans T') r x

/-- The Tate isomorphism of a class formation commutes with corestriction from an intermediate
ground field, in every integer degree. -/
-- Not `@[simp]`: `simp` first rewrites the Tate isomorphism on the left-hand side as cup product
-- with the fundamental class.
theorem tateIso_cor (cf : ClassFormation F) (T : LayerRestriction small big) (r : ℤ)
    (x : small.TrivialTateH r) :
    T.tateCor F (r + 2) (cf.tateIso small r x) = cf.tateIso big r (T.trivialTateCor r x) := by
  rw [tateIso_apply, tateIso_apply, cupFundamentalClass_apply, cupFundamentalClass_apply,
    ← cf.fundamentalClass_restrict T, LayerRestriction.cupClass_cor]

/-- The Tate isomorphism of a class formation commutes with the two successive corestrictions
along a tower, from integral Tate cohomology in degree `r` to coefficient Tate cohomology in
degree `r + 2`. -/
theorem tateIso_cor_trans (cf : ClassFormation F) {a b c : NormalLayer G}
    (T : LayerRestriction a b) (T' : LayerRestriction b c) (r : ℤ)
    (x : a.TrivialTateH r) :
    T'.tateCor F (r + 2) (T.tateCor F (r + 2) (cf.tateIso a r x)) =
      cf.tateIso c r (T'.trivialTateCor r (T.trivialTateCor r x)) := by
  simpa only [T.tateCor_trans T' F (r + 2), T.trivialTateCor_trans T' r,
    ModuleCat.comp_apply] using cf.tateIso_cor (T.trans T') r x

section TateNakayama

/-! ### The Tate–Nakayama isomorphism

Let `M` be a representation of the Galois group of the larger layer on a flat integral module, and
`φ : M' → M` a map that commutes with the action of the Galois group of the smaller layer. For the
cocharacter lattice of a torus over `F` which `E` splits, this is the passage from `E/F` to `E/F'`
for an intermediate field `F'`. -/

open TauCeti.TateCohomology

attribute [local instance] LayerRestriction.instFintypeRange Subgroup.fintypeOfFinite

variable (cf : ClassFormation F) (T : LayerRestriction small big)

/-- The Tate fundamental class of the smaller layer is the restriction of the Tate fundamental class
of the larger layer. -/
theorem tateRangeIso_hom_fundamentalClass :
    (T.tateRangeIso F 2).hom ((small.tateHIsoH F 2).inv (cf.fundamentalClass small)) =
      res (big.rep F) T.galHom.range 2 ((big.tateHIsoH F 2).inv (cf.fundamentalClass big)) := by
  rw [← cf.fundamentalClass_restrict T, ← LayerRestriction.tateRes_tateHIsoH_inv, T.tateRes_eq_res,
    ModuleCat.comp_apply, Iso.inv_hom_id_apply]

variable {M' : Rep ℤ small.Gal} {M : Rep ℤ big.Gal} [Module.Flat ℤ M'] [Module.Flat ℤ M]
  {φ : M'.V →ₗ[ℤ] M.V}
  (hφ : M'.ρ.IsIntertwiningMap ((Rep.res T.galHom.range.subtype M).ρ.comp
    (MonoidHom.ofInjective T.galHom_injective : small.Gal →* T.galHom.range)) φ)

omit [Module.Flat ℤ M] in
/-- Let `φ : M' → M` commute with the action of the Galois group of the smaller layer. The
Tate–Nakayama isomorphism of the smaller layer, read on its image in the larger Galois group, is cup
product with the restriction of the fundamental class of the larger layer. -/
theorem map_tateNakayamaIso (r : ℤ) (x : tateCohomology M' r) :
    _root_.TateCohomology.map _ (hφ.tensor (T.isIntertwiningMap_repIso_range F)).toRes (r + 2)
        (cf.tateNakayamaIso small M' r x) =
      cup (Rep.res T.galHom.range.subtype M) (Rep.res T.galHom.range.subtype (big.rep F))
        r 2 (r + 2) rfl (_root_.TateCohomology.map _ hφ.toRes r x)
        (res (big.rep F) T.galHom.range 2
          ((big.tateHIsoH F 2).inv (cf.fundamentalClass big))) := by
  rw [tateNakayamaIso_apply, map_cup_toRes, ← cf.tateRangeIso_hom_fundamentalClass T,
    T.tateRangeIso_hom]

/-- **The Tate–Nakayama isomorphism commutes with restriction** to an intermediate ground field. Let
`φ : M' → M` commute with the action of the smaller Galois group. If `φ` carries `y` to the
restriction of `x`, then the map induced by `φ` on the tensor products with the formation
coefficients carries the Tate–Nakayama image of `y` to the restriction of the one of `x`. The
restrictions are the ones to the image of the smaller Galois group in the larger one. -/
theorem tateNakayamaIso_res (r : ℤ) (x : tateCohomology M r) (y : tateCohomology M' r)
    (h : _root_.TateCohomology.map _ hφ.toRes r y = res M T.galHom.range r x) :
    _root_.TateCohomology.map _ (hφ.tensor (T.isIntertwiningMap_repIso_range F)).toRes (r + 2)
        (cf.tateNakayamaIso small M' r y) =
      res (M ⊗ big.rep F) T.galHom.range (r + 2) (cf.tateNakayamaIso big M r x) :=
  (cf.map_tateNakayamaIso T hφ r y).trans <|
    (congrArg (fun z ↦ cup (Rep.res T.galHom.range.subtype M)
      (Rep.res T.galHom.range.subtype (big.rep F)) r 2 (r + 2) rfl z _) h).trans <|
      (cup_res M (big.rep F) T.galHom.range rfl x _).symm.trans <|
        congrArg _ (cf.tateNakayamaIso_apply big M r x).symm

/-- **The Tate–Nakayama isomorphism commutes with corestriction** from an intermediate ground field.
Let `φ : M' → M` commute with the action of the smaller Galois group. Then the Tate–Nakayama
isomorphisms commute with the map induced by `φ`, followed by the corestriction from the image of
the smaller Galois group in the larger one. -/
theorem tateNakayamaIso_cor (r : ℤ) (y : tateCohomology M' r) :
    cor (M ⊗ big.rep F) T.galHom.range (r + 2)
        (_root_.TateCohomology.map _
          (hφ.tensor (T.isIntertwiningMap_repIso_range F)).toRes (r + 2)
          (cf.tateNakayamaIso small M' r y)) =
      cf.tateNakayamaIso big M r
        (cor M T.galHom.range r (_root_.TateCohomology.map _ hφ.toRes r y)) :=
  (congrArg (cor (M ⊗ big.rep F) T.galHom.range (r + 2))
    (cf.map_tateNakayamaIso T hφ r y)).trans <|
      (cup_projection M (big.rep F) T.galHom.range rfl _ _).trans
        (cf.tateNakayamaIso_apply big M r _).symm

end TateNakayama

end ClassFormation

end TauCeti.ClassFieldTheory
