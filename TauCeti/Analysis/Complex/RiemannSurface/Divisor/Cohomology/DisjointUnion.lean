/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Map
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic.Sum
public import TauCeti.Geometry.Manifold.ContMDiff.Sum
public import TauCeti.Topology.Sheaves.Cech.ClosedEmbedding
public import Mathlib.CategoryTheory.Retract
public import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# Divisor cohomology on a disjoint union

For a divisor `D` on `X ⊕ Y`, restriction to `Y` splits in every degree of Čech cohomology.
The splitting extends sections by zero on `X`. It works for arbitrary coefficients of `D` on
both summands because the preferred charts on `Y` compute the same meromorphic orders before
and after the inclusion.

If `D` is supported on `X`, this exhibits `H¹(Y, 𝒪)` as a summand of `H¹(X ⊕ Y, 𝒪(D))`.
In particular, if `Y` has positive analytic genus, no multiple of a point of `X` kills
first cohomology. This is why a high-twist vanishing theorem needs a divisor meeting
every component.

## Main declarations

* `TauCeti.RiemannSurface.divisorSheafInrRetract` splits restriction of the divisor
  presheaf along `Sum.inr`.
* `TauCeti.RiemannSurface.divisorCechCohomologyInrRetract` gives the induced splitting
  in all degrees, with retraction the Čech pullback along `Sum.inr`.
* `TauCeti.RiemannSurface.finrank_range_holomorphicCechCohomologyInrRetract` computes
  the dimension of the summand for a divisor missing `Y`.
* `TauCeti.RiemannSurface.nontrivial_divisorCechCohomology_one_of_inr_eq_zero`
  gives nonvanishing for any divisor supported on `X` when `Y` has positive genus.
* `TauCeti.RiemannSurface.nontrivial_divisorCechCohomology_one_nsmul_ofPoint_inl`
  gives persistent nonvanishing for a point divisor on `X`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, §16 (divisor sheaves and analytic genus).
-/

public noncomputable section

open CategoryTheory Filter Opposite TopologicalSpace Topology
open TauCeti.Topology TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

universe u

section

variable {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

variable (D : WeilDivisor (X ⊕ Y))

/-- The divisor condition at a point of the right summand is the divisor condition for
the restricted function and the pulled-back divisor. -/
@[simp] theorem isDivisorSectionAt_inr_iff (f : X ⊕ Y → ℂ) (y : Y) :
    IsDivisorSectionAt D f (.inr y) ↔
      IsDivisorSectionAt (WeilDivisor.pullback Sum.inr_injective D) (f ∘ Sum.inr) y := by
  have hd : WeilDivisor.pullback Sum.inr_injective D y = D (.inr y) := by
    rw [← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_pullback, WeilDivisor.coeff_eq_apply]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨meromorphicAt_sum_inr_iff.mp a, by rwa [hd, ← meromorphicOrderAt_sum_inr],
      fun h ↦ contMDiffAt_sum_inr_iff.mp (c (hd ▸ h)), fun h ↦ d (hd ▸ h)⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨meromorphicAt_sum_inr_iff.mpr a, by rwa [← hd, meromorphicOrderAt_sum_inr],
      fun h ↦ contMDiffAt_sum_inr_iff.mpr (c (hd ▸ h)), fun h ↦ d (hd ▸ h)⟩

/-! ### Extension by zero and restriction of sections -/

private def extendInr (U : Opens (X ⊕ Y)) :
    divisorSections (WeilDivisor.pullback Sum.inr_injective D)
        ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U) →ₗ[ℂ]
      divisorSections D U where
  toFun f := by
    let g := Sum.elim (0 : X → ℂ) (Subtype.val.extend f.val 0)
    let e : U → ℂ := fun z ↦ match z with
      | ⟨.inl _, _⟩ => 0
      | ⟨.inr y, hy⟩ => f.val ⟨y, hy⟩
    have he : e = g ∘ Subtype.val := by
      funext ⟨z, hz⟩
      cases z with
      | inl => rfl
      | inr y => exact (Subtype.val_injective.extend_apply f.val 0 ⟨y, hz⟩).symm
    refine ⟨e, ?_⟩
    rw [he]
    apply comp_val_mem_divisorSections
    rintro (x | y) h
    · refine (IsDivisorSectionAt.zero D (.inl x)).congr ?_
      rw [EventuallyEq, nhds_inl, eventually_map]
      exact .of_forall fun _ ↦ rfl
    · rw [isDivisorSectionAt_inr_iff]
      exact isDivisorSectionAt_extend f.property ⟨y, h⟩
  map_add' f g := by
    apply Subtype.ext
    funext ⟨z, hz⟩
    cases z with
    | inl => exact (add_zero (0 : ℂ)).symm
    | inr => rfl
  map_smul' c f := by
    apply Subtype.ext
    funext ⟨z, hz⟩
    cases z with
    | inl =>
      have hz : c • (0 : ℂ) = 0 := smul_zero c
      exact hz.symm
    | inr => rfl

private def restrictInr (U : Opens (X ⊕ Y)) :
    divisorSections D U →ₗ[ℂ]
      divisorSections (WeilDivisor.pullback Sum.inr_injective D)
        ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)
    where
  toFun f := by
    refine ⟨fun y ↦ f.val ⟨.inr y.val, y.property⟩, mem_divisorSections_iff.mpr fun y ↦ ?_⟩
    refine ⟨Subtype.val.extend f.val 0 ∘ Sum.inr,
      (isDivisorSectionAt_inr_iff D _ y.val).mp
        (isDivisorSectionAt_extend f.property ⟨.inr y.val, y.property⟩), ?_⟩
    exact .of_forall fun z ↦ (Subtype.val_injective.extend_apply f.val 0
      (⟨.inr z.val, z.property⟩ : U)).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- Transport the two linear maps through the divisor sheaf's section equivalences.
private def extendApp (U : Opens (X ⊕ Y)) :
    (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.obj
        (op ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)) ⟶
      (divisorSheaf D).obj.obj (op U) :=
  ModuleCat.ofHom ((divisorSheafSectionsEquiv D U).symm.toLinearMap.comp
    ((extendInr D U).comp (divisorSheafSectionsEquiv _ _).toLinearMap))

private def restrictApp (U : Opens (X ⊕ Y)) :
    (divisorSheaf D).obj.obj (op U) ⟶
      (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.obj
        (op ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)) :=
  ModuleCat.ofHom ((divisorSheafSectionsEquiv _ _).symm.toLinearMap.comp
    ((restrictInr D U).comp (divisorSheafSectionsEquiv D U).toLinearMap))

private theorem extendApp_inl (U : Opens (X ⊕ Y))
    (f : (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.obj
      (op ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)))
    (x : X) (hx : Sum.inl x ∈ U) :
    (divisorSheafSectionsEquiv D U (extendApp D U f)).val ⟨.inl x, hx⟩ = 0 := by
  rw [extendApp, ModuleCat.ofHom_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg (fun g : divisorSections D U ↦ g.val ⟨.inl x, hx⟩)
    ((divisorSheafSectionsEquiv D U).apply_symm_apply
      (extendInr D U (divisorSheafSectionsEquiv _ _ f)))

private theorem extendApp_inr (U : Opens (X ⊕ Y))
    (f : (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.obj
      (op ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)))
    (y : Y) (hy : Sum.inr y ∈ U) :
    (divisorSheafSectionsEquiv D U (extendApp D U f)).val ⟨.inr y, hy⟩ =
      (divisorSheafSectionsEquiv _ _ f).val ⟨y, hy⟩ := by
  rw [extendApp, ModuleCat.ofHom_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg (fun g : divisorSections D U ↦ g.val ⟨.inr y, hy⟩)
    ((divisorSheafSectionsEquiv D U).apply_symm_apply
      (extendInr D U (divisorSheafSectionsEquiv _ _ f)))

private theorem restrictApp_inr (U : Opens (X ⊕ Y))
    (f : (divisorSheaf D).obj.obj (op U)) (y : Y) (hy : Sum.inr y ∈ U) :
    (divisorSheafSectionsEquiv _ _ (restrictApp D U f)).val ⟨y, hy⟩ =
      (divisorSheafSectionsEquiv D U f).val ⟨.inr y, hy⟩ := by
  rw [restrictApp, ModuleCat.ofHom_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg (fun g : divisorSections (WeilDivisor.pullback Sum.inr_injective D)
    ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U) ↦ g.val ⟨y, hy⟩)
    ((divisorSheafSectionsEquiv _ _).apply_symm_apply
      (restrictInr D U (divisorSheafSectionsEquiv D U f)))

private theorem extendApp_naturality {U V : (Opens (X ⊕ Y))ᵒᵖ} (h : U ⟶ V) :
    (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.map
      ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map h.unop).op ≫
        extendApp D V.unop =
      extendApp D U.unop ≫ (divisorSheaf D).obj.map h := by
  apply ConcreteCategory.hom_ext
  intro f
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  apply (divisorSheafSectionsEquiv D V.unop).injective
  apply Subtype.ext
  funext ⟨z, hz⟩
  refine Eq.trans ?_ (congrFun (divisorSheafSectionsEquiv_map D h.unop
    (extendApp D U.unop f)) ⟨z, hz⟩).symm
  let g := (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.map
    ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map h.unop).op f
  cases z with
  | inl x =>
    exact (extendApp_inl D _ g x hz).trans (extendApp_inl D _ f x (h.unop.le hz)).symm
  | inr y =>
    refine (extendApp_inr D _ g y hz).trans ?_
    exact (congrFun (divisorSheafSectionsEquiv_map _
      ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map h.unop) f)
      ⟨y, hz⟩).trans
        (extendApp_inr D _ f y (h.unop.le hz)).symm

private theorem restrictApp_naturality {U V : (Opens (X ⊕ Y))ᵒᵖ} (h : U ⟶ V) :
    (divisorSheaf D).obj.map h ≫ restrictApp D V.unop =
      restrictApp D U.unop ≫ (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.map
        ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map h.unop).op := by
  apply ConcreteCategory.hom_ext
  intro f
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  apply (divisorSheafSectionsEquiv (WeilDivisor.pullback Sum.inr_injective D)
    ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj V.unop)).injective
  apply Subtype.ext
  funext ⟨y, hy⟩
  refine (restrictApp_inr D V.unop ((divisorSheaf D).obj.map h f) y hy).trans ?_
  refine Eq.trans ?_ (congrFun (divisorSheafSectionsEquiv_map _
    ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map h.unop)
      (restrictApp D U.unop f)) ⟨y, hy⟩).symm
  exact (congrFun (divisorSheafSectionsEquiv_map D h.unop f) ⟨.inr y, hy⟩).trans
    (restrictApp_inr D U.unop f y (h.unop.le hy)).symm

/-- The pushforward of the divisor presheaf on `Y` is a retract of the divisor presheaf
on `X ⊕ Y`, by extension by zero and restriction. -/
def divisorSheafInrRetract :
    Retract ((TopCat.Presheaf.pushforward (ModuleCat.{u} ℂ)
      (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj
        (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj) (divisorSheaf D).obj where
  i.app U := extendApp D U.unop
  i.naturality _ _ h := extendApp_naturality D h
  r.app U := restrictApp D U.unop
  r.naturality _ _ h := restrictApp_naturality D h
  retract := by
    apply NatTrans.ext
    funext U
    -- The categorical rewrites unfold the cofan point to the topological sum.
    erw [NatTrans.comp_app, NatTrans.id_app]
    apply ConcreteCategory.hom_ext
    intro f
    rw [ModuleCat.comp_apply, ModuleCat.id_apply]
    apply (divisorSheafSectionsEquiv (WeilDivisor.pullback Sum.inr_injective D)
      ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U.unop)).injective
    apply Subtype.ext
    funext ⟨y, hy⟩
    exact (restrictApp_inr D U.unop (extendApp D U.unop f) y hy).trans (extendApp_inr D _ f y hy)

-- Simplify these evaluations before `TopCat.Presheaf.pushforward_obj_obj`
-- rewrites the implicit domain or codomain of the map on sections.
/-- Extension by zero vanishes on the left summand. -/
@[simp↓]
theorem divisorSheafInrRetract_i_app_inl (U : Opens (X ⊕ Y))
    (f : (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.obj
      (op ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)))
    (x : X) (hx : Sum.inl x ∈ U) :
    (divisorSheafSectionsEquiv D U ((divisorSheafInrRetract D).i.app (op U) f)).val
      ⟨.inl x, hx⟩ = 0 :=
  extendApp_inl D U f x hx

/-- Extension by zero preserves values on the right summand. -/
@[simp↓]
theorem divisorSheafInrRetract_i_app_inr (U : Opens (X ⊕ Y))
    (f : (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.obj
      (op ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)))
    (y : Y) (hy : Sum.inr y ∈ U) :
    (divisorSheafSectionsEquiv D U ((divisorSheafInrRetract D).i.app (op U) f)).val
      ⟨.inr y, hy⟩ = (divisorSheafSectionsEquiv _ _ f).val ⟨y, hy⟩ :=
  extendApp_inr D U f y hy

/-- Restriction to the right summand evaluates the section at its image under `Sum.inr`. -/
@[simp↓]
theorem divisorSheafInrRetract_r_app (U : Opens (X ⊕ Y))
    (f : (divisorSheaf D).obj.obj (op U)) (y : Y) (hy : Sum.inr y ∈ U) :
    (divisorSheafSectionsEquiv (WeilDivisor.pullback Sum.inr_injective D)
      ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)
        ((divisorSheafInrRetract D).r.app (op U) f)).val ⟨y, hy⟩ =
      (divisorSheafSectionsEquiv D U f).val ⟨.inr y, hy⟩ :=
  restrictApp_inr D U f y hy

variable {D} {E : WeilDivisor (X ⊕ Y)}

/-- Extending by zero commutes with enlarging the divisor bound. -/
@[reassoc]
theorem divisorSheafInrRetract_i_naturality (h : D ≤ E) :
    (divisorSheafInrRetract D).i ≫ (divisorSheafMapOfLE h).hom =
      (TopCat.Presheaf.pushforward (ModuleCat.{u} ℂ)
        (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map
          (divisorSheafMapOfLE (WeilDivisor.pullback_mono Sum.inr_injective h)).hom ≫
        (divisorSheafInrRetract E).i := by
  classical
  apply NatTrans.ext
  funext (U : (Opens (X ⊕ Y))ᵒᵖ)
  erw [← op_unop U, NatTrans.comp_app, NatTrans.comp_app, TopCat.Presheaf.pushforward_map_app']
  simp only [unop_op]
  apply ConcreteCategory.hom_ext
  intro f
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  apply (divisorSheafSectionsEquiv E U.unop).injective
  apply Subtype.ext
  funext ⟨z, hz⟩
  have h' := WeilDivisor.pullback_mono Sum.inr_injective h
  let V := (Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U.unop
  let g := (divisorSheafMapOfLE h').hom.app (op V) f
  refine (congrFun (divisorSheafMapOfLE_app h U.unop
    ((divisorSheafInrRetract D).i.app (op U.unop) f)) ⟨z, hz⟩).trans ?_
  cases z with
  | inl x =>
    refine Eq.trans ?_ (divisorSheafInrRetract_i_app_inl E U.unop g x hz).symm
    rw [Set.indicator_apply, divisorSheafInrRetract_i_app_inl D U.unop f x hz, ite_self]
  | inr y =>
    refine Eq.trans ?_ (divisorSheafInrRetract_i_app_inr E U.unop g y hz).symm
    refine Eq.trans ?_ (congrFun (divisorSheafMapOfLE_app h' V f) ⟨y, hz⟩).symm
    erw [Set.indicator_apply, Set.indicator_apply, divisorSheafInrRetract_i_app_inr D U.unop f y hz]
    simp only [V, Set.mem_ofPred_eq, ← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_pullback]

/-- Restriction to the right summand commutes with enlarging the divisor bound. -/
@[reassoc]
theorem divisorSheafInrRetract_r_naturality (h : D ≤ E) :
    (divisorSheafMapOfLE h).hom ≫ (divisorSheafInrRetract E).r =
      (divisorSheafInrRetract D).r ≫
        (TopCat.Presheaf.pushforward (ModuleCat.{u} ℂ)
          (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map
          (divisorSheafMapOfLE (WeilDivisor.pullback_mono Sum.inr_injective h)).hom := by
  classical
  apply NatTrans.ext
  funext (U : (Opens (X ⊕ Y))ᵒᵖ)
  erw [← op_unop U, NatTrans.comp_app, NatTrans.comp_app, TopCat.Presheaf.pushforward_map_app']
  simp only [unop_op]
  apply ConcreteCategory.hom_ext
  intro f
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  apply (divisorSheafSectionsEquiv (WeilDivisor.pullback Sum.inr_injective E)
    ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U.unop)).injective
  apply Subtype.ext
  funext ⟨y, hy⟩
  have h' := WeilDivisor.pullback_mono Sum.inr_injective h
  let V := (Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U.unop
  refine (divisorSheafInrRetract_r_app E U.unop ((divisorSheafMapOfLE h).hom.app _ f) y hy).trans ?_
  refine (congrFun (divisorSheafMapOfLE_app h U.unop f) ⟨.inr y, hy⟩).trans ?_
  refine Eq.trans ?_ (congrFun (divisorSheafMapOfLE_app h' V
    ((divisorSheafInrRetract D).r.app _ f)) ⟨y, hy⟩).symm
  erw [Set.indicator_apply, Set.indicator_apply, divisorSheafInrRetract_r_app D U.unop f y hy]
  simp only [Set.mem_ofPred_eq, ← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_pullback]

end

/-! ### Splitting on Čech cohomology -/

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] (D : WeilDivisor (X ⊕ Y))

/-- In every degree, restriction to `Y` exhibits the cohomology of the restricted divisor
as a retract of the cohomology of `D`. This also applies when `Y` is empty. -/
def divisorCechCohomologyInrRetract (n : ℕ) :
    Retract (divisorCechCohomology (WeilDivisor.pullback Sum.inr_injective D) n)
      (divisorCechCohomology D n) :=
  let e := cechCohomologyPushforwardIsoOfSheaf
    (f := (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr)
    IsEmbedding.inr.isInducing isClosed_range_inr n
    (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D))
  (Retract.ofIso e.symm).trans
    ((divisorSheafInrRetract D).map
      (cechCohomology (TopCat.of (X ⊕ Y)) (ModuleCat.{0} ℂ) n))

/-- The inclusion is induced by extension by zero via the comparison with the cohomology
of the pushforward. -/
theorem divisorCechCohomologyInrRetract_i (n : ℕ) :
    (divisorCechCohomologyInrRetract D n).i =
      (cechCohomologyPushforwardIsoOfSheaf
        (f := (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr)
        IsEmbedding.inr.isInducing isClosed_range_inr n
        (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D))).inv ≫
      (cechCohomology (TopCat.of (X ⊕ Y)) (ModuleCat.{0} ℂ) n).map
        (divisorSheafInrRetract D).i := by
  simp only [divisorCechCohomologyInrRetract, Retract.trans, Retract.map, Retract.ofIso,
    Iso.symm_hom]

/-- The retraction is the Čech pullback along the inclusion, with coefficients given
by restriction of sections. -/
theorem divisorCechCohomologyInrRetract_r (n : ℕ) :
    (divisorCechCohomologyInrRetract D n).r =
      TopCat.Hom.cechCohomologyPullback (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr n
        (divisorSheafInrRetract D).r := by
  simp only [divisorCechCohomologyInrRetract, Retract.trans, Retract.map, Retract.ofIso,
    Iso.symm_inv]
  erw [cechCohomologyPushforwardIsoOfSheaf_hom]
  refine (TopCat.Hom.cechCohomologyPullback_naturality
    (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr n
    (divisorSheafInrRetract D).r (𝟙 _) (divisorSheafInrRetract D).r (𝟙 _) (by simp)).trans ?_
  rw [(cechCohomology (TopCat.of Y) (ModuleCat.{0} ℂ) n).map_id, Category.comp_id]

/-- Extension from an empty right summand is zero in every degree. -/
@[simp]
theorem divisorCechCohomologyInrRetract_i_of_isEmpty [IsEmpty Y] (n : ℕ) :
    (divisorCechCohomologyInrRetract D n).i = 0 :=
  (isZero_cechCohomology_obj_of_isEmpty (TopCat.of Y) (ModuleCat.{0} ℂ) n
    (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj).eq_of_src _ _

/-- Restriction to an empty right summand is zero in every degree. -/
@[simp]
theorem divisorCechCohomologyInrRetract_r_of_isEmpty [IsEmpty Y] (n : ℕ) :
    (divisorCechCohomologyInrRetract D n).r = 0 :=
  (isZero_cechCohomology_obj_of_isEmpty (TopCat.of Y) (ModuleCat.{0} ℂ) n
    (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj).eq_of_tgt _ _

variable {D} {E : WeilDivisor (X ⊕ Y)}

/-- The split injection on Čech cohomology is natural under divisor inclusions. -/
theorem divisorCechCohomologyInrRetract_i_naturality (h : D ≤ E) (n : ℕ) :
    divisorCechCohomologyMapOfLE h n ∘ₗ (divisorCechCohomologyInrRetract D n).i.hom =
      (divisorCechCohomologyInrRetract E n).i.hom ∘ₗ
        divisorCechCohomologyMapOfLE (WeilDivisor.pullback_mono Sum.inr_injective h) n := by
  rw [divisorCechCohomologyMapOfLE_def, divisorCechCohomologyMapOfLE_def,
    ← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
  apply congrArg ModuleCat.Hom.hom
  erw [divisorCechCohomologyInrRetract_i, divisorCechCohomologyInrRetract_i, Category.assoc,
    ← Functor.map_comp, divisorSheafInrRetract_i_naturality, Functor.map_comp,
    Iso.inv_comp_eq, ← Category.assoc, ← cechCohomologyPushforwardIsoOfSheaf_naturality]
  erw [Category.assoc, Iso.hom_inv_id_assoc]
  -- The point of the canonical binary cofan is the topological sum.
  rfl

/-- The Čech retraction is natural under divisor inclusions. -/
theorem divisorCechCohomologyInrRetract_r_naturality (h : D ≤ E) (n : ℕ) :
    (divisorCechCohomologyInrRetract E n).r.hom ∘ₗ divisorCechCohomologyMapOfLE h n =
      divisorCechCohomologyMapOfLE (WeilDivisor.pullback_mono Sum.inr_injective h) n ∘ₗ
      (divisorCechCohomologyInrRetract D n).r.hom := by
  rw [divisorCechCohomologyMapOfLE_def, divisorCechCohomologyMapOfLE_def,
    ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, divisorCechCohomologyInrRetract_r,
    divisorCechCohomologyInrRetract_r]
  exact congrArg ModuleCat.Hom.hom
    (TopCat.Hom.cechCohomologyPullback_naturality
      (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr n _ _ _ _
      (divisorSheafInrRetract_r_naturality h))

/-- If `D` misses the right summand, the cohomology of its structure sheaf splits off. -/
def holomorphicCechCohomologyInrRetract (hD : ∀ y, D (.inr y) = 0) (n : ℕ) :
    Retract ((cechCohomology (TopCat.of Y) (ModuleCat.{0} ℂ) n).obj
      (holomorphicStructureSheafModules 𝓘(ℂ) Y).obj) (divisorCechCohomology D n) :=
  (Retract.ofIso (divisorCechCohomologyZeroIso Y n).symm).trans
    ((Retract.ofIso (eqToIso
      (congrArg (fun E ↦ divisorCechCohomology E n)
        (WeilDivisor.pullback_eq_zero_of_eq_zero Sum.inr_injective hD)).symm)).trans
      (divisorCechCohomologyInrRetract D n))

/-- The inclusion first identifies structure-sheaf cohomology with zero-divisor cohomology,
then uses the inclusion for the restricted divisor. -/
theorem holomorphicCechCohomologyInrRetract_i (hD : ∀ y, D (.inr y) = 0) (n : ℕ) :
    (holomorphicCechCohomologyInrRetract hD n).i =
      (divisorCechCohomologyZeroIso Y n).inv ≫
        eqToHom (congrArg (fun E ↦ divisorCechCohomology E n)
          (WeilDivisor.pullback_eq_zero_of_eq_zero Sum.inr_injective hD)).symm ≫
          (divisorCechCohomologyInrRetract D n).i := by
  simp only [holomorphicCechCohomologyInrRetract, Retract.trans_i, Retract.ofIso, Iso.symm_hom,
    eqToIso.hom]

/-- The retraction restricts to the right summand and identifies its zero-divisor
cohomology with structure-sheaf cohomology. -/
theorem holomorphicCechCohomologyInrRetract_r (hD : ∀ y, D (.inr y) = 0) (n : ℕ) :
    (holomorphicCechCohomologyInrRetract hD n).r =
      (divisorCechCohomologyInrRetract D n).r ≫
        eqToHom (congrArg (fun E ↦ divisorCechCohomology E n)
          (WeilDivisor.pullback_eq_zero_of_eq_zero Sum.inr_injective hD)) ≫
          (divisorCechCohomologyZeroIso Y n).hom := by
  simp only [holomorphicCechCohomologyInrRetract, Retract.trans_r, Retract.ofIso, Iso.symm_inv,
    eqToIso.inv, Category.assoc]

/-- The image of first cohomology from the missed summand has dimension equal to
its analytic genus. -/
@[simp]
theorem finrank_range_holomorphicCechCohomologyInrRetract (hD : ∀ y, D (.inr y) = 0) :
    Module.finrank ℂ (holomorphicCechCohomologyInrRetract hD 1).i.hom.range = analyticGenus Y := by
  rw [analyticGenus_def]
  exact LinearMap.finrank_range_of_inj
    ((ModuleCat.mono_iff_injective (holomorphicCechCohomologyInrRetract hD 1).i).mp inferInstance)

/-- If a divisor misses a summand of positive analytic genus, its first cohomology
is nontrivial. -/
theorem nontrivial_divisorCechCohomology_one_of_inr_eq_zero (hD : ∀ y, D (.inr y) = 0)
    (hY : 0 < analyticGenus Y) : Nontrivial (divisorCechCohomology D 1) := by
  rw [analyticGenus_def] at hY
  have := Module.nontrivial_of_finrank_pos hY
  exact ((ModuleCat.mono_iff_injective (holomorphicCechCohomologyInrRetract hD 1).i).mp
    inferInstance).nontrivial

/-- If the right summand has positive analytic genus, the first cohomology of every
nonnegative multiple of a point divisor on the left summand is nontrivial. -/
theorem nontrivial_divisorCechCohomology_one_nsmul_ofPoint_inl (x : X) (n : ℕ)
    (hY : 0 < analyticGenus Y) :
    Nontrivial (divisorCechCohomology (n • WeilDivisor.ofPoint (Sum.inl x : X ⊕ Y)) 1) := by
  refine nontrivial_divisorCechCohomology_one_of_inr_eq_zero (fun y ↦ ?_) hY
  rw [← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_nsmul,
    WeilDivisor.coeff_ofPoint_of_ne Sum.inr_ne_inl, mul_zero]

end TauCeti.RiemannSurface
