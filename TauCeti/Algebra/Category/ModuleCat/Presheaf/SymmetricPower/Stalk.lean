/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.SymmetricPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk

/-!
# Symmetric powers commute with stalks

For a presheaf of modules `M` over a presheaf of commutative rings `R` on a topological space,
the stalk at `x` of the sectionwise symmetric power `Symⁿ M` is the symmetric power
`Symⁿ (M_x)` over the ring stalk `R_x`. The comparison sends the germ of a symmetric tensor `s`
over `U` to the image of `s` under the map of symmetric algebras induced by the germ map
`M(U) → M_x`. No sheaf condition or finite generation hypothesis is needed.

Every symmetric tensor over `R_x` comes from a single neighbourhood, which gives surjectivity.
For injectivity, the sectionwise symmetric algebras form a presheaf of commutative rings, and the
germs of generators induce a map from `Sym (M_x)` to its stalk. This map is a left inverse of the
comparison on germs, so the symmetric algebra commutes with the filtered colimit.

## Main declarations

* `PresheafOfModules.symmetricPowerStalkEquiv`: the stalk of `Symⁿ M` at `x` is `Symⁿ (M_x)`;
* `PresheafOfModules.symmetricPowerStalkEquiv_germ`: its value on the germ of a section;
* `PresheafOfModules.exists_homogeneousSubmoduleMapₛₗ_germSemilinear_eq`: every element of
  `Symⁿ (M_x)` comes from a symmetric tensor over a neighbourhood of `x`;
* `PresheafOfModules.symmetricPowerStalk_germ_hom_ext`: linear maps out of `Symⁿ (M_x)` are
  determined on the images of sections;
* `PresheafOfModules.symmetricPowerStalkEquiv_naturality`: naturality in `M`.

## References

* [The Stacks Project, Lemma 17.21.2](https://stacks.math.columbia.edu/tag/01CH).
-/

public section

open CategoryTheory Opposite TopologicalSpace TopCat.Presheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmodule homogeneousSubmoduleMapₛₗ)

universe u

noncomputable section

namespace PresheafOfModules

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
  (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat.{u})) (x : X) (n : ℕ)

private abbrev P := (PresheafOfModulesOfCommRing.symmetricPower n).obj M

/-- The restriction maps of `M`, as semilinear maps over the restriction maps of `R`. -/
private def res {U V : Opens X} (i : U ⟶ V) :
    PresheafOfModulesOfCommRing.obj M (op V) →ₛₗ[(R.map i.op).hom]
      PresheafOfModulesOfCommRing.obj M (op U) :=
  (ModuleCat.semilinearMapAddEquiv (R.map i.op).hom _ _).symm (M.map i.op)

/-- The presheaf of sectionwise symmetric algebras of `M`, as commutative rings. -/
private def symAlg : X.Presheaf CommRingCat.{u} where
  obj U := CommRingCat.of
    (SymmetricAlgebra (R.obj U) (PresheafOfModulesOfCommRing.obj M U))
  map f := CommRingCat.ofHom (SymmetricAlgebra.mapₛₗ
    ((ModuleCat.semilinearMapAddEquiv (R.map f).hom _ _).symm (M.map f)))
  map_id U := by
    ext1
    exact SymmetricAlgebra.mapₛₗ_eq_id (fun r ↦ by simp) (fun m ↦ by simp)
  map_comp f g := by
    ext1
    exact (SymmetricAlgebra.mapₛₗ_comp_mapₛₗ _ _ _ (fun r ↦ by simp)
      (fun m ↦ (M.map_comp_apply f g m).symm)).symm

/-- The scalars of the sectionwise symmetric algebras. -/
private def unitMap : R ⟶ symAlg M where
  app U := CommRingCat.ofHom (algebraMap (R.obj U)
    (SymmetricAlgebra (R.obj U) (PresheafOfModulesOfCommRing.obj M U)))
  naturality _ _ f := by
    ext r
    exact (SymmetricAlgebra.mapₛₗ_algebraMap _ r).symm

/-- The stalk of the sectionwise symmetric algebras, as an algebra over the ring stalk. -/
private abbrev symAlgStalkAlgebra : Algebra ↑(R.stalk x) ↑((symAlg M).stalk x) :=
  ((stalkFunctor CommRingCat x).map (unitMap M)).hom.toAlgebra

attribute [local instance] symAlgStalkAlgebra

private theorem algebraMap_germ (U : Opens X) (hx : x ∈ U) (r : R.obj (op U)) :
    algebraMap ↑(R.stalk x) ↑((symAlg M).stalk x) (R.germ U x hx r) =
      (symAlg M).germ U x hx (algebraMap (R.obj (op U))
        (SymmetricAlgebra (R.obj (op U)) (PresheafOfModulesOfCommRing.obj M (op U))) r) :=
  stalkFunctor_map_germ_apply U x hx (unitMap M) r

/-- The germ of the generator of a section of `M`. -/
private def genSection (U : Opens X) (hx : x ∈ U) : M.obj (op U) →+ ↑((symAlg M).stalk x) :=
  ((symAlg M).germ U x hx).hom.toAddMonoidHom.comp
    (SymmetricAlgebra.ι (R.obj (op U)) (PresheafOfModulesOfCommRing.obj M (op U))).toAddMonoidHom

private theorem genSection_res {U V : Opens X} (i : U ⟶ V) (hx : x ∈ U) (m : M.obj (op V)) :
    genSection M x U hx (M.map i.op m) = genSection M x V (i.le hx) m := by
  change (symAlg M).germ U x hx (SymmetricAlgebra.ι _ _ (res M i m)) =
    (symAlg M).germ V x (i.le hx) (SymmetricAlgebra.ι _ _ m)
  rw [← SymmetricAlgebra.mapₛₗ_ι (res M i) m]
  exact (symAlg M).germ_res_apply i x hx (SymmetricAlgebra.ι _ _ m)

private theorem genSection_smul (U : Opens X) (hx : x ∈ U) (r : R.obj (op U))
    (m : M.obj (op U)) :
    genSection M x U hx (r • m) = R.germ U x hx r • genSection M x U hx m := by
  change (symAlg M).germ U x hx (SymmetricAlgebra.ι _ _ (r • m)) =
    R.germ U x hx r • (symAlg M).germ U x hx (SymmetricAlgebra.ι _ _ m)
  rw [map_smul, Algebra.smul_def, Algebra.smul_def, algebraMap_germ]
  exact ((symAlg M).germ U x hx).hom.map_mul _ _

/-- The germs of the generators of the sectionwise symmetric algebras. -/
private def gen : ↑(stalk M.presheaf x) →ₗ[R.stalk x] ↑((symAlg M).stalk x) :=
  M.stalkLiftCommRing x (genSection M x) (genSection_res M x) (genSection_smul M x)

private theorem gen_germ (U : Opens X) (hx : x ∈ U) (m : M.obj (op U)) :
    gen M x (germ M.presheaf U x hx m) = (symAlg M).germ U x hx
      (SymmetricAlgebra.ι (R.obj (op U)) (PresheafOfModulesOfCommRing.obj M (op U)) m) :=
  M.stalkLiftCommRing_germ x _ (genSection_res M x) (genSection_smul M x) U hx m

/-- The map from the symmetric algebra of the stalk to the stalk of the symmetric algebras is a
left inverse of the germ maps of sections. -/
private theorem lift_gen_mapₛₗ_germ (U : Opens X) (hx : x ∈ U)
    (a : SymmetricAlgebra (R.obj (op U)) (PresheafOfModulesOfCommRing.obj M (op U))) :
    SymmetricAlgebra.lift (gen M x) (SymmetricAlgebra.mapₛₗ (M.germSemilinear x U hx) a) =
      (symAlg M).germ U x hx a := by
  have h : (SymmetricAlgebra.lift (gen M x)).toRingHom.comp
      (SymmetricAlgebra.mapₛₗ (M.germSemilinear x U hx)) = ((symAlg M).germ U x hx).hom := by
    refine SymmetricAlgebra.ringHom_ext (RingHom.ext fun r ↦ ?_) fun m ↦ ?_
    · simp only [RingHom.comp_apply, SymmetricAlgebra.mapₛₗ_algebraMap, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.commutes]
      exact algebraMap_germ M x U hx r
    · simp only [RingHom.comp_apply, SymmetricAlgebra.mapₛₗ_ι, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, SymmetricAlgebra.lift_ι_apply, germSemilinear_apply]
      exact gen_germ M x U hx m
  exact RingHom.congr_fun h a

/-- The germ maps of sections are compatible with restriction, on symmetric algebras. -/
private theorem mapₛₗ_germ_mapₛₗ_res {U V : Opens X} (i : U ⟶ V) (hx : x ∈ U)
    (a : SymmetricAlgebra (R.obj (op V)) (PresheafOfModulesOfCommRing.obj M (op V))) :
    SymmetricAlgebra.mapₛₗ (M.germSemilinear x U hx) (SymmetricAlgebra.mapₛₗ (res M i) a) =
      SymmetricAlgebra.mapₛₗ (M.germSemilinear x V (i.le hx)) a :=
  RingHom.congr_fun (SymmetricAlgebra.mapₛₗ_comp_mapₛₗ (res M i) (M.germSemilinear x U hx)
    (M.germSemilinear x V (i.le hx)) (fun r ↦ R.germ_res_apply i x hx r)
    (fun m ↦ (M.germSemilinear_apply x U hx _).trans
      ((TopCat.Presheaf.germ_res_apply M.presheaf i x hx m).trans
        (M.germSemilinear_apply x V (i.le hx) m).symm))) a

private def comparisonSection (U : Opens X) (hx : x ∈ U) :
    (P M n).obj (op U) →+ homogeneousSubmodule (R.stalk x) ↑(stalk M.presheaf x) n :=
  (homogeneousSubmoduleMapₛₗ (M.germSemilinear x U hx) n).toAddMonoidHom

private theorem comparisonSection_res {U V : Opens X} (i : U ⟶ V) (hx : x ∈ U)
    (t : (P M n).obj (op V)) :
    comparisonSection M x n U hx ((P M n).map i.op t) =
      comparisonSection M x n V (i.le hx) t :=
  Subtype.ext <| ((TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply _ n _).trans
    (congrArg (SymmetricAlgebra.mapₛₗ (M.germSemilinear x U hx))
      (PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply n M i.op t))).trans
        ((mapₛₗ_germ_mapₛₗ_res M x i hx t.val).trans
          (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply _ n t).symm)

private theorem comparisonSection_smul (U : Opens X) (hx : x ∈ U) (r : R.obj (op U))
    (t : (P M n).obj (op U)) :
    comparisonSection M x n U hx (r • t) = R.germ U x hx r • comparisonSection M x n U hx t :=
  (homogeneousSubmoduleMapₛₗ (M.germSemilinear x U hx) n).map_smulₛₗ r t

/-- The canonical linear map from the stalk of a sectionwise symmetric power to the symmetric
power of the stalk, over the ring stalk: the germ of a symmetric tensor `s` over `U` goes to the
image of `s` under the map of symmetric algebras induced by the germ map of `M` on `U`. -/
def symmetricPowerStalkComparison :
    ↑(stalk ((PresheafOfModulesOfCommRing.symmetricPower n).obj M).presheaf x) →ₗ[R.stalk x]
      homogeneousSubmodule (R.stalk x) ↑(stalk M.presheaf x) n :=
  (P M n).stalkLiftCommRing x (comparisonSection M x n) (comparisonSection_res M x n)
    (comparisonSection_smul M x n)

/-- The symmetric stalk comparison sends the germ of a symmetric tensor to its image under the
germ map. -/
@[simp]
theorem symmetricPowerStalkComparison_germ (U : Opens X) (hx : x ∈ U)
    (t : ((PresheafOfModulesOfCommRing.symmetricPower n).obj M).obj (op U)) :
    dsimp% only [presheaf_obj_coe, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (symmetricPowerStalkComparison M x n
        (germ ((PresheafOfModulesOfCommRing.symmetricPower n).obj M).presheaf U x hx t) =
      homogeneousSubmoduleMapₛₗ (M.germSemilinear x U hx) n t) :=
  (P M n).stalkLiftCommRing_germ x _ (comparisonSection_res M x n)
    (comparisonSection_smul M x n) U hx t

/-- Every element of a homogeneous piece of `Sym (M_x)` is the image of a homogeneous section of
the sectionwise symmetric algebra over some neighbourhood of `x`. -/
private theorem exists_mapₛₗ_germSemilinear_eq {i : ℕ}
    {v : SymmetricAlgebra (R.stalk x) ↑(stalk M.presheaf x)}
    (hv : v ∈ homogeneousSubmodule (R.stalk x) ↑(stalk M.presheaf x) i) :
    ∃ (U : Opens X) (hx : x ∈ U)
      (t : homogeneousSubmodule (R.obj (op U)) (PresheafOfModulesOfCommRing.obj M (op U)) i),
      SymmetricAlgebra.mapₛₗ (M.germSemilinear x U hx) t.val = v := by
  induction hv using Submodule.pow_induction_on_left' with
  | algebraMap a =>
      obtain ⟨U, hx, r, rfl⟩ := R.exists_germ_eq a
      refine ⟨U, hx, ⟨algebraMap _ _ r, ?_⟩, SymmetricAlgebra.mapₛₗ_algebraMap _ r⟩
      exact SetLike.algebraMap_mem_graded _ r
  | add v w i _ _ ihv ihw =>
      obtain ⟨U, hxU, t, rfl⟩ := ihv
      obtain ⟨V, hxV, t', rfl⟩ := ihw
      let a : U ⊓ V ⟶ U := homOfLE inf_le_left
      let b : U ⊓ V ⟶ V := homOfLE inf_le_right
      refine ⟨U ⊓ V, ⟨hxU, hxV⟩, ⟨SymmetricAlgebra.mapₛₗ (res M a) t.val +
        SymmetricAlgebra.mapₛₗ (res M b) t'.val, add_mem
          (TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _ t.property)
          (TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule _ t'.property)⟩, ?_⟩
      rw [map_add]
      exact congrArg₂ (· + ·) (mapₛₗ_germ_mapₛₗ_res M x a ⟨hxU, hxV⟩ t.val)
        (mapₛₗ_germ_mapₛₗ_res M x b ⟨hxU, hxV⟩ t'.val)
  | mem_mul m hm i v _ ih =>
      obtain ⟨m, rfl⟩ := hm
      obtain ⟨U, hxU, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
      obtain ⟨V, hxV, t, rfl⟩ := ih
      let a : U ⊓ V ⟶ U := homOfLE inf_le_left
      let b : U ⊓ V ⟶ V := homOfLE inf_le_right
      refine ⟨U ⊓ V, ⟨hxU, hxV⟩, ⟨SymmetricAlgebra.ι _ _ (res M a m) *
        SymmetricAlgebra.mapₛₗ (res M b) t.val, ?_⟩, ?_⟩
      · have h := SetLike.mul_mem_graded
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ (res M a m))
          (TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule (res M b) t.property)
        rwa [Nat.add_comm] at h
      · have hm : SymmetricAlgebra.mapₛₗ (M.germSemilinear x (U ⊓ V) ⟨hxU, hxV⟩)
            (SymmetricAlgebra.ι _ _ (res M a m)) =
              SymmetricAlgebra.ι _ _ (germ M.presheaf U x hxU m) :=
          (SymmetricAlgebra.mapₛₗ_ι _ _).trans (congrArg (SymmetricAlgebra.ι _ _)
            ((M.germSemilinear_apply x _ _ _).trans
              (TopCat.Presheaf.germ_res_apply M.presheaf a x _ m)))
        exact (map_mul _ _ _).trans
          (congrArg₂ (· * ·) hm (mapₛₗ_germ_mapₛₗ_res M x b ⟨hxU, hxV⟩ t.val))

/-- Every symmetric tensor of the stalk `M_x` is the image of a symmetric tensor over some
neighbourhood of `x` under the germ map. -/
theorem exists_homogeneousSubmoduleMapₛₗ_germSemilinear_eq
    (v : homogeneousSubmodule (R.stalk x) ↑(stalk M.presheaf x) n) :
    ∃ (U : Opens X) (hx : x ∈ U)
      (t : ((PresheafOfModulesOfCommRing.symmetricPower n).obj M).obj (op U)),
      homogeneousSubmoduleMapₛₗ (M.germSemilinear x U hx) n t = v := by
  obtain ⟨U, hx, t, ht⟩ := exists_mapₛₗ_germSemilinear_eq M x v.property
  exact ⟨U, hx, t,
    Subtype.ext ((TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply _ n t).trans ht)⟩

private theorem symmetricPowerStalkComparison_surjective :
    Function.Surjective (symmetricPowerStalkComparison M x n) := by
  intro v
  obtain ⟨U, hx, t, rfl⟩ := exists_homogeneousSubmoduleMapₛₗ_germSemilinear_eq M x n v
  exact ⟨germ (P M n).presheaf U x hx t, symmetricPowerStalkComparison_germ M x n U hx t⟩

/-- A symmetric tensor over `U` whose image under the germ map vanishes has zero germ. -/
private theorem germ_eq_zero (U : Opens X) (hx : x ∈ U) (t : (P M n).obj (op U))
    (ht : homogeneousSubmoduleMapₛₗ (M.germSemilinear x U hx) n t = 0) :
    germ (P M n).presheaf U x hx t = 0 := by
  -- Map the vanishing image into the stalk of the sectionwise symmetric algebras.
  have h : (symAlg M).germ U x hx t.val = (symAlg M).germ U x hx 0 :=
    ((lift_gen_mapₛₗ_germ M x U hx t.val).symm.trans
      ((congrArg (SymmetricAlgebra.lift (gen M x))
        (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply _ n t).symm).trans
          ((congrArg (fun v ↦ SymmetricAlgebra.lift (gen M x) v.val) ht).trans
            (map_zero _)))).trans (map_zero _).symm
  obtain ⟨W, hxW, a, b, hab⟩ := (symAlg M).germ_eq x hx hx _ _ h
  have h0 : (P M n).map a.op t = 0 := Subtype.ext <|
    (PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply n M a.op t).trans
      (hab.trans ((congrArg (fun c : W ⟶ U ↦ (symAlg M).map c.op 0) (Subsingleton.elim b a)).trans
        (map_zero _)))
  exact (germ_res_apply (P M n).presheaf a x hxW t).symm.trans
    ((congrArg (germ (P M n).presheaf W x hxW) h0).trans (map_zero _))

private theorem symmetricPowerStalkComparison_injective :
    Function.Injective (symmetricPowerStalkComparison M x n) := by
  refine (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_
  obtain ⟨U, hx, t, rfl⟩ := exists_germ_eq (P M n).presheaf t
  exact germ_eq_zero M x n U hx t ((symmetricPowerStalkComparison_germ M x n U hx t).symm.trans ht)

/-- Symmetric powers commute with stalks, without a finite generation or sheaf hypothesis:
the stalk at `x` of the sectionwise symmetric power `Symⁿ M` is `Symⁿ (M_x)` over `R_x`. -/
def symmetricPowerStalkEquiv :
    ↑(stalk ((PresheafOfModulesOfCommRing.symmetricPower n).obj M).presheaf x) ≃ₗ[R.stalk x]
      homogeneousSubmodule (R.stalk x) ↑(stalk M.presheaf x) n :=
  LinearEquiv.ofBijective (symmetricPowerStalkComparison M x n)
    ⟨symmetricPowerStalkComparison_injective M x n, symmetricPowerStalkComparison_surjective M x n⟩

/-- The symmetric stalk equivalence is the canonical comparison. -/
@[simp]
theorem symmetricPowerStalkEquiv_apply
    (t : ↑(stalk ((PresheafOfModulesOfCommRing.symmetricPower n).obj M).presheaf x)) :
    symmetricPowerStalkEquiv M x n t = symmetricPowerStalkComparison M x n t := (rfl)

/-- The symmetric stalk equivalence sends the germ of a symmetric tensor to its image under the
germ map. -/
-- Not `@[simp]`: `symmetricPowerStalkEquiv_apply` and `symmetricPowerStalkComparison_germ` give it.
theorem symmetricPowerStalkEquiv_germ (U : Opens X) (hx : x ∈ U)
    (t : ((PresheafOfModulesOfCommRing.symmetricPower n).obj M).obj (op U)) :
    symmetricPowerStalkEquiv M x n
        (germ ((PresheafOfModulesOfCommRing.symmetricPower n).obj M).presheaf U x hx t) =
      homogeneousSubmoduleMapₛₗ (M.germSemilinear x U hx) n t :=
  symmetricPowerStalkComparison_germ M x n U hx t

/-- The inverse symmetric stalk equivalence sends the image of a symmetric tensor over `U` to its
germ. -/
@[simp]
theorem symmetricPowerStalkEquiv_symm_homogeneousSubmoduleMapₛₗ (U : Opens X) (hx : x ∈ U)
    (t : ((PresheafOfModulesOfCommRing.symmetricPower n).obj M).obj (op U)) :
    (symmetricPowerStalkEquiv M x n).symm
        (homogeneousSubmoduleMapₛₗ (M.germSemilinear x U hx) n t) =
      germ ((PresheafOfModulesOfCommRing.symmetricPower n).obj M).presheaf U x hx t :=
  (symmetricPowerStalkEquiv M x n).symm_apply_eq.mpr
    (symmetricPowerStalkEquiv_germ M x n U hx t).symm

/-- Linear maps out of the symmetric power of a stalk agree if they agree on the images of
symmetric tensors over neighbourhoods of `x`. -/
theorem symmetricPowerStalk_germ_hom_ext {T : Type*} [AddCommMonoid T] [Module (R.stalk x) T]
    {f g : homogeneousSubmodule (R.stalk x) ↑(stalk M.presheaf x) n →ₗ[R.stalk x] T}
    (h : ∀ (U : Opens X) (hx : x ∈ U)
      (t : ((PresheafOfModulesOfCommRing.symmetricPower n).obj M).obj (op U)),
      f (homogeneousSubmoduleMapₛₗ (M.germSemilinear x U hx) n t) =
        g (homogeneousSubmoduleMapₛₗ (M.germSemilinear x U hx) n t)) : f = g := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨U, hx, t, rfl⟩ := exists_homogeneousSubmoduleMapₛₗ_germSemilinear_eq M x n v
  exact h U hx t

/-- The symmetric stalk equivalence is natural in the module presheaf. -/
theorem symmetricPowerStalkEquiv_naturality
    {N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat.{u})} (f : M ⟶ N) :
    (symmetricPowerStalkEquiv N x n).toLinearMap ∘ₗ
        stalkMapCommRing x ((PresheafOfModulesOfCommRing.symmetricPower n).map f) =
      homogeneousSubmoduleMapₛₗ (stalkMapCommRing x f) n ∘ₗ
        (symmetricPowerStalkEquiv M x n).toLinearMap := by
  refine LinearMap.ext fun t ↦ ?_
  obtain ⟨U, hx, t, rfl⟩ := exists_germ_eq (P M n).presheaf t
  let g := (PresheafOfModulesOfCommRing.symmetricPower n).map f
  have hg : SymmetricAlgebra.mapₛₗ (N.germSemilinear x U hx) (g.app (op U) t).val =
      SymmetricAlgebra.mapₛₗ (stalkMapCommRing x f)
        (SymmetricAlgebra.mapₛₗ (M.germSemilinear x U hx) t.val) :=
    (congrArg (SymmetricAlgebra.mapₛₗ (N.germSemilinear x U hx))
      (ModuleCat.symmetricPower.coe_map_apply_eq_mapₛₗ (f.app' (op U)) n t)).trans
        (SymmetricAlgebra.mapₛₗ_mapₛₗ_eq (f.app' (op U)).hom (N.germSemilinear x U hx)
          (M.germSemilinear x U hx) (stalkMapCommRing x f) (fun _ ↦ rfl)
          (fun m ↦ (N.germSemilinear_apply x U hx _).trans
            ((stalkMapCommRing_germ x f U hx m).symm.trans
              (congrArg (stalkMapCommRing x f) (M.germSemilinear_apply x U hx m).symm))) t.val)
  refine (congrArg (symmetricPowerStalkComparison N x n) (stalkMapCommRing_germ x g U hx t)).trans
    (((symmetricPowerStalkComparison_germ N x n U hx (g.app (op U) t)).trans ?_).trans
      (congrArg (homogeneousSubmoduleMapₛₗ (stalkMapCommRing x f) n)
        (symmetricPowerStalkComparison_germ M x n U hx t)).symm)
  refine Subtype.ext ((TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply _ n _).trans
    (hg.trans ?_))
  exact (congrArg (SymmetricAlgebra.mapₛₗ (stalkMapCommRing x f))
    (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply _ n t).symm).trans
      (TauCeti.SymmetricAlgebra.coe_homogeneousSubmoduleMapₛₗ_apply _ n _).symm

end PresheafOfModules
