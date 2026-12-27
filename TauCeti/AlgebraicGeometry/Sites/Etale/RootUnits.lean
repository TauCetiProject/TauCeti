/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.MultiplicativeGroup
public import TauCeti.Algebra.Group.Hom.EqPowLocus
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Root units on the small étale site

For a morphism `i : R ⟶ X`, the sheaf of root units consists of a unit on the test
scheme and a unit on its pullback to `R`, whose `n`th power is the restriction of
the first unit. In the ramified norm construction `i` is the branch inclusion and
`n = 2`. The sheaf itself needs neither a closed immersion nor an invertibility
hypothesis on `n`. The kernel of forgetting the root is the direct image of `μ_n`.

Reference: Z. Yun and W. Zhang, [*Shtukas and the Taylor expansion of L-functions
(II)*](https://math.mit.edu/~zyun/GZW_ramified_published.pdf), Appendix A.3.1.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {R X : Scheme.{u}} (i : R ⟶ X)

/-- The sheaf of pairs of units with the prescribed power relation along `i`. -/
def rootUnitsEtale (n : ℕ) : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u} :=
  pullback i.gmEtaleRestrict ((i.smallEtalePushforward AddCommGrpCat).map (powHomEtale R n))

/-- Forget the root coordinate. -/
def rootUnitsEtaleFst (n : ℕ) : i.rootUnitsEtale n ⟶ GmEtale X :=
  pullback.fst _ _

/-- Retain the chosen root along `i`. -/
def rootUnitsEtaleSnd (n : ℕ) :
    i.rootUnitsEtale n ⟶ (i.smallEtalePushforward AddCommGrpCat).obj (GmEtale R) :=
  pullback.snd _ _

/-- The two projections present the root-unit sheaf as a pullback. -/
theorem isPullback_rootUnitsEtale (n : ℕ) :
    IsPullback (i.rootUnitsEtaleFst n) (i.rootUnitsEtaleSnd n) i.gmEtaleRestrict
      ((i.smallEtalePushforward AddCommGrpCat).map (powHomEtale R n)) :=
  IsPullback.of_hasPullback _ _

/-- Restricting the first coordinate equals raising the second coordinate to the `n`th power. -/
@[reassoc]
theorem rootUnitsEtale_condition (n : ℕ) :
    i.rootUnitsEtaleFst n ≫ i.gmEtaleRestrict =
      i.rootUnitsEtaleSnd n ≫ (i.smallEtalePushforward AddCommGrpCat).map (powHomEtale R n) :=
  (i.isPullback_rootUnitsEtale n).w

/-- Forgetting the root has kernel the roots of unity on the pullback to `R`. -/
def rootUnitsEtaleKernelIso (n : ℕ) :
    kernel (i.rootUnitsEtaleFst n) ≅ (i.smallEtalePushforward AddCommGrpCat).obj (muEtale R n) := by
  let F := i.smallEtalePushforward AddCommGrpCat
  let sq := i.isPullback_rootUnitsEtale n
  haveI := isIso_kernel_map_of_isPullback sq
  let h := KernelFork.mapIsLimit _ (isLimitMuEtaleKernelFork R n) F
  exact asIso (kernel.map _ _ _ _ sq.w) ≪≫
    IsLimit.conePointUniqueUpToIso (kernelIsKernel _) h

/-- The root coordinate on the forgetful kernel is the inclusion of roots of unity. -/
@[reassoc (attr := simp)]
theorem rootUnitsEtaleKernelIso_hom_comp (n : ℕ) :
    (i.rootUnitsEtaleKernelIso n).hom ≫
      (i.smallEtalePushforward AddCommGrpCat).map (muToGmEtale R n) =
      kernel.ι (i.rootUnitsEtaleFst n) ≫ i.rootUnitsEtaleSnd n := by
  let F := i.smallEtalePushforward AddCommGrpCat
  let h := KernelFork.mapIsLimit _ (isLimitMuEtaleKernelFork R n) F
  have hι := IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel _) h WalkingParallelPair.zero
  -- The zero component of the mapped kernel fork is the direct image of the inclusion.
  change (IsLimit.conePointUniqueUpToIso (kernelIsKernel _) h).hom ≫
    F.map (muToGmEtale R n) = kernel.ι _ at hι
  rw [rootUnitsEtaleKernelIso, Iso.trans_hom, Category.assoc, hι, asIso_hom, kernel.lift_ι]

private abbrev rootUnitsEtaleEval (V : X.Etale) :=
  sheafToPresheaf (smallEtaleTopology X) AddCommGrpCat ⋙
    (CategoryTheory.evaluation X.Etaleᵒᵖ AddCommGrpCat).obj (op V) ⋙
      CategoryTheory.forget AddCommGrpCat

private theorem isPullback_rootUnitsEtale_eval (n : ℕ) (V : X.Etale) :
    IsPullback ((rootUnitsEtaleEval V).map (i.rootUnitsEtaleFst n))
      ((rootUnitsEtaleEval V).map (i.rootUnitsEtaleSnd n))
      ((rootUnitsEtaleEval V).map i.gmEtaleRestrict)
      ((rootUnitsEtaleEval V).map
        ((i.smallEtalePushforward AddCommGrpCat).map (powHomEtale R n))) :=
  (i.isPullback_rootUnitsEtale n).map (rootUnitsEtaleEval V)

private def rootUnitsEtaleSectionsEquivToSubgroup (n : ℕ) (V : X.Etale) :
    (i.rootUnitsEtale n).obj.obj (op V) ≃
      (Units.map (pullback.fst V.hom i).appTop.hom.toMonoidHom).eqPowLocus (MonoidHom.id _) n := by
  let h := i.isPullback_rootUnitsEtale_eval n V
  let e : Additive Γ(V.left, ⊤)ˣ × Additive Γ((i.smallEtaleBaseChange.obj V).left, ⊤)ˣ ≃
      Γ(V.left, ⊤)ˣ × Γ((i.smallEtaleBaseChange.obj V).left, ⊤)ˣ :=
    Additive.ofMul.symm.prodCongr Additive.ofMul.symm
  refine (PullbackCone.IsLimit.equivPullbackObj h.isLimit).trans
    (Equiv.subtypeEquiv e fun p ↦ ?_)
  rw [MonoidHom.mem_eqPowLocus, MonoidHom.id_apply]
  -- Evaluation followed by forgetting to types applies the component at `op V`.
  -- The product equivalence `e` removes the `Additive` tag in each coordinate.
  change i.gmEtaleRestrict.hom.app (op V) p.1 =
    ((i.smallEtalePushforward AddCommGrpCat).map (powHomEtale R n)).hom.app (op V) p.2 ↔ _
  rw [Functor.sheafPushforwardContinuous_map_hom_app]
  exact (congrArg₂ (· = ·) (i.gmEtaleRestrict_app_apply V p.1)
    (powHomEtale_app_apply R n (i.smallEtaleBaseChange.obj V) p.2)).to_iff.trans
    (Equiv.apply_eq_iff_eq Additive.ofMul)

private theorem rootUnitsEtaleSectionsEquivToSubgroup_fst (n : ℕ) (V : X.Etale)
    (s : (i.rootUnitsEtale n).obj.obj (op V)) :
    (i.rootUnitsEtaleSectionsEquivToSubgroup n V s).val.1 =
      ((i.rootUnitsEtaleFst n).hom.app (op V) s).toMul := by
  -- The coordinate equivalence applies `Additive.toMul`; evaluation gives the component at `op V`.
  exact congrArg Additive.toMul (PullbackCone.IsLimit.equivPullbackObj_apply_fst
    (i.isPullback_rootUnitsEtale_eval n V).isLimit s)

private theorem rootUnitsEtaleSectionsEquivToSubgroup_snd (n : ℕ) (V : X.Etale)
    (s : (i.rootUnitsEtale n).obj.obj (op V)) :
    (i.rootUnitsEtaleSectionsEquivToSubgroup n V s).val.2 =
      ((i.rootUnitsEtaleSnd n).hom.app (op V) s).toMul := by
  -- The coordinate equivalence applies `Additive.toMul`; evaluation gives the component at `op V`.
  exact congrArg Additive.toMul (PullbackCone.IsLimit.equivPullbackObj_apply_snd
    (i.isPullback_rootUnitsEtale_eval n V).isLimit s)

/-- The section group of the root-unit sheaf is the subgroup of compatible pairs, written
additively. -/
def rootUnitsEtaleSectionsEquiv (n : ℕ) (V : X.Etale) :
    (i.rootUnitsEtale n).obj.obj (op V) ≃+ Additive
      ((Units.map (pullback.fst V.hom i).appTop.hom.toMonoidHom).eqPowLocus
        (MonoidHom.id _) n) where
  toEquiv := (i.rootUnitsEtaleSectionsEquivToSubgroup n V).trans Additive.ofMul
  map_add' s t := by
    let e := i.rootUnitsEtaleSectionsEquivToSubgroup n V
    -- Addition in the tagged group is multiplication of compatible pairs.
    change e (s + t) = e s * e t
    apply Subtype.ext
    apply Prod.ext
    -- The subgroup inherits multiplication of each coordinate from the product group.
    · change (e (s + t)).val.1 = (e s).val.1 * (e t).val.1
      simp only [e, rootUnitsEtaleSectionsEquivToSubgroup_fst]
      exact congrArg Additive.toMul
        (map_add (ConcreteCategory.hom ((i.rootUnitsEtaleFst n).hom.app (op V))) s t)
    · change (e (s + t)).val.2 = (e s).val.2 * (e t).val.2
      simp only [e, rootUnitsEtaleSectionsEquivToSubgroup_snd]
      exact congrArg Additive.toMul
        (map_add (ConcreteCategory.hom ((i.rootUnitsEtaleSnd n).hom.app (op V))) s t)

/-- The first coordinate of a section is its image under the forgetful projection. -/
@[simp↓]
theorem rootUnitsEtaleSectionsEquiv_fst (n : ℕ) (V : X.Etale)
    (s : (i.rootUnitsEtale n).obj.obj (op V)) :
    (i.rootUnitsEtaleSectionsEquiv n V s).toMul.val.1 =
      ((i.rootUnitsEtaleFst n).hom.app (op V) s).toMul :=
  i.rootUnitsEtaleSectionsEquivToSubgroup_fst n V s

/-- The second coordinate of a section is its chosen unit on the pullback to `R`. -/
@[simp↓]
theorem rootUnitsEtaleSectionsEquiv_snd (n : ℕ) (V : X.Etale)
    (s : (i.rootUnitsEtale n).obj.obj (op V)) :
    (i.rootUnitsEtaleSectionsEquiv n V s).toMul.val.2 =
      ((i.rootUnitsEtaleSnd n).hom.app (op V) s).toMul :=
  i.rootUnitsEtaleSectionsEquivToSubgroup_snd n V s

/-- The section built from a compatible pair has that pair's first coordinate. -/
@[simp↓]
theorem rootUnitsEtaleFst_app_rootUnitsEtaleSectionsEquiv_symm (n : ℕ) (V : X.Etale)
    (p : Additive
      ((Units.map (pullback.fst V.hom i).appTop.hom.toMonoidHom).eqPowLocus (MonoidHom.id _) n)) :
    (i.rootUnitsEtaleFst n).hom.app (op V) ((i.rootUnitsEtaleSectionsEquiv n V).symm p) =
      Additive.ofMul p.toMul.val.1 := by
  let e := i.rootUnitsEtaleSectionsEquiv n V
  exact congrArg Additive.ofMul ((i.rootUnitsEtaleSectionsEquiv_fst n V (e.symm p)).symm.trans
    (congrArg (fun q ↦ q.toMul.val.1) (e.apply_symm_apply p)))

/-- The section built from a compatible pair has that pair's second coordinate. -/
@[simp↓]
theorem rootUnitsEtaleSnd_app_rootUnitsEtaleSectionsEquiv_symm (n : ℕ) (V : X.Etale)
    (p : Additive
      ((Units.map (pullback.fst V.hom i).appTop.hom.toMonoidHom).eqPowLocus (MonoidHom.id _) n)) :
    (i.rootUnitsEtaleSnd n).hom.app (op V) ((i.rootUnitsEtaleSectionsEquiv n V).symm p) =
      Additive.ofMul p.toMul.val.2 := by
  let e := i.rootUnitsEtaleSectionsEquiv n V
  exact congrArg Additive.ofMul ((i.rootUnitsEtaleSectionsEquiv_snd n V (e.symm p)).symm.trans
    (congrArg (fun q ↦ q.toMul.val.2) (e.apply_symm_apply p)))

/-- Restriction sends a compatible pair to its pullbacks on the test scheme and its base change. -/
def rootUnitsEtaleSectionMap (n : ℕ) {V W : X.Etale} (f : W ⟶ V) :
    (Units.map (pullback.fst V.hom i).appTop.hom.toMonoidHom).eqPowLocus (MonoidHom.id _) n →*
      (Units.map (pullback.fst W.hom i).appTop.hom.toMonoidHom).eqPowLocus (MonoidHom.id _) n :=
  MonoidHom.eqPowLocusProdMap (j := MonoidHom.id _) (j' := MonoidHom.id _)
    (ψ := Units.map (i.smallEtaleBaseChange.map f).left.appTop.hom.toMonoidHom)
    (i.unitsMap_pullback_fst_naturality f) (fun _ ↦ rfl) n

/-- In coordinates, the section restriction map applies the two maps of units. -/
@[simp↓]
theorem rootUnitsEtaleSectionMap_val (n : ℕ) {V W : X.Etale} (f : W ⟶ V)
    (p : (Units.map (pullback.fst V.hom i).appTop.hom.toMonoidHom).eqPowLocus (MonoidHom.id _) n) :
    (i.rootUnitsEtaleSectionMap n f p).val =
      (Units.map f.left.appTop.hom.toMonoidHom p.val.1,
        Units.map (i.smallEtaleBaseChange.map f).left.appTop.hom.toMonoidHom p.val.2) :=
  MonoidHom.coe_eqPowLocusProdMap_apply (j := MonoidHom.id _) (j' := MonoidHom.id _)
    (ψ := Units.map (i.smallEtaleBaseChange.map f).left.appTop.hom.toMonoidHom)
    (i.unitsMap_pullback_fst_naturality f) (fun _ ↦ rfl) n p

/-- The section equivalence intertwines sheaf restriction with restriction of compatible pairs. -/
theorem rootUnitsEtaleSectionsEquiv_map (n : ℕ) {V W : X.Etale} (f : W ⟶ V)
    (s : (i.rootUnitsEtale n).obj.obj (op V)) :
    (i.rootUnitsEtaleSectionsEquiv n W ((i.rootUnitsEtale n).obj.map f.op s)).toMul =
      i.rootUnitsEtaleSectionMap n f (i.rootUnitsEtaleSectionsEquiv n V s).toMul := by
  apply Subtype.ext
  rw [rootUnitsEtaleSectionMap_val]
  apply Prod.ext
  · rw [rootUnitsEtaleSectionsEquiv_fst, rootUnitsEtaleSectionsEquiv_fst]
    have h := NatTrans.naturality_apply (i.rootUnitsEtaleFst n).hom f.op s
    exact congrArg Additive.toMul (h.trans (GmEtale_map_apply X f _))
  · rw [rootUnitsEtaleSectionsEquiv_snd, rootUnitsEtaleSectionsEquiv_snd]
    have h := NatTrans.naturality_apply (i.rootUnitsEtaleSnd n).hom f.op s
    -- Small étale direct image precomposes with the base change functor on test schemes.
    change (i.rootUnitsEtaleSnd n).hom.app (op W) ((i.rootUnitsEtale n).obj.map f.op s) =
      (GmEtale R).obj.map (i.smallEtaleBaseChange.map f).op
        ((i.rootUnitsEtaleSnd n).hom.app (op V) s) at h
    exact congrArg Additive.toMul (h.trans (GmEtale_map_apply R (i.smallEtaleBaseChange.map f) _))

end AlgebraicGeometry.Scheme.Hom
