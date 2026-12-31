/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.AtPoint
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.LocallyConstant
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import TauCeti.Topology.LocallyConstant.Basic

/-!
# Local constancy of the relative Picard degree

On a locally Noetherian test scheme, local constancy for the fibre degree of a line bundle
class gives local constancy for its section of the relative Picard sheaf. Over an affine
Noetherian base, line bundles over arbitrary affine test schemes descend to a Noetherian test
scheme of finite type. Fppf local representatives then give local constancy for every
relative Picard section. Restriction to affine opens and base-change compatibility
give local constancy over a locally Noetherian base.

`existsUnique_relativePicardFppfSheaf_degree` characterizes the locally constant degree by
its values on local representatives. Applying it to the image of a presheaf class gives
`exists_locallyConstant_relativePicardFiberDegree`.

## References

* S. L. Kleiman, *The Picard scheme*, proof of Theorem 4.8.
* [The Stacks Project, Lemma 0B9T](https://stacks.math.columbia.edu/tag/0B9T).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]

omit [SmoothOfRelativeDimension 1 f] in
private theorem degree_map_eq_comp {T U : Over S} (g : T ⟶ U)
    (σ : (relativePicardFppfSheaf f).obj.obj (op U)) :
    relativePicardFppfSheafDegree f ((relativePicardFppfSheaf f).obj.map g.op σ) =
      relativePicardFppfSheafDegree f σ ∘ g.left :=
  funext (relativePicardFppfSheafDegree_map f g.op σ)

omit [SmoothOfRelativeDimension 1 f] in
private theorem isLocallyConstant_degree_map {T U : Over S} (g : T ⟶ U)
    (σ : (relativePicardFppfSheaf f).obj.obj (op U))
    (hσ : IsLocallyConstant (relativePicardFppfSheafDegree f σ)) :
    IsLocallyConstant (relativePicardFppfSheafDegree f
      ((relativePicardFppfSheaf f).obj.map g.op σ)) := by
  rw [degree_map_eq_comp]
  exact hσ.comp_continuous g.left.continuous

omit [SmoothOfRelativeDimension 1 f] in
private theorem exists_open_of_degree_map {U T : Over S} (g : U ⟶ T) (hg : IsOpenMap g.left)
    (σ : (relativePicardFppfSheaf f).obj.obj (op T)) (x : U.left)
    (hσ : IsLocallyConstant
      (relativePicardFppfSheafDegree f ((relativePicardFppfSheaf f).obj.map g.op σ))) :
    ∃ s : Set T.left, IsOpen s ∧ g.left x ∈ s ∧
      ∀ y ∈ s, relativePicardFppfSheafDegree f σ y =
        relativePicardFppfSheafDegree f σ (g.left x) := by
  rw [degree_map_eq_comp] at hσ
  exact IsLocallyConstant.exists_open_of_comp_of_isOpenMap g.left _ hg x hσ

private theorem isLocallyConstant_degree_toFppfSheaf_of_isLocallyNoetherian
    {T : Over S} [IsLocallyNoetherian T.left]
    (a : LineBundleClass (pullback T.hom f)) :
    IsLocallyConstant (relativePicardFppfSheafDegree f
      ((relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T) a))) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  convert isLocallyConstant_relativePicardFiberDegree f T (QuotientGroup.mk a) using 1
  funext t
  have h := relativePicardFppfSheafDegree_toFppfSheaf f
    (T := op T) (T.left.fromSpecResidueField t) a
  have ht : (T.left.fromSpecResidueField t) default = t :=
    Scheme.fromSpecResidueField_apply t _
  exact (congrArg (relativePicardFppfSheafDegree f (T := op T) _) ht.symm).trans h

section AffineBase

variable [IsAffine S] [IsNoetherian S]

private theorem isLocallyConstant_degree_toFppfSheaf_of_isAffine
    {T : Over S} [IsAffine T.left] (a : LineBundleClass (pullback T.hom f)) :
    IsLocallyConstant (relativePicardFppfSheafDegree f
      ((relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T) a))) := by
  obtain ⟨U, hUaff, hUft, g, b, hb⟩ := exists_lineBundleClass_pullback_finiteType f T.hom a
  have : IsNoetherian U.left := isNoetherian_of_finiteType U.hom
  let σ := (relativePicardToFppfSheaf f).app (op U) (relativePicardAddPresheafMk f (op U) b)
  have h := isLocallyConstant_degree_map f g σ
    (isLocallyConstant_degree_toFppfSheaf_of_isLocallyNoetherian f b)
  dsimp only [σ] at h
  rwa [relativePicardFppfSheaf_map_toFppfSheaf_mk, hb] at h

private theorem isLocallyConstant_relativePicardFppfSheafDegree_of_isAffine {T : Over S}
    (σ : (relativePicardFppfSheaf f).obj.obj (op T)) :
    IsLocallyConstant (relativePicardFppfSheafDegree f σ) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro t
  obtain ⟨U, g, hg, ⟨u, rfl⟩, a, ha⟩ :=
    exists_relativePicardToFppfSheaf_app_eq_map_and_mem_range f σ t
  obtain ⟨V, hV, hu, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top u)
  let W : Over S := Over.mk (V.ι ≫ U.hom)
  let j : W ⟶ U := Over.homMk V.ι
  let b := LineBundleClass.pullback ((Over.pullback f).map j).left a
  have : IsAffine W.left := hV
  have hb : (relativePicardToFppfSheaf f).app (op W) (relativePicardAddPresheafMk f (op W) b) =
      (relativePicardFppfSheaf f).obj.map (j ≫ g).op σ := by
    dsimp only [b]
    rw [← relativePicardFppfSheaf_map_toFppfSheaf_mk f j a, ha, op_comp, Functor.map_comp_apply]
  have hσ := isLocallyConstant_degree_toFppfSheaf_of_isAffine f b
  rw [hb] at hσ
  let x : V := ⟨u, hu⟩
  have hopen : IsOpenMap (j ≫ g).left := hg.comp V.ι.isOpenMap
  exact exists_open_of_degree_map f (j ≫ g) hopen σ x hσ

end AffineBase

/-- For a smooth proper family of curves over a locally Noetherian base, the pointwise degree
of every section of its relative Picard fppf sheaf is locally constant on the test scheme. -/
theorem isLocallyConstant_relativePicardFppfSheafDegree [IsLocallyNoetherian S] {T : Over S}
    (σ : (relativePicardFppfSheaf f).obj.obj (op T)) :
    IsLocallyConstant (relativePicardFppfSheafDegree f σ) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro t
  obtain ⟨V, hV, ht, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (T.hom t))
  let U := T.hom ⁻¹ᵁ V
  let W : Over (V : Scheme.{u}) := Over.mk (T.hom ∣_ V)
  let j : (Over.map V.ι).obj W ⟶ T :=
    Over.homMk U.ι (morphismRestrict_ι T.hom V).symm
  let σU := (relativePicardFppfSheaf f).obj.map j.op σ
  let e := relativePicardFppfSheafBaseChangeIso f V.ι
  let τ := e.inv.hom.app (op W) σU
  have : IsAffine (V : Scheme) := hV
  have : IsNoetherian (V : Scheme) := ⟨⟩
  have hd := isLocallyConstant_relativePicardFppfSheafDegree_of_isAffine
    (pullback.fst V.ι f) τ
  have hτ : e.hom.hom.app (op W) τ = σU :=
    -- Forgetting the sheaf conditions leaves the components of the isomorphism unchanged.
    Iso.inv_hom_id_app_apply
      ((sheafToPresheaf (Scheme.fppfTopology.over V) AddCommGrpCat.{u + 1}).mapIso e) _ _
  have hdegree : relativePicardFppfSheafDegree f σU =
      relativePicardFppfSheafDegree (pullback.fst V.ι f) τ := by
    rw [← hτ]
    exact funext (relativePicardFppfSheafDegree_baseChangeIso_hom_app f V.ι τ)
  rw [← hdegree] at hd
  exact exists_open_of_degree_map f j U.ι.isOpenMap σ ⟨t, ht⟩ hd

/-- A section of the relative Picard sheaf on any test scheme has a unique locally constant
degree, computed from actual line bundles after restriction. -/
theorem existsUnique_relativePicardFppfSheaf_degree [IsLocallyNoetherian S]
    (T : Over S) (σ : (relativePicardFppfSheaf f).obj.obj (op T)) :
    ∃! d : LocallyConstant T.left ℤ, ∀ (U : Over S) (g : U ⟶ T)
      (a : LineBundleClass (pullback U.hom f)),
      (relativePicardToFppfSheaf f).app (op U) (relativePicardAddPresheafMk f (op U) a) =
        (relativePicardFppfSheaf f).obj.map g.op σ →
      ∀ (K : Type u) [Field K] (ξ : Spec (.of K) ⟶ U.left) (p : Spec (.of K)),
        relativePicardFiberDegree f (T := op U) ξ (QuotientGroup.mk a) = d (g.left (ξ p)) := by
  simp_rw [← relativePicardFppfSheafDegree_eq_iff]
  exact ⟨⟨_, isLocallyConstant_relativePicardFppfSheafDegree f σ⟩, rfl,
    fun _ h ↦ DFunLike.coe_injective h.symm⟩

/-- Over a locally Noetherian base, the fibre degrees of a relative Picard presheaf class
are locally constant even when the test scheme is not locally Noetherian. -/
theorem exists_locallyConstant_relativePicardFiberDegree [IsLocallyNoetherian S]
    (T : Over S) (c : (relativePicardPresheaf f).obj (op T)) :
    ∃ d : LocallyConstant T.left ℤ, ∀ (K : Type u) [Field K] (ξ : Spec (.of K) ⟶ T.left)
      (p : Spec (.of K)), relativePicardFiberDegree f (T := op T) ξ c = d (ξ p) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨d, hd, -⟩ := existsUnique_relativePicardFppfSheaf_degree f T
    ((relativePicardToFppfSheaf f).app (op T) (relativePicardAddPresheafMk f (op T) a))
  exact ⟨d, fun K _ ξ p ↦ by simpa using hd T (𝟙 T) a (by simp) K ξ p⟩

end

end TauCeti.AlgebraicGeometry
