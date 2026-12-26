/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Coproduct
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.AtPoint
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Picard representability from constant degree components

For a quasi-compact and quasi-separated morphism, suppose that each test scheme has a
unique Picard section of each degree, pulled back from a chosen section over the base,
and that the pointwise degree is locally constant. Then the relative Picard sheaf is
represented by the integer-indexed coproduct of copies of the base. The chosen sections
over the base need not come from line bundles.

For any such coproduct representation assigning degree `n` to the `n`th inclusion, the
degree of a classifying map at a point is the index of its image summand. A section lies
in degree `n` precisely when its classifying map factors through that summand.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

section PointwiseDegree

variable [QuasiCompact f] [QuasiSeparated f]

/-- For a coproduct representation whose `n`th summand classifies a degree-`n` section,
the fibre degree is the index of the summand containing the image of the test point. -/
@[simp]
theorem relativePicardFppfSheafDegree_homEquiv_sigmaConstOver
    (e : ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy
      (sigmaConstOver (S := S) ℤ))
    (he : ∀ n, e.homEquiv (sigmaConstOverι n) ∈
      (relativePicardDegreeFppfSubfunctor f n).obj (op (Over.mk (𝟙 S))))
    {T : Over S} (g : T ⟶ sigmaConstOver (S := S) ℤ) (x : T.left) :
    dsimp% only [Functor.comp_obj] (relativePicardFppfSheafDegree f (e.homEquiv g) x) =
      sigmaIndex (fun _ : ℤ ↦ S) (g.left x) := by
  obtain ⟨n, y, hy⟩ := sigmaι_jointly_surjective (fun _ : ℤ ↦ S) (g.left x)
  -- Both sections are restrictions of the universal section on the coproduct.
  let deg : (↑(∐ fun _ : ℤ ↦ S) : Type u) → ℤ :=
    relativePicardFppfSheafDegree f (e.homEquiv (𝟙 _))
  have hd {U : Over S} (j : U ⟶ sigmaConstOver (S := S) ℤ) (z : U.left) :
      relativePicardFppfSheafDegree f (e.homEquiv j) z = deg (j.left z) :=
    (congrArg (relativePicardFppfSheafDegree f · z) (e.homEquiv_eq j)).trans
      (relativePicardFppfSheafDegree_map f j.op _ _)
  have hn := (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f _).mp (he n) y
  have hι := (hd (sigmaConstOverι n) y).symm.trans hn
  rw [sigmaConstOverι_left] at hι
  calc
    _ = deg (g.left x) := hd g x
    _ = deg (Sigma.ι (fun _ : ℤ ↦ S) n y) := congrArg deg hy.symm
    _ = n := hι
    _ = _ := (sigmaIndex_ι (fun _ : ℤ ↦ S) n y).symm.trans
      (congrArg (sigmaIndex (fun _ : ℤ ↦ S)) hy)

/-- For a coproduct representation whose `n`th summand classifies a degree-`n` section,
a represented section has degree `n` exactly when its classifying map factors through
the `n`th summand. -/
theorem homEquiv_mem_relativePicardDegreeFppfSubfunctor_iff_of_sigmaConstOver
    (e : ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy
      (sigmaConstOver (S := S) ℤ))
    (he : ∀ n, e.homEquiv (sigmaConstOverι n) ∈
      (relativePicardDegreeFppfSubfunctor f n).obj (op (Over.mk (𝟙 S))))
    {T : Over S} (g : T ⟶ sigmaConstOver (S := S) ℤ) (n : ℤ) :
    e.homEquiv g ∈ (relativePicardDegreeFppfSubfunctor f n).obj (op T) ↔
      g = Over.mkIdTerminal.from T ≫ sigmaConstOverι n := by
  constructor
  · intro hg
    apply eq_comp_sigmaConstOverι_of_range_subset g n
    rintro _ ⟨x, rfl⟩
    have h := (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f _).mp hg x
    rw [relativePicardFppfSheafDegree_homEquiv_sigmaConstOver f e he] at h
    have hm : g.left x ∈ Set.range (Sigma.ι (fun _ : ℤ ↦ S) n) :=
      (sigmaIndex_fiber (fun _ : ℤ ↦ S) n) ▸ h
    obtain ⟨y, hy⟩ := hm
    refine ⟨y, ?_⟩
    rw [sigmaConstOverι_left]
    exact hy
  · rintro rfl
    rw [Functor.RepresentableBy.homEquiv_comp]
    exact (relativePicardDegreeFppfSubfunctor f n).map (Over.mkIdTerminal.from T).op (he n)

end PointwiseDegree

variable (a : ℤ → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))))
variable (ha : ∀ n, a n ∈ (relativePicardDegreeFppfSubfunctor f n).obj (op (Over.mk (𝟙 S))))

include ha in
/-- A family of base sections indexed by `ℤ`, with `a n` of degree `n`, gives an injective
coproduct map on every test scheme. -/
theorem picardSectionCoproductMap_app_injective_of_degree (T : Over S) :
    Function.Injective ((picardSectionCoproductMap f a).app (op T)) := by
  apply picardSectionCoproductMap_app_injective f a _ T
  intro K _ g i j hij
  let t := Over.mkIdTerminal.from (Over.mk g)
  let : Nonempty (Over.mk g).left := inferInstanceAs (Nonempty (Spec (.of K) : Scheme))
  -- Express equality in the underlying sheaf so it can transport degree membership.
  change (relativePicardFppfSheaf f).obj.map t.op (a i) =
    (relativePicardFppfSheaf f).obj.map t.op (a j) at hij
  have hi : (relativePicardFppfSheaf f).obj.map t.op (a i) ∈
      (relativePicardDegreeFppfSubfunctor f i).obj (op (Over.mk g)) :=
    (relativePicardDegreeFppfSubfunctor f i).map t.op (ha i)
  have hj : (relativePicardFppfSheaf f).obj.map t.op (a j) ∈
      (relativePicardDegreeFppfSubfunctor f j).obj (op (Over.mk g)) :=
    (relativePicardDegreeFppfSubfunctor f j).map t.op (ha j)
  rw [hij] at hi
  exact eq_of_mem_relativePicardDegreeFppfSubfunctor_obj f hi hj

variable [QuasiCompact f] [QuasiSeparated f]

variable (hs : ∀ n (T : Over S),
  Subsingleton ((relativePicardDegreeFppfSubfunctor f n).toFunctor.obj (op T)))
variable (hc : ∀ (T : Over S) (σ : (relativePicardFppfSheaf f).obj.obj (op T)),
  IsLocallyConstant (relativePicardFppfSheafDegree f σ))

include ha hs hc in
/-- The coproduct map is fppf-locally surjective if `a n` has degree `n`, each degree
component has at most one section on every test scheme, and pointwise degree is locally
constant on every test scheme. -/
theorem isLocallySurjective_picardSectionCoproductMap :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) (picardSectionCoproductMap f a) := by
  constructor
  intro T σ
  let d : LocallyConstant T.left ℤ := ⟨_, hc T σ⟩
  let V (n : ℤ) : T.left.Opens := (d.fiberClopens n).toOpens
  let c := T.left.openCoverOfIsOpenCover V (IsOpenCover.mk d.iSup_toOpens_fiberClopens)
  let W (n : ℤ) : Over S := Over.mk ((V n).ι ≫ T.hom)
  let j (n : ℤ) : W n ⟶ T := Over.homMk (V n).ι
  have hcover : Sieve.ofArrows W j ∈ (Scheme.fppfTopology.over S) T := by
    apply (Scheme.fppfTopology.ofArrows_mem_over_iff W j).mpr
    exact Scheme.zariskiTopology_le_fppfTopology _ c.mem_grothendieckTopology
  refine (Scheme.fppfTopology.over S).superset_covering ?_ hcover
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨n⟩
  rw [Presheaf.imageSieve_apply]
  let t := Over.mkIdTerminal.from (W n)
  refine ⟨⟨t ≫ sigmaConstOverι n⟩, ?_⟩
  -- Expose the section equality in the image sieve before evaluating the chosen summand.
  change (picardSectionCoproductMap f a).app (op (W n)) ⟨t ≫ sigmaConstOverι n⟩ =
    (relativePicardFppfSheaf f).obj.map (j n).op σ
  rw [picardSectionCoproductMap_app_comp_ι]
  have h₁ := (relativePicardDegreeFppfSubfunctor f n).map t.op (ha n)
  have h₂ : (relativePicardFppfSheaf f).obj.map (j n).op σ ∈
      (relativePicardDegreeFppfSubfunctor f n).obj (op (W n)) := by
    apply (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f _).mpr
    intro y
    rw [relativePicardFppfSheafDegree_map]
    exact LocallyConstant.mem_fiberClopens.mp y.property
  exact congrArg Subtype.val ((hs n (W n)).elim ⟨_, h₁⟩ ⟨_, h₂⟩)

/-- If `a n` has degree `n`, each degree component has at most one section on every test
scheme, and pointwise degree is locally constant, the degree coproduct represents the
relative Picard fppf sheaf. The `n`th summand represents `a n` and its pullbacks. -/
def relativePicardRepresentableByDegreeCoproduct :
    ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy
      (sigmaConstOver (S := S) ℤ) :=
  relativePicardRepresentableByCoproduct f a
    (picardSectionCoproductMap_app_injective_of_degree f a ha)
    (isLocallySurjective_picardSectionCoproductMap f a ha hs hc)

/-- On any test map, the representing equivalence gives the section classified by the
degree coproduct map. -/
theorem relativePicardRepresentableByDegreeCoproduct_homEquiv
    {T : Over S} (g : T ⟶ sigmaConstOver (S := S) ℤ) :
    (relativePicardRepresentableByDegreeCoproduct f a ha hs hc).homEquiv g =
      (picardSectionCoproductMap f a).app (op T) ⟨g⟩ :=
  relativePicardRepresentableByCoproduct_homEquiv f a _ _ g

/-- A map through the degree-`n` summand classifies the pullback of the section `a n`. -/
@[simp↓]
theorem relativePicardRepresentableByDegreeCoproduct_homEquiv_comp_ι
    {T : Over S} (g : T ⟶ Over.mk (𝟙 S)) (n : ℤ) :
    (relativePicardRepresentableByDegreeCoproduct f a ha hs hc).homEquiv
        (g ≫ sigmaConstOverι n) = (relativePicardFppfSheaf f).obj.map g.op (a n) :=
  relativePicardRepresentableByCoproduct_homEquiv_comp_ι f a _ _ g n

/-- The inclusion of the degree-`n` summand classifies the section `a n`. -/
@[simp↓]
theorem relativePicardRepresentableByDegreeCoproduct_homEquiv_ι (n : ℤ) :
    (relativePicardRepresentableByDegreeCoproduct f a ha hs hc).homEquiv (sigmaConstOverι n) =
      a n :=
  relativePicardRepresentableByCoproduct_homEquiv_ι f a _ _ n

/-- A map to the degree coproduct classifies a section of degree `n` exactly when it factors
through the `n`th summand. -/
theorem
    relativePicardRepresentableByDegreeCoproduct_homEquiv_mem_relativePicardDegreeFppfSubfunctor_iff
    {T : Over S} (g : T ⟶ sigmaConstOver (S := S) ℤ) (n : ℤ) :
    (relativePicardRepresentableByDegreeCoproduct f a ha hs hc).homEquiv g ∈
        (relativePicardDegreeFppfSubfunctor f n).obj (op T) ↔
      g = Over.mkIdTerminal.from T ≫ sigmaConstOverι n :=
  homEquiv_mem_relativePicardDegreeFppfSubfunctor_iff_of_sigmaConstOver f _ (fun n ↦ by
    rw [relativePicardRepresentableByDegreeCoproduct_homEquiv_ι]
    exact ha n) g n

end

end TauCeti.AlgebraicGeometry
