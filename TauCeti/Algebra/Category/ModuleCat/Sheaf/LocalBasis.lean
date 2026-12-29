/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies

/-!
# Local bases of sheaves of modules

Let `M` be a sheaf of modules over a sheaf of commutative rings `R`. A finite family `s` of sections
of `M` over an object `X` is a *local basis* if its restrictions to every object `Y` above `X` form
a basis of the `R(Y)`-module `M(Y)` (`SheafOfModules.IsLocalBasis`). Equivalently, the
morphism from the free sheaf to the restriction `M.over X` defined by `s` is an isomorphism, so that
`M` is finite locally free exactly when it has local bases on a cover
(`SheafOfModules.isFiniteLocallyFree_iff_exists_isLocalBasis`).

On a topological space, `s` is a local basis over an open set `U` exactly when its germs form a
basis of the stalk of `M` at every point of `U`
(`SheafOfModules.isLocalBasis_iff_forall_bijective_stalk`). Given a section `m` over an open
`V ⊆ U`, its coordinates in the stalks come from sections of `R` on a neighbourhood of each point of
`V`. They are unique, so they glue.

Hence the stalks of a finite locally free sheaf are finite free modules
(`SheafOfModules.free_stalk_of_isFiniteLocallyFree`), and to exhibit a local basis it is
enough to exhibit it on stalks. The rings of germs need not be local.

Conversely, a sheaf of modules of finite presentation with free stalks is finite locally free
(`SheafOfModules.isFiniteLocallyFree_iff_forall_free_stalk`). Finite presentation is used through
generators and relations: sections `t k` lifting a basis of the stalk at `x` and generators `s i` of
`M` are combinations of each other near `x`, and finitely many identities between the coefficients
ensure that the germs of the `t k` form a basis.

For local bases with one element on an arbitrary site, over a sheaf of rings which need not be
commutative, see `TauCeti.SheafOfModules.IsInvertible.of_bijective_smul`.

## Main declarations

* `SheafOfModules.IsLocalBasis`: finite local bases, with
  `SheafOfModules.isLocalBasis_iff` and
  `SheafOfModules.isIso_freeHomEquiv_symm_overSectionsEquiv_symm_iff`.
* `SheafOfModules.isFiniteLocallyFree_iff_exists_isLocalBasis` and, on a topological space,
  `SheafOfModules.isFiniteLocallyFree_iff_forall_exists_isLocalBasis`.
* `SheafOfModules.isLocalBasis_iff_forall_bijective_stalk`: the criterion on stalks.
* `SheafOfModules.IsLocalBasis.stalkBasis`: the basis of a stalk given by a local basis.
* `SheafOfModules.finite_stalk_of_isFiniteType`: the stalks of a sheaf of modules of finite type are
  finitely generated.
* `SheafOfModules.isFiniteLocallyFree_iff_forall_free_stalk`: finite local freeness is finite
  presentation with free stalks.

## References

* The Stacks Project, *Sheaves of Modules*, Tag 01C6.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.SheafOfModules

universe u

noncomputable section

namespace SheafOfModules

section Site

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {R : Sheaf J CommRingCat.{u}}
  {M : SheafOfModules.{u} (ringCatSheaf R)}

/-- The linear combinations of a finite family `t` of sections of `M` over `W`, as a linear map
`(I → R(W)) → M(W)`. The definition fixes the module structure of `M(W)` over the commutative ring
`R(W)`, which elaboration otherwise has to find by unification at every use of
`Fintype.linearCombination`. -/
private def sectionsLinearCombination (M : SheafOfModules.{u} (ringCatSheaf R)) {I : Type*}
    [Fintype I] {W : C} (t : I → M.val.obj (op W)) :
    (I → R.obj.obj (op W)) →ₗ[R.obj.obj (op W)]
      PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op W) :=
  Fintype.linearCombination (R.obj.obj (op W))
    (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op W)) t

private theorem sectionsLinearCombination_apply (M : SheafOfModules.{u} (ringCatSheaf R))
    {I : Type*} [Fintype I] {W : C} (t : I → M.val.obj (op W)) (a : I → R.obj.obj (op W)) :
    sectionsLinearCombination M t a =
      ∑ k, a k • (t k : PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op W)) :=
  Fintype.linearCombination_apply ..

variable (M) in
/-- A finite family `s` of sections of `M` over `X` is a **local basis** if, for every `f : Y ⟶ X`,
the restrictions of the `s i` along `f` form a basis of the `R(Y)`-module `M(Y)`: the map
`(I → R(Y)) → M(Y)` sending `c` to `∑ i, c i • s i` is bijective. -/
def IsLocalBasis {X : C} {I : Type*} [Fintype I] (s : I → M.val.obj (op X)) : Prop :=
  ∀ ⦃Y : C⦄ (f : Y ⟶ X), Function.Bijective (Fintype.linearCombination (R.obj.obj (op Y))
    (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op Y)) fun k ↦ M.val.map f.op (s k))

/-- The defining property of a local basis: over every object above `X`, the restrictions of the
sections form a basis. -/
theorem isLocalBasis_iff {X : C} {I : Type*} [Fintype I] {s : I → M.val.obj (op X)} :
    IsLocalBasis M s ↔ ∀ ⦃Y : C⦄ (f : Y ⟶ X),
      Function.Bijective (Fintype.linearCombination (R.obj.obj (op Y))
        (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op Y))
        fun k ↦ M.val.map f.op (s k)) :=
  .rfl

/-- The restriction of a local basis is a local basis. -/
theorem IsLocalBasis.map {X Y : C} {I : Type*} [Fintype I] {s : I → M.val.obj (op X)}
    (hs : IsLocalBasis M s) (g : Y ⟶ X) :
    IsLocalBasis (X := Y) M fun k ↦ M.val.map g.op (s k) := isLocalBasis_iff.mpr fun Z f ↦ by
  have h (k : I) : M.val.map (f ≫ g).op (s k) = M.val.map f.op (M.val.map g.op (s k)) :=
    M.val.map_comp_apply g.op f.op (s k)
  have h' := isLocalBasis_iff.mp hs (f ≫ g)
  simp only [h] at h'
  exact h'

private theorem IsLocalBasis.bijective_sectionsLinearCombination {X Y : C} {I : Type*} [Fintype I]
    {s : I → M.val.obj (op X)} (hs : IsLocalBasis M s) (f : Y ⟶ X) :
    Function.Bijective (sectionsLinearCombination (W := Y) M fun k ↦ M.val.map f.op (s k)) := by
  unfold sectionsLinearCombination
  exact isLocalBasis_iff.mp hs f

variable [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A family of sections of `M` over `X` is a local basis exactly when the morphism from the free
sheaf to `M.over X` which it defines is an isomorphism. -/
theorem isIso_freeHomEquiv_symm_overSectionsEquiv_symm_iff {X : C} {I : Type u} [Fintype I]
    (s : I → M.val.obj (op X)) :
    IsIso ((M.over X).freeHomEquiv.symm fun k ↦ (M.overSectionsEquiv X).symm (s k)) ↔
      IsLocalBasis M s := by
  have h (Y : Over X) : (fun k ↦ ((M.overSectionsEquiv X).symm (s k)).eval (op Y)) =
      fun k ↦ M.val.map Y.hom.op (s k) :=
    funext fun k ↦ M.overSectionsEquiv_symm_apply_eval X (s k) Y
  -- The sections of `R.over X` and `M.over X` over `Y`, and the action of the former on the latter,
  -- are by definition those of `R` and `M` over `Y.left`. So `hb` is stated over `R`, and `exact`
  -- applies it to the slice.
  have hb (Y : Over X) := iff_of_eq (congrArg (fun t : I → M.val.obj (op Y.left) ↦
    Function.Bijective (Fintype.linearCombination (R.obj.obj (op Y.left))
      (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op Y.left)) t)) (h Y))
  exact (isIso_freeHomEquiv_symm_iff (R := R.over X) (M := M.over X) _).trans
    ⟨fun h Y f ↦ (hb (Over.mk f)).mp (h (op (Over.mk f))),
      fun h Y ↦ (hb Y.unop).mpr (h Y.unop.hom)⟩

variable (M) in
/-- A sheaf of modules is finite locally free exactly when it has finite local bases on a cover. -/
theorem isFiniteLocallyFree_iff_exists_isLocalBasis [HasPullbacks C] :
    isFiniteLocallyFree (ringCatSheaf R) M ↔
      ∃ (ι : Type u) (X : ι → C) (_ : J.CoversTop X), ∀ i, ∃ (I : Type u) (_ : Fintype I)
        (s : I → M.val.obj (op (X i))), IsLocalBasis M s := by
  rw [isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType]
  constructor
  · rintro ⟨q, hq, hf⟩
    refine ⟨q.I, q.X, q.coversTop, fun i ↦ ?_⟩
    have := hf.isFiniteType i
    let := Fintype.ofFinite (q.generators i).I
    refine ⟨(q.generators i).I, inferInstance,
      fun k ↦ M.overSectionsEquiv _ ((q.generators i).s k),
      (isIso_freeHomEquiv_symm_overSectionsEquiv_symm_iff _).mp ?_⟩
    simpa only [Equiv.symm_apply_apply] using hq.isIso i
  · rintro ⟨ι, X, hX, h⟩
    choose I hI s hs using h
    have hiso i := (isIso_freeHomEquiv_symm_overSectionsEquiv_symm_iff (s i)).mpr (hs i)
    let q : M.LocalGeneratorsData.{u} :=
      { I := ι
        X := X
        coversTop := hX
        generators i :=
          { I := I i
            s k := (M.overSectionsEquiv (X i)).symm (s i k)
            epi := (hiso i).epi_of_iso } }
    exact ⟨q, ⟨hiso⟩, ⟨fun i ↦ ⟨Finite.of_fintype (I i)⟩⟩⟩

end Site

section Stalk

open TopCat.Presheaf

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {M : SheafOfModules.{u} (ringCatSheaf R)}

variable (M) in
/-- A sheaf of modules on a topological space is finite locally free exactly when every point has an
open neighbourhood over which it has a finite local basis. -/
theorem isFiniteLocallyFree_iff_forall_exists_isLocalBasis :
    isFiniteLocallyFree (ringCatSheaf R) M ↔ ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (I : Type u)
      (_ : Fintype I) (s : I → M.val.obj (op U)), IsLocalBasis (C := Opens X) (R := R) M s := by
  rw [isFiniteLocallyFree_iff_exists_isLocalBasis (R := R)]
  constructor
  · rintro ⟨ι, U, hU, h⟩ x
    obtain ⟨i, hx⟩ := ((Opens.coversTop_iff _ _).mp hU).exists_mem x
    exact ⟨U i, hx, h i⟩
  · intro h
    choose U hxU h using h
    exact ⟨X, U, (Opens.coversTop_iff _ _).mpr
      (.mk (top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩)), h⟩

variable {I : Type*} [Fintype I]

/-- The linear combinations of a finite family of elements of the stalk of `M` at `x`. As for
`sectionsLinearCombination`, the definition fixes the module structure for elaboration. -/
private def stalkLinearCombination (M : SheafOfModules.{u} (ringCatSheaf R)) (x : X)
    (t : I → ↑(stalk M.val.presheaf x)) :
    (I → ↑(stalk (C := CommRingCat.{u}) R.obj x)) →ₗ[↑(stalk (C := CommRingCat.{u}) R.obj x)]
      ↑(stalk M.val.presheaf x) :=
  Fintype.linearCombination _ t

private theorem stalkLinearCombination_apply (M : SheafOfModules.{u} (ringCatSheaf R)) (x : X)
    (t : I → ↑(stalk M.val.presheaf x)) (a : I → ↑(stalk (C := CommRingCat.{u}) R.obj x)) :
    stalkLinearCombination M x t a = ∑ k, a k • t k :=
  Fintype.linearCombination_apply ..

variable {U : Opens X} {s : I → M.val.obj (op U)}

/-- Restriction of a linear combination of the restrictions of `s`. -/
private theorem map_sectionsLinearCombination {V W : Opens X} (f : V ⟶ U) (g : W ⟶ V)
    (a : I → R.obj.obj (op V)) :
    M.val.map g.op (sectionsLinearCombination (W := V) M (fun k ↦ M.val.map f.op (s k)) a) =
      sectionsLinearCombination (W := W) M (fun k ↦ M.val.map (g ≫ f).op (s k))
        fun k ↦ R.obj.map g.op (a k) := by
  have h : (fun k ↦ M.val.map g.op (M.val.map f.op (s k))) =
      fun k ↦ M.val.map (g ≫ f).op (s k) :=
    funext fun k ↦ (M.val.map_comp_apply f.op g.op (s k)).symm
  refine Eq.trans ?_ (congrArg (fun t ↦ sectionsLinearCombination (W := W) M t
    fun k ↦ R.obj.map g.op (a k)) h)
  -- `PresheafOfModulesOfCommRing.obj` is by definition `M(V)` with the same scalars, as a module
  -- over `R(V)` rather than over its image in `RingCat`, so the linearity of restriction applies.
  -- The two spellings of `M(V)` keep `rw` from finding the linear combinations.
  exact (congrArg (M.val.map g.op) (sectionsLinearCombination_apply M _ a)).trans <|
    (map_sum (M.val.restrictₛₗ g.op) _ _).trans <|
      (Finset.sum_congr rfl fun _ _ ↦ M.val.map_smul g.op _ _).trans
        (sectionsLinearCombination_apply M _ _).symm

/-- Germs of a linear combination of the restrictions of `s`. -/
private theorem germ_sectionsLinearCombination {V : Opens X} (f : V ⟶ U) (x : X) (hx : x ∈ V)
    (a : I → R.obj.obj (op V)) :
    germ M.val.presheaf V x hx
        (sectionsLinearCombination (W := V) M (fun k ↦ M.val.map f.op (s k)) a) =
      stalkLinearCombination M x (fun k ↦ germ M.val.presheaf U x (f.le hx) (s k))
        fun k ↦ germ R.obj V x hx (a k) := by
  have h : (fun k ↦ germ M.val.presheaf V x hx (M.val.map f.op (s k))) =
      fun k ↦ germ M.val.presheaf U x (f.le hx) (s k) :=
    funext fun k ↦ germ_res_apply M.val.presheaf f x hx (s k)
  refine Eq.trans ?_ (congrArg (fun t ↦ stalkLinearCombination M x t
    fun k ↦ germ R.obj V x hx (a k)) h)
  -- as in `map_sectionsLinearCombination`, the scalars agree by definition
  exact (congrArg (germ M.val.presheaf V x hx) (sectionsLinearCombination_apply M _ a)).trans <|
    (map_sum (germ M.val.presheaf V x hx).hom _ _).trans <|
      (Finset.sum_congr rfl fun _ _ ↦ M.val.germ_smul (R := R.obj) x V hx _ _).trans
        (stalkLinearCombination_apply M x _ _).symm

/-- If the germs of `s` are linearly independent at every point of `U`, then so are the restrictions
of `s` to every smaller open set. -/
private theorem injective_sectionsLinearCombination
    (h : ∀ (x : X) (hx : x ∈ U), Function.Injective
      (stalkLinearCombination M x fun k ↦ germ M.val.presheaf U x hx (s k)))
    {V : Opens X} (f : V ⟶ U) :
    Function.Injective (sectionsLinearCombination (W := V) M fun k ↦ M.val.map f.op (s k)) := by
  intro a b hab
  funext k
  refine section_ext R _ _ _ fun x hx ↦ ?_
  have hk : (fun k ↦ germ R.obj V x hx (a k)) = fun k ↦ germ R.obj V x hx (b k) :=
    h x (f.le hx) (by
      rw [← germ_sectionsLinearCombination f, ← germ_sectionsLinearCombination f, hab])
  exact congrFun hk k

/-- If the germs of `s` generate the stalks, then every section `m` of `M` over `V` is, near each
point of `V`, a linear combination of restrictions of `s`. -/
private theorem exists_sectionsLinearCombination_eq
    (h : ∀ (x : X) (hx : x ∈ U), Function.Surjective
      (stalkLinearCombination M x fun k ↦ germ M.val.presheaf U x hx (s k)))
    {V : Opens X} (f : V ⟶ U) (m : M.val.obj (op V)) (x : X) (hx : x ∈ V) :
    ∃ (W : Opens X) (g : W ⟶ V) (_ : x ∈ W) (a : I → R.obj.obj (op W)),
      sectionsLinearCombination (W := W) M (fun k ↦ M.val.map (g ≫ f).op (s k)) a =
        M.val.map g.op m := by
  obtain ⟨c, hc⟩ := h x (f.le hx) (germ M.val.presheaf V x hx m)
  obtain ⟨V', hV, hxV, a, ha⟩ := exists_le_germ_eq_family R.obj c hx
  obtain rfl : (fun k ↦ germ R.obj V' x hxV (a k)) = c := funext ha
  obtain ⟨W, hxW, i, j, hW⟩ := germ_eq M.val.presheaf x hxV hx _ m
    ((germ_sectionsLinearCombination (homOfLE hV ≫ f) x hxV a).trans hc)
  exact ⟨W, j, hxW, _,
    (map_sectionsLinearCombination (homOfLE hV ≫ f) i a).symm.trans hW⟩

/-- Local coordinates of a section `m` of `M` agree on overlaps, where they are unique. -/
private theorem map_infLELeft_eq_map_infLERight
    (h : ∀ (x : X) (hx : x ∈ U), Function.Injective
      (stalkLinearCombination M x fun k ↦ germ M.val.presheaf U x hx (s k)))
    {V W W' : Opens X} (f : V ⟶ U) (m : M.val.obj (op V)) (g : W ⟶ V) (g' : W' ⟶ V)
    (a : I → R.obj.obj (op W)) (a' : I → R.obj.obj (op W'))
    (ha : sectionsLinearCombination (W := W) M (fun k ↦ M.val.map (g ≫ f).op (s k)) a =
      M.val.map g.op m)
    (ha' : sectionsLinearCombination (W := W') M (fun k ↦ M.val.map (g' ≫ f).op (s k)) a' =
      M.val.map g'.op m) :
    (fun k ↦ R.obj.map (Opens.infLELeft W W').op (a k)) =
      fun k ↦ R.obj.map (Opens.infLERight W W').op (a' k) := by
  refine injective_sectionsLinearCombination h (Opens.infLELeft W W' ≫ g ≫ f) ?_
  have e := (map_sectionsLinearCombination (M := M) (s := s) (g ≫ f)
    (Opens.infLELeft W W') a).symm
  have e' := (map_sectionsLinearCombination (M := M) (s := s) (g' ≫ f)
    (Opens.infLERight W W') a').symm
  rw [ha] at e
  rw [ha'] at e'
  refine e.trans (Eq.trans ?_ e'.symm)
  exact (M.val.map_comp_apply g.op (Opens.infLELeft W W').op m).symm.trans
    (M.val.map_comp_apply g'.op (Opens.infLERight W W').op m)

/-- If the germs of `s` form a basis of the stalk at every point of `U`, then the restrictions of
`s` generate the sections of `M` over every smaller open set: the local coordinates glue. -/
private theorem surjective_sectionsLinearCombination
    (h : ∀ (x : X) (hx : x ∈ U), Function.Bijective
      (stalkLinearCombination M x fun k ↦ germ M.val.presheaf U x hx (s k)))
    {V : Opens X} (f : V ⟶ U) :
    Function.Surjective (sectionsLinearCombination (W := V) M fun k ↦ M.val.map f.op (s k)) := by
  intro m
  choose W g hxW a ha using fun x : V ↦
    exists_sectionsLinearCombination_eq (fun x hx ↦ (h x hx).2) f m x x.property
  have hcov : V ≤ ⨆ x, W x := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  have hglue (k : I) := TopCat.Sheaf.existsUnique_gluing' R W V g hcov (fun x ↦ a x k)
    fun x y ↦ congrFun (map_infLELeft_eq_map_infLERight (fun x hx ↦ (h x hx).1) f m (g x) (g y)
      (a x) (a y) (ha x) (ha y)) k
  choose b hb _ using hglue
  refine ⟨b, TopCat.Sheaf.eq_of_locally_eq' ⟨M.val.presheaf, M.isSheaf⟩ W V g hcov _ _
    fun x ↦ ?_⟩
  refine (map_sectionsLinearCombination f (g x) b).trans (Eq.trans ?_ (ha x))
  exact congrArg _ (funext fun k ↦ hb k x)

/-- The germs of a local basis over `U` form a basis of the stalk at every point of `U`. -/
private theorem IsLocalBasis.bijective_stalk (hs : IsLocalBasis (C := Opens X) (R := R) M s)
    (x : X) (hx : x ∈ U) :
    Function.Bijective
      (stalkLinearCombination M x fun k ↦ germ M.val.presheaf U x hx (s k)) := by
  have hs' {V : Opens X} (f : V ⟶ U) :=
    IsLocalBasis.bijective_sectionsLinearCombination (C := Opens X) (R := R) hs f
  refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨V, hVU, hxV, a, ha⟩ := exists_le_germ_eq_family R.obj c hx
    obtain rfl : (fun k ↦ germ R.obj V x hxV (a k)) = c := funext ha
    obtain ⟨W, hxW, i, j, hW⟩ := germ_eq M.val.presheaf x hxV hxV _ 0
      ((germ_sectionsLinearCombination (homOfLE hVU) x hxV a).trans
        (hc.trans (map_zero _).symm))
    have h0 : (fun k ↦ R.obj.map i.op (a k)) = 0 := (hs' (i ≫ homOfLE hVU)).1 <|
      (map_sectionsLinearCombination (homOfLE hVU) i a).symm.trans
        ((hW.trans (map_zero _)).trans (map_zero _).symm)
    funext k
    exact (germ_res_apply R.obj i x hxW (a k)).symm.trans
      ((congrArg _ (congrFun h0 k)).trans (map_zero _))
  · obtain ⟨V, hVU, hxV, m, rfl⟩ := exists_le_germ_eq M.val.presheaf m hx
    obtain ⟨a, rfl⟩ := (hs' (homOfLE hVU)).2 m
    exact ⟨_, (germ_sectionsLinearCombination (homOfLE hVU) x hxV a).symm⟩

/-- **Local bases are detected on stalks.** A finite family `s` of sections of `M` over an open set
`U` is a local basis exactly when its germs at every point `x` of `U` form a basis of the stalk of
`M` at `x` over the stalk of `R`. -/
theorem isLocalBasis_iff_forall_bijective_stalk :
    IsLocalBasis (C := Opens X) (R := R) M s ↔ ∀ (x : X) (hx : x ∈ U), Function.Bijective
      (Fintype.linearCombination ↑(stalk (C := CommRingCat.{u}) R.obj x)
        fun k ↦ germ M.val.presheaf U x hx (s k)) := by
  -- the two occurrences of `change` fold the private definitions of the linear combinations
  change _ ↔ ∀ (x : X) (hx : x ∈ U), Function.Bijective
    (stalkLinearCombination M x fun k ↦ germ M.val.presheaf U x hx (s k))
  refine ⟨IsLocalBasis.bijective_stalk, fun h ↦
    (isLocalBasis_iff (C := Opens X) (R := R)).mpr fun V f ↦ ?_⟩
  change Function.Bijective (sectionsLinearCombination (W := V) M fun k ↦ M.val.map f.op (s k))
  exact ⟨injective_sectionsLinearCombination (fun x hx ↦ (h x hx).1) f,
    surjective_sectionsLinearCombination h f⟩

/-- The basis of the stalk of `M` at a point `x` of `U` formed by the germs of a local basis over
`U`. -/
def IsLocalBasis.stalkBasis (hs : IsLocalBasis (C := Opens X) (R := R) M s) (x : X) (hx : x ∈ U) :
    Module.Basis I ↑(stalk (C := CommRingCat.{u}) R.obj x) ↑(stalk M.val.presheaf x) :=
  .ofEquivFun (LinearEquiv.ofBijective _
    (isLocalBasis_iff_forall_bijective_stalk.mp hs x hx)).symm

/-- The members of `stalkBasis` are the germs of the local basis. -/
@[simp]
theorem IsLocalBasis.stalkBasis_apply (hs : IsLocalBasis (C := Opens X) (R := R) M s) (x : X)
    (hx : x ∈ U) (k : I) :
    hs.stalkBasis x hx k = germ M.val.presheaf U x hx (s k) := by
  classical
  rw [stalkBasis, Module.Basis.coe_ofEquivFun]
  simp

/-- To exhibit a local basis over `U` it is enough to exhibit bases of the stalks at the points of
`U` whose members are the germs of the given sections. -/
theorem IsLocalBasis.of_basis_stalk
    (b : ∀ x ∈ U, Module.Basis I ↑(stalk (C := CommRingCat.{u}) R.obj x) ↑(stalk M.val.presheaf x))
    (hb : ∀ x hx k, b x hx k = germ M.val.presheaf U x hx (s k)) :
    IsLocalBasis (C := Opens X) (R := R) M s :=
  isLocalBasis_iff_forall_bijective_stalk.mpr fun x hx ↦ by
    have h : ⇑(b x hx).equivFun.symm = Fintype.linearCombination
        ↑(stalk (C := CommRingCat.{u}) R.obj x) fun k ↦ germ M.val.presheaf U x hx (s k) :=
      funext fun c ↦ by
        simp only [Module.Basis.equivFun_symm_apply, Fintype.linearCombination_apply, hb]
    rw [← h]
    exact (b x hx).equivFun.symm.bijective

/-- The stalks of a finite locally free sheaf of modules are free. -/
theorem free_stalk_of_isFiniteLocallyFree (hM : isFiniteLocallyFree (ringCatSheaf R) M) (x : X) :
    Module.Free ↑(stalk (C := CommRingCat.{u}) R.obj x) ↑(stalk M.val.presheaf x) :=
  let ⟨_, hx, _, _, _, hs⟩ := (isFiniteLocallyFree_iff_forall_exists_isLocalBasis M).mp hM x
  .of_basis (IsLocalBasis.stalkBasis hs x hx)

variable (M) in
/-- The stalks of a sheaf of modules of finite type are finitely generated. -/
theorem finite_stalk_of_isFiniteType [hM : M.IsFiniteType] (x : X) :
    Module.Finite ↑(stalk (C := CommRingCat.{u}) R.obj x) ↑(stalk M.val.presheaf x) :=
  let ⟨_, hx, _, _, hs⟩ := isFiniteType_iff_exists_span_germ_eq_top.mp hM x
  ⟨hs x hx ▸ Submodule.fg_span (Set.finite_range _)⟩

section LinearAlgebra

variable {A N I K J : Type*} [CommRing A] [AddCommGroup N] [Module A N] [Fintype I] [Fintype K]
  [DecidableEq K] {m : I → N} {n : K → N} {r : J → I → A} {a : K → I → A} {b : I → K → A}

/-- Let the `m i` be the combinations of the `n k` with coefficients `b i`, and the `n k` those of
the `m i` with coefficients `a k`. If the `n k` are linearly independent, then the matrix `b` kills
every relation between the `m i`, and `a * b = 1`. -/
private theorem linearCombination_eq_of_injective
    (hn : Function.Injective (Fintype.linearCombination A n))
    (hb : ∀ i, m i = Fintype.linearCombination A n (b i))
    (ha : ∀ k, n k = Fintype.linearCombination A m (a k)) :
    (∀ c, Fintype.linearCombination A m c = 0 → Fintype.linearCombination A b c = 0) ∧
      ∀ k, Fintype.linearCombination A b (a k) = Pi.single k 1 := by
  have hcomp (c : I → A) : Fintype.linearCombination A n (Fintype.linearCombination A b c) =
      Fintype.linearCombination A m c := by
    simp only [Fintype.linearCombination_apply A b, Fintype.linearCombination_apply A m, map_sum,
      map_smul, hb]
  refine ⟨fun c hc ↦ hn ?_, fun k ↦ hn ?_⟩
  · rw [hcomp, hc, map_zero]
  · rw [hcomp, ← ha, Fintype.linearCombination_apply_single, one_smul]

/-- Let the relations between the `m i` be spanned by the `r j`, and let the `n k` be the
combinations of the `m i` with coefficients `a k`. If a matrix `b` kills the `r j` and `a * b = 1`,
then the `n k` are linearly independent. -/
private theorem injective_linearCombination_of_span_eq_ker
    (hr : Submodule.span A (Set.range r) = LinearMap.ker (Fintype.linearCombination A m))
    (ha : ∀ k, n k = Fintype.linearCombination A m (a k))
    (hrb : ∀ j, Fintype.linearCombination A b (r j) = 0)
    (hab : ∀ k, Fintype.linearCombination A b (a k) = Pi.single k 1) :
    Function.Injective (Fintype.linearCombination A n) := by
  refine (injective_iff_map_eq_zero _).mpr fun d hd ↦ ?_
  have hker : Fintype.linearCombination A a d ∈ LinearMap.ker (Fintype.linearCombination A m) := by
    rw [LinearMap.mem_ker, ← hd]
    simp only [Fintype.linearCombination_apply A a, Fintype.linearCombination_apply A n, map_sum,
      map_smul, ha]
  have hle : Submodule.span A (Set.range r) ≤ LinearMap.ker (Fintype.linearCombination A b) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hrb)
  have h₀ : Fintype.linearCombination A b (Fintype.linearCombination A a d) = 0 := hle (hr ▸ hker)
  rw [← h₀, Fintype.linearCombination_apply A a, map_sum]
  simp only [map_smul, hab]
  exact pi_eq_sum_univ' d

end LinearAlgebra

/-- An identity between the matrix product of `p` and `q` and the matrix `e`, whose entries are
sections of `R`, holds on germs near `x` if it holds on germs at `x`. -/
private theorem exists_forall_linearCombination_germ_eq {I J K : Type*} [Fintype I] [Finite J]
    [Finite K] {x : X} {U V : Opens X} (hxU : x ∈ U) (hxV : x ∈ V) (p : J → I → R.obj.obj (op U))
    (q : I → K → R.obj.obj (op V)) (e : J → K → R.obj.obj (op V))
    (h : ∀ j, Fintype.linearCombination ↑(stalk (C := CommRingCat.{u}) R.obj x)
      (fun i k ↦ germ R.obj V x hxV (q i k)) (fun i ↦ germ R.obj U x hxU (p j i)) =
        fun k ↦ germ R.obj V x hxV (e j k)) :
    ∃ (W : Opens X) (hWU : W ≤ U) (hWV : W ≤ V), x ∈ W ∧ ∀ y (hy : y ∈ W) j,
      Fintype.linearCombination ↑(stalk (C := CommRingCat.{u}) R.obj y)
        (fun i k ↦ germ R.obj V y (hWV hy) (q i k)) (fun i ↦ germ R.obj U y (hWU hy) (p j i)) =
          fun k ↦ germ R.obj V y (hWV hy) (e j k) := by
  let r (j : J) (k : K) : R.obj.obj (op (U ⊓ V)) :=
    ∑ i, R.obj.map (homOfLE inf_le_left).op (p j i) * R.obj.map (homOfLE inf_le_right).op (q i k)
  have key (y : X) (hy : y ∈ U ⊓ V) (j : J) (k : K) : germ R.obj (U ⊓ V) y hy (r j k) =
      Fintype.linearCombination ↑(stalk (C := CommRingCat.{u}) R.obj y)
        (fun i k ↦ germ R.obj V y hy.2 (q i k)) (fun i ↦ germ R.obj U y hy.1 (p j i)) k := by
    simp [r, Fintype.linearCombination_apply]
  obtain ⟨W, hWU, hWV, hxW, hW⟩ := exists_forall_germ_eq_family R.obj (U := U ⊓ V) ⟨hxU, hxV⟩ hxV
    (fun l : J × K ↦ r l.1 l.2) (fun l ↦ e l.1 l.2) fun l ↦
      (key x _ l.1 l.2).trans (congrFun (h l.1) l.2)
  exact ⟨W, hWU.trans inf_le_left, hWV, hxW, fun y hy j ↦ funext fun k ↦
    (key y (hWU hy) j k).symm.trans (hW y hy (j, k))⟩

/-- **Finitely presented sheaves of modules with free stalks are locally free.** Near a point `x`,
lift a basis of the stalk at `x` to sections; by finite presentation the matrix identities which
make their germs a basis hold on a neighbourhood of `x`. The rings of germs need not be local. -/
theorem isFiniteLocallyFree_of_forall_free_stalk [hM : M.IsFinitePresentation]
    (h : ∀ x : X, Module.Free ↑(stalk (C := CommRingCat.{u}) R.obj x) ↑(stalk M.val.presheaf x)) :
    isFiniteLocallyFree (ringCatSheaf R) M := by
  classical
  refine (isFiniteLocallyFree_iff_forall_exists_isLocalBasis M).mpr fun x ↦ ?_
  obtain ⟨U, hxU, I, J, _, _, s, r, hsr⟩ :=
    isFinitePresentation_iff_exists_span_eq_germRelations.mp hM x
  have := M.finite_stalk_of_isFiniteType x
  let e := Module.Free.chooseBasis ↑(stalk (C := CommRingCat.{u}) R.obj x)
    ↑(stalk M.val.presheaf x)
  -- `t` lifts a basis of the stalk; near `x`, the `s i` and `t k` are combinations of each other
  obtain ⟨V, -, hxV, t, ht⟩ := exists_le_germ_eq_family M.val.presheaf e hxU
  obtain ⟨W₁, hW₁V, hW₁U, hxW₁, b, hb⟩ := PresheafOfModules.exists_forall_germ_eq_linearCombination
    (S := R.obj) x M.val hxV hxU t s fun i ↦ by
      have hspan := e.span_eq
      rw [← funext ht] at hspan
      exact hspan ▸ Submodule.mem_top
  obtain ⟨W₂, hW₂U, hW₂V, hxW₂, a, ha⟩ := PresheafOfModules.exists_forall_germ_eq_linearCombination
    (S := R.obj) x M.val hxU hxV s t fun k ↦ (hsr x hxU).1 ▸ Submodule.mem_top
  -- at `x`, the matrix `b` kills the relations `r` and is a left inverse of `a`
  have hinj : Function.Injective (Fintype.linearCombination ↑(stalk (C := CommRingCat.{u}) R.obj x)
      fun k ↦ germ M.val.presheaf V x hxV (t k)) := by
    rw [funext ht]
    exact e.linearIndependent.fintypeLinearCombination_injective
  obtain ⟨hrx, hax⟩ := linearCombination_eq_of_injective hinj (hb x hxW₁) (ha x hxW₂)
  -- these identities spread out to a neighbourhood of `x`
  obtain ⟨W₃, hW₃U, hW₃, hxW₃, h₃⟩ := exists_forall_linearCombination_germ_eq hxU hxW₁ r b 0
    fun j ↦ (hrx _ (mem_germRelations_iff.mp ((hsr x hxU).2 ▸
      Submodule.subset_span (Set.mem_range_self j)))).trans (funext fun _ ↦ (map_zero _).symm)
  obtain ⟨W₄, hW₄, hW₄', hxW₄, h₄⟩ := exists_forall_linearCombination_germ_eq hxW₂ hxW₁ a b
    (fun k ↦ Pi.single k 1) fun k ↦ (hax k).trans (funext fun l ↦ (germ_pi_single hxW₁ k l).symm)
  have hWV : W₃ ⊓ W₄ ≤ V := inf_le_left.trans (hW₃.trans hW₁V)
  refine ⟨W₃ ⊓ W₄, ⟨hxW₃, hxW₄⟩, _, inferInstance, fun k ↦ M.val.map (homOfLE hWV).op (t k),
    isLocalBasis_iff_forall_bijective_stalk.mpr fun y hy ↦ ?_⟩
  have hty : (fun k ↦ germ M.val.presheaf (W₃ ⊓ W₄) y hy (M.val.map (homOfLE hWV).op (t k))) =
      fun k ↦ germ M.val.presheaf V y (hWV hy) (t k) :=
    funext fun k ↦ germ_res_apply M.val.presheaf (homOfLE hWV) y hy (t k)
  have hsy := hsr y (hW₃U hy.1)
  rw [hty]
  refine ⟨injective_linearCombination_of_span_eq_ker (hsy.2.trans (germRelations_def _ _))
    (ha y (hW₄ hy.2)) (fun j ↦ (h₃ y hy.1 j).trans (funext fun _ ↦ map_zero _))
    fun k ↦ (h₄ y hy.2 k).trans (funext fun l ↦ germ_pi_single (hW₄' hy.2) k l), ?_⟩
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← hsy.1, Submodule.span_le, Set.range_subset_iff]
  exact fun i ↦ ⟨_, (hb y (hW₃ hy.1) i).symm⟩

variable (M) in
/-- A sheaf of modules on a topological space is finite locally free if and only if it is of finite
presentation and its stalks are free. -/
theorem isFiniteLocallyFree_iff_forall_free_stalk :
    isFiniteLocallyFree (ringCatSheaf R) M ↔ M.IsFinitePresentation ∧
      ∀ x : X, Module.Free ↑(stalk (C := CommRingCat.{u}) R.obj x) ↑(stalk M.val.presheaf x) :=
  ⟨fun h ↦ ⟨h.2, M.free_stalk_of_isFiniteLocallyFree h⟩,
    fun ⟨_, h⟩ ↦ isFiniteLocallyFree_of_forall_free_stalk h⟩

end Stalk

end SheafOfModules

end
