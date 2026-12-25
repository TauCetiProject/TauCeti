/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy

import TauCeti.Data.Fin.SuccAbove

/-!
# Homotopies between maps of Čech nerves, and maps into a Čech nerve

Let `F G : f ⟶ g` be two morphisms of arrows with the same component `F.right = G.right` on the
targets. The induced maps of Čech nerves `Arrow.mapCechNerve F` and `Arrow.mapCechNerve G` are
simplicially homotopic. In degree `n` the `i`-th component of the homotopy
`f.cechNerve _⦋n⦌ ⟶ g.cechNerve _⦋n + 1⦌` repeats the `i`-th factor of the wide pullback and
applies `F.left` to the factors in positions `≤ i` and `G.left` to the others.

Applied to the Čech nerve of a family of objects over a terminal object, this says that the map
induced on Čech nerves by a refinement of covers does not depend on the chosen refinement map, up
to homotopy. This is the input for `TauCeti.CategoryTheory.cechComplexMapHomotopy`, which shows
that the maps induced on Čech complexes by two refinement maps are homotopic.

The simplices of `cechNerveTerminalFrom U`, the Čech nerve of `U ⟶ ⊤_ C` with `⦋n⦌ ↦ Uⁿ⁺¹`, are
determined by their vertices, and every family of vertices is the family of vertices of a simplex
(`CategoryTheory.cechNerveTerminalFrom.hom_ext` and `CategoryTheory.cechNerveTerminalFrom.lift`).

For an object `T`, the morphisms from `T` into the Čech nerve of `f` form an augmented simplicial
set over the morphisms `T ⟶ f.right` which lift along `f.hom`. It has an extra degeneracy, which
inserts a chosen lift of the base as a new first factor; this is Mathlib's extra degeneracy of the
Čech nerve of a split epimorphism, `Arrow.AugmentedCechNerve.extraDegeneracy`, with the section
chosen separately over each morphism. For the map from the disjoint union of a family of open sets
and `T` a topological simplex, it shows that the rows of the Čech--singular double complex resolve
the singular chains subordinate to the family.

In degree `0` the Čech nerve of `f` is `f.left` (`CategoryTheory.Arrow.cechNerveZeroIso`), and the
two faces from degree `1` to degree `0` are the self-pullback of its projection to `f.right`
(`CategoryTheory.Arrow.isPullback_cechNerve_δ`). For a functor `F` to a preadditive category, the
projection to `F f.right` vanishes on the last differential of the alternating face map complex of
`F` on the Čech nerve
(`CategoryTheory.Arrow.alternatingFaceMapComplex_cechNerve_d_comp_map_base`).

## Main definitions

* `CategoryTheory.Arrow.mapCechNerveHomotopy`: the simplicial homotopy between
  `Arrow.mapCechNerve F` and `Arrow.mapCechNerve G` for `F.right = G.right`.
* `CategoryTheory.Arrow.augmentedCechNerveMapsFrom`: the morphisms from `T` into the Čech nerve,
  augmented over the morphisms which lift along `f.hom`.
* `CategoryTheory.Arrow.AugmentedCechNerveMapsFrom.extraDegeneracy`: its extra degeneracy.
* `CategoryTheory.cechNerveTerminalFrom.lift`: the simplex of `cechNerveTerminalFrom U` with given
  vertices.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Exercise III.4.4, for the independence of the map induced on Čech cohomology by a refinement
  from the refinement map.
-/

public section

open CategoryTheory Limits Opposite

open scoped Simplicial

universe v u

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C] {f g : Arrow C}
  [∀ n : ℕ, HasWidePullback f.right (fun _ : Fin (n + 1) ↦ f.left) fun _ ↦ f.hom]
  [∀ n : ℕ, HasWidePullback g.right (fun _ : Fin (n + 1) ↦ g.left) fun _ ↦ g.hom]

/-- The `i`-th component `f.cechNerve _⦋n⦌ ⟶ g.cechNerve _⦋n + 1⦌` of the homotopy between
`mapCechNerve F` and `mapCechNerve G`: its `j`-th factor is the `i.predAbove j`-th factor of the
source followed by `F.left` if `j ≤ i` and by `G.left` otherwise. -/
private noncomputable def mapCechNerveHomotopyApp (F G : f ⟶ g) (h : F.right = G.right) {n : ℕ}
    (i : Fin (n + 1)) : f.cechNerve _⦋n⦌ ⟶ g.cechNerve _⦋n + 1⦌ :=
  WidePullback.lift (WidePullback.base _ ≫ F.right)
    (fun j ↦ WidePullback.π _ (i.predAbove j) ≫ if j ≤ i.castSucc then F.left else G.left)
    (fun j ↦ by split_ifs <;> simp [h])

variable (F G : f ⟶ g) (h : F.right = G.right)

@[reassoc (attr := simp)]
private theorem mapCechNerveHomotopyApp_π {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    mapCechNerveHomotopyApp F G h i ≫ WidePullback.π _ j =
      WidePullback.π _ (i.predAbove j) ≫ if j ≤ i.castSucc then F.left else G.left :=
  WidePullback.lift_π _ _ _ _ _

@[reassoc (attr := simp)]
private theorem mapCechNerveHomotopyApp_base {n : ℕ} (i : Fin (n + 1)) :
    mapCechNerveHomotopyApp F G h i ≫ WidePullback.base _ = WidePullback.base _ ≫ F.right :=
  WidePullback.lift_base _ _ _ _

omit [∀ n : ℕ, HasWidePullback g.right (fun _ : Fin (n + 1) ↦ g.left) fun _ ↦ g.hom] in
/-- Two composites `π a ≫ (if p then F.left else G.left)` out of a wide pullback agree when the
factors `a`, `b` and the conditions `p`, `q` do. -/
private theorem π_comp_ite_congr {n : ℕ} {a b : Fin (n + 1)} {p q : Prop} [Decidable p]
    [Decidable q] (hab : a = b) (hpq : p ↔ q) :
    (WidePullback.π (fun _ : Fin (n + 1) ↦ f.hom) a ≫ if p then F.left else G.left) =
      WidePullback.π (fun _ : Fin (n + 1) ↦ f.hom) b ≫ if q then F.left else G.left := by
  subst hab
  simp only [hpq]

/-- Proves an identity between two maps into a Čech nerve built from face maps, degeneracy maps
and `mapCechNerveHomotopyApp`: both sides are compared factor by factor, which reduces the identity
to arithmetic of the indices. -/
local macro "cech_nerve_homotopy_ext" : tactic => `(tactic| (
  apply WidePullback.hom_ext
  · intro k
    simp only [SimplicialObject.δ, SimplicialObject.σ, SimplexCategory.δ, SimplexCategory.σ,
      SimplexCategory.mkHom, cechNerve_map, Quiver.Hom.unop_op, SimplexCategory.Hom.toOrderHom_mk,
      OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.predAboveOrderHom_coe,
      Category.assoc, WidePullback.lift_π, WidePullback.lift_π_assoc, mapCechNerveHomotopyApp_π]
    refine π_comp_ite_congr _ _ ?_ ?_ <;>
      simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def, Fin.val_succAbove, Fin.val_predAbove,
        Fin.val_castSucc, Fin.val_succ] at * <;>
      split_ifs at * <;> omega
  · simp [SimplicialObject.δ, SimplicialObject.σ]))

/-- **Morphisms of arrows with the same target component induce homotopic maps of Čech
nerves.** If `F.right = G.right`, then `Arrow.mapCechNerve F` and `Arrow.mapCechNerve G` are
simplicially homotopic. -/
noncomputable def mapCechNerveHomotopy :
    SimplicialObject.Homotopy (mapCechNerve F) (mapCechNerve G) where
  h i := mapCechNerveHomotopyApp F G h i
  h_zero_comp_δ_zero n := by
    apply WidePullback.hom_ext
    · intro j
      simp [SimplicialObject.δ, SimplexCategory.δ]
    · simp [SimplicialObject.δ, h]
  h_last_comp_δ_last n := by
    apply WidePullback.hom_ext
    · intro j
      simp [SimplicialObject.δ, SimplexCategory.δ, Fin.le_last]
    · simp [SimplicialObject.δ]
  h_succ_comp_δ_castSucc_of_lt i j hij := by cech_nerve_homotopy_ext
  h_succ_comp_δ_castSucc_succ j := by cech_nerve_homotopy_ext
  h_castSucc_comp_δ_succ_of_lt i j hji := by cech_nerve_homotopy_ext
  h_comp_σ_castSucc_of_le i j hij := by cech_nerve_homotopy_ext
  h_comp_σ_succ_of_lt i j hji := by cech_nerve_homotopy_ext

/-- The `j`-th factor of the `i`-th component of `mapCechNerveHomotopy F G h` is the
`i.predAbove j`-th factor of the source followed by `F.left` if `j ≤ i` and by `G.left`
otherwise. -/
@[reassoc (attr := simp)]
theorem mapCechNerveHomotopy_h_π {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (mapCechNerveHomotopy F G h).h i ≫ WidePullback.π _ j =
      WidePullback.π _ (i.predAbove j) ≫ if j ≤ i.castSucc then F.left else G.left :=
  mapCechNerveHomotopyApp_π F G h i j

/-- Every component of `mapCechNerveHomotopy F G h` lies over `F.right = G.right`. -/
@[reassoc (attr := simp)]
theorem mapCechNerveHomotopy_h_base {n : ℕ} (i : Fin (n + 1)) :
    (mapCechNerveHomotopy F G h).h i ≫ WidePullback.base _ = WidePullback.base _ ≫ F.right :=
  mapCechNerveHomotopyApp_base F G h i

end CategoryTheory.Arrow

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C] (f : Arrow C)
  [∀ n : ℕ, HasWidePullback f.right (fun _ : Fin (n + 1) ↦ f.left) fun _ ↦ f.hom]

/-- The `j`-th factor of the `i`-th face of the Čech nerve is the factor `i.succAbove j`. -/
@[reassoc]
theorem cechNerve_δ_comp_π {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    f.cechNerve.δ i ≫ WidePullback.π (fun _ ↦ f.hom) j =
      WidePullback.π (fun _ ↦ f.hom) (i.succAbove j) :=
  WidePullback.lift_π _ _ _ _ _

/-- The faces of the Čech nerve lie over `f.right`. -/
@[reassoc]
theorem cechNerve_δ_comp_base {n : ℕ} (i : Fin (n + 2)) :
    f.cechNerve.δ i ≫ WidePullback.base (fun _ : Fin (n + 1) ↦ f.hom) =
      WidePullback.base (fun _ : Fin (n + 2) ↦ f.hom) :=
  WidePullback.lift_base _ _ _ _

/-- The Čech nerve of `f` is `f.left` in degree `0`, by the projection to the only factor. -/
@[expose, simps]
noncomputable def cechNerveZeroIso : f.cechNerve _⦋0⦌ ≅ f.left where
  hom := WidePullback.π (fun _ : Fin 1 ↦ f.hom) 0
  inv := WidePullback.lift f.hom (fun _ ↦ 𝟙 f.left) (by simp)
  hom_inv_id := WidePullback.hom_ext _ _ _ (Fin.forall_fin_one.2 (by simp)) (by simp)
  inv_hom_id := by simp

/-- The projections of the Čech nerve of an epimorphism to its base are epimorphisms. -/
instance epi_cechNerve_base [Epi f.hom] (n : ℕ) :
    Epi (WidePullback.base (fun _ : Fin (n + 1) ↦ f.hom)) :=
  epi_of_epi_fac (WidePullback.lift_base (fun _ : Fin (n + 1) ↦ f.hom) f.hom
    (fun _ ↦ 𝟙 f.left) (by simp))

/-- The Čech nerve in degree `1` is the self-pullback of the Čech nerve in degree `0` over
`f.right`, with the two face maps as projections. -/
theorem isPullback_cechNerve_δ :
    IsPullback (f.cechNerve.δ (n := 0) 0) (f.cechNerve.δ (n := 0) 1)
      (WidePullback.base fun _ : Fin 1 ↦ f.hom) (WidePullback.base fun _ : Fin 1 ↦ f.hom) := by
  refine ⟨⟨by rw [cechNerve_δ_comp_base, cechNerve_δ_comp_base]⟩,
    ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ WidePullback.lift (s.fst ≫ WidePullback.base fun _ : Fin 1 ↦ f.hom)
        ![s.snd ≫ WidePullback.π (fun _ : Fin 1 ↦ f.hom) 0,
          s.fst ≫ WidePullback.π (fun _ : Fin 1 ↦ f.hom) 0]
        (Fin.forall_fin_two.2 (by simp [s.condition])))
      (fun s ↦ ?_) (fun s ↦ ?_) fun s m h₀ h₁ ↦ ?_⟩⟩
  · refine WidePullback.hom_ext _ _ _ (Fin.forall_fin_one.2 ?_) ?_
    · simp [cechNerve_δ_comp_π]
    · simp [cechNerve_δ_comp_base]
  · refine WidePullback.hom_ext _ _ _ (Fin.forall_fin_one.2 ?_) ?_
    · simp [cechNerve_δ_comp_π]
    · simp [cechNerve_δ_comp_base, s.condition]
  · refine WidePullback.hom_ext _ _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ?_
    · simp [← h₁, cechNerve_δ_comp_π]
    · simp [← h₀, cechNerve_δ_comp_π]
    · simp [← h₀, cechNerve_δ_comp_base]

/-- For any functor `F` to a preadditive category, the composite of the last differential of the
complex `F (Xₙ)` on the Čech nerve `X` of `f` with the projection to `F f.right` vanishes. -/
@[reassoc]
theorem alternatingFaceMapComplex_cechNerve_d_comp_map_base {D : Type*} [Category* D]
    [Preadditive D] [HasZeroObject D] (F : C ⥤ D) :
    ((AlgebraicTopology.alternatingFaceMapComplex D).obj (f.cechNerve ⋙ F)).d 1 0 ≫
      F.map (WidePullback.base fun _ : Fin 1 ↦ f.hom) = 0 := by
  let X := ((SimplicialObject.Augmented.whiskering C D).obj F).obj f.augmentedCechNerve
  have hX : X.hom.app (op ⦋0⦌) = F.map (WidePullback.base fun _ : Fin 1 ↦ f.hom) :=
    Category.comp_id _
  rw [← hX, ← AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_zero]
  exact (ChainComplex.toSingle₀Equiv _ _
    (AlgebraicTopology.AlternatingFaceMapComplex.ε.app X)).property

/-- The morphisms from `T` into the Čech nerve of `f`, augmented over the morphisms
`T ⟶ f.right` which lift along `f.hom`. The augmentation composes with the projection
`WidePullback.base`. -/
@[expose] noncomputable def augmentedCechNerveMapsFrom (T : C) :
    SimplicialObject.Augmented (Type v) where
  left := f.cechNerve ⋙ coyoneda.obj (op T)
  right := {g : T ⟶ f.right // ∃ l : T ⟶ f.left, l ≫ f.hom = g}
  hom :=
    { app n := ↾fun σ ↦ ⟨σ ≫ WidePullback.base _, σ ≫ WidePullback.π _ 0, by simp⟩
      naturality n m θ := by
        ext σ
        simp }

/-- The simplicial operators act on maps into the Čech nerve by postcomposition. -/
@[simp]
theorem augmentedCechNerveMapsFrom_left_map (T : C) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (σ : T ⟶ f.cechNerve.obj n) :
    (f.augmentedCechNerveMapsFrom T).left.map θ σ = σ ≫ f.cechNerve.map θ :=
  (rfl)

/-- The augmentation sends a map into the Čech nerve to its composite with the base.

The source and target of `ConcreteCategory.hom` are given explicitly, as `left.obj n` and
`right`, so that the left-hand side is in simp normal form: elaborated directly they would be
`(𝟭 _).obj left` and `(const.obj right).obj n`, which simp rewrites first. -/
@[simp]
theorem augmentedCechNerveMapsFrom_hom_app_coe (T : C) (n : SimplexCategoryᵒᵖ)
    (σ : T ⟶ f.cechNerve.obj n) :
    Subtype.val (ConcreteCategory.hom (X := (f.augmentedCechNerveMapsFrom T).left.obj n)
      (Y := (f.augmentedCechNerveMapsFrom T).right) ((f.augmentedCechNerveMapsFrom T).hom.app n)
      σ) = σ ≫ WidePullback.base _ :=
  (rfl)

namespace AugmentedCechNerveMapsFrom

variable {f} {T : C}

omit [∀ n : ℕ, HasWidePullback f.right (fun _ : Fin (n + 1) ↦ f.left) fun _ ↦ f.hom] in
/-- A chosen lift along `f.hom` of a morphism which admits one. -/
private noncomputable def lift (g : {g : T ⟶ f.right // ∃ l : T ⟶ f.left, l ≫ f.hom = g}) :
    T ⟶ f.left :=
  g.property.choose

omit [∀ n : ℕ, HasWidePullback f.right (fun _ : Fin (n + 1) ↦ f.left) fun _ ↦ f.hom] in
@[reassoc (attr := simp)]
private theorem lift_comp (g : {g : T ⟶ f.right // ∃ l : T ⟶ f.left, l ≫ f.hom = g}) :
    lift g ≫ f.hom = g.val :=
  g.property.choose_spec

/-- The section of the augmentation in degree `0`: a liftable morphism goes to its chosen lift. -/
private noncomputable def sectionFun (g : {g : T ⟶ f.right // ∃ l : T ⟶ f.left, l ≫ f.hom = g}) :
    T ⟶ f.cechNerve _⦋0⦌ :=
  WidePullback.lift g.val (fun _ ↦ lift g) (by simp)

/-- The extra degeneracy on maps into the Čech nerve: it inserts the chosen lift of the base
as the new `0`-th factor. -/
private noncomputable def sFun {n : ℕ} (σ : T ⟶ f.cechNerve _⦋n⦌) : T ⟶ f.cechNerve _⦋n + 1⦌ :=
  WidePullback.lift (σ ≫ WidePullback.base _)
    (Fin.cases (lift ⟨σ ≫ WidePullback.base _, σ ≫ WidePullback.π _ 0, by simp⟩)
      fun i ↦ σ ≫ WidePullback.π _ i)
    fun i ↦ by cases i using Fin.cases <;> simp

@[reassoc (attr := simp)]
private theorem sectionFun_π (g : {g : T ⟶ f.right // ∃ l : T ⟶ f.left, l ≫ f.hom = g})
    (i : Fin 1) :
    sectionFun g ≫ WidePullback.π _ i = lift g :=
  WidePullback.lift_π _ _ _ _ _

@[reassoc (attr := simp)]
private theorem sectionFun_base (g : {g : T ⟶ f.right // ∃ l : T ⟶ f.left, l ≫ f.hom = g}) :
    sectionFun g ≫ WidePullback.base _ = g.val :=
  WidePullback.lift_base _ _ _ _

@[reassoc (attr := simp)]
private theorem sFun_π_zero {n : ℕ} (σ : T ⟶ f.cechNerve _⦋n⦌) :
    sFun σ ≫ WidePullback.π _ 0 =
      lift ⟨σ ≫ WidePullback.base _, σ ≫ WidePullback.π _ 0, by simp⟩ :=
  WidePullback.lift_π _ _ _ _ _

@[reassoc (attr := simp)]
private theorem sFun_π_succ {n : ℕ} (σ : T ⟶ f.cechNerve _⦋n⦌) (i : Fin (n + 1)) :
    sFun σ ≫ WidePullback.π _ i.succ = σ ≫ WidePullback.π _ i :=
  WidePullback.lift_π _ _ _ _ _

@[reassoc (attr := simp)]
private theorem sFun_base {n : ℕ} (σ : T ⟶ f.cechNerve _⦋n⦌) :
    sFun σ ≫ WidePullback.base _ = σ ≫ WidePullback.base _ :=
  WidePullback.lift_base _ _ _ _

private theorem sFun_zero_comp_δ_one (σ : T ⟶ f.cechNerve _⦋0⦌) :
    sFun σ ≫ f.cechNerve.δ 1 =
      sectionFun ⟨σ ≫ WidePullback.base _, σ ≫ WidePullback.π _ 0, by simp⟩ := by
  apply WidePullback.hom_ext
  · intro j
    fin_cases j
    simp [SimplicialObject.δ, SimplexCategory.δ]
  · simp [SimplicialObject.δ]

private theorem sFun_comp_δ_zero {n : ℕ} (σ : T ⟶ f.cechNerve _⦋n⦌) :
    sFun σ ≫ f.cechNerve.δ 0 = σ := by
  apply WidePullback.hom_ext
  · intro j
    simp [SimplicialObject.δ, SimplexCategory.δ]
  · simp [SimplicialObject.δ]

private theorem sFun_comp_δ_succ {n : ℕ} (i : Fin (n + 2)) (σ : T ⟶ f.cechNerve _⦋n + 1⦌) :
    sFun σ ≫ f.cechNerve.δ i.succ = sFun (σ ≫ f.cechNerve.δ i) := by
  apply WidePullback.hom_ext
  · intro j
    induction j using Fin.cases <;> simp [SimplicialObject.δ, SimplexCategory.δ]
  · simp [SimplicialObject.δ]

private theorem sFun_comp_σ_succ {n : ℕ} (i : Fin (n + 1)) (σ : T ⟶ f.cechNerve _⦋n⦌) :
    sFun σ ≫ f.cechNerve.σ i.succ = sFun (σ ≫ f.cechNerve.σ i) := by
  apply WidePullback.hom_ext
  · intro j
    induction j using Fin.cases <;> simp [SimplicialObject.σ, SimplexCategory.σ]
  · simp [SimplicialObject.σ]

end AugmentedCechNerveMapsFrom

open AugmentedCechNerveMapsFrom in
/-- **Maps into a Čech nerve over liftable maps have an extra degeneracy.** -/
noncomputable def AugmentedCechNerveMapsFrom.extraDegeneracy (T : C) :
    SimplicialObject.Augmented.ExtraDegeneracy (f.augmentedCechNerveMapsFrom T) where
  s' := ↾sectionFun
  s _ := ↾sFun
  -- The simplices of `f.augmentedCechNerveMapsFrom T` are morphisms into the Čech nerve and its
  -- simplicial operators act by postcomposition, so each identity is the corresponding identity
  -- for morphisms into the Čech nerve.
  s'_comp_ε := by
    ext g
    exact Subtype.ext (sectionFun_base g)
  s₀_comp_δ₁ := by
    ext σ
    exact sFun_zero_comp_δ_one σ
  s_comp_δ₀ n := by
    ext σ
    exact sFun_comp_δ_zero σ
  s_comp_δ n i := by
    ext σ
    exact sFun_comp_δ_succ i σ
  s_comp_σ n i := by
    ext σ
    exact sFun_comp_σ_succ i σ

end CategoryTheory.Arrow

namespace CategoryTheory.cechNerveTerminalFrom

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] (U : C)

/-- The `i`-th vertex of a simplex of `cechNerveTerminalFrom U` is its `i`-th factor. -/
@[simp]
theorem map_const_π {m : ℕ} (i : Fin (⦋m⦌.len + 1)) :
    (cechNerveTerminalFrom U).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op ≫
      Pi.π (fun _ : Fin (⦋0⦌.len + 1) ↦ U) 0 = Pi.π (fun _ : Fin (⦋m⦌.len + 1) ↦ U) i := by
  simp [cechNerveTerminalFrom]

/-- Two morphisms into `(cechNerveTerminalFrom U) _⦋m⦌` agree if they have the same vertices. -/
theorem hom_ext {Z : C} {m : ℕ} {a b : Z ⟶ (cechNerveTerminalFrom U) _⦋m⦌}
    (h : ∀ i, a ≫ (cechNerveTerminalFrom U).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op =
      b ≫ (cechNerveTerminalFrom U).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op) : a = b :=
  Pi.hom_ext _ _ fun i ↦ by
    -- The source of `Pi.π` is `(cechNerveTerminalFrom U) _⦋0⦌` only up to unfolding, which
    -- blocks rewriting with associativity, so the composites are reassociated as terms.
    have e := map_const_π U i
    exact (congrArg (a ≫ ·) e.symm).trans <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (h i)).trans <| (Category.assoc _ _ _).trans (congrArg (b ≫ ·) e)

/-- The morphism into `(cechNerveTerminalFrom U) _⦋m⦌` with prescribed vertices `a i`. -/
noncomputable def lift {Z : C} {m : ℕ} (a : Fin (m + 1) → (Z ⟶ (cechNerveTerminalFrom U) _⦋0⦌)) :
    Z ⟶ (cechNerveTerminalFrom U) _⦋m⦌ :=
  Pi.lift fun i ↦ a i ≫ Pi.π (fun _ : Fin 1 ↦ U) 0

/-- The `i`-th vertex of `lift U a` is `a i`. -/
@[reassoc (attr := simp)]
theorem lift_map_const {Z : C} {m : ℕ} (a : Fin (m + 1) → (Z ⟶ (cechNerveTerminalFrom U) _⦋0⦌))
    (i : Fin (m + 1)) :
    lift U a ≫ (cechNerveTerminalFrom U).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op = a i :=
  Pi.hom_ext _ _ fun k ↦ by
    simp [lift, cechNerveTerminalFrom, Fin.fin_one_eq_zero k]

end CategoryTheory.cechNerveTerminalFrom
