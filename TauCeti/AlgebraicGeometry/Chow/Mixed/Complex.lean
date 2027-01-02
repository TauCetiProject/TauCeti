/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Cubical.Complex
public import TauCeti.AlgebraicGeometry.Chow.Mixed.Face
public import TauCeti.AlgebraicGeometry.Chow.Simplicial.Complex
public import TauCeti.AlgebraicTopology.CubicalModule.Simplicial
public import TauCeti.AlgebraicTopology.SimplicialObject.TotalComplex
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# The mixed cycle complex

Let `X` be a scheme locally of finite type over a field. The mixed cycles on the products
`X × □ⁿ × Δᵐ` (`Chow.mixedCycles`) form a cubical abelian group in the direction of the cube, for
every `m`, and these form a simplicial object in the direction of the simplex. Normalizing in the
direction of the cube only, that is, taking the cycles whose faces at `1` vanish, gives a bicomplex
`Chow.mixedCycleBicomplex k X j`, with the cubical boundary `∂□` and the simplicial boundary `∂Δ`.
It is the value of the functor `CubicalModule.simplicialBicomplexFunctor` at this simplicial object.

The **mixed cycle complex** `Chow.mixedCycleComplex k X j` is its total complex. In degree `N` it is
the direct sum of the groups of bidegree `(n, m)` with `n + m = N`, and its differential is
`∂□ + (-1)ⁿ ∂Δ`. The cubical cycle complex and Bloch's cycle complex map to it as the two axes
`m = 0` and `n = 0`, so it is a means of comparing them.

## Main declarations

* `Chow.mixedCubicalCycleModule`: the cubical abelian group of mixed cycles in simplex degree `m`;
* `Chow.mixedCycleModule`: the simplicial object formed by these;
* `Chow.mixedCycleBicomplex` and `Chow.mixedCycleComplex`: the bicomplex and its total complex;
* `Chow.mixedCycleComplex_d_ιTotal_succ_succ_apply`: the signs in the differential;
* `Chow.cubicalAxisι` and `Chow.simplicialAxisι`: the inclusions of the cube axis and of the simplex
  axis, given in each degree by the pullbacks `Chow.cubicalToMixed` and `Chow.simplicialToMixed`
  along the projections from the `0`-simplex and from the `0`-cube;
* `Chow.isIso_cubicalToMixed` and `Chow.isIso_simplicialToMixedColumn`: the cubical cycles are the
  mixed cycles of simplex degree `0`, and Bloch's cycle complex is the column `0` of the bicomplex;
* `Chow.cubicalAxisι_f_zero_eq_simplicialAxisι_f_zero`: the two axes agree in degree zero.

## References

* J. I. Burgos Gil, E. Feliu and Y. Takeda,
  [*On Goncharov's regulator and higher arithmetic Chow groups*](https://arxiv.org/abs/0909.5296),
  §6.4.
* M. Levine, *Bloch's higher Chow groups revisited*, Astérisque 226 (1994), 235–320, §4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AffineSpace
open scoped Simplicial

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k]

/-! ### The simplicial cubical abelian group of mixed cycles -/

/-- The **cubical abelian group of mixed cycles** in simplex degree `m`, for a scheme `X` locally of
finite type over a field, in dimension grading `j`: its `n`-cubes are the mixed cycles of cube
degree `n` and simplex degree `m`, with the faces and degeneracies of cubical cycles over the
`m`-simplex. -/
@[expose] def mixedCubicalCycleModule (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) (m : ℕ) : CubicalModule.{u} ℤ :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  (cubicalCycleModule k 𝔸(ULift.{u} (Fin m); X) (j + m)).ofSubmodule (mixedCycles X j · m)
    (fun i ε _ hα ↦ cubicalFace_mem_mixedCycles k i ε hα)
    (fun i _ hα ↦ cubicalCyclesDegen_mem_mixedCycles i hα)

/-- The faces and degeneracies of mixed cycles in the direction of the simplex, as morphisms of
cubical abelian groups, with the simplicial identities. -/
@[expose] def mixedCycleFaceDegeneracyData (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) :
    SimplicialObject.FaceDegeneracyData (CubicalModule.{u} ℤ) :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  -- Composites, identities and the structure maps of `ofSubmodule` evaluate, by definition, to
  -- those of mixed cycles, so each field below is the corresponding statement about mixed cycles.
  { obj m := mixedCubicalCycleModule k X j m
    δ i :=
      { f n := (mixedSimplexFace k j n i).toIntLinearMap
        face_comp_f l ε := LinearMap.ext fun α ↦
          Subtype.ext (cubicalFace_mixedSimplexFace k l ε i α)
        degen_comp_f l := LinearMap.ext fun α ↦
          Subtype.ext (cubicalCyclesDegen_mixedSimplexFace k l i α) }
    σ i :=
      { f n := (mixedSimplexDegen j n i).toIntLinearMap
        face_comp_f l ε := LinearMap.ext fun α ↦
          Subtype.ext (cubicalFace_mixedSimplexDegen k l ε i α)
        degen_comp_f l := LinearMap.ext fun α ↦
          Subtype.ext (cubicalCyclesDegen_mixedSimplexDegen l i α) }
    δ_comp_δ h := CubicalModule.hom_ext fun _ ↦
      LinearMap.ext (mixedSimplexFace_mixedSimplexFace k h)
    δ_comp_σ_of_le h := CubicalModule.hom_ext fun _ ↦
      LinearMap.ext (mixedSimplexFace_castSucc_mixedSimplexDegen_succ k h)
    δ_comp_σ_self i := CubicalModule.hom_ext fun _ ↦
      LinearMap.ext (mixedSimplexFace_castSucc_mixedSimplexDegen k i)
    δ_comp_σ_succ i := CubicalModule.hom_ext fun _ ↦
      LinearMap.ext (mixedSimplexFace_succ_mixedSimplexDegen k i)
    δ_comp_σ_of_gt h := CubicalModule.hom_ext fun _ ↦
      LinearMap.ext (mixedSimplexFace_succ_mixedSimplexDegen_castSucc k h)
    σ_comp_σ h := CubicalModule.hom_ext fun _ ↦
      LinearMap.ext (mixedSimplexDegen_mixedSimplexDegen h) }

/-- The **simplicial cubical abelian group of mixed cycles** of a scheme `X` locally of finite type
over a field, in dimension grading `j`: its `m`-simplices are the cubical abelian group
`Chow.mixedCubicalCycleModule k X j m`. -/
@[expose] def mixedCycleModule (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) : SimplicialObject (CubicalModule.{u} ℤ) :=
  (mixedCycleFaceDegeneracyData k X j).toSimplicialObject

/-! ### The bicomplex and its total complex -/

/-- The **bicomplex of mixed cycles**. In bidegree `(n, m)` it is the group of mixed cycles of cube
degree `n` and simplex degree `m` whose faces at `1` in the directions of the cube vanish. There is
no normalization in the direction of the simplex. -/
@[expose] def mixedCycleBicomplex (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) :
    HomologicalComplex₂ (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  CubicalModule.simplicialBicomplexFunctor.obj (mixedCycleModule k X j)

/-- The **mixed cycle complex** of a scheme `X` locally of finite type over a field, in dimension
grading `j`: the total complex of the bicomplex of mixed cycles. -/
abbrev mixedCycleComplex (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (mixedCycleBicomplex k X j).total (ComplexShape.down ℕ)

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  {j : ℤ} {n m : ℕ}

/-- The `n`-cubes are the mixed cycles of cube degree `n`. -/
@[simp]
lemma mixedCubicalCycleModule_X (n : ℕ) :
    (mixedCubicalCycleModule k X j m).X n = ModuleCat.of ℤ (mixedCycles X j n m) :=
  (rfl)

/-- Forgetting admissibility, the faces are the faces of cubical cycles over the simplex. -/
@[simp]
lemma coe_mixedCubicalCycleModule_face_apply [IsLocallyNoetherian X] (i : Fin (n + 1)) (ε : Bool)
    (α : mixedCycles X j (n + 1) m) :
    ((mixedCubicalCycleModule k X j m).face i ε α : mixedCycles X j n m).val =
      cubicalFace k (j + m) i ε α.val :=
  (rfl)

/-- Forgetting admissibility, the degeneracies are the degeneracies of cubical cycles over the
simplex. -/
@[simp]
lemma coe_mixedCubicalCycleModule_degen_apply [IsLocallyNoetherian X] (i : Fin (n + 1))
    (α : mixedCycles X j n m) :
    ((mixedCubicalCycleModule k X j m).degen i α : mixedCycles X j (n + 1) m).val =
      cubicalCyclesDegen (j + m) i α.val :=
  (rfl)

/-- The `m`-simplices are the cubical abelian group of mixed cycles in simplex degree `m`. -/
@[simp]
lemma mixedCycleModule_obj (m : ℕ) :
    (mixedCycleModule k X j) _⦋m⦌ = mixedCubicalCycleModule k X j m :=
  (rfl)

variable {k} in
/-- Morphisms out of the simplicial cubical abelian group of mixed cycles agree if they agree on the
mixed cycles of every cube degree `n` and simplex degree `m`. -/
lemma mixedCycleModule_hom_ext {M : SimplicialObject (CubicalModule.{u} ℤ)}
    {φ ψ : mixedCycleModule k X j ⟶ M}
    (h : ∀ (n m : ℕ) (α : mixedCycles X j n m),
      (φ.app (.op ⦋m⦌)).f n α = (ψ.app (.op ⦋m⦌)).f n α) : φ = ψ := by
  ext l : 1
  obtain ⟨l⟩ := l
  induction l using SimplexCategory.rec with
  | _ m =>
    refine CubicalModule.hom_ext fun n ↦ LinearMap.ext fun α ↦ ?_
    -- The cubes are the mixed cycles by definition (`mixedCycleModule_obj` and
    -- `mixedCubicalCycleModule_X`), which `rw` and `simp` do not see in the type of `α`.
    exact h n m α

/-- The term of bidegree `(n, m)` consists of the normalized mixed cycles. -/
@[simp]
lemma mixedCycleBicomplex_X_X (n m : ℕ) : ((mixedCycleBicomplex k X j).X n).X m =
    ModuleCat.of ℤ ((mixedCubicalCycleModule k X j m).normalized n) :=
  (rfl)

/-- The differential in the direction of the cube is the cubical boundary. -/
lemma mixedCycleBicomplex_d_f (n m : ℕ) :
    ((mixedCycleBicomplex k X j).d (n + 1) n).f m =
      ModuleCat.ofHom ((mixedCubicalCycleModule k X j m).normalizedBoundary n) :=
  -- `mixedCycleBicomplex` is a flipped bicomplex, whose rows are the normalized complexes by
  -- definition of the whiskering and of the alternating face map complex. `rw` does not see this in
  -- the types of the morphisms, so the two lemmas are composed up to unfolding these definitions.
  (HomologicalComplex₂.flip_d_f _ (n + 1) n m).trans
    ((mixedCubicalCycleModule k X j m).normalizedComplex_d n)

/-- On a normalized mixed cycle, the differential in the direction of the cube is the cubical
boundary. -/
lemma mixedCycleBicomplex_d_f_apply (α : (mixedCubicalCycleModule k X j m).normalized (n + 1)) :
    ((mixedCycleBicomplex k X j).d (n + 1) n).f m α =
      (mixedCubicalCycleModule k X j m).normalizedBoundary n α := by
  rw [mixedCycleBicomplex_d_f]
  exact ModuleCat.ofHom_apply _ _

/-- The faces of the simplicial cubical abelian group of mixed cycles are the faces of mixed cycles
in the direction of the simplex. -/
@[simp]
lemma mixedCycleModule_δ_f_apply [IsLocallyNoetherian X] (i : Fin (m + 2))
    (α : mixedCycles X j n (m + 1)) :
    ((mixedCycleModule k X j).δ i).f n α = mixedSimplexFace k j n i α :=
  -- The face `δ i` of `mixedCycleFaceDegeneracyData` is given by `mixedSimplexFace`, by definition.
  congr(($((mixedCycleFaceDegeneracyData k X j).toSimplicialObject_δ i)).f n α)

/-- The degeneracies of the simplicial cubical abelian group of mixed cycles are the degeneracies of
mixed cycles in the direction of the simplex. -/
@[simp]
lemma mixedCycleModule_σ_f_apply [IsLocallyNoetherian X] (i : Fin (m + 1))
    (α : mixedCycles X j n m) :
    ((mixedCycleModule k X j).σ i).f n α = mixedSimplexDegen j n i α :=
  -- The degeneracy `σ i` of `mixedCycleFaceDegeneracyData` is given by `mixedSimplexDegen`, by
  -- definition.
  congr(($((mixedCycleFaceDegeneracyData k X j).toSimplicialObject_σ i)).f n α)

/-- The differential in the direction of the simplex is the alternating sum of the faces of the
simplicial cubical abelian group of mixed cycles. -/
lemma mixedCycleBicomplex_X_d (n m : ℕ) :
    ((mixedCycleBicomplex k X j).X n).d (m + 1) m = ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
      (CubicalModule.normalizedComplexFunctor.map ((mixedCycleModule k X j).δ i)).f n :=
  -- The objects in the types unfold as in `mixedCycleBicomplex_d_f`.
  (SimplicialObject.alternatingFaceMapComplex_obj_d_f _ m n).trans <|
    Finset.sum_congr rfl fun i _ ↦ congr(_ • ($(SimplicialObject.whiskering_obj_obj_δ _
      CubicalModule.normalizedComplexFunctor (mixedCycleModule k X j) i)).f n)

/-- On a normalized mixed cycle, the differential in the direction of the simplex is the alternating
sum of the faces. -/
lemma coe_mixedCycleBicomplex_X_d_apply [IsLocallyNoetherian X]
    (α : (mixedCubicalCycleModule k X j (m + 1)).normalized n) :
    (((mixedCycleBicomplex k X j).X n).d (m + 1) m α :
        (mixedCubicalCycleModule k X j m).normalized n).val =
      (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • mixedSimplexFace k j n i α.val :
        mixedCycles X j n m) := by
  -- Evaluation at `α`, as an additive map on morphisms. The terms of the bicomplex are groups of
  -- normalized cycles by `mixedCycleBicomplex_X_X`, but `rw` does not see this in the types of
  -- morphisms, so the sum is evaluated through `L` instead of by `ModuleCat.hom_sum`.
  let L : (((mixedCycleBicomplex k X j).X n).X (m + 1) ⟶
      ((mixedCycleBicomplex k X j).X n).X m) →+ mixedCycles X j n m :=
    AddMonoidHom.mk' (fun φ ↦ (φ α : (mixedCubicalCycleModule k X j m).normalized n).val)
      fun φ ψ ↦ congrArg Subtype.val congr($(ModuleCat.hom_add φ ψ) α)
  refine (congrArg L (mixedCycleBicomplex_X_d k n m)).trans <| (map_sum L _ _).trans <|
    Finset.sum_congr rfl fun i _ ↦ (map_zsmul L _ _).trans (congrArg _ ?_)
  exact (congrArg Subtype.val (CubicalModule.normalizedComplexFunctor_map_f_apply
    ((mixedCycleModule k X j).δ i) n α)).trans (mixedCycleModule_δ_f_apply k i α.val)

/-- **The total differential** on the summand of bidegree `(n + 1, m + 1)` is the cubical boundary
plus `(-1)ⁿ⁺¹` times the simplicial boundary. -/
theorem mixedCycleComplex_d_ιTotal_succ_succ_apply
    (α : (mixedCubicalCycleModule k X j (m + 1)).normalized (n + 1)) :
    (mixedCycleComplex k X j).d (n + m + 2) (n + m + 1)
        ((mixedCycleBicomplex k X j).ιTotal (ComplexShape.down ℕ) (n + 1) (m + 1) (n + m + 2)
          (by simp; omega) α) =
      (mixedCycleBicomplex k X j).ιTotal (ComplexShape.down ℕ) n (m + 1) (n + m + 1)
          (by simp; omega) (((mixedCycleBicomplex k X j).d (n + 1) n).f (m + 1) α) +
        (-1 : ℤ) ^ (n + 1) • (mixedCycleBicomplex k X j).ιTotal (ComplexShape.down ℕ) (n + 1) m
          (n + m + 1) (by simp; omega) (((mixedCycleBicomplex k X j).X (n + 1)).d (m + 1) m α) :=
  -- Sums, multiples and composites in `ModuleCat` evaluate at `α`, by definition, to those of the
  -- values, so this is the equation of morphisms evaluated at `α`.
  congr(($((mixedCycleBicomplex k X j).ιTotal_total_d_succ_succ n m (n + m) rfl)) α)

/-! ### The inclusions of the axes -/

variable (X j) in
/-- The pullback of cubical cycles to the cubes over the `0`-simplex, along the isomorphism from the
`0`-simplex over `X` to `X`. -/
def cubicalToMixed : cubicalCycleModule k X j ⟶ mixedCubicalCycleModule k X j 0 :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  CubicalModule.ofSubmoduleLift (hface := fun i ε _ hα ↦ cubicalFace_mem_mixedCycles k i ε hα)
    (hdegen := fun i _ hα ↦ cubicalCyclesDegen_mem_mixedCycles i hα)
    (cubicalCycleModulePullback k (𝔸(ULift.{u} (Fin 0); X) ↘ X) 0 rfl)
    fun n _ ↦ Submodule.eq_top_iff'.mp (mixedCycles_zero_right X j n) _

/-- Forgetting admissibility, `Chow.cubicalToMixed` is the pullback of cycles. -/
@[simp]
lemma coe_cubicalToMixed_f_apply [IsLocallyNoetherian X] (α : cubicalCycles X j n) :
    ((cubicalToMixed k X j).f n α : mixedCycles X j n 0).val.val =
      AlgebraicCycle.pullback (AffineSpace.map _ (𝔸(ULift.{u} (Fin 0); X) ↘ X)) α.val := by
  rw [cubicalToMixed]
  refine (congrArg Subtype.val ?_).trans <|
    (coe_cubicalCycleModulePullback_f_apply (k := k) (𝔸(ULift.{u} (Fin 0); X) ↘ X) 0 rfl α).trans
      (coe_cubicalCyclesPullback _ 0 α)
  -- `mixedCubicalCycleModule` is, by definition, the `CubicalModule.ofSubmodule` of the lemma.
  exact CubicalModule.coe_ofSubmoduleLift_f_apply
    (hface := fun i ε _ hα ↦ cubicalFace_mem_mixedCycles k i ε hα)
    (hdegen := fun i _ hα ↦ cubicalCyclesDegen_mem_mixedCycles i hα)
    (cubicalCycleModulePullback k (𝔸(ULift.{u} (Fin 0); X) ↘ X) 0 rfl) _ n α

/-- Followed by the inclusion of the mixed cycles into the cubical cycles over the `0`-simplex,
`Chow.cubicalToMixed` is the pullback of cubical cycles. -/
@[reassoc]
lemma cubicalToMixed_ofSubmoduleι [IsLocallyNoetherian X] :
    cubicalToMixed k X j ≫ (CubicalModule.ofSubmoduleι _ _
      (fun i ε _ hα ↦ cubicalFace_mem_mixedCycles k i ε hα)
      (fun i _ hα ↦ cubicalCyclesDegen_mem_mixedCycles i hα) :
        mixedCubicalCycleModule k X j 0 ⟶ cubicalCycleModule k 𝔸(ULift.{u} (Fin 0); X) _) =
      cubicalCycleModulePullback k (𝔸(ULift.{u} (Fin 0); X) ↘ X) 0 rfl := by
  rw [cubicalToMixed]
  -- `mixedCubicalCycleModule` is, by definition, the `CubicalModule.ofSubmodule` of the lemma.
  exact CubicalModule.ofSubmoduleLift_ι _ _

/-- The pullback identifies cubical cycles with the mixed cycles of simplex degree `0`. -/
instance isIso_cubicalToMixed : IsIso (cubicalToMixed k X j) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let ι : mixedCubicalCycleModule k X j 0 ⟶ cubicalCycleModule k 𝔸(ULift.{u} (Fin 0); X) _ :=
    CubicalModule.ofSubmoduleι _ _ (fun i ε _ hα ↦ cubicalFace_mem_mixedCycles k i ε hα)
      fun i _ hα ↦ cubicalCyclesDegen_mem_mixedCycles i hα
  have : IsIso ι := CubicalModule.isIso_ofSubmoduleι (mixedCycles_zero_right X j)
  have h : cubicalToMixed k X j ≫ ι = _ := cubicalToMixed_ofSubmoduleι k
  have : IsIso (cubicalToMixed k X j ≫ ι) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ ι

variable (X j) in
/-- The **inclusion of the cube axis**: the map from the cubical cycle complex to the mixed cycle
complex which identifies cubical cycles with the mixed cycles of simplex degree `0`
(`Chow.isIso_cubicalToMixed`). -/
def cubicalAxisι : cubicalCycleComplex k X j ⟶ mixedCycleComplex k X j :=
  CubicalModule.normalizedComplexFunctor.map (cubicalToMixed k X j) ≫
    (mixedCycleBicomplex k X j).rowZeroι

variable (X j) in
/-- The inclusion of the cube axis is the identification with the mixed cycles of simplex degree
`0`, followed by the inclusion of the row `0`. -/
lemma cubicalAxisι_def : cubicalAxisι k X j =
    CubicalModule.normalizedComplexFunctor.map (cubicalToMixed k X j) ≫
      (mixedCycleBicomplex k X j).rowZeroι :=
  (rfl)

/-- The inclusion of the cube axis sends a normalized cubical cycle to its pullback in the summand
of bidegree `(n, 0)`. -/
@[simp]
lemma cubicalAxisι_f_apply (α : (cubicalCycleModule k X j).normalized n) :
    (cubicalAxisι k X j).f n α = (mixedCycleBicomplex k X j).ιTotal (ComplexShape.down ℕ) n 0 n
      (by simp) (⟨(cubicalToMixed k X j).f n α.val, (cubicalToMixed k X j).f_mem_normalized
        α.property⟩ : (mixedCubicalCycleModule k X j 0).normalized n) :=
  -- `rw` does not apply: the terms of the row and of the column agree with the groups of normalized
  -- mixed cycles only after unfolding `mixedCycleBicomplex`, so the evaluations are composed.
  (ModuleCat.comp_apply ((CubicalModule.normalizedComplexFunctor.map (cubicalToMixed k X j)).f n)
    ((mixedCycleBicomplex k X j).rowZeroι.f n) α).trans <|
    (congrArg _ (CubicalModule.normalizedComplexFunctor_map_f_apply _ n α)).trans
      congr($((mixedCycleBicomplex k X j).rowZeroι_f n) _)

/-- The pullback of simplicial cycles to the `0`-cube over the simplex. -/
def simplicialToMixed [IsLocallyNoetherian X] (j : ℤ) (m : ℕ) :
    simplicialCycles X j m →+ mixedCycles X j 0 m :=
  mixedCyclesCodRestrict ((AlgebraicCycle.pullback
      (𝔸(ULift.{u} (Fin 0); 𝔸(ULift.{u} (Fin m); X)) ↘ 𝔸(ULift.{u} (Fin m); X))).comp
        (simplicialCycles X j m).subtype)
    fun α _ hy ↦ mem_pointsOfDimension_and_closure_of_mem_support_pullback _
      (fun _ _ ↦ by rw [Scheme.Hom.height_apply_eq_height, Nat.cast_zero, add_zero])
      (fun _ _ hZ h ↦ (isAdmissibleMixedSupport_preimage_over_iff.mpr hZ).mono h)
      (fun _ hx ↦ mem_admissibleSimplexPoints_iff.mp (mem_simplicialCycles_iff.mp α.property hx)) hy

omit [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
/-- Forgetting admissibility, `Chow.simplicialToMixed` is the pullback of cycles. -/
@[simp]
lemma coe_simplicialToMixed [IsLocallyNoetherian X] (α : simplicialCycles X j m) :
    ((simplicialToMixed j m α).val : AlgebraicCycle _ ℤ) = AlgebraicCycle.pullback
      (𝔸(ULift.{u} (Fin 0); 𝔸(ULift.{u} (Fin m); X)) ↘ 𝔸(ULift.{u} (Fin m); X)) α.val :=
  coe_mixedCyclesCodRestrict_apply _ _ α

omit [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
/-- The pullback identifies simplicial cycles with the mixed cycles of cube degree `0`. -/
lemma simplicialToMixed_bijective [IsLocallyNoetherian X] (j : ℤ) (m : ℕ) :
    Function.Bijective (simplicialToMixed (X := X) j m) := by
  let g := 𝔸(ULift.{u} (Fin 0); 𝔸(ULift.{u} (Fin m); X)) ↘ 𝔸(ULift.{u} (Fin m); X)
  -- Pullback along `g` and along its inverse are inverse to each other.
  have hc {Y Z : Scheme.{u}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Z] {p : Y ⟶ Z} [Flat p]
      {q : Z ⟶ Y} (h : p ≫ q = 𝟙 Y) (α : AlgebraicCycle Y ℤ) :
      AlgebraicCycle.pullback p (AlgebraicCycle.pullback q α) = α := by
    rw [← AddMonoidHom.comp_apply, ← AlgebraicCycle.pullback_comp, h, AlgebraicCycle.pullback_id,
      AddMonoidHom.id_apply]
  refine ⟨fun α β h ↦ Subtype.ext ?_, fun β ↦ ⟨⟨AlgebraicCycle.pullback (inv g) β.val.val,
    mem_simplicialCycles_iff.mpr fun y hy ↦ mem_admissibleSimplexPoints_iff.mpr ?_⟩,
    mixedCycles_ext ((coe_simplicialToMixed _).trans (hc (IsIso.hom_inv_id g) _))⟩⟩
  · rw [← hc (IsIso.inv_hom_id g) α.val, ← hc (IsIso.inv_hom_id g) β.val,
      ← coe_simplicialToMixed, h, coe_simplicialToMixed]
  · simpa using mem_pointsOfDimension_and_closure_of_mem_support_pullback (inv g) (n := 0)
      (Q := IsAdmissibleSimplexSupport X j m)
      (fun _ _ ↦ by rw [Scheme.Hom.height_apply_eq_height, Nat.cast_zero, add_zero])
      (fun Z W hZ h ↦ isAdmissibleMixedSupport_preimage_over_iff.mp <| hZ.mono fun x hx ↦ by
        simpa [g, ← Scheme.Hom.comp_apply] using h hx)
      (fun _ ↦ mem_pointsOfDimension_and_closure_of_mem_support_mixedCycles β) hy

/-- The pullback of simplicial cycles to the `0`-cube commutes with the faces. -/
lemma mixedSimplexFace_simplicialToMixed [IsLocallyNoetherian X] (i : Fin (m + 2))
    (α : simplicialCycles X j (m + 1)) :
    mixedSimplexFace k j 0 i (simplicialToMixed j (m + 1) α) =
      simplicialToMixed j m (simplicialFace k j i α) := by
  apply mixedCycles_ext
  rw [coe_mixedSimplexFace, coe_simplicialToMixed, coe_simplicialToMixed, coe_simplicialFace,
    mixedSimplexCoord_def]
  exact principalRestriction_pullback_of_isPullback k 0 (isPullback_map _) _ _

variable (X j) in
/-- The map from Bloch's cycle complex to the column `0` of the bicomplex of mixed cycles. -/
def simplicialToMixedColumn : simplicialCycleComplex k X j ⟶ (mixedCycleBicomplex k X j).X 0 :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  { f m := ModuleCat.ofHom (Y := (mixedCubicalCycleModule k X j m).normalized 0)
      ((simplicialToMixed (X := X) j m).toIntLinearMap.codRestrict _ fun _ ↦
        Submodule.eq_top_iff'.mp (mixedCubicalCycleModule k X j m).normalized_zero _)
    comm' := by
      rintro _ m rfl
      ext α : 2
      apply Subtype.ext
      -- Both sides are the alternating sums of the faces. The components `f m` evaluate, by
      -- definition, to `simplicialToMixed`; `simplicialToMixedColumn_f_apply` is only available
      -- after this declaration.
      refine (coe_mixedCycleBicomplex_X_d_apply k _).trans <| .trans ?_
        (congrArg (simplicialToMixed j m) (simplicialCycleComplex_d_apply k α)).symm
      simp only [map_sum, map_zsmul]
      exact Finset.sum_congr rfl fun i _ ↦
        congrArg _ (mixedSimplexFace_simplicialToMixed k i α) }

-- This lemma and `simplicialAxisι_f_apply` are not simp lemmas: `simp` rewrites the type of `α` in
-- their left-hand sides by `AlgebraicTopology.alternatingFaceMapComplex_obj_X`.
/-- The map to the column `0` sends a simplicial cycle to its pullback to the `0`-cube. -/
lemma simplicialToMixedColumn_f_apply [IsLocallyNoetherian X] (α : simplicialCycles X j m) :
    (simplicialToMixedColumn k X j).f m α = (⟨simplicialToMixed j m α, Submodule.eq_top_iff'.mp
      (mixedCubicalCycleModule k X j m).normalized_zero _⟩ :
        (mixedCubicalCycleModule k X j m).normalized 0) :=
  (rfl)

/-- Bloch's cycle complex is the column `0` of the bicomplex of mixed cycles. -/
instance isIso_simplicialToMixedColumn : IsIso (simplicialToMixedColumn k X j) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have (m : ℕ) : IsIso ((simplicialToMixedColumn k X j).f m) := by
    -- The elements of the target are normalized mixed cycles, that is, elements of a submodule, by
    -- the definition of `mixedCycleBicomplex` (`mixedCycleBicomplex_X_X`).
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun α β h ↦ ?_, fun β ↦ ?_⟩
    · exact (simplicialToMixed_bijective j m).1 <| congrArg Subtype.val <|
        ((simplicialToMixedColumn_f_apply k α).symm.trans h).trans
          (simplicialToMixedColumn_f_apply k β)
    · obtain ⟨α, hα⟩ := (simplicialToMixed_bijective j m).2 β.val
      exact ⟨α, (simplicialToMixedColumn_f_apply k α).trans (Subtype.ext hα)⟩
  exact HomologicalComplex.Hom.isIso_of_components _

variable (X j) in
/-- The **inclusion of the simplex axis**: the map from Bloch's cycle complex, which is not
normalized, to the mixed cycle complex which identifies simplicial cycles with the mixed cycles of
cube degree `0` (`Chow.isIso_simplicialToMixedColumn`). -/
def simplicialAxisι : simplicialCycleComplex k X j ⟶ mixedCycleComplex k X j :=
  simplicialToMixedColumn k X j ≫ (mixedCycleBicomplex k X j).columnZeroι

variable (X j) in
/-- The inclusion of the simplex axis is the identification with the column `0`, followed by the
inclusion of that column. -/
lemma simplicialAxisι_def : simplicialAxisι k X j =
    simplicialToMixedColumn k X j ≫ (mixedCycleBicomplex k X j).columnZeroι :=
  (rfl)

/-- The inclusion of the simplex axis sends a simplicial cycle to its pullback in the summand of
bidegree `(0, m)`. -/
lemma simplicialAxisι_f_apply [IsLocallyNoetherian X] (α : simplicialCycles X j m) :
    (simplicialAxisι k X j).f m α = (mixedCycleBicomplex k X j).ιTotal (ComplexShape.down ℕ) 0 m m
      (by simp) (⟨simplicialToMixed j m α, Submodule.eq_top_iff'.mp
        (mixedCubicalCycleModule k X j m).normalized_zero _⟩ :
          (mixedCubicalCycleModule k X j m).normalized 0) :=
  -- As in `cubicalAxisι_f_apply`, the evaluations are composed because `rw` does not apply.
  (ModuleCat.comp_apply ((simplicialToMixedColumn k X j).f m)
    ((mixedCycleBicomplex k X j).columnZeroι.f m) α).trans <|
    (congrArg _ (simplicialToMixedColumn_f_apply k α)).trans
      congr($((mixedCycleBicomplex k X j).columnZeroι_f m) _)

/-- **The two axes agree in degree zero.** The inclusions of both axes send a cycle of dimension `j`
on `X` to the same element, the pullback of the cycle to the `0`-cube over the `0`-simplex. -/
theorem cubicalAxisι_f_zero_eq_simplicialAxisι_f_zero (z : cyclesOfDimension X j) :
    (cubicalAxisι k X j).f 0 ((cubicalCycleComplexXZeroEquiv k X j).symm z) =
      (simplicialAxisι k X j).f 0 ((simplicialCyclesZeroEquiv X j).symm z) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  obtain ⟨α, rfl⟩ := (cubicalCycleComplexXZeroEquiv k X j).surjective z
  obtain ⟨β, hβ⟩ := (simplicialCyclesZeroEquiv X j).surjective
    (cubicalCycleComplexXZeroEquiv k X j α)
  rw [AddEquiv.symm_apply_apply, ← hβ, AddEquiv.symm_apply_apply]
  -- The terms of the cubical cycle complex and of the bicomplex are groups of normalized cycles by
  -- definition (`mixedCycleBicomplex_X_X`), so the evaluations are composed as in
  -- `cubicalAxisι_f_apply`, and an equality of elements is one of the underlying cycles.
  refine (cubicalAxisι_f_apply k α).trans (.trans ?_ (simplicialAxisι_f_apply k β).symm)
  refine congrArg _ (Subtype.ext (mixedCycles_ext ?_))
  refine (coe_cubicalToMixed_f_apply k α.val).trans (.trans ?_ (coe_simplicialToMixed β).symm)
  ext y
  -- Both coefficients at `y` are those of the given cycle on `X` at the image of `y`: the maps are
  -- isomorphisms, so that the multiplicities are one.
  rw [AlgebraicCycle.pullback_apply, AlgebraicCycle.pullback_apply,
    AlgebraicCycle.pullbackMultiplicity_eq_one_of_isOpenImmersion,
    AlgebraicCycle.pullbackMultiplicity_eq_one_of_isOpenImmersion]
  refine congrArg (· * _) ((cubicalCyclesZeroEquiv_apply α.val _).symm.trans
    (.trans ?_ (simplicialCyclesZeroEquiv_apply β _)))
  rw [hβ.trans (cubicalCycleComplexXZeroEquiv_apply k α), ← Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply, AffineSpace.map_over]

end TauCeti.AlgebraicGeometry.Chow
