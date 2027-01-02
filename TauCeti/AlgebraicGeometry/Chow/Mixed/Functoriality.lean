/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Mixed.Complex
public import TauCeti.AlgebraicGeometry.Chow.Mixed.FlatPullback
public import TauCeti.AlgebraicGeometry.Chow.Simplicial.Functoriality
import TauCeti.AlgebraicGeometry.AlgebraicCycle.BaseChange
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Specializing
import TauCeti.Algebra.Homology.TotalComplex.Additive

/-!
# Functoriality of the mixed cycle complex

Let `X` and `Y` be schemes locally of finite type over a field `k`. The simplicial cubical abelian
group `Chow.mixedCycleModule k X j` of face-admissible cycles on the products `X × □ⁿ × Δᵐ` is

* contravariant for flat morphisms `f : Y ⟶ X` of pure relative dimension `e`, which send the
  dimension grading `j` to `j + e` (`Chow.mixedCycleModulePullback`). This includes the restriction
  to open subschemes, with `e = 0`;
* covariant for proper morphisms, which preserve the dimension grading
  (`Chow.mixedCycleModuleMap`). As for cycles, a component whose image has smaller dimension is sent
  to zero.

The two are compatible in cartesian squares. All these are identities of cycles, not only up to
homotopy. The maps on the mixed cycle complexes `Chow.mixedCycleComplex k X j` are the maps of total
complexes `HomologicalComplex₂.total.map` induced by the values of the functor
`CubicalModule.simplicialBicomplexFunctor` at these morphisms.

The mixed cycle complex receives the cubical cycle complex and Bloch's simplicial cycle complex as
its two axes. Both inclusions commute with flat pullback and with proper pushforward, so the
comparison of the two complexes through the mixed one is natural. In particular, for an open
subscheme `U` of `X` they form commutative squares with the restrictions from `X` to `U`, hence
induce maps of the homotopy fibres, the complexes of cycles with supports.

The construction is adapted from those in `TauCeti.AlgebraicGeometry.Chow.Cubical.Complex` and
`TauCeti.AlgebraicGeometry.Chow.Simplicial.Functoriality`.

## Main declarations

* `Chow.mixedCycleModulePullback`: flat pullback, with `Chow.mixedCycleModulePullback_id` and
  `Chow.mixedCycleModulePullback_comp`. In simplex degree `m` it is the morphism
  `Chow.mixedCubicalCycleModulePullback` of cubical abelian groups.
* `Chow.mixedCycleModuleMap`: proper pushforward, with `Chow.mixedCycleModuleMap_id` and
  `Chow.mixedCycleModuleMap_comp`. In simplex degree `m` it is `Chow.mixedCubicalCycleModuleMap`.
* `Chow.mixedCycleModulePullback_comp_mixedCycleModuleMap`: base change.
* `Chow.mixedCycleModulePullback_comp_mixedCycleModuleMap_app_f_apply_of_finrank_eq`: the degree
  formula `f_* f^* α = d α` for mixed cycles `α`. On the bicomplex and on the mixed cycle complex it
  is `Chow.map_mixedCycleModulePullback_comp_map_mixedCycleModuleMap_of_finrank_eq` and
  `Chow.total_map_mixedCycleModulePullback_comp_total_map_mixedCycleModuleMap_of_finrank_eq`.
* `Chow.total_map_mixedCycleModulePullback_f_ιTotal_apply` and
  `Chow.total_map_mixedCycleModuleMap_f_ιTotal_apply`: the two maps on the summands of the mixed
  cycle complex.
* `Chow.map_cubicalCycleModulePullback_comp_cubicalAxisι` and
  `Chow.map_cubicalCycleModuleMap_comp_cubicalAxisι`: naturality of the cube axis.
* `Chow.map_simplicialCycleModulePullback_comp_simplicialAxisι` and
  `Chow.map_simplicialCycleModuleMap_comp_simplicialAxisι`: naturality of the simplex axis.

## References

* J. I. Burgos Gil, E. Feliu and Y. Takeda,
  [*On Goncharov's regulator and higher arithmetic Chow groups*](https://arxiv.org/abs/0909.5296),
  §6.4.
* M. Levine, *Bloch's higher Chow groups revisited*, Astérisque 226 (1994), 235–320, §4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Order
open AlgebraicGeometry.AffineSpace
open TauCeti.CubicalModule (normalizedComplexFunctor simplicialBicomplexFunctor)
open scoped Simplicial

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
  {j j' j'' : ℤ} {n m : ℕ}

/- The cubes of `mixedCycleModule` are the mixed cycles by definition (`mixedCycleModule_obj` and
`mixedCubicalCycleModule_X`), which `rw` and `simp` do not see in the types of morphisms. So the
equalities of values below are composed as terms, and the value of a composite of morphisms is the
composite of the values by definition. -/
variable {k} in
private lemma mixedCycleModule_comp_app_f_apply
    {φ : mixedCycleModule k X j ⟶ mixedCycleModule k Y j'}
    {ψ : mixedCycleModule k Y j' ⟶ mixedCycleModule k Z j''} {α : mixedCycles X j n m}
    {β : mixedCycles Y j' n m} {γ : mixedCycles Z j'' n m}
    (hφ : (φ.app (op ⦋m⦌)).f n α = β) (hψ : (ψ.app (op ⦋m⦌)).f n β = γ) :
    ((φ ≫ ψ).app (op ⦋m⦌)).f n α = γ :=
  (congrArg ((ψ.app (op ⦋m⦌)).f n) hφ).trans hψ

/- The value of a morphism of mixed cycle complexes on a summand, from its value on mixed cycles. -/
variable {k} in
private lemma total_map_f_ιTotal_apply {φ : mixedCycleModule k X j ⟶ mixedCycleModule k Y j'}
    {N : ℕ} (hN : n + m = N) {α : (mixedCubicalCycleModule k X j m).normalized n}
    {β : (mixedCubicalCycleModule k Y j' m).normalized n}
    (h : (φ.app (op ⦋m⦌)).f n α.val = β.val) :
    (HomologicalComplex₂.total.map (simplicialBicomplexFunctor.map φ) (ComplexShape.down ℕ)).f N
        ((mixedCycleBicomplex k X j).ιTotal (ComplexShape.down ℕ) n m N hN α) =
      (mixedCycleBicomplex k Y j').ιTotal (ComplexShape.down ℕ) n m N hN β :=
  (CubicalModule.total_map_simplicialBicomplexFunctor_map_f_ιTotal_apply φ n m N hN α).trans <|
    congrArg (fun γ : (mixedCubicalCycleModule k Y j' m).normalized n ↦
      (mixedCycleBicomplex k Y j').ιTotal (ComplexShape.down ℕ) n m N hN γ) (Subtype.ext h)

/- The faces and the degeneracies of `mixedCycleModule` in the direction of the simplex are those
of mixed cycles, so morphisms of cubical abelian groups commute with them if they do on mixed
cycles. -/
variable {k} in
private lemma mixedCycleModule_δ_comp [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    {φ : mixedCubicalCycleModule k X j m ⟶ mixedCubicalCycleModule k Y j' m}
    {ψ : mixedCubicalCycleModule k X j (m + 1) ⟶ mixedCubicalCycleModule k Y j' (m + 1)}
    (i : Fin (m + 2)) (h : ∀ (n : ℕ) (α : mixedCycles X j n (m + 1)),
      φ.f n (mixedSimplexFace k j n i α) = mixedSimplexFace k j' n i (ψ.f n α)) :
    (mixedCycleModule k X j).δ i ≫ φ = ψ ≫ (mixedCycleModule k Y j').δ i := by
  refine CubicalModule.hom_ext fun n ↦ LinearMap.ext fun α ↦ ?_
  exact (congrArg (φ.f n) (mixedCycleModule_δ_f_apply k i α)).trans <|
    (h n α).trans (mixedCycleModule_δ_f_apply k i (ψ.f n α)).symm

variable {k} in
private lemma mixedCycleModule_σ_comp [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    {φ : mixedCubicalCycleModule k X j m ⟶ mixedCubicalCycleModule k Y j' m}
    {ψ : mixedCubicalCycleModule k X j (m + 1) ⟶ mixedCubicalCycleModule k Y j' (m + 1)}
    (i : Fin (m + 1)) (h : ∀ (n : ℕ) (α : mixedCycles X j n m),
      ψ.f n (mixedSimplexDegen j n i α) = mixedSimplexDegen j' n i (φ.f n α)) :
    (mixedCycleModule k X j).σ i ≫ ψ = φ ≫ (mixedCycleModule k Y j').σ i := by
  refine CubicalModule.hom_ext fun n ↦ LinearMap.ext fun α ↦ ?_
  exact (congrArg (ψ.f n) (mixedCycleModule_σ_f_apply k i α)).trans <|
    (h n α).trans (mixedCycleModule_σ_f_apply k i (φ.f n α)).symm

/-! ### Flat pullback -/

section Pullback

/-- **Flat pullback of mixed cycles** in simplex degree `m`, as a morphism of cubical abelian
groups: for `f : Y ⟶ X` flat of pure relative dimension `e`, from dimension grading `j` to
`j' = j + e`. -/
def mixedCubicalCycleModulePullback (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (h : j + e = j') (m : ℕ) :
    mixedCubicalCycleModule k X j m ⟶ mixedCubicalCycleModule k Y j' m :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  -- Composites and the structure maps of `mixedCubicalCycleModule` evaluate, by definition, to
  -- those of mixed cycles (`coe_mixedCubicalCycleModule_face_apply` and `_degen_apply`).
  { f n := (mixedCyclesPullback k f e h n m).toIntLinearMap
    face_comp_f i ε := LinearMap.ext fun α ↦
      Subtype.ext (cubicalFace_mixedCyclesPullback k f e h i ε α)
    degen_comp_f i := LinearMap.ext fun α ↦
      Subtype.ext (cubicalCyclesDegen_mixedCyclesPullback k f e h i α) }

/-- In each cube degree the pullback is the pullback of mixed cycles. -/
@[simp]
theorem mixedCubicalCycleModulePullback_f_apply (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') (α : mixedCycles X j n m) :
    (mixedCubicalCycleModulePullback k f e h m).f n α = mixedCyclesPullback k f e h n m α :=
  (rfl)

/-- **Flat pullback of mixed cycles**, as a morphism of simplicial cubical abelian groups: for
`f : Y ⟶ X` flat of pure relative dimension `e`, from dimension grading `j` to `j' = j + e`. -/
def mixedCycleModulePullback (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (h : j + e = j') :
    mixedCycleModule k X j ⟶ mixedCycleModule k Y j' :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  SimplicialObject.homOfFaceDegeneracy (mixedCubicalCycleModulePullback k f e h)
    (fun i ↦ mixedCycleModule_δ_comp i fun _ ↦ mixedCyclesPullback_mixedSimplexFace k f e h i)
    (fun i ↦ mixedCycleModule_σ_comp i fun _ ↦ mixedCyclesPullback_mixedSimplexDegen k f e h i)

-- This lemma and `mixedCycleModuleMap_app` are not simp lemmas: `simp` would use them inside the
-- left-hand sides of `mixedCycleModulePullback_app_f_apply` and `mixedCycleModuleMap_app_f_apply`.
/-- In each simplex degree the pullback is the pullback of cubical abelian groups. -/
theorem mixedCycleModulePullback_app (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') (m : ℕ) :
    (mixedCycleModulePullback k f e h).app (op ⦋m⦌) =
      mixedCubicalCycleModulePullback k f e h m := by
  rw [mixedCycleModulePullback]
  generalize_proofs h₁ h₂
  exact SimplicialObject.homOfFaceDegeneracy_app _ h₁ h₂ m

/-- In each bidegree the pullback is the pullback of mixed cycles. -/
@[simp]
theorem mixedCycleModulePullback_app_f_apply (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') (α : mixedCycles X j n m) :
    ((mixedCycleModulePullback k f e h).app (op ⦋m⦌)).f n α = mixedCyclesPullback k f e h n m α :=
  congr(($(mixedCycleModulePullback_app k f e h m)).f n α) |>.trans
    (mixedCubicalCycleModulePullback_f_apply k f e h α)

/-- On the mixed cycle complex, the pullback sends a normalized mixed cycle of bidegree `(n, m)` to
its pullback, in the summand of the same bidegree. -/
@[simp]
theorem total_map_mixedCycleModulePullback_f_ιTotal_apply (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') {N : ℕ}
    (hN : n + m = N) (α : (mixedCubicalCycleModule k X j m).normalized n) :
    (HomologicalComplex₂.total.map (simplicialBicomplexFunctor.map
        (mixedCycleModulePullback k f e h)) (ComplexShape.down ℕ)).f N
        ((mixedCycleBicomplex k X j).ιTotal (ComplexShape.down ℕ) n m N hN α) =
      (mixedCycleBicomplex k Y j').ιTotal (ComplexShape.down ℕ) n m N hN
        (⟨mixedCyclesPullback k f e h n m α.val,
          mixedCubicalCycleModulePullback_f_apply k f e h α.val ▸
            (mixedCubicalCycleModulePullback k f e h m).f_mem_normalized α.property⟩ :
            (mixedCubicalCycleModule k Y j' m).normalized n) :=
  total_map_f_ιTotal_apply hN (mixedCycleModulePullback_app_f_apply k f e h α.val)

variable {k}

/-- Pullback along the identity is the identity. -/
@[simp]
theorem mixedCycleModulePullback_id :
    mixedCycleModulePullback k (𝟙 X) 0 (add_zero j) = 𝟙 _ :=
  mixedCycleModule_hom_ext fun _ _ α ↦
    (mixedCycleModulePullback_app_f_apply k (𝟙 X) 0 _ α).trans congr($mixedCyclesPullback_id α)

/-- Flat pullback is functorial. -/
@[reassoc]
theorem mixedCycleModulePullback_comp (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (g : X ⟶ Z) [Flat g] [g.IsOver (Spec (.of k))] (e e' d : ℕ) [PureRelativeDimension e f]
    [PureRelativeDimension e' g] [PureRelativeDimension d (f ≫ g)] (h : j + d = j'')
    (hg : j + e' = j') (hf : j' + e = j'') :
    mixedCycleModulePullback k (f ≫ g) d h =
      mixedCycleModulePullback k g e' hg ≫ mixedCycleModulePullback k f e hf := by
  refine mixedCycleModule_hom_ext fun n m α ↦ ?_
  exact (mixedCycleModulePullback_app_f_apply k (f ≫ g) d h α).trans <|
    congr($(mixedCyclesPullback_comp f g e e' d h hg hf) α).trans <| .symm <|
      mixedCycleModule_comp_app_f_apply (mixedCycleModulePullback_app_f_apply k g e' hg α)
        (mixedCycleModulePullback_app_f_apply k f e hf _)

end Pullback

/-! ### Proper pushforward -/

section Pushforward

/-- **Proper pushforward of mixed cycles** in simplex degree `m`, as a morphism of cubical abelian
groups. It preserves the dimension grading. -/
def mixedCubicalCycleModuleMap (f : X ⟶ Y) [IsProper f] (j : ℤ) (m : ℕ) :
    mixedCubicalCycleModule k X j m ⟶ mixedCubicalCycleModule k Y j m :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  -- As in `mixedCubicalCycleModulePullback`, the structure maps evaluate to those of mixed cycles.
  { f n := (mixedCyclesMap f j n m).toIntLinearMap
    face_comp_f i ε := LinearMap.ext fun α ↦ Subtype.ext (cubicalFace_mixedCyclesMap k f i ε α)
    degen_comp_f i := LinearMap.ext fun α ↦
      Subtype.ext (cubicalCyclesDegen_mixedCyclesMap k f i α) }

/-- In each cube degree the pushforward is the pushforward of mixed cycles. -/
@[simp]
theorem mixedCubicalCycleModuleMap_f_apply (f : X ⟶ Y) [IsProper f] (α : mixedCycles X j n m) :
    (mixedCubicalCycleModuleMap k f j m).f n α = mixedCyclesMap f j n m α :=
  (rfl)

/-- **Proper pushforward of mixed cycles**, as a morphism of simplicial cubical abelian groups. It
preserves the dimension grading. -/
def mixedCycleModuleMap (f : X ⟶ Y) [IsProper f] (j : ℤ) :
    mixedCycleModule k X j ⟶ mixedCycleModule k Y j :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  SimplicialObject.homOfFaceDegeneracy (mixedCubicalCycleModuleMap k f j)
    (fun i ↦ mixedCycleModule_δ_comp i fun _ ↦ mixedCyclesMap_mixedSimplexFace k f i)
    (fun i ↦ mixedCycleModule_σ_comp i fun _ ↦ mixedCyclesMap_mixedSimplexDegen k f i)

/-- In each simplex degree the pushforward is the pushforward of cubical abelian groups. -/
theorem mixedCycleModuleMap_app (f : X ⟶ Y) [IsProper f] (m : ℕ) :
    (mixedCycleModuleMap k f j).app (op ⦋m⦌) = mixedCubicalCycleModuleMap k f j m := by
  rw [mixedCycleModuleMap]
  generalize_proofs h₁ h₂
  exact SimplicialObject.homOfFaceDegeneracy_app _ h₁ h₂ m

/-- In each bidegree the pushforward is the pushforward of mixed cycles. -/
@[simp]
theorem mixedCycleModuleMap_app_f_apply (f : X ⟶ Y) [IsProper f] (α : mixedCycles X j n m) :
    ((mixedCycleModuleMap k f j).app (op ⦋m⦌)).f n α = mixedCyclesMap f j n m α :=
  congr(($(mixedCycleModuleMap_app k f (j := j) m)).f n α) |>.trans
    (mixedCubicalCycleModuleMap_f_apply k f α)

/-- On the mixed cycle complex, the pushforward sends a normalized mixed cycle of bidegree `(n, m)`
to its pushforward, in the summand of the same bidegree. -/
@[simp]
theorem total_map_mixedCycleModuleMap_f_ιTotal_apply (f : X ⟶ Y) [IsProper f] {N : ℕ}
    (hN : n + m = N) (α : (mixedCubicalCycleModule k X j m).normalized n) :
    (HomologicalComplex₂.total.map (simplicialBicomplexFunctor.map (mixedCycleModuleMap k f j))
        (ComplexShape.down ℕ)).f N
        ((mixedCycleBicomplex k X j).ιTotal (ComplexShape.down ℕ) n m N hN α) =
      (mixedCycleBicomplex k Y j).ιTotal (ComplexShape.down ℕ) n m N hN
        (⟨mixedCyclesMap f j n m α.val,
          mixedCubicalCycleModuleMap_f_apply k f α.val ▸
            (mixedCubicalCycleModuleMap k f j m).f_mem_normalized α.property⟩ :
            (mixedCubicalCycleModule k Y j m).normalized n) :=
  total_map_f_ιTotal_apply hN (mixedCycleModuleMap_app_f_apply k f α.val)

/-- Pushforward along the identity is the identity. -/
@[simp]
theorem mixedCycleModuleMap_id : mixedCycleModuleMap k (𝟙 X) j = 𝟙 _ :=
  mixedCycleModule_hom_ext fun _ _ α ↦
    (mixedCycleModuleMap_app_f_apply k (𝟙 X) α).trans congr($mixedCyclesMap_id α)

/-- Proper pushforward is functorial. -/
@[reassoc]
theorem mixedCycleModuleMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] [IsProper g] :
    mixedCycleModuleMap k (f ≫ g) j = mixedCycleModuleMap k f j ≫ mixedCycleModuleMap k g j := by
  refine mixedCycleModule_hom_ext fun n m α ↦ ?_
  exact (mixedCycleModuleMap_app_f_apply k (f ≫ g) α).trans <|
    congr($(mixedCyclesMap_comp f g) α).trans <| .symm <|
      mixedCycleModule_comp_app_f_apply (mixedCycleModuleMap_app_f_apply k f α)
        (mixedCycleModuleMap_app_f_apply k g _)

variable {k}

/-- **Base change for mixed cycles.** For a cartesian square with `f : Y ⟶ X` flat of pure relative
dimension `e` and `g : Z ⟶ X` proper, `f^* g_* = g'_* f'^*`, where `f'` and `g'` are the base
changes of `f` and `g`. The proper morphisms need not be over `k`. -/
@[reassoc]
theorem mixedCycleModulePullback_comp_mixedCycleModuleMap {W : Scheme.{u}}
    [W.Over (Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))] {g' : W ⟶ Y} {f' : W ⟶ Z}
    {f : Y ⟶ X} {g : Z ⟶ X} [f.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))]
    [IsProper g] [IsProper g'] [Flat f] [Flat f'] (H : IsPullback g' f' f g) (e : ℕ)
    [PureRelativeDimension e f] [PureRelativeDimension e f'] (h : j + e = j') :
    mixedCycleModulePullback k f' e h ≫ mixedCycleModuleMap k g' j' =
      mixedCycleModuleMap k g j ≫ mixedCycleModulePullback k f e h := by
  refine mixedCycleModule_hom_ext fun n m α ↦ ?_
  exact (mixedCycleModule_comp_app_f_apply (mixedCycleModulePullback_app_f_apply k f' e h α)
    (mixedCycleModuleMap_app_f_apply k g' _)).trans <|
      (mixedCyclesMap_mixedCyclesPullback_of_isPullback H e h α).trans <| .symm <|
        mixedCycleModule_comp_app_f_apply (mixedCycleModuleMap_app_f_apply k g α)
          (mixedCycleModulePullback_app_f_apply k f e h _)

/-- **The degree formula.** For `f : Y ⟶ X` finite and flat of constant degree `d`, pulling back
mixed cycles along `f` and pushing them forward again is multiplication by `d`, in every bidegree.
This applies to the base changes of the morphism of spectra of a field extension of degree `d`,
separable or not. -/
theorem mixedCycleModulePullback_comp_mixedCycleModuleMap_app_f_apply_of_finrank_eq (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] {d : ℕ} (hd : ∀ x, f.finrank x = d)
    (α : mixedCycles X j n m) :
    ((mixedCycleModulePullback k f 0 (add_zero j) ≫ mixedCycleModuleMap k f j).app
      (op ⦋m⦌)).f n α = d • α :=
  mixedCycleModule_comp_app_f_apply (mixedCycleModulePullback_app_f_apply k f 0 (add_zero j) α) <|
    (mixedCycleModuleMap_app_f_apply k f _).trans
      (mixedCyclesMap_mixedCyclesPullback_of_finrank_eq f hd α)

/-- **The degree formula on the bicomplex of mixed cycles.** For `f : Y ⟶ X` finite and flat of
constant degree `d`, pullback along `f` followed by pushforward is multiplication by `d`. -/
theorem map_mixedCycleModulePullback_comp_map_mixedCycleModuleMap_of_finrank_eq (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] {d : ℕ} (hd : ∀ x, f.finrank x = d) :
    simplicialBicomplexFunctor.map (mixedCycleModulePullback k f 0 (add_zero j)) ≫
        simplicialBicomplexFunctor.map (mixedCycleModuleMap k f j) =
      d • 𝟙 (mixedCycleBicomplex k X j) := by
  rw [← Functor.map_comp]
  refine HomologicalComplex.hom_ext _ _ fun n ↦ HomologicalComplex.hom_ext _ _ fun m ↦ ?_
  rw [HomologicalComplex.nsmul_f_apply, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f,
    HomologicalComplex.id_f]
  -- The terms of the bicomplex are groups of normalized mixed cycles by definition
  -- (`CubicalModule.simplicialBicomplexFunctor_obj_X_X`), so the evaluations are composed as terms.
  refine ModuleCat.hom_ext <| LinearMap.ext fun α ↦ ?_
  rw [ModuleCat.hom_nsmul, ModuleCat.hom_id]
  exact (CubicalModule.simplicialBicomplexFunctor_map_f_f_apply
    (mixedCycleModulePullback k f 0 (add_zero j) ≫ mixedCycleModuleMap k f j) n m α).trans <|
      Subtype.ext <|
        mixedCycleModulePullback_comp_mixedCycleModuleMap_app_f_apply_of_finrank_eq f hd α.val

/-- **The degree formula on the mixed cycle complex.** For `f : Y ⟶ X` finite and flat of constant
degree `d`, pullback along `f` followed by pushforward is multiplication by `d`. -/
theorem total_map_mixedCycleModulePullback_comp_total_map_mixedCycleModuleMap_of_finrank_eq
    (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] {d : ℕ}
    (hd : ∀ x, f.finrank x = d) :
    HomologicalComplex₂.total.map (simplicialBicomplexFunctor.map
        (mixedCycleModulePullback k f 0 (add_zero j))) (ComplexShape.down ℕ) ≫
        HomologicalComplex₂.total.map (simplicialBicomplexFunctor.map (mixedCycleModuleMap k f j))
          (ComplexShape.down ℕ) =
      d • 𝟙 (mixedCycleComplex k X j) := by
  rw [← HomologicalComplex₂.total.map_comp,
    map_mixedCycleModulePullback_comp_map_mixedCycleModuleMap_of_finrank_eq f hd]
  -- `total.map` is the value of the additive functor `totalFunctor`, by definition.
  exact ((HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.down ℕ)).map_nsmul).trans
    (congrArg _ (HomologicalComplex₂.total.map_id _ _))

end Pushforward

/-! ### The inclusions of the axes -/

section Axes

/- In the private lemmas below, `ψ` is a morphism of cubical or simplicial cycles and `φ` one of
mixed cycles, either both flat pullbacks or both proper pushforwards. The lemmas reduce the
compatibility of `ψ` and `φ` with the inclusions of the axes to a statement about cycles. -/

variable {k} in
/-- A morphism of cubical cycles and one of mixed cycles are compatible with `Chow.cubicalToMixed`
if they are on the underlying cycles. -/
private lemma comp_cubicalToMixed [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    {ψ : cubicalCycleModule k X j ⟶ cubicalCycleModule k Y j'}
    {φ : mixedCubicalCycleModule k X j 0 ⟶ mixedCubicalCycleModule k Y j' 0}
    (w : ∀ (n : ℕ) (α : cubicalCycles X j n) (β : mixedCycles X j n 0),
      β.val.val = AlgebraicCycle.pullback (AffineSpace.map _ (𝔸(ULift.{u} (Fin 0); X) ↘ X)) α.val →
      (φ.f n β : mixedCycles Y j' n 0).val.val = AlgebraicCycle.pullback
        (AffineSpace.map _ (𝔸(ULift.{u} (Fin 0); Y) ↘ Y)) (ψ.f n α : cubicalCycles Y j' n).val) :
    ψ ≫ cubicalToMixed k Y j' = cubicalToMixed k X j ≫ φ :=
  CubicalModule.hom_ext fun n ↦ LinearMap.ext fun α ↦ mixedCycles_ext <|
    (coe_cubicalToMixed_f_apply k (ψ.f n α)).trans
      (w n α ((cubicalToMixed k X j).f n α) (coe_cubicalToMixed_f_apply k α)).symm

variable {k} in
private lemma map_comp_cubicalAxisι {ψ : cubicalCycleModule k X j ⟶ cubicalCycleModule k Y j'}
    {φ : mixedCycleModule k X j ⟶ mixedCycleModule k Y j'}
    {φ₀ : mixedCubicalCycleModule k X j 0 ⟶ mixedCubicalCycleModule k Y j' 0}
    (hφ : φ.app (op ⦋0⦌) = φ₀) (w : ψ ≫ cubicalToMixed k Y j' = cubicalToMixed k X j ≫ φ₀) :
    normalizedComplexFunctor.map ψ ≫ cubicalAxisι k Y j' =
      cubicalAxisι k X j ≫ HomologicalComplex₂.total.map
        (simplicialBicomplexFunctor.map φ) (ComplexShape.down ℕ) := by
  -- The row `0` of the bicomplex is the normalized complex in simplex degree `0`, by definition.
  have r : normalizedComplexFunctor.map (φ.app (op ⦋0⦌)) ≫ (mixedCycleBicomplex k Y j').rowZeroι =
      (mixedCycleBicomplex k X j).rowZeroι ≫ HomologicalComplex₂.total.map
        (simplicialBicomplexFunctor.map φ) (ComplexShape.down ℕ) :=
    HomologicalComplex₂.rowZeroι_naturality (simplicialBicomplexFunctor.map φ)
  rw [hφ] at r
  have w' := congrArg normalizedComplexFunctor.map w
  rw [Functor.map_comp, Functor.map_comp] at w'
  rw [cubicalAxisι_def, cubicalAxisι_def]
  exact ((reassoc_of% w') _).trans <| (congrArg _ r).trans (Category.assoc ..).symm

variable {k} in
private lemma map_comp_simplicialToMixedColumn [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    {ψ : simplicialCycleModule k X j ⟶ simplicialCycleModule k Y j'}
    {φ : mixedCycleModule k X j ⟶ mixedCycleModule k Y j'}
    (w : ∀ (m : ℕ) (α : simplicialCycles X j m), (φ.app (op ⦋m⦌)).f 0 (simplicialToMixed j m α) =
      simplicialToMixed j' m (ψ.app (op ⦋m⦌) α)) :
    (AlgebraicTopology.alternatingFaceMapComplex _).map ψ ≫ simplicialToMixedColumn k Y j' =
      simplicialToMixedColumn k X j ≫ (simplicialBicomplexFunctor.map φ).f 0 := by
  refine HomologicalComplex.hom_ext _ _ fun m ↦ ModuleCat.hom_ext <| LinearMap.ext fun α ↦
    Subtype.ext ?_
  let β : simplicialCycles X j m := α
  -- The terms of the column `0` are groups of normalized mixed cycles by definition
  -- (`CubicalModule.simplicialBicomplexFunctor_obj_X_X`), so the evaluations are composed as terms.
  have h₁ := congrArg Subtype.val (simplicialToMixedColumn_f_apply k (ψ.app (op ⦋m⦌) β))
  have h₂ := congrArg (fun δ : (mixedCubicalCycleModule k X j m).normalized 0 ↦
    (φ.app (op ⦋m⦌)).f 0 δ.val) (simplicialToMixedColumn_f_apply k β)
  exact h₁.trans <| (w m β).symm.trans <| h₂.symm.trans <|
    (congrArg Subtype.val (CubicalModule.simplicialBicomplexFunctor_map_f_f_apply φ 0 m _)).symm

variable {k} in
private lemma map_comp_simplicialAxisι
    {ψ : simplicialCycleModule k X j ⟶ simplicialCycleModule k Y j'}
    {φ : mixedCycleModule k X j ⟶ mixedCycleModule k Y j'}
    (w : (AlgebraicTopology.alternatingFaceMapComplex _).map ψ ≫ simplicialToMixedColumn k Y j' =
      simplicialToMixedColumn k X j ≫ (simplicialBicomplexFunctor.map φ).f 0) :
    (AlgebraicTopology.alternatingFaceMapComplex _).map ψ ≫ simplicialAxisι k Y j' =
      simplicialAxisι k X j ≫ HomologicalComplex₂.total.map
        (simplicialBicomplexFunctor.map φ) (ComplexShape.down ℕ) := by
  rw [simplicialAxisι_def, simplicialAxisι_def, reassoc_of% w, Category.assoc,
    HomologicalComplex₂.columnZeroι_naturality]

/-- The identification of cubical cycles with the mixed cycles of simplex degree `0` commutes with
flat pullback. -/
@[reassoc]
theorem cubicalCycleModulePullback_comp_cubicalToMixed (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') :
    cubicalCycleModulePullback k f e h ≫ cubicalToMixed k Y j' =
      cubicalToMixed k X j ≫ mixedCubicalCycleModulePullback k f e h 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  refine comp_cubicalToMixed fun n α β hβ ↦ ?_
  refine (congrArg (fun γ : mixedCycles Y j' n 0 ↦ γ.val.val)
    (mixedCubicalCycleModulePullback_f_apply k f e h β)).trans ?_
  rw [coe_mixedCyclesPullback, hβ, coe_cubicalCycleModulePullback_f_apply,
    coe_cubicalCyclesPullback]
  exact AlgebraicCycle.pullback_pullback_of_isPullback
    (isPullback_map_of_isPullback _ (isPullback_map f)) _

/-- The identification of cubical cycles with the mixed cycles of simplex degree `0` commutes with
proper pushforward. -/
@[reassoc]
theorem cubicalCycleModuleMap_comp_cubicalToMixed (f : X ⟶ Y) [IsProper f] :
    cubicalCycleModuleMap k f j ≫ cubicalToMixed k Y j =
      cubicalToMixed k X j ≫ mixedCubicalCycleModuleMap k f j 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  refine comp_cubicalToMixed fun n α β hβ ↦ ?_
  refine (congrArg (fun γ : mixedCycles Y j n 0 ↦ γ.val.val)
    (mixedCubicalCycleModuleMap_f_apply k f β)).trans ?_
  rw [coe_mixedCyclesMap, hβ, cubicalCycleModuleMap_f_apply, coe_cubicalCyclesMap]
  exact AlgebraicCycle.map_height_pullback_of_isPullback k
    (isPullback_map_of_isPullback _ (isPullback_map f)) _

/-- **The inclusion of the cube axis commutes with flat pullback**, in particular with restriction
to an open subscheme. -/
@[reassoc]
theorem map_cubicalCycleModulePullback_comp_cubicalAxisι (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') :
    normalizedComplexFunctor.map (cubicalCycleModulePullback k f e h) ≫ cubicalAxisι k Y j' =
      cubicalAxisι k X j ≫ HomologicalComplex₂.total.map
        (simplicialBicomplexFunctor.map (mixedCycleModulePullback k f e h)) (ComplexShape.down ℕ) :=
  map_comp_cubicalAxisι (mixedCycleModulePullback_app k f e h 0)
    (cubicalCycleModulePullback_comp_cubicalToMixed k f e h)

/-- **The inclusion of the cube axis commutes with proper pushforward.** -/
@[reassoc]
theorem map_cubicalCycleModuleMap_comp_cubicalAxisι (f : X ⟶ Y) [IsProper f] :
    normalizedComplexFunctor.map (cubicalCycleModuleMap k f j) ≫ cubicalAxisι k Y j =
      cubicalAxisι k X j ≫ HomologicalComplex₂.total.map
        (simplicialBicomplexFunctor.map (mixedCycleModuleMap k f j)) (ComplexShape.down ℕ) :=
  map_comp_cubicalAxisι (mixedCycleModuleMap_app k f 0)
    (cubicalCycleModuleMap_comp_cubicalToMixed k f)

/-- The identification of simplicial cycles with the mixed cycles of cube degree `0` commutes with
pullback. -/
lemma mixedCyclesPullback_simplicialToMixed [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j')
    (α : simplicialCycles X j m) :
    mixedCyclesPullback k f e h 0 m (simplicialToMixed j m α) =
      simplicialToMixed j' m ⟨(simplicialCyclesPullback k f e j m α).val,
        h ▸ (simplicialCyclesPullback k f e j m α).property⟩ := by
  apply mixedCycles_ext
  rw [coe_mixedCyclesPullback, coe_simplicialToMixed, coe_simplicialToMixed,
    coe_simplicialCyclesPullback]
  exact AlgebraicCycle.pullback_pullback_of_isPullback (isPullback_map _) _

omit [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] in
/-- The identification of simplicial cycles with the mixed cycles of cube degree `0` commutes with
pushforward along universally closed morphisms. -/
lemma mixedCyclesMap_simplicialToMixed [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : X ⟶ Y)
    [UniversallyClosed f] (α : simplicialCycles X j m) :
    mixedCyclesMap f j 0 m (simplicialToMixed j m α) =
      simplicialToMixed j m (simplicialCyclesMap f j m α) := by
  let F := AffineSpace.map (ULift.{u} (Fin m)) f
  let p := 𝔸(ULift.{u} (Fin 0); 𝔸(ULift.{u} (Fin m); X)) ↘ 𝔸(ULift.{u} (Fin m); X)
  let q := 𝔸(ULift.{u} (Fin 0); 𝔸(ULift.{u} (Fin m); Y)) ↘ 𝔸(ULift.{u} (Fin m); Y)
  apply mixedCycles_ext
  rw [coe_mixedCyclesMap, coe_simplicialToMixed, coe_simplicialToMixed, coe_simplicialCyclesMap]
  -- The projections `p` and `q` from the `0`-cubes are isomorphisms, so pushing forward along `p`
  -- is inverse to pulling back, and it is enough to compare the pushforwards along `q`.
  have hp : AlgebraicCycle.map p height height (AlgebraicCycle.pullback p α.val) = α.val := by
    ext x
    obtain ⟨x, rfl⟩ := p.surjective x
    rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.pullback_apply,
      AlgebraicCycle.pullbackMultiplicity_eq_one_of_isOpenImmersion, Nat.cast_one, mul_one]
  have hq (β : AlgebraicCycle _ ℤ) : AlgebraicCycle.map q height height
      (AlgebraicCycle.map (AffineSpace.map _ F) height height β) =
        AlgebraicCycle.map F height height (AlgebraicCycle.map p height height β) := by
    rw [← AlgebraicCycle.map_height_comp_of_specializingMap _ q
        (Scheme.Hom.isClosedMap _).specializingMap q.isClosedMap.specializingMap,
      ← AlgebraicCycle.map_height_comp_of_specializingMap p F
        p.isClosedMap.specializingMap F.isClosedMap.specializingMap]
    simp only [p, q, AffineSpace.map_over]
  ext y
  rw [AlgebraicCycle.pullback_apply, AlgebraicCycle.pullbackMultiplicity_eq_one_of_isOpenImmersion,
    Nat.cast_one, mul_one, ← AlgebraicCycle.map_height_apply_of_isClosedImmersion q, hq, hp]

/-- The identification of Bloch's cycle complex with the column `0` of the bicomplex of mixed cycles
commutes with flat pullback. -/
@[reassoc]
theorem map_simplicialCycleModulePullback_comp_simplicialToMixedColumn (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') :
    (AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialCycleModulePullback k f e h) ≫
        simplicialToMixedColumn k Y j' =
      simplicialToMixedColumn k X j ≫
        (simplicialBicomplexFunctor.map (mixedCycleModulePullback k f e h)).f 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  exact map_comp_simplicialToMixedColumn fun m α ↦
    (mixedCycleModulePullback_app_f_apply k f e h _).trans <|
      (mixedCyclesPullback_simplicialToMixed k f e h α).trans <|
        congrArg (simplicialToMixed j' m)
          (Subtype.ext (coe_simplicialCycleModulePullback_app_apply f e h α).symm)

/-- The identification of Bloch's cycle complex with the column `0` of the bicomplex of mixed cycles
commutes with proper pushforward. -/
@[reassoc]
theorem map_simplicialCycleModuleMap_comp_simplicialToMixedColumn (f : X ⟶ Y) [IsProper f] :
    (AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialCycleModuleMap k f j) ≫
        simplicialToMixedColumn k Y j =
      simplicialToMixedColumn k X j ≫
        (simplicialBicomplexFunctor.map (mixedCycleModuleMap k f j)).f 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  exact map_comp_simplicialToMixedColumn fun m α ↦
    (mixedCycleModuleMap_app_f_apply k f _).trans <|
      (mixedCyclesMap_simplicialToMixed f α).trans <|
        congrArg (simplicialToMixed j m) (simplicialCycleModuleMap_app_apply k f α).symm

/-- **The inclusion of the simplex axis commutes with flat pullback**, in particular with
restriction to an open subscheme. -/
@[reassoc]
theorem map_simplicialCycleModulePullback_comp_simplicialAxisι (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') :
    (AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialCycleModulePullback k f e h) ≫
        simplicialAxisι k Y j' =
      simplicialAxisι k X j ≫ HomologicalComplex₂.total.map
        (simplicialBicomplexFunctor.map (mixedCycleModulePullback k f e h)) (ComplexShape.down ℕ) :=
  map_comp_simplicialAxisι (map_simplicialCycleModulePullback_comp_simplicialToMixedColumn k f e h)

/-- **The inclusion of the simplex axis commutes with proper pushforward.** -/
@[reassoc]
theorem map_simplicialCycleModuleMap_comp_simplicialAxisι (f : X ⟶ Y) [IsProper f] :
    (AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialCycleModuleMap k f j) ≫
        simplicialAxisι k Y j =
      simplicialAxisι k X j ≫ HomologicalComplex₂.total.map
        (simplicialBicomplexFunctor.map (mixedCycleModuleMap k f j)) (ComplexShape.down ℕ) :=
  map_comp_simplicialAxisι (map_simplicialCycleModuleMap_comp_simplicialToMixedColumn k f)

end Axes

end TauCeti.AlgebraicGeometry.Chow
