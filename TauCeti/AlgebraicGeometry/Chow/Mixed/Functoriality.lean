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
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over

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
homotopy. The maps on the mixed cycle complexes `Chow.mixedCycleComplex k X j` are obtained by
applying the functor `CubicalModule.simplicialTotalFunctor` to these morphisms.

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
* `Chow.mixedCycleModulePullback_comp_mixedCycleModuleMap_of_finrank_eq`: the degree formula
  `f_* f^* = d`.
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

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.AffineSpace
open TauCeti.CubicalModule (normalizedComplexFunctor simplicialBicomplexFunctor
  simplicialTotalFunctor)
open scoped Simplicial

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
  {j j' j'' : ℤ} {n m : ℕ}

/- Morphisms out of `mixedCycleModule` are compared on the mixed cycles in each bidegree; these are
its cubes by definition (`mixedCycleModule_obj` and `mixedCubicalCycleModule_X`), which `rw` and
`simp` do not see. For the same reason the equalities of values below are composed as terms; the
value of a composite of morphisms is the composite of the values by definition. -/
variable {k} in
private lemma mixedCycleModule_hom_ext {M : SimplicialObject (CubicalModule.{u} ℤ)}
    {φ ψ : mixedCycleModule k X j ⟶ M}
    (h : ∀ (n m : ℕ) (α : mixedCycles X j n m),
      (φ.app (op ⦋m⦌)).f n α = (ψ.app (op ⦋m⦌)).f n α) : φ = ψ := by
  ext l : 1
  obtain ⟨l⟩ := l
  induction l using SimplexCategory.rec with
  | _ m =>
    refine CubicalModule.hom_ext fun n ↦ LinearMap.ext fun α ↦ ?_
    exact h n m α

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

/-- In each simplex degree the pullback is the pullback of cubical abelian groups. -/
@[simp]
theorem mixedCycleModulePullback_app (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') (m : ℕ) :
    (mixedCycleModulePullback k f e h).app (op ⦋m⦌) =
      mixedCubicalCycleModulePullback k f e h m := by
  rw [mixedCycleModulePullback]
  generalize_proofs h₁ h₂
  exact SimplicialObject.homOfFaceDegeneracy_app _ h₁ h₂ m

private lemma mixedCycleModulePullback_app_f_apply (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') (α : mixedCycles X j n m) :
    ((mixedCycleModulePullback k f e h).app (op ⦋m⦌)).f n α = mixedCyclesPullback k f e h n m α :=
  congr(($(mixedCycleModulePullback_app k f e h m)).f n α) |>.trans
    (mixedCubicalCycleModulePullback_f_apply k f e h α)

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
  have h₁ := congrArg (((mixedCycleModulePullback k f e hf).app (op ⦋m⦌)).f n)
    (mixedCycleModulePullback_app_f_apply k g e' hg α)
  have h₂ := mixedCycleModulePullback_app_f_apply k f e hf (mixedCyclesPullback k g e' hg n m α)
  exact (mixedCycleModulePullback_app_f_apply k (f ≫ g) d h α).trans <|
    congr($(mixedCyclesPullback_comp f g e e' d h hg hf) α).trans (h₁.trans h₂).symm

end Pullback

/-! ### Proper pushforward -/

section Pushforward

/-- **Proper pushforward of mixed cycles** in simplex degree `m`, as a morphism of cubical abelian
groups. It preserves the dimension grading. -/
def mixedCubicalCycleModuleMap (f : X ⟶ Y) [IsProper f] (j : ℤ) (m : ℕ) :
    mixedCubicalCycleModule k X j m ⟶ mixedCubicalCycleModule k Y j m :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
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
@[simp]
theorem mixedCycleModuleMap_app (f : X ⟶ Y) [IsProper f] (m : ℕ) :
    (mixedCycleModuleMap k f j).app (op ⦋m⦌) = mixedCubicalCycleModuleMap k f j m := by
  rw [mixedCycleModuleMap]
  generalize_proofs h₁ h₂
  exact SimplicialObject.homOfFaceDegeneracy_app _ h₁ h₂ m

private lemma mixedCycleModuleMap_app_f_apply (f : X ⟶ Y) [IsProper f] (α : mixedCycles X j n m) :
    ((mixedCycleModuleMap k f j).app (op ⦋m⦌)).f n α = mixedCyclesMap f j n m α :=
  congr(($(mixedCycleModuleMap_app k f (j := j) m)).f n α) |>.trans
    (mixedCubicalCycleModuleMap_f_apply k f α)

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
  have h₁ := congrArg (((mixedCycleModuleMap k g j).app (op ⦋m⦌)).f n)
    (mixedCycleModuleMap_app_f_apply k f α)
  have h₂ := mixedCycleModuleMap_app_f_apply k g (mixedCyclesMap f j n m α)
  exact (mixedCycleModuleMap_app_f_apply k (f ≫ g) α).trans <|
    congr($(mixedCyclesMap_comp f g) α).trans (h₁.trans h₂).symm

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
  have h₁ := congrArg (((mixedCycleModuleMap k g' j').app (op ⦋m⦌)).f n)
    (mixedCycleModulePullback_app_f_apply k f' e h α)
  have h₂ := mixedCycleModuleMap_app_f_apply k g' (mixedCyclesPullback k f' e h n m α)
  have h₃ := congrArg (((mixedCycleModulePullback k f e h).app (op ⦋m⦌)).f n)
    (mixedCycleModuleMap_app_f_apply k g α)
  have h₄ := mixedCycleModulePullback_app_f_apply k f e h (mixedCyclesMap g j n m α)
  exact (h₁.trans h₂).trans <|
    (mixedCyclesMap_mixedCyclesPullback_of_isPullback H e h α).trans (h₃.trans h₄).symm

/-- **The degree formula.** For `f : Y ⟶ X` finite and flat of constant degree `d`, pulling back
mixed cycles along `f` and pushing them forward again is multiplication by `d`. This applies to the
base changes of the morphism of spectra of a field extension of degree `d`, separable or not. -/
theorem mixedCycleModulePullback_comp_mixedCycleModuleMap_of_finrank_eq (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] {d : ℕ} (hd : ∀ x, f.finrank x = d)
    (α : mixedCycles X j n m) :
    ((mixedCycleModulePullback k f 0 (add_zero j) ≫ mixedCycleModuleMap k f j).app
      (op ⦋m⦌)).f n α = d • α := by
  have h₁ := congrArg (((mixedCycleModuleMap k f j).app (op ⦋m⦌)).f n)
    (mixedCycleModulePullback_app_f_apply k f 0 (add_zero j) α)
  have h₂ := mixedCycleModuleMap_app_f_apply k f (mixedCyclesPullback k f 0 (add_zero j) n m α)
  exact (h₁.trans h₂).trans (mixedCyclesMap_mixedCyclesPullback_of_finrank_eq f hd α)

end Pushforward

/-! ### The inclusions of the axes -/

section Axes

/-- The identification of cubical cycles with the mixed cycles of simplex degree `0` commutes with
flat pullback. -/
@[reassoc]
theorem cubicalCycleModulePullback_comp_cubicalToMixed (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') :
    cubicalCycleModulePullback k f e h ≫ cubicalToMixed k Y j' =
      cubicalToMixed k X j ≫ mixedCubicalCycleModulePullback k f e h 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  refine CubicalModule.hom_ext fun n ↦ LinearMap.ext fun α ↦ mixedCycles_ext ?_
  let β : mixedCycles X j n 0 := (cubicalToMixed k X j).f n α
  have h₁ := (coe_cubicalToMixed_f_apply k ((cubicalCycleModulePullback k f e h).f n α)).trans
    (congrArg _ ((coe_cubicalCycleModulePullback_f_apply f e h α).trans
      (coe_cubicalCyclesPullback f e α)))
  have h₂ := (congrArg (fun β : mixedCycles Y j' n 0 ↦ β.val.val)
    (mixedCubicalCycleModulePullback_f_apply k f e h β)).trans
      ((coe_mixedCyclesPullback f e h β).trans (congrArg _ (coe_cubicalToMixed_f_apply k α)))
  exact h₁.trans <| (AlgebraicCycle.pullback_pullback_of_isPullback
    (isPullback_map_of_isPullback _ (isPullback_map f)) _).symm.trans h₂.symm

/-- The identification of cubical cycles with the mixed cycles of simplex degree `0` commutes with
proper pushforward. -/
@[reassoc]
theorem cubicalCycleModuleMap_comp_cubicalToMixed (f : X ⟶ Y) [IsProper f] :
    cubicalCycleModuleMap k f j ≫ cubicalToMixed k Y j =
      cubicalToMixed k X j ≫ mixedCubicalCycleModuleMap k f j 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  refine CubicalModule.hom_ext fun n ↦ LinearMap.ext fun α ↦ mixedCycles_ext ?_
  let β : mixedCycles X j n 0 := (cubicalToMixed k X j).f n α
  have h₁ := (coe_cubicalToMixed_f_apply k ((cubicalCycleModuleMap k f j).f n α)).trans
    (congrArg _ ((congrArg Subtype.val (cubicalCycleModuleMap_f_apply k f α)).trans
      (coe_cubicalCyclesMap f α)))
  have h₂ := (congrArg (fun β : mixedCycles Y j n 0 ↦ β.val.val)
    (mixedCubicalCycleModuleMap_f_apply k f β)).trans
      ((coe_mixedCyclesMap f β).trans (congrArg _ (coe_cubicalToMixed_f_apply k α)))
  exact h₁.trans <| (AlgebraicCycle.map_height_pullback_of_isPullback k
    (isPullback_map_of_isPullback _ (isPullback_map f)) _).symm.trans h₂.symm

/-- **The inclusion of the cube axis commutes with flat pullback**, in particular with restriction
to an open subscheme. -/
@[reassoc]
theorem map_cubicalCycleModulePullback_comp_cubicalAxisι (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') :
    normalizedComplexFunctor.map (cubicalCycleModulePullback k f e h) ≫ cubicalAxisι k Y j' =
      cubicalAxisι k X j ≫ simplicialTotalFunctor.map (mixedCycleModulePullback k f e h) := by
  have w := congrArg normalizedComplexFunctor.map
    (cubicalCycleModulePullback_comp_cubicalToMixed k f e h)
  rw [Functor.map_comp, Functor.map_comp] at w
  have r := CubicalModule.normalizedComplexFunctor_map_app_comp_rowZeroι
    (mixedCycleModulePullback k f e h)
  rw [mixedCycleModulePullback_app] at r
  rw [cubicalAxisι_def, cubicalAxisι_def]
  exact ((reassoc_of% w) _).trans <|
    (congrArg _ r).trans (Category.assoc ..).symm

/-- **The inclusion of the cube axis commutes with proper pushforward.** -/
@[reassoc]
theorem map_cubicalCycleModuleMap_comp_cubicalAxisι (f : X ⟶ Y) [IsProper f] :
    normalizedComplexFunctor.map (cubicalCycleModuleMap k f j) ≫ cubicalAxisι k Y j =
      cubicalAxisι k X j ≫ simplicialTotalFunctor.map (mixedCycleModuleMap k f j) := by
  have w := congrArg normalizedComplexFunctor.map
    (cubicalCycleModuleMap_comp_cubicalToMixed k f (j := j))
  rw [Functor.map_comp, Functor.map_comp] at w
  have r := CubicalModule.normalizedComplexFunctor_map_app_comp_rowZeroι
    (mixedCycleModuleMap k f j)
  rw [mixedCycleModuleMap_app] at r
  rw [cubicalAxisι_def, cubicalAxisι_def]
  exact ((reassoc_of% w) _).trans <|
    (congrArg _ r).trans (Category.assoc ..).symm

/-- The identification of simplicial cycles with the mixed cycles of cube degree `0` commutes with
pullback. -/
lemma mixedCyclesPullback_simplicialToMixed [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f]
    (α : simplicialCycles X j m) :
    mixedCyclesPullback k f e rfl 0 m (simplicialToMixed j m α) =
      simplicialToMixed (j + e) m (simplicialCyclesPullback k f e j m α) := by
  apply mixedCycles_ext
  rw [coe_mixedCyclesPullback, coe_simplicialToMixed, coe_simplicialToMixed,
    coe_simplicialCyclesPullback]
  exact AlgebraicCycle.pullback_pullback_of_isPullback (isPullback_map _) _

include k in
omit [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
/-- The identification of simplicial cycles with the mixed cycles of cube degree `0` commutes with
pushforward along universally closed morphisms locally of finite type to a scheme locally of finite
type over a field `k`. -/
lemma mixedCyclesMap_simplicialToMixed [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : X ⟶ Y)
    [LocallyOfFiniteType f] [UniversallyClosed f] (α : simplicialCycles X j m) :
    mixedCyclesMap f j 0 m (simplicialToMixed j m α) =
      simplicialToMixed j m (simplicialCyclesMap f j m α) := by
  apply mixedCycles_ext
  rw [coe_mixedCyclesMap, coe_simplicialToMixed, coe_simplicialToMixed, coe_simplicialCyclesMap]
  exact AlgebraicCycle.map_height_pullback_of_isPullback k (isPullback_map _) _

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
  subst h
  refine HomologicalComplex.hom_ext _ _ fun m ↦ ModuleCat.hom_ext <| LinearMap.ext fun α ↦
    Subtype.ext ?_
  let β : simplicialCycles X j m := α
  let γ := mixedCycleModulePullback k f e (rfl : j + e = _)
  have h₁ := congrArg Subtype.val (simplicialToMixedColumn_f_apply k
    ((simplicialCycleModulePullback k f e rfl).app (op ⦋m⦌) β))
  have h₂ := congrArg (fun δ : (mixedCubicalCycleModule k X j m).normalized 0 ↦
    (γ.app (op ⦋m⦌)).f 0 δ.val) (simplicialToMixedColumn_f_apply k β)
  exact h₁.trans <| (congrArg (simplicialToMixed (j + e) m)
    (simplicialCycleModulePullback_app_apply f e β)).trans <|
      (mixedCyclesPullback_simplicialToMixed k f e β).symm.trans <|
        (mixedCycleModulePullback_app_f_apply k f e rfl (simplicialToMixed j m β)).symm.trans
          h₂.symm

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
  refine HomologicalComplex.hom_ext _ _ fun m ↦ ModuleCat.hom_ext <| LinearMap.ext fun α ↦
    Subtype.ext ?_
  let β : simplicialCycles X j m := α
  have h₁ := congrArg Subtype.val (simplicialToMixedColumn_f_apply k
    ((simplicialCycleModuleMap k f j).app (op ⦋m⦌) β))
  have h₂ := congrArg (fun δ : (mixedCubicalCycleModule k X j m).normalized 0 ↦
    ((mixedCycleModuleMap k f j).app (op ⦋m⦌)).f 0 δ.val) (simplicialToMixedColumn_f_apply k β)
  exact h₁.trans <| (congrArg (simplicialToMixed j m)
    (simplicialCycleModuleMap_app_apply k f β)).trans <|
      (mixedCyclesMap_simplicialToMixed k f β).symm.trans <|
        (mixedCycleModuleMap_app_f_apply k f (simplicialToMixed j m β)).symm.trans h₂.symm

/-- **The inclusion of the simplex axis commutes with flat pullback**, in particular with
restriction to an open subscheme. -/
@[reassoc]
theorem map_simplicialCycleModulePullback_comp_simplicialAxisι (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') :
    (AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialCycleModulePullback k f e h) ≫
        simplicialAxisι k Y j' =
      simplicialAxisι k X j ≫ simplicialTotalFunctor.map (mixedCycleModulePullback k f e h) := by
  rw [simplicialAxisι_def, simplicialAxisι_def,
    map_simplicialCycleModulePullback_comp_simplicialToMixedColumn_assoc]
  have r := HomologicalComplex₂.columnZeroι_naturality (mixedCycleBicomplex k X j)
    (simplicialBicomplexFunctor.map (mixedCycleModulePullback k f e h))
  exact (congrArg _ r).trans (Category.assoc ..).symm

/-- **The inclusion of the simplex axis commutes with proper pushforward.** -/
@[reassoc]
theorem map_simplicialCycleModuleMap_comp_simplicialAxisι (f : X ⟶ Y) [IsProper f] :
    (AlgebraicTopology.alternatingFaceMapComplex _).map (simplicialCycleModuleMap k f j) ≫
        simplicialAxisι k Y j =
      simplicialAxisι k X j ≫ simplicialTotalFunctor.map (mixedCycleModuleMap k f j) := by
  rw [simplicialAxisι_def, simplicialAxisι_def,
    map_simplicialCycleModuleMap_comp_simplicialToMixedColumn_assoc]
  have r := HomologicalComplex₂.columnZeroι_naturality (mixedCycleBicomplex k X j)
    (simplicialBicomplexFunctor.map (mixedCycleModuleMap k f j))
  exact (congrArg _ r).trans (Category.assoc ..).symm

end Axes

end TauCeti.AlgebraicGeometry.Chow
