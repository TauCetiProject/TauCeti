/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Cubical.Degeneracy
public import TauCeti.AlgebraicTopology.CubicalModule.Normalized
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic

/-!
# The cubical cycle complex

Let `X` be a scheme locally of finite type over a field `k`. The face-admissible cycles on the cubes
`𝔸ⁿ_X` form, with the intersections with the faces and the pullbacks along the coordinate
projections, a cubical abelian group (`Chow.cubicalCycleModule`). Its normalized complex is the
cubical cycle complex of `X` (`Chow.cubicalCycleComplex`): in degree `n` it consists of the
admissible cycles of dimension `j + n` on `𝔸ⁿ_X` whose faces `x_i = 1` all vanish, with the
differential `∑ᵢ (-1)ⁱ (∂ᵢ⁰ - ∂ᵢ^∞)`, coordinates numbered from `0`, where `∂ᵢ⁰` and `∂ᵢ^∞` are the
faces at `x_i = 0` and at `x_i = 1`. In the coordinate `t / (t - 1)` on `□ = ℙ¹ \ {1}` these are the
faces `t = 0` and `t = ∞`. By definition, the homology groups of this complex are the cubical higher
Chow groups of `X` in dimension grading `j`; on an equidimensional `X` of dimension `d` this is the
grading by codimension `p = d - j`.

The theory of cubical modules applies to it. In particular the inclusion of the normalized cycles
identifies the complex with the quotient of all admissible cycles by the degenerate ones
(`CubicalModule.normalizedComplexIsoDegeneracyQuotient`), naturally for the maps below.

The construction is contravariant for flat morphisms of pure relative dimension, with the
corresponding shift of the dimension grading, and covariant for proper morphisms, and the two are
compatible in cartesian squares. The maps on complexes are obtained by applying
`CubicalModule.normalizedComplexFunctor` to morphisms of cubical modules.

If `X` has dimension at most `d`, then all cycles of positive cube degree in the grading `j = d` are
degenerate, so the complex is concentrated in degree zero. Without normalization there would be a
contribution of the cubes `𝔸ⁿ_X` themselves in every degree.

## Main declarations

* `Chow.cubicalCycleModule`: the cubical abelian group of face-admissible cycles.
* `Chow.cubicalCycleComplex`: its normalized complex.
* `Chow.cubicalCycleModulePullback`: the pullback along a flat morphism of pure relative dimension,
  with `Chow.cubicalCycleModulePullback_id` and `Chow.cubicalCycleModulePullback_comp`.
  `Chow.cubicalCycleModulePullback_comp_eq_comp` is the version for a commutative square, and
  `Chow.isIso_cubicalCycleModulePullback` says that the pullback along an isomorphism is an
  isomorphism.
* `Chow.cubicalCycleModuleMap`: the pushforward along a proper morphism, with
  `Chow.cubicalCycleModuleMap_id` and `Chow.cubicalCycleModuleMap_comp`.
* `Chow.cubicalCycleModulePullback_comp_cubicalCycleModuleMap`: base change.
* `Chow.cubicalCycleComplexXZeroEquiv`: in degree zero the complex is the group of cycles on `X`.
  By `Chow.coe_cubicalCycleComplexXZeroEquiv_cubicalCycleModulePullback` and
  `Chow.cubicalCycleComplexXZeroEquiv_cubicalCycleModuleMap` the maps of complexes are there the
  pullback and the pushforward of cycles.
* `Chow.isZero_cubicalCycleComplex_X_succ_of_dim_le`: in the top dimension grading the complex is
  concentrated in degree zero.

## References

* J. I. Burgos Gil and E. Feliu, [*Higher arithmetic Chow groups*](https://arxiv.org/abs/0907.5169),
  §1.6, §2.1 and §2.2.
* M. Levine, *Bloch's higher Chow groups revisited*, Astérisque 226 (1994), 235–320.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k]

/-- The **cubical abelian group of cycles** of a scheme `X` locally of finite type over a field, in
dimension grading `j`: its `n`-cubes are the face-admissible cycles of dimension `j + n` on `𝔸ⁿ_X`.
The face at `false` is the intersection with `x_i = 0`, the face at `true` that with `x_i = 1`, and
the degeneracies are the pullbacks along the coordinate projections. -/
@[expose] def cubicalCycleModule (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) : CubicalModule.{u} ℤ :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  { X n := ModuleCat.of ℤ (cubicalCycles X j n)
    face i ε := (cubicalFace k j i ε).toIntLinearMap
    degen i := (cubicalCyclesDegen j i).toIntLinearMap
    face_comp_face i l ε η :=
      LinearMap.ext fun α ↦ congr($(cubicalFace_comp_cubicalFace k i l ε η) α)
    face_comp_degen_self i ε := LinearMap.ext (cubicalFace_cubicalCyclesDegen_self k i ε)
    face_comp_degen l i ε := LinearMap.ext (cubicalFace_succAbove_cubicalCyclesDegen k l i ε)
    degen_comp_degen i l :=
      LinearMap.ext fun α ↦ congr($(cubicalCyclesDegen_comp_cubicalCyclesDegen i l) α) }

/-- The **cubical cycle complex** of a scheme `X` locally of finite type over a field, in dimension
grading `j`: the normalized complex of `cubicalCycleModule k X j`. Its homology groups are the
cubical higher Chow groups of `X`. -/
abbrev cubicalCycleComplex (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (cubicalCycleModule k X j).normalizedComplex

variable {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [Z.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
  {j j' j'' : ℤ} {n : ℕ}

/-- The `n`-cubes are the face-admissible cycles on the `n`-cube over `X`. -/
@[simp]
theorem cubicalCycleModule_X (n : ℕ) :
    (cubicalCycleModule k X j).X n = ModuleCat.of ℤ (cubicalCycles X j n) :=
  (rfl)

/-- The faces are the face maps on cubical cycles. -/
@[simp]
theorem cubicalCycleModule_face_apply [IsLocallyNoetherian X] (i : Fin (n + 1)) (ε : Bool)
    (α : cubicalCycles X j (n + 1)) :
    (cubicalCycleModule k X j).face i ε α = cubicalFace k j i ε α :=
  (rfl)

/-- The degeneracies are the degeneracy maps on cubical cycles. -/
@[simp]
theorem cubicalCycleModule_degen_apply [IsLocallyNoetherian X] (i : Fin (n + 1))
    (α : cubicalCycles X j n) :
    (cubicalCycleModule k X j).degen i α = cubicalCyclesDegen j i α :=
  (rfl)

/-! ### Flat pullback -/

section Pullback

/-- **Flat pullback of cubical cycles**, as a morphism of cubical abelian groups: for `f : Y ⟶ X`
flat of pure relative dimension `e`, from dimension grading `j` to `j' = j + e`. -/
def cubicalCycleModulePullback (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (h : j + e = j') :
    cubicalCycleModule k X j ⟶ cubicalCycleModule k Y j' :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  { f n := ((AddSubgroup.inclusion (h ▸ le_rfl :
        cubicalCycles Y (j + e) n ≤ cubicalCycles Y j' n)).comp
          (cubicalCyclesPullback k f e j n)).toIntLinearMap
    face_comp_f i ε := by
      subst h
      exact LinearMap.ext fun α ↦ (cubicalCyclesPullback_cubicalFace k f e i ε α).symm
    degen_comp_f i := by
      subst h
      exact LinearMap.ext fun α ↦ (cubicalCyclesPullback_cubicalCyclesDegen k f e i α).symm }

variable {k}

/-- The underlying cycle of a pullback is the pullback of cubical cycles. -/
@[simp]
theorem coe_cubicalCycleModulePullback_f_apply (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') (α : cubicalCycles X j n) :
    ((cubicalCycleModulePullback k f e h).f n α : cubicalCycles Y j' n).val =
      (cubicalCyclesPullback k f e j n α).val :=
  (rfl)

/-- In each degree the pullback to the dimension grading `j + e` is the pullback of cubical
cycles. -/
@[simp]
theorem cubicalCycleModulePullback_f_apply (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (α : cubicalCycles X j n) :
    (cubicalCycleModulePullback k f e rfl).f n α = cubicalCyclesPullback k f e j n α :=
  Subtype.ext (coe_cubicalCycleModulePullback_f_apply f e rfl α)

/-- Along an open immersion the pullback is the restriction of cubical cycles. -/
theorem cubicalCycleModulePullback_f_apply_eq_cubicalCyclesRestrict (f : Y ⟶ X) [IsOpenImmersion f]
    [f.IsOver (Spec (.of k))] (α : cubicalCycles X j n) :
    (cubicalCycleModulePullback k f 0 (j' := j) (by simp)).f n α =
      cubicalCyclesRestrict k f j n α :=
  Subtype.ext (coe_cubicalCyclesPullback_eq_coe_cubicalCyclesRestrict f α)

/-- Pullback along the identity is the identity. -/
@[simp]
theorem cubicalCycleModulePullback_id :
    cubicalCycleModulePullback k (𝟙 X) 0 (j := j) (j' := j) (by simp) = 𝟙 _ :=
  CubicalModule.hom_ext fun _ ↦ LinearMap.ext fun α ↦ Subtype.ext (coe_cubicalCyclesPullback_id α)

/-- Flat pullback is functorial. -/
@[reassoc]
theorem cubicalCycleModulePullback_comp (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (g : X ⟶ Z) [Flat g] [g.IsOver (Spec (.of k))] (e e' d : ℕ) [PureRelativeDimension e f]
    [PureRelativeDimension e' g] [PureRelativeDimension d (f ≫ g)] (h : j + d = j'')
    (hg : j + e' = j') (hf : j' + e = j'') :
    cubicalCycleModulePullback k (f ≫ g) d h =
      cubicalCycleModulePullback k g e' hg ≫ cubicalCycleModulePullback k f e hf := by
  subst hg
  exact CubicalModule.hom_ext fun _ ↦ LinearMap.ext fun α ↦
    Subtype.ext (coe_cubicalCyclesPullback_comp f g e e' d α)

/-- Flat pullback turns commutative squares of flat morphisms into commutative squares of cubical
abelian groups. -/
theorem cubicalCycleModulePullback_comp_eq_comp {X' : Scheme.{u}} [X'.Over (Spec (.of k))]
    [LocallyOfFiniteType (X' ↘ Spec (.of k))] {f : Y ⟶ X} {g : X ⟶ Z} {f' : Y ⟶ X'} {g' : X' ⟶ Z}
    [Flat f] [Flat g] [Flat f'] [Flat g'] [f.IsOver (Spec (.of k))] [g.IsOver (Spec (.of k))]
    [f'.IsOver (Spec (.of k))] [g'.IsOver (Spec (.of k))] (w : f ≫ g = f' ≫ g')
    {e₁ e₂ e₁' e₂' : ℕ} [PureRelativeDimension e₁ f] [PureRelativeDimension e₂ g]
    [PureRelativeDimension e₁' f'] [PureRelativeDimension e₂' g'] {i i' : ℤ} (hg : j + e₂ = i)
    (hf : i + e₁ = j'') (hg' : j + e₂' = i') (hf' : i' + e₁' = j'') :
    cubicalCycleModulePullback k g e₂ hg ≫ cubicalCycleModulePullback k f e₁ hf =
      cubicalCycleModulePullback k g' e₂' hg' ≫ cubicalCycleModulePullback k f' e₁' hf' := by
  have h₁ := PureRelativeDimension.comp_of_generalizingMap k f g (Flat.generalizingMap f) e₁ e₂
  have h₂ : PureRelativeDimension (e₁ + e₂) (f' ≫ g') := w ▸ h₁
  have hd : j + ((e₁ + e₂ : ℕ) : ℤ) = j'' := by push_cast; lia
  rw [← cubicalCycleModulePullback_comp f g e₁ e₂ (e₁ + e₂) hd hg hf,
    ← cubicalCycleModulePullback_comp f' g' e₁' e₂' (e₁ + e₂) hd hg' hf']
  simp only [w]

/-- Pullback of cubical cycles along an isomorphism is an isomorphism. -/
instance isIso_cubicalCycleModulePullback (f : Y ⟶ X) [IsIso f] [f.IsOver (Spec (.of k))]
    (h : j + (0 : ℕ) = j') : IsIso (cubicalCycleModulePullback k f 0 h) := by
  obtain rfl : j = j' := by simpa using h
  refine ⟨cubicalCycleModulePullback k (inv f) 0 h, ?_, ?_⟩
  · refine (cubicalCycleModulePullback_comp_eq_comp (f := inv f) (g := f) (f' := 𝟙 X) (g' := 𝟙 X)
      (by simp) h h h h).trans ?_
    simp
  · refine (cubicalCycleModulePullback_comp_eq_comp (f := f) (g := inv f) (f' := 𝟙 Y) (g' := 𝟙 Y)
      (by simp) h h h h).trans ?_
    simp

end Pullback

/-! ### Proper pushforward -/

section Pushforward

/-- **Proper pushforward of cubical cycles**, as a morphism of cubical abelian groups. It preserves
the dimension grading. -/
def cubicalCycleModuleMap (f : X ⟶ Y) [IsProper f] (j : ℤ) :
    cubicalCycleModule k X j ⟶ cubicalCycleModule k Y j :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  { f n := (cubicalCyclesMap f j n).toIntLinearMap
    face_comp_f i ε := LinearMap.ext fun α ↦ (cubicalCyclesMap_cubicalFace k f i ε α).symm
    degen_comp_f i := LinearMap.ext fun α ↦ (cubicalCyclesMap_cubicalCyclesDegen k f i α).symm }

/-- In each degree the pushforward is the pushforward of cubical cycles. -/
@[simp]
theorem cubicalCycleModuleMap_f_apply (f : X ⟶ Y) [IsProper f] (α : cubicalCycles X j n) :
    (cubicalCycleModuleMap k f j).f n α = cubicalCyclesMap f j n α :=
  (rfl)

/-- Pushforward along the identity is the identity. -/
@[simp]
theorem cubicalCycleModuleMap_id : cubicalCycleModuleMap k (𝟙 X) j = 𝟙 _ :=
  CubicalModule.hom_ext fun _ ↦ LinearMap.ext fun α ↦ congr($cubicalCyclesMap_id α)

/-- Proper pushforward is functorial. -/
@[reassoc]
theorem cubicalCycleModuleMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] [IsProper g] :
    cubicalCycleModuleMap k (f ≫ g) j =
      cubicalCycleModuleMap k f j ≫ cubicalCycleModuleMap k g j :=
  CubicalModule.hom_ext fun _ ↦ LinearMap.ext fun α ↦ congr($(cubicalCyclesMap_comp f g) α)

variable {k} in
/-- **Base change for cubical cycles.** For a cartesian square with `f : Y ⟶ X` flat of pure
relative dimension `e` and `g : Z ⟶ X` proper, `f^* g_* = g'_* f'^*`, where `f'` and `g'` are the
base changes of `f` and `g`. The proper morphisms need not be over `k`. -/
@[reassoc]
theorem cubicalCycleModulePullback_comp_cubicalCycleModuleMap {W : Scheme.{u}}
    [W.Over (Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))] {g' : W ⟶ Y} {f' : W ⟶ Z}
    {f : Y ⟶ X} {g : Z ⟶ X} [f.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))]
    [IsProper g] [IsProper g'] [Flat f] [Flat f'] (H : IsPullback g' f' f g) (e : ℕ)
    [PureRelativeDimension e f] [PureRelativeDimension e f'] (h : j + e = j') :
    cubicalCycleModulePullback k f' e h ≫ cubicalCycleModuleMap k g' j' =
      cubicalCycleModuleMap k g j ≫ cubicalCycleModulePullback k f e h := by
  subst h
  exact CubicalModule.hom_ext fun _ ↦ LinearMap.ext fun α ↦
    cubicalCyclesMap_cubicalCyclesPullback_of_isPullback H e α

end Pushforward

/-! ### Degree zero and the top dimension -/

/-- In degree zero, the cubical cycle complex is the group of cycles of dimension `j` on `X`. -/
def cubicalCycleComplexXZeroEquiv (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (j : ℤ) :
    (cubicalCycleComplex k X j).X 0 ≃+ cyclesOfDimension X j :=
  ((LinearEquiv.ofTop _ (cubicalCycleModule k X j).normalized_zero).toAddEquiv).trans
    (cubicalCyclesZeroEquiv X j)

/-- The identification in degree zero is that of `cubicalCyclesZeroEquiv`. -/
@[simp]
theorem cubicalCycleComplexXZeroEquiv_apply (α : (cubicalCycleModule k X j).normalized 0) :
    cubicalCycleComplexXZeroEquiv k X j α = cubicalCyclesZeroEquiv X j α.val :=
  (rfl)

variable {k}

/- The next two lemmas are not simp lemmas: `simp` rewrites their left-hand sides by
`normalizedComplexFunctor_map_f_apply` and `cubicalCycleComplexXZeroEquiv_apply`. In the proofs, the
`0`-cubes of `cubicalCycleModule` are cubical cycles by definition (`cubicalCycleModule_X`), so the
statements about cubical cycles apply after unfolding. -/

/-- In degree zero, the flat pullback of cubical cycle complexes is the pullback of cycles. -/
theorem coe_cubicalCycleComplexXZeroEquiv_cubicalCycleModulePullback (f : Y ⟶ X) [Flat f]
    [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f] (h : j + e = j')
    (α : (cubicalCycleModule k X j).normalized 0) :
    (cubicalCycleComplexXZeroEquiv k Y j' ((CubicalModule.normalizedComplexFunctor.map
      (cubicalCycleModulePullback k f e h)).f 0 α) : AlgebraicCycle Y ℤ) =
      (cyclesPullback k f e (cubicalCycleComplexXZeroEquiv k X j α)).val := by
  subst h
  exact congr($(cubicalCyclesZeroEquiv_cubicalCyclesPullback f e α.val).val)

/-- In degree zero, the proper pushforward of cubical cycle complexes is the pushforward of
cycles. -/
theorem cubicalCycleComplexXZeroEquiv_cubicalCycleModuleMap (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] [IsProper f] (α : (cubicalCycleModule k X j).normalized 0) :
    cubicalCycleComplexXZeroEquiv k Y j ((CubicalModule.normalizedComplexFunctor.map
      (cubicalCycleModuleMap k f j)).f 0 α) =
      cyclesMap k f (cubicalCycleComplexXZeroEquiv k X j α) :=
  cubicalCyclesZeroEquiv_cubicalCyclesMap f α.val

variable (k)

/-- If `X` has dimension at most `d`, every cycle of positive cube degree in the grading `d` is
degenerate. -/
theorem degenerate_cubicalCycleModule_succ_eq_top_of_dim_le {d : ℕ}
    (hX : topologicalKrullDim X ≤ d) (n : ℕ) :
    (cubicalCycleModule k X d).degenerate (n + 1) = ⊤ := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  refine eq_top_iff.mpr fun α _ ↦ ?_
  obtain ⟨β, rfl⟩ := cubicalCyclesDegen_surjective_of_dim_le hX 0 α
  exact (cubicalCycleModule k X d).degen_mem_degenerate 0 β

/-- If `X` has dimension at most `d`, the cubical cycle complex in the grading `d` is concentrated
in degree zero. -/
theorem isZero_cubicalCycleComplex_X_succ_of_dim_le {d : ℕ} (hX : topologicalKrullDim X ≤ d)
    (n : ℕ) : Limits.IsZero ((cubicalCycleComplex k X d).X (n + 1)) := by
  have h := ((cubicalCycleModule k X d).isCompl_normalized_degenerate (n + 1)).disjoint
  rw [degenerate_cubicalCycleModule_succ_eq_top_of_dim_le k hX, disjoint_top] at h
  exact ModuleCat.isZero_of_iff_subsingleton.mpr (Submodule.subsingleton_iff_eq_bot.mpr h)

/-- The cubical cycle complex vanishes in dimension gradings above the dimension of `X`, that is, in
negative codimension. -/
theorem isZero_cubicalCycleComplex_X_of_dim_lt {d : ℕ} (hX : topologicalKrullDim X ≤ d)
    (hj : (d : ℤ) < j) (n : ℕ) : Limits.IsZero ((cubicalCycleComplex k X j).X n) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : Subsingleton ((cubicalCycleModule k X j).X n) := by
    rw [cubicalCycleModule_X, cubicalCycles_eq_bot_of_dim_lt hX hj n]
    exact inferInstanceAs (Subsingleton (⊥ : AddSubgroup _))
  exact ModuleCat.isZero_of_iff_subsingleton.mpr
    (Submodule.subsingleton_iff_eq_bot.mpr (Subsingleton.elim _ _))

end TauCeti.AlgebraicGeometry.Chow
