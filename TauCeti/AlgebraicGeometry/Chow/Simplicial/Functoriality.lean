/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Simplicial.Complex
public import TauCeti.AlgebraicGeometry.Chow.Simplicial.FlatPullback
import TauCeti.AlgebraicGeometry.AlgebraicCycle.BaseChange
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth

/-!
# Functoriality of Bloch's cycle complex

Let `X` and `Y` be schemes locally of finite type over a field `k`. The simplicial abelian group
`Chow.simplicialCycleModule k X j` of face-admissible cycles, and with it Bloch's cycle complex
`Chow.simplicialCycleComplex k X j`, is

* contravariant for flat morphisms `f : Y ⟶ X` of pure relative dimension `e`, which send the
  dimension grading `j` to `j + e` (`Chow.simplicialCycleModulePullback`);
* covariant for proper morphisms, which preserve the dimension grading
  (`Chow.simplicialCycleModuleMap`). As for cycles, a component whose image has smaller dimension is
  sent to zero.

The two are compatible in cartesian squares, and for `f` finite and flat of constant degree `d` the
composite `f_* f^*` is multiplication by `d`. All these are identities of maps of simplicial abelian
groups, so they hold on cycles and not only up to homotopy. The maps on Bloch's cycle complexes are
obtained by applying the functor `AlgebraicTopology.alternatingFaceMapComplex` to these morphisms.

The construction is adapted from the one for the cubical cycle complex in
`TauCeti.AlgebraicGeometry.Chow.Cubical.Complex`: `Chow.simplicialCycleModulePullback`,
`Chow.simplicialCycleModuleMap` and their base change follow `Chow.cubicalCycleModulePullback`,
`Chow.cubicalCycleModuleMap` and `Chow.cubicalCycleModulePullback_comp_cubicalCycleModuleMap`.

## Main declarations

* `Chow.simplicialCyclesPullback_simplicialFace` and
  `Chow.simplicialCyclesPullback_simplicialCyclesDegen`: flat pullback commutes with the faces and
  the degeneracies.
* `Chow.simplicialCyclesMap_simplicialFace` and `Chow.simplicialCyclesMap_simplicialCyclesDegen`:
  proper pushforward commutes with the faces and the degeneracies.
* `Chow.simplicialCycleModulePullback`: flat pullback, with `Chow.simplicialCycleModulePullback_id`
  and `Chow.simplicialCycleModulePullback_comp`.
* `Chow.simplicialCycleModuleMap`: proper pushforward, with `Chow.simplicialCycleModuleMap_id` and
  `Chow.simplicialCycleModuleMap_comp`.
* `Chow.simplicialCycleModulePullback_comp_simplicialCycleModuleMap`: base change.
* `Chow.simplicialCycleModulePullback_comp_simplicialCycleModuleMap_of_finrank_eq`: the degree
  formula `f_* f^* = d`. By
  `Chow.simplicialCycleModulePullback_comp_simplicialCycleModuleMap_of_isPullback_SpecMap` it
  applies to the base change to a finite field extension of degree `d`.

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304, Proposition 1.3.
* C. Mazza, V. Voevodsky and C. Weibel, *Lecture notes on motivic cohomology*, Properties 17.4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.AffineSpace
open scoped Simplicial

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
  {j j' j'' : ℤ} {n : ℕ}

/-! ### Compatibility with the faces and the degeneracies -/

section Compatibility

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- **The faces commute with flat pullback** of simplicial cycles: for `f` flat of pure relative
dimension `e`, `f^* (∂_i α) = ∂_i (f^* α)`. -/
theorem simplicialCyclesPullback_simplicialFace (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (i : Fin (n + 2)) (α : simplicialCycles X j (n + 1)) :
    simplicialCyclesPullback k f e j n (simplicialFace k j i α) =
      simplicialFace k (j + e) i (simplicialCyclesPullback k f e j (n + 1) α) := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  apply Subtype.ext
  rw [coe_simplicialCyclesPullback, coe_simplicialFace, coe_simplicialFace,
    coe_simplicialCyclesPullback, ← map_appTop_simplexCoord f i]
  exact (principalRestriction_pullback_of_isPullback k e
    (isPullback_map_simplexMap i.succAbove f).flip _ _).symm

/-- **The degeneracies commute with pullback** of simplicial cycles. -/
theorem simplicialCyclesPullback_simplicialCyclesDegen (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (i : Fin (n + 1)) (α : simplicialCycles X j n) :
    simplicialCyclesPullback k f e j (n + 1) (simplicialCyclesDegen j i α) =
      simplicialCyclesDegen (j + e) i (simplicialCyclesPullback k f e j n α) := by
  apply Subtype.ext
  rw [coe_simplicialCyclesPullback, coe_simplicialCyclesDegen, coe_simplicialCyclesDegen,
    coe_simplicialCyclesPullback]
  exact AlgebraicCycle.pullback_pullback_of_isPullback (isPullback_map_cubeForget i f) _

/-- **The faces commute with proper pushforward** of simplicial cycles: for `f` proper,
`f_* (∂_i α) = ∂_i (f_* α)`. -/
theorem simplicialCyclesMap_simplicialFace (f : Y ⟶ X) [IsProper f] (i : Fin (n + 2))
    (α : simplicialCycles Y j (n + 1)) :
    simplicialCyclesMap f j n (simplicialFace k j i α) =
      simplicialFace k j i (simplicialCyclesMap f j (n + 1) α) := by
  apply Subtype.ext
  rw [coe_simplicialCyclesMap, coe_simplicialFace, coe_simplicialFace, coe_simplicialCyclesMap,
    ← map_appTop_simplexCoord f i]
  exact map_principalRestriction_of_isPullback k (isPullback_map_simplexMap i.succAbove f).flip _ _

include k in
omit [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))] in
/-- **The degeneracies commute with pushforward** of simplicial cycles along universally closed
morphisms locally of finite type to a scheme locally of finite type over a field `k`. -/
theorem simplicialCyclesMap_simplicialCyclesDegen (f : Y ⟶ X) [LocallyOfFiniteType f]
    [UniversallyClosed f] (i : Fin (n + 1)) (α : simplicialCycles Y j n) :
    simplicialCyclesMap f j (n + 1) (simplicialCyclesDegen j i α) =
      simplicialCyclesDegen j i (simplicialCyclesMap f j n α) := by
  apply Subtype.ext
  rw [coe_simplicialCyclesMap, coe_simplicialCyclesDegen, coe_simplicialCyclesDegen,
    coe_simplicialCyclesMap]
  exact AlgebraicCycle.map_height_pullback_of_isPullback k (isPullback_map_cubeForget i f) _

end Compatibility

/- Morphisms out of `simplicialCycleModule` are compared on the simplicial cycles in each simplicial
degree; these are its simplices by definition (`simplicialCycleModule_obj`). -/
variable {k} in
private lemma simplicialCycleModule_hom_ext {M : SimplicialObject (ModuleCat.{u} ℤ)}
    {φ ψ : simplicialCycleModule k X j ⟶ M}
    (h : ∀ (n : ℕ) (α : simplicialCycles X j n), φ.app (op ⦋n⦌) α = ψ.app (op ⦋n⦌) α) : φ = ψ := by
  ext m α
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with
  | _ n => exact h n α

/-- Homomorphisms of simplicial cycles commuting with the faces and the degeneracies form a morphism
of simplicial abelian groups. -/
private def simplicialCycleModuleHom [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (φ : ∀ n, simplicialCycles X j n →+ simplicialCycles Y j' n)
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)) (α : simplicialCycles X j (n + 1)),
      φ n (simplicialFace k j i α) = simplicialFace k j' i (φ (n + 1) α))
    (hσ : ∀ (n : ℕ) (i : Fin (n + 1)) (α : simplicialCycles X j n),
      φ (n + 1) (simplicialCyclesDegen j i α) = simplicialCyclesDegen j' i (φ n α)) :
    simplicialCycleModule k X j ⟶ simplicialCycleModule k Y j' :=
  SimplicialObject.homOfFaceDegeneracy (fun n ↦ ModuleCat.ofHom (φ n).toIntLinearMap)
    (fun {n} i ↦ ModuleCat.hom_ext <| LinearMap.ext fun α : simplicialCycles X j (n + 1) ↦
      (congrArg (φ n) (simplicialCycleModule_δ_apply k i α)).trans <|
        (hδ n i α).trans (simplicialCycleModule_δ_apply k i _).symm)
    (fun {n} i ↦ ModuleCat.hom_ext <| LinearMap.ext fun α : simplicialCycles X j n ↦
      (congrArg (φ (n + 1)) (simplicialCycleModule_σ_apply k i α)).trans <|
        (hσ n i α).trans (simplicialCycleModule_σ_apply k i _).symm)

private lemma simplicialCycleModuleHom_app_apply [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (φ : ∀ n, simplicialCycles X j n →+ simplicialCycles Y j' n)
    (hδ : ∀ (n : ℕ) (i : Fin (n + 2)) (α : simplicialCycles X j (n + 1)),
      φ n (simplicialFace k j i α) = simplicialFace k j' i (φ (n + 1) α))
    (hσ : ∀ (n : ℕ) (i : Fin (n + 1)) (α : simplicialCycles X j n),
      φ (n + 1) (simplicialCyclesDegen j i α) = simplicialCyclesDegen j' i (φ n α))
    (α : simplicialCycles X j n) :
    (simplicialCycleModuleHom k φ hδ hσ).app (op ⦋n⦌) α = φ n α := by
  have H : (simplicialCycleModuleHom k φ hδ hσ).app (op ⦋n⦌) =
      ModuleCat.ofHom (φ n).toIntLinearMap := by
    rw [simplicialCycleModuleHom]
    generalize_proofs h₁ h₂
    exact SimplicialObject.homOfFaceDegeneracy_app _ h₁ h₂ n
  exact congrArg (fun ψ ↦ ModuleCat.Hom.hom ψ α) H

/-! ### Flat pullback -/

section Pullback

/-- **Flat pullback of simplicial cycles**, as a morphism of simplicial abelian groups: for
`f : Y ⟶ X` flat of pure relative dimension `e`, from dimension grading `j` to `j' = j + e`. -/
def simplicialCycleModulePullback (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))] (e : ℕ)
    [PureRelativeDimension e f] (h : j + e = j') :
    simplicialCycleModule k X j ⟶ simplicialCycleModule k Y j' :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  simplicialCycleModuleHom k
    (fun n ↦ (AddSubgroup.inclusion (h ▸ le_rfl :
      simplicialCycles Y (j + e) n ≤ simplicialCycles Y j' n)).comp
        (simplicialCyclesPullback k f e j n))
    (by subst h; exact fun _ ↦ simplicialCyclesPullback_simplicialFace k f e)
    (by subst h; exact fun _ ↦ simplicialCyclesPullback_simplicialCyclesDegen k f e)

variable {k}

/-- The underlying cycle of a pullback is the pullback of simplicial cycles. -/
@[simp]
theorem coe_simplicialCycleModulePullback_app_apply (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') (α : simplicialCycles X j n) :
    ((simplicialCycleModulePullback k f e h).app (op ⦋n⦌) α : simplicialCycles Y j' n).val =
      (simplicialCyclesPullback k f e j n α).val :=
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  congrArg Subtype.val (simplicialCycleModuleHom_app_apply k _ _ _ α)

/-- In each degree the pullback to the dimension grading `j + e` is the pullback of simplicial
cycles. -/
@[simp]
theorem simplicialCycleModulePullback_app_apply (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (α : simplicialCycles X j n) :
    (simplicialCycleModulePullback k f e rfl).app (op ⦋n⦌) α =
      simplicialCyclesPullback k f e j n α :=
  Subtype.ext (coe_simplicialCycleModulePullback_app_apply f e rfl α)

/-- Pullback along the identity is the identity. -/
@[simp]
theorem simplicialCycleModulePullback_id :
    simplicialCycleModulePullback k (𝟙 X) 0 (j := j) (j' := j) (by simp) = 𝟙 _ :=
  simplicialCycleModule_hom_ext fun _ α ↦ Subtype.ext <|
    (coe_simplicialCycleModulePullback_app_apply (𝟙 X) 0 _ α).trans
      (coe_simplicialCyclesPullback_id α)

/-- Flat pullback is functorial. -/
@[reassoc]
theorem simplicialCycleModulePullback_comp (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (g : X ⟶ Z) [Flat g] [g.IsOver (Spec (.of k))] (e e' d : ℕ) [PureRelativeDimension e f]
    [PureRelativeDimension e' g] [PureRelativeDimension d (f ≫ g)] (h : j + d = j'')
    (hg : j + e' = j') (hf : j' + e = j'') :
    simplicialCycleModulePullback k (f ≫ g) d h =
      simplicialCycleModulePullback k g e' hg ≫ simplicialCycleModulePullback k f e hf := by
  subst hg
  refine simplicialCycleModule_hom_ext fun n α ↦ Subtype.ext ?_
  exact (coe_simplicialCycleModulePullback_app_apply (f ≫ g) d h α).trans <|
    (coe_simplicialCyclesPullback_comp f g e e' d α).trans <|
      (coe_simplicialCycleModulePullback_app_apply f e hf _).symm.trans <|
        congrArg (fun β : simplicialCycles X (j + e') n ↦
          ((simplicialCycleModulePullback k f e hf).app (op ⦋n⦌) β :
            simplicialCycles Y j'' n).val) (simplicialCycleModulePullback_app_apply g e' α).symm

end Pullback

/-! ### Proper pushforward -/

section Pushforward

/-- **Proper pushforward of simplicial cycles**, as a morphism of simplicial abelian groups. It
preserves the dimension grading. -/
def simplicialCycleModuleMap (f : X ⟶ Y) [IsProper f] (j : ℤ) :
    simplicialCycleModule k X j ⟶ simplicialCycleModule k Y j :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  simplicialCycleModuleHom k (simplicialCyclesMap f j)
    (fun _ ↦ simplicialCyclesMap_simplicialFace k f)
    (fun _ ↦ simplicialCyclesMap_simplicialCyclesDegen k f)

/-- In each degree the pushforward is the pushforward of simplicial cycles. -/
@[simp]
theorem simplicialCycleModuleMap_app_apply (f : X ⟶ Y) [IsProper f] (α : simplicialCycles X j n) :
    (simplicialCycleModuleMap k f j).app (op ⦋n⦌) α = simplicialCyclesMap f j n α :=
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  simplicialCycleModuleHom_app_apply k _ _ _ α

/-- Pushforward along the identity is the identity. -/
@[simp]
theorem simplicialCycleModuleMap_id : simplicialCycleModuleMap k (𝟙 X) j = 𝟙 _ :=
  simplicialCycleModule_hom_ext fun _ α ↦
    (simplicialCycleModuleMap_app_apply k (𝟙 X) α).trans congr($simplicialCyclesMap_id α)

/-- Proper pushforward is functorial. -/
@[reassoc]
theorem simplicialCycleModuleMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] [IsProper g] :
    simplicialCycleModuleMap k (f ≫ g) j =
      simplicialCycleModuleMap k f j ≫ simplicialCycleModuleMap k g j :=
  simplicialCycleModule_hom_ext fun n α ↦
    (simplicialCycleModuleMap_app_apply k (f ≫ g) α).trans <|
      congr($(simplicialCyclesMap_comp f g) α).trans <|
        (simplicialCycleModuleMap_app_apply k g _).symm.trans <|
          congrArg ((simplicialCycleModuleMap k g j).app (op ⦋n⦌))
            (simplicialCycleModuleMap_app_apply k f α).symm

variable {k}

/-- **Base change for simplicial cycles.** For a cartesian square with `f : Y ⟶ X` flat of pure
relative dimension `e` and `g : Z ⟶ X` proper, `f^* g_* = g'_* f'^*`, where `f'` and `g'` are the
base changes of `f` and `g`. The proper morphisms need not be over `k`. -/
@[reassoc]
theorem simplicialCycleModulePullback_comp_simplicialCycleModuleMap {W : Scheme.{u}}
    [W.Over (Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))] {g' : W ⟶ Y} {f' : W ⟶ Z}
    {f : Y ⟶ X} {g : Z ⟶ X} [f.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))]
    [IsProper g] [IsProper g'] [Flat f] [Flat f'] (H : IsPullback g' f' f g) (e : ℕ)
    [PureRelativeDimension e f] [PureRelativeDimension e f'] (h : j + e = j') :
    simplicialCycleModulePullback k f' e h ≫ simplicialCycleModuleMap k g' j' =
      simplicialCycleModuleMap k g j ≫ simplicialCycleModulePullback k f e h := by
  subst h
  refine simplicialCycleModule_hom_ext fun n α ↦ ?_
  exact (congrArg ((simplicialCycleModuleMap k g' (j + e)).app (op ⦋n⦌))
    (simplicialCycleModulePullback_app_apply f' e α)).trans <|
      (simplicialCycleModuleMap_app_apply k g' _).trans <|
        (simplicialCyclesMap_simplicialCyclesPullback_of_isPullback H e α).trans <|
          (simplicialCycleModulePullback_app_apply f e _).symm.trans <|
            congrArg ((simplicialCycleModulePullback k f e rfl).app (op ⦋n⦌))
              (simplicialCycleModuleMap_app_apply k g α).symm

/-- A multiple of the identity of a simplicial abelian group multiplies its simplices. -/
private lemma nsmul_id_app_apply {M : SimplicialObject (ModuleCat.{u} ℤ)} (d : ℕ)
    (m : SimplexCategoryᵒᵖ) (a : M.obj m) : (d • 𝟙 M).app m a = d • a := by
  rw [NatTrans.app_nsmul, NatTrans.id_app]
  exact (LinearMap.congr_fun (ModuleCat.hom_nsmul d (𝟙 (M.obj m))) a).trans
    (by rw [LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply])

/-- **The degree formula.** For `f : Y ⟶ X` finite and flat of constant degree `d`, pulling back
simplicial cycles along `f` and pushing them forward again is multiplication by `d`. This applies to
the base changes of the morphism of spectra of a field extension of degree `d`, separable or not. -/
theorem simplicialCycleModulePullback_comp_simplicialCycleModuleMap_of_finrank_eq (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] {d : ℕ} (hd : ∀ x, f.finrank x = d) :
    simplicialCycleModulePullback k f 0 (j := j) (j' := j) (by simp) ≫
        simplicialCycleModuleMap k f j =
      d • 𝟙 (simplicialCycleModule k X j) := by
  have h : j + (0 : ℕ) = j := by simp
  refine simplicialCycleModule_hom_ext fun n α ↦ Subtype.ext ?_
  let β : simplicialCycles Y j n := (simplicialCycleModulePullback k f 0 h).app (op ⦋n⦌) α
  have hβ : β.val = (simplicialCyclesPullback k f 0 j n α).val :=
    coe_simplicialCycleModulePullback_app_apply f 0 h α
  refine (congrArg Subtype.val (simplicialCycleModuleMap_app_apply k f β)).trans ?_
  rw [coe_simplicialCyclesMap, hβ, ← coe_simplicialCyclesMap]
  refine (coe_simplicialCyclesMap_simplicialCyclesPullback_of_finrank_eq f hd α).trans ?_
  exact (AddSubgroup.coe_nsmul _ α d).symm.trans
    (congrArg Subtype.val (nsmul_id_app_apply (M := simplicialCycleModule k X j) d (op ⦋n⦌) α).symm)

/-- **The degree formula for a field extension.** Let `K` be a finite extension of `k`, separable or
not, and let `f : Y ⟶ X` be the projection of the base change `Y` of `X` to `K`. Pulling back
simplicial cycles along `f` and pushing them forward again is multiplication by `[K : k]`. The
morphism `f` is finite and flat because `Spec K ⟶ Spec k` is; this is assumed because the two
operations are defined for morphisms with these properties. -/
theorem simplicialCycleModulePullback_comp_simplicialCycleModuleMap_of_isPullback_SpecMap
    (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K] {f : Y ⟶ X}
    {p : Y ⟶ Spec (.of K)} [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f]
    (H : IsPullback f p (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    simplicialCycleModulePullback k f 0 (j := j) (j' := j) (by simp) ≫
        simplicialCycleModuleMap k f j =
      Module.finrank k K • 𝟙 (simplicialCycleModule k X j) :=
  simplicialCycleModulePullback_comp_simplicialCycleModuleMap_of_finrank_eq f
    (fun x ↦ (Scheme.Hom.finrank_of_isPullback _ _ _ _ H.flip x).trans <|
      (Scheme.Hom.finrank_SpecMap_algebraMap k K _).trans
        (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := k) (M := K)) _))

end Pushforward

end TauCeti.AlgebraicGeometry.Chow
