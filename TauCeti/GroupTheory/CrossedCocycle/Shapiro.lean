/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map
public import TauCeti.GroupTheory.CrossedCocycle.Coinduced
public import TauCeti.GroupTheory.CrossedCocycle.Continuous
public import TauCeti.GroupTheory.GroupAction.Coinduced.Topology
public import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.GroupTheory.Complement.Basic
import TauCeti.CategoryTheory.IsomorphismClasses
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Shapiro's lemma for groupoids of continuous crossed cocycles

Let `W` be a group with a topology for which multiplication is separately continuous, for example a
topological group. Let `H` be an open subgroup of `W`, and let `H` act on a topological group `A`,
not necessarily commutative, through `α : H →* MulAut A` with continuous orbit maps. The coinduced
group `MonoidHom.coinducedSubgroup α` has the topology of pointwise convergence.

The continuous crossed cocycles of `W` in the coinduced group, with gauges as arrows, form a
groupoid, and so do the continuous crossed cocycles of `H` in `A`. Restriction to `H` followed by
evaluation at `1` is an equivalence between these groupoids.

Each choice of representatives of the right cosets of `H`, given by a map `r : W → H` with
`r (h * x) = h * r x`, gives an extension functor in the other direction. It is an explicit inverse.
When `r 1 = 1`, extension followed by restriction is the identity. The extension functors for two
choices are canonically isomorphic, and these isomorphisms compose. When both choices are
normalized by `r 1 = 1`, the isomorphism is the only one
whose gauges have the value `1` at `1`. A normalized map `r` always exists, by
`Subgroup.exists_map_mul_eq_mul_and_map_one`. Since `H` is open, each such map is continuous, by
`Subgroup.continuous_of_isOpen_of_map_smul`. The index of `H` need not be finite.

The groupoid of continuous crossed cocycles of a Weil group with values in the points of a dual
group is the groupoid of Langlands parameters, and the dual group of a Weil restriction is a
coinduced group. The equivalence then identifies the parameters of a Weil restriction with those of
the original group.

## Main definitions

* `TauCeti.CrossedCocycle.shapiroFunctor`: restriction and evaluation, as a functor.
* `TauCeti.CrossedCocycle.coinducedExtendFunctor`: extension from `H` to `W`, as a functor.
* `TauCeti.CrossedCocycle.shapiroEquivalence`: the equivalence of groupoids.
* `TauCeti.CrossedCocycle.coinducedExtendIso`: the comparison of the extensions for two choices of
  representatives.
* `TauCeti.CrossedCocycle.shapiroClassEquiv`: the bijection on gauge classes.

## Main results

* `TauCeti.CrossedCocycle.continuous_shapiro`: the image of a continuous crossed cocycle in the
  coinduced group is continuous, for each subgroup `H`.
* `TauCeti.CrossedCocycle.continuous_shapiro_iff`: a crossed cocycle in the coinduced group is
  continuous exactly when its image is, for an open subgroup `H`.
* `TauCeti.CrossedCocycle.continuous_coinducedExtend`: the extension of a continuous crossed cocycle
  is continuous, for an open subgroup `H`.
* `TauCeti.CrossedCocycle.shapiroEquivalence_unitIso_hom_app_hom_coe` and
  `TauCeti.CrossedCocycle.shapiroEquivalence_counitIso_hom_app_hom`: the gauges of the unit and of
  the counit of the equivalence.
* `TauCeti.CrossedCocycle.shapiroClassEquiv_symm_mk`: the inverse on gauge classes is given by the
  extension, for each choice of representatives.
* `TauCeti.CrossedCocycle.eq_coinducedExtendIso_hom`: if the two choices agree at `1`, the
  comparison is the only natural transformation whose gauges have the value `1` at `1`.
* `TauCeti.CrossedCocycle.coinducedExtendIso_refl` and
  `TauCeti.CrossedCocycle.coinducedExtendIso_trans`: the comparisons are compatible for three
  choices.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition IX.6.3.
-/

public section

open CategoryTheory MulAction

namespace TauCeti

variable {W A : Type*} [Group W] [TopologicalSpace W] [Group A] [TopologicalSpace A]
  {H : Subgroup W} {α : H →* MulAut A}

namespace CrossedCocycle

/-! ### Continuity -/

/-- The image of a continuous crossed cocycle in the coinduced group under the Shapiro map is
continuous. -/
theorem continuous_shapiro {c : CrossedCocycle α.coinducedAction} (hc : Continuous c) :
    Continuous c.shapiro := by
  rw [shapiro_eq_map_comap]
  exact continuous_map _ (continuous_comap hc continuous_subtypeVal) α.continuous_coinducedEval

variable [SeparatelyContinuousMul W] (hH : IsOpen (H : Set W))

include hH in
/-- For an open subgroup acting with continuous orbit maps, a crossed cocycle in the coinduced group
is continuous if and only if its image under the Shapiro map is continuous. -/
theorem continuous_shapiro_iff [ContinuousMul A] (hα : ∀ a : A, Continuous fun h ↦ α h a)
    {c : CrossedCocycle α.coinducedAction} :
    Continuous c.shapiro ↔ Continuous c := by
  refine ⟨fun hc ↦ ?_, continuous_shapiro⟩
  have h₁ : Continuous fun w ↦ (c w : W → A) 1 := by
    rw [H.continuous_iff_forall_continuous_mul_of_isOpen hH]
    intro x
    simp only [coinduced_apply_subgroup_mul_coe_one]
    exact hc.mul (hα ((c x : W → A) 1))
  refine continuous_induced_rng.2 (continuous_pi fun x ↦ ?_)
  simpa only [Function.comp_def, coinduced_coe_apply_eq_inv_mul c _ x] using
    (h₁.comp (continuous_const_mul x)).const_mul ((c x : W → A) 1)⁻¹

include hH in
/-- The extension of a continuous crossed cocycle of an open subgroup is continuous. The action of
the subgroup need not have continuous orbit maps. -/
theorem continuous_coinducedExtend [ContinuousConstSMul A A] (r : W → H)
    (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
    {c : CrossedCocycle α} (hc : Continuous c) : Continuous (c.coinducedExtend r hr) := by
  have hr' : Continuous r := H.continuous_of_isOpen_of_map_smul hH hr
  refine continuous_induced_rng.2 (continuous_pi fun x ↦ ?_)
  simpa [Function.comp_def] using
    (continuous_const_smul (c (r x))⁻¹).comp (hc.comp (hr'.comp (continuous_const_mul x)))

variable [ContinuousMul A] (hα : ∀ a : A, Continuous fun h ↦ α h a)

/-! ### The Shapiro functor -/

/-- The Shapiro map on continuous crossed cocycles, equivariant along evaluation at `1`. -/
def shapiroHom :
    continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα)
      →ₑ[α.coinducedEval] continuousSubMulAction α hα where
  toFun c := ⟨c.val.shapiro, (mem_continuousSubMulAction hα).2 <|
    continuous_shapiro ((mem_continuousSubMulAction _).1 c.property)⟩
  map_smul' b c := Subtype.ext (by simp)

/-- The underlying crossed cocycle of `shapiroHom` is the image under the Shapiro map. -/
@[simp]
theorem coe_shapiroHom (c : continuousSubMulAction α.coinducedAction
    (α.continuous_coinducedAction_apply hH hα)) :
    (shapiroHom hH hα c : CrossedCocycle α) = c.val.shapiro :=
  (rfl)

/-- **The Shapiro functor** from the groupoid of continuous crossed cocycles of `W` in the
coinduced group to the groupoid of continuous crossed cocycles of `H` in `A`. It restricts a crossed
cocycle to `H` and evaluates at `1`, and it evaluates a gauge at `1`. -/
abbrev shapiroFunctor :
    ActionCategory α.coinducedSubgroup
        (continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα)) ⥤
      ActionCategory A (continuousSubMulAction α hα) :=
  ActionCategory.map α.coinducedEval (shapiroHom hH hα)

/-- The Shapiro functor is faithful, since a gauge is determined by its value at `1`. -/
instance faithful_shapiroFunctor : (shapiroFunctor hH hα).Faithful := by
  refine (ActionCategory.faithful_map_iff _ _).2 fun c b b' h hb ↦ ?_
  have h' : b • c.val = b' • c.val := by
    simpa only [SubMulAction.val_smul] using congrArg Subtype.val h
  have hs : (b : W → A) 1 • c.val.shapiro = (b' • c.val).shapiro := by rw [← h', shapiro_smul]
  exact (existsUnique_apply_one_eq_and_smul_eq_of_smul_shapiro_eq hs).unique ⟨rfl, h'⟩
    ⟨by simpa using hb.symm, rfl⟩

/-- The Shapiro functor is full, since gauges between image cocycles lift. -/
instance full_shapiroFunctor : (shapiroFunctor hH hα).Full := by
  refine (ActionCategory.full_map_iff _ _).2 fun c c' a h ↦ ?_
  have h' : a • c.val.shapiro = c'.val.shapiro := by
    simpa only [SubMulAction.val_smul, coe_shapiroHom] using congrArg Subtype.val h
  obtain ⟨b, ⟨hb, hc⟩, -⟩ := existsUnique_apply_one_eq_and_smul_eq_of_smul_shapiro_eq h'
  exact ⟨b, by simpa using hb, Subtype.ext (by rw [SubMulAction.val_smul, hc])⟩

/-- Two arrows between continuous crossed cocycles in the coinduced group are equal if their gauges
have the same value at `1`. -/
theorem actionCategory_hom_ext_of_coinducedEval_eq {X Y : ActionCategory α.coinducedSubgroup
    (continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα))}
    {f g : X ⟶ Y} (h : α.coinducedEval f.hom = α.coinducedEval g.hom) : f = g :=
  (shapiroFunctor hH hα).map_injective
    (Functor.Elements.hom_ext (by simpa only [ActionCategory.map_map_hom] using h))

/-- An arrow of an action category is an element that moves its source to its target. -/
private theorem hom_smul_back {M X : Type*} [Monoid M] [MulAction M X] {a b : ActionCategory M X}
    (f : a ⟶ b) : f.hom • a.back = b.back :=
  -- By definition, the arrows `a ⟶ b` are the `m` with `m • a.back = b.back`.
  f.map_val

/-! ### The extension functors -/

section Extend

variable (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)

/-- The extension of continuous crossed cocycles, equivariant along `MonoidHom.coinducedSection`. -/
def coinducedExtendHom :
    continuousSubMulAction α hα →ₑ[α.coinducedSection r hr]
      continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα) where
  toFun c := ⟨c.val.coinducedExtend r hr, (mem_continuousSubMulAction _).2 <|
    continuous_coinducedExtend hH r hr ((mem_continuousSubMulAction hα).1 c.property)⟩
  map_smul' a c := Subtype.ext (by simp)

/-- The underlying crossed cocycle of `coinducedExtendHom` is the extension. -/
@[simp]
theorem coe_coinducedExtendHom (c : continuousSubMulAction α hα) :
    (coinducedExtendHom hH hα r hr c : CrossedCocycle α.coinducedAction) =
      c.val.coinducedExtend r hr :=
  (rfl)

/-- **The extension functor** for a map `r : W → H` with `r (h * x) = h * r x`. It extends a
continuous crossed cocycle of `H` in `A` to `W`, and it sends a gauge `a` to `x ↦ α (r x) a`. -/
abbrev coinducedExtendFunctor :
    ActionCategory A (continuousSubMulAction α hα) ⥤
      ActionCategory α.coinducedSubgroup
        (continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα)) :=
  ActionCategory.map (α.coinducedSection r hr) (coinducedExtendHom hH hα r hr)

/-- For a normalized choice of representatives, the extension functor followed by the Shapiro
functor is the identity. -/
theorem coinducedExtendFunctor_comp_shapiroFunctor (hr₁ : r 1 = 1) :
    coinducedExtendFunctor hH hα r hr ⋙ shapiroFunctor hH hα = 𝟭 _ := by
  have : MonoidHom.CompTriple (α.coinducedSection r hr) α.coinducedEval (MonoidHom.id A) :=
    ⟨α.coinducedEval_comp_coinducedSection r hr hr₁⟩
  rw [ActionCategory.map_comp (α.coinducedSection r hr) (coinducedExtendHom hH hα r hr)
    (shapiroHom hH hα) (χ := MonoidHom.id A), ← ActionCategory.map_id]
  congr 1
  ext c : 2
  simp [hr₁]

/-- The equivalence of Shapiro's lemma for a normalized choice of representatives, with the
extension functor as inverse and with the identity as counit. -/
private noncomputable def normalizedShapiroEquivalence (hr₁ : r 1 = 1) :
    ActionCategory α.coinducedSubgroup
        (continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα)) ≌
      ActionCategory A (continuousSubMulAction α hα) where
  functor := shapiroFunctor hH hα
  inverse := coinducedExtendFunctor hH hα r hr
  unitIso := Functor.fullyFaithfulCancelRight (shapiroFunctor hH hα) <|
    (Functor.leftUnitor _).trans <| (Functor.rightUnitor _).symm.trans <|
      (Functor.isoWhiskerLeft _ (eqToIso
        (coinducedExtendFunctor_comp_shapiroFunctor hH hα r hr hr₁).symm)).trans
        (Functor.associator _ _ _).symm
  counitIso := eqToIso (coinducedExtendFunctor_comp_shapiroFunctor hH hα r hr hr₁)
  functor_unitIso_comp X := by simp

private theorem coinducedEval_normalizedShapiroEquivalence_unitIso_hom_app_hom (hr₁ : r 1 = 1)
    (c : ActionCategory α.coinducedSubgroup
      (continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα))) :
    α.coinducedEval ((normalizedShapiroEquivalence hH hα r hr hr₁).unitIso.hom.app c).hom = 1 := by
  rw [← ActionCategory.map_map_hom α.coinducedEval (shapiroHom hH hα)]
  simp [normalizedShapiroEquivalence, eqToHom_app]

private theorem normalizedShapiroEquivalence_counitIso_hom_app_hom (hr₁ : r 1 = 1)
    (c : ActionCategory A (continuousSubMulAction α hα)) :
    ((normalizedShapiroEquivalence hH hα r hr hr₁).counitIso.hom.app c).hom = (1 : A) := by
  simp [normalizedShapiroEquivalence, eqToHom_app]

end Extend

/-! ### Independence of the representatives -/

section Comparison

variable (r r' r'' : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
  (hr' : ∀ (h : H) (x : W), r' (h * x) = h * r' x)
  (hr'' : ∀ (h : H) (x : W), r'' (h * x) = h * r'' x)

/-- The canonical isomorphism between the extension functors for two choices of representatives. Its
component at `c` is the arrow with the gauge `x ↦ (c (r' x))⁻¹ * c (r x)`. -/
noncomputable def coinducedExtendIso :
    coinducedExtendFunctor hH hα r hr ≅ coinducedExtendFunctor hH hα r' hr' :=
  NatIso.ofComponents
    (fun c ↦ asIso <| Functor.Elements.homMk (c.back.val.coinducedExtendGauge r r' hr hr') <| by
      have h : c.back.val.coinducedExtendGauge r r' hr hr' •
          ((coinducedExtendFunctor hH hα r hr).obj c).back =
            ((coinducedExtendFunctor hH hα r' hr').obj c).back := by
        rw [ActionCategory.back_map_obj, ActionCategory.back_map_obj]
        exact Subtype.ext (by simp)
      -- `homMk` asks for this equation through `actionAsFunctor`, where the map of `m` is `m • ·`
      -- by definition.
      exact h)
    fun {c d} g ↦ Functor.Elements.hom_ext <| by
      have h : d.back.val = g.hom • c.back.val :=
        (congrArg Subtype.val (hom_smul_back g)).symm
      simp only [asIso_hom, ActionCategory.comp_hom, ActionCategory.map_map_hom, h]
      exact c.back.val.coinducedExtendGauge_smul_mul_coinducedSection r r' hr hr' g.hom

/-- The gauge of the comparison at `c` is `x ↦ (c (r' x))⁻¹ * c (r x)`. -/
@[simp]
theorem coinducedExtendIso_hom_app_hom (c : ActionCategory A (continuousSubMulAction α hα)) :
    ((coinducedExtendIso hH hα r r' hr hr').hom.app c).hom =
      c.back.val.coinducedExtendGauge r r' hr hr' := by
  simp [coinducedExtendIso]

/-- If the two choices agree at `1`, for example if both are normalized, then the comparison is the
only natural transformation between the two extension functors whose gauges have the value `1`
at `1`. -/
theorem eq_coinducedExtendIso_hom (h₁ : r 1 = r' 1)
    (τ : coinducedExtendFunctor hH hα r hr ⟶ coinducedExtendFunctor hH hα r' hr')
    (hτ : ∀ c, α.coinducedEval (τ.app c).hom = 1) :
    τ = (coinducedExtendIso hH hα r r' hr hr').hom := by
  ext c : 2
  apply actionCategory_hom_ext_of_coinducedEval_eq hH hα
  rw [hτ]
  simp [h₁]

/-- The comparison of a choice of representatives with itself is the identity. -/
@[simp]
theorem coinducedExtendIso_refl :
    coinducedExtendIso hH hα r r hr hr = Iso.refl _ := by
  ext c : 3
  refine Functor.Elements.hom_ext ?_
  simp only [coinducedExtendIso_hom_app_hom, coinducedExtendGauge_self, Iso.refl_hom,
    NatTrans.id_app, ActionCategory.id_hom]

/-- The comparison maps for three choices of representatives compose. -/
@[reassoc (attr := simp)]
theorem coinducedExtendIso_hom_comp_hom :
    (coinducedExtendIso hH hα r r' hr hr').hom ≫ (coinducedExtendIso hH hα r' r'' hr' hr'').hom =
      (coinducedExtendIso hH hα r r'' hr hr'').hom := by
  ext c : 2
  refine Functor.Elements.hom_ext ?_
  simp only [NatTrans.comp_app, ActionCategory.comp_hom, coinducedExtendIso_hom_app_hom]
  exact c.back.val.coinducedExtendGauge_mul_coinducedExtendGauge r r' r'' hr hr' hr''

/-- The comparisons for three choices of representatives compose. -/
@[simp]
theorem coinducedExtendIso_trans :
    coinducedExtendIso hH hα r r' hr hr' ≪≫ coinducedExtendIso hH hα r' r'' hr' hr'' =
      coinducedExtendIso hH hα r r'' hr hr'' :=
  Iso.ext (coinducedExtendIso_hom_comp_hom hH hα r r' r'' hr hr' hr'')

/-- The inverse map of the comparison is the comparison map in the other direction. -/
@[simp]
theorem coinducedExtendIso_inv :
    (coinducedExtendIso hH hα r r' hr hr').inv = (coinducedExtendIso hH hα r' r hr' hr).hom :=
  Iso.inv_ext (by simp)

/-- The inverse of the comparison is the comparison in the other direction. -/
@[simp]
theorem coinducedExtendIso_symm :
    (coinducedExtendIso hH hα r r' hr hr').symm = coinducedExtendIso hH hα r' r hr' hr :=
  Iso.ext (coinducedExtendIso_inv hH hα r r' hr hr')

end Comparison

/-! ### Equivalence and gauge classes -/

/-- A chosen normalized choice of representatives of the right cosets of a subgroup. -/
private noncomputable def normalizedRepresentative (H : Subgroup W) : W → H :=
  H.exists_map_mul_eq_mul_and_map_one.choose

omit [TopologicalSpace W] [SeparatelyContinuousMul W] in
private theorem normalizedRepresentative_mul (H : Subgroup W) (h : H) (x : W) :
    normalizedRepresentative H (h * x) = h * normalizedRepresentative H x :=
  H.exists_map_mul_eq_mul_and_map_one.choose_spec.1 h x

omit [TopologicalSpace W] [SeparatelyContinuousMul W] in
private theorem normalizedRepresentative_one (H : Subgroup W) :
    normalizedRepresentative H 1 = 1 :=
  H.exists_map_mul_eq_mul_and_map_one.choose_spec.2

section Equivalence

variable (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)

/-- **Shapiro's lemma for groupoids of continuous crossed cocycles.** For an open subgroup `H` of
`W` acting on `A` with continuous orbit maps, restriction to `H` followed by evaluation at `1` is an
equivalence from the groupoid of continuous crossed cocycles of `W` in the coinduced group to the
groupoid of continuous crossed cocycles of `H` in `A`. The extension functor for any choice of
representatives of the right cosets is the inverse. -/
noncomputable def shapiroEquivalence :
    ActionCategory α.coinducedSubgroup
        (continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα)) ≌
      ActionCategory A (continuousSubMulAction α hα) :=
  (normalizedShapiroEquivalence hH hα (normalizedRepresentative H)
    (normalizedRepresentative_mul H) (normalizedRepresentative_one H)).changeInverse
      (coinducedExtendIso hH hα (normalizedRepresentative H) r
        (normalizedRepresentative_mul H) hr)

/-- The functor of the equivalence is the Shapiro functor. -/
@[simp]
theorem shapiroEquivalence_functor :
    (shapiroEquivalence hH hα r hr).functor = shapiroFunctor hH hα :=
  (rfl)

/-- The inverse of the equivalence is the extension functor. -/
@[simp]
theorem shapiroEquivalence_inverse :
    (shapiroEquivalence hH hα r hr).inverse = coinducedExtendFunctor hH hα r hr :=
  (rfl)

/-- At `1`, the gauge of the unit of `shapiroEquivalence` is the gauge of the comparison with the
representatives `r` times the gauge of the unit for the chosen normalized representatives. -/
private theorem coinducedEval_shapiroEquivalence_unitIso_hom_app_hom_eq_mul
    (c : ActionCategory α.coinducedSubgroup
      (continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα))) :
    α.coinducedEval ((shapiroEquivalence hH hα r hr).unitIso.hom.app c).hom =
      α.coinducedEval ((coinducedExtendIso hH hα (normalizedRepresentative H) r
          (normalizedRepresentative_mul H) hr).hom.app ((shapiroFunctor hH hα).obj c)).hom *
        α.coinducedEval ((normalizedShapiroEquivalence hH hα (normalizedRepresentative H)
          (normalizedRepresentative_mul H)
          (normalizedRepresentative_one H)).unitIso.hom.app c).hom := by
  let e := normalizedShapiroEquivalence hH hα (normalizedRepresentative H)
    (normalizedRepresentative_mul H) (normalizedRepresentative_one H)
  -- `shapiroEquivalence` is a `changeInverse` by definition. The two arrows compose only up to
  -- the definitional equality of the objects `(F ⋙ G).obj c` and `G.obj (F.obj c)`, so `rw`
  -- cannot apply `ActionCategory.comp_hom` here.
  have key : (shapiroEquivalence hH hα r hr).unitIso.hom.app c = e.unitIso.hom.app c ≫
      (coinducedExtendIso hH hα (normalizedRepresentative H) r
        (normalizedRepresentative_mul H) hr).hom.app (e.functor.obj c) :=
    Equivalence.changeInverse_unitIso_hom_app _ _ _
  refine (congrArg (fun f ↦ α.coinducedEval f.hom) key).trans ?_
  exact (congrArg α.coinducedEval (ActionCategory.comp_hom _ _)).trans (map_mul _ _ _)

/-- The gauge of the counit of `shapiroEquivalence` is the value at `1` of the gauge of the
comparison with the chosen normalized representatives. -/
private theorem shapiroEquivalence_counitIso_hom_app_hom_eq_coinducedEval
    (c : ActionCategory A (continuousSubMulAction α hα)) :
    ((shapiroEquivalence hH hα r hr).counitIso.hom.app c).hom =
      α.coinducedEval ((coinducedExtendIso hH hα (normalizedRepresentative H) r
        (normalizedRepresentative_mul H) hr).inv.app c).hom := by
  let e := normalizedShapiroEquivalence hH hα (normalizedRepresentative H)
    (normalizedRepresentative_mul H) (normalizedRepresentative_one H)
  -- `shapiroEquivalence` is a `changeInverse` by definition. The type ascription identifies the
  -- source of the normalized counit with an object in the image of the Shapiro functor, again by
  -- definition.
  have key : (shapiroEquivalence hH hα r hr).counitIso.hom.app c = (shapiroFunctor hH hα).map
      ((coinducedExtendIso hH hα (normalizedRepresentative H) r
        (normalizedRepresentative_mul H) hr).inv.app c) ≫
        (e.counitIso.hom.app c : (shapiroFunctor hH hα).obj ((coinducedExtendFunctor hH hα
          (normalizedRepresentative H) (normalizedRepresentative_mul H)).obj c) ⟶ c) :=
    Equivalence.changeInverse_counitIso_hom_app _ _ _
  rw [key]
  refine Eq.trans (ActionCategory.comp_hom _ _) ?_
  rw [normalizedShapiroEquivalence_counitIso_hom_app_hom, one_mul, ActionCategory.map_map_hom]

/-- The gauge of the unit of the equivalence at `c` has the value `(c (r 1) 1)⁻¹` at `1`, so the
value `1` when `r 1 = 1`. By
`TauCeti.CrossedCocycle.actionCategory_hom_ext_of_coinducedEval_eq`, this determines the gauge. -/
theorem coinducedEval_shapiroEquivalence_unitIso_hom_app_hom
    (c : ActionCategory α.coinducedSubgroup
      (continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα))) :
    α.coinducedEval ((shapiroEquivalence hH hα r hr).unitIso.hom.app c).hom =
      ((c.back.val (r 1) : W → A) 1)⁻¹ := by
  rw [coinducedEval_shapiroEquivalence_unitIso_hom_app_hom_eq_mul,
    coinducedExtendIso_hom_app_hom,
    coinducedEval_normalizedShapiroEquivalence_unitIso_hom_app_hom]
  simp [normalizedRepresentative_one, apply_one, shapiro_apply]

/-- The gauge of the unit of the equivalence at `c` is `x ↦ (c (r x) 1)⁻¹ * c x 1`. -/
@[simp]
theorem shapiroEquivalence_unitIso_hom_app_hom_coe
    (c : ActionCategory α.coinducedSubgroup
      (continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα)))
    (x : W) :
    (((shapiroEquivalence hH hα r hr).unitIso.hom.app c).hom : α.coinducedSubgroup).val x =
      ((c.back.val (r x) : W → A) 1)⁻¹ * (c.back.val x : W → A) 1 := by
  have h : (((shapiroEquivalence hH hα r hr).unitIso.hom.app c).hom : α.coinducedSubgroup) •
      c.back.val = c.back.val.shapiro.coinducedExtend r hr := by
    have hc : ((shapiroEquivalence hH hα r hr).inverse.obj
        ((shapiroEquivalence hH hα r hr).functor.obj c)).back =
          coinducedExtendHom hH hα r hr (shapiroHom hH hα c.back) := by
      rw [shapiroEquivalence_inverse, shapiroEquivalence_functor, ActionCategory.back_map_obj,
        ActionCategory.back_map_obj]
    rw [← coe_shapiroHom hH hα, ← coe_coinducedExtendHom hH hα, ← hc]
    exact (SubMulAction.val_smul _ c.back).symm.trans
      (congrArg Subtype.val (hom_smul_back _))
  have h₁ := (α.coinducedEval_apply _).symm.trans
    (coinducedEval_shapiroEquivalence_unitIso_hom_app_hom hH hα r hr c)
  rw [coinduced_coe_eq_of_smul_eq h x, h₁]
  simp [shapiro_apply, mul_assoc]

/-- The gauge of the inverse of the unit of the equivalence at `c` is
`x ↦ (c x 1)⁻¹ * c (r x) 1`. -/
@[simp]
theorem shapiroEquivalence_unitIso_inv_app_hom_coe
    (c : ActionCategory α.coinducedSubgroup
      (continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα)))
    (x : W) :
    (((shapiroEquivalence hH hα r hr).unitIso.inv.app c).hom : α.coinducedSubgroup).val x =
      ((c.back.val x : W → A) 1)⁻¹ * (c.back.val (r x) : W → A) 1 := by
  rw [IsIso.eq_inv_of_hom_inv_id (Iso.hom_inv_id_app _ c), ActionCategory.inv_hom,
    Subgroup.coe_inv, Pi.inv_apply, shapiroEquivalence_unitIso_hom_app_hom_coe hH hα r hr,
    mul_inv_rev, inv_inv]

/-- The gauge of the counit of the equivalence at `c` is `c (r 1)`, so `1` when `r 1 = 1`. -/
@[simp]
theorem shapiroEquivalence_counitIso_hom_app_hom
    (c : ActionCategory A (continuousSubMulAction α hα)) :
    ((shapiroEquivalence hH hα r hr).counitIso.hom.app c).hom = (c.back.val (r 1) : A) := by
  rw [shapiroEquivalence_counitIso_hom_app_hom_eq_coinducedEval, coinducedExtendIso_inv,
    coinducedExtendIso_hom_app_hom]
  simp [normalizedRepresentative_one, apply_one]

/-- The gauge of the inverse of the counit of the equivalence at `c` is `(c (r 1))⁻¹`. -/
@[simp]
theorem shapiroEquivalence_counitIso_inv_app_hom
    (c : ActionCategory A (continuousSubMulAction α hα)) :
    ((shapiroEquivalence hH hα r hr).counitIso.inv.app c).hom = (c.back.val (r 1) : A)⁻¹ := by
  rw [IsIso.eq_inv_of_hom_inv_id (Iso.hom_inv_id_app _ c), ActionCategory.inv_hom,
    shapiroEquivalence_counitIso_hom_app_hom hH hα r hr]

end Equivalence

/-- The Shapiro functor is an equivalence, without a choice of representatives. -/
instance isEquivalence_shapiroFunctor : (shapiroFunctor hH hα).IsEquivalence :=
  (shapiroEquivalence hH hα (normalizedRepresentative H)
    (normalizedRepresentative_mul H)).isEquivalence_functor

/-- **Shapiro's lemma for gauge classes.** Restriction to an open subgroup followed by evaluation
at `1` is a bijection from the gauge classes of continuous crossed cocycles in the coinduced group
to the gauge classes of continuous crossed cocycles of the subgroup. -/
noncomputable def shapiroClassEquiv :
    orbitRel.Quotient α.coinducedSubgroup
        (continuousSubMulAction α.coinducedAction (α.continuous_coinducedAction_apply hH hα)) ≃
      orbitRel.Quotient A (continuousSubMulAction α hα) :=
  (ActionCategory.orbitQuotientEquivIsomorphismClasses _ _).trans <|
    (shapiroFunctor hH hα).asEquivalence.isomorphismClassesEquiv.trans
      (ActionCategory.orbitQuotientEquivIsomorphismClasses _ _).symm

/-- The bijection on gauge classes sends the class of `c` to the class of its image. -/
@[simp]
theorem shapiroClassEquiv_mk (c : continuousSubMulAction α.coinducedAction
    (α.continuous_coinducedAction_apply hH hα)) :
    shapiroClassEquiv hH hα (Quotient.mk _ c) = Quotient.mk _ (shapiroHom hH hα c) := by
  rw [shapiroClassEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq]
  simp

/-- The inverse of the bijection on gauge classes sends the class of `c` to the class of its
extension, for each choice of representatives of the right cosets. -/
theorem shapiroClassEquiv_symm_mk (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
    (c : continuousSubMulAction α hα) :
    (shapiroClassEquiv hH hα).symm (Quotient.mk _ c) =
      Quotient.mk _ (coinducedExtendHom hH hα r hr c) := by
  rw [Equiv.symm_apply_eq, shapiroClassEquiv_mk]
  exact Quotient.sound (orbitRel_apply.2 ⟨c.val (r 1), Subtype.ext (by simp)⟩)

end CrossedCocycle

end TauCeti
