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
group `MonoidHom.coindSubgroup α` has the topology of pointwise convergence.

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
`Subgroup.continuous_of_isOpen_of_map_mul_eq_mul`. The index of `H` need not be finite.

The groupoid of continuous crossed cocycles of a Weil group with values in the points of a dual
group is the groupoid of Langlands parameters, and the dual group of a Weil restriction is a
coinduced group. The equivalence then identifies the parameters of a Weil restriction with those of
the original group.

## Main definitions

* `TauCeti.CrossedCocycle.shapiroFunctor`: restriction and evaluation, as a functor.
* `TauCeti.CrossedCocycle.coindExtendFunctor`: extension from `H` to `W`, as a functor.
* `TauCeti.CrossedCocycle.shapiroEquivalence`: the equivalence of groupoids.
* `TauCeti.CrossedCocycle.coindExtendIso`: the comparison of the extensions for two choices of
  representatives.
* `TauCeti.CrossedCocycle.shapiroClassEquiv`: the bijection on gauge classes.

## Main results

* `TauCeti.CrossedCocycle.continuous_shapiro`: the image of a continuous crossed cocycle in the
  coinduced group is continuous, for each subgroup `H`.
* `TauCeti.CrossedCocycle.continuous_shapiro_iff`: a crossed cocycle in the coinduced group is
  continuous exactly when its image is, for an open subgroup `H`.
* `TauCeti.CrossedCocycle.continuous_coindExtend`: the extension of a continuous crossed cocycle
  is continuous, for an open subgroup `H`.
* `TauCeti.CrossedCocycle.shapiroEquivalence_unitIso_hom_app_hom_coe` and
  `TauCeti.CrossedCocycle.shapiroEquivalence_counitIso_hom_app_hom`: the gauges of the unit and of
  the counit of the equivalence.
* `TauCeti.CrossedCocycle.shapiroClassEquiv_symm_mk`: the inverse on gauge classes is given by the
  extension, for each choice of representatives.
* `TauCeti.CrossedCocycle.eq_coindExtendIso_hom`: if the two choices agree at `1`, the
  comparison is the only natural transformation whose gauges have the value `1` at `1`.
* `TauCeti.CrossedCocycle.coindExtendIso_refl` and
  `TauCeti.CrossedCocycle.coindExtendIso_trans`: the comparisons are compatible for three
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
theorem continuous_shapiro {c : CrossedCocycle α.coindAction} (hc : Continuous c) :
    Continuous c.shapiro := by
  rw [shapiro_eq_map_comap]
  exact continuous_map _ (continuous_comap hc continuous_subtypeVal) α.continuous_coindEval

variable [SeparatelyContinuousMul W] (hH : IsOpen (H : Set W))

include hH in
/-- For an open subgroup acting with continuous orbit maps, a crossed cocycle in the coinduced group
is continuous if and only if its image under the Shapiro map is continuous. -/
theorem continuous_shapiro_iff [ContinuousMul A] (hα : ∀ a : A, Continuous fun h ↦ α h a)
    {c : CrossedCocycle α.coindAction} :
    Continuous c.shapiro ↔ Continuous c := by
  refine ⟨fun hc ↦ ?_, continuous_shapiro⟩
  have h₁ : Continuous fun w ↦ (c w : W → A) 1 := by
    rw [H.continuous_iff_forall_continuous_mul_of_isOpen hH]
    intro x
    simp only [coind_apply_subgroup_mul_coe_one]
    exact hc.mul (hα ((c x : W → A) 1))
  refine continuous_induced_rng.2 (continuous_pi fun x ↦ ?_)
  simpa only [Function.comp_def, coind_coe_apply_eq_inv_mul c _ x] using
    (h₁.comp (continuous_const_mul x)).const_mul ((c x : W → A) 1)⁻¹

include hH in
/-- The extension of a continuous crossed cocycle of an open subgroup is continuous. The action of
the subgroup need not have continuous orbit maps. -/
theorem continuous_coindExtend [ContinuousConstSMul A A] (r : W → H)
    (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
    {c : CrossedCocycle α} (hc : Continuous c) : Continuous (c.coindExtend r hr) := by
  have hr' : Continuous r := H.continuous_of_isOpen_of_map_mul_eq_mul hH hr
  refine continuous_induced_rng.2 (continuous_pi fun x ↦ ?_)
  simpa [Function.comp_def] using
    (continuous_const_smul (c (r x))⁻¹).comp (hc.comp (hr'.comp (continuous_const_mul x)))

variable [ContinuousMul A] (hα : ∀ a : A, Continuous fun h ↦ α h a)

/-! ### The Shapiro functor -/

/-- The Shapiro map on continuous crossed cocycles, equivariant along evaluation at `1`. -/
def shapiroHom :
    continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα)
      →ₑ[α.coindEval] continuousSubMulAction α hα where
  toFun c := ⟨c.val.shapiro, (mem_continuousSubMulAction hα).2 <|
    continuous_shapiro ((mem_continuousSubMulAction _).1 c.property)⟩
  map_smul' b c := Subtype.ext (by simp)

/-- The underlying crossed cocycle of `shapiroHom` is the image under the Shapiro map. -/
@[simp]
theorem coe_shapiroHom (c : continuousSubMulAction α.coindAction
    (α.continuous_coindAction_apply hH hα)) :
    (shapiroHom hH hα c : CrossedCocycle α) = c.val.shapiro :=
  (rfl)

/-- **The Shapiro functor** from the groupoid of continuous crossed cocycles of `W` in the
coinduced group to the groupoid of continuous crossed cocycles of `H` in `A`. It restricts a crossed
cocycle to `H` and evaluates at `1`, and it evaluates a gauge at `1`. -/
abbrev shapiroFunctor :
    ActionCategory α.coindSubgroup
        (continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα)) ⥤
      ActionCategory A (continuousSubMulAction α hα) :=
  ActionCategory.map α.coindEval (shapiroHom hH hα)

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
theorem actionCategory_hom_ext_of_coindEval_eq {X Y : ActionCategory α.coindSubgroup
    (continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα))}
    {f g : X ⟶ Y} (h : α.coindEval f.hom = α.coindEval g.hom) : f = g :=
  (shapiroFunctor hH hα).map_injective
    (Functor.Elements.hom_ext (by simpa only [ActionCategory.map_map_hom] using h))

/-! ### The extension functors -/

section Extend

variable (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)

/-- The extension of continuous crossed cocycles, equivariant along `MonoidHom.coindSection`. -/
def coindExtendHom :
    continuousSubMulAction α hα →ₑ[α.coindSection r hr]
      continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα) where
  toFun c := ⟨c.val.coindExtend r hr, (mem_continuousSubMulAction _).2 <|
    continuous_coindExtend hH r hr ((mem_continuousSubMulAction hα).1 c.property)⟩
  map_smul' a c := Subtype.ext (by simp)

/-- The underlying crossed cocycle of `coindExtendHom` is the extension. -/
@[simp]
theorem coe_coindExtendHom (c : continuousSubMulAction α hα) :
    (coindExtendHom hH hα r hr c : CrossedCocycle α.coindAction) =
      c.val.coindExtend r hr :=
  (rfl)

/-- **The extension functor** for a map `r : W → H` with `r (h * x) = h * r x`. It extends a
continuous crossed cocycle of `H` in `A` to `W`, and it sends a gauge `a` to `x ↦ α (r x) a`. -/
abbrev coindExtendFunctor :
    ActionCategory A (continuousSubMulAction α hα) ⥤
      ActionCategory α.coindSubgroup
        (continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα)) :=
  ActionCategory.map (α.coindSection r hr) (coindExtendHom hH hα r hr)

/-- For a normalized choice of representatives, the extension functor followed by the Shapiro
functor is the identity. -/
theorem coindExtendFunctor_comp_shapiroFunctor (hr₁ : r 1 = 1) :
    coindExtendFunctor hH hα r hr ⋙ shapiroFunctor hH hα = 𝟭 _ := by
  have : MonoidHom.CompTriple (α.coindSection r hr) α.coindEval (MonoidHom.id A) :=
    ⟨α.coindEval_comp_coindSection r hr hr₁⟩
  rw [ActionCategory.map_comp (α.coindSection r hr) (coindExtendHom hH hα r hr)
    (shapiroHom hH hα) (χ := MonoidHom.id A), ← ActionCategory.map_id]
  congr 1
  ext c : 2
  simp [hr₁]

/-- For a normalized choice of representatives, the isomorphism from the extension functor
followed by the Shapiro functor to the identity. Each of its gauges is `1`. -/
private noncomputable def coindExtendFunctorCompShapiroFunctorIso (hr₁ : r 1 = 1) :
    coindExtendFunctor hH hα r hr ⋙ shapiroFunctor hH hα ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun c ↦ asIso <| Functor.Elements.homMk (1 : A) <| by
      have h : (1 : A) •
          ((shapiroFunctor hH hα).obj ((coindExtendFunctor hH hα r hr).obj c)).back =
            c.back := by
        rw [one_smul, ActionCategory.back_map_obj, ActionCategory.back_map_obj]
        exact Subtype.ext (by simp [hr₁])
      -- `homMk` asks for this equation through `actionAsFunctor`, where the map of `m` is `m • ·`
      -- by definition.
      exact h)
    fun g ↦ Functor.Elements.hom_ext <| by
      have h : α.coindEval (α.coindSection r hr g.hom) = g.hom :=
        DFunLike.congr_fun (α.coindEval_comp_coindSection r hr hr₁) g.hom
      simp only [asIso_hom, ActionCategory.comp_hom, Functor.comp_map, Functor.id_map,
        ActionCategory.map_map_hom, h]
      exact (one_mul _).trans (mul_one _).symm

/-- The equivalence of Shapiro's lemma for a normalized choice of representatives, with the
extension functor as inverse and with the identity as counit. -/
private noncomputable def normalizedShapiroEquivalence (hr₁ : r 1 = 1) :
    ActionCategory α.coindSubgroup
        (continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα)) ≌
      ActionCategory A (continuousSubMulAction α hα) where
  functor := shapiroFunctor hH hα
  inverse := coindExtendFunctor hH hα r hr
  unitIso := Functor.fullyFaithfulCancelRight (shapiroFunctor hH hα) <|
    (Functor.leftUnitor _).trans <| (Functor.rightUnitor _).symm.trans <|
      (Functor.isoWhiskerLeft _
        (coindExtendFunctorCompShapiroFunctorIso hH hα r hr hr₁).symm).trans
        (Functor.associator _ _ _).symm
  counitIso := coindExtendFunctorCompShapiroFunctorIso hH hα r hr hr₁
  functor_unitIso_comp X := by simp

private theorem coindEval_normalizedShapiroEquivalence_unitIso_hom_app_hom (hr₁ : r 1 = 1)
    (c : ActionCategory α.coindSubgroup
      (continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα))) :
    α.coindEval ((normalizedShapiroEquivalence hH hα r hr hr₁).unitIso.hom.app c).hom = 1 := by
  rw [← ActionCategory.map_map_hom α.coindEval (shapiroHom hH hα)]
  simp [normalizedShapiroEquivalence, coindExtendFunctorCompShapiroFunctorIso,
    ActionCategory.inv_hom]

private theorem normalizedShapiroEquivalence_counitIso_hom_app_hom (hr₁ : r 1 = 1)
    (c : ActionCategory A (continuousSubMulAction α hα)) :
    ((normalizedShapiroEquivalence hH hα r hr hr₁).counitIso.hom.app c).hom = (1 : A) :=
  (rfl)

end Extend

/-! ### Independence of the representatives -/

section Comparison

variable (r r' r'' : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
  (hr' : ∀ (h : H) (x : W), r' (h * x) = h * r' x)
  (hr'' : ∀ (h : H) (x : W), r'' (h * x) = h * r'' x)

/-- The canonical isomorphism between the extension functors for two choices of representatives. Its
component at `c` is the arrow with the gauge `x ↦ (c (r' x))⁻¹ * c (r x)`. -/
noncomputable def coindExtendIso :
    coindExtendFunctor hH hα r hr ≅ coindExtendFunctor hH hα r' hr' :=
  NatIso.ofComponents
    (fun c ↦ asIso <| Functor.Elements.homMk (c.back.val.coindExtendGauge r r' hr hr') <| by
      have h : c.back.val.coindExtendGauge r r' hr hr' •
          ((coindExtendFunctor hH hα r hr).obj c).back =
            ((coindExtendFunctor hH hα r' hr').obj c).back := by
        rw [ActionCategory.back_map_obj, ActionCategory.back_map_obj]
        exact Subtype.ext (by simp)
      -- `homMk` asks for this equation through `actionAsFunctor`, where the map of `m` is `m • ·`
      -- by definition.
      exact h)
    fun {c d} g ↦ Functor.Elements.hom_ext <| by
      have h : d.back.val = g.hom • c.back.val :=
        (congrArg Subtype.val (ActionCategory.hom_smul (x := c.back) (y := d.back) g)).symm
      simp only [asIso_hom, ActionCategory.comp_hom, ActionCategory.map_map_hom, h]
      exact c.back.val.coindExtendGauge_smul_mul_coindSection r r' hr hr' g.hom

/-- The gauge of the comparison at `c` is `x ↦ (c (r' x))⁻¹ * c (r x)`. -/
@[simp]
theorem coindExtendIso_hom_app_hom (c : ActionCategory A (continuousSubMulAction α hα)) :
    ((coindExtendIso hH hα r r' hr hr').hom.app c).hom =
      c.back.val.coindExtendGauge r r' hr hr' := by
  simp [coindExtendIso]

/-- If the two choices agree at `1`, for example if both are normalized, then the comparison is the
only natural transformation between the two extension functors whose gauges have the value `1`
at `1`. -/
theorem eq_coindExtendIso_hom (h₁ : r 1 = r' 1)
    (τ : coindExtendFunctor hH hα r hr ⟶ coindExtendFunctor hH hα r' hr')
    (hτ : ∀ c, α.coindEval (τ.app c).hom = 1) :
    τ = (coindExtendIso hH hα r r' hr hr').hom := by
  ext c : 2
  apply actionCategory_hom_ext_of_coindEval_eq hH hα
  rw [hτ]
  simp [h₁]

/-- The comparison of a choice of representatives with itself is the identity. -/
@[simp]
theorem coindExtendIso_refl :
    coindExtendIso hH hα r r hr hr = Iso.refl _ := by
  ext c : 3
  refine Functor.Elements.hom_ext ?_
  simp only [coindExtendIso_hom_app_hom, coindExtendGauge_self, Iso.refl_hom,
    NatTrans.id_app, ActionCategory.id_hom]

/-- The comparison maps for three choices of representatives compose. -/
@[reassoc (attr := simp)]
theorem coindExtendIso_hom_comp_hom :
    (coindExtendIso hH hα r r' hr hr').hom ≫ (coindExtendIso hH hα r' r'' hr' hr'').hom =
      (coindExtendIso hH hα r r'' hr hr'').hom := by
  ext c : 2
  refine Functor.Elements.hom_ext ?_
  simp only [NatTrans.comp_app, ActionCategory.comp_hom, coindExtendIso_hom_app_hom]
  exact c.back.val.coindExtendGauge_mul_coindExtendGauge r r' r'' hr hr' hr''

/-- The comparisons for three choices of representatives compose. -/
@[simp]
theorem coindExtendIso_trans :
    coindExtendIso hH hα r r' hr hr' ≪≫ coindExtendIso hH hα r' r'' hr' hr'' =
      coindExtendIso hH hα r r'' hr hr'' :=
  Iso.ext (coindExtendIso_hom_comp_hom hH hα r r' r'' hr hr' hr'')

/-- The inverse map of the comparison is the comparison map in the other direction. -/
@[simp]
theorem coindExtendIso_inv :
    (coindExtendIso hH hα r r' hr hr').inv = (coindExtendIso hH hα r' r hr' hr).hom :=
  Iso.inv_ext (by simp)

/-- The inverse of the comparison is the comparison in the other direction. -/
@[simp]
theorem coindExtendIso_symm :
    (coindExtendIso hH hα r r' hr hr').symm = coindExtendIso hH hα r' r hr' hr :=
  Iso.ext (coindExtendIso_inv hH hα r r' hr hr')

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
    ActionCategory α.coindSubgroup
        (continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα)) ≌
      ActionCategory A (continuousSubMulAction α hα) :=
  (normalizedShapiroEquivalence hH hα (normalizedRepresentative H)
    (normalizedRepresentative_mul H) (normalizedRepresentative_one H)).changeInverse
      (coindExtendIso hH hα (normalizedRepresentative H) r
        (normalizedRepresentative_mul H) hr)

/-- The functor of the equivalence is the Shapiro functor. -/
@[simp]
theorem shapiroEquivalence_functor :
    (shapiroEquivalence hH hα r hr).functor = shapiroFunctor hH hα :=
  (rfl)

/-- The inverse of the equivalence is the extension functor. -/
@[simp]
theorem shapiroEquivalence_inverse :
    (shapiroEquivalence hH hα r hr).inverse = coindExtendFunctor hH hα r hr :=
  (rfl)

/-- At `1`, the gauge of the unit of `shapiroEquivalence` is the gauge of the comparison with the
representatives `r` times the gauge of the unit for the chosen normalized representatives. -/
private theorem coindEval_shapiroEquivalence_unitIso_hom_app_hom_eq_mul
    (c : ActionCategory α.coindSubgroup
      (continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα))) :
    α.coindEval ((shapiroEquivalence hH hα r hr).unitIso.hom.app c).hom =
      α.coindEval ((coindExtendIso hH hα (normalizedRepresentative H) r
          (normalizedRepresentative_mul H) hr).hom.app ((shapiroFunctor hH hα).obj c)).hom *
        α.coindEval ((normalizedShapiroEquivalence hH hα (normalizedRepresentative H)
          (normalizedRepresentative_mul H)
          (normalizedRepresentative_one H)).unitIso.hom.app c).hom := by
  let e := normalizedShapiroEquivalence hH hα (normalizedRepresentative H)
    (normalizedRepresentative_mul H) (normalizedRepresentative_one H)
  -- `shapiroEquivalence` is a `changeInverse` by definition. The two arrows compose only up to
  -- the definitional equality of the objects `(F ⋙ G).obj c` and `G.obj (F.obj c)`, so `rw`
  -- cannot apply `ActionCategory.comp_hom` here.
  have key : (shapiroEquivalence hH hα r hr).unitIso.hom.app c = e.unitIso.hom.app c ≫
      (coindExtendIso hH hα (normalizedRepresentative H) r
        (normalizedRepresentative_mul H) hr).hom.app (e.functor.obj c) :=
    Equivalence.changeInverse_unitIso_hom_app _ _ _
  refine (congrArg (fun f ↦ α.coindEval f.hom) key).trans ?_
  exact (congrArg α.coindEval (ActionCategory.comp_hom _ _)).trans (map_mul _ _ _)

/-- The gauge of the counit of `shapiroEquivalence` is the value at `1` of the gauge of the
comparison with the chosen normalized representatives. -/
private theorem shapiroEquivalence_counitIso_hom_app_hom_eq_coindEval
    (c : ActionCategory A (continuousSubMulAction α hα)) :
    ((shapiroEquivalence hH hα r hr).counitIso.hom.app c).hom =
      α.coindEval ((coindExtendIso hH hα (normalizedRepresentative H) r
        (normalizedRepresentative_mul H) hr).inv.app c).hom := by
  let e := normalizedShapiroEquivalence hH hα (normalizedRepresentative H)
    (normalizedRepresentative_mul H) (normalizedRepresentative_one H)
  -- `shapiroEquivalence` is a `changeInverse` by definition. The type ascription identifies the
  -- source of the normalized counit with an object in the image of the Shapiro functor, again by
  -- definition.
  have key : (shapiroEquivalence hH hα r hr).counitIso.hom.app c = (shapiroFunctor hH hα).map
      ((coindExtendIso hH hα (normalizedRepresentative H) r
        (normalizedRepresentative_mul H) hr).inv.app c) ≫
        (e.counitIso.hom.app c : (shapiroFunctor hH hα).obj ((coindExtendFunctor hH hα
          (normalizedRepresentative H) (normalizedRepresentative_mul H)).obj c) ⟶ c) :=
    Equivalence.changeInverse_counitIso_hom_app _ _ _
  rw [key]
  refine Eq.trans (ActionCategory.comp_hom _ _) ?_
  rw [normalizedShapiroEquivalence_counitIso_hom_app_hom, one_mul, ActionCategory.map_map_hom]

/-- The gauge of the unit of the equivalence at `c` has the value `(c (r 1) 1)⁻¹` at `1`, so the
value `1` when `r 1 = 1`. By
`TauCeti.CrossedCocycle.actionCategory_hom_ext_of_coindEval_eq`, this determines the gauge. -/
theorem coindEval_shapiroEquivalence_unitIso_hom_app_hom
    (c : ActionCategory α.coindSubgroup
      (continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα))) :
    α.coindEval ((shapiroEquivalence hH hα r hr).unitIso.hom.app c).hom =
      ((c.back.val (r 1) : W → A) 1)⁻¹ := by
  rw [coindEval_shapiroEquivalence_unitIso_hom_app_hom_eq_mul,
    coindExtendIso_hom_app_hom,
    coindEval_normalizedShapiroEquivalence_unitIso_hom_app_hom]
  simp [normalizedRepresentative_one, apply_one, shapiro_apply]

/-- The gauge of the unit of the equivalence at `c` is `x ↦ (c (r x) 1)⁻¹ * c x 1`. -/
@[simp]
theorem shapiroEquivalence_unitIso_hom_app_hom_coe
    (c : ActionCategory α.coindSubgroup
      (continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα)))
    (x : W) :
    (((shapiroEquivalence hH hα r hr).unitIso.hom.app c).hom : α.coindSubgroup).val x =
      ((c.back.val (r x) : W → A) 1)⁻¹ * (c.back.val x : W → A) 1 := by
  have h : (((shapiroEquivalence hH hα r hr).unitIso.hom.app c).hom : α.coindSubgroup) •
      c.back.val = c.back.val.shapiro.coindExtend r hr := by
    have hc : ((shapiroEquivalence hH hα r hr).inverse.obj
        ((shapiroEquivalence hH hα r hr).functor.obj c)).back =
          coindExtendHom hH hα r hr (shapiroHom hH hα c.back) := by
      rw [shapiroEquivalence_inverse, shapiroEquivalence_functor, ActionCategory.back_map_obj,
        ActionCategory.back_map_obj]
    have h' : (((shapiroEquivalence hH hα r hr).unitIso.hom.app c).hom : α.coindSubgroup) •
        c.back = coindExtendHom hH hα r hr (shapiroHom hH hα c.back) :=
      (ActionCategory.hom_smul (x := _) (y := _)
        ((shapiroEquivalence hH hα r hr).unitIso.hom.app c)).trans hc
    have h'' := congrArg Subtype.val h'
    rw [SubMulAction.val_smul, coe_coindExtendHom, coe_shapiroHom] at h''
    exact h''
  have h₁ := (α.coindEval_apply _).symm.trans
    (coindEval_shapiroEquivalence_unitIso_hom_app_hom hH hα r hr c)
  rw [coind_coe_eq_of_smul_eq h x, h₁]
  simp [shapiro_apply, mul_assoc]

/-- The gauge of the inverse of the unit of the equivalence at `c` is
`x ↦ (c x 1)⁻¹ * c (r x) 1`. -/
@[simp]
theorem shapiroEquivalence_unitIso_inv_app_hom_coe
    (c : ActionCategory α.coindSubgroup
      (continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα)))
    (x : W) :
    (((shapiroEquivalence hH hα r hr).unitIso.inv.app c).hom : α.coindSubgroup).val x =
      ((c.back.val x : W → A) 1)⁻¹ * (c.back.val (r x) : W → A) 1 := by
  rw [IsIso.eq_inv_of_hom_inv_id (Iso.hom_inv_id_app _ c), ActionCategory.inv_hom,
    Subgroup.coe_inv, Pi.inv_apply, shapiroEquivalence_unitIso_hom_app_hom_coe hH hα r hr,
    mul_inv_rev, inv_inv]

/-- The gauge of the counit of the equivalence at `c` is `c (r 1)`, so `1` when `r 1 = 1`. -/
@[simp]
theorem shapiroEquivalence_counitIso_hom_app_hom
    (c : ActionCategory A (continuousSubMulAction α hα)) :
    ((shapiroEquivalence hH hα r hr).counitIso.hom.app c).hom = (c.back.val (r 1) : A) := by
  rw [shapiroEquivalence_counitIso_hom_app_hom_eq_coindEval, coindExtendIso_inv,
    coindExtendIso_hom_app_hom]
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
    orbitRel.Quotient α.coindSubgroup
        (continuousSubMulAction α.coindAction (α.continuous_coindAction_apply hH hα)) ≃
      orbitRel.Quotient A (continuousSubMulAction α hα) :=
  (ActionCategory.orbitQuotientEquivIsomorphismClasses _ _).trans <|
    (shapiroFunctor hH hα).asEquivalence.isomorphismClassesEquiv.trans
      (ActionCategory.orbitQuotientEquivIsomorphismClasses _ _).symm

/-- The bijection on gauge classes sends the class of `c` to the class of its image. -/
@[simp]
theorem shapiroClassEquiv_mk (c : continuousSubMulAction α.coindAction
    (α.continuous_coindAction_apply hH hα)) :
    shapiroClassEquiv hH hα (Quotient.mk _ c) = Quotient.mk _ (shapiroHom hH hα c) := by
  rw [shapiroClassEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq]
  simp

/-- The inverse of the bijection on gauge classes sends the class of `c` to the class of its
extension, for each choice of representatives of the right cosets. -/
theorem shapiroClassEquiv_symm_mk (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
    (c : continuousSubMulAction α hα) :
    (shapiroClassEquiv hH hα).symm (Quotient.mk _ c) =
      Quotient.mk _ (coindExtendHom hH hα r hr c) := by
  rw [Equiv.symm_apply_eq, shapiroClassEquiv_mk]
  exact Quotient.sound (orbitRel_apply.2 ⟨c.val (r 1), Subtype.ext (by simp)⟩)

end CrossedCocycle

end TauCeti
