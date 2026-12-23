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
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Shapiro's lemma for groupoids of continuous crossed cocycles

Let `W` be a group with a topology for which multiplication is separately continuous, for example a
topological group. Let `H` be an open subgroup of `W`, and let `H` act on a topological group `A`,
not necessarily commutative, through `α : H →* MulAut A` with continuous orbit maps. The coinduced
group `TauCeti.coinducedSubgroup α` has the topology of pointwise convergence.

The continuous crossed cocycles of `W` in the coinduced group, with gauges as arrows, form a
groupoid, and so do the continuous crossed cocycles of `H` in `A`. Restriction to `H` followed by
evaluation at `1` is an equivalence between these groupoids. Each choice of representatives of the
right cosets of `H`, given by a map `r : W → H` with `r (h * x) = h * r x` and `r 1 = 1`, gives an
explicit inverse. The inverses for two choices are isomorphic by a unique natural isomorphism whose
gauges have the value `1` at `1`, and these isomorphisms compose. Such a map `r` always exists, by
`Subgroup.exists_isComplement_right`, and it need not be continuous. The index of `H` need not be
finite.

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

* `TauCeti.CrossedCocycle.continuous_shapiro_iff`: a crossed cocycle in the coinduced group is
  continuous exactly when its image is.
* `TauCeti.CrossedCocycle.shapiroEquivalence_unitIso_hom_app_hom_coe`: the gauges of the unit of
  the equivalence.
* `TauCeti.CrossedCocycle.shapiroClassEquiv_symm_mk`: the inverse on gauge classes is given by the
  extension, for each normalized choice of representatives.
* `TauCeti.CrossedCocycle.eq_coinducedExtendIso_hom`: the comparison is the only natural
  transformation whose gauges have the value `1` at `1`.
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

variable [SeparatelyContinuousMul W] [IsTopologicalGroup A] (hH : IsOpen (H : Set W))
  (hα : ∀ a : A, Continuous fun h ↦ α h a)

/-! ### Continuity -/

include hH hα in
/-- A crossed cocycle in the coinduced group of an open subgroup is continuous if and only if its
image under the Shapiro map is continuous. -/
theorem continuous_shapiro_iff {c : CrossedCocycle (coinducedAction α)} :
    Continuous c.shapiro ↔ Continuous c := by
  constructor
  · intro hc
    have h₁ : Continuous fun w ↦ (c w : W → A) 1 := by
      rw [H.continuous_iff_forall_continuous_mul_of_isOpen hH]
      intro x
      simp only [coinduced_apply_subgroup_mul_coe_one]
      exact hc.mul (hα ((c x : W → A) 1))
    refine continuous_induced_rng.2 (continuous_pi fun x ↦ ?_)
    simpa only [Function.comp_def, coinduced_coe_apply_eq_inv_mul c _ x] using
      (h₁.comp (continuous_const_mul x)).const_mul ((c x : W → A) 1)⁻¹
  · intro hc
    rw [shapiro_eq_map_comap]
    exact continuous_map _ (continuous_comap hc continuous_subtypeVal) (continuous_coinducedEval α)

include hH hα in
/-- The extension of a continuous crossed cocycle of an open subgroup is continuous. -/
theorem continuous_coinducedExtend (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
    {c : CrossedCocycle α} (hc : Continuous c) : Continuous (c.coinducedExtend r hr) := by
  rw [← continuous_shapiro_iff hH hα]
  have h (g : H) : (c.coinducedExtend r hr).shapiro g =
      (c (r 1))⁻¹ * (c g * α g (c (r 1))) := by
    have hg : r g = g * r 1 := by simpa using hr g 1
    simp [hg, c.apply_mul]
  simpa only [funext h, Pi.mul_apply] using (hc.mul (hα (c (r 1)))).const_mul (c (r 1))⁻¹

/-! ### The Shapiro functor -/

/-- The Shapiro map on continuous crossed cocycles, equivariant along evaluation at `1`. -/
def shapiroHom :
    continuousSubMulAction (coinducedAction α) (continuous_coinducedAction_apply hH hα)
      →ₑ[coinducedEval α] continuousSubMulAction α hα where
  toFun c := ⟨c.val.shapiro, (mem_continuousSubMulAction hα).2 <|
    (continuous_shapiro_iff hH hα).2 ((mem_continuousSubMulAction _).1 c.property)⟩
  map_smul' b c := Subtype.ext (by simp)

/-- The underlying crossed cocycle of `shapiroHom` is the image under the Shapiro map. -/
@[simp]
theorem coe_shapiroHom (c : continuousSubMulAction (coinducedAction α)
    (continuous_coinducedAction_apply hH hα)) :
    (shapiroHom hH hα c : CrossedCocycle α) = c.val.shapiro :=
  (rfl)

/-- **The Shapiro functor** from the groupoid of continuous crossed cocycles of `W` in the
coinduced group to the groupoid of continuous crossed cocycles of `H` in `A`. It restricts a crossed
cocycle to `H` and evaluates at `1`, and it evaluates a gauge at `1`. -/
abbrev shapiroFunctor :
    ActionCategory (coinducedSubgroup α)
        (continuousSubMulAction (coinducedAction α) (continuous_coinducedAction_apply hH hα)) ⥤
      ActionCategory A (continuousSubMulAction α hα) :=
  ActionCategory.map (coinducedEval α) (shapiroHom hH hα)

/-- The Shapiro functor is faithful, since a gauge is determined by its value at `1`. -/
instance faithful_shapiroFunctor : (shapiroFunctor hH hα).Faithful := by
  refine (ActionCategory.faithful_map_iff _ _).2 fun c b b' h hb ↦ ?_
  have h' : b • c.val = b' • c.val := by
    simpa only [SubMulAction.val_smul] using congrArg Subtype.val h
  have hs : (b : W → A) 1 • c.val.shapiro = (b' • c.val).shapiro := by rw [← h', shapiro_smul]
  exact (existsUnique_smul_eq_of_smul_shapiro_eq hs).unique ⟨rfl, h'⟩ ⟨by simpa using hb.symm, rfl⟩

/-- The Shapiro functor is full, since gauges between image cocycles lift. -/
instance full_shapiroFunctor : (shapiroFunctor hH hα).Full := by
  refine (ActionCategory.full_map_iff _ _).2 fun c c' a h ↦ ?_
  have h' : a • c.val.shapiro = c'.val.shapiro := by
    simpa only [SubMulAction.val_smul, coe_shapiroHom] using congrArg Subtype.val h
  obtain ⟨b, ⟨hb, hc⟩, -⟩ := existsUnique_smul_eq_of_smul_shapiro_eq h'
  exact ⟨b, by simpa using hb, Subtype.ext (by rw [SubMulAction.val_smul, hc])⟩

/-- Two arrows between continuous crossed cocycles in the coinduced group are equal if their gauges
have the same value at `1`. -/
theorem actionCategory_hom_ext_of_coinducedEval_eq {X Y : ActionCategory (coinducedSubgroup α)
    (continuousSubMulAction (coinducedAction α) (continuous_coinducedAction_apply hH hα))}
    {f g : X ⟶ Y} (h : coinducedEval α f.hom = coinducedEval α g.hom) : f = g :=
  (shapiroFunctor hH hα).map_injective
    (Functor.Elements.hom_ext (by simpa only [ActionCategory.map_map_hom] using h))

/-! ### The extension functors -/

section Extend

variable (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)

/-- The extension of continuous crossed cocycles, equivariant along `TauCeti.coinducedLift`. -/
def coinducedExtendHom :
    continuousSubMulAction α hα →ₑ[coinducedLift α r hr]
      continuousSubMulAction (coinducedAction α) (continuous_coinducedAction_apply hH hα) where
  toFun c := ⟨c.val.coinducedExtend r hr, (mem_continuousSubMulAction _).2 <|
    continuous_coinducedExtend hH hα r hr ((mem_continuousSubMulAction hα).1 c.property)⟩
  map_smul' a c := Subtype.ext (by simp)

/-- The underlying crossed cocycle of `coinducedExtendHom` is the extension. -/
@[simp]
theorem coe_coinducedExtendHom (c : continuousSubMulAction α hα) :
    (coinducedExtendHom hH hα r hr c : CrossedCocycle (coinducedAction α)) =
      c.val.coinducedExtend r hr :=
  (rfl)

/-- **The extension functor** for a map `r : W → H` with `r (h * x) = h * r x`. It extends a
continuous crossed cocycle of `H` in `A` to `W`, and it sends a gauge `a` to `x ↦ α (r x) a`. -/
abbrev coinducedExtendFunctor :
    ActionCategory A (continuousSubMulAction α hα) ⥤
      ActionCategory (coinducedSubgroup α)
        (continuousSubMulAction (coinducedAction α) (continuous_coinducedAction_apply hH hα)) :=
  ActionCategory.map (coinducedLift α r hr) (coinducedExtendHom hH hα r hr)

/-- For a normalized choice of representatives, the extension functor followed by the Shapiro
functor is the identity. -/
theorem coinducedExtendFunctor_comp_shapiroFunctor (hr₁ : r 1 = 1) :
    coinducedExtendFunctor hH hα r hr ⋙ shapiroFunctor hH hα = 𝟭 _ := by
  have : MonoidHom.CompTriple (coinducedLift α r hr) (coinducedEval α) (MonoidHom.id A) :=
    ⟨coinducedEval_comp_coinducedLift α r hr hr₁⟩
  rw [ActionCategory.map_comp (coinducedLift α r hr) (coinducedExtendHom hH hα r hr)
    (shapiroHom hH hα) (χ := MonoidHom.id A), ← ActionCategory.map_id]
  congr 1
  ext c : 2
  simp [hr₁]

/-- **Shapiro's lemma for groupoids of continuous crossed cocycles.** For an open subgroup `H` of
`W` acting on `A` with continuous orbit maps, restriction to `H` followed by evaluation at `1` is an
equivalence from the groupoid of continuous crossed cocycles of `W` in the coinduced group to the
groupoid of continuous crossed cocycles of `H` in `A`. A normalized choice of representatives of the
right cosets gives the inverse. -/
noncomputable def shapiroEquivalence (hr₁ : r 1 = 1) :
    ActionCategory (coinducedSubgroup α)
        (continuousSubMulAction (coinducedAction α) (continuous_coinducedAction_apply hH hα)) ≌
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

/-- The functor of the equivalence is the Shapiro functor. -/
@[simp]
theorem shapiroEquivalence_functor (hr₁ : r 1 = 1) :
    (shapiroEquivalence hH hα r hr hr₁).functor = shapiroFunctor hH hα :=
  (rfl)

/-- The inverse of the equivalence is the extension functor. -/
@[simp]
theorem shapiroEquivalence_inverse (hr₁ : r 1 = 1) :
    (shapiroEquivalence hH hα r hr hr₁).inverse = coinducedExtendFunctor hH hα r hr :=
  (rfl)

/-- The gauges of the unit of the equivalence have the value `1` at `1`. By
`TauCeti.CrossedCocycle.actionCategory_hom_ext_of_coinducedEval_eq`, this determines them. -/
theorem coinducedEval_shapiroEquivalence_unitIso_hom_app_hom (hr₁ : r 1 = 1)
    (c : ActionCategory (coinducedSubgroup α)
      (continuousSubMulAction (coinducedAction α) (continuous_coinducedAction_apply hH hα))) :
    coinducedEval α ((shapiroEquivalence hH hα r hr hr₁).unitIso.hom.app c).hom = 1 := by
  rw [← ActionCategory.map_map_hom (coinducedEval α) (shapiroHom hH hα)]
  simp [shapiroEquivalence, eqToHom_app]

/-- The gauge of the unit of the equivalence at `c` is `x ↦ (c (r x) 1)⁻¹ * c x 1`. -/
@[simp]
theorem shapiroEquivalence_unitIso_hom_app_hom_coe (hr₁ : r 1 = 1)
    (c : ActionCategory (coinducedSubgroup α)
      (continuousSubMulAction (coinducedAction α) (continuous_coinducedAction_apply hH hα)))
    (x : W) :
    (((shapiroEquivalence hH hα r hr hr₁).unitIso.hom.app c).hom : coinducedSubgroup α).val x =
      ((c.back.val (r x) : W → A) 1)⁻¹ * (c.back.val x : W → A) 1 := by
  have h : (((shapiroEquivalence hH hα r hr hr₁).unitIso.hom.app c).hom : coinducedSubgroup α) •
      c.back.val = c.back.val.shapiro.coinducedExtend r hr := by
    have hc : ((shapiroEquivalence hH hα r hr hr₁).inverse.obj
        ((shapiroEquivalence hH hα r hr hr₁).functor.obj c)).back =
          coinducedExtendHom hH hα r hr (shapiroHom hH hα c.back) := by
      rw [shapiroEquivalence_inverse, shapiroEquivalence_functor, ActionCategory.back_map_obj,
        ActionCategory.back_map_obj]
    rw [← coe_shapiroHom hH hα, ← coe_coinducedExtendHom hH hα, ← hc]
    refine (SubMulAction.val_smul _ c.back).symm.trans (congrArg Subtype.val ?_)
    -- By definition, an arrow of the action category is a gauge from its source to its target.
    exact ((shapiroEquivalence hH hα r hr hr₁).unitIso.hom.app c).map_val
  have h₁ := (coinducedEval_apply α _).symm.trans
    (coinducedEval_shapiroEquivalence_unitIso_hom_app_hom hH hα r hr hr₁ c)
  rw [coinduced_coe_eq_of_smul_eq h x, h₁]
  simp [hr₁]

end Extend

/-! ### Independence of the representatives -/

section Comparison

variable (r r' r'' : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
  (hr' : ∀ (h : H) (x : W), r' (h * x) = h * r' x)
  (hr'' : ∀ (h : H) (x : W), r'' (h * x) = h * r'' x)
  (hr₁ : r 1 = 1) (hr₁' : r' 1 = 1) (hr₁'' : r'' 1 = 1)

/-- The canonical isomorphism between the extension functors for two normalized choices of
representatives. It is the lift of the identity along the Shapiro functor. -/
noncomputable def coinducedExtendIso :
    coinducedExtendFunctor hH hα r hr ≅ coinducedExtendFunctor hH hα r' hr' :=
  Functor.fullyFaithfulCancelRight (shapiroFunctor hH hα) <|
    eqToIso ((coinducedExtendFunctor_comp_shapiroFunctor hH hα r hr hr₁).trans
      (coinducedExtendFunctor_comp_shapiroFunctor hH hα r' hr' hr₁').symm)

/-- The gauges of the comparison have the value `1` at `1`. -/
theorem coinducedEval_coinducedExtendIso_hom_app_hom
    (c : ActionCategory A (continuousSubMulAction α hα)) :
    coinducedEval α ((coinducedExtendIso hH hα r r' hr hr' hr₁ hr₁').hom.app c).hom = 1 := by
  rw [← ActionCategory.map_map_hom (coinducedEval α) (shapiroHom hH hα)]
  simp [coinducedExtendIso, eqToHom_app]

/-- The comparison is the only natural transformation between the two extension functors whose
gauges have the value `1` at `1`. -/
theorem eq_coinducedExtendIso_hom
    (τ : coinducedExtendFunctor hH hα r hr ⟶ coinducedExtendFunctor hH hα r' hr')
    (hτ : ∀ c, coinducedEval α (τ.app c).hom = 1) :
    τ = (coinducedExtendIso hH hα r r' hr hr' hr₁ hr₁').hom := by
  ext c : 2
  apply actionCategory_hom_ext_of_coinducedEval_eq hH hα
  rw [hτ, coinducedEval_coinducedExtendIso_hom_app_hom]

/-- The gauge of the comparison at `c` is `x ↦ (c (r' x))⁻¹ * c (r x)`. -/
@[simp]
theorem coinducedExtendIso_hom_app_hom (c : ActionCategory A (continuousSubMulAction α hα)) :
    ((coinducedExtendIso hH hα r r' hr hr' hr₁ hr₁').hom.app c).hom =
      c.back.val.coinducedExtendGauge r r' hr hr' := by
  have h : c.back.val.coinducedExtendGauge r r' hr hr' •
      ((coinducedExtendFunctor hH hα r hr).obj c).back =
        ((coinducedExtendFunctor hH hα r' hr').obj c).back := by
    rw [ActionCategory.back_map_obj, ActionCategory.back_map_obj]
    exact Subtype.ext (by simp)
  let f : (coinducedExtendFunctor hH hα r hr).obj c ⟶ (coinducedExtendFunctor hH hα r' hr').obj c :=
    Functor.Elements.homMk (c.back.val.coinducedExtendGauge r r' hr hr') h
  have hf : (coinducedExtendIso hH hα r r' hr hr' hr₁ hr₁').hom.app c = f := by
    apply actionCategory_hom_ext_of_coinducedEval_eq hH hα
    rw [coinducedEval_coinducedExtendIso_hom_app_hom]
    simp [f, hr₁, hr₁']
  rw [hf]

/-- The comparison of a choice of representatives with itself is the identity. -/
@[simp]
theorem coinducedExtendIso_refl :
    coinducedExtendIso hH hα r r hr hr hr₁ hr₁ = Iso.refl _ := by
  ext c : 3
  apply actionCategory_hom_ext_of_coinducedEval_eq hH hα
  simp only [coinducedEval_coinducedExtendIso_hom_app_hom, Iso.refl_hom, NatTrans.id_app,
    ActionCategory.id_hom, _root_.map_one]

/-- The comparisons for three choices of representatives compose. -/
@[simp]
theorem coinducedExtendIso_trans :
    coinducedExtendIso hH hα r r' hr hr' hr₁ hr₁' ≪≫
        coinducedExtendIso hH hα r' r'' hr' hr'' hr₁' hr₁'' =
      coinducedExtendIso hH hα r r'' hr hr'' hr₁ hr₁'' := by
  ext c : 3
  apply actionCategory_hom_ext_of_coinducedEval_eq hH hα
  simp only [Iso.trans_hom, NatTrans.comp_app, ActionCategory.comp_hom, _root_.map_mul,
    coinducedEval_coinducedExtendIso_hom_app_hom, mul_one]

/-- The inverse of the comparison is the comparison in the other direction. -/
@[simp]
theorem coinducedExtendIso_symm :
    (coinducedExtendIso hH hα r r' hr hr' hr₁ hr₁').symm =
      coinducedExtendIso hH hα r' r hr' hr hr₁' hr₁ := by
  ext1
  -- Cancel the comparison, and then use the composition and identity laws.
  rw [Iso.symm_hom, ← cancel_epi (coinducedExtendIso hH hα r r' hr hr' hr₁ hr₁').hom,
    Iso.hom_inv_id, ← Iso.trans_hom, coinducedExtendIso_trans, coinducedExtendIso_refl,
    Iso.refl_hom]

end Comparison

/-! ### Equivalence and gauge classes -/

/-- The Shapiro functor is an equivalence, without a choice of representatives. -/
instance isEquivalence_shapiroFunctor : (shapiroFunctor hH hα).IsEquivalence := by
  obtain ⟨T, hT, h₁⟩ := H.exists_isComplement_right 1
  exact (shapiroEquivalence hH hα (fun x ↦ (hT.equiv x).1)
    (fun h x ↦ by rw [hT.equiv_mul_left])
    (hT.equiv_fst_eq_one_of_mem_of_one_mem H.one_mem h₁)).isEquivalence_functor

/-- The Shapiro map induces a bijection on gauge classes. -/
private theorem bijective_orbitRelQuotientMap_shapiroHom :
    Function.Bijective (shapiroHom hH hα).orbitRelQuotientMap := by
  constructor
  · refine fun q q' ↦ Quotient.inductionOn₂ q q' fun c c' h ↦ ?_
    rw [MulActionHom.orbitRelQuotientMap_mk, MulActionHom.orbitRelQuotientMap_mk] at h
    obtain ⟨a, ha⟩ := orbitRel_apply.1 (Quotient.exact h)
    have ha' : a • c'.val.shapiro = c.val.shapiro := by
      simpa only [SubMulAction.val_smul, coe_shapiroHom] using congrArg Subtype.val ha
    obtain ⟨b, hb⟩ := exists_smul_shapiro_eq_iff.1 ⟨a, ha'⟩
    exact Quotient.sound <| orbitRel_apply.2 ⟨b, Subtype.ext (by rw [SubMulAction.val_smul, hb])⟩
  · refine fun q ↦ Quotient.inductionOn q fun c ↦ ?_
    obtain ⟨d, hd⟩ := (ActionCategory.essSurj_map_iff (coinducedEval α) (shapiroHom hH hα)).1
      inferInstance c
    exact ⟨Quotient.mk _ d, (MulActionHom.orbitRelQuotientMap_mk _ d).trans (Quotient.sound hd)⟩

/-- **Shapiro's lemma for gauge classes.** Restriction to an open subgroup followed by evaluation
at `1` is a bijection from the gauge classes of continuous crossed cocycles in the coinduced group
to the gauge classes of continuous crossed cocycles of the subgroup. -/
noncomputable def shapiroClassEquiv :
    orbitRel.Quotient (coinducedSubgroup α)
        (continuousSubMulAction (coinducedAction α) (continuous_coinducedAction_apply hH hα)) ≃
      orbitRel.Quotient A (continuousSubMulAction α hα) :=
  Equiv.ofBijective _ (bijective_orbitRelQuotientMap_shapiroHom hH hα)

/-- The bijection on gauge classes sends the class of `c` to the class of its image. -/
@[simp]
theorem shapiroClassEquiv_mk (c : continuousSubMulAction (coinducedAction α)
    (continuous_coinducedAction_apply hH hα)) :
    shapiroClassEquiv hH hα (Quotient.mk _ c) = Quotient.mk _ (shapiroHom hH hα c) := by
  rw [shapiroClassEquiv, Equiv.ofBijective_apply, MulActionHom.orbitRelQuotientMap_mk]

/-- The inverse of the bijection on gauge classes sends the class of `c` to the class of its
extension, for each normalized choice of representatives of the right cosets. -/
theorem shapiroClassEquiv_symm_mk (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
    (hr₁ : r 1 = 1) (c : continuousSubMulAction α hα) :
    (shapiroClassEquiv hH hα).symm (Quotient.mk _ c) =
      Quotient.mk _ (coinducedExtendHom hH hα r hr c) := by
  have h : shapiroHom hH hα (coinducedExtendHom hH hα r hr c) = c :=
    Subtype.ext (by rw [coe_shapiroHom, coe_coinducedExtendHom, shapiro_coinducedExtend r hr hr₁])
  rw [Equiv.symm_apply_eq, shapiroClassEquiv_mk, h]

end CrossedCocycle

end TauCeti
