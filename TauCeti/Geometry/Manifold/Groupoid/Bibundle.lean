/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Bibundle
public import TauCeti.Geometry.Manifold.Groupoid.Action
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Principal actions of Lie groupoids and the unit bibundle

Let a Lie groupoid `Γ ⇉ M` (`TauCeti.IsLieGroupoid I J C`, with objects `C` and total arrows
`Γ = Quiver.Total C`) act smoothly on a smooth map `p : X → C`
(`TauCeti.IsLieGroupoidAction I J K p`), and let `a : X → B` be a smooth map. The action is
**principal over** `a` (`TauCeti.IsPrincipalLieGroupoidAction J K IB p a`) when

* it is principal over `a` as an action of groupoids (`TauCeti.GroupoidAction.IsPrincipal p a`):
  `a` is invariant, and two points with the same image under `a` are related by exactly one
  arrow;
* `a` is a surjective submersion;
* the division map `(x, y) ↦ x⁻¹ y`, the arrow carrying `x` to `y`, is smooth on the pairs of
  points with the same image under `a`.

The pairs of points with the same image under a submersion `a` form the transverse fibre product
`X ×_B X` (`Manifold.IsSubmersion.fiberPairsChartedSpace`), a manifold of dimension
`2 dim X - dim B`.
The action domain `Γ ×_{s, p} X` is a manifold too
(`TauCeti.IsLieGroupoid.actionDomainChartedSpace`). A principal action identifies the two: the
**principal action map** `(g, x) ↦ (x, g · x)` is a diffeomorphism `Γ ×_{s, p} X ≃ X ×_B X`, with
inverse `(x, y) ↦ (x⁻¹ y, x)` (`TauCeti.IsPrincipalLieGroupoidAction.actionDiffeomorph`).
Conversely, for a surjective submersion `a`, the action is principal over `a` exactly when the
principal action map is a diffeomorphism
(`TauCeti.isPrincipalLieGroupoidAction_iff_exists_diffeomorph`). This is the form of principality in
which a Lie groupoid `Λ` acting on the right of a bibundle `P` along `b : P → Λ₀` makes it right
principal over `a : P → Γ₀`: the right action `x · k = k⁻¹ · x` corresponds to the left action, and
`(x, k) ↦ (x, x · k)` to `(k⁻¹, x) ↦ (x, k⁻¹ · x)`. The arrow carrying one smooth family of points
to another depends smoothly on the parameter
(`TauCeti.IsPrincipalLieGroupoidAction.contMDiff_div_comp`).

The basic example is the **unit bibundle** of a Lie groupoid, its arrow manifold `Γ`. The
groupoid acts smoothly on the targets of arrows by composing after them
(`TauCeti.IsLieGroupoid.isLieGroupoidAction_totalRight`) and on their sources by composing before
them with the inverse, `k · a = k⁻¹ ≫ a` (`TauCeti.IsLieGroupoid.isLieGroupoidAction_totalLeft`).
The two actions commute (`TauCeti.GroupoidAction.isBibundle_totalRight_totalLeft`), and each is
principal over the other anchor: the action on sources is principal over the target map, with
smooth division `(a, a') ↦ a ≫ a'⁻¹`
(`TauCeti.IsLieGroupoid.isPrincipalLieGroupoidAction_totalLeft`), and the action on targets is
principal over the source map, with smooth division `(a, a') ↦ a⁻¹ ≫ a'`
(`TauCeti.IsLieGroupoid.isPrincipalLieGroupoidAction_totalRight`). So the unit bibundle is
biprincipal, the identity Morita equivalence of `Γ`.

## Main definitions

* `TauCeti.IsPrincipalLieGroupoidAction J K IB p a`: the action of a Lie groupoid on `p` is
  principal over the surjective submersion `a`.
* `TauCeti.IsPrincipalLieGroupoidAction.actionDiffeomorph`: the principal action map
  `(g, x) ↦ (x, g · x)` as a diffeomorphism `Γ ×_{s, p} X ≃ X ×_B X`.

## Main results

* `TauCeti.isPrincipalLieGroupoidAction_iff_exists_diffeomorph`: over a surjective submersion,
  the action is principal exactly when the principal action map is a diffeomorphism.
* `TauCeti.IsPrincipalLieGroupoidAction.contMDiff_div_comp`: the arrow carrying one smooth family
  of points to another depends smoothly on the parameter.
* `TauCeti.IsPrincipalLieGroupoidAction.continuous_div_comp`: the same for continuous families.
* `TauCeti.IsPrincipalLieGroupoidAction.contMDiff_anchor`: the anchor of a smooth principal action
  is smooth.
* `TauCeti.IsPrincipalLieGroupoidAction.isOpenQuotientMap`: the base map of a smooth principal
  action is an open quotient map.
* `TauCeti.IsLieGroupoid.isPrincipalLieGroupoidAction_totalLeft`,
  `TauCeti.IsLieGroupoid.isPrincipalLieGroupoidAction_totalRight`: the unit bibundle is
  biprincipal.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Sections 5.7 (principal bundles over
  Lie groupoids) and 5.4 (Morita equivalence).
* C. Blohmann, *Stacky Lie groups*, Int. Math. Res. Not. IMRN 2008, Section 2 (bibundles and their
  principality).
-/

public section

noncomputable section

open CategoryTheory Function Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E H E' H' EX HX EB HB : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  (K : ModelWithCorners ℝ EX HX) [K.Boundaryless]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB) [IB.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-! ### Principal actions -/

/-- The action of a Lie groupoid `C` on `p : X → C` is **principal over** a smooth map
`a : X → B` when it is principal over `a` as an action of groupoids, `a` is a surjective
submersion, and the division map `(x, y) ↦ x⁻¹ y`, the arrow carrying `x` to `y`, is smooth on
the manifold `X ×_B X` of pairs with the same image under `a`. For a smooth action this makes the
principal action map `(g, x) ↦ (x, g · x)` a diffeomorphism
(`TauCeti.IsPrincipalLieGroupoidAction.actionDiffeomorph`). -/
structure IsPrincipalLieGroupoidAction (p : X → C) [GroupoidAction C p] (a : X → B) : Prop where
  /-- The action is principal over `a` as an action of groupoids. -/
  isPrincipal : GroupoidAction.IsPrincipal p a
  /-- The map `a` is surjective. -/
  surjective : Surjective a
  /-- The map `a` is a submersion. -/
  isSubmersion : Manifold.IsSubmersion K IB ∞ a
  /-- The division map is smooth on the pairs of points with the same image under `a`. -/
  contMDiff_div :
    letI := isSubmersion.fiberPairsChartedSpace (by simp)
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EX - finrank ℝ EB) → ℝ) J ∞
      fun z : {z : X × X // a z.1 = a z.2} ↦ isPrincipal.div z.property

namespace IsPrincipalLieGroupoidAction

variable {I J K IB} {p : X → C} [GroupoidAction C p] {a : X → B}
  (hP : IsPrincipalLieGroupoidAction J K IB p a)
include hP

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsGroupoid C] [TopologicalSpace C]
  [IsManifold J ∞ (Quiver.Total C)] in
/-- **Arrows between points depending smoothly on a parameter depend smoothly on it.** For a
principal action and two `C^n` families of points `x y` and `x' y` with the same image under `a`,
for `n ≤ ∞`, the arrow carrying `x y` to `x' y` is a `C^n` function of `y`. -/
theorem contMDiff_div_comp {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] {L : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
    {n : ℕ∞ω} (hn : n ≤ ∞) {x x' : Y → X} (hx : ContMDiff L K n x) (hx' : ContMDiff L K n x')
    (h : ∀ y, a (x y) = a (x' y)) :
    ContMDiff L J n fun y ↦ hP.isPrincipal.div (h y) := by
  let := hP.isSubmersion.fiberPairsChartedSpace (by simp)
  have := hP.isSubmersion.isManifold_fiberPairs (by simp)
  have hz : ContMDiff L 𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EX - finrank ℝ EB) → ℝ) n
      fun y ↦ (⟨(x y, x' y), h y⟩ : {z : X × X // a z.1 = a z.2}) :=
    (((hP.isSubmersion.isSmoothEmbedding_coe_fiberPairs (by simp)).of_le hn).contMDiff_iff_comp).2
      (hx.prodMk hx')
  exact (hP.contMDiff_div.of_le hn).comp hz

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsGroupoid C] [TopologicalSpace C]
  [IsManifold J ∞ (Quiver.Total C)] in
/-- **Arrows between points depending continuously on a parameter depend continuously on it.** For a
principal action and two continuous families of points `x y` and `x' y` with the same image under
`a`, the arrow carrying `x y` to `x' y` is a continuous function of `y`. -/
theorem continuous_div_comp {Y : Type*} [TopologicalSpace Y] {x x' : Y → X} (hx : Continuous x)
    (hx' : Continuous x') (h : ∀ y, a (x y) = a (x' y)) :
    Continuous fun y ↦ hP.isPrincipal.div (h y) :=
  let := hP.isSubmersion.fiberPairsChartedSpace (by simp)
  hP.contMDiff_div.continuous.comp
    (f := fun y ↦ (⟨(x y, x' y), h y⟩ : {z : X × X // a z.1 = a z.2}))
    ((hx.prodMk hx').subtype_mk _)

/-- **The anchor of a smooth principal action is smooth**: `p x` is the source of the arrow carrying
`x` to itself, which depends smoothly on `x`. -/
theorem contMDiff_anchor : ContMDiff K I ∞ p :=
  ((IsLieGroupoid.contMDiff_source I J C).comp
    (hP.contMDiff_div_comp le_rfl contMDiff_id contMDiff_id fun _ ↦ rfl)).congr
      fun _ ↦ (hP.isPrincipal.div_left _).symm

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsGroupoid C] [TopologicalSpace C]
  [IsManifold J ∞ (Quiver.Total C)] in
/-- **The base map of a smooth principal action is an open quotient map**, being a surjective
submersion from a boundaryless manifold. -/
theorem isOpenQuotientMap : IsOpenQuotientMap a :=
  ⟨hP.surjective, hP.isSubmersion.contMDiff.continuous, hP.isSubmersion.isOpenMap⟩

variable [IsLieGroupoidAction I J K p]

variable (I) in
/-- **The principal action map is a diffeomorphism.** For a smooth principal action of `C` on `p`
over `a`, the map `(g, x) ↦ (x, g · x)` from the action domain `Γ ×_{s, p} X` onto the pairs of
points with the same image under `a` is a diffeomorphism, with inverse `(x, y) ↦ (x⁻¹ y, x)`. -/
def actionDiffeomorph :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := p))
    letI := hP.isSubmersion.fiberPairsChartedSpace (by simp)
    {w : Quiver.Total C × X // w.1.left = p w.2} ≃ₘ^∞⟮
      𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ),
      𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EX - finrank ℝ EB) → ℝ)⟯
      {z : X × X // a z.1 = a z.2} :=
  letI := IsLieGroupoid.actionDomainChartedSpace I J
    (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := p))
  letI := hP.isSubmersion.fiberPairsChartedSpace (by simp)
  { toFun := fun w ↦ ⟨(w.val.2, GroupoidAction.act w.val.1 w.val.2 w.property),
      (hP.isPrincipal.apply_act _ _ _).symm⟩
    invFun := fun z ↦ ⟨(hP.isPrincipal.div z.property, z.val.1),
      hP.isPrincipal.div_left z.property⟩
    left_inv := fun w ↦ Subtype.ext (Prod.ext (hP.isPrincipal.div_act _ _ _) rfl)
    right_inv := fun z ↦ Subtype.ext (Prod.ext rfl (hP.isPrincipal.act_div z.property))
    contMDiff_toFun := by
      have hp := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
      have := IsLieGroupoid.isManifold_actionDomain I J hp
      have := hP.isSubmersion.isManifold_fiberPairs (by simp)
      refine ((hP.isSubmersion.isSmoothEmbedding_coe_fiberPairs (by simp)).contMDiff_iff_comp).2 ?_
      exact (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hp).contMDiff.snd.prodMk
        (IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := p))
    contMDiff_invFun := by
      have hp := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
      exact (IsLieGroupoid.contMDiff_actionDomain_iff I J hp le_rfl).2
        ⟨hP.contMDiff_div,
          (hP.isSubmersion.isSmoothEmbedding_coe_fiberPairs (by simp)).contMDiff.fst⟩ }

@[simp]
theorem actionDiffeomorph_apply (w : {w : Quiver.Total C × X // w.1.left = p w.2}) :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := p))
    letI := hP.isSubmersion.fiberPairsChartedSpace (by simp)
    hP.actionDiffeomorph I w =
      ⟨(w.val.2, GroupoidAction.act w.val.1 w.val.2 w.property),
        (hP.isPrincipal.apply_act _ _ _).symm⟩ :=
  (rfl)

@[simp]
theorem actionDiffeomorph_symm_apply (z : {z : X × X // a z.1 = a z.2}) :
    letI := IsLieGroupoid.actionDomainChartedSpace I J
      (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := p))
    letI := hP.isSubmersion.fiberPairsChartedSpace (by simp)
    (hP.actionDiffeomorph I).symm z =
      ⟨(hP.isPrincipal.div z.property, z.val.1), hP.isPrincipal.div_left z.property⟩ :=
  (rfl)

end IsPrincipalLieGroupoidAction

/-- **A principal action is one whose principal action map is a diffeomorphism.** Let `a` be a
surjective submersion and let `C` act smoothly on `p`. The action is principal over `a` exactly
when the principal action map `(g, x) ↦ (x, g · x)` is a diffeomorphism from the
action domain onto the pairs of points with the same image under `a`. -/
theorem isPrincipalLieGroupoidAction_iff_exists_diffeomorph {p : X → C} [GroupoidAction C p]
    [IsLieGroupoidAction I J K p] {a : X → B} (hsurj : Surjective a)
    (ha : Manifold.IsSubmersion K IB ∞ a) :
    IsPrincipalLieGroupoidAction J K IB p a ↔
      letI := IsLieGroupoid.actionDomainChartedSpace I J
        (IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := p))
      letI := ha.fiberPairsChartedSpace (by simp)
      ∃ Φ : {w : Quiver.Total C × X // w.1.left = p w.2} ≃ₘ^∞⟮
          𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ),
          𝓘(ℝ, Fin (finrank ℝ EX + finrank ℝ EX - finrank ℝ EB) → ℝ)⟯
          {z : X × X // a z.1 = a z.2},
        ∀ w, (Φ w).val = (w.val.2, GroupoidAction.act w.val.1 w.val.2 w.property) := by
  have hp := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  refine ⟨fun hP ↦ ⟨hP.actionDiffeomorph I, fun w ↦ rfl⟩, fun ⟨Φ, hΦ⟩ ↦ ?_⟩
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  let := ha.fiberPairsChartedSpace (by simp)
  -- The preimage `w = Φ⁻¹ z` of a pair `z = (x, y)` is an arrow at `x` carrying `x` to `y`.
  have hsymm (z : {z : X × X // a z.1 = a z.2}) :
      ∃ h : (Φ.symm z).val.1.left = p z.val.1,
        GroupoidAction.act (Φ.symm z).val.1 z.val.1 h = z.val.2 := by
    have hz := congrArg Subtype.val (Φ.apply_symm_apply z)
    rw [hΦ, Prod.ext_iff] at hz
    exact ⟨(Φ.symm z).property.trans (congrArg p hz.1),
      (GroupoidAction.act_congr rfl hz.1.symm _ _).trans hz.2⟩
  have hP : GroupoidAction.IsPrincipal p a := by
    -- `a` is invariant, since `Φ` lands in the pairs with the same image under `a`.
    refine ⟨fun g x h ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · have h' := (Φ ⟨(g, x), h⟩).property
      rw [hΦ] at h'
      exact h'.symm
    refine ⟨(Φ.symm ⟨(x, y), hxy⟩).val.1, hsymm ⟨(x, y), hxy⟩, ?_⟩
    rintro g ⟨hg, rfl⟩
    have hw : Φ ⟨(g, x), hg⟩ = ⟨(x, GroupoidAction.act g x hg), hxy⟩ :=
      Subtype.ext (hΦ ⟨(g, x), hg⟩)
    rw [← hw, Φ.symm_apply_apply]
  refine ⟨hP, hsurj, ha, ?_⟩
  -- The division map is the first component of `Φ⁻¹`, which is smooth.
  have hdiv : (fun z : {z : X × X // a z.1 = a z.2} ↦ hP.div z.property) =
      fun z ↦ (Φ.symm z).val.1 := by
    funext z
    exact ((hP.eq_div_iff z.property).2 (hsymm z)).symm
  rw [hdiv]
  exact (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hp).contMDiff.fst.comp
    Φ.symm.contMDiff

/-! ### The unit bibundle -/

namespace IsLieGroupoid

/-- **The action on the sources of arrows is principal over the target map.** The target map is
a surjective submersion, and the arrow carrying `a` to an arrow `a'` with the same target is
`a ≫ a'⁻¹`, a smooth function of `(a, a')`. -/
theorem isPrincipalLieGroupoidAction_totalLeft :
    IsPrincipalLieGroupoidAction J J I (Quiver.Total.left : Quiver.Total C → C)
      (Quiver.Total.right : Quiver.Total C → C) where
  isPrincipal := GroupoidAction.isPrincipal_totalLeft
  surjective x := ⟨⟨x, x, 𝟙 x⟩, rfl⟩
  isSubmersion := isSubmersion_target (I := I) (J := J) (C := C)
  contMDiff_div := by
    have hs := isSubmersion_target (I := I) (J := J) (C := C)
    let := hs.fiberPairsChartedSpace (by simp)
    have hemb := (hs.isSmoothEmbedding_coe_fiberPairs (by simp)).contMDiff
    have hinv : ContMDiff 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ E' - finrank ℝ E) → ℝ) J ∞
        fun z : {z : Quiver.Total C × Quiver.Total C // z.1.right = z.2.right} ↦
          (⟨z.val.2.right, z.val.2.left, inv z.val.2.hom⟩ : Quiver.Total C) :=
      (contMDiff_inverse (I := I) (J := J) (C := C)).comp hemb.snd
    simpa only [GroupoidAction.isPrincipal_totalLeft_div] using
      hemb.fst.totalComp I J C le_rfl hinv fun z ↦ z.property

/-- **The action on the targets of arrows is principal over the source map.** The source map is
a surjective submersion, and the arrow carrying `a` to an arrow `a'` with the same source is
`a⁻¹ ≫ a'`, a smooth function of `(a, a')`. -/
theorem isPrincipalLieGroupoidAction_totalRight :
    IsPrincipalLieGroupoidAction J J I (Quiver.Total.right : Quiver.Total C → C)
      (Quiver.Total.left : Quiver.Total C → C) where
  isPrincipal := GroupoidAction.isPrincipal_totalRight
  surjective x := ⟨⟨x, x, 𝟙 x⟩, rfl⟩
  isSubmersion := isSubmersion_source (I := I) (J := J) (C := C)
  contMDiff_div := by
    -- The division map is the second arrow of the inverse of the left-shear diffeomorphism.
    let := composablePairsChartedSpace I J C
    let := (isSubmersion_source (I := I) (J := J) (C := C)).fiberPairsChartedSpace (by simp)
    simpa only [Function.comp_def, shearLeftDiffeomorph_symm_apply,
      GroupoidAction.isPrincipal_totalRight_div] using
      (isSmoothEmbedding_coe_composablePairs I J C).contMDiff.snd.comp
        (shearLeftDiffeomorph I J C).symm.contMDiff

end IsLieGroupoid

end TauCeti
