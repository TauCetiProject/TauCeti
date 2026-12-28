/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Action
public import TauCeti.Geometry.Manifold.Groupoid.LieAlgebroid.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# The action of the Lie algebroid of a Lie groupoid

Let a Lie groupoid `Γ ⇉ M` act smoothly on `p : X → M` (`TauCeti.IsLieGroupoidAction I J K p`). The
differential at the unit of the orbit map `g ↦ g · x` on the source fibre `s⁻¹(p x)` is the
infinitesimal action `TauCeti.IsLieGroupoidAction.infinitesimalAction`. Its domain is the tangent
space of the source fibre at the unit, which is the fibre `A_{p x} = ker ds` of the Lie algebroid
(`TauCeti.IsLieGroupoid.lieAlgebroidFiberEquiv`). Read there, it is a linear map
`A_{p x} → T_x X` (`TauCeti.IsLieGroupoidAction.lieAlgebroidAction`), written `a ↦ a_X(x)`. The
differential of `p` carries it to the anchor `ρ` of the Lie algebroid: `dp(a_X(x)) = ρ(a)`.

This file shows that the infinitesimal action is smooth. For `n ≤ ∞`, let `y ↦ b y` be a `C^n`
family of points of `X` and let `y ↦ (p (b y), a y)` be a `C^n` family of vectors of the Lie
algebroid over their images. Then `y ↦ (a y)_X(b y)` is a `C^n` family of tangent vectors of `X`
(`ContMDiffAt.lieAlgebroidAction`). In particular a smooth section `a` of the Lie algebroid induces
a smooth vector field `x ↦ a_X(x)` on `X`. For the action of `Γ` on its arrows by composition these
are the right-invariant vector fields.

The proof differentiates the action map on the action domain `Γ ×_{s, p} X`, a submanifold of
`Γ × X`. The vector `(a, 0)` at `(1_{p x}, x)` is tangent to the action domain and the differential
of the action sends it to `a_X(x)`.

## Main definitions

* `TauCeti.IsLieGroupoidAction.lieAlgebroidAction`: the infinitesimal action `A_{p x} → T_x X`.

## Main results

* `TauCeti.IsLieGroupoidAction.mk_lieAlgebroidAction`: `a_X(x)` is the image of `a` under the
  tangent map of the orbit map.
* `TauCeti.IsLieGroupoidAction.mfderiv_lieAlgebroidAction`: `dp(a_X(x)) = ρ(a)`.
* `ContMDiffAt.lieAlgebroidAction`, `ContMDiff.lieAlgebroidAction`: the infinitesimal action is
  smooth.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Sections 1.6 and 4.1.
-/

public section

noncomputable section

open Bundle CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E H E' H' EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  (K : ModelWithCorners ℝ EX HX)
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] (p : X → C) [GroupoidAction C p]

namespace IsLieGroupoidAction

/-- The **infinitesimal action** at `x` of the Lie algebroid of a Lie groupoid acting on
`p : X → C`: the linear map `A_{p x} → T_x X` that sends `a`, a source-vertical vector at the unit
`1_{p x}`, to the image of `a` under the differential of the orbit map `g ↦ g · x`. -/
def lieAlgebroidAction (x : X) :
    IsLieGroupoid.lieAlgebroidFiber I J (p x) →L[ℝ] TangentSpace K x :=
  letI := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
  (infinitesimalAction I J K p x).comp
    (IsLieGroupoid.lieAlgebroidFiberEquiv I J (p x)).symm.toContinuousLinearMap

variable {p}

/-- The infinitesimal action of `v`, tangent to the source fibre at the unit, computed on the
Lie algebroid. -/
@[simp]
theorem lieAlgebroidAction_lieAlgebroidFiberEquiv (x : X)
    (v : letI := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
      TangentSpace 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        (⟨⟨p x, p x, 𝟙 (p x)⟩, rfl⟩ : {g : Quiver.Total C // g.left = p x})) :
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
    lieAlgebroidAction I J K p x (IsLieGroupoid.lieAlgebroidFiberEquiv I J (p x) v) =
      infinitesimalAction I J K p x v := by
  let := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
  simp only [lieAlgebroidAction, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The infinitesimal action, as an equality in the tangent bundle: `a_X(x)` is the image, under the
tangent map of the orbit map `g ↦ g · x`, of the tangent vector of the source fibre at the unit
corresponding to `a`. -/
theorem mk_lieAlgebroidAction (x : X) (a : IsLieGroupoid.lieAlgebroidFiber I J (p x)) :
    letI := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
    (⟨x, lieAlgebroidAction I J K p x a⟩ : TangentBundle K X) =
      tangentMap 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) K
        (fun g : {g : Quiver.Total C // g.left = p x} ↦ GroupoidAction.act g.val x g.property)
        ⟨⟨⟨p x, p x, 𝟙 (p x)⟩, rfl⟩, (IsLieGroupoid.lieAlgebroidFiberEquiv I J (p x)).symm a⟩ := by
  let := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
  obtain ⟨v, rfl⟩ := (IsLieGroupoid.lieAlgebroidFiberEquiv I J (p x)).surjective a
  rw [lieAlgebroidAction_lieAlgebroidFiberEquiv, infinitesimalAction_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  exact (apply_eq_of_tangentSpaceCast (fun y (w : TangentSpace K y) ↦ (⟨y, w⟩ : TangentBundle K X))
    (GroupoidAction.act_unit x) rfl).symm

variable [FiniteDimensional ℝ EX] [K.Boundaryless] [IsManifold K ∞ X] [IsLieGroupoidAction I J K p]

/-- **The infinitesimal action covers the anchor**: the map `p : X → C` carries the infinitesimal
action of `a` at `x` to `ρ(a)`. -/
@[simp]
theorem mfderiv_lieAlgebroidAction (x : X) (a : IsLieGroupoid.lieAlgebroidFiber I J (p x)) :
    mfderiv K I p x (lieAlgebroidAction I J K p x a) =
      IsLieGroupoid.lieAlgebroidAnchor I J C (p x) a := by
  let := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
  obtain ⟨v, rfl⟩ := (IsLieGroupoid.lieAlgebroidFiberEquiv I J (p x)).surjective a
  rw [lieAlgebroidAction_lieAlgebroidFiberEquiv, mfderiv_infinitesimalAction,
    IsLieGroupoid.lieAlgebroidAnchor_apply, IsLieGroupoid.coe_lieAlgebroidFiberEquiv_apply]
  exact DFunLike.congr_fun (mfderiv_comp _
    ((IsLieGroupoid.contMDiff_target I J C).mdifferentiable (by simp) _)
    ((IsLieGroupoid.isSmoothEmbedding_coe_sourceFiber I J (p x)).contMDiff.mdifferentiable
      (by simp) _)) v

end IsLieGroupoidAction

variable {p} [FiniteDimensional ℝ EX] [K.Boundaryless] [IsManifold K ∞ X]
  [IsLieGroupoidAction I J K p]
  {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {L : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {n : ℕ∞ω}

/-- **The infinitesimal action is smooth.** Let a Lie groupoid act smoothly on `p : X → C`. If the
family of points `y ↦ b y` of `X` and the family `y ↦ (p (b y), a y)` of vectors of the Lie
algebroid are both `C^n` at the parameter `y₀`, for some `n ≤ ∞`, then so is the family of tangent
vectors `y ↦ (a y)_X(b y)`. -/
theorem _root_.ContMDiffAt.lieAlgebroidAction (hn : n ≤ ∞) {b : N → X}
    {a : ∀ y, IsLieGroupoid.lieAlgebroidFiber I J (p (b y))} {y₀ : N}
    (hb : ContMDiffAt L K n b y₀)
    (ha : ContMDiffAt L (I.prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) n
      (fun y ↦ (⟨p (b y), a y⟩ : TotalSpace (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        fun x : C ↦ IsLieGroupoid.lieAlgebroidFiber I J x)) y₀) :
    ContMDiffAt L K.tangent n
      (fun y ↦ (⟨b y, IsLieGroupoidAction.lieAlgebroidAction I J K p (b y) (a y)⟩ :
        TangentBundle K X)) y₀ := by
  have hn1 : n + 1 ≤ ∞ := (add_le_add_left hn 1).trans (by simp)
  have : IsManifold J 1 (Quiver.Total C) := .of_le (n := ∞) (by simp)
  have : IsManifold K 1 X := .of_le (n := ∞) (by simp)
  have hp := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  have := IsLieGroupoid.isManifold_actionDomain I J hp
  let KD := 𝓘(ℝ, Fin (finrank ℝ E' + finrank ℝ EX - finrank ℝ E) → ℝ)
  have : IsManifold KD 1 {q : Quiver.Total C × X // q.1.left = p q.2} := .of_le (n := ∞) (by simp)
  let (x : X) := IsLieGroupoid.sourceFiberChartedSpace I J (p x)
  have hemb := IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I J hp
  -- The unit section `x ↦ (1_{p x}, x)` of the action domain, composed with `b`.
  let e (x : X) : {q : Quiver.Total C × X // q.1.left = p q.2} := ⟨(⟨p x, p x, 𝟙 (p x)⟩, x), rfl⟩
  have he : ContMDiff K KD ∞ e := (IsLieGroupoid.contMDiff_actionDomain_iff I J hp le_rfl).2
    ⟨(IsLieGroupoid.contMDiff_unit (I := I) (J := J) (C := C)).comp hp, contMDiff_id⟩
  -- The tangent vector `ξ = (a, 0)` of the action domain along `e ∘ b`.
  let o (y : N) : {g : Quiver.Total C // g.left = p (b y)} := ⟨⟨p (b y), p (b y), 𝟙 (p (b y))⟩, rfl⟩
  let v (y : N) := (IsLieGroupoid.lieAlgebroidFiberEquiv I J (p (b y))).symm (a y)
  let ξ (y : N) : TangentSpace KD (e (b y)) := mfderiv _ KD
    (fun g : {g : Quiver.Total C // g.left = p (b y)} ↦
      (⟨(g.val, b y), g.property⟩ : {q : Quiver.Total C × X // q.1.left = p q.2}))
    (o y) (v y)
  -- In `Γ × X` this vector depends smoothly on the parameter.
  have hξ : ContMDiffAt L (J.prod K).tangent n
      (fun y ↦ (⟨(e (b y)).val, mfderiv KD (J.prod K) Subtype.val (e (b y)) (ξ y)⟩ :
        TangentBundle (J.prod K) (Quiver.Total C × X))) y₀ := by
    have hzero : ContMDiffAt L K.tangent n (fun y ↦ (⟨b y, 0⟩ : TangentBundle K X)) y₀ :=
      ((contMDiff_zeroSection ℝ (TangentSpace K : X → Type _)).of_le hn).contMDiffAt.comp y₀ hb
    refine ((contMDiff_equivTangentBundleProd_symm (I := J) (I' := K) (M := Quiver.Total C)
      (M' := X)).contMDiffAt.comp y₀ (((IsLieGroupoid.contMDiffAt_lieAlgebroidFiber_iff I J hn).1
        ha).prodMk hzero)).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    refine congrArg (TotalSpace.mk (F := E' × EX) (E := TangentSpace (J.prod K)) (e (b y)).val)
      ((IsLieGroupoid.mfderiv_coe_mfderiv_actionDomain_slice I J hp (b y) _ (v y)).trans ?_)
    exact congrArg (·, 0) (IsLieGroupoid.mfderiv_coe_lieAlgebroidFiberEquiv_symm I J _ (a y))
  -- So it is smooth in the action domain, and the action map sends it to `a_X`.
  have hact := IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := p)
  have hlift := (hemb.contMDiff.contMDiffAt).sectionAlong_of_mfderiv
    ((he.of_le hn).contMDiffAt.comp y₀ hb) hn1
    (isDiffImmersionAt_iff.mp (hemb.isImmersion.isDiffImmersionAt (by simp) (e (b y₀)))) hξ
  refine (hact.contMDiffAt.mfderiv_apply_sectionAlong hlift hn1).congr_of_eventuallyEq
    (.of_forall fun y ↦ ?_)
  exact (IsLieGroupoidAction.mk_lieAlgebroidAction I J K (b y) (a y)).trans
    (congrArg (TotalSpace.mk _) (DFunLike.congr_fun (mfderiv_comp (o y)
      (hact.mdifferentiable (by simp) (e (b y)))
      ((IsLieGroupoid.contMDiff_actionDomain_slice I J hp (b y)).mdifferentiable (by simp) (o y)))
        (v y)))

/-- **The infinitesimal action is smooth.** Let a Lie groupoid act smoothly on `p : X → C`. If, for
some `n ≤ ∞`, both the family of points `y ↦ b y` of `X` and the family `y ↦ (p (b y), a y)` of
vectors of the Lie algebroid are `C^n` on the whole parameter manifold, then the family of tangent
vectors `y ↦ (a y)_X(b y)` is `C^n` on the whole parameter manifold. -/
theorem _root_.ContMDiff.lieAlgebroidAction (hn : n ≤ ∞) {b : N → X}
    {a : ∀ y, IsLieGroupoid.lieAlgebroidFiber I J (p (b y))} (hb : ContMDiff L K n b)
    (ha : ContMDiff L (I.prod 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) n
      (fun y ↦ (⟨p (b y), a y⟩ : TotalSpace (Fin (finrank ℝ E' - finrank ℝ E) → ℝ)
        fun x : C ↦ IsLieGroupoid.lieAlgebroidFiber I J x))) :
    ContMDiff L K.tangent n
      (fun y ↦ (⟨b y, IsLieGroupoidAction.lieAlgebroidAction I J K p (b y) (a y)⟩ :
        TangentBundle K X)) :=
  fun y ↦ (hb y).lieAlgebroidAction I J K hn (ha y)

end TauCeti
