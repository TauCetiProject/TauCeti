/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Naturality

/-!
# Conjugate connections on principal bundles of commutative groups

Let `H` be a commutative Lie group, let `P` and `Q` be smooth principal `H`-bundles over the same
base, and let `f : P → Q` be a smooth map of fibres inverting the group, `f (p · h) = f p · h⁻¹`.
So `Q` is the inverse bundle of `P`, and for `H = U(1)` its complex line is conjugate to that of
`P`. Inversion of `H` has differential `-1` at the identity
(`MonoidHom.groupLieAlgebraMap_invMonoidHom`), so a connection form `A` on `P` pushes forward along
`f` to the unique connection form `A'` on `Q` with

`f^* A' = -A`,

the **conjugate connection** of `A`. For circle bundles its curvature two-form is the negative of
that of `A`, and conjugation reverses translations: the conjugate of `A + π^* a`, for a one-form `a`
on the base, is `A' - π^* a`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_pushforwardForm_invMonoidHom`,
  `TauCeti.PrincipalBundle.IsConnectionForm.eq_pushforwardForm_invMonoidHom_iff`: the conjugate
  connection satisfies `f^* A' = -A`, and is the only connection form which does.
* `TauCeti.PrincipalBundle.IsConnectionForm.pushforwardForm_invMonoidHom_add_mpullback_proj`:
  conjugation reverses translations.
* `TauCeti.PrincipalBundle.IsConnectionForm.bijOn_pushforwardForm_invMonoidHom`: conjugation is a
  bijection from the connection forms on `P` to those on `Q`.
* `TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature_eq_neg_of_mpullback_eq_neg`: the
  conjugate connection has the opposite curvature.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6, Proposition 6.1.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberwiseMap proj)

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {B H : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

section Commutative

variable [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [CommGroup H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
  {P Q : B → Type*} [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)] [PrincipalBundle H P]
  [ContMDiffFiberBundle ∞ H P IB IH]
  [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [ContMDiffFiberBundle ∞ H Q IB IH]
  {A : SmoothForm (IB.prod IH) (ManifoldTotalSpace H P) EH 1}
  {f : ∀ b, P b → Q b}
  {hf : ContMDiff (IB.prod IH) (IB.prod IH) ∞ (fiberwiseMap (F := H) (F' := H) f)}

/-- Applying the differential of inversion to the coefficients of a form negates it. -/
private theorem mapCoeff_groupLieAlgebraMap_invMonoidHom {M EM HM : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold IM 1 M] (α : SmoothForm IM M EH 1) :
    SmoothForm.mapCoeff (F := EH) (G := EH) ((invMonoidHom : H →* H).groupLieAlgebraMap IH IH) α =
      -α := by
  have : LieGroup IH 1 H := .of_le (n := ∞) (by simp)
  rw [MonoidHom.groupLieAlgebraMap_invMonoidHom]
  exact (LinearMap.congr_fun (SmoothForm.mapCoeff_neg_left (ContinuousLinearMap.id ℝ EH)) α).trans
    (congrArg Neg.neg (LinearMap.congr_fun SmoothForm.mapCoeff_id α))

/-- **The conjugate connection** `A'` of a connection form `A`, its pushforward along a map
`f : P → Q` inverting the group, satisfies `f^* A' = -A`. -/
theorem mpullback_pushforwardForm_invMonoidHom (hA : IsConnectionForm A)
    (hfφ : ∀ b (p : P b) (h : H), f b (op h • p) = op h⁻¹ • f b p) :
    SmoothForm.mpullback _ hf (pushforwardForm IH IH f hf invMonoidHom A) = -A :=
  (hA.mpullback_pushforwardForm (contMDiff_inv IH ∞) hfφ).trans
    (mapCoeff_groupLieAlgebraMap_invMonoidHom A)

/-- **Uniqueness of the conjugate connection**: a connection form `A'` on `Q` is the conjugate of
`A` exactly when `f^* A' = -A`. -/
theorem eq_pushforwardForm_invMonoidHom_iff (hA : IsConnectionForm A)
    (hfφ : ∀ b (p : P b) (h : H), f b (op h • p) = op h⁻¹ • f b p)
    {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1} (hA' : IsConnectionForm A') :
    A' = pushforwardForm IH IH f hf invMonoidHom A ↔ SmoothForm.mpullback _ hf A' = -A := by
  refine ⟨fun h ↦ h ▸ hA.mpullback_pushforwardForm_invMonoidHom hfφ, fun h ↦ ?_⟩
  exact hA.eq_pushforwardForm (contMDiff_inv IH ∞) hfφ hA'
    (h.trans (mapCoeff_groupLieAlgebraMap_invMonoidHom A).symm)

/-- **Conjugation reverses translations**: if `A'` is the conjugate of the connection form `A`, then
the conjugate of `A + π^* a`, for a one-form `a` on the base, is `A' - π^* a`. -/
theorem pushforwardForm_invMonoidHom_add_mpullback_proj (hA : IsConnectionForm A)
    (hfφ : ∀ b (p : P b) (h : H), f b (op h • p) = op h⁻¹ • f b p)
    (a : SmoothForm IB B EH 1) :
    pushforwardForm IH IH f hf invMonoidHom
        (A + SmoothForm.mpullback (proj H P) (ManifoldTotalSpace.contMDiff_proj ∞ H P IB IH) a) =
      pushforwardForm IH IH f hf invMonoidHom A -
        SmoothForm.mpullback (proj H Q) (ManifoldTotalSpace.contMDiff_proj ∞ H Q IB IH) a := by
  rw [hA.pushforwardForm_add_mpullback_proj (contMDiff_inv IH ∞) hfφ,
    mapCoeff_groupLieAlgebraMap_invMonoidHom, map_neg, ← sub_eq_add_neg]

/-- **Conjugation of connections is a bijection**: over a boundaryless base and for a boundaryless
commutative group, `A ↦ A'` is a bijection from the connection forms on `P` to those on `Q`. -/
theorem bijOn_pushforwardForm_invMonoidHom [IB.Boundaryless] [IH.Boundaryless]
    (hfφ : ∀ b (p : P b) (h : H), f b (op h • p) = op h⁻¹ • f b p) :
    Set.BijOn (pushforwardForm IH IH f hf invMonoidHom)
      {A : SmoothForm (IB.prod IH) (ManifoldTotalSpace H P) EH 1 | IsConnectionForm A}
      {A' | IsConnectionForm A'} := by
  have hconj {A} (hA : IsConnectionForm A) :=
    hA.pushforwardForm (hf := hf) (φ := invMonoidHom) (contMDiff_inv IH ∞) hfφ
  refine ⟨fun A hA ↦ hconj hA, fun A hA A₁ hA₁ h ↦ ?_, fun A' hA' ↦ ?_⟩
  · -- The conjugate of `A` pulls back to `-A`.
    rw [← neg_inj, ← hA.mpullback_pushforwardForm_invMonoidHom (hf := hf) hfφ, h,
      hA₁.mpullback_pushforwardForm_invMonoidHom hfφ]
  · -- For a connection form `A₀`, write `A' = A₀' + π^* a`. Then `A'` is the conjugate of
    -- `A₀ - π^* a`.
    obtain ⟨A₀, hA₀⟩ := exists_isConnectionForm (IB := IB) (IG := IH) (G := H) (P := P)
    obtain ⟨a, ha, -⟩ := (hconj hA₀).existsUnique_eq_add_mpullback_proj hA'
    refine ⟨_, hA₀.add_mpullback_proj (-a), ?_⟩
    rw [hA₀.pushforwardForm_invMonoidHom_add_mpullback_proj hfφ, map_neg, sub_neg_eq_add, ha]

end Commutative

section Circle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [IB.Boundaryless]
  {P Q : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]
  [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)]
  {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}
  {A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}

/-- **The conjugate connection has the opposite curvature.** Let `A` and `A'` be connection forms
on principal circle bundles `P` and `Q` over the same base with `f^* A' = -A` for a smooth map of
fibres `f : P → Q`. Then the curvature two-forms satisfy `F_{A'} = -F_A`. -/
theorem circleCurvature_eq_neg_of_mpullback_eq_neg (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') {f : ∀ b, P b → Q b}
    (hf : ContMDiff (IB.prod (𝓡 1)) (IB.prod (𝓡 1)) ∞
      (fiberwiseMap (F := Circle) (F' := Circle) f))
    (h : SmoothForm.mpullback _ hf A' = -A) :
    hA'.circleCurvature = -hA.circleCurvature := by
  -- The weight `w` reading `u(1)` as `ℝ` and its negative are invariant, the circle being
  -- commutative.
  set w := (ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1)
  have hw := (ContinuousMonoidHom.id Circle).groupLieAlgebraWeight_adjointContinuousLinearMap
    (IG := 𝓡 1)
  have hw' (g : Circle) (X : EuclideanSpace ℝ (Fin 1)) :
      (-w) (Lie.adjointContinuousLinearMap (I := 𝓡 1) g X) = (-w) X :=
    congrArg Neg.neg (hw g X)
  -- `f^* (w ∘ A') = -w ∘ A`, so by naturality `F_{A'}` is the central curvature of `A` for `-w`.
  have hnat := mpullback_curvaturePairing_of_mapCoeff_eq (L := -w) (L' := w)
    (hβ := GroupLieAlgebra.bracketCLM_apply (𝓡 1) Circle)
    (hβ' := GroupLieAlgebra.bracketCLM_apply (𝓡 1) Circle) (hL := hw') (hL' := hw) hA hA' hf
    contMDiff_id (ManifoldTotalSpace.proj_fiberwiseMap f) (by
      rw [SmoothForm.mpullback_mapCoeff, h, map_neg, SmoothForm.mapCoeff_neg_left,
        LinearMap.neg_apply])
  rw [SmoothForm.mpullback_id, LinearMap.id_apply] at hnat
  rw [circleCurvature_def, hnat, eq_comm, eq_curvaturePairing_iff, map_neg,
    mpullback_proj_circleCurvature, SmoothForm.mapCoeff_neg_left, LinearMap.neg_apply]

end Circle

end TauCeti.PrincipalBundle.IsConnectionForm
