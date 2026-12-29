/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff.GroupLieAlgebra
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic

/-!
# Conjugate connections on principal bundles of commutative groups

Let `H` be a commutative Lie group, let `P` and `Q` be smooth principal `H`-bundles over the same
base, and let `f : P → Q` be a smooth map of fibres inverting the group, `f (p · h) = f p · h⁻¹`.
So `Q` is the inverse bundle of `P`, and for `H = U(1)` its complex line is conjugate to that of
`P`. Inversion of `H` has differential `-1` at the identity
(`MonoidHom.groupLieAlgebraMap_invMonoidHom`), so a connection form `A` on `P` pushes forward along
`f` to the unique connection form `A'` on `Q` with

`f^* A' = -A`,

the **conjugate connection** of `A`. Conjugation reverses translations: the conjugate of
`A + π^* a`, for a one-form `a` on the base, is `A' - π^* a`. For circle bundles the conjugate
connection has the opposite curvature two-form
(`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature_eq_neg_of_mpullback_eq_neg`).

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_pushforwardForm_invMonoidHom`,
  `TauCeti.PrincipalBundle.IsConnectionForm.eq_pushforwardForm_invMonoidHom_iff`: the conjugate
  connection satisfies `f^* A' = -A`, and is the only connection form which does.
* `TauCeti.PrincipalBundle.IsConnectionForm.pushforwardForm_invMonoidHom_add_mpullback_proj`:
  conjugation reverses translations.
* `TauCeti.PrincipalBundle.IsConnectionForm.bijOn_pushforwardForm_invMonoidHom`: conjugation is a
  bijection from the connection forms on `P` to those on `Q`.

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

/-- **The conjugate connection** `A'` of a connection form `A`, its pushforward along a map
`f : P → Q` inverting the group, satisfies `f^* A' = -A`. -/
theorem mpullback_pushforwardForm_invMonoidHom (hA : IsConnectionForm A)
    (hfφ : ∀ b (p : P b) (h : H), f b (op h • p) = op h⁻¹ • f b p) :
    SmoothForm.mpullback _ hf (pushforwardForm IH IH f hf invMonoidHom A) = -A :=
  (hA.mpullback_pushforwardForm (contMDiff_inv IH ∞) hfφ).trans
    (SmoothForm.mapCoeff_groupLieAlgebraMap_invMonoidHom A)

/-- **Uniqueness of the conjugate connection**: a connection form `A'` on `Q` is the conjugate of
`A` exactly when `f^* A' = -A`. -/
theorem eq_pushforwardForm_invMonoidHom_iff (hA : IsConnectionForm A)
    (hfφ : ∀ b (p : P b) (h : H), f b (op h • p) = op h⁻¹ • f b p)
    {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1} (hA' : IsConnectionForm A') :
    A' = pushforwardForm IH IH f hf invMonoidHom A ↔ SmoothForm.mpullback _ hf A' = -A := by
  refine ⟨fun h ↦ h ▸ hA.mpullback_pushforwardForm_invMonoidHom hfφ, fun h ↦ ?_⟩
  exact hA.eq_pushforwardForm (contMDiff_inv IH ∞) hfφ hA'
    (h.trans (SmoothForm.mapCoeff_groupLieAlgebraMap_invMonoidHom A).symm)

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
    SmoothForm.mapCoeff_groupLieAlgebraMap_invMonoidHom, map_neg, ← sub_eq_add_neg]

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

end TauCeti.PrincipalBundle.IsConnectionForm
