/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Convex
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Distance
public import TauCeti.Topology.Sets.Opens.Prod

/-!
# Intrinsic distance in product strips

For a product metric on `M × ℝ`, a strip `M × (a, b)` with the restricted
metric has the same intrinsic distance as the corresponding points in the
whole product. The line factor of the product distance formula is unchanged
because the interval is convex.

See [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
and [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff ENNReal Manifold TauCeti

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

local notation "R" => 𝓘(ℝ, ℝ)
local notation "P" => I.prod R
local notation "intervalOpens" => fun a b : ℝ ↦ Opens.mk (Ioo a b) isOpen_Ioo

/-- The product with an open interval, as a manifold, is the strip in the ambient product. -/
private def prodIooDiffeomorph (a b : ℝ) :
    (M × intervalOpens a b) ≃ₘ^∞⟮P, P⟯ prodIooOpens M a b where
  toEquiv :=
    { toFun := fun p ↦ ⟨(p.1, p.2.val), (mem_prodIooOpens).mpr p.2.property⟩
      invFun := fun p ↦ (p.val.1, ⟨p.val.2, (mem_prodIooOpens).mp p.property⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  contMDiff_toFun :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
      (contMDiff_id.prodMap contMDiff_subtypeVal)
  contMDiff_invFun :=
    (contMDiff_fst.comp contMDiff_subtypeVal).prodMk
      ((TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_snd.comp contMDiff_subtypeVal))

/-- The product with the restricted interval metric is isometric to the strip with the
restriction of the product metric. -/
private def prodIooIsometry (a b : ℝ) :
    RiemannianIsometry P P (M × intervalOpens a b) (prodIooOpens M a b) where
  toDiffeomorph := prodIooDiffeomorph a b
  inner_mfderiv' p v w := by
    let e := prodIooDiffeomorph (I := I) (M := M) a b
    have he : (Subtype.val : prodIooOpens M a b → M × ℝ) ∘ e =
        Prod.map id (Subtype.val : intervalOpens a b → ℝ) := rfl
    have hd (u : TangentSpace P p) : mfderiv P P e p u = u := by
      rw [← mfderiv_subtype_val_comp_apply (I := P) (J := P) (f := e), he]
      have h := mfderiv_prodMap_apply (p := p) (I := I) (I' := I) (J := R) (J' := R)
        mdifferentiableAt_id ((contMDiff_subtypeVal (I := R)).mdifferentiableAt one_ne_zero)
        (tangentSpaceProdEquiv (I := I) (J := R) p u)
      rw [ContinuousLinearEquiv.symm_apply_apply, mfderiv_id, ContinuousLinearMap.id_apply,
        mfderiv_subtype_val_apply, tangentSpaceProdEquiv_symm_apply, tangentSpaceProdEquiv_apply]
        at h
      exact h
    have hp : (prodIooDiffeomorph (I := I) a b p : M × ℝ) = (p.1, p.2.val) := rfl
    rw [inner_tangentSpace_open (prodIooOpens M a b), tangentSpaceOpenEquiv_apply,
      tangentSpaceOpenEquiv_apply, hd, hd, riemannianBundleProd_g, hp]
    refine (RiemannianMetric.prodTangentSpace_inner (I := I) (J := R)
      RiemannianBundle.g RiemannianBundle.g (p.1, p.2.val) (v : E × ℝ) (w : E × ℝ)).trans ?_
    rw [tangentSpaceProdEquiv_apply (I := I) (J := R) (p.1, p.2.val) (v : E × ℝ),
      tangentSpaceProdEquiv_apply (I := I) (J := R) (p.1, p.2.val) (w : E × ℝ)]
    rw [inner_tangentSpace_prod]
    simp only [tangentSpaceProdEquiv_apply, inner_tangentSpace_open (intervalOpens a b),
      tangentSpaceOpenEquiv_apply]
    rfl

/-- The square of the intrinsic distance on a product strip is the sum of the squares of the
distance on the first factor and the difference of the interval coordinates. -/
theorem riemannianEDist_prodIoo_sq [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {a b : ℝ} (x y : prodIooOpens M a b) :
    riemannianEDist P x y ^ 2 =
      riemannianEDist I x.val.1 y.val.1 ^ 2 + ‖x.val.2 - y.val.2‖ₑ ^ 2 := by
  let e := prodIooIsometry (I := I) (M := M) a b
  let : IsContinuousRiemannianBundle ℝ (TangentSpace R : ℝ → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := R) (n := ω) (F := ℝ) (V := TangentSpace R)
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.riemannianEDist_eq,
    riemannianEDist_prod_sq,
    Opens.riemannianEDist_eq_enorm_sub_of_convex _ (convex_Ioo a b)]
  rfl

end TauCeti.Manifold
