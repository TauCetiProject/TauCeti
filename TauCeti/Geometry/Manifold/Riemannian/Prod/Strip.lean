/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Convex
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Distance
public import TauCeti.Geometry.Manifold.Diffeomorph.Interval

/-!
# Intrinsic distance in product strips

`TauCeti.RiemannianIsometry.prodOpens` identifies the product with an open second factor
and the corresponding open subset of the product with its restricted metric.
`TauCeti.Manifold.riemannianEDist_prodOpens_sq` computes the squared intrinsic distance
when the second factor is a convex open subset of a real inner product space.
`TauCeti.RiemannianIsometry.prodIooOpens` specializes the isometry to an open interval.
`TauCeti.Manifold.riemannianEDist_prodIooOpens_sq` expresses the squared intrinsic distance
in the strip as the sum of the squared distance in `M` and the squared interval displacement.

See [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
and [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff ENNReal Manifold TauCeti

noncomputable section

namespace TauCeti

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section Opens

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]

private theorem inner_tangentSpace_prod_opens {V : Opens N} (p : M × V)
    (v w : TangentSpace (I.prod J) p) :
    inner ℝ (E := TangentSpace (I.prod J) ((p.1, p.2.val) : M × N)) v w =
      inner ℝ (E := TangentSpace (I.prod J) p) v w := by
  have h (s t : TangentSpace J p.2) :
      inner ℝ (E := TangentSpace J p.2.val) s t = inner ℝ s t := by
    rw [inner_tangentSpace_open (I := J) V p.2 s t,
      tangentSpaceOpenEquiv_apply (I := J) p.2 s, tangentSpaceOpenEquiv_apply (I := J) p.2 t]
    exact Bundle.RiemannianMetric.inner_riemannianBundle (E := fun x : N ↦ TangentSpace J x)
      p.2.val s t
  rw [inner_tangentSpace_prod (I := I) (J := J) (p.1, p.2.val) v w,
    inner_tangentSpace_prod (I := I) (J := J) p v w,
    tangentSpaceProdEquiv_apply (I := I) (J := J) (p.1, p.2.val) v,
    tangentSpaceProdEquiv_apply (I := I) (J := J) (p.1, p.2.val) w,
    tangentSpaceProdEquiv_apply (I := I) (J := J) p v,
    tangentSpaceProdEquiv_apply (I := I) (J := J) p w]
  exact congrArg (inner ℝ (E := TangentSpace I p.1) v.1 w.1 + ·) (h v.2 w.2)

/-- The product with the restricted second metric is isometric to the corresponding open
subset of the ambient product with the restricted product metric. -/
def RiemannianIsometry.prodOpens (V : Opens N) :
    RiemannianIsometry (I.prod J) (I.prod J) (M × V) (⊤ ×ˢ V : Opens (M × N)) where
  toDiffeomorph := Diffeomorph.prodOpens V
  inner_mfderiv' p v w := by
    rw [inner_tangentSpace_open (⊤ ×ˢ V : Opens (M × N))]
    simp only [tangentSpaceOpenEquiv_apply]
    rw [Diffeomorph.mfderiv_prodOpens_apply, Diffeomorph.mfderiv_prodOpens_apply,
      Diffeomorph.prodOpens_apply_coe]
    exact inner_tangentSpace_prod_opens (I := I) (J := J) p v w

/-- The open product isometry has the canonical open product diffeomorphism as its underlying
map. -/
@[simp]
theorem RiemannianIsometry.toDiffeomorph_prodOpens (V : Opens N) :
    (RiemannianIsometry.prodOpens (I := I) (J := J) (M := M) V).toDiffeomorph =
      Diffeomorph.prodOpens (I := I) (J := J) (n := ∞) V := (rfl)

-- Simplifying the diffeomorphism projection can leave either isometry coercion.
/-- The differential of the open product isometry is the identity on the common model space. -/
@[simp↓]
theorem RiemannianIsometry.mfderiv_prodOpens_apply (V : Opens N) (p : M × V)
    (v : TangentSpace (I.prod J) p) :
    mfderiv (I.prod J) (I.prod J) (RiemannianIsometry.prodOpens (I := I) (J := J) V) p v = v := by
  rw [← RiemannianIsometry.coe_toDiffeomorph, RiemannianIsometry.toDiffeomorph_prodOpens]
  exact Diffeomorph.mfderiv_prodOpens_apply (I := I) (J := J) (n := ∞) V p v

/-- The differential of the open product isometry's underlying diffeomorphism is the identity
on the common model space. -/
@[simp↓]
theorem RiemannianIsometry.mfderiv_toDiffeomorph_prodOpens_apply (V : Opens N) (p : M × V)
    (v : TangentSpace (I.prod J) p) :
    mfderiv (I.prod J) (I.prod J)
      (RiemannianIsometry.prodOpens (I := I) (J := J) V).toDiffeomorph p v = v := by
  rw [RiemannianIsometry.toDiffeomorph_prodOpens]
  exact Diffeomorph.mfderiv_prodOpens_apply (I := I) (J := J) (n := ∞) V p v

/-- The differential of the inverse open product isometry is the identity on the common model
space. -/
@[simp↓]
theorem RiemannianIsometry.mfderiv_prodOpens_symm_apply (V : Opens N)
    (p : (⊤ ×ˢ V : Opens (M × N))) (v : TangentSpace (I.prod J) p) :
    mfderiv (I.prod J) (I.prod J) (RiemannianIsometry.prodOpens (I := I) (J := J) V).symm p v =
      v := by
  rw [RiemannianIsometry.coe_symm, RiemannianIsometry.toDiffeomorph_prodOpens]
  exact Diffeomorph.mfderiv_prodOpens_symm_apply (I := I) (J := J) (n := ∞) V p v

/-- The differential of the inverse of the open product isometry's underlying diffeomorphism is
the identity on the common model space. -/
@[simp↓]
theorem RiemannianIsometry.mfderiv_toDiffeomorph_prodOpens_symm_apply (V : Opens N)
    (p : (⊤ ×ˢ V : Opens (M × N))) (v : TangentSpace (I.prod J) p) :
    mfderiv (I.prod J) (I.prod J)
      (RiemannianIsometry.prodOpens (I := I) (J := J) V).toDiffeomorph.symm p v = v := by
  rw [← RiemannianIsometry.coe_symm]
  exact RiemannianIsometry.mfderiv_prodOpens_symm_apply (I := I) (J := J) V p v

/-- The open product isometry retains both ambient coordinates. -/
@[simp]
theorem RiemannianIsometry.prodOpens_apply_coe {V : Opens N} (p : M × V) :
    (RiemannianIsometry.prodOpens (I := I) (J := J) V p : M × N) = (p.1, p.2.val) := by
  rw [← RiemannianIsometry.coe_toDiffeomorph, RiemannianIsometry.toDiffeomorph_prodOpens]
  exact Diffeomorph.prodOpens_apply_coe (I := I) (J := J) (n := ∞) p

/-- The inverse of the open product isometry retains the first ambient coordinate. -/
@[simp]
theorem RiemannianIsometry.prodOpens_symm_apply_fst {V : Opens N}
    (p : (⊤ ×ˢ V : Opens (M × N))) :
    ((RiemannianIsometry.prodOpens (I := I) (J := J) V).symm p).1 = p.val.1 := by
  rw [RiemannianIsometry.coe_symm, RiemannianIsometry.toDiffeomorph_prodOpens]
  exact Diffeomorph.prodOpens_symm_apply_fst (I := I) (J := J) (n := ∞) p

/-- The inverse of the open product isometry retains the second ambient coordinate. -/
@[simp]
theorem RiemannianIsometry.prodOpens_symm_apply_snd_coe {V : Opens N}
    (p : (⊤ ×ˢ V : Opens (M × N))) :
    (((RiemannianIsometry.prodOpens (I := I) (J := J) V).symm p).2 : N) = p.val.2 := by
  rw [RiemannianIsometry.coe_symm, RiemannianIsometry.toDiffeomorph_prodOpens]
  exact Diffeomorph.prodOpens_symm_apply_snd_coe (I := I) (J := J) (n := ∞) p

end Opens

local notation "R" => 𝓘(ℝ, ℝ)
local notation "P" => I.prod R

/-- The product with the restricted interval metric is isometric to the strip with the
restriction of the product metric. -/
def RiemannianIsometry.prodIooOpens (a b : ℝ) :
    RiemannianIsometry P P (M × Opens.mk (Ioo a b) isOpen_Ioo) (TauCeti.prodIooOpens M a b) :=
  RiemannianIsometry.prodOpens ⟨Ioo a b, isOpen_Ioo⟩

/-- The strip isometry has the canonical strip diffeomorphism as its underlying map. -/
@[simp]
theorem RiemannianIsometry.toDiffeomorph_prodIooOpens (a b : ℝ) :
    (RiemannianIsometry.prodIooOpens (I := I) (M := M) a b).toDiffeomorph =
      Diffeomorph.prodIooOpens (I := I) (n := ∞) a b :=
  Diffeomorph.prodOpens_Ioo a b

-- Simplifying the diffeomorphism projection can leave either isometry coercion.
/-- The differential of the strip isometry is the identity on the common model space. -/
@[simp↓]
theorem RiemannianIsometry.mfderiv_prodIooOpens_apply (a b : ℝ)
    (p : M × Opens.mk (Ioo a b) isOpen_Ioo) (v : TangentSpace P p) :
    mfderiv P P (RiemannianIsometry.prodIooOpens (I := I) a b) p v = v := by
  rw [← RiemannianIsometry.coe_toDiffeomorph, RiemannianIsometry.toDiffeomorph_prodIooOpens]
  exact Diffeomorph.mfderiv_prodIooOpens_apply (I := I) (n := ∞) a b p v

/-- The differential of the inverse strip isometry is the identity on the common model space. -/
@[simp↓]
theorem RiemannianIsometry.mfderiv_prodIooOpens_symm_apply (a b : ℝ)
    (p : TauCeti.prodIooOpens M a b) (v : TangentSpace P p) :
    mfderiv P P (RiemannianIsometry.prodIooOpens (I := I) a b).symm p v = v := by
  rw [RiemannianIsometry.coe_symm, RiemannianIsometry.toDiffeomorph_prodIooOpens]
  exact Diffeomorph.mfderiv_prodIooOpens_symm_apply (I := I) (n := ∞) a b p v

/-- The differential of the inverse of the strip isometry's underlying diffeomorphism is the
identity on the common model space. -/
@[simp↓]
theorem RiemannianIsometry.mfderiv_toDiffeomorph_prodIooOpens_symm_apply (a b : ℝ)
    (p : TauCeti.prodIooOpens M a b) (v : TangentSpace P p) :
    mfderiv P P (RiemannianIsometry.prodIooOpens (I := I) a b).toDiffeomorph.symm p v = v := by
  rw [← RiemannianIsometry.coe_symm]
  exact RiemannianIsometry.mfderiv_prodIooOpens_symm_apply (I := I) a b p v

/-- The strip isometry retains both ambient coordinates. -/
@[simp]
theorem RiemannianIsometry.prodIooOpens_apply_coe {a b : ℝ}
    (p : M × Opens.mk (Ioo a b) isOpen_Ioo) :
    (RiemannianIsometry.prodIooOpens (I := I) a b p : M × ℝ) = (p.1, p.2.val) :=
  RiemannianIsometry.prodOpens_apply_coe (I := I) (J := R) (V := ⟨Ioo a b, isOpen_Ioo⟩) p

/-- The inverse of the strip isometry retains the first ambient coordinate. -/
@[simp]
theorem RiemannianIsometry.prodIooOpens_symm_apply_fst {a b : ℝ}
    (p : TauCeti.prodIooOpens M a b) :
    ((RiemannianIsometry.prodIooOpens (I := I) a b).symm p).1 = p.val.1 := by
  rw [RiemannianIsometry.coe_symm, RiemannianIsometry.toDiffeomorph_prodIooOpens]
  exact Diffeomorph.prodIooOpens_symm_apply_fst (I := I) (n := ∞) p

/-- The inverse of the strip isometry retains the real coordinate. -/
@[simp]
theorem RiemannianIsometry.prodIooOpens_symm_apply_snd_coe {a b : ℝ}
    (p : TauCeti.prodIooOpens M a b) :
    (((RiemannianIsometry.prodIooOpens (I := I) a b).symm p).2 : ℝ) = p.val.2 := by
  rw [RiemannianIsometry.coe_symm, RiemannianIsometry.toDiffeomorph_prodIooOpens]
  exact Diffeomorph.prodIooOpens_symm_apply_snd_coe (I := I) (n := ∞) p

namespace Manifold

/-- For a convex open second factor in a real inner product space, the squared intrinsic
distance on the open product is the sum of the squared distance on the first factor and the
squared norm of the difference in the second factor. -/
theorem riemannianEDist_prodOpens_sq [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (V : Opens F) (hV : Convex ℝ (V : Set F)) (x y : (⊤ ×ˢ V : Opens (M × F))) :
    riemannianEDist (I.prod 𝓘(ℝ, F)) x y ^ 2 =
      riemannianEDist I x.val.1 y.val.1 ^ 2 + ‖x.val.2 - y.val.2‖ₑ ^ 2 := by
  let e := RiemannianIsometry.prodOpens (I := I) (J := 𝓘(ℝ, F)) (M := M) V
  let : IsContinuousRiemannianBundle F (TangentSpace 𝓘(ℝ, F) : F → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, F)) (n := ω) (F := F) (V := TangentSpace 𝓘(ℝ, F))
  have hd := e.riemannianEDist_eq (e.symm x) (e.symm y)
  rw [e.apply_symm_apply, e.apply_symm_apply] at hd
  rw [hd, riemannianEDist_prod_sq, V.riemannianEDist_eq_enorm_sub_of_convex hV]
  simp only [e, RiemannianIsometry.prodOpens_symm_apply_fst,
    RiemannianIsometry.prodOpens_symm_apply_snd_coe]

/-- The square of the intrinsic distance on a product strip is the sum of the squares of the
distance on the first factor and the difference of the interval coordinates. -/
theorem riemannianEDist_prodIooOpens_sq [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {a b : ℝ} (x y : prodIooOpens M a b) :
    riemannianEDist P x y ^ 2 =
      riemannianEDist I x.val.1 y.val.1 ^ 2 + ‖x.val.2 - y.val.2‖ₑ ^ 2 :=
  riemannianEDist_prodOpens_sq ⟨Ioo a b, isOpen_Ioo⟩ (convex_Ioo a b) x y

end Manifold

end TauCeti
