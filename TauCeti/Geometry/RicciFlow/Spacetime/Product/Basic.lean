/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Prod
public import TauCeti.Geometry.Manifold.MFDeriv.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorField.Constant
public import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# The ordinary product spacetime

The time function on `ℝ × M` is the first projection. Its horizontal tangent space is the
kernel of the time differential, and the second projection identifies that kernel with the
tangent space of the slice. Translation in time identifies the horizontal spaces along a
worldline and compares the horizontal Ricci equation with the ordinary slice equation.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Definition 14.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {M : Type*}

/-- Translating the time coordinate follows the product worldline through a point. -/
def productWorldline (p : ℝ × M) (s : ℝ) : ℝ × M :=
  (p.1 + s, p.2)

/-- The time translation changes the first product coordinate by its parameter. -/
@[simp]
theorem productWorldline_fst (p : ℝ × M) (s : ℝ) :
    (productWorldline p s).1 = p.1 + s := (rfl)

/-- The spatial coordinate stays fixed along the product worldline. -/
@[simp]
theorem productWorldline_snd (p : ℝ × M) (s : ℝ) :
    (productWorldline p s).2 = p.2 := (rfl)

/-- Translating by zero fixes the point. -/
@[simp]
theorem productWorldline_zero (p : ℝ × M) : productWorldline p 0 = p := by
  simp [productWorldline]

/-- Following two successive time translations agrees with their sum on the same worldline. -/
theorem productWorldline_add (p : ℝ × M) (s t : ℝ) :
    productWorldline p (s + t) = productWorldline (productWorldline p s) t := by
  simp [productWorldline, add_assoc]

/-- Membership in a product set tests the translated time and the fixed spatial coordinate. -/
theorem productWorldline_mem_prod {J : Set ℝ} {K : Set M} (p : ℝ × M) (s : ℝ) :
    productWorldline p s ∈ J ×ˢ K ↔ p.1 + s ∈ J ∧ p.2 ∈ K := by
  simp [productWorldline]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The worldline through a product point is smooth. -/
theorem contMDiff_productWorldline (p : ℝ × M) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (productWorldline p) := by
  have htime : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s : ℝ ↦ p.1 + s) :=
    contMDiff_const.add contMDiff_id
  have hspace : ContMDiff 𝓘(ℝ) I ∞ (fun _ : ℝ ↦ p.2) := contMDiff_const
  have heq : productWorldline p = fun s ↦ (p.1 + s, p.2) :=
    funext fun s ↦ Prod.ext (productWorldline_fst p s) (productWorldline_snd p s)
  rw [heq]
  exact htime.prodMk hspace

/-- The tangent space to a time slice inside the ordinary product. -/
def productHorizontal (I : ModelWithCorners ℝ E H) (p : ℝ × M) :
    Submodule ℝ (TangentSpace (𝓘(ℝ).prod I) p) :=
  (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) Prod.fst p).ker

/-- The horizontal condition is the vanishing of the time component. -/
theorem mem_productHorizontal_iff {p : ℝ × M} {v : TangentSpace (𝓘(ℝ).prod I) p} :
    v ∈ productHorizontal I p ↔
      (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p v).1 = 0 := by
  rw [productHorizontal, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    tangentSpaceProdEquiv_apply, TauCeti.mfderiv_fst_apply]

/-- The longitudinal time field of the ordinary product. -/
def productTimeVector (I : ModelWithCorners ℝ E H) (p : ℝ × M) :
    TangentSpace (𝓘(ℝ).prod I) p :=
  (tangentSpaceProdEquiv p).symm ((1 : ℝ), 0)

/-- The time field has unit time component and zero spatial component. -/
@[simp↓]
theorem tangentSpaceProdEquiv_productTimeVector (p : ℝ × M) :
    tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p (productTimeVector I p) =
      ((1 : ℝ), (0 : TangentSpace I p.2)) :=
  (tangentSpaceProdEquiv p).apply_symm_apply ((1 : ℝ), 0)

/-- The time vector is the product of the constant unit time field and the zero spatial field. -/
theorem productTimeVector_eq_prodVectorField :
    productTimeVector (M := M) I =
      prodVectorField (I := 𝓘(ℝ)) (M := ℝ) (TauCeti.constVectorField (1 : ℝ)) 0 := by
  funext p
  apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_productTimeVector,
    TauCeti.constVectorField_eq]
  exact congrArg (fun v : TangentSpace I p.2 ↦ ((1 : ℝ), v))
    (Pi.zero_apply (M := fun x : M ↦ TangentSpace I x) p.2).symm

/-- The longitudinal time field is differentiable as a tangent-bundle section. -/
theorem mdifferentiable_productTimeVector [IsManifold I 1 M] :
    MDiff (T% (productTimeVector (M := M) I)) := by
  rw [productTimeVector_eq_prodVectorField]
  intro p
  exact mdifferentiableAt_prodVectorField
    ((TauCeti.mdifferentiable_constVectorField (1 : ℝ)).mdifferentiableAt (x := p.1))
    (mdifferentiableAt_zeroSection ℝ (TangentSpace I))

/-- The velocity of a product worldline is its longitudinal time vector. -/
@[simp]
theorem curveVelocity_productWorldline (p : ℝ × M) (s : ℝ) :
    curveVelocity (𝓘(ℝ).prod I) (productWorldline p) s =
      productTimeVector I (productWorldline p s) := by
  have ht : Prod.fst ∘ productWorldline p = fun r ↦ p.1 + r :=
    funext (productWorldline_fst p)
  have hx : Prod.snd ∘ productWorldline p = fun _ : ℝ ↦ p.2 :=
    funext (productWorldline_snd p)
  have hq := (contMDiff_productWorldline (I := I) p).mdifferentiable (by simp) s
  have hclock : HasDerivAt (Prod.fst ∘ productWorldline p) 1 s :=
    ht ▸ (hasDerivAt_id' s).const_add p.1
  apply (tangentSpaceProdEquiv (productWorldline p s)).injective
  rw [tangentSpaceProdEquiv_curveVelocity_of_hasDerivAt_fst hq hclock,
    tangentSpaceProdEquiv_productTimeVector, hx, curveVelocity_const]
  -- Both tangent spaces over the spatial coordinate use the same model-space zero.
  rfl

/-- The time differential evaluates to one on the longitudinal field. -/
@[simp↓]
theorem mfderiv_fst_productTimeVector (p : ℝ × M) :
    mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) Prod.fst p (productTimeVector I p) = (1 : ℝ) := by
  simpa only [tangentSpaceProdEquiv_apply, TauCeti.mfderiv_fst_apply] using
    congrArg Prod.fst (tangentSpaceProdEquiv_productTimeVector (I := I) p)

/-- Space projection kills the longitudinal field. -/
@[simp↓]
theorem mfderiv_snd_productTimeVector (p : ℝ × M) :
    mfderiv (𝓘(ℝ).prod I) I Prod.snd p (productTimeVector I p) = 0 := by
  simpa only [tangentSpaceProdEquiv_apply, TauCeti.mfderiv_snd_apply] using
    congrArg Prod.snd (tangentSpaceProdEquiv_productTimeVector (I := I) p)

/-- The spatial tangent space identifies with the kernel of the time differential. -/
def productHorizontalEquiv (I : ModelWithCorners ℝ E H) (p : ℝ × M) :
    productHorizontal I p ≃ₗ[ℝ] TangentSpace I p.2 := by
  let e := (tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p).toLinearEquiv
  let S := Submodule.snd ℝ (TangentSpace 𝓘(ℝ) p.1) (TangentSpace I p.2)
  have h : productHorizontal I p = S.comap e.toLinearMap := by
    ext v
    rw [mem_productHorizontal_iff, Submodule.mem_comap]
    simp only [S, Submodule.snd, Submodule.comap_bot, LinearMap.mem_ker, LinearMap.fst_apply]
    -- The tangent product equivalence acts as the identity on the underlying model product.
    rfl
  exact ((LinearEquiv.ofEq _ _ h).trans (e.ofSubmodule' S)).trans
    (Submodule.sndEquiv ℝ (TangentSpace 𝓘(ℝ) p.1) (TangentSpace I p.2))

/-- The horizontal identification is the differential of spatial projection. -/
theorem productHorizontalEquiv_apply (p : ℝ × M) (v : productHorizontal I p) :
    productHorizontalEquiv I p v = mfderiv (𝓘(ℝ).prod I) I Prod.snd p v.val := by
  calc
    _ = (tangentSpaceProdEquiv p v.val).2 := by
      simp only [productHorizontalEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
        LinearEquiv.ofSubmodule'_apply, Submodule.sndEquiv_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv]
    _ = _ := by rw [tangentSpaceProdEquiv_apply, TauCeti.mfderiv_snd_apply]

/-- Lifting a tangent vector to the horizontal space gives it zero time component. -/
@[simp↓]
theorem tangentSpaceProdEquiv_productHorizontalEquiv_symm (p : ℝ × M)
    (v : TangentSpace I p.2) :
    tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p ((productHorizontalEquiv I p).symm v).val =
      (0, v) := by
  simp only [productHorizontalEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.ofSubmodule'_symm_apply]
  rw [← ContinuousLinearEquiv.toLinearEquiv_symm, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.apply_symm_apply]
  simp [Submodule.sndEquiv]

/-- Transport of horizontal vectors between any two points of a product worldline. -/
def productHorizontalTransport (I : ModelWithCorners ℝ E H) (x : M) (t s : ℝ) :
    productHorizontal I (t, x) ≃ₗ[ℝ] productHorizontal I (s, x) :=
  (productHorizontalEquiv I (t, x)).trans (productHorizontalEquiv I (s, x)).symm

/-- Worldline transport preserves the spatial representative. -/
@[simp]
theorem productHorizontalEquiv_productHorizontalTransport (x : M) (t s : ℝ)
    (v : productHorizontal I (t, x)) :
    productHorizontalEquiv I (s, x) (productHorizontalTransport I x t s v) =
      productHorizontalEquiv I (t, x) v :=
  (productHorizontalEquiv I (s, x)).apply_symm_apply _

/-- Horizontal transport at the same time fixes the vector. -/
@[simp]
theorem productHorizontalTransport_self (x : M) (t : ℝ) (v : productHorizontal I (t, x)) :
    productHorizontalTransport I x t t v = v :=
  (productHorizontalEquiv I (t, x)).symm_apply_apply v

/-- The inverse of horizontal transport is transport with the times reversed. -/
@[simp]
theorem productHorizontalTransport_symm (x : M) (t s : ℝ) :
    (productHorizontalTransport I x t s).symm = productHorizontalTransport I x s t := by
  simp only [productHorizontalTransport, LinearEquiv.trans_symm, LinearEquiv.symm_symm]

/-- Horizontal transport has the composition law of a product worldline. -/
@[simp]
theorem productHorizontalTransport_productHorizontalTransport (x : M) (t s r : ℝ)
    (v : productHorizontal I (t, x)) :
    productHorizontalTransport I x s r (productHorizontalTransport I x t s v) =
      productHorizontalTransport I x t r v := by
  apply (productHorizontalEquiv I (r, x)).injective
  rw [productHorizontalEquiv_productHorizontalTransport x s r,
    productHorizontalEquiv_productHorizontalTransport x t s,
    productHorizontalEquiv_productHorizontalTransport x t r]

section Metric

variable [IsManifold I ∞ M]
  (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- The metric on the horizontal space of the product is pulled back from the time slice. -/
def productHorizontalInner (p : ℝ × M) (u v : productHorizontal I p) : ℝ :=
  (g p.1).inner p.2 (productHorizontalEquiv I p u) (productHorizontalEquiv I p v)

/-- Evaluate the horizontal metric using the spatial representatives of its vectors. -/
theorem productHorizontalInner_def (p : ℝ × M) (u v : productHorizontal I p) :
    productHorizontalInner g p u v =
      (g p.1).inner p.2 (productHorizontalEquiv I p u) (productHorizontalEquiv I p v) :=
  (rfl)

/-- A nonzero horizontal vector has positive squared length. -/
theorem productHorizontalInner_pos (p : ℝ × M) {v : productHorizontal I p} (hv : v ≠ 0) :
    0 < productHorizontalInner g p v v := by
  have h : productHorizontalEquiv I p v ≠ productHorizontalEquiv I p 0 :=
    (productHorizontalEquiv I p).injective.ne hv
  exact (g p.1).pos p.2 _ (by simpa only [map_zero] using h)

/-- Evaluating the horizontal metric along a worldline preserves the spatial arguments. -/
theorem productHorizontalInner_productHorizontalTransport (x : M) (t s : ℝ)
    (u v : productHorizontal I (t, x)) :
    productHorizontalInner g (s, x)
        (productHorizontalTransport I x t s u) (productHorizontalTransport I x t s v) =
      (g s).inner x (productHorizontalEquiv I (t, x) u)
        (productHorizontalEquiv I (t, x) v) := by
  rw [productHorizontalInner_def, productHorizontalEquiv_productHorizontalTransport x t s u,
    productHorizontalEquiv_productHorizontalTransport x t s v]

variable [FiniteDimensional ℝ E] [T2Space M]

/-- The Ricci tensor on a product slice is its Levi-Civita Ricci tensor pulled back through
the horizontal identification. -/
def productHorizontalRicciTensor (p : ℝ × M) (u v : productHorizontal I p) : ℝ :=
  (g p.1).ricciTensor p.2
    (productHorizontalEquiv I p u) (productHorizontalEquiv I p v)

/-- Evaluate the horizontal Ricci tensor using the spatial representatives of its vectors. -/
theorem productHorizontalRicciTensor_def (p : ℝ × M) (u v : productHorizontal I p) :
    productHorizontalRicciTensor g p u v =
      (g p.1).ricciTensor p.2
        (productHorizontalEquiv I p u) (productHorizontalEquiv I p v) := (rfl)

/-- At time `t` and point `x`, the horizontal Ricci equation for transported vectors,
differentiated within `J`, is equivalent to the slice Ricci equation at `(t, x)`. -/
theorem hasDerivWithinAt_productHorizontalInner_neg_two_mul_ricciTensor_iff
    {J : Set ℝ} (t : ℝ) (x : M) :
    (∀ u v : productHorizontal I (t, x),
      HasDerivWithinAt (fun s ↦ productHorizontalInner g (s, x)
        (productHorizontalTransport I x t s u) (productHorizontalTransport I x t s v))
        (-2 * productHorizontalRicciTensor g (t, x) u v) J t) ↔
    (∀ u v : TangentSpace I x,
      HasDerivWithinAt (fun s ↦ (g s).inner x u v)
        (-2 * (g t).ricciTensor x u v) J t) := by
  simp only [productHorizontalInner_productHorizontalTransport, productHorizontalRicciTensor_def]
  constructor
  · intro h u v
    simpa only [LinearEquiv.apply_symm_apply] using h
      ((productHorizontalEquiv I (t, x)).symm u) ((productHorizontalEquiv I (t, x)).symm v)
  · intro h u v
    exact h (productHorizontalEquiv I (t, x) u) (productHorizontalEquiv I (t, x) v)

end Metric

end TauCeti.Manifold

end
