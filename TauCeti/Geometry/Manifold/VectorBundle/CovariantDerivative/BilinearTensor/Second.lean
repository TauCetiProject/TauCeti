/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Hom

/-!
# Second covariant derivatives of bilinear forms

The second covariant derivative formed with `cov.bilinear` preserves symmetry in the two
tensor slots with the derivative directions fixed. Its evaluation formula subtracts three
connection corrections, one for the inner derivative direction and one for each tensor slot.
Differentiating a right contraction gives a second derivative term and a term from
differentiating the contracted vector field.

For a metric-compatible connection, the differentiated Koszul identity expresses the
metric-dual of the covariant derivative of the connection velocity as a signed sum of
second derivatives of the bilinear form. The first-derivative comparison with
`CovariantDerivative.derivBilinearTensor` is `CovariantDerivative.bilinear_apply` in
`BilinearTensor/Connection.lean`.

## References

* P. Topping, *Lectures on the Ricci Flow*, CUP (2006), §§2.3–2.5.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  (cov : CovariantDerivative I F V)

section Smooth

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffCovariantDerivative cov ∞]

variable (covT : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- Two covariant derivatives preserve symmetry in the bilinear-form inputs; the two
derivative directions are kept fixed. -/
theorem secondCovariantDerivative_bilinear_apply_tensor_slots_comm
    {b : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ}
    (hs : ∀ y (u v : V y), b y u v = b y v u)
    (x : M) (a c : TangentSpace I x) (u v : V x) :
    cov.bilinear.secondCovariantDerivative covT b x a c u v =
      cov.bilinear.secondCovariantDerivative covT b x a c v u := by
  by_cases hb : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun z : M ↦ V z →L[ℝ] V z →L[ℝ] ℝ) y (b y))
  · obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
    have hD := contMDiff_apply cov.bilinear hY (by simpa using hb)
    have hsym (y : M) (u v : V y) :
        cov.bilinear b y (Y y) u v = cov.bilinear b y (Y y) v u := by
      rw [cov.bilinear_apply (hb.mdifferentiableAt (by simp)),
        cov.bilinear_apply (hb.mdifferentiableAt (by simp)),
        cov.derivBilinearTensor_apply_comm hs]
    rw [secondCovariantDerivative_apply _ _ hb x hY]
    simp only [sub_apply]
    rw [cov.bilinear_apply (hD.mdifferentiableAt (by simp)),
      cov.bilinear_apply (hD.mdifferentiableAt (by simp)),
      cov.bilinear_apply (hb.mdifferentiableAt (by simp)),
      cov.bilinear_apply (hb.mdifferentiableAt (by simp)),
      cov.derivBilinearTensor_apply_comm hsym, cov.derivBilinearTensor_apply_comm hs]
  · rw [cov.bilinear.secondCovariantDerivative_of_not_contMDiff covT hb]
    -- The nonsmooth branch is the zero bilinear map in both evaluation orders.
    rfl

/-- The second derivative of a bilinear form with its inner derivative direction and both input
sections differentiable at `x` is the derivative of its first evaluation minus the three
input corrections. -/
theorem secondCovariantDerivative_bilinear_apply
    {b : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun z : M ↦ V z →L[ℝ] V z →L[ℝ] ℝ) y (b y)))
    {Y : Π y : M, TangentSpace I y} {σ τ : Π y : M, V y}
    (x : M) (hY : MDiffAt (T% Y) x) (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x)
    (a : TangentSpace I x) :
    cov.bilinear.secondCovariantDerivative covT b x a (Y x) (σ x) (τ x) =
      mvfderiv I (fun y ↦ cov.bilinear b y (Y y) (σ y) (τ y)) x a -
        cov.bilinear b x (Y x) (cov σ x a) (τ x) -
        cov.bilinear b x (Y x) (σ x) (cov τ x a) -
        cov.bilinear b x (covT Y x a) (σ x) (τ x) := by
  have hD := cov.bilinear.contMDiff_covariantDerivative (n := ∞) (by simpa using hb)
  have hDx := hD.mdifferentiableAt (x := x) (by simp)
  have hDY := hDx.clm_bundle_apply hY
  have hpair ⦃α β : Π y : M, V y⦄ (hα : MDiffAt (T% α) x)
      (hβ : MDiffAt (T% β) x) :
      MDiffAt (fun y ↦ cov.bilinear b y (Y y) (α y) (β y)) x :=
    cov.mdifferentiableAt_bilinear_apply (hb.contMDiffAt.of_le (by simp)) hY hα hβ
  rw [secondCovariantDerivative_eq_hom_apply _ _ hb, hom_apply _ _ hDx hY]
  simp only [sub_apply]
  rw [cov.bilinear_apply hDY,
    derivBilinearTensor_apply _ hpair hσ hτ]

end Smooth

end CovariantDerivative

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Differentiating the contraction of the first derivative of a bilinear form with a
vector field differentiable at `x` gives its second derivative and the derivative of that field. -/
theorem derivBilinearTensor_bilinearDerivativeApplyRight_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)))
    {W : Π y : M, TangentSpace I y} (x : M) (hW : MDiffAt (T% W) x)
    (a u v : TangentSpace I x) :
    cov.derivBilinearTensor (cov.bilinearDerivativeApplyRight B W) x u v a =
      cov.bilinear.secondCovariantDerivative cov B x a u v (W x) +
        cov.bilinear B x u v (cov W x a) := by
  have hpair ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x)
      (hτ : MDiffAt (T% τ) x) :
      MDiffAt (fun y ↦ cov.bilinearDerivativeApplyRight B W y (σ y) (τ y)) x :=
    cov.mdifferentiableAt_bilinearDerivativeApplyRight_apply
      (hB.contMDiffAt.of_le (by simp)) hW hσ hτ
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  rw [cov.derivBilinearTensor_apply hpair (hU.mdifferentiableAt (by simp))
    (hV.mdifferentiableAt (by simp))]
  rw [cov.secondCovariantDerivative_bilinear_apply cov hB x (hU.mdifferentiableAt (by simp))
    (hV.mdifferentiableAt (by simp)) hW]
  simp only [bilinearDerivativeApplyRight_apply]
  ring

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Differentiating the three metric-dual terms of a connection velocity differentiates
the corresponding two-tensor once more, with all connection corrections retained. -/
theorem IsMetricCompatible.inner_hom_hom_eq_neg_secondCovariantDerivative_bilinear_sub_add
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov)
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (B y)))
    {C : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y}
    (hC : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z)
        y (C y)))
    (hpair : ∀ y u v w, inner ℝ (C y u v) w =
      -cov.bilinear B y v u w - cov.bilinear B y u v w + cov.bilinear B y w u v)
    (x : M) (a u v w : TangentSpace I x) :
    inner ℝ (cov.hom (cov.hom cov) C x a u v) w =
      -cov.bilinear.secondCovariantDerivative cov B x a v u w -
        cov.bilinear.secondCovariantDerivative cov B x a u v w +
          cov.bilinear.secondCovariantDerivative cov B x a w u v := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hp {X Y Z : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
      (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
      MDiffAt (fun y ↦ cov.bilinear B y (X y) (Y y) (Z y)) x :=
    cov.mdifferentiableAt_bilinear_apply (hB.contMDiffAt.of_le (by simp))
      (hX.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))
  have hf : (fun y ↦ inner ℝ (C y (U y) (V y)) (W y)) = fun y ↦
      -cov.bilinear B y (V y) (U y) (W y) -
        cov.bilinear B y (U y) (V y) (W y) + cov.bilinear B y (W y) (U y) (V y) :=
    funext fun y ↦ hpair y _ _ _
  have hd := hcov.mvfderiv_inner_eq (x := x) (extend E a)
    (((hC.mdifferentiableAt (by simp)).clm_bundle_apply
      (hU.mdifferentiableAt (by simp))).clm_bundle_apply (hV.mdifferentiableAt (by simp)))
    (hW.mdifferentiableAt (by simp))
  simp only [extend_apply_self] at hd
  rw [hf] at hd
  have hsum := mvfderiv_add ((hp hV hU hW).neg.sub (hp hU hV hW)) (hp hW hU hV)
  have hsub := mvfderiv_sub (hp hV hU hW).neg (hp hU hV hW)
  have hneg := mvfderiv_neg (I := I) (𝕜 := ℝ)
    (g := fun y ↦ cov.bilinear B y (V y) (U y) (W y)) (x := x)
  have hdiff := congrArg (fun L ↦ L a) hsum
  simp only [hsub, hneg, add_apply, sub_apply, neg_apply] at hdiff
  -- The scalar derivative laws use pointwise function operations. Normalize their
  -- eta-expanded input to the same scalar function used in the metric product rule.
  change mvfderiv I (fun y ↦ -cov.bilinear B y (V y) (U y) (W y) -
    cov.bilinear B y (U y) (V y) (W y) + cov.bilinear B y (W y) (U y) (V y)) x a = _
    at hdiff
  have hh := congrArg (fun z ↦ inner ℝ z (W x))
    (hom_hom_apply cov cov cov (hC.mdifferentiableAt (by simp))
      (hU.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp)) a)
  simp only [inner_sub_left] at hh
  rw [hpair, hpair] at hh
  rw [hpair] at hd
  have hUx : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
  have hVx : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hWx : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
  have h₁ := cov.secondCovariantDerivative_bilinear_apply cov hB x hVx hUx hWx a
  have h₂ := cov.secondCovariantDerivative_bilinear_apply cov hB x hUx hVx hWx a
  have h₃ := cov.secondCovariantDerivative_bilinear_apply cov hB x hWx hUx hVx a
  linarith only [hd, hh, h₁, h₂, h₃, hdiff]

end CovariantDerivative
