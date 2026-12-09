/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita

/-!
# Witten's frame formula for the Hessian term on one-forms

Let `M` be an oriented Riemannian manifold of positive dimension and `f` a smooth function on `M`.
The Witten Laplacian is `Δ_t = Δ + t K_f + t² |df|²` (`TauCeti.wittenLaplacian_apply`), where the
Hessian term

`K_f = (ι_(grad f) d + d ι_(grad f)) + (d^* (df ∧ ·) + df ∧ d^* ·)`

(`TauCeti.wittenHessianTerm`) is a zeroth-order operator, acting at each point `x` by an
endomorphism `K_f(x)` of the alternating forms on `TₓM` (`TauCeti.wittenHessianEnd`). Witten's
frame formula computes it from the Hessian of `f`: in an orthonormal basis `(eᵢ)` of `TₓM`,

`K_f(x) = ∑_{i,j} Hess f(eᵢ, eⱼ) [eⁱ ∧ ·, ι_{eⱼ}]`.

This file proves it on one-forms, for every Riemannian metric
(`TauCeti.wittenHessianEnd_one_apply`). On a one-form `a` the commutator is
`[eⁱ ∧ ·, ι_{eⱼ}] a = 2 a(eⱼ) eⁱ - δᵢⱼ a`, so the formula says

`K_f α = 2 Hess f(α♯, ·) - (div grad f) α`

for a smooth one-form `α` with metric dual `α♯` (`TauCeti.wittenHessianTerm_apply_one`). In degree
`0` and in the top degree `K_f(x)` is multiplication by `-(div grad f)(x)` and by its negative
(`TauCeti.wittenHessianEnd_zero`, `TauCeti.wittenHessianEnd_top`), and on Euclidean space the frame
formula holds in every degree (`TauCeti.wittenHessianEnd_model_apply`); here the metric is
arbitrary, so the Levi-Civita connection `∇` enters. Write `G = grad f` and `Y = α♯`. In dimension
at least two the four terms of `K_f α` at a vector `v` are

* `(ι_G dα)(v) = dα(G, v) = ⟪∇_G Y, v⟫ - ⟪∇_v Y, G⟫`, since `∇` is torsion free
  (`TauCeti.SmoothForm.mextDerivₗ_one_apply_eq_inner_leviCivitaConnection`);
* `d(α(G))(v) = ⟪∇_v Y, G⟫ + ⟪Y, ∇_v G⟫`, since `∇` is metric;
* `d^*(df ∧ α)(v) = -(div G) α(v) - ⟪∇_G Y, v⟫ + Hess f(Y, v) + (div Y) df(v)`, from
  `(d^* F)(v) = -∑ᵢ (∇_{eᵢ} F)(eᵢ, v)` for two-forms
  (`TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_leviCivitaConnection`) and the Leibniz rule
  for `∇` on `F = df ∧ α`;
* `(df ∧ d^* α)(v) = -(div Y) df(v)`, since `d^* α = -div Y`
  (`TauCeti.SmoothForm.codifferential_apply_eq_neg_divergence_metricDual`).

The derivatives of `Y` cancel, and the symmetry of the Hessian
`Hess f(v, w) = ⟪∇_v G, w⟫` leaves `2 Hess f(Y, v) - (div G) α(v)`. For `f = x²` on the line this
is the multiplication by `2` in the harmonic oscillator `-∂² + 4 t² x² + 2 t` on one-forms.
In dimension one, where one-forms are of top degree, the formula reduces to
`K_f α = (div grad f) α` (`TauCeti.wittenHessianTerm_apply_top`), since there
`Hess f(α♯, v) = (div grad f) α(v)`.

## Main results

* `TauCeti.wittenHessianTerm_apply_one`: on one-forms, `K_f α = 2 Hess f(α♯, ·) - (div grad f) α`.
* `TauCeti.wittenHessianEnd_one_apply`: **Witten's frame formula** on one-forms,
  `K_f(x) a = ∑_{i,j} Hess f(eᵢ, eⱼ) (eⁱ ∧ ι_{eⱼ} a - ι_{eⱼ} (eⁱ ∧ a))`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (the Witten Laplacian and its expansion in an orthonormal frame).
-/

public section

noncomputable section

open Bundle FiberBundle CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

section LinearAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A linear functional evaluated on an orthonormal basis, weighted by the coordinates of `w`,
sums to its value at `w`. -/
private theorem sum_inner_mul_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (φ : V →L[ℝ] ℝ) (w : V) : ∑ i, ⟪b i, w⟫ * φ (b i) = φ w := by
  conv_rhs => rw [← b.sum_repr' w]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- `∑ᵢ ⟪eᵢ, w⟫ ⟪L eᵢ, v⟫ = ⟪L w, v⟫` for a linear map `L`. -/
private theorem sum_inner_mul_inner_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (L : V →L[ℝ] V) (w v : V) : ∑ i, ⟪b i, w⟫ * ⟪L (b i), v⟫ = ⟪L w, v⟫ := by
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm v] using
    sum_inner_mul_apply b ((innerSL ℝ v).comp L) w

variable [FiniteDimensional ℝ V]

/-- Exterior multiplication by `⟪u, ·⟫` on a one-form:
`(⟪u, ·⟫ ∧ α)(a, b) = ⟪a, u⟫ α(b) - ⟪b, u⟫ α(a)`. -/
private theorem wedgeCovector_one_apply (u : V) (α : V [⋀^Fin 1]→L[ℝ] ℝ) (a b : V) :
    wedgeCovector u 1 α ![a, b] = ⟪a, u⟫ * α ![b] - ⟪b, u⟫ * α ![a] := by
  have h := congrArg (fun β ↦ β ![b]) (curryLeftFlipL_wedgeCovector_add a u 0 α)
  have h₀ := congrArg (fun β ↦ β ![]) (curryLeftFlipL_wedgeCovector_zero b u
    (ContinuousAlternatingMap.curryLeftFlipL (n := 0) a α))
  simp only [add_apply, smul_apply, ContinuousAlternatingMap.curryLeftFlipL_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul] at h h₀
  linarith

/-- Exterior multiplication by `⟪u, ·⟫` on the function `ι_w α = α(w)`:
`(⟪u, ·⟫ ∧ ι_w α)(v) = ⟪v, u⟫ α(w)`. -/
private theorem wedgeCovector_zero_curryLeft_apply (u w v : V) (α : V [⋀^Fin 1]→L[ℝ] ℝ) :
    wedgeCovector u 0 (α.curryLeft w) ![v] = ⟪v, u⟫ * α ![w] := by
  have h := congrArg (fun β ↦ β ![]) (curryLeftFlipL_wedgeCovector_zero v u (α.curryLeft w))
  simp only [smul_apply, ContinuousAlternatingMap.curryLeftFlipL_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul] at h
  exact h

end LinearAlgebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m l : ℕ}

namespace SmoothForm

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- `(df ∧ c)(v) = c ⟪grad f, v⟫` for a smooth function `c`. -/
private theorem extDerivWedgeₗ_zero_apply (f : C^∞⟮I, M; ℝ⟯) (c : SmoothForm I M ℝ 0) (x : M)
    (v : TangentSpace I x) :
    (extDerivWedgeₗ f 0 c).val x ![v] = c.val x 0 * ⟪Manifold.mgradient I f x, v⟫ := by
  have hc : c.val = RoughForm.ofFunction I (fun y ↦ c.val y 0) := RoughForm.eq_ofFunction _
  rw [extDerivWedgeₗ_apply, hc, RoughForm.wedge_ofFunction]
  simp only [smul_apply, smul_eq_mul, RoughForm.ofFunction_apply, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, Function.comp_apply,
    Manifold.inner_mgradient, Fin.cast_zero, Matrix.cons_val_zero]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- `(df ∧ σ)(a, b) = ⟪a, grad f⟫ ⟪σ♯, b⟫ - ⟪b, grad f⟫ ⟪σ♯, a⟫` for a smooth one-form `σ`. -/
private theorem extDerivWedgeₗ_one_apply (f : C^∞⟮I, M; ℝ⟯) (σ : SmoothForm I M ℝ 1) (y : M)
    (a b : TangentSpace I y) :
    (extDerivWedgeₗ f 1 σ).val y ![a, b] =
      ⟪a, Manifold.mgradient I f y⟫ * ⟪RoughForm.metricDual σ.val y, b⟫ -
        ⟪b, Manifold.mgradient I f y⟫ * ⟪RoughForm.metricDual σ.val y, a⟫ := by
  have hdf : mvfderiv I f y = innerSL ℝ (Manifold.mgradient I f y) := by
    ext w
    rw [innerSL_apply_apply, Manifold.inner_mgradient]
  rw [extDerivWedgeₗ_apply, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    ← ContinuousAlternatingMap.wedge_def, mextDeriv_ofFunction, hdf,
    ofSubsingleton_innerSL_wedge_apply]
  have hv : (![a, b] ∘ Fin.cast (Nat.add_comm 1 1)) ∘ Fin.cast (Nat.add_comm 1 1) = ![a, b] := by
    funext i; fin_cases i <;> rfl
  rw [hv, wedgeCovector_one_apply, RoughForm.inner_metricDual, RoughForm.inner_metricDual]

/-- `d(ι_(grad f) σ)(v) = ⟪∇_v σ♯, grad f⟫ + ⟪σ♯, ∇_v grad f⟫`, since the Levi-Civita
connection is metric. -/
private theorem mextDerivₗ_gradInteriorₗ_zero_apply (f : C^∞⟮I, M; ℝ⟯) (σ : SmoothForm I M ℝ 1)
    (x : M) (v : TangentSpace I x) :
    (mextDerivₗ I 0 (gradInteriorₗ f 0 σ)).val x ![v] =
      ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x v, Manifold.mgradient I f x⟫ +
        ⟪RoughForm.metricDual σ.val x,
          leviCivitaConnection I M (Manifold.mgradient I f) x v⟫ := by
  set Y := RoughForm.metricDual σ.val
  set G := Manifold.mgradient I f
  have hY : MDiffAt (T% Y) x := σ.mdifferentiableAt_metricDual x
  have hG : MDiffAt (T% G) x :=
    Manifold.mdifferentiable_mgradient (f.contMDiff.of_le (by simp)) x
  -- `ι_(grad f) σ` is the function `⟪σ♯, grad f⟫`.
  have h : (gradInteriorₗ f 0 σ).val = RoughForm.ofFunction I (fun y ↦ ⟪Y y, G y⟫) := by
    funext y
    ext w
    rw [coe_gradInteriorₗ, RoughForm.interior_apply, RoughForm.ofFunction_apply,
      Subsingleton.elim w ![], ← RoughForm.inner_metricDual]
  rw [mextDerivₗ_apply, h, mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply]
  exact (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (fun _ ↦ v) hY hG

/-- **The Leibniz rule for `∇(df ∧ σ)`**: `(∇_u (df ∧ σ))(a, b)` is
`⟪a, ∇_u grad f⟫ ⟪σ♯, b⟫ + ⟪a, grad f⟫ ⟪∇_u σ♯, b⟫ - ⟪b, ∇_u grad f⟫ ⟪σ♯, a⟫ -
⟪b, grad f⟫ ⟪∇_u σ♯, a⟫`. -/
private theorem leviCivitaConnection_extDerivWedgeₗ_one_apply (f : C^∞⟮I, M; ℝ⟯)
    (σ : SmoothForm I M ℝ 1) (x : M) (u a b : TangentSpace I x) :
    (leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ)
        (extDerivWedgeₗ f 1 σ).val x u ![a, b] =
      ⟪a, leviCivitaConnection I M (Manifold.mgradient I f) x u⟫ *
          ⟪RoughForm.metricDual σ.val x, b⟫ +
        ⟪a, Manifold.mgradient I f x⟫ *
          ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x u, b⟫ -
        ⟪b, leviCivitaConnection I M (Manifold.mgradient I f) x u⟫ *
          ⟪RoughForm.metricDual σ.val x, a⟫ -
        ⟪b, Manifold.mgradient I f x⟫ *
          ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x u, a⟫ := by
  set Y := RoughForm.metricDual σ.val
  set G := Manifold.mgradient I f
  set F := extDerivWedgeₗ f 1 σ
  set A := FiberBundle.extend E a
  set B := FiberBundle.extend E b
  have hAx : A x = a := FiberBundle.extend_apply_self _ _
  have hBx : B x = b := FiberBundle.extend_apply_self _ _
  have hA : MDiffAt (T% A) x := mdifferentiableAt_extend I E a
  have hB : MDiffAt (T% B) x := mdifferentiableAt_extend I E b
  have hY : MDiffAt (T% Y) x := σ.mdifferentiableAt_metricDual x
  have hG : MDiffAt (T% G) x :=
    Manifold.mdifferentiable_mgradient (f.contMDiff.of_le (by simp)) x
  have hF : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (F.val y)) x :=
    ((isSmoothForm_def ∞ F.val).mp F.isSmoothForm x).mdifferentiableAt (by simp)
  -- Differentiate `F(A, B) = ⟪A, G⟫ ⟪Y, B⟫ - ⟪B, G⟫ ⟪Y, A⟫` for extensions `A`, `B` of `a`, `b`.
  have hC := (leviCivitaConnection I M).continuousAlternatingMap_apply (trivial ℝ) hF
    (s := ![A, B]) (fun i ↦ by fin_cases i <;> assumption) u
  have htuple (y : M) : (fun i ↦ ![A, B] i y) = ![A y, B y] := by
    funext i; fin_cases i <;> rfl
  have h₀ (c : TangentSpace I x) : Function.update ![A x, B x] 0 c = ![c, B x] := by
    funext i; fin_cases i <;> rfl
  have h₁ (c : TangentSpace I x) : Function.update ![A x, B x] 1 c = ![A x, c] := by
    funext i; fin_cases i <;> rfl
  simp only [htuple, Fin.sum_univ_two, trivial_apply, h₀, h₁, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hC
  have hfun : (fun y ↦ F.val y ![A y, B y]) =
      fun y ↦ ⟪A y, G y⟫ * ⟪Y y, B y⟫ - ⟪B y, G y⟫ * ⟪Y y, A y⟫ :=
    funext fun y ↦ extDerivWedgeₗ_one_apply f σ y (A y) (B y)
  have hm := isMetricCompatible_leviCivitaConnection I (M := M)
  have hAG : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ ⟪A y, G y⟫) x :=
    MDifferentiableAt.inner_bundle (F := E) (E := fun y : M ↦ TangentSpace I y) hA hG
  have hBG : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ ⟪B y, G y⟫) x :=
    MDifferentiableAt.inner_bundle (F := E) (E := fun y : M ↦ TangentSpace I y) hB hG
  have hYA : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ ⟪Y y, A y⟫) x :=
    MDifferentiableAt.inner_bundle (F := E) (E := fun y : M ↦ TangentSpace I y) hY hA
  have hYB : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ ⟪Y y, B y⟫) x :=
    MDifferentiableAt.inner_bundle (F := E) (E := fun y : M ↦ TangentSpace I y) hY hB
  have hAGYB : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ ⟪A y, G y⟫ * ⟪Y y, B y⟫) x := hAG.mul hYB
  have hBGYA : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ ⟪B y, G y⟫ * ⟪Y y, A y⟫) x := hBG.mul hYA
  rw [hfun, mvfderiv_fun_sub hAGYB hBGYA, mvfderiv_fun_mul hAG hYB,
    mvfderiv_fun_mul hBG hYA] at hC
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
    hm.mvfderiv_inner_eq (fun _ ↦ u) hA hG, hm.mvfderiv_inner_eq (fun _ ↦ u) hB hG,
    hm.mvfderiv_inner_eq (fun _ ↦ u) hY hA, hm.mvfderiv_inner_eq (fun _ ↦ u) hY hB] at hC
  -- The derivatives of the extensions cancel.
  simp only [F, extDerivWedgeₗ_one_apply, hAx, hBx] at hC
  linear_combination hC

/-- `d^*(df ∧ σ)(v) = -∑ᵢ (∇_{eᵢ} (df ∧ σ))(eᵢ, v)`, written out with the Leibniz rule. -/
private theorem codifferential_extDerivWedgeₗ_one_apply [T2Space M]
    (o : Manifold.Orientation I M (Fin m)) (hkl : 1 + 1 + l = m) (f : C^∞⟮I, M; ℝ⟯)
    (σ : SmoothForm I M ℝ 1) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    (codifferential o hkl (extDerivWedgeₗ f 1 σ)).val x ![v] =
      -∑ i, (⟪b i, leviCivitaConnection I M (Manifold.mgradient I f) x (b i)⟫ *
          ⟪RoughForm.metricDual σ.val x, v⟫ +
        ⟪b i, Manifold.mgradient I f x⟫ *
          ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x (b i), v⟫ -
        ⟪v, leviCivitaConnection I M (Manifold.mgradient I f) x (b i)⟫ *
          ⟪RoughForm.metricDual σ.val x, b i⟫ -
        ⟪v, Manifold.mgradient I f x⟫ *
          ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x (b i), b i⟫) := by
  rw [codifferential_apply_eq_neg_sum_leviCivitaConnection o hkl _ x b v]
  simp only [leviCivitaConnection_extDerivWedgeₗ_one_apply]

end SmoothForm

variable [T2Space M]

/-- The Hessian term on one-forms in dimension at least two, where one-forms are not of top
degree. -/
private theorem wittenHessianTerm_apply_one_of_lt (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (hkl : 0 + 1 + (l + 1) = m) (σ : SmoothForm I M ℝ 1) (x : M)
    (v : TangentSpace I x) :
    (wittenHessianTerm o f hkl σ).val x ![v] =
      2 * Manifold.hessian I f x (RoughForm.metricDual σ.val x) v -
        Manifold.laplaceBeltrami I f x * σ.val x ![v] := by
  set Y := RoughForm.metricDual σ.val
  set G := Manifold.mgradient I f
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hkl' : 0 + 1 + 1 + l = m := by omega
  -- `K_f σ = (ι_G dσ + d(ι_G σ)) + (d^*(df ∧ σ) + df ∧ d^*σ)`; compute each term at `v`.
  rw [wittenHessianTerm_def, LinearMap.add_apply,
    SmoothForm.laplacian_add_one_add_one _ _ hkl hkl',
    SmoothForm.laplacian_add_one_add_one _ _ hkl hkl']
  simp only [Submodule.coe_add, Pi.add_apply, add_apply, SmoothForm.coe_gradInteriorₗ,
    RoughForm.interior_apply]
  -- The degrees `0 + 1` of the Laplacian are the degree `1` of the lemmas.
  erw [SmoothForm.mextDerivₗ_one_apply_eq_inner_leviCivitaConnection,
    SmoothForm.mextDerivₗ_gradInteriorₗ_zero_apply,
    SmoothForm.codifferential_extDerivWedgeₗ_one_apply o (by omega : 1 + 1 + l = m) f σ x b v,
    SmoothForm.extDerivWedgeₗ_zero_apply,
    SmoothForm.codifferential_apply_eq_neg_divergence_metricDual]
  set DY := leviCivitaConnection I M Y x
  set DG := leviCivitaConnection I M G x
  -- The four traces in `d^*(df ∧ σ)`.
  have s₁ : ∑ i, ⟪b i, DG (b i)⟫ = Manifold.laplaceBeltrami I f x := by
    rw [Manifold.laplaceBeltrami_def, Manifold.divergence_eq_sum_inner I _ x b]
    simp only [real_inner_comm, DG, G]
  have s₂ : ∑ i, ⟪b i, G x⟫ * ⟪DY (b i), v⟫ = ⟪DY (G x), v⟫ :=
    sum_inner_mul_inner_apply b DY (G x) v
  have s₃ : ∑ i, ⟪v, DG (b i)⟫ * ⟪Y x, b i⟫ = Manifold.hessian I f x (Y x) v := by
    rw [I.hessian_eq_inner_leviCivitaConnection_mgradient,
      ← sum_inner_mul_inner_apply b DG (Y x) v]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm v, real_inner_comm (Y x), mul_comm]
  have s₄ : ∑ i, ⟪DY (b i), b i⟫ = Manifold.divergence I Y x :=
    (Manifold.divergence_eq_sum_inner I Y x b).symm
  have h₅ : ⟪Y x, DG v⟫ = Manifold.hessian I f x (Y x) v := by
    rw [Manifold.hessian_symm x (f.contMDiff.contMDiffAt.of_le (by simp)),
      I.hessian_eq_inner_leviCivitaConnection_mgradient, real_inner_comm]
  have h₆ : σ.val x ![v] = ⟪Y x, v⟫ := (RoughForm.inner_metricDual v).symm
  have hsum : ∑ i, (⟪b i, DG (b i)⟫ * ⟪Y x, v⟫ + ⟪b i, G x⟫ * ⟪DY (b i), v⟫ -
      ⟪v, DG (b i)⟫ * ⟪Y x, b i⟫ - ⟪v, G x⟫ * ⟪DY (b i), b i⟫) =
      (∑ i, ⟪b i, DG (b i)⟫) * ⟪Y x, v⟫ + ∑ i, ⟪b i, G x⟫ * ⟪DY (b i), v⟫ -
        ∑ i, ⟪v, DG (b i)⟫ * ⟪Y x, b i⟫ - ⟪v, G x⟫ * ∑ i, ⟪DY (b i), b i⟫ := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  -- The derivatives of `Y` cancel.
  rw [hsum, s₁, s₂, s₃, s₄, h₅, h₆, real_inner_comm v (G x)]
  ring

omit [T2Space M] in
/-- The Hessian term on one-forms in dimension one, where one-forms are of top degree: there
`K_f α = (div grad f) α`, and `Hess f(α♯, v) = (div grad f) ⟪α♯, v⟫`. -/
private theorem wittenHessianTerm_apply_one_of_eq (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (hkl : 0 + 1 + 0 = m) (σ : SmoothForm I M ℝ 1) (x : M)
    (v : TangentSpace I x) :
    (wittenHessianTerm o f hkl σ).val x ![v] =
      2 * Manifold.hessian I f x (RoughForm.metricDual σ.val x) v -
        Manifold.laplaceBeltrami I f x * σ.val x ![v] := by
  set Y := RoughForm.metricDual σ.val x
  -- In the top degree `K_f σ = -(Δf) σ = (div grad f) σ`.
  have hΔ := congrFun (SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami o (zero_add m)
    (SmoothForm.ofFunction f)) x
  rw [SmoothForm.ofFunction_apply_zero] at hΔ
  rw [wittenHessianTerm_apply_top o f hkl (zero_add m) σ x, smul_apply, smul_eq_mul, hΔ,
    RoughForm.ofFunction_apply, Pi.neg_apply, neg_neg, ← RoughForm.inner_metricDual]
  -- In a unit basis `e` of the tangent line, `Y = ⟪e, Y⟫ e`, `v = ⟪e, v⟫ e` and
  -- `div grad f = Hess f(e, e)`.
  have hm : Module.finrank ℝ (TangentSpace I x) = 1 :=
    (o.fact_finrank_tangentSpace x).out.trans (by omega)
  set b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hm)
  have hY : Y = ⟪b 0, Y⟫ • b 0 := by simpa using (b.sum_repr' Y).symm
  have hv : v = ⟪b 0, v⟫ • b 0 := by simpa using (b.sum_repr' v).symm
  have hΔb : Manifold.laplaceBeltrami I f x = Manifold.hessian I f x (b 0) (b 0) := by
    rw [Manifold.laplaceBeltrami_def, Manifold.divergence_eq_sum_inner I _ x b,
      Fin.sum_univ_one, I.hessian_eq_inner_leviCivitaConnection_mgradient]
  have hYv : ⟪Y, v⟫ = ⟪b 0, Y⟫ * ⟪b 0, v⟫ := by
    conv_lhs => rw [hY, hv]
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]
    simp
  rw [hΔb, hYv, hY, hv, Manifold.hessian_smul_left, Manifold.hessian_smul_right]
  simp only [inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]
  ring

/-- **The Hessian term on one-forms**: for a smooth one-form `α` with metric dual `α♯` on an
oriented Riemannian manifold of positive dimension,

`(K_f α)(v) = 2 Hess f(α♯, v) - (div grad f) α(v)`,

that is `K_f α = 2 Hess f(α♯, ·) + (Δf) α` for the Hodge Laplacian `Δf = -div grad f`. In
dimension one, where one-forms are of top degree, this is `K_f α = (div grad f) α`
(`TauCeti.wittenHessianTerm_apply_top`). -/
theorem wittenHessianTerm_apply_one (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : 0 + 1 + l = m) (σ : SmoothForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    (wittenHessianTerm o f hkl σ).val x ![v] =
      2 * Manifold.hessian I f x (RoughForm.metricDual σ.val x) v -
        Manifold.laplaceBeltrami I f x * σ.val x ![v] := by
  rcases l with _ | l
  · exact wittenHessianTerm_apply_one_of_eq o f hkl σ x v
  · exact wittenHessianTerm_apply_one_of_lt o f hkl σ x v

/-- **Witten's frame formula on one-forms**: on an oriented Riemannian manifold of positive
dimension, in every orthonormal basis `(eᵢ)` of the tangent space at `x`, the Hessian term acts on
one-forms by

`K_f(x) a = ∑_{i,j} Hess f(eᵢ, eⱼ) [eⁱ ∧ ·, ι_{eⱼ}] a`,

where `[eⁱ ∧ ·, ι_{eⱼ}] a = eⁱ ∧ ι_{eⱼ} a - ι_{eⱼ} (eⁱ ∧ a)`. This is the formula of
`TauCeti.wittenHessianEnd_model_apply` in degree one, for an arbitrary metric. -/
theorem wittenHessianEnd_one_apply (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : 0 + 1 + l = m) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (a : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    wittenHessianEnd o f hkl x a =
      ∑ i, ∑ j, Manifold.hessian I f x (b i) (b j) •
        (wedgeCovector (b i) 0 (a.curryLeft (b j)) -
          (wedgeCovector (b i) 1 a).curryLeft (b j)) := by
  obtain ⟨σ, rfl⟩ := SmoothForm.exists_val_eq (k := 1) x a
  ext w
  have hw : w = ![w 0] := funext fun i ↦ by fin_cases i; rfl
  set v := w 0
  rw [← wittenHessianTerm_apply_eq_wittenHessianEnd, hw, wittenHessianTerm_apply_one]
  simp only [sum_apply, smul_apply, sub_apply, smul_eq_mul,
    ContinuousAlternatingMap.curryLeft_apply_apply, wedgeCovector_zero_curryLeft_apply,
    wedgeCovector_one_apply, ← RoughForm.inner_metricDual, ← I.hessianForm_apply]
  set Y := RoughForm.metricDual σ.val x
  set H := I.hessianForm f x
  -- `[eⁱ ∧ ·, ι_{eⱼ}] a = 2 a(eⱼ) eⁱ - δᵢⱼ a`; sum the two parts separately.
  have e₁ : ∑ i, ∑ j, H (b i) (b j) * (⟪v, b i⟫ * ⟪Y, b j⟫) = H Y v := by
    have h (i : ι) : ∑ j, H (b i) (b j) * (⟪v, b i⟫ * ⟪Y, b j⟫) = ⟪b i, v⟫ * H.flip Y (b i) := by
      rw [ContinuousLinearMap.flip_apply, ← sum_inner_mul_apply b (H (b i)) Y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm v, real_inner_comm Y]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ h i, sum_inner_mul_apply, ContinuousLinearMap.flip_apply,
      I.hessianForm_apply, I.hessianForm_apply,
      Manifold.hessian_symm x (f.contMDiff.contMDiffAt.of_le (by simp))]
  have e₂ : ∑ i, ∑ j, H (b i) (b j) * ⟪b j, b i⟫ = Manifold.laplaceBeltrami I f x := by
    classical
    simp only [b.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [Manifold.laplaceBeltrami_def, Manifold.divergence_eq_sum_inner I _ x b]
    simp only [H, I.hessianForm_apply, I.hessian_eq_inner_leviCivitaConnection_mgradient]
  have hR : ∑ i, ∑ j, H (b i) (b j) * (⟪v, b i⟫ * ⟪Y, b j⟫ -
      (⟪b j, b i⟫ * ⟪Y, v⟫ - ⟪v, b i⟫ * ⟪Y, b j⟫)) =
      2 * ∑ i, ∑ j, H (b i) (b j) * (⟪v, b i⟫ * ⟪Y, b j⟫) -
        (∑ i, ∑ j, H (b i) (b j) * ⟪b j, b i⟫) * ⟪Y, v⟫ := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hR, e₁, e₂]

end TauCeti
