/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The codifferential through the Levi-Civita connection

On an oriented Riemannian manifold `M`, the codifferential `d* = ± ⋆ d ⋆` of smooth forms
(`TauCeti.SmoothForm.codifferential`) is the negative trace of the Levi-Civita covariant
derivative: for a smooth `(k + 1)`-form `β`, at every point `x`, in every orthonormal basis `(eᵢ)`
of `TₓM` and for all tangent vectors `v₁, …, vₖ`,

`(d*β)(v₁, …, vₖ) = -∑ᵢ (∇_{eᵢ} β)(eᵢ, v₁, …, vₖ)`

(`TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_leviCivitaConnection`), where `∇β` is the
covariant derivative of `β` for the connection induced by the Levi-Civita connection on the bundle
of `(k + 1)`-forms. This is the expression `d* = -∑ᵢ ι_{eᵢ} ∇_{eᵢ}` of the codifferential of Hodge
theory in an orthonormal frame, through which the Witten Laplacian and the Bochner and Weitzenböck
formulas are expanded. On flat space it is `Orientation.codifferential_eq_neg_sum_curryLeft`.

The proof is by induction on the degree and uses no local coordinates.

* In degree one, `d*σ = -div σ♯`
  (`TauCeti.SmoothForm.codifferential_apply_eq_neg_divergence_metricDual`) and the Levi-Civita
  connection is metric, so `(∇_u σ)(w) = ⟪∇_u σ♯, w⟫`.
* Let `σ` be a closed one-form with metric dual `Y = σ♯`. Pointwise `⋆(ι_Y β) = ± σ ∧ ⋆β`
  (`Orientation.wedgeCovector_formHodgeStar`), so the Leibniz rule and `dσ = 0` give
  `d⋆(ι_Y β) = ∓ σ ∧ d⋆β`, which is `± ⋆(ι_Y d*β)`. Keeping track of the signs,
  `d*(ι_Y β) = -ι_Y d*β`: the codifferential anticommutes with the contraction by `Y`.
* The covariant derivative of `ι_Y β` is `(∇_u β)(Y, ·) + β(∇_u Y, ·)`. Since `∇` is torsion free
  and `dσ = 0`, the endomorphism `∇Y` of `TₓM` is symmetric
  (`TauCeti.SmoothForm.mextDerivₗ_one_apply_eq_inner_leviCivitaConnection`), so the trace
  `∑ᵢ β(∇_{eᵢ} Y, eᵢ, ·)` of the second term against the alternating form `β` vanishes.

Every tangent vector at `x` is the value of the metric dual of an exact one-form `df`
(`TauCeti.exists_contMDiffMap_mvfderiv_eq`), so the formula for `β` in degree `k + 2`, evaluated
on `(Y x, v₁, …, vₖ)`, follows from the formula for the `(k + 1)`-form `ι_Y β`.

## Main results

* `TauCeti.SmoothForm.inner_leviCivitaConnection_metricDual`: the Levi-Civita derivative of the
  metric dual of a one-form `σ` is the metric dual of the covariant derivative of `σ`.
* `TauCeti.SmoothForm.mextDerivₗ_one_apply_eq_inner_leviCivitaConnection`: the exterior derivative
  of a one-form is `dσ(u, w) = ⟪∇_u σ♯, w⟫ - ⟪∇_w σ♯, u⟫`.
* `TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_leviCivitaConnection`: the codifferential
  of a form of any positive degree is `(d*β)(v) = -∑ᵢ (∇_{eᵢ} β)(eᵢ, v)`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press (1989),
  Chapter II (the operators `d = ∑ⱼ eⱼ ∧ ∇_{eⱼ}` and `d* = -∑ⱼ eⱼ ⌟ ∇_{eⱼ}` on the exterior
  bundle).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2 (the codifferential).
-/

public section

noncomputable section

open Bundle FiberBundle CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

namespace SmoothForm

/-- **The Levi-Civita derivative of a metric dual**: for a smooth one-form `σ` with metric dual
`σ♯`, `⟪∇_u σ♯, w⟫ = (∇_u σ)(w)`, where `∇σ` is the covariant derivative of `σ` as a section of
the cotangent bundle, for the connection induced by the Levi-Civita connection. -/
theorem inner_leviCivitaConnection_metricDual (σ : SmoothForm I M ℝ 1) (x : M)
    (u w : TangentSpace I x) :
    ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x u, w⟫ =
      (leviCivitaConnection I M).hom (trivial ℝ) (degreeOneEquiv σ) x u w := by
  have hY := σ.mdifferentiableAt_metricDual x
  have hσ : ⇑(degreeOneEquiv σ) = fun y ↦ innerSL ℝ (RoughForm.metricDual σ.val y) := by
    funext y
    ext a
    rw [innerSL_apply_apply, RoughForm.inner_metricDual, degreeOneEquiv_apply_apply_vec]
  rw [hσ, (isMetricCompatible_leviCivitaConnection I).hom_trivial_innerSL hY u,
    innerSL_apply_apply]

/-- **The exterior derivative of a one-form through the Levi-Civita connection**: for a smooth
one-form `σ` with metric dual `σ♯`, `dσ(u, w) = ⟪∇_u σ♯, w⟫ - ⟪∇_w σ♯, u⟫`. -/
theorem mextDerivₗ_one_apply_eq_inner_leviCivitaConnection (σ : SmoothForm I M ℝ 1) (x : M)
    (u w : TangentSpace I x) :
    (mextDerivₗ I 1 σ).val x ![u, w] =
      ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x u, w⟫ -
        ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x w, u⟫ := by
  set Y := RoughForm.metricDual σ.val
  have hσ : σ.val = fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ
      (0 : Fin 1) (innerSL ℝ (Y y)) :=
    funext fun y ↦ RoughForm.apply_eq_ofSubsingleton_innerSL_metricDual (α := σ.val)
  have hY : MDiffAt (T% Y) x := σ.mdifferentiableAt_metricDual x
  -- `dσ` is the alternation of `∇σ`, and `∇σ` is `u ↦ ⟪∇_u σ♯, ·⟫`.
  rw [mextDerivₗ_apply, hσ,
    (leviCivitaConnection I M).mextDeriv_ofSubsingleton_of_torsion_eq_zero
      (by rw [torsion_leviCivitaConnection_eq_zero]; rfl) (MDifferentiableAt.innerSL_bundle hY),
    (isMetricCompatible_leviCivitaConnection I).hom_trivial_innerSL hY,
    (isMetricCompatible_leviCivitaConnection I).hom_trivial_innerSL hY]
  simp only [innerSL_apply_apply]

/-- The contraction `ι_{σ♯} β` of a smooth form with the metric dual of a smooth one-form. -/
private noncomputable def interiorMetricDual {k : ℕ} (β : SmoothForm I M ℝ (k + 1))
    (σ : SmoothForm I M ℝ 1) : SmoothForm I M ℝ k :=
  ⟨RoughForm.interior (RoughForm.metricDual σ.val) β.val,
    (β.isSmoothForm.interior σ.contMDiff_metricDual).mem_smoothBundleForms⟩

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pointwise `σ ∧ ⋆η = (-1) ^ j ⋆(ι_{σ♯} η)` for a `(j + 1)`-form `η`. -/
private theorem wedge_hodgeStar_eq_hodgeStar_interior {j l m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hjl : j + 1 + l = m) (hjl' : j + (1 + l) = m)
    (σ : RoughForm I M ℝ 1) (η : RoughForm I M ℝ (j + 1)) :
    RoughForm.wedge σ (RoughForm.hodgeStar o hjl η) =
      (-1 : ℝ) ^ j • RoughForm.hodgeStar o hjl' (RoughForm.interior σ.metricDual η) := by
  funext y
  let := o.fact_finrank_tangentSpace y
  ext v
  have hval : ContinuousAlternatingMap.curryLeftFlipL (RoughForm.metricDual σ y) (η y) =
      RoughForm.interior σ.metricDual η y := by
    ext a
    rw [ContinuousAlternatingMap.curryLeftFlipL_apply_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, RoughForm.interior_apply]
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def,
    RoughForm.apply_eq_ofSubsingleton_innerSL_metricDual (α := σ),
    ofSubsingleton_innerSL_wedge_apply, RoughForm.hodgeStar_apply,
    (o.orientationAt y).wedgeCovector_formHodgeStar _ _
      (by rw [(o.fact_finrank_tangentSpace y).out]; omega), hval,
    _root_.smul_apply, Orientation.formHodgeStar_apply_comp_cast, Pi.smul_apply,
    _root_.smul_apply, RoughForm.hodgeStar_apply]

/-- If `A` is symmetric, `∑ᵢ α(A eᵢ, eᵢ, w) = 0` for an alternating form `α` and an orthonormal
basis `(eᵢ)`. -/
private theorem sum_apply_vecCons_eq_zero_of_symm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {k : ℕ} (α : V [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ) (A : V → V)
    (hA : ∀ u w, ⟪A u, w⟫ = ⟪A w, u⟫) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (w : Fin k → V) :
    ∑ i, α (Matrix.vecCons (A (b i)) (Matrix.vecCons (b i) w)) = 0 := by
  have h (i : ι) : α (Matrix.vecCons (A (b i)) (Matrix.vecCons (b i) w)) =
      ∑ j, ⟪A (b i), b j⟫ * α (Matrix.vecCons (b j) (Matrix.vecCons (b i) w)) := by
    conv_lhs => rw [← b.sum_repr' (A (b i)), ← ContinuousAlternatingMap.curryLeft_apply_apply]
    simp [map_sum, map_smul, real_inner_comm]
  simp only [h]
  have hS := Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := Finset.univ)
    (f := fun i j ↦ ⟪A (b i), b j⟫ * α (Matrix.vecCons (b j) (Matrix.vecCons (b i) w)))
  have hneg : ∑ j, ∑ i, ⟪A (b i), b j⟫ * α (Matrix.vecCons (b j) (Matrix.vecCons (b i) w)) =
      -∑ i, ∑ j, ⟪A (b i), b j⟫ * α (Matrix.vecCons (b j) (Matrix.vecCons (b i) w)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA, ← mul_neg]
    congr 1
    simpa using α.map_swap (Matrix.vecCons (b i) (Matrix.vecCons (b j) w)) (i := 0) (j := 1)
      Fin.zero_ne_one
  linarith

/-- The Levi-Civita derivative of a one-form, evaluated on a vector, is the inner product with the
derivative of its metric dual: `(∇_u σ)(w) = ⟪∇_u σ♯, w⟫`. -/
private theorem leviCivitaConnection_one_apply (σ : SmoothForm I M ℝ 1) (x : M)
    (u w : TangentSpace I x) :
    (leviCivitaConnection I M).continuousAlternatingMap (Fin 1) (trivial ℝ) σ.val x u ![w] =
      ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x u, w⟫ := by
  set W := FiberBundle.extend E w
  have hWx : W x = w := FiberBundle.extend_apply_self _ _
  have hY : MDiffAt (T% (RoughForm.metricDual σ.val)) x := σ.mdifferentiableAt_metricDual x
  have hWd : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (σ.val y)) x :=
    ((isSmoothForm_def ∞ σ.val).mp σ.isSmoothForm x).mdifferentiableAt (by simp)
  have hC := (leviCivitaConnection I M).continuousAlternatingMap_apply (trivial ℝ) hσ
    (s := ![W]) (fun i ↦ by fin_cases i; exact hWd) u
  have htuple (y : M) : (fun i ↦ ![W] i y) = ![W y] := by
    funext i; fin_cases i; rfl
  have hval (y : M) : σ.val y ![W y] = ⟪RoughForm.metricDual σ.val y, W y⟫ :=
    (RoughForm.inner_metricDual _).symm
  simp only [htuple, hval, Fin.sum_univ_one, trivial_apply, hWx, Matrix.cons_val_zero] at hC
  have hup : Function.update ![w] 0 (leviCivitaConnection I M W x u) =
      ![leviCivitaConnection I M W x u] := by
    funext i; fin_cases i; rfl
  rw [hC, hup, ← RoughForm.inner_metricDual,
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (fun _ ↦ u) hY hWd]
  beta_reduce
  rw [hWx]
  ring

/-- **The Leibniz rule for `∇(ι_{σ♯} β)`**:
`(∇_u (ι_{σ♯} β))(w) = (∇_u β)(σ♯, w) + β(∇_u σ♯, w)`. -/
private theorem leviCivitaConnection_interiorMetricDual_apply {k : ℕ}
    (β : SmoothForm I M ℝ (k + 1)) (σ : SmoothForm I M ℝ 1) (x : M) (u : TangentSpace I x)
    (w : Fin k → TangentSpace I x) :
    (leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial ℝ)
        (interiorMetricDual β σ).val x u w =
      (leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) β.val x u
          (Matrix.vecCons (RoughForm.metricDual σ.val x) w) +
        β.val x (Matrix.vecCons (leviCivitaConnection I M (RoughForm.metricDual σ.val) x u) w) := by
  set Y := RoughForm.metricDual σ.val
  set W : Fin k → Π y : M, TangentSpace I y := fun j ↦ FiberBundle.extend E (w j)
  have hWx : (fun j ↦ W j x) = w := funext fun j ↦ FiberBundle.extend_apply_self _ _
  have hY : MDiffAt (T% Y) x := σ.mdifferentiableAt_metricDual x
  have hWd (j : Fin k) : MDiffAt (T% (W j)) x := mdifferentiableAt_extend I E (w j)
  have hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) y (β.val y)) x :=
    ((isSmoothForm_def ∞ β.val).mp β.isSmoothForm x).mdifferentiableAt (by simp)
  have hι : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y ((interiorMetricDual β σ).val y)) x :=
    (((isSmoothForm_def ∞ _).mp (interiorMetricDual β σ).isSmoothForm) x).mdifferentiableAt
      (by simp)
  have hs : ∀ i, MDiffAt (T% (Matrix.vecCons Y W i)) x := fun i ↦ by
    cases i using Fin.cases with
    | zero => simpa using hY
    | succ j => simpa using hWd j
  have hC₁ := (leviCivitaConnection I M).continuousAlternatingMap_apply (trivial ℝ) hι
    (s := W) hWd u
  have hC₂ := (leviCivitaConnection I M).continuousAlternatingMap_apply (trivial ℝ) hβ
    (s := Matrix.vecCons Y W) hs u
  have htuple (y : M) : (fun i ↦ Matrix.vecCons Y W i y) =
      Matrix.vecCons (Y y) (fun j ↦ W j y) := by
    funext i
    cases i using Fin.cases <;> simp
  have hfun : (fun y ↦ (interiorMetricDual β σ).val y (fun j ↦ W j y)) =
      fun y ↦ β.val y (fun i ↦ Matrix.vecCons Y W i y) := by
    funext y
    rw [htuple]
    exact RoughForm.interior_apply _ _ _ _
  rw [htuple, hWx] at hC₂
  rw [hWx, hfun] at hC₁
  rw [Fin.sum_univ_succ] at hC₂
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at hC₂
  have hup₀ : Function.update (Matrix.vecCons (Y x) w) 0 (leviCivitaConnection I M Y x u) =
      Matrix.vecCons (leviCivitaConnection I M Y x u) w := by
    rw [Matrix.vecCons, Matrix.vecCons, Fin.update_cons_zero]
  have hup (j : Fin k) (c : TangentSpace I x) :
      Function.update (Matrix.vecCons (Y x) w) j.succ c =
        Matrix.vecCons (Y x) (Function.update w j c) := by
    rw [Matrix.vecCons, Matrix.vecCons, Fin.cons_update]
  simp only [hup₀, hup] at hC₂
  have hι' (j : Fin k) : (interiorMetricDual β σ).val x
      (Function.update w j (leviCivitaConnection I M (W j) x u)) =
      β.val x (Matrix.vecCons (Y x) (Function.update w j (leviCivitaConnection I M (W j) x u))) :=
    RoughForm.interior_apply _ _ _ _
  simp only [hι'] at hC₁
  linarith

/-- The sign in `codifferential_interiorMetricDual_apply`. -/
private theorem neg_one_pow_mul_neg_one_pow_mul_neg_one_pow (k l : ℕ) :
    (-1 : ℝ) ^ ((k + 1 + 1 + l) * (k + 2) + 1) * ((-1) ^ k * (-1) ^ (k * (1 + l + 1))) = -1 := by
  rw [← pow_add, ← pow_add]
  refine Odd.neg_one_pow ?_
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' l with ⟨r, rfl | rfl⟩ <;>
    · rw [Nat.odd_iff]
      ring_nf
      omega

/-- **The codifferential anticommutes with the contraction by the metric dual of a closed
one-form**: if `dσ = 0`, then `d*(ι_{σ♯} β) = -ι_{σ♯} (d*β)`. -/
private theorem codifferential_interiorMetricDual_apply {k l m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + 1 + l = m)
    (hkl' : k + 1 + (1 + l) = m) (β : SmoothForm I M ℝ (k + 1 + 1)) (σ : SmoothForm I M ℝ 1)
    (hσ : mextDerivₗ I 1 σ = 0) (x : M) (w : Fin k → TangentSpace I x) :
    (codifferential o hkl' (interiorMetricDual β σ)).val x w =
      -(codifferential o hkl β).val x (Matrix.vecCons (RoughForm.metricDual σ.val x) w) := by
  have h₂ : k + 1 + (l + 1) = m := by omega
  have h₃ : k + (1 + l + 1) = m := by omega
  have h₄ : 1 + l + 1 + k = m := by omega
  -- `⋆(ι_{σ♯} β) = (-1) ^ (k + 1) σ ∧ ⋆β`.
  have hstar : RoughForm.hodgeStar o hkl' (interiorMetricDual β σ).val =
      (-1 : ℝ) ^ (k + 1) • RoughForm.wedge σ.val (RoughForm.hodgeStar o hkl β.val) := by
    rw [wedge_hodgeStar_eq_hodgeStar_interior o hkl hkl', smul_smul, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_smul]
    rfl
  -- `d⋆β = (-1) ^ k ⋆d*β`.
  have hd : mextDeriv (RoughForm.hodgeStar o hkl β.val) =
      (-1 : ℝ) ^ k • RoughForm.hodgeStar o h₂ (codifferential o hkl β).val := by
    have h := congrArg Subtype.val (hodgeStar_codifferential o hkl h₂ β)
    rw [coe_hodgeStar, SetLike.val_smul, mextDerivₗ_apply, coe_hodgeStar] at h
    rw [h, smul_smul, ← pow_add, show k + (k + 1 + 1) = 2 * (k + 1) by ring, pow_mul, neg_one_sq,
      one_pow, one_smul]
  have hσ' : mextDeriv σ.val = 0 := by
    simpa [mextDerivₗ_apply] using congrArg Subtype.val hσ
  have hσd : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (σ.val y)) x :=
    ((isSmoothForm_def ∞ σ.val).mp σ.isSmoothForm x).mdifferentiableAt (by simp)
  have hβd : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin l]→L[ℝ] ℝ) y (RoughForm.hodgeStar o hkl β.val y)) x := by
    simpa only [coe_hodgeStar] using
      ((isSmoothForm_def ∞ _).mp (hodgeStar o hkl β).isSmoothForm x).mdifferentiableAt (by simp)
  -- `d⋆(ι_{σ♯} β) = (-1) ^ k ⋆(ι_{σ♯} d*β)` at `x`, since `dσ = 0`.
  have hdx : mextDeriv (RoughForm.hodgeStar o hkl' (interiorMetricDual β σ).val) x =
      (-1 : ℝ) ^ k • RoughForm.hodgeStar o h₃
        (RoughForm.interior (RoughForm.metricDual σ.val) (codifferential o hkl β).val) x := by
    ext u
    rw [hstar, mextDeriv_smul, Pi.smul_apply, _root_.smul_apply,
      mextDeriv_wedge hσd hβd u, hσ', RoughForm.wedge_zero_left, hd, RoughForm.wedge_smul_right,
      wedge_hodgeStar_eq_hodgeStar_interior o h₂ (show k + (1 + (l + 1)) = m by omega)]
    simp only [Pi.zero_apply, FunLike.coe_zero, zero_add, Pi.smul_apply,
      _root_.smul_apply, smul_eq_mul, RoughForm.hodgeStar_apply]
    rcases Nat.even_or_odd k with hk | hk <;> simp [pow_succ, hk.neg_one_pow]
  have hss := congrFun (RoughForm.hodgeStar_hodgeStar o h₃ h₄
    (RoughForm.interior (RoughForm.metricDual σ.val) (codifferential o hkl β).val)) x
  simp only [RoughForm.hodgeStar_apply, Pi.smul_apply] at hss hdx
  rw [codifferential_apply o hkl' h₄]
  simp only [SetLike.val_smul, Pi.smul_apply, coe_hodgeStar, mextDerivₗ_apply,
    RoughForm.hodgeStar_apply]
  rw [hdx, map_smul, hss]
  simp only [smul_smul, _root_.smul_apply, RoughForm.interior_apply, smul_eq_mul]
  subst hkl
  rw [neg_one_pow_mul_neg_one_pow_mul_neg_one_pow, neg_one_mul]

/-- **The codifferential is the negative trace of the covariant derivative**: on an oriented
Riemannian manifold of dimension `k + 1 + l`, for a smooth `(k + 1)`-form `β`, a point `x`, an
orthonormal basis `(eᵢ)` of `TₓM` and tangent vectors `v`,

`(d*β)(v) = -∑ᵢ (∇_{eᵢ} β)(eᵢ, v)`,

where `∇β` is the covariant derivative of `β` for the connection induced by the Levi-Civita
connection on the bundle of `(k + 1)`-forms. -/
theorem codifferential_apply_eq_neg_sum_leviCivitaConnection [T2Space M] {k l m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1))
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : Fin k → TangentSpace I x) :
    (codifferential o hkl β).val x v =
      -∑ i, (leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) β.val x
        (b i) (Matrix.vecCons (b i) v) := by
  induction k generalizing l with
  | zero =>
    rw [show v = 0 from Subsingleton.elim _ _,
      codifferential_apply_eq_neg_divergence_metricDual o hkl β x,
      show (0 : Fin 0 → TangentSpace I x) = ![] from Subsingleton.elim _ _,
      Manifold.divergence_eq_sum_inner I _ x b]
    exact congrArg Neg.neg
      (Finset.sum_congr rfl fun i _ ↦ (leviCivitaConnection_one_apply β x (b i) (b i)).symm)
  | succ k ih =>
    -- The exact one-form `σ = df` with `σ♯ x = v 0` is closed, so `∇σ♯` is symmetric at `x`.
    obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) (F := ℝ) x 0
      (LinearMap.toContinuousLinearMap (innerSL ℝ (v 0)).toLinearMap)
    set σ : SmoothForm I M ℝ 1 := mextDerivₗ I 0 (ofFunction f)
    have hσ : mextDerivₗ I 1 σ = 0 := LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) _
    have hY : RoughForm.metricDual σ.val x = v 0 := by
      refine (RoughForm.eq_metricDual_iff.mpr fun w ↦ ?_).symm
      rw [mextDerivₗ_zero_apply, ofFunction_apply_zero, hf]
      rfl
    have hsymm (u w : TangentSpace I x) :
        ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x u, w⟫ =
          ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x w, u⟫ := by
      have h := mextDerivₗ_one_apply_eq_inner_leviCivitaConnection σ x u w
      rw [hσ] at h
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, FunLike.coe_zero] at h
      linarith
    have hv : v = Matrix.vecCons (RoughForm.metricDual σ.val x) (Fin.tail v) := by
      rw [hY]
      exact (Fin.cons_self_tail v).symm
    have h := codifferential_interiorMetricDual_apply o hkl (by omega) β σ hσ x (Fin.tail v)
    rw [ih (by omega), neg_inj] at h
    rw [hv, ← h]
    simp only [leviCivitaConnection_interiorMetricDual_apply, Finset.sum_add_distrib,
      sum_apply_vecCons_eq_zero_of_symm (β.val x) _ hsymm b, add_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa using ((leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1 + 1)) (trivial ℝ)
      β.val x (b i)).map_swap
        (Matrix.vecCons (b i) (Matrix.vecCons (RoughForm.metricDual σ.val x) (Fin.tail v)))
        (i := 0) (j := 1) Fin.zero_ne_one

end SmoothForm

end TauCeti
