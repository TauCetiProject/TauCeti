/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex.Lefschetz.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic

/-!
# Covariant differentiation of the Lefschetz operator

For a metric connection preserving the almost complex structure, wedging with the fundamental
form commutes with the induced connection on forms. We prove the product rule for real forms
by evaluating on fields with vanishing covariant derivative in one prescribed direction.
Such fields only need to be differentiable at the point, so a chart suffices.

## Main results

* `CovariantDerivative.continuousAlternatingMap_wedge`: the product rule for real forms.
* `CovariantDerivative.continuousAlternatingMap_lefschetz`: parallelism of the Lefschetz operator.
-/

public section

noncomputable section

open TauCeti Bundle FiberBundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private theorem mvfderiv_signed_sum_mul {ι : Type*} [Fintype ι] (c : ℝ) (s : ι → ℤˣ)
    {x : M} (u : TangentSpace I x) (f g : ι → M → ℝ)
    (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ) (f i) x)
    (hg : ∀ i, MDifferentiableAt I 𝓘(ℝ) (g i) x) :
    mvfderiv I (fun y ↦ c • ∑ i, s i • (f i y * g i y)) x u =
      c • ∑ i, s i • (mvfderiv I (f i) x u * g i x) +
        c • ∑ i, s i • (f i x * mvfderiv I (g i) x u) := by
  have sign (a : ℤˣ) (z : ℝ) : a • z = ((a.val : ℤ) : ℝ) • z := by
    simp [Units.smul_def, zsmul_eq_mul]
  simp only [sign]
  rw [mvfderiv_fun_const_smul, smul_apply,
    TauCeti.mvfderiv_fun_sum (f := fun i y ↦ ((s i).val : ℝ) • (f i y * g i y))
      (fun i _ ↦ ((hf i).mul (hg i)).const_smul _), sum_apply]
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mvfderiv_fun_const_smul, smul_apply, mvfderiv_fun_mul (hf i) (hg i),
    add_apply, smul_apply, smul_apply,
    ← smul_add, smul_eq_mul (f i x), smul_eq_mul (g i x), mul_comm (g i x),
    add_comm (f i x * _)]

section

variable [IsManifold I 1 M]

/-- Extend a tangent vector to a field differentiable at the point, with zero covariant
derivative in a prescribed direction. -/
theorem exists_tangentField_covariantDerivative_eq_zero
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (u w : TangentSpace I x) :
    ∃ S : (y : M) → TangentSpace I y, MDiffAt (T% S) x ∧ S x = w ∧ cov S x u = 0 := by
  let S := extend E w
  have hs : MDiffAt (T% S) x := mdifferentiableAt_extend I E w
  have hx : S x = w := by simp [S]
  by_cases hu : u = 0
  · exact ⟨S, hs, hx, by rw [hu, map_zero]⟩
  obtain ⟨L, hL⟩ : ∃ L : StrongDual ℝ E, L u ≠ 0 := SeparatingDual.exists_ne_zero hu
  let ℓ := (L u)⁻¹ • L
  let f : M → ℝ := fun y ↦ ℓ (extChartAt I x y) - ℓ (extChartAt I x x)
  have hd : HasMFDerivAt I 𝓘(ℝ) f x ℓ := by
    have hc := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x)).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at hc
    convert (ℓ.hasFDerivAt.sub_const (ℓ (extChartAt I x x))).hasMFDerivAt.comp x hc using 1
    rfl
  have hf : f x = 0 := sub_self _
  have hunit : mvfderiv I f x u = 1 := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hd.mfderiv]
    exact inv_mul_cancel₀ hL
  let W := extend E (cov S x u)
  have hw : MDiffAt (T% W) x := mdifferentiableAt_extend I E _
  have hwx : W x = cov S x u := by simp [W]
  have hdf : MDiffAt f x := hd.mdifferentiableAt
  have ht := hdf.smul_section hw
  refine ⟨S - f • W, mdifferentiableAt_sub_section hs ht, ?_, ?_⟩
  · simp [hx, hf]
  rw [cov.isCovariantDerivativeOnUniv.sub hs ht, sub_apply,
    cov.isCovariantDerivativeOnUniv.leibniz_apply hw hdf, hf, hwx,
    hunit, zero_smul, one_smul,
    zero_add, sub_self]

variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

/-- On fields parallel in direction `u` at `x`, the induced covariant derivative of a form is
ordinary directional differentiation of its evaluation. -/
theorem continuousAlternatingMap_apply_of_parallel [FiniteDimensional ℝ E] {k : ℕ}
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (a : SmoothForm I M ℝ k) (x : M) (u : TangentSpace I x)
    {S : Fin k → (y : M) → TangentSpace I y} (hs : ∀ i, MDiffAt (T% (S i)) x)
    (hz : ∀ i, cov (S i) x u = 0) :
    cov.continuousAlternatingMap (Fin k) (trivial ℝ) a.val x u (fun i ↦ S i x) =
      mvfderiv I (fun y ↦ a.val y (fun i ↦ S i y)) x u := by
  rw [cov.continuousAlternatingMap_apply (trivial ℝ) (a.mdifferentiableAt x) hs u]
  have h : ∀ i : Fin k, a.val x (Function.update (fun j ↦ S j x) i (cov (S i) x u)) = 0 := by
    intro i
    rw [hz i]
    exact (a.val x).map_coord_zero i (Function.update_self ..)
  rw [Finset.sum_eq_zero (fun i _ ↦ h i), sub_zero, trivial_apply]

variable [FiniteDimensional ℝ E] {k l : ℕ}

/-- Covariant differentiation acts as a derivation on the wedge of real forms. -/
theorem continuousAlternatingMap_wedge
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (a : SmoothForm I M ℝ k) (b : SmoothForm I M ℝ l)
    (x : M) (u : TangentSpace I x) :
    cov.continuousAlternatingMap (Fin (k + l)) (trivial ℝ) (SmoothForm.wedge a b).val x u =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (cov.continuousAlternatingMap (Fin k) (trivial ℝ) a.val x u) (b.val x) +
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (a.val x)
        (cov.continuousAlternatingMap (Fin l) (trivial ℝ) b.val x u) := by
  ext v
  choose S hs hx hz using fun i ↦ exists_tangentField_covariantDerivative_eq_zero cov x u (v i)
  have he : v = fun i ↦ S i x := funext fun i ↦ (hx i).symm
  rw [he, continuousAlternatingMap_apply_of_parallel cov _ x u hs hz]
  let A (p : Equiv.Perm (Fin (k + l))) (i : Fin k) := S (p (Fin.castAdd l i))
  let B (p : Equiv.Perm (Fin (k + l))) (i : Fin l) := S (p (Fin.natAdd k i))
  let f (p : Equiv.Perm (Fin (k + l))) (y : M) := a.val y (fun i ↦ A p i y)
  let g (p : Equiv.Perm (Fin (k + l))) (y : M) := b.val y (fun i ↦ B p i y)
  have hf (p) : MDifferentiableAt I 𝓘(ℝ) (f p) x :=
    a.mdifferentiableAt_apply_vectorField (V := A p) fun i ↦ hs _
  have hg (p) : MDifferentiableAt I 𝓘(ℝ) (g p) x :=
    b.mdifferentiableAt_apply_vectorField (V := B p) fun i ↦ hs _
  have hprod := mvfderiv_signed_sum_mul (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹)
    (fun p ↦ Equiv.Perm.sign p) u f g hf hg
  have ha (p) : mvfderiv I (f p) x u =
      cov.continuousAlternatingMap (Fin k) (trivial ℝ) a.val x u (fun i ↦ A p i x) :=
    (continuousAlternatingMap_apply_of_parallel cov a x u (S := A p)
      (fun _ ↦ hs _) (fun _ ↦ hz _)).symm
  have hb (p) : mvfderiv I (g p) x u =
      cov.continuousAlternatingMap (Fin l) (trivial ℝ) b.val x u (fun i ↦ B p i x) :=
    (continuousAlternatingMap_apply_of_parallel cov b x u (S := B p)
      (fun _ ↦ hs _) (fun _ ↦ hz _)).symm
  simp only [ha, hb] at hprod
  simp only [SmoothForm.wedge_apply, add_apply,
    ContinuousAlternatingMap.pairedWedge_apply]
  exact hprod

end

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] {k : ℕ}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {J : SmoothAlmostComplexStructure I M}

/-- The fundamental form is parallel because J and the metric are parallel. -/
theorem continuousAlternatingMap_lefschetz
    (hJ : ∀ (x : M) (v w : TangentSpace I x), ⟪J x v, J x w⟫ = ⟪v, w⟫)
    (hm : cov.IsMetricCompatible (M := M) (V := TangentSpace I))
    (a : SmoothForm I M ℝ k) (x : M) (u : TangentSpace I x)
    (hp : cov.hom cov J.toEndomorphism x u = 0) :
    cov.continuousAlternatingMap (Fin (k + 2)) (trivial ℝ) (J.lefschetz hJ k a).val x u =
      (J.almostComplexStructureAt x).formLefschetz k
        (cov.continuousAlternatingMap (Fin k) (trivial ℝ) a.val x u) := by
  rw [J.lefschetz_apply, cov.continuousAlternatingMap_wedge,
    AlmostComplexStructure.formLefschetz_apply, ← J.kahlerTwoForm_apply hJ,
    ← ContinuousAlternatingMap.wedge_def, ← ContinuousAlternatingMap.wedge_def]
  suffices hh : cov.continuousAlternatingMap (Fin 2) (trivial ℝ)
      (J.kahlerTwoForm hJ).val x u = 0 by
    rw [hh, ContinuousAlternatingMap.wedge_zero_right, add_zero]
  ext v
  choose T hs hx hz using fun i ↦ exists_tangentField_covariantDerivative_eq_zero cov x u (v i)
  have hv : v = fun i ↦ T i x := funext fun i ↦ (hx i).symm
  rw [hv, continuousAlternatingMap_apply_of_parallel cov _ x u hs hz]
  have he (y : M) : (fun j ↦ T j y) = ![T 0 y, T 1 y] := by
    funext j
    fin_cases j <;> rfl
  simp only [he, SmoothAlmostComplexStructure.kahlerTwoForm_apply_two]
  rw [hm.mvfderiv_inner_eq (fun _ ↦ u) (J.mdifferentiableAt_apply (hs 0)) (hs 1)]
  simp only
  rw [cov.covariantDerivative_clm_apply cov
    (J.mdifferentiableAt_toEndomorphism x) (hs 0) u, hp, hz, hz]
  simp

end CovariantDerivative
