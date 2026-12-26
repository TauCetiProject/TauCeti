/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.CliffordTwoForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
import TauCeti.Data.Fin.VecNotation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.PhaseForm
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The codifferential of the Clifford two-form of a harmonic spinor

Let `V` be a bundle of Clifford modules over an oriented Riemannian manifold, with a metric
connection `∇` compatible with the Levi-Civita connection and the Clifford multiplication `c`, and
let `J` be a parallel field of skew-adjoint endomorphisms commuting with `c`, such as the
multiplication by `i`. The Clifford two-form of a section `χ` is `σ_χ(u, w) = ⟪χ, c(u) c(w) J χ⟫`
(`TauCeti.cliffordTwoForm`). In the Seiberg–Witten equations it is, up to a factor, the quadratic
term which prescribes the self-dual part of the curvature `F` of the connection, so `d*F` and
`d d* F` are determined by `d* σ_χ` and `d d* σ_χ`.

If `D χ = 0`, the divergence of `σ_χ` as a field of bilinear forms is the current `2 ⟪∇χ, J χ⟫`
(`CovariantDerivative.divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero`). When
`σ_χ` is a smooth form this says `d* σ_χ = -2 θ` for the phase form `θ = ⟪J χ, ∇χ⟫`, and the formula
for `dθ` gives

`(d d* σ_χ)(a, b) = -4 ⟪J ∇_a χ, ∇_b χ⟫ - 2 ⟪J χ, R(a, b) χ⟫`,

with `R` the curvature of `∇`. The right side contains no second derivatives of `χ`.

## Main results

* `TauCeti.SmoothForm.codifferential_apply_eq_neg_divergenceBilinearTensor`: the codifferential of a
  two-form is minus its divergence as a field of bilinear forms.
* `TauCeti.SmoothForm.codifferential_apply_eq_neg_two_mul_phaseForm`: `d* σ_χ = -2 ⟪J χ, ∇χ⟫` for a
  harmonic spinor.
* `TauCeti.SmoothForm.mextDerivₗ_codifferential_apply_eq_of_diracOperator_eq_zero`: the formula for
  `d d* σ_χ`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
-/

public section

open Bundle CovariantDerivative Module
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "∇ᵀ" => CovariantDerivative.leviCivitaConnection I M

/-- **The codifferential of a two-form is minus its divergence as a bilinear form.** If the smooth
two-form `S` is read as the field `b` of bilinear forms, then `(d*S)(a) = -∑ᵢ (∇_{eᵢ} b)(eᵢ, a)`
for the Levi-Civita connection. -/
theorem SmoothForm.codifferential_apply_eq_neg_divergenceBilinearTensor {m l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : 1 + 1 + l = m) (S : SmoothForm I M ℝ 2)
    {b : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hb : ∀ y (u w : TangentSpace I y), S.val y ![u, w] = b y u w)
    (x : M) (a : TangentSpace I x) :
    (codifferential o hkl S).val x ![a] = -(∇ᵀ).divergenceBilinearTensor b x a := by
  classical
  have hS := S.isSmoothForm.contMDiff.mdifferentiableAt (n := ∞) (by simp) (x := x)
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [codifferential_apply_eq_neg_sum_leviCivitaConnection o hkl S x e,
    divergenceBilinearTensor_apply_eq_sum _ _ e]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (e i)
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
  rw [← hXx]
  have hXd : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have happ {Z W : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) (hW : MDiffAt (T% W) x) :
      ∀ j, MDiffAt (T% ((![Z, W] : Fin 2 → Π y : M, TangentSpace I y) j)) x := fun j ↦ by
    fin_cases j
    exacts [hZ, hW]
  rw [derivBilinearTensor_apply _ (fun Z W hZ hW ↦ ?_) hXd hYd]
  · -- Both sides are the Leibniz rule for the function `S(X, Y)`.
    have h := covariantDerivative_continuousAlternatingMap_apply ∇ᵀ (trivial ℝ) hS (happ hXd hYd)
      (X x)
    simp only [Matrix.vec2_apply_apply, trivial_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.update_vec2_zero,
      Matrix.update_vec2_one, hb] at h
    rw [h]
    abel
  · have h := hS.continuousAlternatingMap_bundle_apply (happ hZ hW)
    simpa only [Matrix.vec2_apply_apply, hb] using Trivial.mdifferentiableAt_section_iff.1 h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V}
  {c : Π y : M, TangentSpace I y →L[ℝ] V y →L[ℝ] V y} {J : Π y : M, V y →L[ℝ] V y}
  {χ : Π y : M, V y}
  (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hskew : ∀ x (v : TangentSpace I x) (s t : V x), ⟪c x v s, t⟫ = -⟪s, c x v t⟫)
  (hcl : ∀ x (v : TangentSpace I x) (s : V x), c x v (c x v s) = -⟪v, v⟫ • s)
  (hJskew : ∀ x (s t : V x), ⟪J x s, t⟫ = -⟪s, J x t⟫)
  (hJc : ∀ x (v : TangentSpace I x) (s : V x), J x (c x v s) = c x v (J x s))
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0) (hχ : CMDiff ∞ (T% χ))
  (hD : ∀ x, cov.diracOperator c χ x = 0)
  {m l : ℕ} (o : Manifold.Orientation I M (Fin m)) (hkl : 1 + 1 + l = m) {S : SmoothForm I M ℝ 2}
  (hS : ∀ x (u w : TangentSpace I x), S.val x ![u, w] = cliffordTwoForm c J χ x u w)
include hcov hcomp hcd hskew hcl hJskew hJc hJs hJp hχ hD hS

/-- **The codifferential of the Clifford two-form of a harmonic spinor is its current.** Let `∇` be
a metric connection compatible with the Levi-Civita connection and the Clifford multiplication `c`,
and `J` a parallel field of skew-adjoint endomorphisms commuting with `c`. If `D χ = 0` and the
smooth two-form `S` is the Clifford two-form of `χ`, then `(d*S)(a) = -2 ⟪J χ, ∇_a χ⟫`. -/
theorem SmoothForm.codifferential_apply_eq_neg_two_mul_phaseForm (x : M) (a : TangentSpace I x) :
    (codifferential o hkl S).val x ![a] = -2 * cov.phaseForm J χ x a := by
  rw [SmoothForm.codifferential_apply_eq_neg_divergenceBilinearTensor o hkl S hS,
    divergenceBilinearTensor_cliffordTwoForm_of_diracOperator_eq_zero _ hcov (hcomp x)
      (hχ.mdifferentiableAt (by simp)) hcd ((hJs x).mdifferentiableAt (by simp)) (hJp x) (hskew x)
      (hcl x) (hJskew x) (hJc x) a (hD x), phaseForm_apply, real_inner_comm]
  ring

/-- **The Hodge Laplacian of the Clifford two-form of a harmonic spinor.** Under the hypotheses of
`TauCeti.SmoothForm.codifferential_apply_eq_neg_two_mul_phaseForm`, for a smooth connection `∇` with
curvature `R`, `(d d* S)(a, b) = -4 ⟪J ∇_a χ, ∇_b χ⟫ - 2 ⟪J χ, R(a, b) χ⟫`. -/
theorem SmoothForm.mextDerivₗ_codifferential_apply_eq_of_diracOperator_eq_zero
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a b : TangentSpace I x) :
    (mextDerivₗ I 1 (codifferential o hkl S)).val x ![a, b] =
      -4 * ⟪J x (cov χ x a), cov χ x b⟫ - 2 * ⟪J x (χ x), cov.curvatureTensor x a b (χ x)⟫ := by
  have h := hcov.mextDeriv_apply_eq_two_mul_inner_add_inner_curvature hJs hJskew hJp hχ
    ((-2⁻¹ : ℝ) • codifferential o hkl S) (fun y v ↦ by
      have := SmoothForm.codifferential_apply_eq_neg_two_mul_phaseForm hcov hcomp hcd hskew hcl
        hJskew hJc hJs hJp hχ hD o hkl hS y v
      simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
      rw [this]
      ring) x a b
  rw [← mextDerivₗ_apply, map_smul] at h
  simp only [SetLike.val_smul, Pi.smul_apply, smul_apply, smul_eq_mul] at h
  linarith

end TauCeti
