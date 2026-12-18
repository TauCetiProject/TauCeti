/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita

/-!
# Witten's frame formula for the Hessian term in every degree

Let `M` be an oriented Riemannian manifold of dimension `m` and `f` a smooth function on `M`. The
Witten Laplacian is `Δ_t = Δ + t K_f + t² |df|²` (`TauCeti.wittenLaplacian_apply`), where the
Hessian term

`K_f = (ι_(grad f) d + d ι_(grad f)) + (d^* (df ∧ ·) + df ∧ d^* ·)`

(`TauCeti.wittenHessianTerm`) acts at each point `x` by an endomorphism `K_f(x)` of the
alternating forms on `TₓM` (`TauCeti.wittenHessianEnd`). This file proves **Witten's frame
formula** for every metric and in every degree strictly between `0` and `m`: in an orthonormal
basis `(eᵢ)` of `TₓM`,

`K_f(x) = ∑_{i,j} Hess f(eᵢ, eⱼ) [eⁱ ∧ ·, ι_{eⱼ}]`

(`TauCeti.wittenHessianEnd_apply`), with `[eⁱ ∧ ·, ι_{eⱼ}] a = eⁱ ∧ ι_{eⱼ} a - ι_{eⱼ} (eⁱ ∧ a)`.
In degree `0` and in the top degree `K_f(x)` is multiplication by `(Δf)(x)` and by `-(Δf)(x)`
(`TauCeti.wittenHessianEnd_zero`, `TauCeti.wittenHessianEnd_top`), and on Euclidean space the
formula is `TauCeti.wittenHessianEnd_model_apply`.

Write `G = grad f`, `∇` for the Levi-Civita connection and the connection it induces on forms,
`ε_u = ⟪u, ·⟫ ∧ ·` (`TauCeti.wedgeCovector`) and `ι_u` for the contraction with `u`. In the frame
`d = ∑ᵢ ε_{eᵢ} ∇_{eᵢ}` and `d^* = -∑ᵢ ι_{eᵢ} ∇_{eᵢ}`
(`TauCeti.SmoothForm.mextDerivₗ_apply_eq_sum_wedgeCovector_leviCivitaConnection`,
`TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_curryLeft_leviCivitaConnection`), and the
Leibniz rules `∇_u (ι_G α) = ι_G ∇_u α + ι_{∇_u G} α` and `∇_u (df ∧ α) = ε_{∇_u G} α + ε_G ∇_u α`
hold (`TauCeti.SmoothForm.leviCivitaConnection_gradInteriorₗ`,
`TauCeti.SmoothForm.leviCivitaConnection_extDerivWedgeₗ`). With the anticommutation relation
`ι_u ε_w + ε_w ι_u = ⟪u, w⟫` (`TauCeti.curryLeftFlipL_wedgeCovector_add`) and
`∑ᵢ ⟪eᵢ, G⟫ ∇_{eᵢ} = ∇_G`, the two halves of `K_f` are

* `ι_G dα + d ι_G α = ∇_G α + ∑ᵢ ε_{eᵢ} ι_{∇_{eᵢ} G} α`
  (`TauCeti.SmoothForm.gradInteriorₗ_mextDerivₗ_add_mextDerivₗ_gradInteriorₗ_apply`), the Lie
  derivative of `α` along `G`, and
* `d^*(df ∧ α) + df ∧ d^* α = -∇_G α - ∑ᵢ ι_{eᵢ} ε_{∇_{eᵢ} G} α`
  (`TauCeti.SmoothForm.codifferential_extDerivWedgeₗ_add_extDerivWedgeₗ_codifferential_apply`).

The covariant derivatives of `α` cancel in their sum, and expanding
`∇_{eᵢ} G = ∑ⱼ Hess f(eᵢ, eⱼ) eⱼ` with the symmetry of the Hessian gives the frame formula.

## Main results

* `TauCeti.SmoothForm.gradInteriorₗ_mextDerivₗ_add_mextDerivₗ_gradInteriorₗ_apply`: the Lie
  derivative along `grad f` in an orthonormal frame.
* `TauCeti.SmoothForm.codifferential_extDerivWedgeₗ_add_extDerivWedgeₗ_codifferential_apply`:
  the operator `d^*(df ∧ ·) + df ∧ d^*` in an orthonormal frame.
* `TauCeti.wittenHessianEnd_apply`: **Witten's frame formula** for the Hessian term in every
  intermediate degree.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (the Witten Laplacian and its expansion in an orthonormal frame).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press (1989),
  Chapter II (the operators `d = ∑ⱼ eⱼ ∧ ∇_{eⱼ}` and `d* = -∑ⱼ eⱼ ⌟ ∇_{eⱼ}`).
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
  {k l m : ℕ}

/-- For a symmetric endomorphism `A`, the operator `∑ᵢ (ε_{eᵢ} ι_{A eᵢ} - ι_{eᵢ} ε_{A eᵢ})` is
`∑_{i,j} ⟪A eᵢ, eⱼ⟫ [ε_{eᵢ}, ι_{eⱼ}]`. -/
private theorem sum_wedgeCovector_curryLeft_sub_sum_curryLeft_wedgeCovector {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (A : V → V) (hA : ∀ u w, ⟪A u, w⟫ = ⟪A w, u⟫)
    (a : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    ∑ i, wedgeCovector (b i) k (a.curryLeft (A (b i))) -
        ∑ i, (wedgeCovector (A (b i)) (k + 1) a).curryLeft (b i) =
      ∑ i, ∑ j, ⟪A (b i), b j⟫ •
        (wedgeCovector (b i) k (a.curryLeft (b j)) -
          (wedgeCovector (b i) (k + 1) a).curryLeft (b j)) := by
  have h₁ (i : ι) : wedgeCovector (b i) k (a.curryLeft (A (b i))) =
      ∑ j, ⟪A (b i), b j⟫ • wedgeCovector (b i) k (a.curryLeft (b j)) := by
    conv_lhs => rw [← b.sum_repr' (A (b i))]
    simp only [← ContinuousAlternatingMap.curryLeftFlipL_apply_apply, map_sum, map_smul,
      real_inner_comm (A (b i))]
  have h₂ (i : ι) : (wedgeCovector (A (b i)) (k + 1) a).curryLeft (b i) =
      ∑ j, ⟪A (b j), b i⟫ • (wedgeCovector (b j) (k + 1) a).curryLeft (b i) := by
    rw [wedgeCovector_eq_sum b (A (b i))]
    simp only [← ContinuousAlternatingMap.curryLeftFlipL_apply_apply, sum_apply, smul_apply,
      map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm, hA]
  simp only [h₁, h₂, smul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm
    (f := fun i j ↦ ⟪A (b j), b i⟫ • (wedgeCovector (b j) (k + 1) a).curryLeft (b i))]

namespace SmoothForm

/-- `∑ᵢ ⟪eᵢ, Y⟫ ∇_{eᵢ} α = ∇_Y α`. -/
private theorem sum_inner_smul_leviCivitaConnection (α : SmoothForm I M ℝ k) (x : M) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (Y : TangentSpace I x) :
    ∑ i, ⟪b i, Y⟫ •
        (leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial ℝ) α.val x (b i) =
      (leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial ℝ) α.val x Y := by
  conv_rhs => rw [← b.sum_repr' Y]
  rw [map_sum]
  simp only [map_smul]

/-- **The Lie derivative along a gradient in an orthonormal frame**: for a smooth `(k + 1)`-form
`α`, `(ι_(grad f) dα + d ι_(grad f) α)(x) = ∇_(grad f) α + ∑ᵢ eⁱ ∧ ι_{∇_{eᵢ} grad f} α`, where
`∇` is the connection induced on forms by the Levi-Civita connection. -/
theorem gradInteriorₗ_mextDerivₗ_add_mextDerivₗ_gradInteriorₗ_apply (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ (k + 1)) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (gradInteriorₗ f (k + 1) (mextDerivₗ I (k + 1) α)).val x +
        (mextDerivₗ I k (gradInteriorₗ f k α)).val x =
      (leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) α.val x
          (Manifold.mgradient I f x) +
        ∑ i, wedgeCovector (b i) k
          ((α.val x).curryLeft (leviCivitaConnection I M (Manifold.mgradient I f) x (b i))) := by
  rw [gradInteriorₗ_apply, mextDerivₗ_apply_eq_sum_wedgeCovector_leviCivitaConnection _ x b,
    mextDerivₗ_apply_eq_sum_wedgeCovector_leviCivitaConnection _ x b,
    ← sum_inner_smul_leviCivitaConnection α x b]
  simp only [leviCivitaConnection_gradInteriorₗ,
    ← ContinuousAlternatingMap.curryLeftFlipL_apply_apply, map_sum, map_add]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have K := curryLeftFlipL_wedgeCovector_add (Manifold.mgradient I f x) (b i) k
    ((leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) α.val x (b i))
  rw [real_inner_comm] at K
  linear_combination (norm := module) K

/-- **The adjoint half of the Hessian term in an orthonormal frame**: for a smooth `(k + 1)`-form
`α` of intermediate degree,
`(d^*(df ∧ α) + df ∧ d^* α)(x) = -∇_(grad f) α - ∑ᵢ ι_{eᵢ} ((∇_{eᵢ} grad f)♭ ∧ α)`, where `∇` is
the connection induced on forms by the Levi-Civita connection. -/
theorem codifferential_extDerivWedgeₗ_add_extDerivWedgeₗ_codifferential_apply [T2Space M]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + (l + 1) = m)
    (hkl' : k + 1 + 1 + l = m) (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ (k + 1)) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (codifferential o hkl' (extDerivWedgeₗ f (k + 1) α)).val x +
        (extDerivWedgeₗ f k (codifferential o hkl α)).val x =
      -(leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) α.val x
          (Manifold.mgradient I f x) -
        ∑ i, (wedgeCovector (leviCivitaConnection I M (Manifold.mgradient I f) x (b i)) (k + 1)
          (α.val x)).curryLeft (b i) := by
  rw [codifferential_apply_eq_neg_sum_curryLeft_leviCivitaConnection o hkl' _ x b,
    extDerivWedgeₗ_apply_eq_wedgeCovector,
    codifferential_apply_eq_neg_sum_curryLeft_leviCivitaConnection o hkl _ x b,
    ← sum_inner_smul_leviCivitaConnection α x b]
  simp only [leviCivitaConnection_extDerivWedgeₗ,
    ← ContinuousAlternatingMap.curryLeftFlipL_apply_apply, map_neg, map_sum, map_add]
  simp only [← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have K := curryLeftFlipL_wedgeCovector_add (b i) (Manifold.mgradient I f x) k
    ((leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) α.val x (b i))
  linear_combination (norm := module) -K

end SmoothForm

/-- **Witten's frame formula for the Hessian term**: on an oriented Riemannian manifold, strictly
between degree `0` and the top degree, in every orthonormal basis `(eᵢ)` of the tangent space at
`x`, the Hessian term of the Witten Laplacian acts on alternating forms at `x` by

`K_f(x) a = ∑_{i,j} Hess f(eᵢ, eⱼ) [eⁱ ∧ ·, ι_{eⱼ}] a`,

where `[eⁱ ∧ ·, ι_{eⱼ}] a = eⁱ ∧ ι_{eⱼ} a - ι_{eⱼ} (eⁱ ∧ a)`. On Euclidean space this is
`TauCeti.wittenHessianEnd_model_apply`. -/
theorem wittenHessianEnd_apply [T2Space M] (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (hkl : k + 1 + (l + 1) = m) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (a : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    wittenHessianEnd o f hkl x a =
      ∑ i, ∑ j, Manifold.hessian I f x (b i) (b j) •
        (wedgeCovector (b i) k (a.curryLeft (b j)) -
          (wedgeCovector (b i) (k + 1) a).curryLeft (b j)) := by
  obtain ⟨α, rfl⟩ := SmoothForm.exists_val_eq x a
  have hkl' : k + 1 + 1 + l = m := by omega
  -- `K_f α = (ι_G dα + d ι_G α) + (d^*(df ∧ α) + df ∧ d^* α)`; the derivatives of `α` cancel.
  rw [← wittenHessianTerm_apply_eq_wittenHessianEnd, wittenHessianTerm_def, LinearMap.add_apply,
    SmoothForm.laplacian_add_one_add_one _ _ hkl hkl',
    SmoothForm.laplacian_add_one_add_one _ _ hkl hkl']
  simp only [Submodule.coe_add, Pi.add_apply]
  rw [SmoothForm.gradInteriorₗ_mextDerivₗ_add_mextDerivₗ_gradInteriorₗ_apply f α x b,
    SmoothForm.codifferential_extDerivWedgeₗ_add_extDerivWedgeₗ_codifferential_apply o hkl hkl' f α
      x b]
  simp only [I.hessian_eq_inner_leviCivitaConnection_mgradient]
  rw [← sum_wedgeCovector_curryLeft_sub_sum_curryLeft_wedgeCovector b _ fun u w ↦ ?_]
  · abel
  · rw [← I.hessian_eq_inner_leviCivitaConnection_mgradient,
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
      Manifold.hessian_symm x (f.contMDiff.contMDiffAt.of_le (by simp))]

end TauCeti
