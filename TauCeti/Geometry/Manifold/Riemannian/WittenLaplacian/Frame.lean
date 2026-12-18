/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Derivation
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Alternating
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita

/-!
# Witten's frame formula for the Hessian term

Let `M` be an oriented Riemannian manifold of dimension `m` and `f` a smooth function on `M`. The
Witten Laplacian is `Δ_t = Δ + t K_f + t² |df|²` (`TauCeti.wittenLaplacian_apply`), where the
Hessian term

`K_f = (ι_(grad f) d + d ι_(grad f)) + (d^* (df ∧ ·) + df ∧ d^* ·)`

(`TauCeti.wittenHessianTerm`) is a zeroth-order operator, acting at each point `x` by an
endomorphism `K_f(x)` of the alternating forms on `TₓM` (`TauCeti.wittenHessianEnd`). This file
computes it from the Hessian of `f`, for every Riemannian metric and in every positive degree.
Write `G = grad f` and `∇_v G` for the Levi-Civita derivative of the gradient, the Hessian
endomorphism, with `Hess f(v, w) = ⟪∇_v G, w⟫`. On forms of degree `k + 1`,

`(K_f α)(v₀, …, vₖ) = 2 ∑ₚ α(v₀, …, ∇_{vₚ} G, …, vₖ) - (div G) α(v₀, …, vₖ)`

(`TauCeti.wittenHessianTerm_apply`): `K_f` is twice the derivation of forms induced by the Hessian
endomorphism, which applies it to one argument at a time and sums
(`LinearMap.alternatingDerivation`), minus the Laplace–Beltrami operator `div G = -Δf`.
Equivalently, in every orthonormal basis `(eᵢ)` of `TₓM`, Witten's frame formula holds:

`K_f(x) a = ∑_{i,j} Hess f(eᵢ, eⱼ) [eⁱ ∧ ·, ι_{eⱼ}] a`,

where `[eⁱ ∧ ·, ι_{eⱼ}] a = eⁱ ∧ ι_{eⱼ} a - ι_{eⱼ} (eⁱ ∧ a)` (`TauCeti.wittenHessianEnd_apply`). In
degree `0`, `K_f(x)` is multiplication by `-(div G)(x)` (`TauCeti.wittenHessianEnd_zero`). For
`f = x²` on the line this gives the harmonic oscillators `-∂² + 4 t² x² - 2 t` on functions and
`-∂² + 4 t² x² + 2 t` on one-forms.

The proof expands the four terms of `K_f α` at `x` in an orthonormal basis `(eᵢ)`, through the
Levi-Civita connection `∇` on forms:

* `dα = ∑ⱼ eʲ ∧ ∇_{eⱼ} α` is the alternation of `∇α`, since `∇` is torsion free
  (`CovariantDerivative.mextDeriv_apply_of_torsion_eq_zero`);
* `d^* = -∑ⱼ ι_{eⱼ} ∇_{eⱼ}`
  (`TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_leviCivitaConnection`);
* `∇_u (ι_G α) = ι_{∇_u G} α + ι_G ∇_u α`
  (`CovariantDerivative.continuousAlternatingMap_interior_apply`) and
  `∇_u (df ∧ α) = ⟪∇_u G, ·⟫ ∧ α + df ∧ ∇_u α`
  (`TauCeti.SmoothForm.leviCivitaConnection_extDerivWedgeₗ_apply`).

The terms containing the derivatives of `α` cancel, those in `ι_G dα + d ι_G α` adding up to
`∇_G α` and those in `d^*(df ∧ α) + df ∧ d^* α` to `-∇_G α`. What remains is the Lie derivative
part `∑ₚ α(…, ∇_{vₚ} G, …)` of `ι_G d + d ι_G`, its adjoint part
`∑ₚ α(…, ∑ⱼ Hess f(eⱼ, vₚ) eⱼ, …) - (div G) α` from `d^*(df ∧ ·)`, and the two agree by the symmetry
of the Hessian. In the top degree the first and third terms are absent from `K_f`, and the
corresponding expressions vanish, being forms of degree above the dimension. The frame formula then
follows from the identity
`∑_{i,j} ⟪H eᵢ, eⱼ⟫ [ε_{eᵢ}, ι_{eⱼ}] = 2 D_H - tr H` for a symmetric endomorphism `H`
(`TauCeti.sum_sum_inner_smul_wedgeCovector_curryLeft_sub_apply`).

## Main results

* `TauCeti.wittenHessianTerm_apply`: on forms of positive degree,
  `(K_f α)(v) = 2 ∑ₚ α(v₀, …, ∇_{vₚ} grad f, …, vₖ) - (div grad f) α(v)`.
* `TauCeti.wittenHessianEnd_apply`: **Witten's frame formula**
  `K_f(x) a = ∑_{i,j} Hess f(eᵢ, eⱼ) [eⁱ ∧ ·, ι_{eⱼ}] a` in every positive degree.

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

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m l : ℕ}

/-- The four terms of the Hessian term, expanded through an alternating map `D` standing for `∇α`
at a point, a vector `g` for `grad f` and a symmetric endomorphism `H` for `∇ grad f`, add up to
`2 ∑ₚ α(…, H vₚ, …) - (tr H) α`. -/
private theorem hessianTerm_expansion {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (g : V)
    (H : V →L[ℝ] V) (hH : ∀ u w, ⟪H u, w⟫ = ⟪u, H w⟫) {k : ℕ}
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (D : V →L[ℝ] V [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (v : Fin (k + 1) → V) :
    ContinuousAlternatingMap.alternatizeUncurryFin D (Matrix.vecCons g v) +
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * (D (v i) (Matrix.vecCons g (i.removeNth v)) +
        α (Matrix.vecCons (H (v i)) (i.removeNth v))) -
      ∑ j, (wedgeCovector (H (b j)) (k + 1) α + wedgeCovector g (k + 1) (D (b j)))
        (Matrix.vecCons (b j) v) +
      wedgeCovector g k (-∑ j, (D (b j)).curryLeft (b j)) v =
    2 * ∑ p, α (Function.update v p (H (v p))) - (∑ j, ⟪H (b j), b j⟫) * α v := by
  set S := ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * α (Matrix.vecCons (H (v i)) (i.removeNth v))
  set T := ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
    (⟪g, v i⟫ * ∑ j, D (b j) (Matrix.vecCons (b j) (i.removeNth v)))
  have hS : S = ∑ p, α (Function.update v p (H (v p))) := by
    simpa only [smul_eq_mul] using
      ContinuousAlternatingMap.sum_neg_one_pow_smul_apply_vecCons_removeNth α H v
  -- The alternation of `D` at `(g, v)`, and `∑ⱼ ⟪g, eⱼ⟫ D(eⱼ) = D(g)`.
  have hA : ContinuousAlternatingMap.alternatizeUncurryFin D (Matrix.vecCons g v) =
      D g v -
        ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * D (v i) (Matrix.vecCons g (i.removeNth v)) := by
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
    simp [Matrix.vecCons, Fin.removeNth_succ_cons, pow_succ, zsmul_eq_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hDg : ∑ j, ⟪g, b j⟫ * D (b j) v = D g v := by
    have h := congrArg (fun z ↦ D z v) (b.sum_repr' g)
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
  -- `∑ⱼ ⟪H eⱼ, y⟫ α(eⱼ, r) = α(H y, r)`, by the symmetry of `H`.
  have hHS : ∑ j, ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
      (⟪H (b j), v i⟫ * α (Matrix.vecCons (b j) (i.removeNth v))) = S := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, ← b.sum_inner_smul_apply_vecCons α (H (v i))]
    simp only [hH, smul_eq_mul]
  have hT : ∑ j, ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
      (⟪g, v i⟫ * D (b j) (Matrix.vecCons (b j) (i.removeNth v))) = T := by
    rw [Finset.sum_comm]
    simp only [T, Finset.mul_sum]
  have hC : ∑ j, (wedgeCovector (H (b j)) (k + 1) α + wedgeCovector g (k + 1) (D (b j)))
      (Matrix.vecCons (b j) v) = (∑ j, ⟪H (b j), b j⟫) * α v - S + D g v - T := by
    simp only [add_apply, wedgeCovector_apply_vecCons, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hDg, hHS, hT]
    ring
  have hDt : wedgeCovector g k (-∑ j, (D (b j)).curryLeft (b j)) v = -T := by
    simp only [wedgeCovector_apply_eq_sum, T, neg_apply, sum_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, Finset.sum_neg_distrib, mul_neg]
  rw [hA, hC, hDt, ← hS, ← sub_eq_zero]
  simp only [S, mul_add, Finset.sum_add_distrib]
  ring

namespace SmoothForm

/-- `(ι_(grad f) dα)(v) = (∇α)^{alt}(grad f, v)`: `dα` is the alternation of `∇α`. -/
private theorem gradInteriorₗ_mextDerivₗ_apply (f : C^∞⟮I, M; ℝ⟯) {k : ℕ}
    (α : SmoothForm I M ℝ (k + 1)) (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    (gradInteriorₗ f (k + 1) (mextDerivₗ I (k + 1) α)).val x v =
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) α.val x)
        (Matrix.vecCons (Manifold.mgradient I f x) v) := by
  rw [coe_gradInteriorₗ, RoughForm.interior_apply, mextDerivₗ_apply,
    (leviCivitaConnection I M).mextDeriv_apply_of_torsion_eq_zero
      (by rw [torsion_leviCivitaConnection_eq_zero]; rfl) (α.mdifferentiableAt x),
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- `d(ι_(grad f) α)(v) = ∑ᵢ (-1)ⁱ ((∇_{vᵢ} α)(grad f, v̂ᵢ) + α(∇_{vᵢ} grad f, v̂ᵢ))`. -/
private theorem mextDerivₗ_gradInteriorₗ_apply (f : C^∞⟮I, M; ℝ⟯) {k : ℕ}
    (α : SmoothForm I M ℝ (k + 1)) (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    (mextDerivₗ I k (gradInteriorₗ f k α)).val x v =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        ((leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) α.val x (v i)
            (Matrix.vecCons (Manifold.mgradient I f x) (i.removeNth v)) +
          α.val x (Matrix.vecCons (leviCivitaConnection I M (Manifold.mgradient I f) x (v i))
            (i.removeNth v))) := by
  have hG : MDiffAt (T% (Manifold.mgradient I f)) x :=
    Manifold.mdifferentiable_mgradient (f.contMDiff.of_le (by simp)) x
  rw [mextDerivₗ_apply, (leviCivitaConnection I M).mextDeriv_apply_of_torsion_eq_zero
      (by rw [torsion_leviCivitaConnection_eq_zero]; rfl)
      ((gradInteriorₗ f k α).mdifferentiableAt x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_gradInteriorₗ, (leviCivitaConnection I M).continuousAlternatingMap_interior_apply
    (α.mdifferentiableAt x) hG]
  simp [zsmul_eq_mul, mul_add]

variable [T2Space M]

/-- `d^*(df ∧ α)(v) = -∑ⱼ (⟪∇_{eⱼ} grad f, ·⟫ ∧ α + df ∧ ∇_{eⱼ} α)(eⱼ, v)`. -/
private theorem codifferential_extDerivWedgeₗ_apply (o : Manifold.Orientation I M (Fin m))
    {k : ℕ} (hkl : k + 1 + 1 + l = m) (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ (k + 1)) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : Fin (k + 1) → TangentSpace I x) :
    (codifferential o hkl (extDerivWedgeₗ f (k + 1) α)).val x v =
      -∑ j, (wedgeCovector (leviCivitaConnection I M (Manifold.mgradient I f) x (b j)) (k + 1)
          (α.val x) + wedgeCovector (Manifold.mgradient I f x) (k + 1)
          ((leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) α.val x
            (b j))) (Matrix.vecCons (b j) v) := by
  rw [codifferential_apply_eq_neg_sum_leviCivitaConnection o hkl _ x b v]
  simp only [leviCivitaConnection_extDerivWedgeₗ_apply, add_apply]

end SmoothForm

/-- The Hessian endomorphism `v ↦ ∇_v grad f` is symmetric:
`⟪∇_u grad f, w⟫ = ⟪u, ∇_w grad f⟫`, by the symmetry of the Hessian. -/
private theorem inner_leviCivitaConnection_mgradient_comm (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (u w : TangentSpace I x) :
    ⟪leviCivitaConnection I M (Manifold.mgradient I f) x u, w⟫ =
      ⟪u, leviCivitaConnection I M (Manifold.mgradient I f) x w⟫ := by
  rw [← I.hessian_eq_inner_leviCivitaConnection_mgradient,
    Manifold.hessian_symm x (f.contMDiff.contMDiffAt.of_le (by simp)),
    I.hessian_eq_inner_leviCivitaConnection_mgradient, real_inner_comm]

variable [T2Space M]

/-- **The Hessian term on forms of positive degree**: for a smooth `(k + 1)`-form `α` on an
oriented Riemannian manifold,

`(K_f α)(v₀, …, vₖ) = 2 ∑ₚ α(v₀, …, ∇_{vₚ} grad f, …, vₖ) - (div grad f) α(v₀, …, vₖ)`,

where `∇_{vₚ} grad f` is the Levi-Civita derivative of the gradient, so that
`⟪∇_v grad f, w⟫ = Hess f(v, w)`. Thus `K_f` is twice the derivation of forms induced by the
Hessian endomorphism, plus multiplication by `Δf = -div grad f`. -/
theorem wittenHessianTerm_apply (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    {k : ℕ} (hkl : k + 1 + l = m) (α : SmoothForm I M ℝ (k + 1)) (x : M)
    (v : Fin (k + 1) → TangentSpace I x) :
    (wittenHessianTerm o f hkl α).val x v =
      2 * ∑ p, α.val x
          (Function.update v p (leviCivitaConnection I M (Manifold.mgradient I f) x (v p))) -
        Manifold.laplaceBeltrami I f x * α.val x v := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set G := Manifold.mgradient I f
  set Hc := leviCivitaConnection I M G x
  set D := (leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) α.val x
  have hH := inner_leviCivitaConnection_mgradient_comm f x
  -- `d^*α = -∑ⱼ ι_{eⱼ} ∇_{eⱼ} α` at `x`.
  have hdα : (SmoothForm.codifferential o hkl α).val x = -∑ j, (D (b j)).curryLeft (b j) := by
    ext w
    rw [SmoothForm.codifferential_apply_eq_neg_sum_leviCivitaConnection o hkl α x b w]
    simp [D, ContinuousAlternatingMap.curryLeft_apply_apply]
  -- `K_f α = (ι_G dα + d ι_G α) + (d^*(df ∧ α) + df ∧ d^*α)`. In the top degree the first and
  -- third terms are absent from `K_f`, and their expansions vanish, being forms of degree
  -- `k + 2` on a space of dimension `k + 1`.
  have key : (wittenHessianTerm o f hkl α).val x v =
      ContinuousAlternatingMap.alternatizeUncurryFin D (Matrix.vecCons (G x) v) +
        ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * (D (v i) (Matrix.vecCons (G x) (i.removeNth v)) +
          α.val x (Matrix.vecCons (Hc (v i)) (i.removeNth v))) -
        ∑ j, (wedgeCovector (Hc (b j)) (k + 1) (α.val x) + wedgeCovector (G x) (k + 1) (D (b j)))
          (Matrix.vecCons (b j) v) +
        wedgeCovector (G x) k (-∑ j, (D (b j)).curryLeft (b j)) v := by
    rcases l with _ | l
    · have hm : Module.finrank ℝ (TangentSpace I x) < Fintype.card (Fin (k + 1 + 1)) := by
        rw [(o.fact_finrank_tangentSpace x).out, Fintype.card_fin]; omega
      rw [wittenHessianTerm_def, LinearMap.add_apply, SmoothForm.laplacian_add_one_zero,
        SmoothForm.laplacian_add_one_zero]
      simp only [Submodule.coe_add, Pi.add_apply, add_apply,
        SmoothForm.mextDerivₗ_gradInteriorₗ_apply, SmoothForm.extDerivWedgeₗ_apply_eq_wedgeCovector,
        hdα, ContinuousAlternatingMap.eq_zero_of_finrank_lt _ hm, zero_apply, zero_add,
        Finset.sum_const_zero, sub_zero, G, Hc, D]
    · rw [wittenHessianTerm_def, LinearMap.add_apply,
        SmoothForm.laplacian_add_one_add_one _ _ hkl (by omega),
        SmoothForm.laplacian_add_one_add_one _ _ hkl (by omega)]
      simp only [Submodule.coe_add, Pi.add_apply, add_apply,
        SmoothForm.gradInteriorₗ_mextDerivₗ_apply, SmoothForm.mextDerivₗ_gradInteriorₗ_apply,
        SmoothForm.codifferential_extDerivWedgeₗ_apply o (l := l) (by omega) f α x b,
        SmoothForm.extDerivWedgeₗ_apply_eq_wedgeCovector, hdα]
      ring
  rw [key, hessianTerm_expansion b (G x) Hc hH (α.val x) D v, Manifold.laplaceBeltrami_def,
    Manifold.divergence_eq_sum_inner I _ x b]

/-- **Witten's frame formula**: on an oriented Riemannian manifold, in every orthonormal basis
`(eᵢ)` of the tangent space at `x`, the Hessian term acts on forms of every positive degree by

`K_f(x) a = ∑_{i,j} Hess f(eᵢ, eⱼ) [eⁱ ∧ ·, ι_{eⱼ}] a`,

where `[eⁱ ∧ ·, ι_{eⱼ}] a = eⁱ ∧ ι_{eⱼ} a - ι_{eⱼ} (eⁱ ∧ a)`. -/
theorem wittenHessianEnd_apply (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    {k : ℕ} (hkl : k + 1 + l = m) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (a : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    wittenHessianEnd o f hkl x a =
      ∑ i, ∑ j, Manifold.hessian I f x (b i) (b j) •
        (wedgeCovector (b i) k (a.curryLeft (b j)) -
          (wedgeCovector (b i) (k + 1) a).curryLeft (b j)) := by
  obtain ⟨σ, rfl⟩ := SmoothForm.exists_val_eq x a
  set Hc := leviCivitaConnection I M (Manifold.mgradient I f) x
  have hH := inner_leviCivitaConnection_mgradient_comm f x
  ext v
  simp only [I.hessian_eq_inner_leviCivitaConnection_mgradient]
  rw [sum_sum_inner_smul_wedgeCovector_curryLeft_sub_apply b Hc hH,
    ← wittenHessianTerm_apply_eq_wittenHessianEnd, wittenHessianTerm_apply,
    Manifold.laplaceBeltrami_def, Manifold.divergence_eq_sum_inner I _ x b]

end TauCeti
