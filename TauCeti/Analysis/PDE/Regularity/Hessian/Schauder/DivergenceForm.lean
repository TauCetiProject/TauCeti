/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Solvability
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Holder.C2HolderBoundary.Extension
import TauCeti.Analysis.Holder.LipschitzDomain
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.PDE.DirichletProblem.Uniqueness
import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch

/-!
# The divergence-form Dirichlet problem in `C^{2,α}` on a domain with `C^{2,α}` boundary

Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary`). Let `a` be uniformly elliptic on `Ω`, not necessarily symmetric, with
entries that are `C¹` on `Ω` and whose derivatives are `α`-Hölder on `Ω`, let `f` be `α`-Hölder on
`Ω`, let the vector field `G` have a weak divergence which is `α`-Hölder on `Ω`, as every `G` of
class `C^{1,α}` on `Ω` does, and let `φ ∈ C^{2,α}(Ω)` be represented by `g ∈ H¹(Ω)`. This file
proves that every weak solution `u ∈ H¹(Ω)` of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`, `u = φ` on `∂Ω`,

the boundary condition meaning `u - g ∈ H¹₀(Ω)`, is an element `v` of `C^{2,α}(Ω)` with `v - φ`
vanishing on `∂Ω`: it agrees almost everywhere on `Ω` with such an element
(`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn`). For
`φ = 0` this says that every weak solution `u ∈ H¹₀(Ω)` is an element of `C^{2,α}(Ω)` vanishing on
`∂Ω` (`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn`).
The coefficients and the data are only asked to be regular on `Ω` itself, not on a neighbourhood
of `closure Ω`.

The problem is also uniquely solvable
(`TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_value_ae_eq_extend`):
it has exactly one weak solution `u`, and the element `v` of `C^{2,α}(Ω)` it agrees with solves the
equation in non-divergence form, `∑ᵢⱼ (∂ᵢaⁱʲ ∂ⱼv + aⁱʲ ∂ᵢ∂ⱼv) = d - f`, at every point of `Ω`, with
`d` the weak divergence of `G`. So the weak solution of the energy method and the classical
solution of the Schauder theory are the same function.

The `C^{2,α}` norm of the solution is bounded uniformly in the coefficients
(`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le`, and
`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le` for `φ = 0`):
if `a` is elliptic with constants `λ, Λ` and `Da` is bounded by `K` and `α`-Hölder with constant
`K` on `Ω`, then

`‖v‖_{C^{2,α}(Ω)} ≤ C (‖f‖_{C^{0,α}(Ω)} + ‖d‖_{C^{0,α}(Ω)} + ‖φ‖_{C^{2,α}(Ω)})`,

with the norms of `f` and `d` given by bounds on their values and Hölder constants, and `C`
depending only on `Ω`, `α`, `λ`, `Λ` and `K` (Gilbarg–Trudinger, Theorem 6.6).
This is the linear step of the regularity bootstrap for quasilinear equations
`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G`, whose frozen coefficient `x ↦ A(x, u(x))` is `C^{1,α}` on `Ω` once
`∇u` is `α`-Hölder on `closure Ω`.

Dividing `a`, `f` and `G` by `λ > 0` does not change the weak solutions, turns the ellipticity
constants into `1` and `Λ / λ`, and divides `Da`, `f` and `d` with their bounds and Hölder constants
by `λ`. So the estimate holds with a constant depending on `λ` and `Λ` only through a bound `ratio`
for `Λ / λ`, once the coefficients and the data are measured relative to `λ`: if `Λ ≤ ratio · λ`
and `K ≤ M λ`, then

`‖v‖_{C^{2,α}(Ω)} ≤ C ((‖f‖_{C^{0,α}(Ω)} + ‖d‖_{C^{0,α}(Ω)}) / λ + ‖φ‖_{C^{2,α}(Ω)})`,

with `C` depending only on `Ω`, `α`, `ratio` and `M`
(`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_of_le_mul`,
and `TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_of_le_mul`
for `φ = 0`). The boundary datum `φ` is not divided by `λ`: it is part of the solution, not of the
equation.

## The argument

* **The divergence datum.** If `G` has weak divergence `d`, then
  `∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ = ∫_Ω (f - d) ψ` for every test function `ψ`
  (`TauCeti.HasWeakDivergenceOn.setIntegral_inner_gradient_add_setIntegral_mul_eq`), so `u` is a
  weak solution with the single `α`-Hölder datum `f - d`, written `f` below.

* **A classical solution.** Written in non-divergence form, the operator is
  `L w = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼw + ∑ⱼ bʲ ∂ⱼw` with `bʲ = ∑ᵢ ∂ᵢaⁱʲ`. Its coefficients are bounded and
  `α`-Hölder on `Ω`: the derivatives of `a` are bounded since they are Hölder on a bounded set, so
  `a` itself is `α`-Hölder on the Lipschitz domain `Ω`, with a constant depending only on `Ω`, `α`
  and the bounds on `a` and `Da` (`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`).
  The Dirichlet problem `L v = -f`, `v = φ` on `∂Ω`, therefore has a solution `v ∈ C^{2,α}(Ω)`
  (Gilbarg–Trudinger, Theorem 6.14; in the `TauCeti.CkHolderSpaceOn` namespace,
  `existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq`).
* **Uniqueness.** `v` is the restriction of the `C²` function `w₀ + w₁` on the whole space, where
  `w₀` extends `v - φ` and vanishes on `∂Ω`
  (`TauCeti.CkHolderSpaceOn.exists_contDiff_eq_of_mem_vanishingOnFrontierSubmodule`) and `w₁`
  extends `φ` (`TauCeti.CkHolderSpaceOn.exists_contDiff_eq`). So `w₀` is represented by some
  `U₀ ∈ H¹₀(Ω)` (`TauCeti.PDE.exists_w1p0_value_ae_eq_of_contDiff`), and `v` by `U₀ + g ∈ H¹(Ω)`,
  which has the boundary values of `u`. With `w = w₀ + w₁`, Green's identity
  `∫_Ω ⟨a ∇w, ∇ψ⟩ = -∫_Ω (aⁱʲ ∂ᵢ∂ⱼw + (∂ᵢaⁱʲ) ∂ⱼw) ψ`
  (`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_of_hasWeakLineDerivOn`) makes
  `U₀ + g` a weak solution of the same Dirichlet problem as `u`. Two weak solutions with the same
  boundary values are equal, by Lax–Milgram and the Poincaré inequality
  (`TauCeti.PDE.UniformlyEllipticOn.eq_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq`), so
  `u = U₀ + g`, and `u` agrees almost everywhere with `v`.
* **The estimate.** The coefficients of `L` have `C^{0,α}(Ω)` norms bounded in terms of `Ω`, `α`,
  `Λ` and `K` alone, so the a priori estimate of the non-divergence operator with boundary values
  (`TauCeti.CkHolderSpaceOn.exists_norm_le_mul_norm_nonDivergenceOperatorL_add_norm`) bounds
  `‖v‖_{C^{2,α}(Ω)}` by `‖L v‖_{C^{0,α}(Ω)} + ‖φ‖_{C^{2,α}(Ω)}`, and `L v = d - f`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 6.6 (the global Schauder estimate), Theorem 6.14 (the Dirichlet problem in `C^{2,α}`),
  Theorem 8.3 (uniqueness of weak solutions) and the discussion of divergence-form operators at the
  beginning of Chapter 8.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace NNReal

section Regularity

variable {n : ℕ} {α : ℝ≥0} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- The non-divergence coefficients of `-∂ᵢ(aⁱʲ ∂ⱼ·)` with bounded `C^{1,α}` entries on a bounded
Lipschitz domain, with a bound on their norms: there is `K'`, depending only on `Ω`, `α`, `Λ`, `L`
and `K`, such that if `|aⁱʲ| ≤ Λ` and `‖Daⁱʲ‖ ≤ L` on `Ω` and `Daⁱʲ` is `α`-Hölder with constant `K`
on `Ω`, then the entries `aⁱʲ` and the sums `∑ᵢ ∂ᵢaⁱʲ` are elements of the bounded `α`-Hölder
functions on `Ω` of norm at most `K'`. -/
private theorem exists_forall_exists_holderSpace_coeff_and_norm_le {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E') (hα : 0 < α)
    (hα1 : α ≤ 1) (Lam : ℝ) (L K : ℝ≥0) :
    ∃ K' : ℝ≥0, ∀ a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∀ i j, |a x i j| ≤ Lam) →
      (∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) →
      (∀ i j, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖fderiv ℝ (fun y => a y i j) x‖ ≤ L) →
      (∀ i j, HolderOnWith K α (fderiv ℝ fun x => a x i j) Ω) →
      ∃ (A : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ) (B : Fin (n + 1) → HolderSpace α Ω ℝ),
        (∀ i j (x : Ω), A i j x = a x i j) ∧
        (∀ j (x : Ω), B j x = ∑ i, fderiv ℝ (fun y => a y i j) x (EuclideanSpace.single i 1)) ∧
        (∀ i j, ‖A i j‖ ≤ K') ∧ ∀ j, ‖B j‖ ≤ K' := by
  obtain ⟨CH, hCH⟩ := hLip.exists_holderOnWith_of_norm_fderiv_le hb hα1
  have he (i : Fin (n + 1)) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  refine ⟨max (Lam.toNNReal + CH * (L + Lam.toNNReal)) ((n + 1) * L + (n + 1) * K),
    fun a hab haC hdaL hda => ?_⟩
  have habN (i j) (x) (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
      ‖a x i j‖ ≤ (Lam.toNNReal : ℝ) :=
    (Real.norm_eq_abs _).trans_le ((hab x hx i j).trans (Real.le_coe_toNNReal _))
  -- The entries are bounded on `Ω` with bounded derivatives, so they are `α`-Hölder on `Ω`.
  have hA (i j) : HolderOnWith (CH * (L + Lam.toNNReal)) α (fun x => a x i j) Ω :=
    hCH (fun x hx => ((haC i j).differentiableOn one_ne_zero).differentiableAt
      (Ω.isOpen.mem_nhds hx)) (habN i j) (hdaL i j)
  -- Each partial derivative `∂ᵢaⁱʲ` is `α`-Hölder with the constant of `Daⁱʲ`.
  have hBi (i j) : HolderOnWith K α
      (fun x => fderiv ℝ (fun y => a y i j) x (EuclideanSpace.single i 1)) Ω :=
    HolderOnWith.of_dist_le fun x hx y hy => by
      rw [dist_eq_norm, ← sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [he, mul_one, ← dist_eq_norm]
      exact (hda i j).dist_le hx hy
  have hB (j) := HolderOnWith.fintype_sum fun i => hBi i j
  refine ⟨fun i j => HolderSpace.ofHolderOnWith hα hb (hA i j),
    fun j => HolderSpace.ofHolderOnWith hα hb (hB j),
    fun i j x => HolderSpace.ofHolderOnWith_apply _ _ _ x,
    fun j x => HolderSpace.ofHolderOnWith_apply _ _ _ x, fun i j => ?_, fun j => ?_⟩
  · refine (HolderSpace.norm_ofHolderOnWith_le hα hb (by positivity) (habN i j) _).trans ?_
    exact_mod_cast le_max_left _ _
  · refine (HolderSpace.norm_ofHolderOnWith_le hα hb (M := (n + 1) * L) (by positivity)
      (fun x hx => ?_) _).trans ?_
    · calc ‖∑ i, fderiv ℝ (fun y => a y i j) x (EuclideanSpace.single i 1)‖
          ≤ ∑ _i : Fin (n + 1), (L : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [he, mul_one])).trans
              (hdaL i j x hx))
        _ = (n + 1) * L := by simp
    · simp only [Fintype.card_fin]
      exact_mod_cast le_max_right _ _

/-- Ellipticity of `a` on `Ω` passes to its entries `A` read in the bounded `α`-Hölder functions. -/
private theorem mul_norm_sq_le_toQuadraticForm'_of_apply_eq
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    {A : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} (hA : ∀ i j (x : Ω), A i j x = a x i j)
    (x : Ω) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ A i j x).toQuadraticForm' ξ := by
  rw [show (Matrix.of fun i j ↦ A i j x) = a x from Matrix.ext fun i j => by simp [hA]]
  exact ha.lower_bound x.property ξ

/-- The non-divergence form of `-∂ᵢ(aⁱʲ ∂ⱼ·)`: with `A` the entries of `a` and `B` the sums
`∑ᵢ ∂ᵢaⁱʲ`, the operator `TauCeti.CkHolderSpaceOn.nonDivergenceOperatorL` with coefficients `A`,
`B` and `0`, applied to `v ∈ C^{2,α}(Ω)` and evaluated at `x ∈ Ω`, is
`∑ᵢⱼ (∂ᵢaⁱʲ ∂ⱼw + aⁱʲ ∂ᵢ∂ⱼw)` at `x`, for every `w` agreeing with `v` on `Ω`. -/
private theorem nonDivergenceOperatorL_apply_eq_sum_sum {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E') (hα1 : α ≤ 1)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {A : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {B : Fin (n + 1) → HolderSpace α Ω ℝ}
    (hA : ∀ i j (x : Ω), A i j x = a x i j)
    (hB : ∀ j (x : Ω), B j x = ∑ i, fderiv ℝ (fun y => a y i j) x (EuclideanSpace.single i 1))
    (v : CkHolderSpaceOn 2 α Ω ℝ) {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hwv : ∀ x : Ω, w x = v x) (x : Ω) :
    CkHolderSpaceOn.nonDivergenceOperatorL hLip hb hα1 A B 0 v x = ∑ i, ∑ j,
      (fderiv ℝ (fun y => a y i j) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) *
          fderiv ℝ w x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j) +
        a x i j * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) := by
  rw [CkHolderSpaceOn.nonDivergenceOperatorL_apply hLip hb hα1 v hwv]
  simp only [hA, hB, HolderSpace.zero_apply, zero_mul, add_zero, EuclideanSpace.basisFun_apply,
    Finset.sum_add_distrib, Finset.sum_mul]
  -- Swap `+` and the order of the sum over the derivatives of the coefficients.
  rw [add_comm, Finset.sum_comm (f := fun i j => fderiv ℝ (fun y => a y i j) x
    (EuclideanSpace.single i 1) * fderiv ℝ w x (EuclideanSpace.single j 1))]

/-- **A classical solution.** Under the hypotheses of
`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn`, there is
`v ∈ C^{2,α}(Ω)` with `v - φ` vanishing on `∂Ω` such that every function `w` on the whole space
agreeing with `v` on `Ω` satisfies `∑ᵢⱼ (∂ᵢaⁱʲ ∂ⱼw + aⁱʲ ∂ᵢ∂ⱼw) = -f` on `Ω`. -/
private theorem exists_sub_mem_vanishingOnFrontierSubmodule_and_sum_sum_eq_neg
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (ha : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (haC : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) {Ka : ℝ≥0}
    (hda : ∀ i j, HolderOnWith Ka α (fderiv ℝ fun x => a x i j) Ω)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    (φ : CkHolderSpaceOn 2 α Ω ℝ) :
    ∃ v : CkHolderSpaceOn 2 α Ω ℝ, v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
      ∀ w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, (∀ x : Ω, w x = v x) →
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∑ i, ∑ j,
          (fderiv ℝ (fun y => a y i j) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) *
              fderiv ℝ w x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j) +
            a x i j * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
              (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) = -f x := by
  have hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  -- Solve `L v = -f`, `v = φ` on `∂Ω`, with `L` the non-divergence form of the operator.
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, ∀ i j, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖fderiv ℝ (fun y => a y i j) x‖ ≤ L := by
    -- `Daⁱʲ` is Hölder on the bounded set `Ω`, hence bounded there.
    choose L hL using fun i j => ((hda i j).isBounded_image hb).exists_norm_le
    refine ⟨∑ i, ∑ j, (L i j).toNNReal, fun i j x hx =>
      (hL i j _ ⟨x, hx, rfl⟩).trans ((Real.le_coe_toNNReal _).trans ?_)⟩
    exact_mod_cast (Finset.single_le_sum (f := fun j => (L i j).toNNReal) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, (L i j).toNNReal)
        (fun _ _ => by positivity) (Finset.mem_univ i))
  obtain ⟨K', hK'⟩ := exists_forall_exists_holderSpace_coeff_and_norm_le hb hLip hα hα1.le Lam L Ka
  obtain ⟨A, B, hA, hB, -, -⟩ := hK' a (fun x hx i j => ha.abs_apply_le hx i j) haC hL hda
  set F := HolderSpace.ofHolderOnWith hα hb hf
  have hF : ∀ x : Ω, F x = f x := HolderSpace.ofHolderOnWith_apply hα hb hf
  obtain ⟨v, ⟨hv, hLv⟩, -⟩ :=
    CkHolderSpaceOn.existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq
      hLip hb hα1 hα hbdry ha.pos (mul_norm_sq_le_toQuadraticForm'_of_apply_eq ha hA) (c := 0)
      (b := B) (fun _ => le_rfl) (-F) φ
  refine ⟨v, hv, fun w hwv x hx => ?_⟩
  -- At `x ∈ Ω`, the equation `L v = -f` reads `∑ᵢⱼ (∂ᵢaⁱʲ ∂ⱼw + aⁱʲ ∂ᵢ∂ⱼw) = -f`.
  have hLx := congrArg (fun g : HolderSpace α Ω ℝ => g ⟨x, hx⟩) hLv
  simpa only [nonDivergenceOperatorL_apply_eq_sum_sum hb hLip hα1.le hA hB v hwv,
    HolderSpace.neg_apply, hF] using hLx

/-- **A classical solution is a weak solution.** Under the hypotheses of
`TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn`, with
the single `α`-Hölder datum `f`, there are `U ∈ H¹(Ω)` and `v ∈ C^{2,α}(Ω)` such that
`U - g ∈ H¹₀(Ω)` and `∫_Ω ⟨a ∇U, ∇ψ⟩ = ∫_Ω f ψ` for every test function `ψ`, `v - φ` vanishes on
`∂Ω`, `U` agrees almost everywhere on `Ω` with `v`, and `∑ᵢⱼ (∂ᵢaⁱʲ ∂ⱼv + aⁱʲ ∂ᵢ∂ⱼv) = -f` on
`Ω`. -/
private theorem exists_sub_mem_w1p0Submodule_and_value_ae_eq_extend
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (ha : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (haC : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) {Ka : ℝ≥0}
    (hda : ∀ i j, HolderOnWith Ka α (fderiv ℝ fun x => a x i j) Ω)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    (φ : CkHolderSpaceOn 2 α Ω ℝ) {g : W1p volume Ω 2}
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend) :
    ∃ (U : W1p volume Ω 2) (v : CkHolderSpaceOn 2 α Ω ℝ), U - g ∈ w1p0Submodule volume Ω 2 ∧
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        ∫ x in Ω, f x * ψ x) ∧
      v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
      W1p.value U =ᵐ[volume.restrict Ω] v.extend ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∑ i, ∑ j,
        (fderiv ℝ (fun y => a y i j) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) *
            fderiv ℝ v.extend x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j) +
          a x i j * fderiv ℝ (fderiv ℝ v.extend) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) = -f x := by
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  -- **A classical solution** `v`. It is the restriction of the `C²` function `w₀ + w₁`, where `w₀`
  -- extends `v - φ` and vanishes on `∂Ω`, and `w₁` extends `φ`.
  obtain ⟨v, hv, hwf⟩ :=
    exists_sub_mem_vanishingOnFrontierSubmodule_and_sum_sum_eq_neg hb hbdry hα hα1 ha haC hda hf φ
  obtain ⟨w₀, hw₀, hw₀v, hw₀0, -⟩ :=
    CkHolderSpaceOn.exists_contDiff_eq_of_mem_vanishingOnFrontierSubmodule hbdry hb hα hv
  obtain ⟨w₁, hw₁, hw₁φ⟩ := CkHolderSpaceOn.exists_contDiff_eq hbdry hb hα φ
  have hwv : ∀ x : Ω, (w₀ + w₁) x = v x := fun x => by
    rw [Pi.add_apply, hw₀v x, hw₁φ x, CkHolderSpaceOn.coe_sub, Pi.sub_apply, sub_add_cancel]
  -- It is represented by `U = U₀ + g` with `U₀ ∈ H¹₀(Ω)`, a weak solution by Green's identity.
  obtain ⟨U₀, hU₀⟩ := exists_w1p0_value_ae_eq_of_contDiff (mu := volume) hb hw₀ hw₀0
  have hU : W1p.value ((U₀ : W1p volume Ω 2) + g) =ᵐ[volume.restrict Ω] w₀ + w₁ := by
    filter_upwards [W1p.value_add_ae (U₀ : W1p volume Ω 2) g, hU₀, hg, ae_restrict_mem hΩm]
      with x h1 h2 h3 hx
    rw [h1, Pi.add_apply, h2, h3, Pi.add_apply, CkHolderSpaceOn.extend_apply_of_mem _ hx,
      ← hw₁φ ⟨x, hx⟩]
  refine ⟨(U₀ : W1p volume Ω 2) + g, v, by rw [add_sub_cancel_right]; exact U₀.property,
    energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_contDiff hb haC (hw₀.add hw₁) hU (hwf _ hwv),
    hv, hU.trans (ae_restrict_of_forall_mem hΩm fun x hx => by
      rw [hwv ⟨x, hx⟩, CkHolderSpaceOn.extend_apply_of_mem _ hx]),
    hwf _ v.extend_apply⟩

/-- **The divergence-form Dirichlet problem is uniquely solvable in `C^{2,α}`.** Let `0 < α < 1`,
let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}` boundary, let `a` be uniformly elliptic on
`Ω`, not necessarily symmetric, with entries `C¹` on `Ω` whose derivatives are `α`-Hölder on `Ω`,
let `f` be `α`-Hölder on `Ω`, let the vector field `G` have a weak divergence `d` on `Ω` which is
`α`-Hölder on `Ω`, and let `φ ∈ C^{2,α}(Ω)` be represented by `g ∈ H¹(Ω)`. Then the Dirichlet
problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`, `u = φ` on `∂Ω`,

has exactly one weak solution: exactly one `u ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)` and
`∫_Ω ⟨a ∇u, ∇ψ⟩ = ∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ` for every test function `ψ`. It agrees almost everywhere
on `Ω` with an element `v` of `C^{2,α}(Ω)` such that `v - φ` vanishes on `∂Ω` and `v` solves the
equation in non-divergence form at every point of `Ω`,

`∑ᵢⱼ (∂ᵢaⁱʲ ∂ⱼv + aⁱʲ ∂ᵢ∂ⱼv) = d - f`.

So the weak solution is the classical solution of the Dirichlet problem for the non-divergence
operator `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ + ∑ⱼ (∑ᵢ ∂ᵢaⁱʲ) ∂ⱼ` in `C^{2,α}(Ω)`, the one given by the method of
continuity (in the `TauCeti.CkHolderSpaceOn` namespace,
`existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq`). The field `G`
itself need not be square integrable: it enters only through `d`. -/
theorem existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_value_ae_eq_extend
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (ha : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (haC : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) {Ka : ℝ≥0}
    (hda : ∀ i j, HolderOnWith Ka α (fderiv ℝ fun x => a x i j) Ω)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kd : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G d)
    (hdH : HolderOnWith Kd α d Ω) (φ : CkHolderSpaceOn 2 α Ω ℝ) {g : W1p volume Ω 2}
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend) :
    (∃! u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 ∧
        ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
          (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            ∫ x in Ω, f x * ψ x) ∧
      ∀ u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 →
        (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
          (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            ∫ x in Ω, f x * ψ x) →
        ∃ v : CkHolderSpaceOn 2 α Ω ℝ,
          v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
          W1p.value u =ᵐ[volume.restrict Ω] v.extend ∧
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∑ i, ∑ j,
            (fderiv ℝ (fun y => a y i j) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) *
                fderiv ℝ v.extend x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j) +
              a x i j * fderiv ℝ (fderiv ℝ v.extend) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
                (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) = d x - f x := by
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  -- The divergence datum is absorbed into the zeroth-order datum `f - d`, `α`-Hölder on `Ω`.
  have hfd : ∀ ψ : 𝓓(Ω, ℝ), (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
      ∫ x in Ω, f x * ψ x = ∫ x in Ω, (f x - d x) * ψ x := fun ψ =>
    hG.setIntegral_inner_gradient_add_setIntegral_mul_eq
      ((hf.continuousOn hα).locallyIntegrableOn hΩm) ψ
  -- The classical solution `v` is a weak solution `U`.
  obtain ⟨U, v, hUg, hU, hv, hUv, hLv⟩ :=
    exists_sub_mem_w1p0Submodule_and_value_ae_eq_extend hb hbdry hα hα1 ha haC hda (hf.sub hdH) φ hg
  have haM : AEStronglyMeasurable a (volume.restrict Ω) :=
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (haC i j).continuousOn).aestronglyMeasurable hΩm
  -- Every weak solution has the boundary values of `U` and solves the same equation, so it is `U`.
  have huniq : ∀ u : W1p volume Ω 2, u - g ∈ w1p0Submodule volume Ω 2 →
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        ∫ x in Ω, (f x - d x) * ψ x) → u = U := fun u hug hu =>
    ha.eq_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq haM aestronglyMeasurable_const
      (gamma := 0) (fun _ _ => by simp) (fun _ _ => le_rfl) hb.measure_lt_top.ne
      (by rw [← sub_sub_sub_cancel_right u U g]; exact (w1p0Submodule volume Ω 2).sub_mem hug hUg)
      fun ψ => (hu ψ).trans (hU ψ).symm
  refine ⟨⟨U, ⟨hUg, fun ψ => (hU ψ).trans (hfd ψ).symm⟩,
    fun u hu => huniq u hu.1 fun ψ => (hu.2 ψ).trans (hfd ψ)⟩, fun u hug hu => ?_⟩
  rw [huniq u hug fun ψ => (hu ψ).trans (hfd ψ)]
  exact ⟨v, hv, hUv, fun x hx => by rw [hLv x hx, Pi.sub_apply, neg_sub]⟩

/-- **`C^{2,α}` regularity of the divergence-form Dirichlet problem with `C^{2,α}` boundary
values.** Let `0 < α < 1`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}` boundary, let `a`
be uniformly elliptic on `Ω`, not necessarily symmetric, with entries `C¹` on `Ω` whose derivatives
are `α`-Hölder on `Ω`, let `f` be `α`-Hölder on `Ω`, let the vector field `G` have a weak divergence
`d` on `Ω` which is `α`-Hölder on `Ω`, and let `φ ∈ C^{2,α}(Ω)`. Let `g ∈ H¹(Ω)` represent `φ`. If
`u ∈ H¹(Ω)` is a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`, `u = φ` on `∂Ω`,

that is `u - g ∈ H¹₀(Ω)` and `∫_Ω ⟨a ∇u, ∇ψ⟩ = ∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ` for every test function `ψ`,
then `u` agrees almost everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` such that `v - φ`
vanishes on `∂Ω`. Every `G` of class `C^{1,α}` on `Ω` qualifies (`ContDiffOn.hasWeakDivergenceOn`).
-/
theorem exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (ha : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (haC : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) {Ka : ℝ≥0}
    (hda : ∀ i j, HolderOnWith Ka α (fderiv ℝ fun x => a x i j) Ω)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kd : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G d)
    (hdH : HolderOnWith Kd α d Ω) (φ : CkHolderSpaceOn 2 α Ω ℝ) {u g : W1p volume Ω 2}
    (hug : u - g ∈ w1p0Submodule volume Ω 2)
    (hg : W1p.value g =ᵐ[volume.restrict Ω] φ.extend)
    (hu : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
      (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in Ω, f x * ψ x) :
    ∃ v : CkHolderSpaceOn 2 α Ω ℝ, v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
      W1p.value u =ᵐ[volume.restrict Ω] v.extend :=
  ((existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_value_ae_eq_extend hb hbdry hα
    hα1 ha haC hda hf hG hdH φ hg).2 u hug hu).imp fun _ hv => ⟨hv.1, hv.2.1⟩

/-- **`C^{2,α}` regularity of the divergence-form Dirichlet problem on a `C^{2,α}` domain.** Let
`0 < α < 1`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}` boundary, let `a` be uniformly
elliptic on `Ω`, not necessarily symmetric, with entries `C¹` on `Ω` whose derivatives are
`α`-Hölder on `Ω`, let `f` be `α`-Hölder on `Ω`, and let the vector field `G` have a weak divergence
`g` on `Ω` which is `α`-Hölder on `Ω`. If `u ∈ H¹₀(Ω)` is a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`, `u = 0` on `∂Ω`,

that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test function `φ`, then `u` agrees almost
everywhere on `Ω` with an element of `C^{2,α}(Ω)` vanishing on `∂Ω`: a function which is `C²` on
`Ω`, whose derivatives through order two are bounded on `Ω`, whose second derivative is `α`-Hölder
on `Ω`, and which tends to `0` at `∂Ω`. Every `G` of class `C^{1,α}` on `Ω` qualifies: its weak
divergence is its classical divergence `tr DG` (`ContDiffOn.hasWeakDivergenceOn`), which is
`α`-Hölder on `Ω` when `DG` is. For `G = 0` the equation is `-∂ᵢ(aⁱʲ ∂ⱼu) = f`. -/
theorem exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (ha : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (haC : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) {Ka : ℝ≥0}
    (hda : ∀ i j, HolderOnWith Ka α (fderiv ℝ fun x => a x i j) Ω)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kg : ℝ≥0} (hG : HasWeakDivergenceOn volume Ω G g)
    (hg : HolderOnWith Kg α g Ω) {u : W1p0 volume Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 (u : W1p volume Ω 2)
      (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) :
    ∃ v ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ,
      W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v.extend := by
  obtain ⟨v, hv, huv⟩ :=
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn hb hbdry hα hα1
      ha haC hda hf hG hg 0 (g := 0) (by simp)
      (by rw [map_zero, CkHolderSpaceOn.extend_zero]; exact Lp.coeFn_zero ..) hu
  exact ⟨v, by simpa using hv, huv⟩

/-- **The global Schauder estimate for the divergence-form Dirichlet problem, uniform in the
coefficients.** Let `0 < α < 1`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}` boundary,
and fix ellipticity constants `λ, Λ` and a bound `K`. There is a constant `C`, depending only on
`Ω`, `α`, `λ`, `Λ` and `K`, with the following property. Let `a` be uniformly elliptic on `Ω` with
constants `λ, Λ`, with entries `C¹` on `Ω` whose derivatives are bounded by `K` and `α`-Hölder with
constant `K` on `Ω`. Let `f` be bounded by `M_f` and `α`-Hölder with constant `K_f` on `Ω`, let the
vector field `G` have a weak divergence `d` on `Ω` bounded by `M_d` and `α`-Hölder with constant
`K_d` there, and let `φ ∈ C^{2,α}(Ω)` be represented by `g ∈ H¹(Ω)`. If `u ∈ H¹(Ω)` is a weak
solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`, `u = φ` on `∂Ω`,

that is `u - g ∈ H¹₀(Ω)` and `∫_Ω ⟨a ∇u, ∇ψ⟩ = ∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ` for every test function `ψ`,
then `u` agrees almost everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` such that `v - φ`
vanishes on `∂Ω` and

`‖v‖_{C^{2,α}(Ω)} ≤ C (M_f + K_f + M_d + K_d + ‖φ‖_{C^{2,α}(Ω)})`.

The `C^{2,α}` norm bounds the values of `v` and its derivatives through order two on `Ω` and the
Hölder constant of `D²v` there. The constant sees the coefficients only through `λ`, `Λ` and their
`C^{1,α}` bound `K`, which is what an estimate for a family of frozen coefficients, such as the
coefficients `x ↦ A(x, u(x))` of a quasilinear equation, needs. -/
theorem exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      (∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) →
      (∀ i j, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖fderiv ℝ (fun y => a y i j) x‖ ≤ K) →
      (∀ i j, HolderOnWith K α (fderiv ℝ fun x => a x i j) Ω) →
      ∀ (f d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (Mf Kf Md Kd : ℝ≥0),
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ Mf) →
      HolderOnWith Kf α f Ω → HasWeakDivergenceOn volume Ω G d →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |d x| ≤ Md) →
      HolderOnWith Kd α d Ω →
      ∀ (φ : CkHolderSpaceOn 2 α Ω ℝ) (u g : W1p volume Ω 2),
      u - g ∈ w1p0Submodule volume Ω 2 → W1p.value g =ᵐ[volume.restrict Ω] φ.extend →
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) →
      ∃ v : CkHolderSpaceOn 2 α Ω ℝ,
        v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
        W1p.value u =ᵐ[volume.restrict Ω] v.extend ∧ ‖v‖ ≤ C * (Mf + Kf + Md + Kd + ‖φ‖) := by
  -- Without `0 < λ` no coefficient field is uniformly elliptic and there is nothing to prove.
  by_cases hlam : 0 < lam
  swap
  · exact ⟨0, le_rfl, fun a ha => absurd ha.pos hlam⟩
  have hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin n)) :=
    hbdry.hasLipschitzGraphBoundary.isLipschitzDomain finrank_euclideanSpace_fin
  -- The non-divergence coefficients have norms bounded by `K'`, and the a priori estimate of the
  -- non-divergence operator holds with these bounds.
  obtain ⟨K', hK'⟩ := exists_forall_exists_holderSpace_coeff_and_norm_le hb hLip hα hα1.le Lam K K
  obtain ⟨C, hC0, hC⟩ :=
    CkHolderSpaceOn.exists_norm_le_mul_norm_nonDivergenceOperatorL_add_norm hLip hb hα hα1 hbdry
      hlam K'
  refine ⟨C, hC0, fun a ha haC hdaK hda f d G Mf Kf Md Kd hfM hf hG hdM hd φ u g hug hg hu => ?_⟩
  -- The weak solution is the classical solution `v`, which solves the non-divergence equation.
  obtain ⟨v, hv, huv, hLv⟩ :=
    (existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_and_value_ae_eq_extend hb hbdry hα
      hα1 ha haC hda hf hG hd φ hg).2 u hug hu
  refine ⟨v, hv, huv, ?_⟩
  obtain ⟨A, B, hA, hB, hAK, hBK⟩ := hK' a (fun x hx i j => ha.abs_apply_le hx i j) haC hdaK hda
  -- Its right-hand side `d - f` as an element of `C^{0,α}(Ω)`, with norm at most `M + K`.
  set F := HolderSpace.ofHolderOnWith hα hb (hd.sub hf)
  have hLF : CkHolderSpaceOn.nonDivergenceOperatorL hLip hb hα1.le A B 0 v = F :=
    HolderSpace.ext fun x => by
      rw [nonDivergenceOperatorL_apply_eq_sum_sum hb hLip hα1.le hA hB v v.extend_apply x,
        hLv x x.property, HolderSpace.ofHolderOnWith_apply, Pi.sub_apply]
  have hF : ‖F‖ ≤ Mf + Kf + Md + Kd := by
    refine (HolderSpace.norm_ofHolderOnWith_le hα hb (M := Md + Mf) (by positivity)
      (fun x hx => ?_) _).trans_eq (by push_cast; ring)
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hdM x hx) (hfM x hx))
  calc ‖v‖ ≤ C * (‖CkHolderSpaceOn.nonDivergenceOperatorL hLip hb hα1.le A B 0 v‖ + ‖φ‖) :=
        hC A B 0 (mul_norm_sq_le_toQuadraticForm'_of_apply_eq ha hA) hAK hBK (by simp)
          (fun _ => le_rfl) v φ hv
    _ ≤ C * (Mf + Kf + Md + Kd + ‖φ‖) := by
      rw [hLF]
      gcongr

/-- **The global Schauder estimate for the divergence-form Dirichlet problem with zero boundary
values, uniform in the coefficients.** Let `0 < α < 1`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set
with `C^{2,α}` boundary, and fix ellipticity constants `λ, Λ` and a bound `K`. There is a constant
`C`, depending only on `Ω`, `α`, `λ`, `Λ` and `K`, such that the following holds for every `a`
uniformly elliptic on `Ω` with constants `λ, Λ`, with entries `C¹` on `Ω` whose derivatives are
bounded by `K` and `α`-Hölder with constant `K` on `Ω`, every `f` bounded by `M_f` and `α`-Hölder
with constant `K_f` on `Ω`, and every vector field `G` with a weak divergence `d` on `Ω` bounded by
`M_d` and `α`-Hölder with constant `K_d` there. If `u ∈ H¹₀(Ω)` is a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`, `u = 0` on `∂Ω`,

that is `∫_Ω ⟨a ∇u, ∇ψ⟩ = ∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ` for every test function `ψ`, then `u` agrees
almost everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` vanishing on `∂Ω` with
`‖v‖_{C^{2,α}(Ω)} ≤ C (M_f + K_f + M_d + K_d)`. -/
theorem exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) (lam Lam : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      (∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) →
      (∀ i j, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖fderiv ℝ (fun y => a y i j) x‖ ≤ K) →
      (∀ i j, HolderOnWith K α (fderiv ℝ fun x => a x i j) Ω) →
      ∀ (f d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (Mf Kf Md Kd : ℝ≥0),
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ Mf) →
      HolderOnWith Kf α f Ω → HasWeakDivergenceOn volume Ω G d →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |d x| ≤ Md) →
      HolderOnWith Kd α d Ω → ∀ u : W1p0 volume Ω 2,
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) →
      ∃ v ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ,
        W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v.extend ∧
          ‖v‖ ≤ C * (Mf + Kf + Md + Kd) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le hb hbdry hα hα1
      lam Lam K
  refine ⟨C, hC0, fun a ha haC hdaK hda f d G Mf Kf Md Kd hfM hf hG hdM hd u hu => ?_⟩
  obtain ⟨v, hv, huv, hvC⟩ := hC a ha haC hdaK hda f d G Mf Kf Md Kd hfM hf hG hdM hd 0 u 0
    (by simp) (by rw [map_zero, CkHolderSpaceOn.extend_zero]; exact Lp.coeFn_zero ..) hu
  exact ⟨v, by simpa using hv, huv, by simpa using hvC⟩

/-- **The global Schauder estimate for the divergence-form Dirichlet problem, normalized by the
ellipticity constant.** Let `0 < α < 1`, let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}`
boundary, and fix `ratio` and `M`. There is a constant `C`, depending only on `Ω`, `α`, `ratio` and
`M`, with the following property. Let `a` be uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, with entries `C¹` on `Ω` whose derivatives are bounded by `K` and `α`-Hölder
with constant `K` on `Ω`, where `K ≤ M λ`. Let `f` be bounded by `M_f` and `α`-Hölder with constant
`K_f` on `Ω`, let the vector field `G` have a weak divergence `d` on `Ω` bounded by `M_d` and
`α`-Hölder with constant `K_d` there, and let `φ ∈ C^{2,α}(Ω)` be represented by `g ∈ H¹(Ω)`. If
`u ∈ H¹(Ω)` is a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`, `u = φ` on `∂Ω`,

that is `u - g ∈ H¹₀(Ω)` and `∫_Ω ⟨a ∇u, ∇ψ⟩ = ∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ` for every test function `ψ`,
then `u` agrees almost everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` such that `v - φ`
vanishes on `∂Ω` and

`‖v‖_{C^{2,α}(Ω)} ≤ C ((M_f + K_f + M_d + K_d) / λ + ‖φ‖_{C^{2,α}(Ω)})`.

Compare `TauCeti.PDE.exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le`,
whose constant depends on `λ`, `Λ` and `K` separately. -/
theorem exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_of_le_mul
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) (ratio : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (lam Lam : ℝ) (K : ℝ≥0)
        (a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      Lam ≤ ratio * lam →
      (∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) →
      (∀ i j, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖fderiv ℝ (fun y => a y i j) x‖ ≤ K) →
      (∀ i j, HolderOnWith K α (fderiv ℝ fun x => a x i j) Ω) → (K : ℝ) ≤ M * lam →
      ∀ (f d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (Mf Kf Md Kd : ℝ≥0),
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ Mf) →
      HolderOnWith Kf α f Ω → HasWeakDivergenceOn volume Ω G d →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |d x| ≤ Md) →
      HolderOnWith Kd α d Ω →
      ∀ (φ : CkHolderSpaceOn 2 α Ω ℝ) (u g : W1p volume Ω 2),
      u - g ∈ w1p0Submodule volume Ω 2 → W1p.value g =ᵐ[volume.restrict Ω] φ.extend →
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) →
      ∃ v : CkHolderSpaceOn 2 α Ω ℝ,
        v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
        W1p.value u =ᵐ[volume.restrict Ω] v.extend ∧
          ‖v‖ ≤ C * ((Mf + Kf + Md + Kd) / lam + ‖φ‖) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le hb hbdry hα hα1
      1 ratio M
  refine ⟨C, hC0, fun lam Lam K a ha hratio haC hdaK hda hKM f d G Mf Kf Md Kd hfM hf hG hdM hd
    φ u g hug hg hu => ?_⟩
  have hlam := ha.pos
  have hinv : ((‖lam⁻¹‖₊ : ℝ≥0) : ℝ) = lam⁻¹ := by
    rw [coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.2 hlam.le)]
  -- The entries of `λ⁻¹ a` and their derivatives are those of `a` divided by `λ`.
  have hentry : ∀ i j, (fun x => (lam⁻¹ • a) x i j) = lam⁻¹ • fun x => a x i j :=
    fun i j => funext fun x => by simp
  have : Invertible lam⁻¹ := invertibleOfNonzero (inv_ne_zero hlam.ne')
  have hderiv : ∀ i j,
      (fderiv ℝ fun x => (lam⁻¹ • a) x i j) = lam⁻¹ • fderiv ℝ fun x => a x i j :=
    fun i j => funext fun x => by rw [hentry]; exact fderiv_const_smul_of_invertible _
  -- Dividing by `λ` turns the bound `K ≤ M λ` into the bound `M` for the new constant.
  have hKM' : K * ‖lam⁻¹‖₊ ≤ M := by
    rw [← NNReal.coe_le_coe]
    simpa using TauCeti.coe_mul_nnnorm_inv_mul_le_of_le_mul (s := 1) hlam (by simpa using hKM)
  -- Dividing a function bounded by `M'` by `λ` divides the bound by `λ`.
  have hscale : ∀ {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M' : ℝ≥0},
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |h x| ≤ M') →
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |(lam⁻¹ • h) x| ≤ M' * ‖lam⁻¹‖₊ :=
    fun hh x hx => by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, coe_nnNorm, Real.norm_eq_abs,
        mul_comm |lam⁻¹|]
      gcongr
      exact hh x hx
  obtain ⟨v, hv, huv, hvC⟩ := hC (lam⁻¹ • a) (ha.inv_smul_of_le_mul hratio)
    (fun i j => by rw [hentry]; exact (haC i j).const_smul lam⁻¹)
    (fun i j x hx => by
      rw [hderiv]
      simp only [Pi.smul_apply, norm_smul, mul_comm ‖lam⁻¹‖]
      calc ‖fderiv ℝ (fun y => a y i j) x‖ * ‖lam⁻¹‖ ≤ K * ‖lam⁻¹‖ := by
            gcongr
            exact hdaK i j x hx
        _ ≤ M := by exact_mod_cast hKM')
    (fun i j => by rw [hderiv]; exact ((hda i j).smul lam⁻¹).mono_const hKM')
    (lam⁻¹ • f) (lam⁻¹ • d) (lam⁻¹ • G) (Mf * ‖lam⁻¹‖₊) (Kf * ‖lam⁻¹‖₊) (Md * ‖lam⁻¹‖₊)
    (Kd * ‖lam⁻¹‖₊) (hscale hfM) (hf.smul lam⁻¹) (hG.const_smul lam⁻¹) (hscale hdM)
    (hd.smul lam⁻¹) φ u g hug hg
    (fun ψ => by simpa only [smul_zero] using energyFormH1_smul_coefficients_eq_of_eq lam⁻¹ (hu ψ))
  refine ⟨v, hv, huv, hvC.trans_eq ?_⟩
  simp only [NNReal.coe_mul, hinv]
  ring

/-- **The global Schauder estimate for the divergence-form Dirichlet problem with zero boundary
values, normalized by the ellipticity constant.** Let `0 < α < 1`, let `Ω ⊆ ℝ^{n+1}` be a bounded
open set with `C^{2,α}` boundary, and fix `ratio` and `M`. There is a constant `C`, depending only
on `Ω`, `α`, `ratio` and `M`, such that the following holds for every `a` uniformly elliptic on `Ω`
with constants `λ ≤ Λ ≤ ratio · λ`, with entries `C¹` on `Ω` whose derivatives are bounded by `K`
and `α`-Hölder with constant `K` on `Ω`, where `K ≤ M λ`, every `f` bounded by `M_f` and `α`-Hölder
with constant `K_f` on `Ω`, and every vector field `G` with a weak divergence `d` on `Ω` bounded by
`M_d` and `α`-Hölder with constant `K_d` there. If `u ∈ H¹₀(Ω)` is a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`, `u = 0` on `∂Ω`,

that is `∫_Ω ⟨a ∇u, ∇ψ⟩ = ∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ` for every test function `ψ`, then `u` agrees
almost everywhere on `Ω` with an element `v` of `C^{2,α}(Ω)` vanishing on `∂Ω` with
`‖v‖_{C^{2,α}(Ω)} ≤ C (M_f + K_f + M_d + K_d) / λ`. -/
theorem exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_of_le_mul
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) (ratio : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (lam Lam : ℝ) (K : ℝ≥0)
        (a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam →
      Lam ≤ ratio * lam →
      (∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) →
      (∀ i j, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ‖fderiv ℝ (fun y => a y i j) x‖ ≤ K) →
      (∀ i j, HolderOnWith K α (fderiv ℝ fun x => a x i j) Ω) → (K : ℝ) ≤ M * lam →
      ∀ (f d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
        (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (Mf Kf Md Kd : ℝ≥0),
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ Mf) →
      HolderOnWith Kf α f Ω → HasWeakDivergenceOn volume Ω G d →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |d x| ≤ Md) →
      HolderOnWith Kd α d Ω → ∀ u : W1p0 volume Ω 2,
      (∀ ψ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
        (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * ψ x) →
      ∃ v ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ,
        W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict Ω] v.extend ∧
          ‖v‖ ≤ C * ((Mf + Kf + Md + Kd) / lam) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_sub_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_and_norm_le_of_le_mul hb hbdry
      hα hα1 ratio M
  refine ⟨C, hC0, fun lam Lam K a ha hratio haC hdaK hda hKM f d G Mf Kf Md Kd hfM hf hG hdM hd u
    hu => ?_⟩
  obtain ⟨v, hv, huv, hvC⟩ := hC lam Lam K a ha hratio haC hdaK hda hKM f d G Mf Kf Md Kd hfM hf hG
    hdM hd 0 u 0 (by simp) (by rw [map_zero, CkHolderSpaceOn.extend_zero]; exact Lp.coeFn_zero ..)
    hu
  exact ⟨v, by simpa using hv, huv, by simpa using hvC⟩

end Regularity

end PDE

end TauCeti
