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
This is the linear step of the regularity bootstrap for quasilinear equations
`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G`, whose frozen coefficient `x ↦ A(x, u(x))` is `C^{1,α}` on `Ω` once
`∇u` is `α`-Hölder on `closure Ω`.

## The argument

* **The divergence datum.** If `G` has weak divergence `d`, then
  `∫_Ω ⟨G, ∇ψ⟩ + ∫_Ω f ψ = ∫_Ω (f - d) ψ` for every test function `ψ`
  (`TauCeti.HasWeakDivergenceOn.setIntegral_inner_gradient_add_setIntegral_mul_eq`), so `u` is a
  weak solution with the single `α`-Hölder datum `f - d`, written `f` below.

* **A classical solution.** Written in non-divergence form, the operator is
  `L w = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼw + ∑ⱼ bʲ ∂ⱼw` with `bʲ = ∑ᵢ ∂ᵢaⁱʲ`. Its coefficients are bounded and
  `α`-Hölder on `Ω`: the derivatives of `a` are bounded since they are Hölder on a bounded set, so
  `a` itself is Lipschitz on the Lipschitz domain `Ω`
  (`Set.IsLipschitzDomain.exists_holderOnWith_of_holderOnWith_fderiv`).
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
  `U₀ + g` a weak solution of the same Dirichlet problem as `u`. Weak solutions in `H¹₀(Ω)` of the
  homogeneous problem vanish, by Lax–Milgram and the Poincaré inequality
  (`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_measure_ne_top`), and
  `u - (U₀ + g)` is one, so `u = v`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 6.14 (the Dirichlet problem in `C^{2,α}`), Theorem 8.3 (uniqueness of weak solutions) and
  the discussion of divergence-form operators at the beginning of Chapter 8.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace NNReal

section Regularity

variable {n : ℕ} {α : ℝ≥0} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- The non-divergence coefficients of `-∂ᵢ(aⁱʲ ∂ⱼ·)` with `C^{1,α}` entries on a bounded Lipschitz
domain: the entries `aⁱʲ` and the sums `∑ᵢ ∂ᵢaⁱʲ` are elements of the bounded `α`-Hölder
functions on `Ω`. -/
private theorem exists_holderSpace_coeff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E') (hα : 0 < α)
    (hα1 : α ≤ 1) {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {Lam : ℝ} (hab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∀ i j, |a x i j| ≤ Lam)
    (haC : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) {Ka : ℝ≥0}
    (hda : ∀ i j, HolderOnWith Ka α (fderiv ℝ fun x => a x i j) Ω) :
    ∃ (A : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ) (B : Fin (n + 1) → HolderSpace α Ω ℝ),
      (∀ i j (x : Ω), A i j x = a x i j) ∧ ∀ j (x : Ω),
        B j x = ∑ i, fderiv ℝ (fun y => a y i j) x (EuclideanSpace.single i 1) := by
  -- The entries are bounded on `Ω` with Hölder derivatives, so they are `α`-Hölder on `Ω`.
  choose C hC using fun i j => hLip.exists_holderOnWith_of_holderOnWith_fderiv hb hα1
    (fun x hx => ((haC i j).differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx))
    (fun x hx => (Real.norm_eq_abs _).trans_le (hab x hx i j)) (hda i j)
  exact ⟨fun i j => HolderSpace.ofHolderOnWith hα hb (hC i j), fun j => ∑ i,
    HolderSpace.ofHolderOnWith hα hb ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i 1)).lipschitzWith.comp_holderOnWith (hda i j)),
    fun i j x => HolderSpace.ofHolderOnWith_apply _ _ _ x, fun j x => by
      rw [HolderSpace.sum_apply]
      exact Finset.sum_congr rfl fun i _ => HolderSpace.ofHolderOnWith_apply _ _ _ x⟩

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
  have hab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∀ i j, |a x i j| ≤ Lam :=
    fun x hx i j => by
      simpa using ha.upper_bound hx (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  -- Solve `L v = -f`, `v = φ` on `∂Ω`, with `L` the non-divergence form of the operator.
  obtain ⟨A, B, hA, hB⟩ := exists_holderSpace_coeff hb hLip hα hα1.le hab haC hda
  set F := HolderSpace.ofHolderOnWith hα hb hf
  have hF : ∀ x : Ω, F x = f x := HolderSpace.ofHolderOnWith_apply hα hb hf
  have hell : ∀ (x : Ω) (ξ : EuclideanSpace ℝ (Fin (n + 1))),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ A i j x).toQuadraticForm' ξ := fun x ξ => by
    rw [show (Matrix.of fun i j ↦ A i j x) = a x from Matrix.ext fun i j => by simp [hA]]
    exact ha.lower_bound x.property ξ
  obtain ⟨v, ⟨hv, hLv⟩, -⟩ :=
    CkHolderSpaceOn.existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq
      hLip hb hα1 hα hbdry ha.pos hell (c := 0) (b := B) (fun _ => le_rfl) (-F) φ
  refine ⟨v, hv, fun w hwv x hx => ?_⟩
  -- At `x ∈ Ω`, the equation `L v = -f` reads `∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼw + ∑ⱼ (∑ᵢ ∂ᵢaⁱʲ) ∂ⱼw = -f`.
  have hLx := congrArg (fun g : HolderSpace α Ω ℝ => g ⟨x, hx⟩) hLv
  simp only [CkHolderSpaceOn.nonDivergenceOperatorL_apply hLip hb hα1.le v hwv,
    HolderSpace.neg_apply, hF, hA, hB, HolderSpace.zero_apply, zero_mul, add_zero] at hLx
  -- Regroup the left side into the two sums of `L v`: swap `+` and the order of the first sum.
  have hsum : ∑ i, ∑ j,
      (fderiv ℝ (fun y => a y i j) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) *
          fderiv ℝ w x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j) +
        a x i j * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) =
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        ∑ j, (∑ i, fderiv ℝ (fun y => a y i j) x (EuclideanSpace.single i 1)) *
          fderiv ℝ w x (EuclideanSpace.single j 1) := by
    simp only [EuclideanSpace.basisFun_apply, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm, Finset.sum_comm (f := fun i j => fderiv ℝ (fun y => a y i j) x
      (EuclideanSpace.single i 1) * fderiv ℝ w x (EuclideanSpace.single j 1))]
  rw [hsum, hLx]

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

/-- **Uniqueness of weak solutions.** On a bounded `Ω`, two weak solutions `u, U ∈ H¹(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼ·) = f`, tested against the test functions, with `u - g` and `U - g` in `H¹₀(Ω)`, are
equal. -/
private theorem eq_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (ha : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (haC : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {u U g : W1p volume Ω 2} (hug : u - g ∈ w1p0Submodule volume Ω 2)
    (hUg : U - g ∈ w1p0Submodule volume Ω 2)
    (hu : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
      ∫ x in Ω, f x * ψ x)
    (hU : ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
      ∫ x in Ω, f x * ψ x) :
    u = U := by
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  have hd : u - U ∈ w1p0Submodule volume Ω 2 := by
    rw [show u - U = (u - g) - (U - g) by abel]
    exact (w1p0Submodule volume Ω 2).sub_mem hug hUg
  have haM : AEStronglyMeasurable a (volume.restrict Ω) :=
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (haC i j).continuousOn).aestronglyMeasurable hΩm
  have hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω) :=
    memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0) ha.upper_nonneg
      haM aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ => ha.upper_bound hx η ξ) (fun _ _ => by simp) (fun _ _ => by simp)
  -- `u - U ∈ H¹₀(Ω)` solves the homogeneous problem, so it vanishes by Lax–Milgram.
  have hzero := forall_energyFormH1_eq_zero_of_forall_testFunction (b := 0) (c := 0) hcoeff
    (u := u - U) fun ψ => by
      rw [energyFormH1_sub_left (b := 0) (c := 0) hcoeff, hu, hU, sub_self]
  have huU : (⟨_, hd⟩ : W1p0 volume Ω 2) = 0 :=
    (ha.existsUnique_forall_energyFormH1_eq_of_measure_ne_top (c := 0) (gamma := 0) haM
      aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => le_rfl) hb.measure_lt_top.ne
      0).unique (fun w => (hzero w).trans (by simp)) fun w => by simp
  exact sub_eq_zero.1 (congrArg Subtype.val huU)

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
      W1p.value u =ᵐ[volume.restrict Ω] v.extend := by
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  -- The divergence datum is absorbed into the zeroth-order datum `f - d`, `α`-Hölder on `Ω`.
  have hfd : ∀ ψ : 𝓓(Ω, ℝ), (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
      ∫ x in Ω, f x * ψ x = ∫ x in Ω, (f x - d x) * ψ x := fun ψ =>
    hG.setIntegral_inner_gradient_add_setIntegral_mul_eq
      ((hf.continuousOn hα).locallyIntegrableOn hΩm) ψ
  -- The classical solution `v` is a weak solution `U` with the boundary values of `u`, so `u = U`.
  obtain ⟨U, v, hUg, hU, hv, hUv, -⟩ :=
    exists_sub_mem_w1p0Submodule_and_value_ae_eq_extend hb hbdry hα hα1 ha haC hda (hf.sub hdH) φ hg
  refine ⟨v, hv, ?_⟩
  rw [eq_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq hb ha haC hug hUg
    (fun ψ => (hu ψ).trans (hfd ψ)) hU]
  exact hUv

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
    ∃! u : W1p volume Ω 2, (u - g ∈ w1p0Submodule volume Ω 2 ∧
        ∀ ψ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 ψ) =
          (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            ∫ x in Ω, f x * ψ x) ∧
      ∃ v : CkHolderSpaceOn 2 α Ω ℝ,
        v - φ ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
        W1p.value u =ᵐ[volume.restrict Ω] v.extend ∧
        ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ∑ i, ∑ j,
          (fderiv ℝ (fun y => a y i j) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) *
              fderiv ℝ v.extend x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j) +
            a x i j * fderiv ℝ (fderiv ℝ v.extend) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
              (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) = d x - f x := by
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  have hfd : ∀ ψ : 𝓓(Ω, ℝ), (∫ x in Ω, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
      ∫ x in Ω, f x * ψ x = ∫ x in Ω, (f x - d x) * ψ x := fun ψ =>
    hG.setIntegral_inner_gradient_add_setIntegral_mul_eq
      ((hf.continuousOn hα).locallyIntegrableOn hΩm) ψ
  obtain ⟨U, v, hUg, hU, hv, hUv, hLv⟩ :=
    exists_sub_mem_w1p0Submodule_and_value_ae_eq_extend hb hbdry hα hα1 ha haC hda (hf.sub hdH) φ hg
  refine ⟨U, ⟨⟨hUg, fun ψ => (hU ψ).trans (hfd ψ).symm⟩, v, hv, hUv, fun x hx => ?_⟩,
    fun u hu => eq_of_sub_mem_w1p0Submodule_of_forall_energyFormH1_eq hb ha haC hu.1.1 hUg
      (fun ψ => (hu.1.2 ψ).trans (hfd ψ)) hU⟩
  rw [hLv x hx, Pi.sub_apply, neg_sub]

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
      (by rw [W1p.value_zero, CkHolderSpaceOn.extend_zero]; exact Lp.coeFn_zero ..) hu
  exact ⟨v, by simpa using hv, huv⟩

end Regularity

end PDE

end TauCeti
