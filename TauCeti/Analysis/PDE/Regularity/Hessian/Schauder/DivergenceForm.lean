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
`Ω`, and let the vector field `G` have a weak divergence which is `α`-Hölder on `Ω`, as every `G` of
class `C^{1,α}` on `Ω` does. This file proves that every weak solution `u ∈ H¹₀(Ω)` of

`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`, `u = 0` on `∂Ω`

is an element of `C^{2,α}(Ω)` vanishing on `∂Ω`: it agrees almost everywhere on `Ω` with such an
element (`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn`).
The coefficients and the data are only asked to be regular on `Ω` itself, not on a neighbourhood
of `closure Ω`.
This is the linear step of the regularity bootstrap for quasilinear equations
`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G`, whose frozen coefficient `x ↦ A(x, u(x))` is `C^{1,α}` on `Ω` once
`∇u` is `α`-Hölder on `closure Ω`.

## The argument

* **The divergence datum.** If `G` has weak divergence `g`, then
  `∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ = ∫_Ω (f - g) φ` for every test function `φ`
  (`TauCeti.HasWeakDivergenceOn.setIntegral_inner_gradient_add_setIntegral_mul_eq`), so `u` is a
  weak solution with the single `α`-Hölder datum `f - g`, written `f` below.

* **A classical solution.** Written in non-divergence form, the operator is
  `L w = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼw + ∑ⱼ bʲ ∂ⱼw` with `bʲ = ∑ᵢ ∂ᵢaⁱʲ`. Its coefficients are bounded and
  `α`-Hölder on `Ω`: the derivatives of `a` are bounded since they are Hölder on a bounded set, so
  `a` itself is Lipschitz on the Lipschitz domain `Ω`
  (`Set.IsLipschitzDomain.exists_holderOnWith_of_holderOnWith_fderiv`).
  The Dirichlet problem `L v = -f`, `v = 0` on `∂Ω`, therefore has a solution `v ∈ C^{2,α}(Ω)`
  (Gilbarg–Trudinger, Theorem 6.14; in the `TauCeti.CkHolderSpaceOn` namespace,
  `existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq`).
* **Uniqueness.** `v` is the restriction of a `C²` function `w` on the whole space vanishing on
  `∂Ω` (`TauCeti.CkHolderSpaceOn.exists_contDiff_eq_of_mem_vanishingOnFrontierSubmodule`), hence
  lies in `H¹₀(Ω)` (`TauCeti.PDE.exists_w1p0_value_ae_eq_of_contDiff`), and its first derivatives
  lie in `H¹(Ω)`. By Green's identity
  `∫_Ω ⟨a ∇w, ∇φ⟩ = -∫_Ω (aⁱʲ ∂ᵢ∂ⱼw + (∂ᵢaⁱʲ) ∂ⱼw) φ`
  (`TauCeti.PDE.energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_of_hasWeakLineDerivOn`) it is a
  weak solution of the same Dirichlet problem as `u`. Weak solutions in `H¹₀(Ω)` are unique, by
  Lax–Milgram and the Poincaré inequality
  (`TauCeti.PDE.UniformlyEllipticOn.existsUnique_forall_energyFormH1_eq_of_measure_ne_top`), so
  `u = v`.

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
`TauCeti.PDE.exists_mem_vanishingOnFrontierSubmodule_value_ae_eq_extend_of_contDiffOn`, there is
`v ∈ C^{2,α}(Ω)` vanishing on `∂Ω`, the restriction of a `C²` function `w` on the whole space which
vanishes on `∂Ω` and satisfies `∑ᵢⱼ (∂ᵢaⁱʲ ∂ⱼw + aⁱʲ ∂ᵢ∂ⱼw) = -f` on `Ω`. -/
private theorem exists_mem_vanishingOnFrontierSubmodule_and_sum_sum_eq_neg
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α) (hα : 0 < α)
    (hα1 : α < 1) {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} (ha : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (haC : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω) {Ka : ℝ≥0}
    (hda : ∀ i j, HolderOnWith Ka α (fderiv ℝ fun x => a x i j) Ω)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kf : ℝ≥0} (hf : HolderOnWith Kf α f Ω) :
    ∃ v ∈ CkHolderSpaceOn.vanishingOnFrontierSubmodule 2 α Ω ℝ,
      ∃ w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ 2 w ∧ (∀ x : Ω, w x = v x) ∧
        (∀ z ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), w z = 0) ∧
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
  -- Solve `L v = -f`, `v = 0` on `∂Ω`, with `L` the non-divergence form of the operator.
  obtain ⟨A, B, hA, hB⟩ := exists_holderSpace_coeff hb hLip hα hα1.le hab haC hda
  set F := HolderSpace.ofHolderOnWith hα hb hf
  have hF : ∀ x : Ω, F x = f x := HolderSpace.ofHolderOnWith_apply hα hb hf
  have hell : ∀ (x : Ω) (ξ : EuclideanSpace ℝ (Fin (n + 1))),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ A i j x).toQuadraticForm' ξ := fun x ξ => by
    rw [show (Matrix.of fun i j ↦ A i j x) = a x from Matrix.ext fun i j => by simp [hA]]
    exact ha.lower_bound x.property ξ
  obtain ⟨v, ⟨hv, hLv⟩, -⟩ :=
    CkHolderSpaceOn.existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq
      hLip hb hα1 hα hbdry ha.pos hell (c := 0) (b := B) (fun _ => le_rfl) (-F) 0
  rw [sub_zero] at hv
  -- `v` extends to a `C²` function `w` on the whole space vanishing on `∂Ω`.
  obtain ⟨w, hw, hwv, hw0, -⟩ :=
    CkHolderSpaceOn.exists_contDiff_eq_of_mem_vanishingOnFrontierSubmodule hbdry hb hα hv
  refine ⟨v, hv, w, hw, hwv, hw0, fun x hx => ?_⟩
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
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := Ω.isOpen.measurableSet
  -- The divergence datum is absorbed into the zeroth-order datum `F = f - g`, `α`-Hölder on `Ω`.
  obtain ⟨F, hF, hFu⟩ : ∃ F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, HolderOnWith (Kf + Kg) α F Ω ∧
      ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 (u : W1p volume Ω 2)
        (W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, F x * φ x :=
    ⟨fun x => f x - g x, hf.sub hg, fun φ => by
      rw [hu φ, hG.setIntegral_inner_gradient_add_setIntegral_mul_eq
        ((hf.continuousOn hα).locallyIntegrableOn hΩm) φ]⟩
  -- **A classical solution** `v` of the same problem, extending to a `C²` function `w`, which lies
  -- in `H¹₀(Ω)` and is a weak solution there by Green's identity.
  obtain ⟨v, hv, w, hw, hwv, hw0, hwf⟩ :=
    exists_mem_vanishingOnFrontierSubmodule_and_sum_sum_eq_neg hb hbdry hα hα1 ha haC hda hF
  obtain ⟨U, hU⟩ := exists_w1p0_value_ae_eq_of_contDiff (mu := volume) hb hw hw0
  have hUeq : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 (U : W1p volume Ω 2)
      (W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, F x * φ x :=
    energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_contDiff hb haC hw hU hwf
  -- **Uniqueness** of weak solutions in `H¹₀(Ω)`.
  have haM : AEStronglyMeasurable a (volume.restrict Ω) :=
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (haC i j).continuousOn).aestronglyMeasurable hΩm
  have hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω) :=
    memLp_energyIntegrand_of_bounds (b := 0) (c := 0) (beta := 0) (gamma := 0) ha.upper_nonneg
      haM aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ => ha.upper_bound hx η ξ) (fun _ _ => by simp) (fun _ _ => by simp)
  have hzero := forall_energyFormH1_eq_zero_of_forall_testFunction (b := 0) (c := 0) hcoeff
    (u := ((u - U : W1p0 volume Ω 2) : W1p volume Ω 2)) fun φ => by
      rw [Submodule.coe_sub, energyFormH1_sub_left (b := 0) (c := 0) hcoeff, hFu, hUeq, sub_self]
  have huU : u - U = 0 :=
    (ha.existsUnique_forall_energyFormH1_eq_of_measure_ne_top (c := 0) (gamma := 0) haM
      aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => le_rfl) hb.measure_lt_top.ne
      0).unique (fun w => by rw [hzero w, zero_apply]) fun w => by simp
  refine ⟨v, hv, ?_⟩
  rw [sub_eq_zero.1 huU]
  exact hU.trans (ae_restrict_of_forall_mem hΩm fun x hx => by
    rw [hwv ⟨x, hx⟩, CkHolderSpaceOn.extend_apply_of_mem _ hx])

end Regularity

end PDE

end TauCeti
