/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.WeightCrossing
public import TauCeti.Analysis.ODE.TrajectoryOperator.FreeEndpoint
import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Fredholm
import TauCeti.Analysis.Sobolev.Leibniz

/-!
# Free endpoint variables for the trajectory operator over a common domain

Let `ι : D →L[ℝ] H` embed a Banach space `D` into a Banach space `H`, and let `A(s) : D →L[ℝ] H`
be a family of operators converging at an end of the line to an operator `A₀` with a kernel, as
the asymptotic operator `A₀ = -J ∂ₜ - S` of a Floer cylinder or strip with domain `D = H¹` in
`H = L²` has at a degenerate (Morse–Bott) end. The operator `D_A u = (ι ∘ u)' + A u` from
`Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)` to `Lᵖ(ℝ, H)` is
`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator ι`. On the exponentially weighted spaces
`{u | exp w • u ∈ Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)}` it only sees the solutions decaying to `0`, and the
solutions converging to a nonzero vector `v ∈ ker A₀` are recovered by adjoining `v` as a free
variable, extended into the line by a cutoff `χ`:

`D_extended (u, v) = D_A u + D_A (χ • v)`.

This file carries the finite-dimensional construction of
`TauCeti.Analysis.ODE.TrajectoryOperator.FreeEndpoint`, which is the case `D = H`, `ι = id`, over to
a compactly or otherwise embedded common domain, where `A₀` is unbounded on `H`.

Multiplication by `exp w` identifies the weighted spaces with the unweighted ones and conjugates
`D_A` to the trajectory operator of `A - w' ι`. In these coordinates a free variable `v ∈ D` at an
end with cutoff `χ` contributes the *end tail*

`TauCeti.domainEndTail w χ ι A v = exp w • (χ' • ι v + χ • A v)`,

the weighted image of `χ • v` under `D_A`, defined alongside its finite-dimensional case
`TauCeti.endTail` (`TauCeti.domainEndTail_id`). For a finite family of ends `i` with cutoffs `χ i`
and spaces of free variables `K i ⊆ D`, `TauCeti.WeakDerivStep.domainEndTailL` sends `(v i)ᵢ` to
the class of `∑ i, domainEndTail w (χ i) ι A (v i)` in `Lᵖ(ℝ, H)`, and the extended operator is

`(familyDomainTrajectoryOperator ι AL).coprod (domainEndTailL w χ ι A hmem)`,

with `AL` the class of `A - w' • ι`. The results are:

* **the weighted-tail condition** (`TauCeti.memLp_domainEndTail`, proved together with its
  finite-dimensional case): if `A₀ v = 0` and
  `exp w * |χ| * ‖A - A₀‖` is bounded by a two-sided exponential `C exp (-ε |s|)`, then the end
  tail of `v` lies in every `Lᵖ`. The bound holds when `‖A - A₀‖` decays at a rate `κ` larger than
  the growth rate `δ` of the weight on the support of the cutoff
  (`TauCeti.exp_mul_abs_mul_norm_sub_le`);
* **the weighted conjugation**
  (`TauCeti.hasWeakLineDerivOn_iff_hasWeakLineDerivOn_exp_neg_smul_add`): a path `ξ` solves the
  weighted equation `(ι ∘ ξ)' = w' ι ξ - A ξ - exp w • (S' + A S)` weakly exactly when
  `u = exp (-w) • ξ + S` solves `(ι ∘ u)' + A u = 0` weakly, for any `S` with weak derivative
  `(ι ∘ S)' = S'`;
* **the kernel of the extended operator**
  (`TauCeti.WeakDerivStep.coprod_domainEndTailL_eq_zero_iff`): `(ξ, v)` lies in it exactly when
  `u = exp (-w) • ξ + ∑ i, χ i • v i` solves `(ι ∘ u)' + A u = 0` weakly. Conversely, every weak
  solution `u` whose weighted difference `exp w • (u - ∑ i, χ i • v i)` lies in `Lᵖ(ℝ, D)` comes
  from the kernel
  (`TauCeti.WeakDerivStep.exists_coprod_domainEndTailL_eq_zero_of_hasWeakLineDerivOn`);
* **the index** (`TauCeti.WeakDerivStep.index_coprod_domainEndTailL`): when the weighted operator
  is Fredholm, so is the extended operator
  (`ContinuousLinearMap.IsFredholm.coprod_of_finiteDimensional`), and its index is
  `index D_{A - w' ι} + ∑ i, dim K i`.

**Paths of shifts.** For an operator `B` symmetric through a compact embedding `ι` and a weight
whose slope `w'` tends at `±∞` to values `c±` at which `B - c± ι` is invertible, the weighted
operator, the trajectory operator of the path of shifts `B - w' ι`, is Fredholm
(`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_sub_smul`). Its index is the
signed number of eigenvalues of the pencil `B x = c ι x` between `c₋` and `c₊`
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum`), so
the extended operator has that index plus `∑ i, dim K i`
(`TauCeti.WeakDerivStep.index_coprod_domainEndTailL_sub_smul_eq_finsum_sub_finsum_add`). For a
decay weight below the nonzero spectral gaps of `B` and the free variables `ker B` at both ends,
this is `dim ker B`, the dimension of the family of constant solutions.

## References

* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), 409–447 (weighted spaces with asymptotic
  kernel elements adjoined).
* F. Bourgeois, *A Morse–Bott approach to contact homology*, PhD thesis, Stanford, 2002,
  Chapter 4 (Fredholm theory for Morse–Bott asymptotics, with free asymptotic variables).
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace Set
open scoped ENNReal Topology

namespace TauCeti

section Conjugation

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {ι : D →L[ℝ] H} {A : ℝ → D →L[ℝ] H}

/-- **The weighted conjugation over a common domain.** Let `w` be a `C¹` weight and `S` a path in
`D` with `(ι ∘ S)' = S'` weakly. A path `ξ` in `D` solves the weighted equation
`(ι ∘ ξ)' = w' ι ξ - A ξ - exp w • (S' + A S)` weakly exactly when
`u = exp (-w) • ξ + S` solves `(ι ∘ u)' + A u = 0` weakly. This is the weak counterpart, over a
common domain, of `TauCeti.forall_hasDerivAt_iff_forall_hasDerivAt_exp_neg_smul_add`. -/
theorem hasWeakLineDerivOn_iff_hasWeakLineDerivOn_exp_neg_smul_add {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) {S ξ : ℝ → D} {S' : ℝ → H}
    (hS : HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (S s)) S' 1) :
    HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (ξ s))
        (fun s ↦ deriv w s • ι (ξ s) - A s (ξ s) - Real.exp (w s) • (S' s + A s (S s))) 1 ↔
      HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (Real.exp (-w s) • ξ s + S s))
        (fun s ↦ -A s (Real.exp (-w s) • ξ s + S s)) 1 := by
  have hexp (s : ℝ) : Real.exp (-w s) * Real.exp (w s) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp' (s : ℝ) : Real.exp (w s) * Real.exp (-w s) = 1 := by
    rw [mul_comm, hexp]
  have hderiv (s : ℝ) : deriv (fun s ↦ -w s) s = -deriv w s := deriv.fun_neg
  -- The Leibniz rule for the factor `exp v` of a `C¹` function `v`, applied with `v = ∓w`.
  have hexp_smul {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) {y y' : ℝ → H}
      (h : HasWeakLineDerivOn volume ⊤ y y' 1) :
      HasWeakLineDerivOn volume ⊤ (fun s ↦ Real.exp (v s) • y s)
        (fun s ↦ Real.exp (v s) • (y' s + deriv v s • y s)) 1 := by
    refine (h.contDiffOn_smul_of_ne_zero (ψ := fun s ↦ Real.exp (v s)) hv.exp.contDiffOn
      one_ne_zero).congr_ae_deriv (.of_forall fun s ↦ ?_)
    dsimp only
    rw [fderiv_apply_one_eq_deriv, ((hv.differentiable one_ne_zero s).hasDerivAt.exp).deriv,
      smul_add, smul_smul, mul_comm]
  constructor
  · intro h
    refine ((hexp_smul hw.neg h).add hS).congr_ae (.of_forall fun s ↦ ?_) |>.congr_ae_deriv
      (.of_forall fun s ↦ ?_)
    · simp
    · simp only [Pi.add_apply, hderiv, map_add, map_smul, smul_add, smul_sub, smul_smul, hexp,
        one_smul, neg_smul, mul_comm (Real.exp (-w s)) (deriv w s)]
      module
  · intro h
    refine (hexp_smul hw (h.sub hS)).congr_ae (.of_forall fun s ↦ ?_) |>.congr_ae_deriv
      (.of_forall fun s ↦ ?_)
    · simp [smul_smul, hexp']
    · have hd : Real.exp (w s) * deriv w s * Real.exp (-w s) = deriv w s := by
        rw [mul_right_comm, hexp', one_mul]
      simp only [Pi.sub_apply, map_add, map_smul, add_sub_cancel_right, smul_add, smul_sub,
        smul_neg, smul_smul, hexp', one_smul]
      linear_combination (norm := module) hd • ι (ξ s)

end Conjugation

namespace WeakDerivStep

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H] {w : ℝ → ℝ} {ι : D →L[ℝ] H} {A : ℝ → D →L[ℝ] H}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : Type*} [Fintype κ] {χ : κ → ℝ → ℝ}
  {K : κ → Submodule ℝ D} [∀ i, FiniteDimensional ℝ (K i)]

local notation "μ⊤" => volume.restrict ((⊤ : Opens ℝ) : Set ℝ)

omit [CompleteSpace H] [Fact (1 ≤ p)] [∀ i, FiniteDimensional ℝ (K i)] in
/-- The sum of the end tails of a family of free variables lies in `Lᵖ`. -/
private theorem memLp_sum_domainEndTail
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (domainEndTail w (χ i) ι A v) p) (v : Π i, K i) :
    MemLp (fun s ↦ ∑ i, domainEndTail w (χ i) ι A (v i) s) p μ⊤ :=
  (memLp_finsetSum _ fun i _ ↦ hmem i (v i) (v i).property).restrict _

/-- The **free endpoint variables** of a finite family of ends over a common domain: the map
sending `(v i)ᵢ`, with `v i` in the space `K i ⊆ D` of free variables at the end `i` with cutoff
`χ i`, to the class in `Lᵖ(ℝ, H)` of the sum of their end tails. Adjoining it to the weighted
trajectory operator gives the extended operator
`(familyDomainTrajectoryOperator ι AL).coprod (domainEndTailL w χ ι A hmem)`. -/
def domainEndTailL (w : ℝ → ℝ) (χ : κ → ℝ → ℝ) (ι : D →L[ℝ] H) (A : ℝ → D →L[ℝ] H)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (domainEndTail w (χ i) ι A v) p) :
    (Π i, K i) →L[ℝ] Lp H p μ⊤ :=
  LinearMap.toContinuousLinearMap
    { toFun v := (memLp_sum_domainEndTail hmem v).toLp _
      map_add' v v' := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (.of_forall fun s ↦ ?_)
        simp [domainEndTail_add, Finset.sum_add_distrib]
      map_smul' c v := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun s ↦ ?_)
        simp [domainEndTail_smul, Finset.smul_sum] }

omit [CompleteSpace H] in
theorem domainEndTailL_apply_ae (hmem : ∀ i, ∀ v ∈ K i, MemLp (domainEndTail w (χ i) ι A v) p)
    (v : Π i, K i) :
    domainEndTailL w χ ι A hmem v =ᵐ[μ⊤] fun s ↦ ∑ i, domainEndTail w (χ i) ι A (v i) s :=
  MemLp.coeFn_toLp (memLp_sum_domainEndTail hmem v)

omit [CompleteSpace H] [∀ i, FiniteDimensional ℝ (K i)] in
/-- The end tails of a family of free variables add up to the weighted image
`exp w • (S' + A S)` of `S = ∑ i, χ i • v i` under `u ↦ (ι ∘ u)' + A u`, where
`S' = ∑ i, χ i' • ι v i`. -/
private theorem sum_domainEndTail_apply (v : Π i, K i) (s : ℝ) :
    ∑ i, domainEndTail w (χ i) ι A (v i) s = Real.exp (w s) •
      (∑ i, deriv (χ i) s • ι (v i) + A s (∑ i, χ i s • (v i : D))) := by
  simp [domainEndTail_apply, Finset.smul_sum, Finset.sum_add_distrib, map_sum]

omit [∀ i, FiniteDimensional ℝ (K i)] in
/-- The cutoff extension `S = ∑ i, χ i • v i` of a family of free variables has weak derivative
`(ι ∘ S)' = ∑ i, χ i' • ι v i`. -/
private theorem hasWeakLineDerivOn_sum_cutoff (hχ : ∀ i, ContDiff ℝ 1 (χ i)) (v : Π i, K i) :
    HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (∑ i, χ i s • (v i : D)))
      (fun s ↦ ∑ i, deriv (χ i) s • ι (v i)) 1 := by
  simp only [map_sum, map_smul]
  refine HasWeakLineDerivOn.sum _ fun i _ ↦ ?_
  refine ((hasWeakLineDerivOn_const (ι (v i))).contDiffOn_smul_of_ne_zero (hχ i).contDiffOn
    one_ne_zero).congr_ae_deriv (.of_forall fun s ↦ ?_)
  simp

/-- The weak equation of the extended operator. A class `x ∈ Lᵖ(ℝ, D)` satisfies
`(ι ∘ x)' = -∑ i, end tail of v i - (A - w' ι) x` weakly exactly when
`u = exp (-w) • x + ∑ i, χ i • v i` solves `(ι ∘ u)' + A u = 0` weakly. -/
private theorem hasWeakLineDerivOn_compLpL_iff (hw : ContDiff ℝ 1 w)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
    (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (domainEndTail w (χ i) ι A v) p) (x : Lp D p μ⊤)
    (v : Π i, K i) :
    HasWeakLineDerivOn volume ⊤ (ι.compLpL p μ⊤ x)
        (fun s ↦ (-domainEndTailL w χ ι A hmem v) s - AL s (x s)) 1 ↔
      HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (Real.exp (-w s) • x s + ∑ i, χ i s • (v i : D)))
        (fun s ↦ -A s (Real.exp (-w s) • x s + ∑ i, χ i s • (v i : D))) 1 := by
  rw [← hasWeakLineDerivOn_iff_hasWeakLineDerivOn_exp_neg_smul_add hw
    (hasWeakLineDerivOn_sum_cutoff hχ v)]
  have hx : ⇑(ι.compLpL p μ⊤ x) =ᵐ[μ⊤] fun s ↦ ι (x s) := ι.coeFn_compLpL x
  have hd : (fun s ↦ (-domainEndTailL w χ ι A hmem v) s - AL s (x s)) =ᵐ[μ⊤]
      fun s ↦ deriv w s • ι (x s) - A s (x s) - Real.exp (w s) •
        (∑ i, deriv (χ i) s • ι (v i) + A s (∑ i, χ i s • (v i : D))) := by
    filter_upwards [Lp.coeFn_neg (domainEndTailL w χ ι A hmem v),
      domainEndTailL_apply_ae hmem v, hAL] with s hneg hE hA
    rw [hneg, Pi.neg_apply, hE, hA, sum_domainEndTail_apply]
    simp only [sub_apply, smul_apply]
    abel
  exact ⟨fun h ↦ (h.congr_ae hx).congr_ae_deriv hd,
    fun h ↦ (h.congr_ae hx.symm).congr_ae_deriv hd.symm⟩

/-- **The kernel of the extended operator.** Let `AL` be the class of `A - w' • ι`, the trajectory
operator on the weighted space conjugated by `exp w`. A pair `(ξ, v)` of a path
`ξ ∈ Lᵖ(ℝ, D) ∩ W^{1,p}(ℝ, H)` and free endpoint variables `v` lies in the kernel of the extended
operator exactly when `u = exp (-w) • ξ + ∑ i, χ i • v i` solves `(ι ∘ u)' + A u = 0` weakly. -/
theorem coprod_domainEndTailL_eq_zero_iff (hw : ContDiff ℝ 1 w)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
    (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (domainEndTail w (χ i) ι A v) p)
    (ξ : WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤)) (v : Π i, K i) :
    (familyDomainTrajectoryOperator ι AL).coprod (domainEndTailL w χ ι A hmem) (ξ, v) = 0 ↔
      HasWeakLineDerivOn volume ⊤
        (fun s ↦ ι (Real.exp (-w s) • prev (ι.compLpL p μ⊤) ξ s + ∑ i, χ i s • (v i : D)))
        (fun s ↦ -A s (Real.exp (-w s) • prev (ι.compLpL p μ⊤) ξ s + ∑ i, χ i s • (v i : D)))
        1 := by
  rw [ContinuousLinearMap.coprod_apply, add_eq_zero_iff_eq_neg,
    familyDomainTrajectoryOperator_eq_iff_hasWeakLineDerivOn,
    hasWeakLineDerivOn_compLpL_iff hw hχ hAL hmem]

/-- **Weak solutions with weighted asymptotics come from the kernel.** Let `AL` be the class of
`A - w' • ι`. If `u` solves `(ι ∘ u)' + A u = 0` weakly and its weighted difference
`exp w • (u - ∑ i, χ i • v i)` from the free endpoint variables `v` lies in `Lᵖ(ℝ, D)`, then that
difference is the value of a path `ξ` with `(ξ, v)` in the kernel of the extended operator. This is
the converse of `TauCeti.WeakDerivStep.coprod_domainEndTailL_eq_zero_iff`. -/
theorem exists_coprod_domainEndTailL_eq_zero_of_hasWeakLineDerivOn (hw : ContDiff ℝ 1 w)
    (hχ : ∀ i, ContDiff ℝ 1 (χ i)) {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
    (hAL : AL =ᵐ[μ⊤] fun s ↦ A s - deriv w s • ι)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (domainEndTail w (χ i) ι A v) p) {u : ℝ → D}
    (hu : HasWeakLineDerivOn volume ⊤ (fun s ↦ ι (u s)) (fun s ↦ -A s (u s)) 1) (v : Π i, K i)
    (hv : MemLp (fun s ↦ Real.exp (w s) • (u s - ∑ i, χ i s • (v i : D))) p μ⊤) :
    ∃ ξ : WeakDerivStep volume ⊤ p (ι.compLpL p μ⊤),
      (familyDomainTrajectoryOperator ι AL).coprod (domainEndTailL w χ ι A hmem) (ξ, v) = 0 ∧
        ⇑(prev (ι.compLpL p μ⊤) ξ) =ᵐ[μ⊤]
          fun s ↦ Real.exp (w s) • (u s - ∑ i, χ i s • (v i : D)) := by
  set x := hv.toLp
  -- The weighted difference `x` undoes the change of unknown `u = exp (-w) • x + ∑ i, χ i • v i`.
  have hu' : (fun s ↦ u s) =ᵐ[μ⊤] fun s ↦ Real.exp (-w s) • x s + ∑ i, χ i s • (v i : D) := by
    filter_upwards [hv.coeFn_toLp] with s hs
    rw [hs, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, sub_add_cancel]
  have hux : HasWeakLineDerivOn volume ⊤
      (fun s ↦ ι (Real.exp (-w s) • x s + ∑ i, χ i s • (v i : D)))
      (fun s ↦ -A s (Real.exp (-w s) • x s + ∑ i, χ i s • (v i : D))) 1 := by
    refine (hu.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hu'] with s hs
      rw [hs]
    · filter_upwards [hu'] with s hs
      rw [hs]
  obtain ⟨ξ, hξ, hDξ⟩ := exists_prev_eq_and_familyDomainTrajectoryOperator_eq_of_hasWeakLineDerivOn
    ι AL ((hasWeakLineDerivOn_compLpL_iff hw hχ hAL hmem x v).2 hux)
  refine ⟨ξ, ?_, hξ ▸ hv.coeFn_toLp⟩
  rw [ContinuousLinearMap.coprod_apply, hDξ, neg_add_cancel]

/-- **The index of the extended operator.** If the weighted trajectory operator over the common
domain is Fredholm, adjoining the free endpoint variables raises its index by their number of
dimensions. -/
theorem index_coprod_domainEndTailL {AL : Lp (D →L[ℝ] H) ∞ μ⊤}
    (hD : (familyDomainTrajectoryOperator (p := p) ι AL).IsFredholm)
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (domainEndTail w (χ i) ι A v) p) :
    ((familyDomainTrajectoryOperator (p := p) ι AL).coprod (domainEndTailL w χ ι A hmem)).index =
      (familyDomainTrajectoryOperator (p := p) ι AL).index + ∑ i, (Module.finrank ℝ (K i) : ℤ) := by
  have := hD.finite_ker
  have := hD.finite_coker
  rw [ContinuousLinearMap.index_coprod, Module.finrank_pi_fintype, Nat.cast_sum]

section PathOfShifts

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {ι B : D →L[ℝ] H}
  {lam : ℝ → ℝ} {cbot ctop : ℝ}

open scoped InnerProductSpace

/-- **The path of shifts of a symmetric operator is Fredholm.** Let `ι` be compact and `B` symmetric
through `ι`, and let `λ` be a continuous function with limits `c₋` at `-∞` and `c₊` at `∞`, at which
the shifts `B - c₋ • ι` and `B - c₊ • ι` are invertible. Then `u ↦ (ι ∘ u)' + (B - λ(s) • ι) u` is
Fredholm. -/
theorem isFredholm_familyDomainTrajectoryOperator_sub_smul (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hBbot : (B - cbot • ι).IsInvertible) (hBtop : (B - ctop • ι).IsInvertible)
    {AL : Lp (D →L[ℝ] H) ∞ μ⊤} (hAL : AL =ᵐ[μ⊤] fun s ↦ B - lam s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).IsFredholm := by
  refine isFredholm_familyDomainTrajectoryOperator_of_forall_symm hι (fun s x y ↦ ?_) hBbot hBtop
    hAL (tendsto_const_nhds.sub (hbot.smul_const ι)) (tendsto_const_nhds.sub (htop.smul_const ι))
    fun T ↦ ?_
  · simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hSymm]
  -- On a bounded interval the shifts differ from `B - c₊ • ι` by a bounded multiple of `ι`.
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-T) T) hlam.continuousOn
  refine ⟨C + |ctop|, .of_forall fun s hs x ↦ ?_⟩
  have hdiff : ((B - lam s • ι) - (B - ctop • ι)) x = (ctop - lam s) • ι x := by
    simp [sub_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  gcongr
  calc |ctop - lam s| ≤ |ctop| + |lam s| := abs_sub _ _
    _ ≤ C + |ctop| := by
      rw [add_comm]
      gcongr
      exact Real.norm_eq_abs _ ▸ hC s (Ioo_subset_Icc_self hs)

/-- **The index of the extended operator of a path of shifts.** Let `ι` be compact and `B`
symmetric through `ι`, and let `λ` be a continuous function with limits `c₋` at `-∞` and `c₊` at
`∞`, at which the shifts `B - c₋ • ι` and `B - c₊ • ι` are invertible; for `λ = w'` the operator
`u ↦ (ι ∘ u)' + (B - λ(s) • ι) u` is the trajectory operator of `B` on the spaces weighted by
`exp w`. Adjoining free endpoint variables `K i` gives an operator of index the number of
eigenvalues of the pencil `B x = c • ι x` in `(c₊, c₋)`, minus the number in `(c₋, c₊)`, plus
`∑ i, dim K i`. For a weight with slopes `c₋ < 0 < c₊` below the nonzero spectral gaps of `B` and
the free variables `ker B` at both ends, this is `-dim ker B + 2 dim ker B = dim ker B`, the
dimension of the family of constant solutions. -/
theorem index_coprod_domainEndTailL_sub_smul_eq_finsum_sub_finsum_add (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hBbot : (B - cbot • ι).IsInvertible) (hBtop : (B - ctop • ι).IsInvertible)
    {AL : Lp (D →L[ℝ] H) ∞ μ⊤} (hAL : AL =ᵐ[μ⊤] fun s ↦ B - lam s • ι) {w : ℝ → ℝ}
    {A : ℝ → D →L[ℝ] H} {κ : Type*} [Fintype κ] {χ : κ → ℝ → ℝ} {K : κ → Submodule ℝ D}
    [∀ i, FiniteDimensional ℝ (K i)]
    (hmem : ∀ i, ∀ v ∈ K i, MemLp (domainEndTail w (χ i) ι A v) 2) :
    ((familyDomainTrajectoryOperator (p := 2) ι AL).coprod (domainEndTailL w χ ι A hmem)).index =
      ∑ᶠ c ∈ Ioo ctop cbot, (Module.finrank ℝ (B - c • ι).ker : ℤ) -
        ∑ᶠ c ∈ Ioo cbot ctop, (Module.finrank ℝ (B - c • ι).ker : ℤ) +
          ∑ i, (Module.finrank ℝ (K i) : ℤ) := by
  rw [index_coprod_domainEndTailL (isFredholm_familyDomainTrajectoryOperator_sub_smul hι hSymm
    hlam hbot htop hBbot hBtop hAL) hmem,
    index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymm hlam hbot htop
      hBbot hBtop AL hAL]

end PathOfShifts

end WeakDerivStep

end TauCeti
