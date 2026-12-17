/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Zero
public import TauCeti.Analysis.PDE.Regularity.Boundary.BoundaryValues
public import TauCeti.Analysis.PDE.Regularity.Boundary.DirichletHolder
import TauCeti.Analysis.Holder.LipschitzDomain
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Topology.MetricSpace.Holder

/-!
# The global Hölder estimate for the Dirichlet problem with general data

Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded Lipschitz domain and let `a` be measurable and uniformly
elliptic on `Ω` with constants `0 < λ ≤ Λ`. Consider the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` in `Ω`, `u = G` on `∂Ω`,

with a scalar datum `f ∈ Lʳ(Ω)`, `r > 1`, `r > n/2`, a vector datum `F ∈ L^q(Ω; ℝⁿ)`, `q > 2`,
`q > n`, and boundary values `G` bounded by `K₀` and `K₁`-Lipschitz on `Ω`. A weak solution is a
`u ∈ H¹(Ω)` with

`a(u, v) = ∫_Ω f v - ∫_Ω F · ∇v` for every `v ∈ H¹₀(Ω)`,

and `u - g ∈ H¹₀(Ω)` for some `g ∈ H¹(Ω)` whose value is `G` almost everywhere on `Ω`. This file
proves that every such `u` is Hölder continuous up to the boundary: it agrees almost everywhere on
`Ω` with a function that is `α`-Hölder on `Ω` with constant

`C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + K₀ + K₁)`,

for every exponent `α` with `0 < α < min α₀ (2 - n/r) (1 - n/q)`, where `α₀ > 0` is a boundary De
Giorgi exponent depending only on `Ω`, `λ`, `Λ` and the normalization of the Haar measure, not on
`r` and `q`, and `C` depends on these and on `r`, `q` and `α`
(`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence`). The Morrey gain `2 - n/r`
cannot be exceeded when `n ≥ 2`, even for the Laplacian on a ball, by
`TauCeti.PDE.exists_memLp_and_mem_w1p0Submodule_forall_energyFormH1_eq_and_not_holderOnWith`.
A function that is Hölder on `Ω` extends uniquely to a Hölder function on the closure of `Ω`, with
the same exponent and constant. No regularity of the coefficients beyond measurability is assumed,
and the constants do not depend on `a` beyond `λ` and `Λ`. This is Gilbarg–Trudinger's global
Hölder estimate, Theorem 8.29, for a uniformly elliptic operator in divergence form without
lower-order terms, with Lipschitz boundary values. The uniformity in the coefficient is what the
compact-map existence theory of quasilinear equations consumes.

When `G` is moreover continuous on `closure Ω`, the solution attains it: `u` agrees almost
everywhere on `Ω` with a function that is `α`-Hölder on `closure Ω`, with the same constant, and
equals `G` at every point of the frontier
(`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_closure_and_eqOn_frontier_add_divergence`).
The Hölder function extends from `Ω` to its closure by its limits
(`HolderOnWith.extendFrom_closure`), and on a bounded Lipschitz domain the condition
`u - g ∈ H¹₀(Ω)` between functions continuous up to the boundary is equality at every frontier
point
(`TauCeti.W1p.sub_mem_w1p0Submodule_iff_eqOn_frontier_of_isLipschitzDomain`).

The supremum of `|u|` obeys the same bound, so `u` is estimated in the norm of the Hölder space
`C^{0,α}(Ω)` (`TauCeti.CkHolderSpaceOn`), the supremum on `Ω` plus the `α`-Hölder seminorm on `Ω`:
`u` agrees almost everywhere on `Ω` with an element `v` of `C^{0,α}(Ω)` with

`‖v‖_{C^{0,α}(Ω)} ≤ C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + K₀ + K₁)`

(`Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_add_divergence`). Every point of `Ω` lies
within `diam Ω` of a frontier point, where the continuous representative takes boundary values
bounded by `K₀`, so the Hölder bound on `closure Ω` bounds `|u|` by `K₀` plus the Hölder constant
times `(diam Ω) ^ α`. The boundary values need not be continuous on `closure Ω`: being Lipschitz on
`Ω`, they extend to a Lipschitz function on the whole space (`LipschitzOnWith.extend_real`). When
the boundary values are given by a function `G` differentiable on `Ω` with `|G| ≤ M₀` and
`‖DG‖ ≤ M₁` there, the estimate reads

`‖v‖_{C^{0,α}(Ω)} ≤ C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + M₀ + M₁)`

(`Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_add_divergence_of_norm_fderiv_le`), with
the `C¹` norm of the boundary values in place of their Lipschitz constant: on a bounded Lipschitz
domain, convex or not, such a `G` is Lipschitz on `Ω` with constant a multiple of `M₀ + M₁`
depending only on `Ω` (`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`).

Dividing `a`, `f` and `F` by `λ` leaves the weak solutions unchanged and normalizes the ellipticity
constants to `1` and `Λ / λ`. So the statement on the closure and the estimate with `C¹` boundary
values also hold with `α₀` and `C` depending on the ellipticity constants only through a bound
`ratio` for `Λ / λ`, uniformly over all `λ > 0`. In the namespace `Set.IsLipschitzDomain` these
are `exists_ae_eq_and_holderOnWith_closure_and_eqOn_frontier_add_divergence_of_le_mul` and
`exists_ae_eq_extend_and_norm_le_add_divergence_of_norm_fderiv_le_of_le_mul`.

## The argument

The two special cases are already proved: a scalar datum with zero boundary values
(`Set.IsLipschitzDomain.exists_holderWith_preciseRepresentative_indicator`), and a divergence
datum with Lipschitz boundary values
(`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_divergence`).
Let `w ∈ H¹₀(Ω)` be the weak solution of `-∂ᵢ(aⁱʲ ∂ⱼw) = f`, given by Lax–Milgram
(`v ↦ ∫_Ω f v` is continuous on `H¹₀(Ω)` because `r > 2n/(n + 2)`). Then `u - w` solves
`-∂ᵢ(aⁱʲ ∂ⱼ(u - w)) = ∂ᵢFⁱ` with the boundary values `G`
(`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_and_sub_eq_neg_setIntegral_inner`), and
`u = (u - w) + w`. Both special cases hold
at every exponent below their own `α₀` and the relevant Morrey gain, so the smaller of the two
exponents `α₀` serves for the sum, and the two Hölder bounds at the common exponent `α` add.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.3 and 8.29.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace Set.IsLipschitzDomain

open TauCeti TauCeti.PDE TauCeti.MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The arithmetic of the constant: the sum of the two Hölder constants is at most the combined
constant times the sum of the data. -/
private theorem mul_add_mul_le {C₁ C₂ P Q K₀ K₁ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) :
    C₂ * (Q + K₀ + K₁) + C₁ * P ≤ (C₁ + C₂) * (P + Q + K₀ + K₁) := by
  have h₁ : 0 ≤ C₁ * (Q + K₀ + K₁) := by positivity
  have h₂ : 0 ≤ C₂ * P := by positivity
  nlinarith

/-- **The global Hölder estimate for the Dirichlet problem with a scalar datum, a divergence datum
and Lipschitz boundary values on a bounded Lipschitz domain.** Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded
Lipschitz domain. There is an exponent `α₀ > 0`, a boundary De Giorgi exponent depending only on
`Ω`, `λ`, `Λ` and the normalization of the additive Haar measure `mu`, with the following property.
Let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let `α` be any exponent with
`0 < α < min α₀ (2 - n/r) (1 - n/q)`. There is `C > 0`, depending only on these quantities, such
that the following holds. Let `a` be measurable and uniformly elliptic on `Ω`
with constants `λ, Λ`, let `f ∈ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ)`, and let `G` be bounded by `K₀` and
`K₁`-Lipschitz on `Ω`. Let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with
boundary values `G`: `a(u, v) = ∫_Ω f v - ∫_Ω F · ∇v` for every `v ∈ H¹₀(Ω)`, and `u - g ∈ H¹₀(Ω)`
for some `g ∈ H¹(Ω)` whose value is `G` almost everywhere on `Ω`. Then `u` agrees almost everywhere
on `Ω` with a function that is `α`-Hölder on `Ω` with constant
`C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + K₀ + K₁)`.

No regularity of the coefficients beyond measurability is assumed. The exponent `α₀` does not
depend on the data exponents `r` and `q`. -/
theorem exists_ae_eq_and_holderOnWith_add_divergence [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {lam Lam : ℝ} :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u g : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      u - g ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      W1p.value g =ᵐ[mu.restrict Omega] G →
      LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
      ∃ v : EuclideanSpace ℝ ι → ℝ, W1p.value u =ᵐ[mu.restrict Omega] v ∧
        HolderOnWith (C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
          (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁)).toNNReal α v Omega := by
  -- `α₀` is the smaller of the exponents of the two special cases.
  obtain ⟨α₁, hα₁, hscalar⟩ :=
    exists_holderWith_preciseRepresentative_indicator (mu := mu) hΩ hb (lam := lam)
      (Lam := Lam)
  obtain ⟨α₂, hα₂, hdiv⟩ :=
    exists_ae_eq_and_holderOnWith_divergence (mu := mu) hΩ hb (lam := lam) (Lam := Lam)
  refine ⟨min α₁ α₂, lt_min hα₁ hα₂, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C₁, hC₁, hscalar⟩ := hscalar hr hrn hα (hαα₀.trans_le (min_le_left _ _)) hαr
  obtain ⟨C₂, hC₂, hdiv⟩ := hdiv hq hqn hα (hαα₀.trans_le (min_le_right _ _)) hαq
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro a f F u g G K₀ K₁ h ha hf hF hug hu hgG hG hG0
  have hlam := h.pos
  -- `u = (u - w) + w`, where `w ∈ H¹₀(Ω)` carries the scalar datum and `u - w` the rest.
  obtain ⟨w', hw, huw⟩ :=
    exists_forall_energyFormH1_eq_setIntegral_and_sub_eq_neg_setIntegral_inner h ha
      hb.measure_lt_top.ne hr
      (mul_two_sub_lt_two_mul_of_lt_two_mul (Nat.cast_nonneg _) (by exact_mod_cast hr) hrn) hf hu
  set w : W1p mu Omega 2 := (w' : W1p mu Omega 2)
  have hw0 : w ∈ w1p0Submodule mu Omega 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1 w'.property
  have huwg : u - w - g ∈ w1p0Submodule mu Omega 2 := by
    rw [sub_right_comm]
    exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule mu Omega 2).toSubmodule.sub_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hug)
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hw0))
  obtain ⟨v₂, hv₂, hv₂H⟩ := hdiv h ha hF huwg huw hgG hG hG0
  refine ⟨v₂ + preciseRepresentative mu ((Omega : Set (EuclideanSpace ℝ ι)).indicator
    (W1p.value w)), ?_, ?_⟩
  · filter_upwards [W1p.ae_eq_preciseRepresentative_indicator w, W1p.value_sub_ae u w, hv₂]
      with x h₁ h₂ h₃
    rw [Pi.add_apply, ← h₁, ← h₃, h₂, Pi.sub_apply, sub_add_cancel]
  -- Both Hölder bounds at the common exponent `α`, added.
  have hsum := hv₂H.add ((hscalar h ha hf hw0 hw).holderOnWith (Omega : Set (EuclideanSpace ℝ ι)))
  refine hsum.mono_const ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  have hP : 0 ≤ (eLpNorm f r (mu.restrict Omega)).toReal / lam := by positivity
  have hQ : 0 ≤ (eLpNorm F q (mu.restrict Omega)).toReal / lam := by positivity
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), mul_div_assoc]
  exact mul_add_mul_le hC₁.le hC₂.le hP hQ K₀.coe_nonneg K₁.coe_nonneg

/-- **The continuous representative up to the boundary, and its boundary values.** Let `Ω ⊆ ℝⁿ`,
`n ≥ 1`, be a bounded Lipschitz domain. There is an exponent `α₀ > 0`, depending only on `Ω`, `λ`,
`Λ` and the normalization of the additive Haar measure `mu`, with the following property. Let
`r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let `α` be any exponent with
`0 < α < min α₀ (2 - n/r) (1 - n/q)`. There is `C > 0`, depending only on these quantities, such
that the following holds. Let `a`, `f`, `F`,
`u`, `g` and `G` be as in `Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence`, so
that `u ∈ H¹(Ω)` is a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with `u - g ∈ H¹₀(Ω)`, and let
the boundary values `G` be moreover continuous on `closure Ω`. Then `u` agrees almost everywhere on
`Ω` with a function `v` that is `α`-Hölder on `closure Ω` with constant
`C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + K₀ + K₁)` and equals `G` at every point of the frontier.

So the weak solution is a function continuous on `closure Ω` attaining its boundary values in the
classical sense, and its trace on the frontier
(`TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn`) is `G`. -/
theorem exists_ae_eq_and_holderOnWith_closure_and_eqOn_frontier_add_divergence [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {lam Lam : ℝ} :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u g : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      u - g ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      W1p.value g =ᵐ[mu.restrict Omega] G →
      LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
      ContinuousOn G (closure (Omega : Set (EuclideanSpace ℝ ι))) →
      ∃ v : EuclideanSpace ℝ ι → ℝ, W1p.value u =ᵐ[mu.restrict Omega] v ∧
        HolderOnWith (C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
          (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁)).toNNReal α v
            (closure (Omega : Set (EuclideanSpace ℝ ι))) ∧
        EqOn v G (frontier (Omega : Set (EuclideanSpace ℝ ι))) := by
  obtain ⟨α₀, hα₀, hreg⟩ :=
    exists_ae_eq_and_holderOnWith_add_divergence (mu := mu) hΩ hb (lam := lam) (Lam := Lam)
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, hreg⟩ := hreg hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, ?_⟩
  intro a f F u g G K₀ K₁ h ha hf hF hug hu hgG hG hG0 hGc
  obtain ⟨v, huv, hv⟩ := hreg h ha hf hF hug hu hgG hG hG0
  -- The Hölder representative on `Ω` extends to the closure with the same constant.
  obtain ⟨hvΩ, hvcl⟩ := hv.extendFrom_closure hα
  have huv' : W1p.value u =ᵐ[mu.restrict Omega] extendFrom (Omega : Set _) v := by
    filter_upwards [huv, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
    rw [hx, hvΩ hxΩ]
  -- Both `u` and `g` are continuous up to the boundary, so `u - g ∈ H¹₀(Ω)` is the classical
  -- boundary condition.
  exact ⟨_, huv', hvcl,
    (W1p.sub_mem_w1p0Submodule_iff_eqOn_frontier_of_isLipschitzDomain ENNReal.ofNat_ne_top hΩ hb
      (hvcl.continuousOn hα) hGc huv' hgG).1 hug⟩

/-- **The continuous representative up to the boundary, normalized by the ellipticity constant.**
Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded Lipschitz domain and fix a bound `ratio` for the ellipticity
ratio. There is an exponent `α₀ > 0`, depending only on `Ω`, `ratio` and the normalization of the
additive Haar measure `mu`, with the following property. Let `r > 1` with `r > n/2`, let `q > 2`
with `q > n`, and let `α` be any exponent with `0 < α < min α₀ (2 - n/r) (1 - n/q)`. There is
`C > 0`, depending only on these quantities, such that the following holds. Let `a` be measurable
and uniformly elliptic on `Ω` with constants `λ ≤ Λ ≤ ratio · λ`, and let `f`, `F`, `u`, `g` and
`G` be as in
`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_closure_and_eqOn_frontier_add_divergence`.
Then `u` agrees almost everywhere on `Ω` with a function `v` that is `α`-Hölder on `closure Ω` with
constant `C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + K₀ + K₁)` and equals `G` at every point of the
frontier.

The boundary values `G` are not divided by `λ`: they scale like the solution. Compare
`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_closure_and_eqOn_frontier_add_divergence`,
whose `α₀` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_ae_eq_and_holderOnWith_closure_and_eqOn_frontier_add_divergence_of_le_mul
    [Nonempty ι] {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u g : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      u - g ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      W1p.value g =ᵐ[mu.restrict Omega] G →
      LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
      ContinuousOn G (closure (Omega : Set (EuclideanSpace ℝ ι))) →
      ∃ v : EuclideanSpace ℝ ι → ℝ, W1p.value u =ᵐ[mu.restrict Omega] v ∧
        HolderOnWith (C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
          (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁)).toNNReal α v
            (closure (Omega : Set (EuclideanSpace ℝ ι))) ∧
        EqOn v G (frontier (Omega : Set (EuclideanSpace ℝ ι))) := by
  obtain ⟨α₀, hα₀, H⟩ :=
    exists_ae_eq_and_holderOnWith_closure_and_eqOn_frontier_add_divergence (mu := mu) hΩ hb
      (lam := 1) (Lam := ratio)
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam a f F u g G K₀ K₁} h hratio ha hf hF hug hu hgG hG hG0 hGc => ?_⟩
  have hlam := h.pos
  -- Apply the estimate at the constants `1, ratio` to `λ⁻¹ a`, `λ⁻¹ f` and `λ⁻¹ F`.
  have key := H (h.inv_smul_of_le_mul hratio) (ha.const_smul lam⁻¹) (hf.const_smul lam⁻¹)
    (hF.const_smul lam⁻¹) hug (fun v => by
      have hs := energyFormH1_smul_coefficients a 0 0 lam⁻¹ u (v : W1p mu Omega 2)
      simp only [smul_zero] at hs
      rw [hs, hu v]
      simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
        mul_sub]) hgG hG hG0 hGc
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg hlam.le, div_one] at key
  obtain ⟨v, hv, hvH, hvG⟩ := key
  exact ⟨v, hv, hvH.mono_const (Real.toNNReal_le_toNNReal (le_of_eq (by ring))), hvG⟩

/-- **The global `C^{0,α}` estimate for the Dirichlet problem with Lipschitz boundary values.**
Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded Lipschitz domain. There is an exponent `α₀ > 0`, depending
only on `Ω`, `λ`, `Λ` and the normalization of the additive Haar measure `mu`, with the following
property. Let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let `α` be any exponent with
`0 < α < min α₀ (2 - n/r) (1 - n/q)`. There is `C > 0`, depending only on these quantities, such
that the following holds. Let `a`, `f`, `F`, `u`, `g` and `G` be as in
`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_add_divergence`, so that `u ∈ H¹(Ω)` is a
weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with `u - g ∈ H¹₀(Ω)`, and the value `G` of `g` is
bounded by `K₀` and `K₁`-Lipschitz on `Ω`. Then `u` agrees almost everywhere on `Ω` with an
element `v` of the Hölder space `C^{0,α}(Ω)` with

`‖v‖_{C^{0,α}(Ω)} ≤ C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + K₀ + K₁)`.

The norm of `C^{0,α}(Ω)` is the supremum of `|v|` on `Ω` plus the `α`-Hölder seminorm of `v` on
`Ω`, and `v` extends uniquely to an `α`-Hölder function on `closure Ω` with the same supremum and
seminorm, so this is the estimate of `u` in `C^{0,α}(closure Ω)`. -/
theorem exists_ae_eq_extend_and_norm_le_add_divergence [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {lam Lam : ℝ} :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u g : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → ℝ} {K₀ K₁ : ℝ≥0},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      u - g ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      W1p.value g =ᵐ[mu.restrict Omega] G →
      LipschitzOnWith K₁ G (Omega : Set (EuclideanSpace ℝ ι)) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ K₀) →
      ∃ v : CkHolderSpaceOn 0 α Omega ℝ, W1p.value u =ᵐ[mu.restrict Omega] v.extend ∧
        ‖v‖ ≤ C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
          (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁) := by
  obtain ⟨α₀, hα₀, hreg⟩ :=
    exists_ae_eq_and_holderOnWith_closure_and_eqOn_frontier_add_divergence (mu := mu) hΩ hb
      (lam := lam) (Lam := Lam)
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C₁, hC₁, hreg⟩ := hreg hr hrn hq hqn hα hαα₀ hαr hαq
  -- Every point of `Ω` is within `diam Ω` of the frontier, where the solution is bounded by `K₀`.
  set D : ℝ := diam (Omega : Set (EuclideanSpace ℝ ι)) ^ (α : ℝ)
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C₁ * (D + 1) + 1, by positivity, ?_⟩
  intro a f F u g G K₀ K₁ h ha hf hF hug hu hgG hG hG0
  -- A Lipschitz extension of the boundary values to the whole space is bounded by `K₀` on
  -- `closure Ω`, and the solution attains it on the frontier.
  obtain ⟨G', hG'L, hGG'⟩ := hG.extend_real
  have hgG' : W1p.value g =ᵐ[mu.restrict Omega] G' := by
    filter_upwards [hgG, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
    rw [hx, hGG' hxΩ]
  have hG'0 : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ ι)), |G' x| ≤ K₀ :=
    closure_minimal (fun x hx => by simpa [hGG' hx] using hG0 x hx)
      (isClosed_le (continuous_abs.comp hG'L.continuous) continuous_const)
  obtain ⟨v, huv, hv, hvG⟩ := hreg h ha hf hF hug hu hgG' hG'L.lipschitzOnWith
    (fun x hx => hG'0 x (subset_closure hx)) hG'L.continuous.continuousOn
  set S : ℝ := (eLpNorm f r (mu.restrict Omega)).toReal / lam +
    (eLpNorm F q (mu.restrict Omega)).toReal / lam + K₀ + K₁
  have hlam := h.pos
  have hK₀S : (K₀ : ℝ) ≤ S := by
    have : 0 ≤ (eLpNorm f r (mu.restrict Omega)).toReal / lam := by positivity
    have : 0 ≤ (eLpNorm F q (mu.restrict Omega)).toReal / lam := by positivity
    linarith [K₁.coe_nonneg]
  have hH : (((C₁ * S).toNNReal : ℝ≥0) : ℝ) = C₁ * S :=
    Real.coe_toNNReal _ (mul_nonneg hC₁.le (K₀.coe_nonneg.trans hK₀S))
  have hsup : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖v x‖ ≤ K₀ + C₁ * S * D := by
    intro x hx
    -- `Ω` is bounded, so it is not the whole space and its frontier is nonempty.
    have hne : (Omega : Set (EuclideanSpace ℝ ι)) ≠ univ := fun he =>
      NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ ι) (he ▸ hb)
    have h := hv.norm_le_add_mul_diam_rpow hb (nonempty_frontier_iff.2 ⟨⟨x, hx⟩, hne⟩)
      (fun z hz => by simpa [hvG hz] using hG'0 z (frontier_subset_closure hz))
      (subset_closure hx)
    rwa [hH] at h
  -- The representative, as an element of `C^{0,α}(Ω)`.
  have hvΩ := hv.mono (subset_closure (s := (Omega : Set (EuclideanSpace ℝ ι))))
  refine ⟨CkHolderSpaceOn.zeroEquivHolderSpace.symm (HolderSpace.ofHolderOnWith hα hb hvΩ), ?_,
    ?_⟩
  · filter_upwards [huv, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
    rw [hx, CkHolderSpaceOn.extend_apply_of_mem _ hxΩ,
      CkHolderSpaceOn.zeroEquivHolderSpace_symm_apply, HolderSpace.ofHolderOnWith_apply]
  · rw [LinearIsometryEquiv.norm_map]
    refine (HolderSpace.norm_ofHolderOnWith_le hα hb (by positivity) hsup hvΩ).trans ?_
    rw [hH]
    nlinarith [mul_nonneg (mul_nonneg hC₁.le (K₀.coe_nonneg.trans hK₀S)) hD0]

/-- **The global `C^{0,α}` estimate for the Dirichlet problem with `C¹` boundary values.** Let
`Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded Lipschitz domain. There is an exponent `α₀ > 0`, depending only on
`Ω`, `λ`, `Λ` and the normalization of the additive Haar measure `mu`, with the following property.
Let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let `α` be any exponent with
`0 < α < min α₀ (2 - n/r) (1 - n/q)`. There is `C > 0`, depending only on these quantities, such
that the following holds. Let `a`, `f`, `F`, `u` and `g` be as in
`Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_add_divergence`, so that `u ∈ H¹(Ω)` is a
weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with `u - g ∈ H¹₀(Ω)`, and let the value `G` of `g` be
differentiable on `Ω` with `|G| ≤ M₀` and `‖DG‖ ≤ M₁` there. Then `u` agrees almost everywhere on
`Ω` with an element `v` of `C^{0,α}(Ω)` with

`‖v‖_{C^{0,α}(Ω)} ≤ C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + M₀ + M₁)`.

So the `C^{0,α}` norm of `u` is bounded by the data and the `C¹` norm of its boundary values. On a
bounded Lipschitz domain the bounds on `G` and `DG` make `G` Lipschitz on `Ω`
(`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`), with a constant depending only on
`Ω`, `M₀` and `M₁`, although `Ω` need not be convex. -/
theorem exists_ae_eq_extend_and_norm_le_add_divergence_of_norm_fderiv_le [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) {lam Lam : ℝ} :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u g : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → ℝ} {M₀ M₁ : ℝ≥0},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      u - g ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      W1p.value g =ᵐ[mu.restrict Omega] G →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), DifferentiableAt ℝ G x) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ M₀) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖fderiv ℝ G x‖ ≤ M₁) →
      ∃ v : CkHolderSpaceOn 0 α Omega ℝ, W1p.value u =ᵐ[mu.restrict Omega] v.extend ∧
        ‖v‖ ≤ C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
          (eLpNorm F q (mu.restrict Omega)).toReal / lam + M₀ + M₁) := by
  obtain ⟨α₀, hα₀, hreg⟩ :=
    exists_ae_eq_extend_and_norm_le_add_divergence (mu := mu) hΩ hb (lam := lam) (Lam := Lam)
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C₁, hC₁, hreg⟩ := hreg hr hrn hq hqn hα hαα₀ hαr hαq
  -- The Lipschitz constant of `G` on `Ω` is at most `L (M₁ + M₀)`, for `L` depending on `Ω` only.
  obtain ⟨L, hL⟩ := hΩ.exists_holderOnWith_of_norm_fderiv_le hb (α := 1) le_rfl
  refine ⟨C₁ * (L + 1), by positivity, ?_⟩
  intro a f F u g G M₀ M₁ h ha hf hF hug hu hgG hGd hG0 hG1
  have hGL : LipschitzOnWith (L * (M₁ + M₀)) G (Omega : Set (EuclideanSpace ℝ ι)) :=
    holderOnWith_one.1 (hL hGd (fun x hx => by simpa [Real.norm_eq_abs] using hG0 x hx) hG1)
  obtain ⟨v, huv, hv⟩ := hreg h ha hf hF hug hu hgG hGL hG0
  refine ⟨v, huv, hv.trans ?_⟩
  have hlam := h.pos
  have : 0 ≤ (eLpNorm f r (mu.restrict Omega)).toReal / lam := by positivity
  have : 0 ≤ (eLpNorm F q (mu.restrict Omega)).toReal / lam := by positivity
  push_cast
  nlinarith [mul_nonneg hC₁.le L.coe_nonneg, mul_nonneg (mul_nonneg hC₁.le L.coe_nonneg)
    (add_nonneg M₀.coe_nonneg M₁.coe_nonneg), M₀.coe_nonneg, M₁.coe_nonneg]

/-- **The global `C^{0,α}` estimate for the Dirichlet problem with `C¹` boundary values,
normalized by the ellipticity constant.** Let `Ω ⊆ ℝⁿ`, `n ≥ 1`, be a bounded Lipschitz domain and
fix a bound `ratio` for the ellipticity ratio. There is an exponent `α₀ > 0`, depending only on
`Ω`, `ratio` and the normalization of the additive Haar measure `mu`, with the following property.
Let `r > 1` with `r > n/2`, let `q > 2` with `q > n`, and let `α` be any exponent with
`0 < α < min α₀ (2 - n/r) (1 - n/q)`. There is `C > 0`, depending only on these quantities, such
that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ ≤ Λ ≤ ratio · λ`, and let `f`, `F`, `u`, `g` and `G` be as in
`Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_add_divergence_of_norm_fderiv_le`, with
`|G| ≤ M₀` and `‖DG‖ ≤ M₁` on `Ω`. Then `u` agrees almost everywhere on `Ω` with an element `v` of
`C^{0,α}(Ω)` with

`‖v‖_{C^{0,α}(Ω)} ≤ C (‖f‖_{Lʳ(Ω)} / λ + ‖F‖_{L^q(Ω)} / λ + M₀ + M₁)`.

The boundary values `G` are not divided by `λ`: they scale like the solution. Compare
`Set.IsLipschitzDomain.exists_ae_eq_extend_and_norm_le_add_divergence_of_norm_fderiv_le`, whose
`α₀` and `C` depend on `λ` and `Λ` separately. -/
theorem exists_ae_eq_extend_and_norm_le_add_divergence_of_norm_fderiv_le_of_le_mul [Nonempty ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r → 2 < (q : ℝ) →
    (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) < 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) < 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u g : W1p mu Omega 2} {G : EuclideanSpace ℝ ι → ℝ} {M₀ M₁ : ℝ≥0},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) →
      MemLp F q (mu.restrict Omega) →
      u - g ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      W1p.value g =ᵐ[mu.restrict Omega] G →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), DifferentiableAt ℝ G x) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), |G x| ≤ M₀) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖fderiv ℝ G x‖ ≤ M₁) →
      ∃ v : CkHolderSpaceOn 0 α Omega ℝ, W1p.value u =ᵐ[mu.restrict Omega] v.extend ∧
        ‖v‖ ≤ C * ((eLpNorm f r (mu.restrict Omega)).toReal / lam +
          (eLpNorm F q (mu.restrict Omega)).toReal / lam + M₀ + M₁) := by
  obtain ⟨α₀, hα₀, H⟩ :=
    exists_ae_eq_extend_and_norm_le_add_divergence_of_norm_fderiv_le (mu := mu) hΩ hb
      (lam := 1) (Lam := ratio)
  refine ⟨α₀, hα₀, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, H⟩ := H hr hrn hq hqn hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam a f F u g G M₀ M₁} h hratio ha hf hF hug hu hgG hGd hG0 hG1 => ?_⟩
  have hlam := h.pos
  -- Apply the estimate at the constants `1, ratio` to `λ⁻¹ a`, `λ⁻¹ f` and `λ⁻¹ F`.
  have key := H (h.inv_smul_of_le_mul hratio) (ha.const_smul lam⁻¹) (hf.const_smul lam⁻¹)
    (hF.const_smul lam⁻¹) hug (fun v => by
      have hs := energyFormH1_smul_coefficients a 0 0 lam⁻¹ u (v : W1p mu Omega 2)
      simp only [smul_zero] at hs
      rw [hs, hu v]
      simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
        mul_sub]) hgG hGd hG0 hG1
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg hlam.le, div_one] at key
  obtain ⟨v, hv, hvn⟩ := key
  exact ⟨v, hv, hvn.trans_eq (by ring)⟩

end Set.IsLipschitzDomain
