/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.LowerOrder
public import TauCeti.Analysis.PDE.Regularity.CurvedBoundary
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Topology.Instances.Matrix

/-!
# `H²` regularity up to the boundary for weakly coupled elliptic systems

Let `a` be uniformly elliptic and Lipschitz, let `b_{αβ}` and `c_{αβ}` be essentially bounded on
an open set `Ω` of Euclidean space, for indices `α, β` in a finite type, and let `f_β ∈ L²(Ω)`.
A family `u_β ∈ H¹(Ω)` is a weak solution of the weakly coupled system

`-∂ᵢ(aⁱʲ ∂ⱼu_β) = f_β + ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)` in `Ω`

if `∫_Ω ⟨∇v, a ∇u_β⟩ = ∫_Ω (f_β + ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)) v` for every `β` and every
`v ∈ H¹₀(Ω)`. This is the form taken by `∇*∇ + K` on the sections of a vector bundle, read in a
chart and a local orthonormal frame: the principal part is the same scalar operator for every
component, and the components are coupled only through lower-order terms.

Since `u_α ∈ H¹(Ω)` and the coefficients are bounded, the coupling terms lie in `L²(Ω)`
(`TauCeti.PDE.exists_forcing_energyFormH1_principal_eq_of_system`), so each component solves a
scalar equation with an `L²` right-hand side, and the scalar boundary regularity theory applies
to it. This file proves:

* `UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_halfSpace_of_system`: every
  component is `H²` up to a flat boundary portion on which it vanishes;
* `UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_contDiff_graph_of_system`:
  every component is `H²` near a `C²` boundary portion on which all components vanish, on a
  common neighbourhood;
* `UniformlyEllipticOn.exists_lowerOrder_eq_of_contDiff_graph_of_system`: on a
  bounded domain with `C²` boundary, every component of a solution with `u_β ∈ H¹₀(Ω)` lies in
  `H²(Ω)`;
* `UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_contDiff_graph_of_system`:
  the estimate `‖u_β‖_{H²(Ω)} ≤ C (∑_α ‖u_α‖_{H¹(Ω)} + ‖f_β‖_{L²(Ω)})`, with `C` depending only
  on `Ω` and the coefficients;
* `UniformlyEllipticOn.exists_sum_norm_le_of_system`: the energy estimate
  `∑_β ‖u_β‖_{H¹(Ω)} ≤ C (∑_β ‖u_β‖_{L²(Ω)} + ∑_β ‖f_β‖_{L²(Ω)})` for solutions in `H¹₀(Ω)`,
  from Gårding's inequality for each component;
* `UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_norm_value_of_contDiff_graph_of_system`:
  the two combined, `‖u_β‖_{H²(Ω)} ≤ C (∑_α ‖u_α‖_{L²(Ω)} + ∑_α ‖f_α‖_{L²(Ω)})`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorem 4.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace NNReal

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {κ : Type*} [Fintype κ]
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0}
  {b : κ → κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : κ → κ → EuclideanSpace ℝ ι → ℝ}
  {f : κ → Lp ℝ 2 (mu.restrict Omega)} {u : κ → W1p mu Omega 2}

/-- **The forcing of one component of a weakly coupled system.** If `u_β ∈ H¹(Ω)` solve the
system `-∂ᵢ(aⁱʲ ∂ⱼu_β) = f_β + ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)` weakly, with `f_β ∈ L²(Ω)` and
essentially bounded `b_{αβ}, c_{αβ}`, then `u_β` solves the scalar equation `-∂ᵢ(aⁱʲ ∂ⱼu_β) = g`
for some `g ∈ L²(Ω)` with `‖g‖ ≤ ‖f_β‖ + ∑_α ‖Λ_{αβ}‖ ‖u_α‖_{H¹(Ω)}`, where
`Λ_{αβ} : H¹(Ω) → L²(Ω)` is the lower-order operator `w ↦ ⟪b_{αβ}, ∇w⟫ + c_{αβ} w`. -/
theorem exists_forcing_energyFormH1_principal_eq_of_system
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega))
    (hu : ∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
      ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
        c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (β : κ) :
    ∃ g : Lp ℝ 2 (mu.restrict Omega), (∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
        ∫ x in Omega, g x * W1p.value (v : W1p mu Omega 2) x ∂mu) ∧
      ‖g‖ ≤ ‖f β‖ + ∑ α, ‖lowerOrderL (hb α β) (hc α β)‖ * ‖u α‖ := by
  refine ⟨f β + ∑ α, lowerOrderL (hb α β) (hc α β) (u α), fun v ↦ ?_, ?_⟩
  · rw [hu β v]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (f β) (∑ α, lowerOrderL (hb α β) (hc α β) (u α)),
      Lp.coeFn_fun_finsetSum Finset.univ fun α ↦ lowerOrderL (hb α β) (hc α β) (u α),
      ae_all_iff.2 fun α ↦ lowerOrderL_apply_ae (hb α β) (hc α β) (u α)] with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂]
    simp only [h₃]
  · refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    exact Finset.sum_le_sum fun α _ ↦ (lowerOrderL (hb α β) (hc α β)).le_opNorm (u α)

/-- The coupling of a weakly coupled system is bounded by a constant, depending only on the
coefficients, times the sum of the `H¹` norms of the components. -/
private theorem sum_norm_lowerOrderL_mul_le (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega)) (u : κ → W1p mu Omega 2) (β : κ) :
    ∑ α, ‖lowerOrderL (hb α β) (hc α β)‖ * ‖u α‖ ≤
      (∑ α, ∑ β, ‖lowerOrderL (hb α β) (hc α β)‖) * ∑ α, ‖u α‖ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (Finset.single_le_sum (fun β' _ ↦ norm_nonneg (lowerOrderL (hb α β') (hc α β')))
    (Finset.mem_univ β)).trans (Finset.single_le_sum (f := fun α ↦
      ∑ β', ‖lowerOrderL (hb α β') (hc α β')‖) (fun α' _ ↦
        Finset.sum_nonneg fun β' _ ↦ norm_nonneg (lowerOrderL (hb α' β') (hc α' β')))
    (Finset.mem_univ α))

/-- If `q S² ≤ B P² + M S P` with `q > 0` and `B, M, P ≥ 0`, then `S ≤ ((M + B) / q + 1) P`. -/
private theorem le_mul_of_mul_sq_le {q B M S P : ℝ} (hq : 0 < q) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hP : 0 ≤ P) (h : q * S ^ 2 ≤ B * P ^ 2 + M * S * P) : S ≤ ((M + B) / q + 1) * P := by
  by_contra hlt
  rw [not_le] at hlt
  have hA0 : 0 ≤ (M + B) / q := by positivity
  have hSP : P < S := by nlinarith
  have h1 := mul_lt_mul_of_pos_left hlt (mul_pos hq (hP.trans_lt hSP))
  have h3 : q * S * (((M + B) / q + 1) * P) = (M + B + q) * P * S := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hSP.le (mul_nonneg hB hP),
    mul_nonneg (mul_nonneg hq.le hP) (hP.trans hSP.le)]

/-- **The energy estimate for weakly coupled systems.** Let `a` be uniformly elliptic on `Ω` and
let `b_{αβ}, c_{αβ} ∈ L∞(Ω)`. There is a constant `C`, depending only on these data, such that
every weak solution `u_β ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu_β) = f_β + ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)` in `Ω`, `u_β = 0` on `∂Ω`,

with `f_β ∈ L²(Ω)`, satisfies `∑_β ‖u_β‖_{H¹(Ω)} ≤ C (∑_β ‖u_β‖_{L²(Ω)} + ∑_β ‖f_β‖_{L²(Ω)})`.
It follows from Gårding's inequality for each component, the equation tested against the
component itself, and Young's inequality. No boundedness or regularity of `Ω` is assumed. -/
theorem UniformlyEllipticOn.exists_sum_norm_le_of_system [DecidableEq ι]
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ham : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega)) :
    ∃ C : ℝ, ∀ {f : κ → Lp ℝ 2 (mu.restrict Omega)} {u : κ → W1p mu Omega 2},
      (∀ β, u β ∈ w1p0Submodule mu Omega 2) →
      (∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
        ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
          c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∑ β, ‖u β‖ ≤ C * (∑ β, ‖W1p.value (u β)‖ + ∑ β, ‖f β‖) := by
  have hlam : 0 < lam := ha.pos
  set M := ∑ α, ∑ β, ‖lowerOrderL (hb α β) (hc α β)‖
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β' _ ↦
    norm_nonneg (lowerOrderL (hb α β') (hc α β'))
  set q := lam / (2 * (Fintype.card κ + 1))
  have hq : 0 < q := by positivity
  refine ⟨(M + (lam / 2 + 1)) / q + 1, fun {f u} hu0 hu ↦ ?_⟩
  set S := ∑ β, ‖u β‖
  set T := ∑ β, ‖W1p.value (u β)‖
  set F := ∑ β, ‖f β‖
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hcomp (β : κ) : lam / 2 * ‖u β‖ ^ 2 ≤
      (lam / 2 * T + F + M * S) * ‖W1p.value (u β)‖ := by
    obtain ⟨g, hg, hgle⟩ := exists_forcing_energyFormH1_principal_eq_of_system hb hc hu β
    have hgar := ha.garding_energyFormH1_self_norm (beta := 0) (gamma := 0) (b := 0) (c := 0) ham
      aestronglyMeasurable_zero aestronglyMeasurable_zero (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) (u β)
    have hE : energyFormH1 a 0 0 (u β) (u β) ≤ ‖g‖ * ‖W1p.value (u β)‖ := by
      have h := hg ⟨u β, hu0 β⟩
      rw [← dirichletForcing_apply_eq_setIntegral, dirichletForcing_apply] at h
      exact h.trans_le (real_inner_le_norm _ _)
    have hgM : ‖g‖ ≤ F + M * S :=
      hgle.trans (add_le_add (Finset.single_le_sum (fun α _ ↦ norm_nonneg (f α))
        (Finset.mem_univ β)) (sum_norm_lowerOrderL_mul_le hb hc u β))
    have htT : ‖W1p.value (u β)‖ ≤ T :=
      Finset.single_le_sum (fun α _ ↦ norm_nonneg (W1p.value (u α))) (Finset.mem_univ β)
    have ht0 := norm_nonneg (W1p.value (u β))
    have hlT := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htT ht0) (half_pos hlam).le
    rw [zero_pow two_ne_zero, zero_div, add_zero] at hgar
    nlinarith [mul_le_mul_of_nonneg_right hgM ht0]
  have hsum : lam / 2 * ∑ β, ‖u β‖ ^ 2 ≤ (lam / 2 * T + F + M * S) * T := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun β _ ↦ hcomp β
  have hCS : S ^ 2 ≤ (Fintype.card κ + 1) * ∑ β, ‖u β‖ ^ 2 :=
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun β ↦ ‖u β‖)).trans
      (mul_le_mul_of_nonneg_right (by simp) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hqS : q * S ^ 2 ≤ lam / 2 * ∑ β, ‖u β‖ ^ 2 := by
    have hn : (0 : ℝ) < Fintype.card κ + 1 := by positivity
    calc q * S ^ 2 ≤ q * ((Fintype.card κ + 1) * ∑ β, ‖u β‖ ^ 2) := by gcongr
      _ = lam / 2 * ∑ β, ‖u β‖ ^ 2 := by simp only [q]; field_simp
  refine le_mul_of_mul_sq_le hq (by positivity) hM0 (_root_.add_nonneg hT0 hF0) ?_
  nlinarith [mul_nonneg hM0 hS0, mul_nonneg (mul_nonneg hM0 hS0) hF0, mul_nonneg hT0 hF0,
    mul_nonneg hlam.le (mul_nonneg hT0 hF0), mul_nonneg hlam.le (sq_nonneg F), sq_nonneg F]

variable [DecidableEq ι]

/-- **Local `H²` regularity of a weakly coupled system near a flat part of the boundary.** Let
`H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, and let `Ω` and `U` be open with `Ω ∩ U = H ∩ U`. Let `a`
be uniformly elliptic and Lipschitz on `Ω ∩ U`, let `b_{αβ}, c_{αβ} ∈ L∞(Ω)` and `f_β ∈ L²(Ω)`,
and let `u_β ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu_β) = f_β + ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)` weakly in
`Ω`. If the component `u_β` vanishes on `∂Ω ∩ U`, in the sense that `ψ u_β ∈ H¹₀(Ω)` for every
smooth `ψ` compactly supported in `U`, then on every open `V` whose closure is compact and
contained in `U`, the restriction of `u_β` to `Ω ∩ V` lies in `W^{2,2}(Ω ∩ V)`. No boundary
condition on the other components is needed. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_halfSpace_of_system
    {H U V : Opens (EuclideanSpace ℝ ι)} {ν : EuclideanSpace ℝ ι} {c₀ : ℝ} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hΩU : (Omega : Set (EuclideanSpace ℝ ι)) ∩ U = (H : Set (EuclideanSpace ℝ ι)) ∩ U)
    (ha : UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x))
      ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U))
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega))
    (hu : ∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
      ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
        c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu)
    {β : κ} (hu0 : ∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∃ v : W1p0 mu Omega 2,
        W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x ↦ ψ x * W1p.value (u β) x)
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVU : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ U) :
    ∃ W : Wkp mu (Omega ⊓ V) 2 2,
      Wkp.lowerOrder 1 W = W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) (u β) := by
  obtain ⟨g, hg, -⟩ := exists_forcing_energyFormH1_principal_eq_of_system hb hc hu β
  exact ha.exists_lowerOrder_eq_restrictL_of_halfSpace hν hH hΩU hK MemLp.zero MemLp.zero hg hu0
    hV hVU

/-- **Local `H²` regularity of a weakly coupled system near a `C²` boundary portion.** Suppose
that in rigid coordinates `e` centred at `x₀ = e⁻¹ 0`, inside the normal cylinder of half-height
`h₀` and radius `r₀`, the open set `Ω` is the region above the graph of a `C²` function `γ` with
`γ 0 = 0`. Let `W` be an open neighbourhood of `x₀`, let `a` be uniformly elliptic and Lipschitz
on `Ω ∩ W`, let `b_{αβ}, c_{αβ} ∈ L∞(Ω)` and `f_β ∈ L²(Ω)`, and let `u_β ∈ H¹(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼu_β) = f_β + ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)` weakly in `Ω`, every component
vanishing on `∂Ω ∩ W`. Then there is one open neighbourhood `V` of `x₀` such that the
restriction of every `u_β` to `Ω ∩ V` lies in `W^{2,2}(Ω ∩ V)`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_contDiff_graph_of_system
    {W : Opens (EuclideanSpace ℝ ι)} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {h₀ r₀ : ℝ} (hh₀ : 0 < h₀)
    (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ 2 γ)
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : e.symm 0 ∈ W)
    (ha : UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x))
      ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W))
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega))
    (hu : ∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
      ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
        c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hu0 : ∀ β (ψ : EuclideanSpace ℝ ι → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
        W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x ↦ ψ x * W1p.value (u β) x) :
    ∃ V : Opens (EuclideanSpace ℝ ι), e.symm 0 ∈ V ∧ ∀ β,
      ∃ w : Wkp mu (Omega ⊓ V) 2 2, Wkp.lowerOrder 1 w = W1p.restrictL inf_le_left (u β) := by
  choose V hV w hw using fun β ↦ ha.exists_lowerOrder_eq_restrictL_of_contDiff_graph hh₀ hr₀ hγ0
    hγ hgraph hW hK MemLp.zero MemLp.zero
    (exists_forcing_energyFormH1_principal_eq_of_system hb hc hu β).choose_spec.1
    (hu0 β)
  refine ⟨Finset.univ.inf V, ?_, fun β ↦ ?_⟩
  · rw [← SetLike.mem_coe, Opens.coe_finset_inf]
    simp [hV]
  · have hle : Omega ⊓ Finset.univ.inf V ≤ Omega ⊓ V β :=
      inf_le_inf_left _ (Finset.inf_le (Finset.mem_univ β))
    refine ⟨Wkp.restrictL hle 2 (w β), ?_⟩
    rw [Wkp.lowerOrder_restrictL, hw, Wkp.restrictL_one]
    exact W1p.restrictL_restrictL _ _ _

/-- **`H²` regularity up to a `C²` boundary for weakly coupled systems.** Let `Ω` be a bounded
open set with `C²` boundary, described as in
`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_contDiff_graph`, let `a` be uniformly
elliptic and Lipschitz on `Ω`, let `b_{αβ}, c_{αβ} ∈ L∞(Ω)` and `f_β ∈ L²(Ω)`, and let
`u_β ∈ H¹₀(Ω)` solve the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu_β) = f_β + ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)` in `Ω`, `u_β = 0` on `∂Ω`.

Then every `u_β` lies in `H²(Ω)`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_of_contDiff_graph_of_system
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 2 γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x)) Omega)
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega))
    (hu0 : ∀ β, u β ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
      ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
        c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (β : κ) :
    ∃ w : Wkp mu Omega 2 2, Wkp.lowerOrder 1 w = u β :=
  ha.exists_lowerOrder_eq_of_contDiff_graph hΩ hbdry hK MemLp.zero MemLp.zero (hu0 β)
    (exists_forcing_energyFormH1_principal_eq_of_system hb hc hu β).choose_spec.1

/-- With a single component and no coupling,
`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_contDiff_graph_of_system` is the scalar
theorem `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_contDiff_graph`
with `b = c = 0`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 2 γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x)) Omega)
    {g : Lp ℝ 2 (mu.restrict Omega)} {w : W1p mu Omega 2} (hw0 : w ∈ w1p0Submodule mu Omega 2)
    (hw : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 w (v : W1p mu Omega 2) =
      ∫ x in Omega, g x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ W : Wkp mu Omega 2 2, Wkp.lowerOrder 1 W = w :=
  ha.exists_lowerOrder_eq_of_contDiff_graph_of_system (κ := Unit) (b := 0) (c := 0)
    (f := fun _ ↦ g) (u := fun _ ↦ w) hΩ hbdry hK (fun _ _ ↦ MemLp.zero)
    (fun _ _ ↦ MemLp.zero) (fun _ ↦ hw0) (fun _ v ↦ by simpa using hw v) ()

/-- **The `H²` estimate up to a `C²` boundary for weakly coupled systems.** Under the hypotheses
of `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_contDiff_graph_of_system`, there is a
constant `C`, depending only on `Ω` and the coefficients, such that for every family
`f_β ∈ L²(Ω)` and every weak solution `u_β ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu_β) = f_β + ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)` in `Ω`, `u_β = 0` on `∂Ω`,

every `u_β` is the first-order part of some `w_β ∈ W^{2,2}(Ω)` with

`‖w_β‖_{W^{2,2}(Ω)} ≤ C (∑_α ‖u_α‖_{H¹(Ω)} + ‖f_β‖_{L²(Ω)})`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_contDiff_graph_of_system
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 2 γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x)) Omega)
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega)) :
    ∃ C : ℝ, ∀ {f : κ → Lp ℝ 2 (mu.restrict Omega)} {u : κ → W1p mu Omega 2},
      (∀ β, u β ∈ w1p0Submodule mu Omega 2) →
      (∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
        ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
          c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∀ β, ∃ w : Wkp mu Omega 2 2, Wkp.lowerOrder 1 w = u β ∧
        ‖w‖ ≤ C * (∑ α, ‖u α‖ + ‖f β‖) := by
  obtain ⟨C, hC⟩ := ha.exists_lowerOrder_eq_and_norm_le_of_contDiff_graph hΩ hbdry hK
    (mu := mu) MemLp.zero MemLp.zero
  set M := ∑ α, ∑ β, ‖lowerOrderL (hb α β) (hc α β)‖
  refine ⟨max C 0 * (1 + M), fun {f u} hu0 hu β ↦ ?_⟩
  obtain ⟨g, hg, hgle⟩ := exists_forcing_energyFormH1_principal_eq_of_system hb hc hu β
  obtain ⟨w, hw, hwle⟩ := hC (hu0 β) hg
  refine ⟨w, hw, ?_⟩
  have hS : 0 ≤ ∑ α, ‖u α‖ := Finset.sum_nonneg fun α _ ↦ norm_nonneg _
  have hM := sum_norm_lowerOrderL_mul_le hb hc u β
  have huβ : ‖u β‖ ≤ ∑ α, ‖u α‖ :=
    Finset.single_le_sum (fun α _ ↦ norm_nonneg (u α)) (Finset.mem_univ β)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β' _ ↦
    norm_nonneg (lowerOrderL (hb α β') (hc α β'))
  calc ‖w‖ ≤ C * (‖u β‖ + ‖g‖) := hwle
    _ ≤ max C 0 * (‖u β‖ + ‖g‖) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (∑ α, ‖u α‖ + (‖f β‖ + M * ∑ α, ‖u α‖)) := by
      gcongr
      exact hgle.trans (add_le_add le_rfl hM)
    _ ≤ max C 0 * (1 + M) * (∑ α, ‖u α‖ + ‖f β‖) := by
      rw [mul_assoc]
      gcongr
      nlinarith [norm_nonneg (f β)]

/-- **The global `H²` estimate up to a `C²` boundary for weakly coupled systems** (Evans, §6.3.2,
Theorem 4, for systems coupled in lower order). Let `Ω` be a bounded open set with `C²` boundary,
described as in `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_contDiff_graph`, let `a`
be uniformly elliptic and Lipschitz on `Ω`, and let `b_{αβ}, c_{αβ} ∈ L∞(Ω)`. There is a
constant `C`, depending only on `Ω` and the coefficients, such that for every family
`f_β ∈ L²(Ω)` and every weak solution `u_β ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu_β) = f_β + ∑_α (⟪b_{αβ}, ∇u_α⟫ + c_{αβ} u_α)` in `Ω`, `u_β = 0` on `∂Ω`,

every `u_β` is the first-order part of some `w_β ∈ W^{2,2}(Ω)` with

`‖w_β‖_{W^{2,2}(Ω)} ≤ C (∑_α ‖u_α‖_{L²(Ω)} + ∑_α ‖f_α‖_{L²(Ω)})`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_norm_value_of_contDiff_graph_of_system
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 2 γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x)) Omega)
    (hb : ∀ α β, MemLp (b α β) ⊤ (mu.restrict Omega))
    (hc : ∀ α β, MemLp (c α β) ⊤ (mu.restrict Omega)) :
    ∃ C : ℝ, ∀ {f : κ → Lp ℝ 2 (mu.restrict Omega)} {u : κ → W1p mu Omega 2},
      (∀ β, u β ∈ w1p0Submodule mu Omega 2) →
      (∀ β (v : W1p0 mu Omega 2), energyFormH1 a 0 0 (u β) (v : W1p mu Omega 2) =
        ∫ x in Omega, (f β x + ∑ α, (⟪b α β x, W1p.gradient (u α) x⟫_ℝ +
          c α β x * W1p.value (u α) x)) * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∀ β, ∃ w : Wkp mu Omega 2 2, Wkp.lowerOrder 1 w = u β ∧
        ‖w‖ ≤ C * (∑ α, ‖W1p.value (u α)‖ + ∑ α, ‖f α‖) := by
  obtain ⟨C₁, hC₁⟩ :=
    ha.exists_lowerOrder_eq_and_norm_le_of_contDiff_graph_of_system hΩ hbdry hK hb hc
  obtain ⟨C₂, hC₂⟩ := ha.exists_sum_norm_le_of_system
    ((continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
      Omega.isOpen.measurableSet) hb hc
  refine ⟨max C₁ 0 * (max C₂ 0 + 1), fun {f u} hu0 hu β ↦ ?_⟩
  obtain ⟨w, hw, hwle⟩ := hC₁ hu0 hu β
  refine ⟨w, hw, ?_⟩
  have hS := hC₂ hu0 hu
  have hT0 : 0 ≤ ∑ α, ‖W1p.value (u α)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hF0 : 0 ≤ ∑ α, ‖f α‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hfβ : ‖f β‖ ≤ ∑ α, ‖f α‖ :=
    Finset.single_le_sum (fun α _ ↦ norm_nonneg (f α)) (Finset.mem_univ β)
  calc ‖w‖ ≤ C₁ * (∑ α, ‖u α‖ + ‖f β‖) := hwle
    _ ≤ max C₁ 0 * (∑ α, ‖u α‖ + ‖f β‖) := by
      gcongr
      exact le_max_left _ _
    _ ≤ max C₁ 0 * (max C₂ 0 * (∑ α, ‖W1p.value (u α)‖ + ∑ α, ‖f α‖) + ∑ α, ‖f α‖) := by
      gcongr
      exact hS.trans (by gcongr; exact le_max_left _ _)
    _ ≤ max C₁ 0 * (max C₂ 0 + 1) * (∑ α, ‖W1p.value (u α)‖ + ∑ α, ‖f α‖) := by
      rw [mul_assoc]
      gcongr
      nlinarith [le_max_right C₂ 0]

end TauCeti.PDE
