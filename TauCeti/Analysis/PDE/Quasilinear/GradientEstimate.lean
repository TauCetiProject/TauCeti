/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Quasilinear.GlobalHolder
import TauCeti.Analysis.Holder.Superposition
import TauCeti.Analysis.PDE.Quasilinear.Regularity
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundaryData
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Global
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Representative
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.Holder

/-!
# The global `C^{1,β}` estimate for quasilinear divergence-form equations

Let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{1,α}` boundary: near each of its frontier points, in
rigid coordinates, `Ω` is the region above the graph of a `C¹` function whose derivative is
`α`-Hölder. Consider the quasilinear Dirichlet problem

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = g` on `∂Ω`,

for `u ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)`, whose coefficient matrix depends on the solution. This file
proves the quantitative form of the global `C^{1,β}` regularity of its weak solutions (in the
`TauCeti.PDE` namespace,
`exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule`).
Fix a range `[-M, M]`, ellipticity constants `λ, Λ`, constants `K_x` and `L`, and a bound `D` on
the data. Let `A(x, s)`, for `s ∈ [-M, M]` only, be uniformly elliptic with constants `λ, Λ` on
`closure Ω`, `α`-Hölder in `x` with constant `K_x` and Lipschitz in `s` with constant `L`. Let the
Hölder constant of `G` on `closure Ω`, the norm of `f` in `L^q(Ω)` and the norm of `u - g` in
`H¹(Ω)` be at most `D`. Let the boundary datum `g` have a continuous representative bounded by `D`
on `Ω`, and a gradient that agrees almost everywhere with a field bounded by `D` and `α`-Hölder with
constant at most `D` on `closure Ω`. If `|u| ≤ M` almost everywhere, then `∇u` agrees almost
everywhere on `Ω` with a function that is `β`-Hölder on `closure Ω` with constant `C`, and bounded
there by `C`, for every `0 < β < 1` with `β ≤ α` and `β ≤ 1 - (n + 1) / q`. The constant `C` depends
only on `Ω`, its boundary charts, `n`, `α`, `β`, `q`, `λ`, `Λ`, `M`, `K_x`, `L` and `D`, and not on
`A`, `G`, `f`, `g` or `u` otherwise. For zero boundary values, `u ∈ H¹₀(Ω)`, this is
`TauCeti.PDE.exists_holderOnWith_gradient_closure_and_norm_le_quasilinear`.

The estimate is also stated normalized by the ellipticity constant: if `Λ ≤ ratio · λ`, the
constants of `A` are `K_x λ` and `L λ`, and the bounds on `G` and `f` are `D λ`, then the constant
depends on `ratio` in place of `λ, Λ`, and holds for every `λ > 0` (in the `TauCeti.PDE` namespace,
`exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule_of_le_mul`
and `exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_le_mul`). Dividing `A`, `G`
and `f` by `λ` does not change the weak solutions, and reduces these to the estimates at the
ellipticity constants `1, ratio`.

So only the constants of `A` on the range of the solution enter, as in the qualitative theorem
`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_quasilinear_eq`,
which this makes quantitative. No bound on `G` itself is needed, only on its
Hölder constant: adding a constant to `G` does not change the equation, since constants have zero
divergence (`TauCeti.PDE.energyFormH1_quasilinear_eq_setIntegral_sub_setIntegral_neg_inner`). The
bound `M` on `u` is an input of the estimate; in the classical theory it is supplied separately, by
a maximum principle.

## The argument

Outside `[-M, M]` the coefficient is replaced by `A(x, max (-M) (min M s))`, which is uniformly
elliptic, `α`-Hölder in `x` and Lipschitz in `s` for every `s`
(`TauCeti.PDE.uniformlyEllipticOn_and_holderOnWith_and_lipschitzWith_max_neg_min`), and gives the
same equation since `|u| ≤ M` (`TauCeti.PDE.energyFormH1_max_neg_min_eq_of_ae_abs_le`). Every
constant below is chosen before the coefficient, which is what makes the estimate uniform.

* **The boundary datum.** The continuous representative `w` of `g` has derivative `Dg` on `Ω`, so on
  the Lipschitz domain `Ω` it is Lipschitz with a constant bounded in terms of `D`
  (`TauCeti.W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq`).
* **De Giorgi up to the boundary.** The global Hölder estimate for quasilinear equations
  (`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear`), whose exponent `γ₀` and
  constant depend only on `Ω`, `λ`, `Λ` and the exponents, makes `u` agree almost everywhere with
  a `γ₀`-Hölder function `v`, with constant bounded by the norms of `f` in `Lʳ(Ω)`, `n + 1 < r < q`,
  and of `G - G(x₀)` in `L^{n+3}(Ω)`, and by the bound and Lipschitz constant of `w`, all bounded in
  terms of `D`.
* **Schauder.** The coefficient frozen at the extension of `v` to `closure Ω` is
  `min α γ₀`-Hölder on `closure Ω` with a constant bounded in terms of `K_x`, `L` and the constant
  of `v` (`HolderOnWith.superposition`). The global Schauder estimate for linear equations with
  boundary values (`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule`),
  uniform over coefficients with bounded Hölder constants, bounds the Hölder constant and the
  supremum of a representative `h₁` of `∇u` on `closure Ω`.
* **Lipschitz.** The function `v` is continuous and bounded by `M` on `Ω`, and `∇u` agrees with the
  continuous bounded field `h₁`, so on the Lipschitz domain `Ω` the function `v` is Lipschitz with
  constant a multiple of `sup ‖h₁‖ + M`, by the same lemma as for the boundary datum.
* **Schauder again.** The coefficient frozen at `v` is now `min α 1`-Hölder with a constant
  bounded in terms of the data, and a second application of the linear estimate gives the
  exponent `β`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.29 and 8.33, and Chapter 13 (gradient Hölder estimates for quasilinear equations,
  given a bound on the solution).
* O. A. Ladyzhenskaya, N. N. Ural'tseva, *Linear and Quasilinear Elliptic Equations*, Academic
  Press, 1968, Chapter 4, Section 6.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti

namespace PDE

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-! ### De Giorgi up to the boundary, with constants -/

/-- **De Giorgi up to the boundary, with constants.** On a bounded Lipschitz domain `Ω ⊆ ℝⁿ⁺¹`,
for `n + 1 < q`, `λ, Λ` and a bound `D` on the data, there are an exponent `γ₀ ∈ (0, 1]` and a
constant `K` such that every weak solution `u ∈ H¹(Ω)` of `-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` with
`u - g ∈ H¹₀(Ω)` agrees almost everywhere with a `γ₀`-Hölder function on `Ω` with constant `K`,
whenever `A(x, s)` is, for every `s`, uniformly elliptic with constants `λ, Λ`, Hölder in `x` and
Lipschitz in `s` on `closure Ω`, the Hölder constant of `G` is at most `D`, `‖f‖_{L^q(Ω)} ≤ D`, and
the value of `g` is bounded by `D` and `D`-Lipschitz on `Ω`. -/
private theorem exists_holderOnWith_value_of_quasilinear_eq
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hΩL : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E) {α : ℝ≥0}
    (hα : 0 < α) {q : ℝ≥0∞} (hq : 2 ≤ q) (hqn : (n : ℝ≥0∞) + 1 < q) (lam Lam : ℝ) (D : ℝ≥0) :
    ∃ γ₀ K : ℝ≥0, 0 < γ₀ ∧ γ₀ ≤ 1 ∧ ∀ {u g : W1p volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kx L KG : ℝ≥0},
      (∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        (fun x => A x s) lam Lam) →
      (∀ s, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzWith L fun s => matrixBilinearForm (A x s)) →
      HolderOnWith KG α G (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) → KG ≤ D →
      MemLp f q (volume.restrict Ω) → (eLpNorm f q (volume.restrict Ω)).toReal ≤ D →
      u - g ∈ w1p0Submodule volume Ω 2 → W1p.value g =ᵐ[volume.restrict Ω] w →
      LipschitzOnWith D w Ω → (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |w x| ≤ D) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        W1p.value u =ᵐ[volume.restrict Ω] v ∧ HolderOnWith K γ₀ v Ω := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨r, γ₀, C₀, hrq, hγ₀, hγ₀1, hC₀, hDG⟩ :=
    hΩL.exists_le_and_ae_eq_and_holderOnWith_quasilinear (mu := volume) hΩ lam Lam
      (by simpa using hqn)
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
  set d := diam (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  obtain ⟨cf, hcf⟩ := exists_eLpNorm_le_mul_eLpNorm_of_le (μ := μ) (E := ℝ) hrq
  set BG := (μ univ ^ (((Fintype.card (Fin (n + 1)) + 2 : ℝ≥0) : ℝ≥0∞).toReal⁻¹) *
    ENNReal.ofReal (D * d ^ (α : ℝ))).toReal
  refine ⟨γ₀, (C₀ * (cf * D / lam + BG / lam + D + D)).toNNReal, hγ₀, by exact_mod_cast hγ₀1,
    fun {u g A G f w Kx L KG} hA hAx hAs hG hKG hf hfD hug hgw hwL hw0 hu => ?_⟩
  have hlam : 0 < lam := (hA 0).pos
  obtain ⟨hAΩ, hAm, hAc⟩ := caratheodory_of_holderOnWith hα hA (fun _ => ⟨Kx, fun s _ => hAx s⟩)
    fun _ => ⟨L, fun x hx => (hAs x hx).lipschitzOnWith.mono (subset_univ _)⟩
  -- Shift `G` by its value at a point of `Ω`, so that it is bounded by `D d^α`.
  obtain ⟨c, hGc⟩ : ∃ c, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ‖-(G x - c)‖ ≤ D * d ^ (α : ℝ) := by
    rcases (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · exact ⟨0, by simp [h]⟩
    refine ⟨G x₀, fun x hx => (norm_neg _).trans_le ?_⟩
    rw [← dist_eq_norm]
    exact ((hG.mono_const hKG).dist_le (subset_closure hx) (subset_closure hx₀)).trans (by
      gcongr; exact dist_le_diam_of_mem hΩ.closure (subset_closure hx) (subset_closure hx₀))
  have hGtop : MemLp G ⊤ μ := hG.memLp_top hα hΩ.closure Ω.isOpen.measurableSet subset_closure
  have hFtop : MemLp (fun x => -(G x - c)) ⊤ μ := (hGtop.sub (memLp_const c)).neg
  obtain ⟨v, huv, hv⟩ := hDG (u := u) (g := g) (G := w) (K₀ := D) (K₁ := D)
    (F := fun x => -(G x - c)) hAΩ hAm hAc (hf.mono_exponent hrq) (hFtop.mono_exponent le_top) hug
    (energyFormH1_quasilinear_eq_setIntegral_sub_setIntegral_neg_inner hAΩ hAm hAc
      ((hGtop.sub (memLp_const c)).mono_exponent le_top) (hf.mono_exponent hq) hu) hgw hwL hw0
  refine ⟨v, huv, hv.mono_const (Real.toNNReal_le_toNNReal ?_)⟩
  -- The data norms are bounded in terms of `D`.
  have hfr : (eLpNorm f r μ).toReal ≤ cf * D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hfD cf.coe_nonneg)
    simpa using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_ne_top) (hcf f)
  have hFr : (eLpNorm (fun x => -(G x - c)) ((Fintype.card (Fin (n + 1)) + 2 : ℝ≥0) : ℝ≥0∞)
      μ).toReal ≤ BG :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (measure_ne_top μ univ)) ENNReal.ofReal_ne_top) (eLpNorm_le_of_ae_bound
        hFtop.aestronglyMeasurable (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hGc))
  gcongr

/-! ### The Schauder step -/

/-- **One Schauder step with constants.** Let `Ω ⊆ ℝⁿ⁺¹` be bounded with `C^{1,α}` boundary, let
`α' ≤ α`, `α' ≤ γ`, `α' ≤ 1`, and let `0 < β < 1` with `β ≤ α'` and `β ≤ 1 - (n + 1) / q`. Given
`λ, Λ`, constants `K_x, L, K_w` and a bound `D` on the data, there is a constant `C` with the
following property. Let `A(x, s)` be, for every `s`, uniformly elliptic with constants `λ, Λ` and
`α`-Hölder in `x` with constant `K_x` on `closure Ω`, and `L`-Lipschitz in `s`. Let `G` have Hölder
constant at most `D` on `closure Ω` and let `‖f‖_{L^q(Ω)} ≤ D`. Let `g ∈ H¹(Ω)` have a gradient
that agrees almost everywhere with a field `Dg`, bounded by `D` and `α`-Hölder with constant at most
`D` on `closure Ω`, and let `u ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)` and `‖u - g‖ ≤ D` agree almost
everywhere with a function `w` that is `γ`-Hölder on `closure Ω` with constant `K_w`. If `u` is a
weak solution of `-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G`, then `∇u` agrees almost everywhere with a
function that is `β`-Hölder on `closure Ω` with constant `C` and bounded there by `C`. -/
private theorem exists_holderOnWith_gradient_of_holderOnWith_value
    {α α' γ β : ℝ≥0} (hα'α : α' ≤ α) (hα'γ : α' ≤ γ) (hα'1 : α' ≤ 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hβα' : β ≤ α') {q : ℝ≥0∞} (hq : 2 ≤ q) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (ψ : E → ℝ) (h₀ r₀ : ℝ)
        (Kψ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ ψ 0 = 0 ∧ ContDiff ℝ 1 ψ ∧
          HolderWith Kψ α (fderiv ℝ ψ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ ψ z.snd < z.fst))
    (lam Lam : ℝ) (Kx L Kw D : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u g : W1p volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {KG Kg : ℝ≥0},
      (∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        (fun x => A x s) lam Lam) →
      (∀ s, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzWith L fun s => matrixBilinearForm (A x s)) →
      HolderOnWith KG α G (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) → KG ≤ D →
      MemLp f q (volume.restrict Ω) → (eLpNorm f q (volume.restrict Ω)).toReal ≤ D →
      u - g ∈ w1p0Submodule volume Ω 2 → ‖u - g‖ ≤ D →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) → Kg ≤ D →
      (∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖Dg y‖ ≤ D) →
      HolderOnWith Kw γ w (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
      W1p.value u =ᵐ[volume.restrict Ω] w →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith C.toNNReal β h (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
        ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖h y‖ ≤ C := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), edist x y ≤ d :=
    ⟨_, fun _ hx _ hy => Metric.edist_le_diam_of_mem hΩ.closure hx hy⟩
  obtain ⟨C, hC, H⟩ := exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule hβ hβ1 hβα'
    hq hβq hΩ (forall_frontier_chart_of_le hα'α hα'1 hbdry) lam Lam
    (Kx * d ^ ((α : ℝ) - α') + L * (Kw * d ^ ((γ : ℝ) - α')) : ℝ≥0)
  set Q : ℝ := D * d ^ ((α : ℝ) - α') + D + D + D * d ^ ((α : ℝ) - α') + D with hQ_def
  refine ⟨C * Q, by positivity,
    fun {u g A G Dg f w KG Kg} hA hAx hAs hG hKG hf hfD hug hugD hDg hDgK hKg hDgM hw huw hu => ?_⟩
  -- The coefficient frozen at `w` is `α'`-Hölder on `closure Ω`.
  have haK := (hw.of_le hd hα'γ).superposition (mapsTo_univ _ _)
    (fun s _ => (hAx s).of_le hd hα'α) fun x hx => (hAs x hx).lipschitzOnWith
  have hu' : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (w x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in Ω, f x * φ x := fun φ => by
    rw [← hu φ]
    exact energyFormH1_congr_ae (huw.mono fun x hx => by rw [hx]) .rfl .rfl _ _
  obtain ⟨h, hae, hK, hsup⟩ := H (UniformlyEllipticOn.apply_of_forall hA w) haK le_rfl
    (hG.of_le hd hα'α) hf hug hDg (hDgK.of_le hd hα'α) hDgM hu'
  -- The right-hand side of the linear estimate is at most `C Q`.
  have hQ : C * ((KG * d ^ ((α : ℝ) - α') : ℝ≥0) + (eLpNorm f q (volume.restrict Ω)).toReal +
      ‖u - g‖ + (Kg * d ^ ((α : ℝ) - α') : ℝ≥0) + D) ≤ C * Q := by
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [hQ_def]
    push_cast
    gcongr
  exact ⟨h, hae, hK.mono_const (Real.toNNReal_le_toNNReal hQ), fun y hy => (hsup y hy).trans hQ⟩

/-! ### The global estimate -/

/-- **The global `C^{1,β}` estimate for quasilinear equations with boundary values.** Let
`Ω ⊆ ℝⁿ⁺¹` be a bounded open set with `C^{1,α}` boundary: for every frontier point `x` there are
rigid coordinates `e` with `e x = 0` and a `C¹` function `ψ` with `ψ 0 = 0` and `α`-Hölder
derivative such that, inside a normal cylinder, `Ω` is the region above the graph of `ψ`. Let
`0 < β < 1` with `β ≤ α`, let `2 ≤ q ≤ ∞` with `β ≤ 1 - (n + 1) / q`, where `(n + 1) / ∞ = 0`, and
fix `λ, Λ`, a range bound `M ≥ 0`, constants `K_x, L` and a bound `D` on the data. There is a
constant `C ≥ 0` such that the following holds.

Let `A(x, s)` be, for `s ∈ [-M, M]`, uniformly elliptic with constants `λ, Λ` on `closure Ω`,
`α`-Hölder in `x ∈ closure Ω` with constant `K_x` and Lipschitz in `s ∈ [-M, M]` with constant `L`.
Let `G` be `α`-Hölder on `closure Ω` with constant at most `D` and let `f ∈ L^q(Ω)` with
`‖f‖_{L^q(Ω)} ≤ D`. Let the boundary datum `g ∈ H¹(Ω)` agree almost everywhere on `Ω` with a
function `w` continuous on `Ω` with `|w| ≤ D`, and let `∇g` agree almost everywhere on `Ω` with a
field `Dg` that is `α`-Hölder on `closure Ω` with constant at most `D` and bounded there by `D`.
Let `u ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)`, `‖u - g‖_{H¹(Ω)} ≤ D` and `|u| ≤ M` almost everywhere on
`Ω` be a weak solution of

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`, `u = g` on `∂Ω`,

that is `∫_Ω ⟨A(x, u) ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test function `φ`. Then `∇u`
agrees almost everywhere on `Ω` with a function that is `β`-Hölder on `closure Ω` with constant `C`
and bounded there by `C`.

The constant depends only on `Ω`, its boundary charts, `n`, `α`, `β`, `q`, `λ`, `Λ`, `M`, `K_x`,
`L` and `D`: only the constants of `A` on the range `[-M, M]` of the solution enter, and of the
boundary datum only bounds on its values and on the `C^{0,α}` norm of its gradient. -/
theorem exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule
    {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (ψ : E → ℝ) (h₀ r₀ : ℝ)
        (Kψ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ ψ 0 = 0 ∧ ContDiff ℝ 1 ψ ∧
          HolderWith Kψ α (fderiv ℝ ψ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ ψ z.snd < z.fst))
    (lam Lam : ℝ) {M : ℝ} (hM : 0 ≤ M) (Kx L D : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u g : W1p volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {KG Kg : ℝ≥0},
      (∀ s ∈ Icc (-M) M, UniformlyEllipticOn
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (fun x => A x s) lam Lam) →
      (∀ s ∈ Icc (-M) M, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) →
      HolderOnWith KG α G (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) → KG ≤ D →
      MemLp f q (volume.restrict Ω) → (eLpNorm f q (volume.restrict Ω)).toReal ≤ D →
      u - g ∈ w1p0Submodule volume Ω 2 → ‖u - g‖ ≤ D →
      W1p.value g =ᵐ[volume.restrict Ω] w → ContinuousOn w Ω →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |w x| ≤ D) →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) → Kg ≤ D →
      (∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖Dg y‖ ≤ D) →
      (∀ᵐ x ∂volume.restrict Ω, |W1p.value u x| ≤ M) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith C.toNNReal β h (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
        ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖h y‖ ≤ C := by
  have hα : 0 < α := hβ.trans_le hβα
  have hΩL : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E :=
    isLipschitzDomain_of_contDiffAt fun x hx => by
      obtain ⟨e, ψ, h₀, r₀, -, hex, hh₀, hr₀, hψ0, hψ, -, hgraph⟩ := hbdry x hx
      exact ⟨e, ψ, h₀, r₀, hex, hh₀, hr₀, hψ0, hψ.contDiffAt, hgraph⟩
  -- Continuous representatives with continuous bounded gradients are Lipschitz on `Ω`.
  obtain ⟨CL, hCL⟩ :=
    W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq (μ := volume) hΩ hΩL (p := 2)
  obtain ⟨γ₀, Kv, hγ₀, hγ₀1, hDG⟩ := exists_holderOnWith_value_of_quasilinear_eq hΩ hΩL hα hq
    (natCast_add_one_lt_of_le_one_sub_div (NNReal.coe_pos.2 hβ) (zero_lt_two.trans_le hq).ne' hβq)
    lam Lam (D + CL * (D + D))
  -- The first Schauder step, at the exponent `β₁ = min β (min α γ₀)`.
  have hβ₁ : 0 < min β (min α γ₀) := lt_min hβ (lt_min hα hγ₀)
  obtain ⟨C₁, -, H₁⟩ := exists_holderOnWith_gradient_of_holderOnWith_value (min_le_left _ _)
    (min_le_right _ _) ((min_le_right _ _).trans hγ₀1) hβ₁ ((min_le_left _ _).trans_lt hβ1)
    (min_le_right _ _) hq (le_trans (by exact_mod_cast min_le_left _ _) hβq) hΩ hbdry lam Lam
    Kx L Kv D
  -- The second Schauder step, at the exponent `β`, for a solution which is Lipschitz.
  obtain ⟨C₂, hC₂, H₂⟩ := exists_holderOnWith_gradient_of_holderOnWith_value (min_le_left _ _)
    (min_le_right _ _) (min_le_right _ _) hβ hβ1 (le_min hβα hβ1.le) hq hβq hΩ hbdry lam Lam Kx L
    (CL * (C₁.toNNReal + M.toNNReal)) D
  refine ⟨C₂, hC₂, fun {u g A G Dg f w KG Kg} hA hAx hAs hG hKG hf hfD hug hugD hgw hwc hw0 hDg hDgK
    hKg hDgM huM hu => ?_⟩
  obtain ⟨hA', hAx', hAs'⟩ :=
    uniformlyEllipticOn_and_holderOnWith_and_lipschitzWith_max_neg_min hM hA hAx hAs
  -- `u` solves the equation with the coefficient truncated outside `[-M, M]`.
  have hu' := fun φ => (energyFormH1_max_neg_min_eq_of_ae_abs_le huM 0 0 _).trans (hu φ)
  -- The value `w` of `g` is `C_L (D + D)`-Lipschitz on `Ω`.
  obtain ⟨-, hwL⟩ := hCL (M := D) (L := D) hgw hwc hw0 hDg
    ((hDgK.continuousOn hα).mono subset_closure) fun x hx => hDgM x (subset_closure hx)
  -- De Giorgi, then the first Schauder step.
  obtain ⟨v, huv, hv⟩ := hDG hA' hAx' hAs' hG (hKG.trans le_self_add) hf
    (hfD.trans (by exact_mod_cast le_self_add)) hug hgw (hwL.weaken le_add_self)
    (fun x hx => (hw0 x hx).trans (by exact_mod_cast le_self_add)) hu'
  obtain ⟨w₁, hw₁v, hw₁⟩ := hv.exists_eqOn_holderOnWith_closure hγ₀
  have huw : ∀ {w}, EqOn w v Ω → W1p.value u =ᵐ[volume.restrict Ω] w :=
    fun hw => huv.trans (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => (hw hx).symm)
  obtain ⟨h₁, hae₁, hK₁, hsup₁⟩ :=
    H₁ hA' hAx' hAs' hG hKG hf hfD hug hugD hDg hDgK hKg hDgM hw₁ (huw hw₁v) hu'
  -- `v` is bounded by `M` on `Ω`, and its gradient `h₁` by `C₁`, so `v` is Lipschitz on `Ω`.
  have hvc : ContinuousOn v Ω := hv.continuousOn hγ₀
  have hvM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |v x| ≤ M.toNNReal := by
    refine ContinuousOn.le_of_ae_le (μ := volume) Ω.isOpen hvc.abs continuousOn_const ?_
    filter_upwards [huv, huM] with x h1 h2
    rwa [← h1, Real.coe_toNNReal _ hM]
  obtain ⟨-, hvL⟩ := hCL (L := C₁.toNNReal) huv hvc hvM hae₁
    ((hK₁.continuousOn hβ₁).mono subset_closure)
    fun x hx => (hsup₁ x (subset_closure hx)).trans (Real.le_coe_toNNReal _)
  obtain ⟨w₂, hw₂v, hw₂⟩ := (holderOnWith_one.2 hvL).exists_eqOn_holderOnWith_closure one_pos
  exact H₂ hA' hAx' hAs' hG hKG hf hfD hug hugD hDg hDgK hKg hDgM hw₂ (huw hw₂v) hu'

/-- **The global `C^{1,β}` estimate for quasilinear equations.** Let `Ω ⊆ ℝⁿ⁺¹` be a bounded open
set with `C^{1,α}` boundary: for every frontier point `x` there are rigid coordinates `e` with
`e x = 0` and a `C¹` function `ψ` with `ψ 0 = 0` and `α`-Hölder derivative such that, inside a
normal cylinder, `Ω` is the region above the graph of `ψ`. Let `0 < β < 1` with `β ≤ α`, let
`2 ≤ q ≤ ∞` with `β ≤ 1 - (n + 1) / q`, where `(n + 1) / ∞ = 0`, and fix `λ, Λ`, a range bound
`M ≥ 0`, constants `K_x, L` and a bound `D` on the data. There is a constant `C ≥ 0` such that the
following holds.

Let `A(x, s)` be, for `s ∈ [-M, M]`, uniformly elliptic with constants `λ, Λ` on `closure Ω`,
`α`-Hölder in `x ∈ closure Ω` with constant `K_x` and Lipschitz in `s ∈ [-M, M]` with constant `L`.
Let `G` be `α`-Hölder on `closure Ω` with constant at most `D`, let `f ∈ L^q(Ω)` with
`‖f‖_{L^q(Ω)} ≤ D`, and let `u ∈ H¹₀(Ω)` with `‖u‖_{H¹(Ω)} ≤ D` and `|u| ≤ M` almost everywhere on
`Ω` be a weak solution of

`-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`,

that is `∫_Ω ⟨A(x, u) ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test function `φ`. Then `∇u`
agrees almost everywhere on `Ω` with a function that is `β`-Hölder on `closure Ω` with constant `C`
and bounded there by `C`.

The constant depends only on `Ω`, its boundary charts, `n`, `α`, `β`, `q`, `λ`, `Λ`, `M`, `K_x`,
`L` and `D`: only the constants of `A` on the range `[-M, M]` of the solution enter. This is the
case `g = 0` of the estimate with boundary values (in the `TauCeti.PDE` namespace,
`exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule`). -/
theorem exists_holderOnWith_gradient_closure_and_norm_le_quasilinear
    {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (ψ : E → ℝ) (h₀ r₀ : ℝ)
        (Kψ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ ψ 0 = 0 ∧ ContDiff ℝ 1 ψ ∧
          HolderWith Kψ α (fderiv ℝ ψ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ ψ z.snd < z.fst))
    (lam Lam : ℝ) {M : ℝ} (hM : 0 ≤ M) (Kx L D : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : W1p0 volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {KG : ℝ≥0},
      (∀ s ∈ Icc (-M) M, UniformlyEllipticOn
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (fun x => A x s) lam Lam) →
      (∀ s ∈ Icc (-M) M, HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) →
      HolderOnWith KG α G (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) → KG ≤ D →
      MemLp f q (volume.restrict Ω) → (eLpNorm f q (volume.restrict Ω)).toReal ≤ D → ‖u‖ ≤ D →
      (∀ᵐ x ∂volume.restrict Ω, |W1p.value (u : W1p volume Ω 2) x| ≤ M) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
          (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient (u : W1p volume Ω 2)) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith C.toNNReal β h (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
        ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖h y‖ ≤ C := by
  obtain ⟨C, hC, H⟩ :=
    exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule hβ hβ1
      hβα hq hβq hΩ hbdry lam Lam hM Kx L D
  refine ⟨C, hC, fun {u A G f KG} hA hAx hAs hG hKG hf hfD huD huM hu => ?_⟩
  exact H (g := 0) (w := 0) (Dg := 0) (Kg := 0) hA hAx hAs hG hKG hf hfD
    (by rw [sub_zero]; exact u.property) (by rwa [sub_zero])
    (by rw [map_zero]; exact Lp.coeFn_zero ..) continuousOn_const (fun _ _ => by simp)
    (by rw [map_zero]; exact Lp.coeFn_zero ..) (fun _ _ _ _ => by simp) zero_le
    (fun _ _ => by simp) huM hu


/-! ### The global estimate, normalized by the ellipticity constant -/

/-- **The global `C^{1,β}` estimate for quasilinear equations with boundary values, normalized by
the ellipticity constant.** Let `Ω`, `α`, `β` and `q` be as in
`TauCeti.PDE.exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule`,
and fix `ratio`, a range bound `M ≥ 0`, constants `K_x, L` and a bound `D`. There is a constant
`C ≥ 0`, depending only on `Ω`, its boundary charts, `n`, `α`, `β`, `q`, `ratio`, `M`, `K_x`, `L`
and `D`, such that the following holds for every `λ > 0`.

Let `A(x, s)` be, for `s ∈ [-M, M]`, uniformly elliptic with constants `λ, Λ` on `closure Ω`, where
`Λ ≤ ratio · λ`, `α`-Hölder in `x ∈ closure Ω` with constant `K_x λ` and Lipschitz in
`s ∈ [-M, M]` with constant `L λ`. Let `G` be `α`-Hölder on `closure Ω` with constant at most `D λ`
and let `f ∈ L^q(Ω)` with `‖f‖_{L^q(Ω)} ≤ D λ`. Let the boundary datum `g`, the solution `u` and
the remaining bounds be as in the estimate for fixed `λ, Λ`. Then `∇u` agrees almost everywhere on
`Ω` with a function that is `β`-Hölder on `closure Ω` with constant `C` and bounded there by `C`.

Dividing `A`, `G` and `f` by `λ` does not change the weak solutions, so the ellipticity constants
enter only through their ratio, while the constants of `A` and the data are measured relative to
`λ`. The bounds on `g` and `u` are not divided, since they concern the solution. -/
theorem
exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule_of_le_mul
    {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (ψ : E → ℝ) (h₀ r₀ : ℝ)
        (Kψ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ ψ 0 = 0 ∧ ContDiff ℝ 1 ψ ∧
          HolderWith Kψ α (fderiv ℝ ψ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ ψ z.snd < z.fst))
    (ratio : ℝ) {M : ℝ} (hM : 0 ≤ M) (Kx L D : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam : ℝ≥0} {Lam : ℝ} {u g : W1p volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {KG Kg : ℝ≥0}, Lam ≤ ratio * lam →
      (∀ s ∈ Icc (-M) M, UniformlyEllipticOn
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (fun x => A x s) lam Lam) →
      (∀ s ∈ Icc (-M) M, HolderOnWith (Kx * lam) α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzOnWith (L * lam) (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) →
      HolderOnWith KG α G (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) → KG ≤ D * lam →
      MemLp f q (volume.restrict Ω) → (eLpNorm f q (volume.restrict Ω)).toReal ≤ D * lam →
      u - g ∈ w1p0Submodule volume Ω 2 → ‖u - g‖ ≤ D →
      W1p.value g =ᵐ[volume.restrict Ω] w → ContinuousOn w Ω →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |w x| ≤ D) →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) → Kg ≤ D →
      (∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖Dg y‖ ≤ D) →
      (∀ᵐ x ∂volume.restrict Ω, |W1p.value u x| ≤ M) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith C.toNNReal β h (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
        ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖h y‖ ≤ C := by
  obtain ⟨C, hC, H⟩ :=
    exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule hβ hβ1
      hβα hq hβq hΩ hbdry 1 ratio hM Kx L D
  refine ⟨C, hC, fun {lam Lam u g A G Dg f w KG Kg} hratio hA hAx hAs hG hKG hf hfD hug hugD hgw
    hwc hw0 hDg hDgK hKg hDgM huM hu => ?_⟩
  have hlam : (0 : ℝ) < lam := (hA 0 ⟨neg_nonpos.2 hM, hM⟩).pos
  -- Divide `A`, `G` and `f` by `λ`.
  obtain ⟨hA', hAx', hAs'⟩ :=
    uniformlyEllipticOn_and_holderOnWith_and_lipschitzOnWith_inv_smul_of_le_mul hratio hA hAx hAs
  have hdiv : ∀ X : ℝ, X ≤ D * lam → (lam : ℝ)⁻¹ * X ≤ D :=
    fun X hX => (inv_mul_le_iff₀ hlam).2 (hX.trans_eq (mul_comm _ _))
  refine H (A := fun x s => (lam : ℝ)⁻¹ • A x s) (G := (lam : ℝ)⁻¹ • G) (f := (lam : ℝ)⁻¹ • f)
    (KG := KG * ‖(lam : ℝ)⁻¹‖₊) hA' hAx' hAs' (hG.smul _) ?_ (hf.const_smul _) ?_ hug hugD hgw hwc
    hw0 hDg hDgK hKg hDgM huM fun φ => by
      have hφ := energyFormH1_smul_coefficients_eq_of_eq (lam : ℝ)⁻¹ (hu φ)
      simp only [smul_zero] at hφ
      exact hφ
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.2 hlam.le),
      mul_comm]
    exact hdiv _ (by exact_mod_cast hKG)
  · rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_of_nonneg (inv_nonneg.2 hlam.le)]
    exact hdiv _ hfD

/-- **The global `C^{1,β}` estimate for quasilinear equations, normalized by the ellipticity
constant.** Let `Ω`, `α`, `β` and `q` be as in
`TauCeti.PDE.exists_holderOnWith_gradient_closure_and_norm_le_quasilinear`, and fix `ratio`, a
range bound `M ≥ 0`, constants `K_x, L` and a bound `D`. There is a constant `C ≥ 0`, depending
only on `Ω`, its boundary charts, `n`, `α`, `β`, `q`, `ratio`, `M`, `K_x`, `L` and `D`, such that
the following holds for every `λ > 0`.

Let `A(x, s)` be, for `s ∈ [-M, M]`, uniformly elliptic with constants `λ, Λ` on `closure Ω`, where
`Λ ≤ ratio · λ`, `α`-Hölder in `x ∈ closure Ω` with constant `K_x λ` and Lipschitz in
`s ∈ [-M, M]` with constant `L λ`. Let `G` be `α`-Hölder on `closure Ω` with constant at most `D λ`,
let `f ∈ L^q(Ω)` with `‖f‖_{L^q(Ω)} ≤ D λ`, and let `u ∈ H¹₀(Ω)` with `‖u‖_{H¹(Ω)} ≤ D` and
`|u| ≤ M` almost everywhere on `Ω` be a weak solution of `-∂ᵢ(Aⁱʲ(x, u) ∂ⱼu) = f - div G` in `Ω`.
Then `∇u` agrees almost everywhere on `Ω` with a function that is `β`-Hölder on `closure Ω` with
constant `C` and bounded there by `C`. This is the case `g = 0` of the estimate with boundary values
(in the `TauCeti.PDE` namespace,
`exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule_of_le_mul`).
-/
theorem exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_le_mul
    {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hbdry : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (ψ : E → ℝ) (h₀ r₀ : ℝ)
        (Kψ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ ψ 0 = 0 ∧ ContDiff ℝ 1 ψ ∧
          HolderWith Kψ α (fderiv ℝ ψ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ ψ z.snd < z.fst))
    (ratio : ℝ) {M : ℝ} (hM : 0 ≤ M) (Kx L D : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam : ℝ≥0} {Lam : ℝ} {u : W1p0 volume Ω 2}
      {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {KG : ℝ≥0}, Lam ≤ ratio * lam →
      (∀ s ∈ Icc (-M) M, UniformlyEllipticOn
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (fun x => A x s) lam Lam) →
      (∀ s ∈ Icc (-M) M, HolderOnWith (Kx * lam) α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzOnWith (L * lam) (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) →
      HolderOnWith KG α G (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) → KG ≤ D * lam →
      MemLp f q (volume.restrict Ω) → (eLpNorm f q (volume.restrict Ω)).toReal ≤ D * lam →
      ‖u‖ ≤ D → (∀ᵐ x ∂volume.restrict Ω, |W1p.value (u : W1p volume Ω 2) x| ≤ M) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value (u : W1p volume Ω 2) x)) 0 0
          (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient (u : W1p volume Ω 2)) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith C.toNNReal β h (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
        ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖h y‖ ≤ C := by
  obtain ⟨C, hC, H⟩ :=
    exists_holderOnWith_gradient_closure_and_norm_le_quasilinear_of_sub_mem_w1p0Submodule_of_le_mul
      hβ hβ1 hβα hq hβq hΩ hbdry ratio hM Kx L D
  refine ⟨C, hC, fun {lam Lam u A G f KG} hratio hA hAx hAs hG hKG hf hfD huD huM hu => ?_⟩
  exact H (g := 0) (w := 0) (Dg := 0) (Kg := 0) hratio hA hAx hAs hG hKG hf hfD
    (by rw [sub_zero]; exact u.property) (by rwa [sub_zero])
    (by rw [map_zero]; exact Lp.coeFn_zero ..) continuousOn_const (fun _ _ => by simp)
    (by rw [map_zero]; exact Lp.coeFn_zero ..) (fun _ _ _ _ => by simp) zero_le
    (fun _ _ => by simp) huM hu

end PDE

end TauCeti
