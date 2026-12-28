/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem.Poincare
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic

/-!
# The Dirichlet problem with boundary values as traces

On an arbitrary open set `Ω ⊆ ℝⁿ` the weak Dirichlet problem `L u = ℓ` in `Ω`, `u = g` on `∂Ω`,
for `L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u`, `g ∈ H¹(Ω)` and `ℓ ∈ H⁻¹(Ω) = (H¹₀(Ω))*`, asks for
`u ∈ H¹(Ω)` with

`u - g ∈ H¹₀(Ω)` and `a(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)`,

and it has exactly one solution when the energy density is essentially bounded and the energy form
is coercive on `H¹₀(Ω)` (`TauCeti.PDE.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq`).
The boundary condition is membership of `u - g` in the closure of the test functions, which needs no
regularity of `∂Ω`.

On a bounded Lipschitz domain it is the boundary condition in its classical sense. The trace
`W^{1,2}(Ω) → L²(∂Ω)` for surface measure on the frontier has kernel exactly `H¹₀(Ω)`
(`TauCeti.W1p.ker_frontierTraceOfIsLipschitzDomain`), so `u - g ∈ H¹₀(Ω)` says that `u` and `g`
have the same boundary trace. This file states the Dirichlet problem with this trace condition in
two forms. For a bounded open `Ω ⊆ EuclideanSpace ℝ ι`, `ι` nonempty, satisfying the intrinsic
Lipschitz-domain condition `Set.IsLipschitzDomain`, the boundary values of `u ∈ H¹(Ω)` are its trace
`TauCeti.W1p.frontierTraceOfIsLipschitzDomain` on `frontier Ω`. Lipschitz domains of the model
space `ℝ × E` of boundary charts (`Set.IsLipschitzDomainWith`) are matched with `Ω` by an affine
isometry `e` carrying `Ω` onto the Lipschitz domain `V`, and there the boundary values of `u` are
the model-space trace of `u ∘ e⁻¹` on `frontier V`. The intrinsic form for a coercive energy form
holds for any additive Haar measure; the intrinsic form for uniformly elliptic coefficients and
both model-space forms are for Lebesgue measure.

## Main declarations

* `TauCeti.PDE.existsUnique_frontierTraceOfIsLipschitzDomain_eq_forall_energyFormH1_eq`: for an
  essentially bounded energy density with coercive energy form on a bounded Lipschitz domain, there
  is exactly one `u ∈ H¹(Ω)` with the same trace as `g` and `a(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)`.
* `UniformlyEllipticOn.existsUnique_frontierTraceOfIsLipschitzDomain_eq_forall_energyFormH1_eq`:
  the same for `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` with uniformly elliptic measurable `a`, a small
  bounded measurable drift `b` and bounded measurable `c ≥ 0` on a ball-contained domain of
  `ℝ^{n+1}` with Lebesgue measure.
* `TauCeti.PDE.existsUnique_frontierTrace_eq_forall_energyFormH1_eq`: for an essentially bounded
  energy density with coercive energy form on a bounded Lipschitz domain with Lebesgue measure,
  there is exactly one `u ∈ H¹(Ω)` with the same trace as `g` and `a(u, v) = ℓ v` for every
  `v ∈ H¹₀(Ω)`.
* `TauCeti.PDE.UniformlyEllipticOn.existsUnique_frontierTrace_eq_forall_energyFormH1_eq`: the
  same for `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` with uniformly elliptic measurable `a`, a small bounded
  measurable drift `b` and bounded measurable `c ≥ 0` on a ball-contained domain of `ℝ^{n+1}` with
  Lebesgue measure, where coercivity follows from the Poincaré inequality of the ball.

The last two are stated in the coordinates of a model-space Lipschitz domain `V`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5, Theorem 2 (the kernel of the
  trace) and §6.2.2, Theorem 3 with the lifting of §6.2.1 (the Dirichlet problem with boundary
  data).
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.3.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

section Intrinsic

variable {ι : Type*} [Fintype ι] [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **The Dirichlet problem with trace boundary values on a Lipschitz domain.** Let `Ω` be a
bounded Lipschitz domain of `EuclideanSpace ℝ ι` with `ι` nonempty, let `μ` be an additive Haar
measure, and let the energy density be essentially bounded and the energy form coercive on
`H¹₀(Ω)`. For every `g ∈ H¹(Ω)` and every `ℓ ∈ H⁻¹(Ω)` there is exactly one `u ∈ H¹(Ω)` with the
same trace on `frontier Ω` as `g` and

`a(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)`.

This is the weak form of `L u = ℓ` in `Ω`, `u = g` on `∂Ω`, with the boundary condition read
through the trace operator `TauCeti.W1p.frontierTraceOfIsLipschitzDomain`. -/
theorem existsUnique_frontierTraceOfIsLipschitzDomain_eq_forall_energyFormH1_eq
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1p0 mu Omega 2)) :
    ∃! u : W1p mu Omega 2,
      W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΩ hb u =
          W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΩ hb g ∧
        ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v := by
  simpa only [W1p.sub_mem_w1p0Submodule_iff_frontierTraceOfIsLipschitzDomain_eq (p := 2)
    ENNReal.ofNat_ne_top hΩ hb] using
    existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff hcoercive g ℓ

end Intrinsic

section Domain

variable {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

/-- **The Dirichlet problem with trace boundary values.** Let an affine isometry `e` carry
`Ω ⊆ EuclideanSpace ℝ ι`, with Lebesgue measure, onto a bounded Lipschitz domain `V`, and let the
energy density be essentially bounded and the energy form coercive on `H¹₀(Ω)`. For every
`g ∈ H¹(Ω)` and every `ℓ ∈ H⁻¹(Ω)` there is exactly one `u ∈ H¹(Ω)` such that `u ∘ e⁻¹` and
`g ∘ e⁻¹` have the same trace on `frontier V` and

`a(u, v) = ℓ v` for every `v ∈ H¹₀(Ω)`.

This is the weak form of `L u = ℓ` in `Ω`, `u = g` on `∂Ω`, with the boundary condition read
through the trace operator `TauCeti.W1p.frontierTrace`. -/
theorem existsUnique_frontierTrace_eq_forall_energyFormH1_eq
    (hV : (V : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (V : Set (WithLp 2 (ℝ × E))))
    (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hVΩ : (V : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' Omega)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (volume.restrict Omega))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) (g : W1p volume Omega 2)
    (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) :
    ∃! u : W1p volume Omega 2,
      W1p.frontierTrace ENNReal.ofNat_ne_top hV hb (W1p.compAffineIsometryEquivL e.symm hVΩ u) =
          W1p.frontierTrace ENNReal.ofNat_ne_top hV hb
            (W1p.compAffineIsometryEquivL e.symm hVΩ g) ∧
        ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u (v : W1p volume Omega 2) = ℓ v := by
  simpa only [W1p.sub_mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq (p := 2)
    ENNReal.ofNat_ne_top hV hb e hVΩ] using
    existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq hcoeff hcoercive g ℓ

end Domain

section Euclidean

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {c : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {lam Lam beta gamma : ℝ}

namespace UniformlyEllipticOn

/-- **The Dirichlet problem on a bounded Lipschitz domain, with trace boundary values.** Let `Ω`
be a Lipschitz domain of `ℝ^{n+1}`, with Lebesgue measure, inside a ball `B(z, R)`. Let `a` be
measurable and uniformly elliptic on `Ω`, let the drift `b` be measurable with `‖b‖ ≤ β` on `Ω` and
`2βR < λ`, and let `c` be measurable with `0 ≤ c ≤ γ` on `Ω`. For every `g ∈ H¹(Ω)` and every
`ℓ ∈ H⁻¹(Ω)` there is exactly one `u ∈ H¹(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = ℓ` weakly in
`Ω` with `u = g` on `∂Ω` in the sense of traces
(`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`). The principal coefficient need not be symmetric.
Coercivity of the energy form comes from the Poincaré inequality on the ball; with no drift
(`b = 0`, `β = 0`) the smallness condition holds for every ball containing the bounded set `Ω`. -/
theorem existsUnique_frontierTraceOfIsLipschitzDomain_eq_forall_energyFormH1_eq
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E')
    (g : W1p volume Omega 2) (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) :
    ∃! u : W1p volume Omega 2,
      W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΩ
          (Metric.isBounded_ball.subset hball) u =
        W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΩ
          (Metric.isBounded_ball.subset hball) g ∧
        ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u (v : W1p volume Omega 2) = ℓ v := by
  simpa only [W1p.sub_mem_w1p0Submodule_iff_frontierTraceOfIsLipschitzDomain_eq (p := 2)
    ENNReal.ofNat_ne_top hΩ (Metric.isBounded_ball.subset hball)] using
    h.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball ha hb hc hb_bound
      hc_bound hc_nonneg hball hsmall ℓ g

/-- **The Dirichlet problem on a bounded Lipschitz domain.** Let an affine isometry `e` carry
`Ω ⊆ ℝ^{n+1}`, with Lebesgue measure, onto a bounded Lipschitz domain `V`, and let `Ω ⊆ B(z, R)`.
Let `a` be measurable and uniformly elliptic on `Ω`, let the drift `b` be measurable with
`‖b‖ ≤ β` on `Ω` and `2βR < λ`, and let `c` be measurable with `0 ≤ c ≤ γ` on `Ω`. For every
`g ∈ H¹(Ω)` and every `ℓ ∈ H⁻¹(Ω)` there is exactly one `u ∈ H¹(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = ℓ` weakly in `Ω` with `u = g` on `∂Ω` in the sense of traces:
`u ∘ e⁻¹` and `g ∘ e⁻¹` have the same trace on `frontier V`. The principal coefficient need not be
symmetric. Coercivity of the energy form comes from the Poincaré inequality on the ball; with no
drift (`b = 0`, `β = 0`) the smallness condition holds for every ball containing the bounded set
`Ω`. -/
theorem existsUnique_frontierTrace_eq_forall_energyFormH1_eq
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hb : AEStronglyMeasurable b (volume.restrict Omega))
    (hc : AEStronglyMeasurable c (volume.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : beta * (2 * R) < lam)
    (hV : (V : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hVb : Bornology.IsBounded (V : Set (WithLp 2 (ℝ × E))))
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hVΩ : (V : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' Omega) (g : W1p volume Omega 2)
    (ℓ : StrongDual ℝ (W1p0 volume Omega 2)) :
    ∃! u : W1p volume Omega 2,
      W1p.frontierTrace ENNReal.ofNat_ne_top hV hVb (W1p.compAffineIsometryEquivL e.symm hVΩ u) =
          W1p.frontierTrace ENNReal.ofNat_ne_top hV hVb
            (W1p.compAffineIsometryEquivL e.symm hVΩ g) ∧
        ∀ v : W1p0 volume Omega 2, energyFormH1 a b c u (v : W1p volume Omega 2) = ℓ v := by
  simpa only [W1p.sub_mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq (p := 2)
    ENNReal.ofNat_ne_top hV hVb e hVΩ] using
    h.existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq_of_subset_ball ha hb hc hb_bound
      hc_bound hc_nonneg hball hsmall ℓ g

end UniformlyEllipticOn

end Euclidean

end PDE

end TauCeti
