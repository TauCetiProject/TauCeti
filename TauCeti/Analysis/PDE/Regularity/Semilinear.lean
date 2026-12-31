/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.ContDiffForcing
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous

/-!
# Smoothness of weak solutions of semilinear equations

Let `Ω ⊆ ℝⁿ` be open, let `a` be a uniformly elliptic coefficient field whose entries are smooth on
`Ω`, let `A` and `C` be smooth on `Ω` and let `Φ : ℝ → ℝ` be smooth. This file proves that a
continuous weak solution `u ∈ H¹(Ω)` of the semilinear equation

`-∂ᵢ(aⁱʲ ∂ⱼu) = A(x) Φ(u) + C(x)` in `Ω`

is smooth on `Ω`, in every dimension `n`
(`TauCeti.PDE.UniformlyEllipticOn.contDiffOn_of_energyFormH1_eq`). The weak form
is `∫_Ω ⟨∇v, a ∇u⟩ = ∫_Ω (A Φ(u) + C) v` for every `v ∈ H¹₀(Ω)`, with no boundary condition on `u`,
and continuity means that `u` agrees almost everywhere on `Ω` with a function `w` continuous on
`Ω`. The conclusion is that `w` itself is smooth on `Ω`. It suffices to test the equation against
compactly supported smooth functions, without a global integrability assumption on `A Φ(u) + C`
(`TauCeti.PDE.UniformlyEllipticOn.contDiffOn_of_forall_energyFormH1_ofTestFunctionₗ_eq`).

Some a priori control of `u` is needed: for `u ∈ H¹(Ω)` the function `Φ(u)` need not even be
locally integrable, and the weak form only makes sense once it is. Continuity is the form in which
the first regularity step, which estimates the nonlinearity for the particular `Φ` at hand,
provides this control.
If `A Φ(u) + C` is locally in `Lʳ` for some `r ≥ 2` with `r > n / 2`, then De Giorgi's theorem gives
continuity, hence a smooth representative
(`UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_forall_energyFormH1_ofTestFunctionₗ_eq`). In
dimension at most three, `r = 2` is enough. This is useful for exponential nonlinearities once
exponential integrability has been established.
The model case is Taubes's reduced vortex equation
`Δw = h (exp (2w) - 1) / 8 + k` in the plane, the Euler–Lagrange equation of
`TauCeti.Vortex.taubesFunctional`, whose weak solutions are continuous because Trudinger's
inequality controls `exp (2w)`. In the weak form above it reads `a = 1`, `A = -h / 8`,
`Φ(t) = exp (2t)` and `C = h / 8 - k`.

## The bootstrap

If `w` is of class `Cᵏ`, then so is `A Φ(w) + C`, and a weak solution of a linear equation whose
right-hand side is of class `Cᵏ` has a representative of class `C^{k+1}`, in every dimension
(`TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_succ_ae_eq`). By continuity this representative
is `w`, so `w` is of class `C^{k+1}`. The induction only uses that the right-hand side is as regular
as `w`, and is stated in this form in
`TauCeti.PDE.UniformlyEllipticOn.contDiffOn_of_forall_contDiffOn_imp`.

## Main results

* `TauCeti.PDE.UniformlyEllipticOn.contDiffOn_of_forall_contDiffOn_imp`: a continuous weak solution
  `w` of `-∂ᵢ(aⁱʲ ∂ⱼw) = f` is smooth if `f` is `Cᵏ` whenever `w` is.
* `TauCeti.PDE.UniformlyEllipticOn.contDiffOn_of_forall_energyFormH1_ofTestFunctionₗ_eq`: a
  continuous weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = A(x) Φ(u) + C(x)`, tested against compactly supported
  smooth functions, is smooth.
* `TauCeti.PDE.UniformlyEllipticOn.contDiffOn_of_energyFormH1_eq`: the same regularity from the
  equation tested against `H¹₀(Ω)`.
* `UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_forall_energyFormH1_ofTestFunctionₗ_eq`: a
  semilinear weak solution whose forcing is locally in `Lʳ`, with `r ≥ 2` and `r > n / 2`, has a
  smooth representative, without assuming continuity.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.1 and §9.1.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.22 and 8.24.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Birkhäuser, 1980, Chapter III, §4.
* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ContDiff Distributions NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}

/-- **The smooth bootstrap for nonlinear equations.** Let `Ω ⊆ ℝⁿ` be open, in any dimension `n`,
and let `a` be uniformly elliptic on `Ω` with entries smooth on `Ω`. Let `u ∈ H¹(Ω)` agree almost
everywhere on `Ω` with a function `w` continuous on `Ω`, and solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f` against test
functions. If the datum `f` is as regular as `w`, in the sense that `f` is `Cᵏ` on `Ω` whenever `w`
is, then `w` is smooth on `Ω`. The datum may depend on `w`, as in `f(x) = F(x, w(x))` for a function
`F` smooth near the graph of `w`. -/
theorem UniformlyEllipticOn.contDiffOn_of_forall_contDiffOn_imp [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Omega)
    {f w : EuclideanSpace ℝ ι → ℝ} {u : W1p volume Omega 2} (hw : ContinuousOn w Omega)
    (huw : (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (Omega : Set _)] w)
    (hf : ∀ k : ℕ, ContDiffOn ℝ k w Omega → ContDiffOn ℝ k f Omega)
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      ∫ x in Omega, f x * φ x) :
    ContDiffOn ℝ ∞ w Omega := by
  refine contDiffOn_infty.2 fun k ↦ ?_
  induction k with
  | zero => exact contDiffOn_zero.2 hw
  | succ k ih =>
    obtain ⟨g, hg, hug⟩ := ha.exists_contDiffOn_succ_ae_eq
      (fun i j ↦ (hsmooth i j).of_le (by exact_mod_cast le_top)) (hf k ih) hu
    exact_mod_cast hg.congr
      (Measure.eqOn_open_of_ae_eq (huw.symm.trans hug) Omega.isOpen hw hg.continuousOn)

/-- **Smoothness of continuous weak solutions of semilinear equations.** Let `Ω ⊆ ℝⁿ` be open, let
`a` be uniformly elliptic on `Ω` with entries smooth on `Ω`, let `A` and `C` be smooth on `Ω`, and
let `Φ : ℝ → ℝ` be smooth. If `u ∈ H¹(Ω)` agrees almost everywhere on `Ω` with a function `w`
continuous on `Ω` and solves `-∂ᵢ(aⁱʲ ∂ⱼu) = A(x) Φ(u) + C(x)` against compactly supported smooth
functions, then `w` is smooth on `Ω`. No boundary condition on `u`, no regularity of `∂Ω` and no
global integrability of the nonlinear forcing is assumed. -/
theorem UniformlyEllipticOn.contDiffOn_of_forall_energyFormH1_ofTestFunctionₗ_eq [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Omega)
    {A C : EuclideanSpace ℝ ι → ℝ} (hA : ContDiffOn ℝ ∞ A Omega) (hC : ContDiffOn ℝ ∞ C Omega)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {u : W1p volume Omega 2} {w : EuclideanSpace ℝ ι → ℝ}
    (hw : ContinuousOn w Omega)
    (huw : (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (Omega : Set _)] w)
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      ∫ x in Omega, (A x * Φ (w x) + C x) * φ x) :
    ContDiffOn ℝ ∞ w Omega :=
  ha.contDiffOn_of_forall_contDiffOn_imp hsmooth hw huw (fun k hk ↦
    have hk' : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    ((hA.of_le hk').mul ((hΦ.of_le hk').comp_contDiffOn hk)).add (hC.of_le hk')) hu

/-- **Semilinear regularity from the equation against `H¹₀(Ω)`.** The same regularity when the
equation is tested against `H¹₀(Ω)`, the form in which variational methods provide it. If
`u ∈ H¹(Ω)` agrees almost everywhere on `Ω` with a function `w` continuous on `Ω`, and
`∫_Ω ⟨∇v, a ∇u⟩ = ∫_Ω (A Φ(w) + C) v` for every `v ∈ H¹₀(Ω)`, then `w` is smooth on `Ω`. -/
theorem UniformlyEllipticOn.contDiffOn_of_energyFormH1_eq [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Omega)
    {A C : EuclideanSpace ℝ ι → ℝ} (hA : ContDiffOn ℝ ∞ A Omega) (hC : ContDiffOn ℝ ∞ C Omega)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {u : W1p volume Omega 2} {w : EuclideanSpace ℝ ι → ℝ}
    (hw : ContinuousOn w Omega)
    (huw : (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (Omega : Set _)] w)
    (hu : ∀ v : W1p0 volume Omega 2, energyFormH1 a 0 0 u (v : W1p volume Omega 2) =
      ∫ x in Omega, (A x * Φ (w x) + C x) * W1p.value (v : W1p volume Omega 2) x) :
    ContDiffOn ℝ ∞ w Omega :=
  ha.contDiffOn_of_forall_energyFormH1_ofTestFunctionₗ_eq hsmooth hA hC hΦ hw huw fun φ ↦ by
    simpa using energyFormH1_ofTestFunctionₗ_eq_of_forall_w1p0 (F := 0)
      (fun v ↦ by simpa using hu v) φ

/-- **Smooth representatives of semilinear weak solutions.** Let `Ω ⊆ ℝⁿ` be open and let `r ≥ 2`
with `r > n / 2`. Let `a` be uniformly elliptic with smooth entries, and let `A`, `C` and `Φ` be
smooth. If `u ∈ H¹(Ω)` solves `-div(a ∇u) = A Φ(u) + C` against compactly supported smooth functions
and the nonlinear forcing lies in `Lʳ` on every compact subset of `Ω`, then `u` has a smooth
representative on `Ω`. Continuity or boundedness of `u` is not assumed. In dimension at most three
the exponent `r = 2` is allowed. -/
theorem UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_forall_energyFormH1_ofTestFunctionₗ_eq
    [DecidableEq ι] {r : ℝ≥0} (hr : 2 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Omega)
    {A C : EuclideanSpace ℝ ι → ℝ} (hA : ContDiffOn ℝ ∞ A Omega) (hC : ContDiffOn ℝ ∞ C Omega)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {u : W1p volume Omega 2}
    (hf : ∀ K, IsCompact K → K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      MemLp (fun x ↦ A x * Φ (W1p.value u x) + C x) r (volume.restrict K))
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      ∫ x in Omega, (A x * Φ (W1p.value u x) + C x) * φ x) :
    ∃ w : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ w Omega ∧
      (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (Omega : Set _)] w := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    -- A zero-dimensional model space is a singleton, so every function is constant.
    have heq : (W1p.value u : EuclideanSpace ℝ ι → ℝ) = fun _ ↦ W1p.value u 0 :=
      funext fun y ↦ congrArg (W1p.value u) (Subsingleton.elim y 0)
    exact ⟨W1p.value u, heq ▸ contDiffOn_const, Filter.EventuallyEq.rfl⟩
  | inr h =>
    let w := TauCeti.MeasureTheory.preciseRepresentative volume
      (W1p.value u : EuclideanSpace ℝ ι → ℝ)
    have hmeas : AEStronglyMeasurable a (volume.restrict Omega) :=
      (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (hsmooth i j).continuousOn)
        |>.aestronglyMeasurable Omega.isOpen.measurableSet
    have hw : ContinuousOn w Omega :=
      continuousOn_preciseRepresentative_of_forall_memLp hr hrn ha hmeas hf hu
    have huw : (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (Omega : Set _)] w :=
      W1p.ae_eq_preciseRepresentative u
    refine ⟨w, ha.contDiffOn_of_forall_energyFormH1_ofTestFunctionₗ_eq hsmooth hA hC hΦ
      hw huw (fun φ ↦ (hu φ).trans ?_), huw⟩
    exact integral_congr_ae (huw.mono fun x hx ↦ by dsimp only; rw [hx])

end PDE

end TauCeti
