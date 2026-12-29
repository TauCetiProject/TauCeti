/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.VanishingMeanOscillation.Normalized
public import TauCeti.Analysis.Sobolev.Wkp.LinearIsometry
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedGradient.Trace
import TauCeti.Analysis.Matrix.Contraction
import TauCeti.Analysis.PDE.Ellipticity.OperatorNorm
import TauCeti.Analysis.PDE.Regularity.Hessian.Freezing
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.ChangeOfVariables

/-!
# Interior `W^{2,q}` regularity for coefficients of vanishing mean oscillation

Let `Ω ⊆ ℝ^{n+1}` be open, and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with
constants `0 < λ ≤ Λ` at almost every point of `Ω`, neither symmetric nor continuous in general,
whose operators `a(x)` have vanishing mean oscillation, and let `1 < p, q < ∞`. This file proves the
interior regularity of strong solutions of the non-divergence-form equation: if `u ∈ W^{2,p}(Ω)`
solves

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `Ω`,

with `f`, the value of `u` and its weak gradient `∇u` in `L^q(Ω)`, then `u` lies in `W^{2,q}` on
every open `U` with compact closure in `Ω`: some `v ∈ W^{2,q}(U)` has the value and the weak
Hessian of `u` there
(`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_closure_subset`). A small VMO
modulus at a single radius, relative to `λ`, is enough, with a smallness threshold depending only on
`n`, `p`, `q` and a bound for `Λ / λ` (in the `TauCeti.PDE` namespace,
`exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_closure_subset_of_le_mul`).
The exponents `p` and `q` are unrelated, so the statement improves integrability when `q > p`.
Bounded measurable lower-order terms `⟪b, ∇u⟫ + c u` are covered by moving them into `f`, which
keeps `f` in `L^q(Ω)` because `u` and `∇u` lie there.

The same holds without coordinates, on any nonzero finite-dimensional real inner product space `F`,
for a coefficient `A : F → (F →L[ℝ] F)` of vanishing mean oscillation with `λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫`
and `‖A(x)‖ ≤ Λ` for almost every `x ∈ Ω`, and the equation `tr (A ∘ D²u) = f` (in the `TauCeti.PDE`
namespace,
`exists_wkp_value_ae_eq_of_traceCLM_comp_iteratedGradient_eq_of_memVMO_of_closure_subset`): in the
coordinates `e` of an orthonormal basis, `A` becomes the matrix of `e ∘ A ∘ e⁻¹`, which keeps the
ellipticity constants and the vanishing mean oscillation. This is the form used for domains in
`ℝ × E`.

This is the interior form of the counterpart of Gilbarg–Trudinger's Lemma 9.16 for coefficients of
vanishing mean oscillation. For coefficients continuous on `Ω` the interior form is
`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn`, which only
gives `W^{2,q}` on small balls, the radius depending on the modulus of continuity of `a`. A
coefficient of vanishing mean oscillation on all of `ℝ^{n+1}` needs no freezing, and the
conclusion holds on every `U` compactly contained in `Ω`.

## The argument

The coefficient may be changed outside `Ω` and on a null subset of `Ω` to be elliptic everywhere,
which multiplies its VMO modulus by at most a constant depending only on `n`
(`TauCeti.PDE.exists_forall_uniformlyEllipticOn_univ_and_vmoModulus_le`).
Let `ζ` be a smooth cutoff equal to `1` on the closure of `U`, with compact support `K ⊆ Ω`. The
cutoff `ζ u`, extended by zero (`TauCeti.Wkp.exists_value_ae_eq_indicator_mul`), is an element `w`
of `W^{2,p}(ℝ^{n+1})` whose weak Hessian is `ζ D²u + T` on `Ω` and `0` off `Ω`, where
`T = ∇ζ ⊗ ∇u + ∇u ⊗ ∇ζ + u D²ζ` is the Leibniz remainder. So `w` solves

`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw = 1_{Ω ∩ K} (ζ f + ∑ᵢⱼ aᵢⱼ Tᵢⱼ)` almost everywhere on `ℝ^{n+1}`

(`TauCeti.ae_traceCLM_comp_eq_indicator_of_eqOn`). The right side lies in `L^q(ℝ^{n+1})`, since `a`
is bounded and `u`, `∇u` lie in `L^q(Ω)`, and so does the value `ζ u` of `w`. The whole-space
integrability gain for coefficients of small mean oscillation
(`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul`) places `w` in
`W^{2,q}(ℝ^{n+1})`, and on `U`, where `ζ = 1`, `w` is `u`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 9.16, and the proof of Theorem 9.11 (localizing by a cutoff).
* N. V. Krylov, *Parabolic and elliptic equations with VMO coefficients*, Comm. Partial
  Differential Equations 32 (2007), 453–475, Theorem 2.6.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter _root_.MeasureTheory Set TopologicalSpace Matrix
open scoped ENNReal InnerProductSpace ContDiff

variable {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- If `Ω` is empty, so is every open `U` with closure in `Ω`, and the zero element of
`W^{2,q}(U)` has the value and the weak Hessian of any `u ∈ W^{2,p}(Ω)` there. -/
private theorem exists_wkp_value_ae_eq_of_closure_subset_of_eq_empty {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] {Omega U : Opens F} (u : Wkp (volume : Measure F) Omega p 2)
    (hΩ : (Omega : Set F) = ∅) (hUΩ : closure (U : Set F) ⊆ Omega) :
    ∃ v : Wkp (volume : Measure F) U q 2,
      (Wkp.value 2 v : F → ℝ) =ᵐ[volume.restrict (U : Set F)] Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : F → IteratedGradient F 1) =ᵐ[volume.restrict (U : Set F)]
          Wkp.iteratedGradient 1 u := by
  have : (U : Set F) = ∅ := subset_empty_iff.1 (hΩ ▸ subset_closure.trans hUΩ)
  exact ⟨0, by simp [this, EventuallyEq], by simp [this, EventuallyEq]⟩

/-- A coefficient `a₀` of small VMO modulus agrees, where it is elliptic, with one elliptic
everywhere, whose VMO modulus is larger by at most a factor depending only on `n`. -/
private theorem exists_forall_uniformlyEllipticOn_univ_and_vmoModulus_le_ofReal (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {lam Lam : ℝ}
        {a₀ : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {δ r : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a₀ x)) volume →
        ∀ {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}, volume s ≠ 0 →
        (∀ᵐ x ∂volume.restrict s, UniformlyEllipticOn {x} a₀ lam Lam) →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a₀ x)) volume r ≤
          ENNReal.ofReal (lam * (c * δ)) →
        ∃ a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
          LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume ∧
          UniformlyEllipticOn univ a lam Lam ∧
          vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume r ≤
            ENNReal.ofReal (lam * δ) ∧
          ∀ x, UniformlyEllipticOn {x} a₀ lam Lam → a x = a₀ x := by
  obtain ⟨L, hL, hretr⟩ := exists_forall_uniformlyEllipticOn_univ_and_vmoModulus_le (Fin (n + 1))
  refine ⟨(L : ℝ)⁻¹, by positivity, fun {lam Lam a₀ δ r} hloc₀ {s} hs hell₀ hη₀ => ?_⟩
  obtain ⟨hlam, hle⟩ := pos_and_le_of_ae_restrict_uniformlyEllipticOn hs hell₀
  obtain ⟨a, hloc, hell, hηa, haa₀⟩ := hretr volume hlam hle hloc₀
  refine ⟨a, hloc, hell, ((hηa r).trans (mul_le_mul_right hη₀ _)).trans_eq ?_, haa₀⟩
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
  congr 1
  field_simp

/-- **Interior `W^{2,q}` regularity for coefficients of small mean oscillation.** Let `1 < p, q < ∞`
and `ratio ∈ ℝ`. There is `δ > 0`, depending only on `n`, `p`, `q` and `ratio`, with the following
property. Let `Λ ≤ ratio · λ`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly
elliptic with constants `λ, Λ` almost everywhere on `Ω` (so `0 < λ ≤ Λ` unless `Ω` is empty),
neither symmetric nor continuous in general, whose operators `a(x)` are locally integrable, with
VMO modulus `η_a(16 r₀) ≤ λ δ` at some radius `r₀ > 0`. Let `Ω ⊆ ℝ^{n+1}` be open, and let
`u ∈ W^{2,p}(Ω)` solve `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `Ω`, where `f`, the value of `u`
and its weak gradient `∇u = TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)` lie in
`L^q(Ω)`. Then on every open `U` whose closure is compact and contained in `Ω`, `u` lies in
`W^{2,q}`: some `v ∈ W^{2,q}(U)` has the value and the weak Hessian of `u` there.

On the whole space this is
`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul`. -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_closure_subset_of_le_mul
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤) (ratio : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {lam Lam : ℝ}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {r₀ : ℝ},
        LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume →
        Lam ≤ ratio * lam → 0 < r₀ →
        vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume (16 * r₀) ≤
          ENNReal.ofReal (lam * δ) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))},
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          UniformlyEllipticOn {x} a lam Lam) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
        MemLp f q (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
        MemLp (Wkp.value 2 u) q
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
        MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
        ∀ {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))},
        IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
        closure (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Omega →
        ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) U q 2,
          (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
              =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))] Wkp.value 2 u ∧
            (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
                IteratedGradient (EuclideanSpace ℝ (Fin (n + 1))) 1)
              =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))]
              Wkp.iteratedGradient 1 u := by
  obtain ⟨δ, hδ, H⟩ := exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_le_mul
    (n := n) hp hp_top hq hq_top ratio
  obtain ⟨c, hc, hretr⟩ := exists_forall_uniformlyEllipticOn_univ_and_vmoModulus_le_ofReal n
  refine ⟨c * δ, by positivity, fun {lam Lam a₀ r₀} hloc₀ hratio hr₀ hη₀ {Omega} hell₀ u
    {f} hf huq hgq heq₀ {U} hU hUΩ => ?_⟩
  obtain hΩ | hΩ := (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).eq_empty_or_nonempty
  · exact exists_wkp_value_ae_eq_of_closure_subset_of_eq_empty u hΩ hUΩ
  -- Replace the coefficient by one elliptic everywhere, equal to it almost everywhere on `Ω`.
  obtain ⟨a, hloc, hell, hη, haa₀⟩ := hretr hloc₀ (Omega.isOpen.measure_pos _ hΩ).ne' hell₀ hη₀
  have heq : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = f x := by
    filter_upwards [heq₀, hell₀] with x hx hax
    rw [haa₀ x hax, hx]
  -- A cutoff `ζ`, equal to `1` on the closure of `U`, with compact support `K ⊆ Ω`.
  obtain ⟨zeta, hzeta, -, hone, hcpt, hts⟩ := hU.exists_contDiff_cutoff Omega.isOpen hUΩ
  set K := tsupport zeta
  have hK : IsCompact K := hcpt.isCompact
  have hzetaTop : MemLp zeta ∞ volume := hzeta.continuous.memLp_top_of_hasCompactSupport hcpt _
  obtain ⟨w, hwv, hwD, hR⟩ := Wkp.exists_value_ae_eq_indicator_mul hp_top hts hzeta hcpt
    subset_rfl u
  -- The equation and the forcing term of `w = ζ u`, with the operators `A(x)` of `a(x)`.
  have hA : AEStronglyMeasurable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    hloc.aestronglyMeasurable.restrict
  have hG := memLp_indicator_mul_add_traceCLM_comp_leibnizRemainder hK hzeta hzetaTop hA
    (Λ := Lam) (fun x _ => (norm_matrixBilinearForm_eq_norm_toEuclideanCLM (a x)).symm.trans_le
      (hell.opNorm_matrixBilinearForm_le (mem_univ x))) u hf huq hgq hR
  have hwq : MemLp (Wkp.value 2 w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) q volume :=
    ((memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
      ((hzetaTop.restrict K).fun_mul (huq.mono_measure (Measure.restrict_mono hts le_rfl)))).ae_eq
        hwv.symm
  have htr := ae_traceCLM_comp_eq_indicator_of_eqOn subset_rfl (fun _ _ => rfl)
    ((ae_restrict_iff' Omega.isOpen.measurableSet).1 (heq.mono fun x hx => by
      rw [← contraction_apply_eq_traceCLM, contraction_apply, hx])) hwD
  -- The whole-space integrability gain for `w`.
  obtain ⟨v₀, hv₀, -⟩ := H hloc hell.ae hratio hr₀ hη w hG hwq (htr.mono fun x hx => by
    rw [← contraction_apply, contraction_apply_eq_traceCLM, hx])
  -- On `U`, where `ζ = 1`, the value of `w` is that of `u`.
  have hUK : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ K := fun x hx =>
    subset_tsupport zeta (by
      rw [Function.mem_support, interior_subset (hone (subset_closure hx))]
      exact one_ne_zero)
  have hval : (Wkp.value 2 v₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))] Wkp.value 2 u := by
    filter_upwards [ae_restrict_of_ae (hv₀.trans hwv), ae_restrict_mem U.isOpen.measurableSet]
      with x h hx
    rw [h, indicator_of_mem (hUK hx), interior_subset (hone (subset_closure hx)), one_mul]
  exact ⟨Wkp.restrictL le_top 2 v₀, (Wkp.value_restrictL_ae le_top 2 v₀).trans hval,
    Wkp.iteratedGradient_restrictL_ae_eq_of_value_ae_eq le_top (fun x hx => hts (hUK hx)) 1 hval⟩

/-- **Interior `W^{2,q}` regularity for coefficients of vanishing mean oscillation.** Let
`1 < p, q < ∞`, and let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants
`λ, Λ` almost everywhere on `Ω`, neither symmetric nor continuous in general, whose operators `a(x)`
have vanishing mean oscillation. Let `Ω ⊆ ℝ^{n+1}` be open, and let `u ∈ W^{2,p}(Ω)` solve
`∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = f` almost everywhere on `Ω`, where `f`, the value of `u` and its weak gradient
`∇u = TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)` lie in `L^q(Ω)`. Then on every
open `U` whose closure is compact and contained in `Ω`, `u` lies in `W^{2,q}`: some `v ∈ W^{2,q}(U)`
has the value and the weak Hessian of `u` there.

On the whole space this is
`TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO`; for coefficients continuous on
`Ω` the interior statement is
`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn`. -/
theorem exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_closure_subset (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤) {lam Lam : ℝ}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume)
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hell : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      UniformlyEllipticOn {x} a lam Lam)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega p 2)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f q (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (huq : MemLp (Wkp.value 2 u) q
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hgq : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = f x)
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Omega) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) U q 2,
      (Wkp.value 2 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
          =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))] Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : EuclideanSpace ℝ (Fin (n + 1)) →
            IteratedGradient (EuclideanSpace ℝ (Fin (n + 1))) 1)
          =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))]
          Wkp.iteratedGradient 1 u := by
  obtain hΩ | hΩ := (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).eq_empty_or_nonempty
  · exact exists_wkp_value_ae_eq_of_closure_subset_of_eq_empty u hΩ hUΩ
  have hlam := (pos_and_le_of_ae_restrict_uniformlyEllipticOn
    (Omega.isOpen.measure_pos _ hΩ).ne' hell).1
  obtain ⟨δ, hδ, H⟩ :=
    exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_vmoModulus_le_of_closure_subset_of_le_mul
    (n := n) hp hp_top hq hq_top (Lam / lam)
  obtain ⟨r₀, hr₀, hη⟩ := hvmo.exists_vmoModulus_mul_le (ENNReal.ofReal_pos.2 (mul_pos hlam hδ))
    (by norm_num : (0 : ℝ) < 16)
  exact H hvmo.memBMO.locallyIntegrable (div_mul_cancel₀ _ hlam.ne').ge hr₀ hη hell u hf
    huq hgq heq hU hUΩ

/-! ### Coordinate-free form -/

section TraceForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- In the coordinates of a linear isometry `e : F ≃ ℝⁿ`, the coefficient `e ∘ A ∘ e⁻¹` has
vanishing mean oscillation when `A` has. -/
private theorem memVMO_comp_comp [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {ι : Type*} [Fintype ι] (e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) {A : F → F →L[ℝ] F}
    (hvmo : MemVMO A volume) :
    MemVMO (fun y => (e : F →L[ℝ] EuclideanSpace ℝ ι) ∘L A (e.symm y) ∘L
      (e.symm : EuclideanSpace ℝ ι →L[ℝ] F)) volume := by
  -- `A ∘ e⁻¹` has vanishing mean oscillation since `e⁻¹` is a measure-preserving isometry, and
  -- conjugation by `e` is an isometry of the operator spaces.
  have hconj : LipschitzWith 1 fun T : F →L[ℝ] F =>
      (e : F →L[ℝ] EuclideanSpace ℝ ι) ∘L T ∘L (e.symm : EuclideanSpace ℝ ι →L[ℝ] F) :=
    LipschitzWith.of_dist_le_mul fun T T' => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub,
        ← ContinuousLinearMap.sub_comp, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
        ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, NNReal.coe_one, one_mul]
  refine (hvmo.comp_of_map_le (Φ := e.symm) (L := 1) (K := 1) (D := 1)
    e.symm.lipschitzWith one_ne_zero (by rw [e.symm.measurePreserving.map_eq, one_smul])
    fun c s _ => ?_).comp_lipschitz hconj
  rw [NNReal.coe_one, one_mul, ENNReal.coe_one, one_mul,
    ← e.symm.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet,
    LinearIsometryEquiv.preimage_ball, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply]

/-- If `A` is elliptic with constant `λ > 0` and bounded by `Λ` at almost every point of an open set
`Ω ≠ ∅`, then in the coordinates of a linear isometry `e : F ≃ ℝⁿ` the matrix of `e ∘ A ∘ e⁻¹` is
uniformly elliptic with the constants `λ, Λ` at almost every point of `e(Ω)`. -/
private theorem ae_uniformlyEllipticOn_comp_comp [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) {A : F → F →L[ℝ] F} {lam Lam : ℝ} (hlam : 0 < lam)
    {Omega : Opens F} (hΩ : (Omega : Set F).Nonempty)
    (hell : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hbdd : ∀ᵐ x ∂volume.restrict (Omega : Set F), ‖A x‖ ≤ Lam) :
    ∀ᵐ y ∂volume.restrict (e.symm ⁻¹' Omega), UniformlyEllipticOn {y}
      (fun y => (toEuclideanCLM (𝕜 := ℝ)).symm ((e : F →L[ℝ] EuclideanSpace ℝ ι) ∘L A (e.symm y) ∘L
        (e.symm : EuclideanSpace ℝ ι →L[ℝ] F))) lam Lam := by
  have hmem := (hell.and hbdd).mono fun x hx => comp_comp_mem_ellipticCLMSet e hx.1 hx.2
  have : (ae (volume.restrict (Omega : Set F))).NeBot :=
    ae_neBot.2 (Measure.restrict_eq_zero.not.2 (Omega.isOpen.measure_pos volume hΩ).ne')
  obtain ⟨x, hx⟩ := hmem.exists
  have hle : lam ≤ Lam := le_of_mem_ellipticCLMSet hx
  refine ((e.symm.measurePreserving.restrict_preimage
    Omega.isOpen.measurableSet).quasiMeasurePreserving.ae hmem).mono fun y hy =>
      uniformlyEllipticOn_singleton_iff.2 ⟨hlam, hle, ?_⟩
  rwa [StarAlgEquiv.apply_symm_apply]

/-- Transport back along a linear isometry `e : F ≃ F'`. If `U ⊆ Ω` and some
`v' ∈ W^{2,q}(e(U))` has the value of `u ∘ e⁻¹` there, then some `v ∈ W^{2,q}(U)` has the value and
the weak Hessian of `u` on `U`. -/
private theorem exists_wkp_value_ae_eq_of_value_ae_eq_comp_symm [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    [FiniteDimensional ℝ F'] [MeasurableSpace F'] [BorelSpace F'] (e : F ≃ₗᵢ[ℝ] F')
    {Omega U : Opens F} (hU : U ≤ Omega) (u : Wkp (volume : Measure F) Omega p 2) {U' : Opens F'}
    (hUU' : (U : Set F) = e ⁻¹' U') (v' : Wkp (volume : Measure F') U' q 2)
    (hv' : (Wkp.value 2 v' : F' → ℝ) =ᵐ[volume.restrict (U' : Set F')]
      fun y => Wkp.value 2 u (e.symm y)) :
    ∃ v : Wkp (volume : Measure F) U q 2,
      (Wkp.value 2 v : F → ℝ) =ᵐ[volume.restrict (U : Set F)] Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : F → IteratedGradient F 1) =ᵐ[volume.restrict (U : Set F)]
          Wkp.iteratedGradient 1 u := by
  have heU : MeasurePreserving e (volume.restrict (U : Set F)) (volume.restrict (U' : Set F')) :=
    hUU' ▸ e.measurePreserving.restrict_preimage U'.isOpen.measurableSet
  have hval : (Wkp.value 2 (Wkp.compLinearIsometryEquiv e.measurePreserving hUU' 2 v') : F → ℝ)
      =ᵐ[volume.restrict (U : Set F)] Wkp.value 2 u := by
    filter_upwards [Wkp.value_compLinearIsometryEquiv_ae e.measurePreserving hUU' 2 v',
      heU.quasiMeasurePreserving.ae hv'] with x h₁ h₂
    rw [h₁, h₂, LinearIsometryEquiv.symm_apply_apply]
  exact ⟨_, hval, (Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1
    (hval.trans (Wkp.value_restrictL_ae hU 2 u).symm)).trans
      (Wkp.iteratedGradient_restrictL_ae hU 1 u)⟩

/-- **Interior `W^{2,q}` regularity for coefficients of vanishing mean oscillation, in trace form.**
Let `1 < p, q < ∞`, let `F` be a nonzero finite-dimensional real inner product space, and let
`Ω ⊆ F` be open. Let the coefficient `A : F → (F →L[ℝ] F)` have vanishing mean oscillation, with
`λ ‖ξ‖² ≤ ⟪A(x) ξ, ξ⟫` for all `ξ` and `‖A(x)‖ ≤ Λ` for almost every `x ∈ Ω`, `0 < λ`; `A(x)` need
not be symmetric. Let `u ∈ W^{2,p}(Ω)` solve `tr (A ∘ D²u) = f` almost everywhere on `Ω`, where `f`,
the value of `u` and its weak gradient lie in `L^q(Ω)`. Then on every open `U` whose closure is
compact and contained in `Ω`, `u` lies in `W^{2,q}`: some `v ∈ W^{2,q}(U)` has the value and the
weak Hessian of `u` there.

This is `TauCeti.PDE.exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_closure_subset` read in
the coordinates of an orthonormal basis of `F`, in which `A` becomes the matrix of `e ∘ A ∘ e⁻¹`. -/
theorem exists_wkp_value_ae_eq_of_traceCLM_comp_iteratedGradient_eq_of_memVMO_of_closure_subset
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F] (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤) {A : F → F →L[ℝ] F}
    (hvmo : MemVMO A volume) {lam Lam : ℝ} (hlam : 0 < lam) {Omega : Opens F}
    (hell : ∀ᵐ x ∂volume.restrict (Omega : Set F), ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hbdd : ∀ᵐ x ∂volume.restrict (Omega : Set F), ‖A x‖ ≤ Lam)
    (u : Wkp (volume : Measure F) Omega p 2) {f : F → ℝ}
    (hf : MemLp f q (volume.restrict (Omega : Set F)))
    (huq : MemLp (Wkp.value 2 u) q (volume.restrict (Omega : Set F)))
    (hgq : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (Omega : Set F)))
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set F),
      traceCLM ℝ F (A x ∘L Wkp.iteratedGradient 1 u x) = f x)
    {U : Opens F} (hU : IsCompact (closure (U : Set F))) (hUΩ : closure (U : Set F) ⊆ Omega) :
    ∃ v : Wkp (volume : Measure F) U q 2,
      (Wkp.value 2 v : F → ℝ) =ᵐ[volume.restrict (U : Set F)] Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : F → IteratedGradient F 1) =ᵐ[volume.restrict (U : Set F)]
          Wkp.iteratedGradient 1 u := by
  have hU' : U ≤ Omega := fun x hx => hUΩ (subset_closure hx)
  obtain hΩ | hΩ := (Omega : Set F).eq_empty_or_nonempty
  · exact exists_wkp_value_ae_eq_of_closure_subset_of_eq_empty u hΩ hUΩ
  -- Transport `u`, `Ω` and `U` to `ℝ^{n+1}` along the coordinates `e` of an orthonormal basis.
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ F = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  set e : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ((stdOrthonormalBasis ℝ F).reindex (finCongr hn)).repr
  let Ω' : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨e.symm ⁻¹' Omega, Omega.isOpen.preimage e.symm.continuous⟩
  let U' : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨e.symm ⁻¹' U, U.isOpen.preimage e.symm.continuous⟩
  have hΩ' : (Ω' : Set (EuclideanSpace ℝ (Fin (n + 1)))) = e.symm ⁻¹' Omega := rfl
  have he : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have heΩ : MeasurePreserving e.symm (volume.restrict (Ω' : Set _))
      (volume.restrict (Omega : Set F)) := he.restrict_preimage Omega.isOpen.measurableSet
  have hell' := ae_uniformlyEllipticOn_comp_comp e hlam hΩ hell hbdd
  have hclU : closure (U' : Set (EuclideanSpace ℝ (Fin (n + 1)))) = e.symm ⁻¹' closure U :=
    (e.symm.toHomeomorph.preimage_closure _).symm
  have hgrad := Wkp.iteratedGradient_compLinearIsometryEquiv_ae he hΩ' 0 (Wkp.lowerOrder 1 u)
  rw [← Wkp.lowerOrder_compLinearIsometryEquiv] at hgrad
  obtain ⟨v', hv', -⟩ := exists_wkp_value_ae_eq_of_sum_mul_inner_eq_of_memVMO_of_closure_subset
    hp hp_top hq hq_top
    (by simpa only [StarAlgEquiv.apply_symm_apply] using memVMO_comp_comp e hvmo) hell'
    (Wkp.compLinearIsometryEquiv he hΩ' 2 u) (hf.comp_measurePreserving heΩ)
    ((huq.comp_measurePreserving heΩ).ae_eq (Wkp.value_compLinearIsometryEquiv_ae he hΩ' 2 u).symm)
    ((hgq.comp_measurePreserving heΩ).congr_norm (Lp.aestronglyMeasurable _) (by
      filter_upwards [hgrad] with y hy
      rw [hy, LinearIsometryEquiv.norm_map, Function.comp_apply]))
    (by
      -- In coordinates the equation reads `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu' = f ∘ e⁻¹`.
      filter_upwards [Wkp.iteratedGradient_compLinearIsometryEquiv_ae he hΩ' 1 u,
        heΩ.quasiMeasurePreserving.ae heq] with y hD hy
      rw [hD, ← Matrix.contraction_apply,
        LinearIsometryEquiv.contraction_iteratedGradientCongr_symm_one,
        StarAlgEquiv.apply_symm_apply, LinearIsometryEquiv.symm_symm, Function.comp_apply, ← hy]
      congr 2
      ext ξ
      simp)
    (U := U') (by rw [hclU]; exact e.symm.toHomeomorph.isCompact_preimage.2 hU)
    (by rw [hclU]; exact preimage_mono hUΩ)
  -- Transport `v'` back to `U` along `e`.
  exact exists_wkp_value_ae_eq_of_value_ae_eq_comp_symm e hU' u (by ext x; simp [U']) v'
    (hv'.trans (ae_restrict_of_ae_restrict_of_subset (fun y hy => hU' hy)
      (Wkp.value_compLinearIsometryEquiv_ae he hΩ' 2 u)))

end TraceForm

end PDE

end TauCeti
