/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Integral
public import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Basic

/-!
# Averages of pseudodifferential operators over families of changes of coordinates

Let `κ_p` be homeomorphisms of `ℝⁿ` depending smoothly on a parameter `p` in a finite-dimensional
real normed space `P`, let `ι : Y → P` be a continuous map from a compact space `Y` carrying a
finite measure `ν`, and let `a` be a classical symbol of order `m` vanishing at positions outside
a compact set `K`. In the coordinates `x` with `z = κ_{ι y} x`, the operator `Op(a)` acting on
functions cut off by `ψ` becomes `u ↦ Op(a) ((ψ u) ∘ κ_{ι y}⁻¹) ∘ κ_{ι y}`. This file shows that
the **average**

`u ↦ ∫ Op(a) ((ψ u) ∘ κ_{ι y}⁻¹) (κ_{ι y} x) dν(y)`

of these transported operators, whose integrand is integrable, is again `Op(b)` for a classical
symbol `b` of order `m`, whose principal symbol is the average of the pullbacks of the principal
symbol of `a` by the cotangent maps of the `κ_{ι y}`:

`σ(b)(x, ξ) = ψ(x) ∫ σ(a)(κ_{ι y} x, (Dκ_{ι y}(x)*)⁻¹ ξ) dν(y)`

(`TauCeti.ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq`). The hypotheses are those
of a single change of coordinates (`TauCeti.ClassicalSymbol.exists_quantizeSchwartzValue_comp_eq`),
for every parameter `ι y`: `Dκ_{ι y}` is invertible on the support of `ψ`, and the averaged
derivative of `κ_{ι y}` on the segment from `z` to `x` is invertible whenever `κ_{ι y} x ∈ K` and
`z` lies in the support of `ψ`.

This is how averaging over a compact group acting by diffeomorphisms is read in a chart: each
conjugate `g · P · g⁻¹` of a pseudodifferential operator `P` is, in coordinates, a transported
operator of this form, with the chart transition maps of `g` as the changes of coordinates.

## The argument

Kuranishi's trick for a family of changes of coordinates
(`TauCeti.exists_forall_quantizeSchwartzValue_comp_eq_compAmplitudeFamily`) writes each transported
operator as the quantization of a classical amplitude `c_p(x, z, ξ) = g(x, z, p) • a(κ_p x,
M(x, z, p) ξ)` (`TauCeti.ClassicalSymbol.compAmplitudeFamily`) whose data `M` and `g` are smooth in
`p`. So the jets of the `c_{ι y}` and of their homogeneous terms are jointly continuous in `y`, and
their remainders satisfy estimates uniform in `y`
(`TauCeti.ClassicalSymbol.exists_bound_remainder_compAmplitudeFamily`). These are the hypotheses
under which the integral of the amplitudes is a classical amplitude whose left symbol quantizes to
the average of the operators
(`TauCeti.ClassicalAmplitude.quantizeSchwartzValue_leftSymbol_integral`), with principal symbol
the average of the restrictions of the leading terms to the diagonal
(`TauCeti.ClassicalAmplitude.coefficient_principal_leftSymbol_integral`). On the diagonal,
`g(x, x, p) = ψ(x)` and `M(x, x, p) = (Dκ_p(x)*)⁻¹`, so these leading terms are the pullbacks of
the principal symbol of `a`
(`TauCeti.ClassicalSymbol.coefficient_term_zero_compAmplitudeFamily_self`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1,
  Theorem 18.1.17 and its proof.
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, (5.5)–(5.6), pp. 516–517: averaging pseudodifferential operators over a compact group.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff SchwartzMap

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {m : ℝ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- **Averages of transported classical operators are classical.** Let `κ_p` be homeomorphisms of
`ℝⁿ`, smooth in `(x, p)` jointly with inverses continuous in `(z, p)`, for parameters `p` in a
finite-dimensional real normed space, and let `ι : Y → P` be continuous on a compact space `Y` with
a finite measure `ν`. Let `a` be a classical symbol of order `m` vanishing at positions outside a
compact set `K`, and `ψ` a smooth compactly supported cutoff such that, for every `y`, `Dκ_{ι y}` is
invertible on the support of `ψ` and the averaged derivative `hadamardFactor (κ (ι y)) z x` is
invertible whenever `κ_{ι y} x ∈ K` and `z` lies in the support of `ψ`. Then there is a classical
symbol `b` of order `m` such that, whenever `v_y ∘ κ_{ι y} = ψ • u` for every `y`, the integrand
`y ↦ Op(a) v_y (κ_{ι y} x)` is integrable and

`∫ Op(a) v_y (κ_{ι y} x) dν(y) = Op(b) u (x)`,

and the principal symbol of `b` is the average of the pullbacks of that of `a` by the cotangent
maps: `σ(b)(x, ξ) = ψ(x) ∫ σ(a)(κ_{ι y} x, (Dκ_{ι y}(x)*)⁻¹ ξ) dν(y)`. -/
theorem ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq
    (a : ClassicalSymbol n V W m) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ z ∉ K, ∀ η, a.toSymbol.coefficient (z, η) = 0) (ν : Measure Y) [IsFiniteMeasure ν]
    (κ : P → CoordinateSpace n ≃ₜ CoordinateSpace n)
    (hκ : ContDiff ℝ ∞ fun q : CoordinateSpace n × P ↦ κ q.2 q.1)
    (hκs : Continuous fun q : CoordinateSpace n × P ↦ (κ q.2).symm q.1) {ι : Y → P}
    (hι : Continuous ι) {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hκ' : ∀ y, ∀ z ∈ tsupport ψ, IsUnit (fderiv ℝ (κ (ι y)) z))
    (hΦ : ∀ y x, κ (ι y) x ∈ K → ∀ z ∈ tsupport ψ, IsUnit (hadamardFactor (κ (ι y)) z x)) :
    ∃ b : ClassicalSymbol n V W m, (∀ x ξ, b.principal.coefficient (x, ξ) =
        ψ x • ∫ y, a.principal.coefficient (κ (ι y) x,
          ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ (ι y)) x)) ξ) ∂ν) ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (v : Y → 𝓢(CoordinateSpace n, V)),
        (∀ y z, v y (κ (ι y) z) = ψ z • u z) → ∀ x,
          Integrable (fun y ↦ quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (ι y) x)) ν ∧
            ∫ y, quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (ι y) x) ∂ν =
              quantizeSchwartzValue b.toSymbol.coefficient u x := by
  obtain ⟨M, g, hM, hg, hgc, hgM, hg₁, hM₁, -, hop⟩ :=
    exists_forall_quantizeSchwartzValue_comp_eq_compAmplitudeFamily (V := V) (W := W) hK
      (isCompact_range hι) κ hκ hκs hψ hψc (fun _ ⟨y, hy⟩ ↦ hy ▸ hκ' y) (fun _ ⟨y, hy⟩ ↦ hy ▸ hΦ y)
  -- The classical amplitudes of the transported operators, as a family over `Y`.
  set c : Y → ClassicalAmplitude n V W m :=
    fun y ↦ a.compAmplitudeFamily hκ hM hg hgc hgM (ι y) with hc_def
  have hjets (k : ℕ) : Continuous fun q : Y × (CoordinateSpace n × CoordinateSpace n ×
      CoordinateSpace n) ↦ iteratedFDeriv ℝ k (c q.1).toAmplitude.coefficient q.2 := by
    simp only [hc_def, ClassicalSymbol.toAmplitude_compAmplitudeFamily]
    exact (a.toSymbol.continuous_iteratedFDeriv_coefficient_compAmplitudeFamily hκ hM hg hgc hgM
      k).comp (hι.prodMap continuous_id)
  have htjets (j k : ℕ) : ContinuousOn (fun q : Y × ((CoordinateSpace n × CoordinateSpace n) ×
      CoordinateSpace n) ↦ iteratedFDeriv ℝ k ((c q.1).term j).coefficient q.2)
      (univ ×ˢ {q | q.2 ≠ 0}) :=
    (a.continuousOn_iteratedFDeriv_coefficient_term_compAmplitudeFamily hκ hM hg hgc hgM j
      k).comp (hι.prodMap continuous_id).continuousOn fun q hq ↦ ⟨mem_univ _, hq.2⟩
  have hbound : ∃ χ : FrequencyCutoff (CoordinateSpace n), ∀ (N : ℕ)
      (L : Set (CoordinateSpace n × CoordinateSpace n)), IsCompact L →
      ∀ α γ β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Y, ∀ x z, (x, z) ∈ L → ∀ ξ,
        ‖iteratedFDerivAlong ℝ (amplitudeDirections α γ β) ((c y).remainder χ N).coefficient
            (x, z, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) :=
    ⟨default, fun N _ _ α γ β ↦ (a.exists_bound_remainder_compAmplitudeFamily hκ hM hg hgc hgM
      default N α γ β).imp fun _ hC ↦ ⟨hC.1, fun y x z _ ξ ↦ hC.2 _ x z ξ⟩⟩
  -- All the amplitudes vanish at positions outside the projection of the support of `g`.
  have hsupp : ∀ L : Set (CoordinateSpace n), IsCompact L → ∃ L' : Set (CoordinateSpace n),
      IsCompact L' ∧ ∀ y : Y, ∀ x ∈ L, ∀ z ∉ L', ∀ ξ, (c y).toAmplitude.coefficient (x, z, ξ) = 0 :=
    fun _ _ ↦
    ⟨Prod.snd '' (Prod.fst '' tsupport g), (hgc.isCompact.image continuous_fst).image
      continuous_snd, fun y x _ z hz ξ ↦ by
        rw [hc_def, ClassicalSymbol.toAmplitude_compAmplitudeFamily]
        exact a.toSymbol.coefficient_compAmplitudeFamily_eq_zero_of_notMem hκ hM hg hgc hgM _
          fun h ↦ hz ⟨_, h, rfl⟩⟩
  refine ⟨(ClassicalAmplitude.integral ν c hjets htjets hbound).leftSymbol
    (ClassicalAmplitude.hasProperInputSupport_integral ν c hjets htjets hbound hsupp),
    fun x ξ ↦ ?_, fun u v huv x ↦ ?_⟩
  · -- On the diagonal `g(x, x, p) = ψ(x)` and `M(x, x, p) = (Dκ_p(x)*)⁻¹`.
    rw [ClassicalAmplitude.coefficient_principal_leftSymbol_integral, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun y ↦
      a.coefficient_term_zero_compAmplitudeFamily_self haK hκ hM hg hgc hgM (hg₁ _ ⟨y, rfl⟩)
        (hM₁ _ ⟨y, rfl⟩) x ξ)
  · -- Each transported operator is the quantization of the amplitude `c y`.
    have hcy (y : Y) : quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (ι y) x) =
        quantizeAmplitudeValue (c y).toAmplitude.coefficient u x := by
      rw [hop a.toSymbol haK (ι y) ⟨y, rfl⟩ u (v y) (huv y) x,
        Amplitude.quantizeSchwartzValue_leftSymbol, hc_def,
        ClassicalSymbol.toAmplitude_compAmplitudeFamily]
    simp_rw [hcy]
    exact ⟨Amplitude.integrable_quantizeAmplitudeValue ν (fun y ↦ (c y).toAmplitude) hjets
      (ClassicalAmplitude.exists_uniform_bound_toAmplitude_of_remainder c hbound) hsupp u x,
      (ClassicalAmplitude.quantizeSchwartzValue_leftSymbol_integral ν c hjets htjets hbound hsupp
        u x).symm⟩

end TauCeti
