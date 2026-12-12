/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Integral
public import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Extension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Map
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Averages of pseudodifferential operators over families of changes of coordinates

Let `κ_p` be homeomorphisms of `ℝⁿ` depending smoothly on a parameter `p` in a finite-dimensional
real normed space `P`, let `ι : Y → P` be a continuous map from a compact space `Y` carrying a
finite measure `ν`, and let `a` be a classical symbol of order `m` vanishing at positions outside
a compact set `K`. In the coordinates `x` with `z = κ_{ι y} x`, the operator `Op(a)` acting on
functions cut off by `ψ` becomes `u ↦ Op(a) ((ψ u) ∘ κ_{ι y}⁻¹) ∘ κ_{ι y}`. This file shows that
the **average**

`u ↦ ∫ Op(a) ((ψ u) ∘ κ_{ι y}⁻¹) (κ_{ι y} x) dν(y)`

of these transported operators is again `Op(b)` for a classical symbol `b` of order `m`, whose
principal symbol is the average of the pullbacks of the principal symbol of `a` by the cotangent
maps of the `κ_{ι y}`:

`σ(b)(x, ξ) = ψ(x) ∫ σ(a)(κ_{ι y} x, (Dκ_{ι y}(x)*)⁻¹ ξ) dν(y)`

(`TauCeti.ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq`). The hypotheses are those
of a single change of coordinates (`TauCeti.ClassicalSymbol.exists_quantizeSchwartzValue_comp_eq`),
for every parameter `ι y`: `Dκ_{ι y}` is invertible on the support of `ψ`, and the averaged
derivative of `κ_{ι y}` on the segment from `z` to `x` is invertible whenever `κ_{ι y} x ∈ K` and
`z` lies in the support of `ψ`.

The function `y ↦ Op(a) v_y (κ_{ι y} x)` is integrable, so the average may be split along a
partition of unity of `Y`.

This is how averaging over a compact group acting by diffeomorphisms is read in a chart: each
conjugate `g · P · g⁻¹` of a pseudodifferential operator `P` is, in coordinates, a transported
operator of this form, with the chart transition maps of `g` as the changes of coordinates. Those
are only defined on open sets. For a family `κ (·, p)` of local changes of coordinates, smooth in
`(x, p)` on an open set and with the partial derivative of `x ↦ κ (x, p₀)` invertible at `x₀`, the
same holds for cutoffs supported near `x₀` and parameters near `p₀`
(`TauCeti.ClassicalSymbol.exists_isOpen_forall_integral_smul_quantizeSchwartzValue_comp_eq`): near
`(x₀, p₀)` the family agrees with a family of global diffeomorphisms
(`ContDiffOn.exists_homeomorph_family_eventuallyEq_nnNorm_fderiv_sub_le`), to which the theorem
above applies after cutting the symbol off in space.

## Maps of the fibres

For operators between vector bundles, a conjugate `g · P · g⁻¹` read in charts and local frames
also carries the action of `g` on the fibres. With smooth families `L(x, p) : W → W'` and
`R(z, p) : V' → V` of maps of finite-dimensional fibres, the average

`u ↦ ∫ L(x, ι y) (Op(a) v_y (κ_{ι y} x)) dν(y)`, where `v_y (κ_{ι y} z) = ψ(z) R(z, ι y) (u z)`,

is again `Op(b)` for a classical symbol `b` of order `m`, with principal symbol
`σ(b)(x, ξ) = ψ(x) ∫ L(x, ι y) ∘ σ(a)(κ_{ι y} x, (Dκ_{ι y}(x)*)⁻¹ ξ) ∘ R(x, ι y) dν(y)`
(`TauCeti.ClassicalSymbol.exists_integral_apply_quantizeSchwartzValue_comp_eq`), and likewise for
local changes of coordinates, with `L` and `R` smooth only on the open set where `κ` is
(`TauCeti.ClassicalSymbol.exists_isOpen_forall_integral_smul_apply_quantizeSchwartzValue_comp_eq`).
Expanding `L` and `R` in real bases `(eᵢ)`, `(fⱼ)` of the spaces of maps of the fibres,
`L ∘ T ∘ R = ∑ᵢⱼ Lⁱ Rʲ eᵢ ∘ T ∘ fⱼ` with smooth scalar coordinates `Lⁱ(x, p)`, `Rʲ(z, p)`. These
coordinates are absorbed into the scalar weight of the amplitudes, `Lⁱ(x, p) Rʲ(z, p) g(x, z, p)`,
of the symbols `eᵢ ∘ a ∘ fⱼ`, and the average is the sum over `i` and `j` of the averages of the
quantizations of these amplitudes
(`TauCeti.ClassicalSymbol.exists_integral_quantizeAmplitudeValue_compAmplitudeFamily_eq`).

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

omit [FiniteDimensional ℝ P] in
/-- **Averages of the amplitudes of a family of changes of coordinates.** Let `a` be a classical
symbol of order `m`, and let `κ`, `M` and `g` be smooth data, with `g` compactly supported and `M`
invertible on its support, so that `c_p(x, z, ξ) = g(x, z, p) • a(κ(x, p), M(x, z, p) ξ)` are
classical amplitudes (`TauCeti.ClassicalSymbol.compAmplitudeFamily`). For a continuous `ι : Y → P`
on a compact space `Y` with a finite measure `ν`, there is a classical symbol `b` of order `m` such
that the function `y ↦ Op(c_{ι y}) u (x)` is integrable and

`∫ Op(c_{ι y}) u (x) dν(y) = Op(b) u (x)`

for every Schwartz function `u`, and the principal symbol of `b` is the average of the leading
terms of the `c_{ι y}` on the diagonal, which are integrable in `y`. -/
theorem ClassicalSymbol.exists_integral_quantizeAmplitudeValue_compAmplitudeFamily_eq
    (a : ClassicalSymbol n V W m) {κ : CoordinateSpace n × P → CoordinateSpace n}
    (hκ : ContDiff ℝ ∞ κ)
    {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hM : ContDiff ℝ ∞ M) {g : (CoordinateSpace n × CoordinateSpace n) × P → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgM : ∀ w ∈ tsupport g, IsUnit (M w))
    (ν : Measure Y) [IsFiniteMeasure ν] {ι : Y → P} (hι : Continuous ι) :
    ∃ b : ClassicalSymbol n V W m, (∀ x ξ,
        Integrable (fun y ↦
          ((a.compAmplitudeFamily hκ hM hg hgc hgM (ι y)).term 0).coefficient ((x, x), ξ)) ν ∧
        b.principal.coefficient (x, ξ) =
          ∫ y, ((a.compAmplitudeFamily hκ hM hg hgc hgM (ι y)).term 0).coefficient ((x, x), ξ)
            ∂ν) ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) x,
        Integrable (fun y ↦ quantizeAmplitudeValue
          (a.compAmplitudeFamily hκ hM hg hgc hgM (ι y)).toAmplitude.coefficient u x) ν ∧
        ∫ y, quantizeAmplitudeValue
            (a.compAmplitudeFamily hκ hM hg hgc hgM (ι y)).toAmplitude.coefficient u x ∂ν =
          quantizeSchwartzValue b.toSymbol.coefficient u x := by
  -- The classical amplitudes as a family over `Y`.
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
    fun x ξ ↦ ⟨?_, by rw [ClassicalAmplitude.coefficient_principal_leftSymbol_integral]⟩,
    fun u x ↦ ⟨ClassicalAmplitude.integrable_quantizeAmplitudeValue ν c hjets hbound hsupp u x,
      (ClassicalAmplitude.quantizeSchwartzValue_leftSymbol_integral ν c hjets htjets hbound hsupp
        u x).symm⟩⟩
  -- The leading terms vanish at the zero frequency, and are continuous in `y` at the others.
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have h := (continuousMultilinearCurryFin0 ℝ _ _).continuous.comp ((htjets 0 0).comp_continuous
    (continuous_id.prodMk (continuous_const (y := ((x, x), ξ)))) fun y ↦ ⟨mem_univ y, hξ⟩)
  simp only [Function.comp_def, iteratedFDeriv_zero_eq_comp] at h
  exact integrableOn_univ.1 (h.continuousOn.integrableOn_compact' isCompact_univ .univ)

/-- **Averages of transported classical operators are classical.** Let `κ_p` be homeomorphisms of
`ℝⁿ`, smooth in `(x, p)` jointly with inverses continuous in `(z, p)`, for parameters `p` in a
finite-dimensional real normed space, and let `ι : Y → P` be continuous on a compact space `Y` with
a finite measure `ν`. Let `a` be a classical symbol of order `m` vanishing at positions outside a
compact set `K`, and `ψ` a smooth compactly supported cutoff such that, for every `y`, `Dκ_{ι y}` is
invertible on the support of `ψ` and the averaged derivative `hadamardFactor (κ (ι y)) z x` is
invertible whenever `κ_{ι y} x ∈ K` and `z` lies in the support of `ψ`. Then there is a classical
symbol `b` of order `m` such that, whenever `v_y ∘ κ_{ι y} = ψ • u` for every `y`, the function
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
  obtain ⟨b, hb, hbop⟩ :=
    a.exists_integral_quantizeAmplitudeValue_compAmplitudeFamily_eq hκ hM hg hgc hgM ν hι
  refine ⟨b, fun x ξ ↦ ?_, fun u v huv x ↦ ?_⟩
  · -- On the diagonal `g(x, x, p) = ψ(x)` and `M(x, x, p) = (Dκ_p(x)*)⁻¹`.
    rw [(hb x ξ).2, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun y ↦
      a.coefficient_term_zero_compAmplitudeFamily_self haK hκ hM hg hgc hgM (hg₁ _ ⟨y, rfl⟩)
        (hM₁ _ ⟨y, rfl⟩) x ξ)
  -- Each transported operator is the quantization of its amplitude.
  have hcy : (fun y ↦ quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (ι y) x)) =
      fun y ↦ quantizeAmplitudeValue
        (a.compAmplitudeFamily hκ hM hg hgc hgM (ι y)).toAmplitude.coefficient u x :=
    funext fun y ↦ by
      rw [hop a.toSymbol haK (ι y) ⟨y, rfl⟩ u (v y) (huv y) x,
        Amplitude.quantizeSchwartzValue_leftSymbol, ClassicalSymbol.toAmplitude_compAmplitudeFamily]
  rw [hcy]
  exact hbop u x

omit [CompleteSpace V] [CompleteSpace W] in
/-- **Transported homogeneous symbols are continuous in the parameter.** Let `κ_p` be maps of `ℝⁿ`
indexed by a topological space, whose value `κ_p z` and derivative `Dκ_p(z)` at the point `z`
depend continuously on `p`, with `Dκ_p(z)` invertible for every `p`. The value
`a(κ_p z, (Dκ_p(z)*)⁻¹ η)` of a homogeneous symbol `a` at the moved point and the transported
frequency, the integrand of the principal symbol in
`TauCeti.ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq`, depends continuously on
`p`. -/
theorem HomogeneousSymbol.continuous_coefficient_adjoint_ringInverse_fderiv {X : Type*}
    [TopologicalSpace X] (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m)
    {κ : X → CoordinateSpace n → CoordinateSpace n} {z : CoordinateSpace n}
    (hκc : Continuous fun p ↦ κ p z) (hκd : Continuous fun p ↦ fderiv ℝ (κ p) z)
    (hκu : ∀ p, IsUnit (fderiv ℝ (κ p) z)) (η : CoordinateSpace n) :
    Continuous fun p ↦ a.coefficient (κ p z,
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ p) z)) η) := by
  rcases eq_or_ne η 0 with rfl | hη
  · simpa using continuous_const
  have hinv : Continuous fun p ↦ Ring.inverse (fderiv ℝ (κ p) z) :=
    continuous_iff_continuousAt.2 fun p ↦ hκd.continuousAt.ringInverse (hκu p)
  refine a.continuousOn_coefficient.comp_continuous
    (hκc.prodMk ((ContinuousLinearMap.adjoint.continuous.comp hinv).clm_apply continuous_const))
    fun p h0 ↦ hη ?_
  -- The adjoint of the invertible map `Dκ_p(z)⁻¹` is invertible, so it does not kill `η ≠ 0`.
  have hu := (hκu p).ringInverse.star
  rw [ContinuousLinearMap.star_eq_adjoint] at hu
  exact (ContinuousLinearMap.isUnit_iff_bijective.1 hu).1 (h0.trans (map_zero _).symm)

omit [CompleteSpace V] in
/-- If `v ∘ κ = ψ • u` on a set `N` containing the support of `ψ`, and `v` vanishes off the image of
the support of `ψ`, then `v ∘ g = ψ • u` on the whole space for any injective `g` agreeing with `κ`
on `N`. -/
private theorem apply_homeomorph_eq_smul {g : CoordinateSpace n ≃ₜ CoordinateSpace n}
    {κ : CoordinateSpace n → CoordinateSpace n} {N : Set (CoordinateSpace n)}
    (hgN : ∀ x ∈ N, g x = κ x) {ψ : CoordinateSpace n → ℝ} (hψN : tsupport ψ ⊆ N)
    {u v : CoordinateSpace n → V} (hv : ∀ z ∈ N, v (κ z) = ψ z • u z)
    (hv0 : ∀ w ∉ κ '' tsupport ψ, v w = 0) (z : CoordinateSpace n) : v (g z) = ψ z • u z := by
  by_cases hz : z ∈ N
  · rw [hgN z hz]
    exact hv z hz
  have hψz : z ∉ tsupport ψ := fun h ↦ hz (hψN h)
  rw [image_eq_zero_of_notMem_tsupport hψz, zero_smul]
  exact hv0 _ fun ⟨z', hz', hzz'⟩ ↦ hψz (g.injective ((hgN z' (hψN hz')).trans hzz') ▸ hz')

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
/-- Near `(x₀, p₀)`, a family `κ` of local changes of coordinates agrees with a family `g` of
global diffeomorphisms with invertible derivatives and Hadamard factors: for `p` in an open
neighbourhood `O` of `p₀`, `g p` and its derivative agree with `κ (·, p)` and its derivative on an
open neighbourhood `N` of `x₀`, with `N × O ⊆ U`. For a continuous `ι : Y → P` and a compactly
supported `φ`, a smooth compactly supported cutoff `θ` equals `1` at the positions `g (ι y) x` with
`φ x ≠ 0`. -/
private theorem exists_isOpen_eqOn_homeomorph_family_cutoff
    {κ : CoordinateSpace n × P → CoordinateSpace n} {U : Set (CoordinateSpace n × P)}
    (hκ : ContDiffOn ℝ ∞ κ U) (hU : IsOpen U) {x₀ : CoordinateSpace n} {p₀ : P}
    (h₀ : (x₀, p₀) ∈ U) (hκ₀ : IsUnit (fderiv ℝ (fun x ↦ κ (x, p₀)) x₀)) :
    ∃ N : Set (CoordinateSpace n), IsOpen N ∧ x₀ ∈ N ∧ ∃ O : Set P, IsOpen O ∧ p₀ ∈ O ∧
      N ×ˢ O ⊆ U ∧ ∃ g : P → CoordinateSpace n ≃ₜ CoordinateSpace n,
        (ContDiff ℝ ∞ fun q : CoordinateSpace n × P ↦ g q.2 q.1) ∧
        (Continuous fun q : CoordinateSpace n × P ↦ (g q.2).symm q.1) ∧
        (∀ p x, IsUnit (fderiv ℝ (g p) x)) ∧ (∀ p x z, IsUnit (hadamardFactor (g p) z x)) ∧
        (∀ p ∈ O, ∀ x ∈ N, g p x = κ (x, p)) ∧
        (∀ p ∈ O, ∀ x ∈ N, fderiv ℝ (g p) x = fderiv ℝ (fun x' ↦ κ (x', p)) x) ∧
        ∀ {ι : Y → P}, Continuous ι → ∀ {φ : CoordinateSpace n → ℝ}, HasCompactSupport φ →
          ∃ θ : CoordinateSpace n → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
            ∀ y {x}, φ x ≠ 0 → θ (g (ι y) x) = 1 := by
  obtain ⟨N₁, O₁, hN₁, hx₁, hO₁, hp₁, hNO₁⟩ := mem_nhds_prod_iff'.1 (hU.mem_nhds h₀)
  obtain ⟨N₂, hN₂, hx₂, O₂, hO₂, hp₂, g, hgc, hgs, hgu, hgΦ, hgN₂⟩ :=
    hκ.exists_isOpen_eqOn_homeomorph_family_isUnit_hadamardFactor hU le_top h₀ hκ₀
  have hgN (p) (hp : p ∈ O₁ ∩ O₂) (x) (hx : x ∈ N₁ ∩ N₂) : g p x = κ (x, p) := hgN₂ p hp.2 x hx.2
  refine ⟨N₁ ∩ N₂, hN₁.inter hN₂, ⟨hx₁, hx₂⟩, O₁ ∩ O₂, hO₁.inter hO₂, ⟨hp₁, hp₂⟩,
    fun q hq ↦ hNO₁ ⟨hq.1.1, hq.2.1⟩, g, hgc, hgs, hgu, hgΦ, hgN, fun p hp x hx ↦
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem ((hN₁.inter hN₂).mem_nhds hx)
      fun _ h ↦ hgN p hp _ h), @fun ι hι φ hφc ↦ ?_⟩
  have hK : IsCompact ((fun q : CoordinateSpace n × Y ↦ g (ι q.2) q.1) '' (tsupport φ ×ˢ univ)) :=
    (hφc.isCompact.prod isCompact_univ).image
      (hgc.continuous.comp (continuous_fst.prodMk (hι.comp continuous_snd)))
  obtain ⟨θ, hθ, -, hθ1, hθc, -⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  exact ⟨θ, hθ, hθc, fun y x hx ↦
    (hθ1 _ ⟨(x, y), ⟨subset_tsupport _ hx, mem_univ y⟩, rfl⟩).self_of_nhds⟩

/-- **Averages over families of local changes of coordinates.** Let `κ : ℝⁿ × P → ℝⁿ` be smooth on
an open set `U`, where `P` is a finite-dimensional real normed space of parameters, let
`(x₀, p₀) ∈ U`, and let `x ↦ κ (x, p₀)` have an invertible derivative at `x₀`. For instance, for
a smooth action `ρ` of a Lie group on a manifold, charts `e`, `e'` of the manifold and a chart of
the group, `κ (x, p) = e' ((ρ g)⁻¹ (e⁻¹ x))`, where `g` has chart coordinates `p`. Then there
are open neighbourhoods `N` of `x₀` and `O` of `p₀` such that the local changes of coordinates
`κ_p = κ (·, p)`, `p ∈ O`, average as in
`TauCeti.ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq`, for cutoffs supported in
`N`: for every classical symbol `a` of order `m`, every compact space `Y` with a finite measure `ν`,
every continuous `ι : Y → P` with values in `O`, and all smooth cutoffs `φ`, `ψ` with compact
supports in `N`, there is a classical symbol `b` of order `m` with principal symbol

`σ(b)(x, ξ) = φ(x) ψ(x) ∫ σ(a)(κ_{ι y} x, (Dκ_{ι y}(x)*)⁻¹ ξ) dν(y)`

such that, whenever `v_y ∘ κ_{ι y} = ψ • u` on `N` and `v_y` vanishes off `κ_{ι y}(supp ψ)` for
every `y`, the function `y ↦ φ(x) Op(a) v_y (κ_{ι y} x)` is integrable with integral
`Op(b) u (x)`. -/
theorem ClassicalSymbol.exists_isOpen_forall_integral_smul_quantizeSchwartzValue_comp_eq
    {κ : CoordinateSpace n × P → CoordinateSpace n} {U : Set (CoordinateSpace n × P)}
    (hκ : ContDiffOn ℝ ∞ κ U) (hU : IsOpen U) {x₀ : CoordinateSpace n} {p₀ : P}
    (h₀ : (x₀, p₀) ∈ U) (hκ₀ : IsUnit (fderiv ℝ (fun x ↦ κ (x, p₀)) x₀)) :
    ∃ N : Set (CoordinateSpace n), IsOpen N ∧ x₀ ∈ N ∧ ∃ O : Set P, IsOpen O ∧ p₀ ∈ O ∧
      ∀ (a : ClassicalSymbol n V W m) (ν : Measure Y) [IsFiniteMeasure ν] {ι : Y → P},
        Continuous ι → (∀ y, ι y ∈ O) → ∀ {φ ψ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ φ →
        HasCompactSupport φ → tsupport φ ⊆ N → ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ N →
        ∃ b : ClassicalSymbol n V W m, (∀ x ξ, b.principal.coefficient (x, ξ) =
            (φ x * ψ x) • ∫ y, a.principal.coefficient (κ (x, ι y),
              ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (fun x' ↦ κ (x', ι y)) x)) ξ)
                ∂ν) ∧
          ∀ (u : 𝓢(CoordinateSpace n, V)) (v : Y → 𝓢(CoordinateSpace n, V)),
            (∀ y, ∀ z ∈ N, v y (κ (z, ι y)) = ψ z • u z) →
            (∀ y, ∀ w ∉ (fun z ↦ κ (z, ι y)) '' tsupport ψ, v y w = 0) → ∀ x,
              Integrable (fun y ↦ φ x • quantizeSchwartzValue a.toSymbol.coefficient (v y)
                (κ (x, ι y))) ν ∧
              ∫ y, φ x • quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (x, ι y)) ∂ν =
                quantizeSchwartzValue b.toSymbol.coefficient u x := by
  -- Near `(x₀, p₀)`, `κ` is a family `g` of global diffeomorphisms with invertible derivatives
  -- and Hadamard factors.
  obtain ⟨N, hN, hx₀, O, hO, hp₀, -, g, hgc, hgs, hgu, hgΦ, hgN, hgNd, hcut⟩ :=
    exists_isOpen_eqOn_homeomorph_family_cutoff (Y := Y) hκ hU h₀ hκ₀
  refine ⟨N, hN, hx₀, O, hO, hp₀, fun a ν _ ι hι hιO φ ψ hφ hφc hφN hψ hψc hψN ↦ ?_⟩
  -- Only the positions `κ_{ι y} x` with `x` in the support of `φ` matter, so the symbol may be cut
  -- off in space by `θ`, and the theorem for the global diffeomorphisms `g p` applies.
  obtain ⟨θ, hθ, hθc, hθφ⟩ := hcut hι hφc
  have hθ' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ θ) := Complex.ofRealCLM.contDiff.comp hθ
  have hφ' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := Complex.ofRealCLM.contDiff.comp hφ
  obtain ⟨b, hb, hop⟩ := (a.smulLeft hθ').exists_integral_quantizeSchwartzValue_comp_eq
    hθc.isCompact (fun z hz η ↦ by simp [image_eq_zero_of_notMem_tsupport hz]) ν g hgc hgs hι hψ
    hψc (fun y z _ ↦ hgu (ι y) z) fun y x _ z _ ↦ hgΦ (ι y) x z
  refine ⟨b.smulLeft hφ', fun x ξ ↦ ?_, fun u v hv hv0 x ↦ ?_⟩
  · rw [coefficient_principal_smulLeft, hb]
    by_cases hx : φ x * ψ x = 0
    · rcases mul_eq_zero.1 hx with h | h <;> simp [h]
    obtain ⟨hφx, hψx⟩ := mul_ne_zero_iff.1 hx
    have hxN : x ∈ N := hψN (subset_tsupport _ hψx)
    have hint (y : Y) : (a.smulLeft hθ').principal.coefficient (g (ι y) x,
          ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (g (ι y)) x)) ξ) =
        a.principal.coefficient (κ (x, ι y),
          ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (fun x' ↦ κ (x', ι y)) x)) ξ) := by
      rw [coefficient_principal_smulLeft, Function.comp_apply, hθφ y hφx, hgN _ (hιO y) _ hxN,
        hgNd _ (hιO y) _ hxN]
      simp
    simp only [hint]
    simp [smul_smul, Complex.coe_smul]
  obtain ⟨hi, he⟩ := hop u v (fun y ↦ apply_homeomorph_eq_smul (hgN _ (hιO y)) hψN (hv y) (hv0 y)) x
  have heq : (fun y ↦ φ x • quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (x, ι y))) =
      fun y ↦ (φ x : ℂ) •
        quantizeSchwartzValue (a.smulLeft hθ').toSymbol.coefficient (v y) (g (ι y) x) := by
    funext y
    by_cases hx : φ x = 0
    · simp [hx]
    rw [toSymbol_smulLeft, Symbol.quantizeSchwartzValue_smulLeft, Function.comp_apply, hθφ y hx,
      hgN _ (hιO y) _ (hφN (subset_tsupport _ hx))]
    simp [Complex.coe_smul]
  rw [heq, toSymbol_smulLeft hφ' b, Symbol.quantizeSchwartzValue_smulLeft, ← he, integral_smul]
  exact ⟨hi.smul _, by rw [Function.comp_apply, Complex.ofRealCLM_apply]⟩

/-! ### Averages with maps of the fibres -/

section FibreMaps

variable {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
  [NormedSpace ℂ W']

omit [CompleteSpace V] [CompleteSpace W] [FiniteDimensional ℝ P] in
/-- For a smooth family `R(z, p)` of maps of the fibres, a basis `(fⱼ)` of the space of such maps,
a Schwartz function `u` and a compact set `C`, there are Schwartz functions `wʲ_p` with
`wʲ_p(z) = Rʲ(z, p) fⱼ (u z)` on `C`, where `Rʲ` are the coordinates of `R`: cut off by a smooth
compactly supported function equal to `1` on `C`. -/
private theorem exists_schwartzMap_eq_basis_repr_smul {ιR : Type*}
    (bR : Module.Basis ιR ℝ (V' →L[ℂ] V)) [FiniteDimensional ℝ (V' →L[ℂ] V)]
    {R : CoordinateSpace n × P → V' →L[ℂ] V} (hR : ContDiff ℝ ∞ R) (u : 𝓢(CoordinateSpace n, V'))
    {C : Set (CoordinateSpace n)} (hC : IsCompact C) :
    ∃ w : ιR → P → 𝓢(CoordinateSpace n, V), ∀ j p, ∀ z ∈ C,
      w j p z = bR.repr (R (z, p)) j • bR j (u z) := by
  obtain ⟨θ, hθ, -, hθ1, hθc, -⟩ :=
    hC.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  have hc (j : ιR) (p : P) :
      HasCompactSupport fun z ↦ (θ z * bR.repr (R (z, p)) j) • bR j (u z) :=
    hθc.mul_right.smul_right
  have hs (j : ιR) (p : P) : ContDiff ℝ ∞ fun z ↦ (θ z * bR.repr (R (z, p)) j) • bR j (u z) :=
    (hθ.mul ((bR.coord j).toContinuousLinearMap.contDiff.comp (hR.comp (by fun_prop)))).smul
      (((bR j).restrictScalars ℝ).contDiff.comp (u.smooth ⊤))
  exact ⟨fun j p ↦ (hc j p).toSchwartzMap (hs j p), fun j p z hz ↦ by
    simp [(hθ1 z hz).self_of_nhds]⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V']
  [FiniteDimensional ℂ W']

omit [CompleteSpace V] [CompleteSpace W] in
/-- **Averages of transported classical operators with maps of the fibres are classical.** Let
`κ_p`, `ι : Y → P`, `ν`, the classical symbol `a` of order `m` vanishing at positions outside the
compact set `K`, and the cutoff `ψ` be as in
`TauCeti.ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq`, and let
`L(x, p) : W → W'` and `R(z, p) : V' → V` be maps of finite-dimensional fibres, smooth in the
position and the parameter. Then there is a classical symbol `b` of order `m` such that, whenever
`v_y (κ_{ι y} z) = ψ(z) R(z, ι y) (u z)` for every `y`, the function
`y ↦ L(x, ι y) (Op(a) v_y (κ_{ι y} x))` is integrable and

`∫ L(x, ι y) (Op(a) v_y (κ_{ι y} x)) dν(y) = Op(b) u (x)`,

and the principal symbol of `b` is
`σ(b)(x, ξ) = ψ(x) ∫ L(x, ι y) ∘ σ(a)(κ_{ι y} x, (Dκ_{ι y}(x)*)⁻¹ ξ) ∘ R(x, ι y) dν(y)`.

Read in charts and local frames, the conjugate `g · P · g⁻¹` of an operator `P` between vector
bundles by a group acting on the bundles is a transported operator of this form, with the
transition maps of `g` on the base as the changes of coordinates and its actions on the fibres,
read in the frames, as `L` and `R`. -/
theorem ClassicalSymbol.exists_integral_apply_quantizeSchwartzValue_comp_eq
    (a : ClassicalSymbol n V W m) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ z ∉ K, ∀ η, a.toSymbol.coefficient (z, η) = 0) (ν : Measure Y) [IsFiniteMeasure ν]
    (κ : P → CoordinateSpace n ≃ₜ CoordinateSpace n)
    (hκ : ContDiff ℝ ∞ fun q : CoordinateSpace n × P ↦ κ q.2 q.1)
    (hκs : Continuous fun q : CoordinateSpace n × P ↦ (κ q.2).symm q.1) {ι : Y → P}
    (hι : Continuous ι) {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hκ' : ∀ y, ∀ z ∈ tsupport ψ, IsUnit (fderiv ℝ (κ (ι y)) z))
    (hΦ : ∀ y x, κ (ι y) x ∈ K → ∀ z ∈ tsupport ψ, IsUnit (hadamardFactor (κ (ι y)) z x))
    {L : CoordinateSpace n × P → W →L[ℂ] W'} (hL : ContDiff ℝ ∞ L)
    {R : CoordinateSpace n × P → V' →L[ℂ] V} (hR : ContDiff ℝ ∞ R) :
    ∃ b : ClassicalSymbol n V' W' m, (∀ x ξ, b.principal.coefficient (x, ξ) =
        ψ x • ∫ y, L (x, ι y) ∘L a.principal.coefficient (κ (ι y) x,
          ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ (ι y)) x)) ξ) ∘L R (x, ι y) ∂ν) ∧
      ∀ (u : 𝓢(CoordinateSpace n, V')) (v : Y → 𝓢(CoordinateSpace n, V)),
        (∀ y z, v y (κ (ι y) z) = ψ z • R (z, ι y) (u z)) → ∀ x,
          Integrable (fun y ↦ L (x, ι y)
            (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (ι y) x))) ν ∧
          ∫ y, L (x, ι y) (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (ι y) x)) ∂ν =
            quantizeSchwartzValue b.toSymbol.coefficient u x := by
  obtain ⟨M, g, hM, hg, hgc, hgM, hg₁, hM₁, -, hop⟩ :=
    exists_forall_quantizeSchwartzValue_comp_eq_compAmplitudeFamily (V := V) (W := W') hK
      (isCompact_range hι) κ hκ hκs hψ hψc (fun _ ⟨y, hy⟩ ↦ hy ▸ hκ' y) (fun _ ⟨y, hy⟩ ↦ hy ▸ hΦ y)
  -- Real bases `(eᵢ)`, `(fⱼ)` of the spaces of maps of the fibres.
  set bL := Module.finBasis ℝ (W →L[ℂ] W')
  set bR := Module.finBasis ℝ (V' →L[ℂ] V)
  set ιL := Fin (Module.finrank ℝ (W →L[ℂ] W'))
  set ιR := Fin (Module.finrank ℝ (V' →L[ℂ] V))
  -- The maps `T ↦ eᵢ ∘ T` and `T ↦ eᵢ ∘ T ∘ fⱼ` of the coefficients.
  set ΦL : ιL → (V →L[ℂ] W) →L[ℝ] (V →L[ℂ] W') := fun i ↦
    (ContinuousLinearMap.compL ℂ V W W' (bL i)).restrictScalars ℝ with hΦL
  set Φ : ιL × ιR → (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W') := fun k ↦
    (((ContinuousLinearMap.compL ℂ V' V W').flip (bR k.2)).comp
      (ContinuousLinearMap.compL ℂ V W W' (bL k.1))).restrictScalars ℝ with hΦ
  have hΦapp (k : ιL × ιR) (T : V →L[ℂ] W) : Φ k T = bL k.1 ∘L T ∘L bR k.2 := by
    simp [hΦ, ContinuousLinearMap.comp_assoc]
  -- Expanding `L` and `R` in the bases, `L ∘ T ∘ R = ∑ᵢⱼ Lⁱ Rʲ eᵢ ∘ T ∘ fⱼ`: this is
  -- `LinearMap.sum_repr_mul_repr_mul` for the real bilinear map `(L, R) ↦ L ∘ T ∘ R`.
  have hexp (L₀ : W →L[ℂ] W') (T : V →L[ℂ] W) (R₀ : V' →L[ℂ] V) :
      ∑ k, (bL.repr L₀ k.1 * bR.repr R₀ k.2) • Φ k T = L₀ ∘L T ∘L R₀ := by
    have h := LinearMap.sum_repr_mul_repr_mul bL bR L₀ R₀
      (B := LinearMap.mk₂ ℝ (fun L R ↦ L ∘L T ∘L R) (fun _ _ _ ↦ ContinuousLinearMap.add_comp ..)
        (fun _ _ _ ↦ ContinuousLinearMap.smul_comp ..)
        (fun _ _ _ ↦ by simp [ContinuousLinearMap.comp_add])
        (fun _ _ _ ↦ by simp [ContinuousLinearMap.comp_smul]))
    simp_rw [hΦapp]
    simpa [Finsupp.sum_fintype, Fintype.sum_prod_type, smul_smul] using h
  -- The weights `Lⁱ(x, p) Rʲ(z, p) g(x, z, p)` of the amplitudes of `eᵢ ∘ a ∘ fⱼ`.
  set g' : ιL × ιR → (CoordinateSpace n × CoordinateSpace n) × P → ℝ := fun k w ↦
    (bL.repr (L (w.1.1, w.2)) k.1 * bR.repr (R (w.1.2, w.2)) k.2) * g w with hg'_def
  have hg' (k) : ContDiff ℝ ∞ (g' k) :=
    (((bL.coord k.1).toContinuousLinearMap.contDiff.comp (hL.comp (by fun_prop))).mul
      ((bR.coord k.2).toContinuousLinearMap.contDiff.comp (hR.comp (by fun_prop)))).mul hg
  have hgc' (k) : HasCompactSupport (g' k) := hgc.mul_left
  have hgM' (k) : ∀ w ∈ tsupport (g' k), IsUnit (M w) := fun w hw ↦
    hgM w (tsupport_mul_subset_right hw)
  choose b hb hbop using fun k ↦
    (a.map (Φ k)).exists_integral_quantizeAmplitudeValue_compAmplitudeFamily_eq hκ hM (hg' k)
      (hgc' k) (hgM' k) ν hι
  -- The symbol is `b = ∑ᵢⱼ bᵢⱼ`, where `bᵢⱼ` averages the amplitudes of `eᵢ ∘ a ∘ fⱼ`.
  refine ⟨∑ k, b k, fun x ξ ↦ ?_, fun u v hv x ↦ ?_⟩
  · -- Principal symbol: on the diagonal the weights are `Lⁱ(x, p) Rʲ(x, p) ψ(x)`, and the sum
    -- over `i` and `j` reassembles `L ∘ σ(a) ∘ R`.
    rw [principal_sum, HomogeneousSymbol.coefficient_sum, Finset.sum_apply,
      Finset.sum_congr rfl fun k _ ↦ (hb k x ξ).2,
      ← integral_finsetSum _ fun k _ ↦ (hb k x ξ).1, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only
    rw [← hexp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(a.map (Φ k)).coefficient_term_zero_compAmplitudeFamily_self
      (fun z hz η ↦ by
        rw [toSymbol_map]
        exact Symbol.coefficient_map_eq_zero_of_coefficient_eq_zero _ (haK z hz η))
      hκ hM (hg' k) (hgc' k) (hgM' k)
      (ψ := fun x ↦ (bL.repr (L (x, ι y)) k.1 * bR.repr (R (x, ι y)) k.2) * ψ x)
      (fun x hx ↦ by rw [hg'_def]; simp only [hg₁ _ ⟨y, rfl⟩ x hx])
      (fun x hx hxψ ↦ hM₁ _ ⟨y, rfl⟩ x hx (tsupport_mul_subset_right hxψ)) x ξ,
      principal_map, HomogeneousSymbol.coefficient_map, mul_comm, mul_smul]
  -- Schwartz functions `wʲ_p` equal to `Rʲ(z, p) fⱼ (u z)` on the support of `ψ` and at the input
  -- positions of the support of `g`.
  obtain ⟨w, hw⟩ := exists_schwartzMap_eq_basis_repr_smul bR hR u (hψc.isCompact.union
    ((hgc.isCompact.image continuous_fst).image continuous_snd))
  -- Operator identity: for each `y`, the integrand is the sum of the quantizations of the
  -- amplitudes of the `eᵢ ∘ a ∘ fⱼ`.
  have key (y : Y) : L (x, ι y) (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (ι y) x)) =
      ∑ k, quantizeAmplitudeValue ((a.map (Φ k)).compAmplitudeFamily hκ hM (hg' k) (hgc' k)
        (hgM' k) (ι y)).toAmplitude.coefficient u x := by
    -- The input of `Op(a)` read back by `κ_p` is `∑ⱼ wʲ_p`, where `ψ ≠ 0`.
    have hvw (z : CoordinateSpace n) : v y (κ (ι y) z) = ψ z • (∑ j, w j (ι y)) z := by
      rw [hv y z]
      rcases eq_or_ne (ψ z) 0 with hz | hz
      · simp [hz]
      simp only [FunLike.coe_sum, Finset.sum_apply,
        hw _ _ z (.inl (subset_tsupport _ hz))]
      congr 1
      conv_lhs => rw [← bR.sum_repr (R (z, ι y))]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply]
    -- Each `eᵢ ∘ Op(a)` is the sum over `j` of the quantizations of the amplitudes of `eᵢ ∘ a`.
    have hi (i : ιL) : bL i (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (ι y) x)) =
        ∑ j, quantizeAmplitudeValue ((a.toSymbol.map (ΦL i)).compAmplitudeFamily hκ hM hg hgc
          hgM (ι y)).coefficient (w j (ι y)) x := by
      rw [← Symbol.quantizeSchwartzValue_ofSpatial_comp (f := fun _ ↦ bL i) contDiff_const]
      have hc : ((Symbol.ofSpatial (fun _ ↦ bL i) contDiff_const).comp a.toSymbol).coefficient =
          (a.toSymbol.map (ΦL i)).coefficient := funext fun q ↦ by simp [hΦL]
      rw [hc, hop _ (fun z hz η ↦ Symbol.coefficient_map_eq_zero_of_coefficient_eq_zero _
        (haK z hz η)) (ι y) ⟨y, rfl⟩ _ (v y) hvw x, Symbol.quantizeSchwartzValue_sum_right]
      simp only [Amplitude.quantizeSchwartzValue_leftSymbol]
    conv_lhs => rw [← bL.sum_repr (L (x, ι y))]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, hi,
      Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ClassicalSymbol.toAmplitude_compAmplitudeFamily, toSymbol_map]
    refine (quantizeAmplitudeValue_eq_smul_of_forall_apply_eq _ fun z ξ ↦ ?_).symm
    rcases eq_or_ne (g ((x, z), ι y)) 0 with h | h
    · simp [hg'_def, h]
    simp [hg'_def, hw j (ι y) z (.inr ⟨(x, z), ⟨((x, z), ι y), subset_tsupport _ h, rfl⟩, rfl⟩),
      hΦapp, hΦL, smul_smul, ContinuousLinearMap.map_smul_of_tower, mul_assoc, mul_comm (g _)]
  simp only [key]
  refine ⟨integrable_finsetSum _ fun k _ ↦ (hbop k u x).1, ?_⟩
  rw [integral_finsetSum _ fun k _ ↦ (hbop k u x).1, toSymbol_sum,
    Symbol.quantizeSchwartzValue_sum_left]
  exact Finset.sum_congr rfl fun k _ ↦ (hbop k u x).2

omit [CompleteSpace V] [CompleteSpace W] in
/-- **Averages over families of local changes of coordinates, with maps of the fibres.** Let
`κ : ℝⁿ × P → ℝⁿ` be smooth on an open set `U`, let `(x₀, p₀) ∈ U`, and let `x ↦ κ (x, p₀)` have
an invertible derivative at `x₀`. Then there are open neighbourhoods `N` of `x₀` and `O` of `p₀`
such that the local changes of coordinates `κ_p = κ (·, p)`, `p ∈ O`, average as in
`TauCeti.ClassicalSymbol.exists_integral_apply_quantizeSchwartzValue_comp_eq`, for cutoffs
supported in `N`: for every classical symbol `a` of order `m`, every compact space `Y` with a
finite measure `ν`, every continuous `ι : Y → P` with values in `O`, all smooth cutoffs `φ`, `ψ`
with compact supports in `N`, and all families `L(x, p) : W → W'` and `R(z, p) : V' → V` of maps
of finite-dimensional fibres smooth on `U`, there is a classical symbol `b` of order `m` with
principal symbol

`σ(b)(x, ξ) = φ(x) ψ(x) ∫ L(x, ι y) ∘ σ(a)(κ_{ι y} x, (Dκ_{ι y}(x)*)⁻¹ ξ) ∘ R(x, ι y) dν(y)`

such that, whenever `v_y (κ_{ι y} z) = ψ(z) R(z, ι y) (u z)` for `z ∈ N` and `v_y` vanishes off
`κ_{ι y}(supp ψ)` for every `y`, the function `y ↦ φ(x) L(x, ι y) (Op(a) v_y (κ_{ι y} x))` is
integrable with integral `Op(b) u (x)`. -/
theorem ClassicalSymbol.exists_isOpen_forall_integral_smul_apply_quantizeSchwartzValue_comp_eq
    {κ : CoordinateSpace n × P → CoordinateSpace n} {U : Set (CoordinateSpace n × P)}
    (hκ : ContDiffOn ℝ ∞ κ U) (hU : IsOpen U) {x₀ : CoordinateSpace n} {p₀ : P}
    (h₀ : (x₀, p₀) ∈ U) (hκ₀ : IsUnit (fderiv ℝ (fun x ↦ κ (x, p₀)) x₀)) :
    ∃ N : Set (CoordinateSpace n), IsOpen N ∧ x₀ ∈ N ∧ ∃ O : Set P, IsOpen O ∧ p₀ ∈ O ∧
      ∀ (a : ClassicalSymbol n V W m) (ν : Measure Y) [IsFiniteMeasure ν] {ι : Y → P},
        Continuous ι → (∀ y, ι y ∈ O) → ∀ {φ ψ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ φ →
        HasCompactSupport φ → tsupport φ ⊆ N → ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ N → ∀ {L : CoordinateSpace n × P → W →L[ℂ] W'}, ContDiffOn ℝ ∞ L U →
        ∀ {R : CoordinateSpace n × P → V' →L[ℂ] V}, ContDiffOn ℝ ∞ R U →
        ∃ b : ClassicalSymbol n V' W' m, (∀ x ξ, b.principal.coefficient (x, ξ) =
            (φ x * ψ x) • ∫ y, L (x, ι y) ∘L a.principal.coefficient (κ (x, ι y),
              ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (fun x' ↦ κ (x', ι y)) x))
                ξ) ∘L R (x, ι y) ∂ν) ∧
          ∀ (u : 𝓢(CoordinateSpace n, V')) (v : Y → 𝓢(CoordinateSpace n, V)),
            (∀ y, ∀ z ∈ N, v y (κ (z, ι y)) = ψ z • R (z, ι y) (u z)) →
            (∀ y, ∀ w ∉ (fun z ↦ κ (z, ι y)) '' tsupport ψ, v y w = 0) → ∀ x,
              Integrable (fun y ↦ φ x • L (x, ι y)
                (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (x, ι y)))) ν ∧
              ∫ y, φ x • L (x, ι y)
                  (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (x, ι y))) ∂ν =
                quantizeSchwartzValue b.toSymbol.coefficient u x := by
  -- Near `(x₀, p₀)`, `κ` is a family `g` of global diffeomorphisms with invertible derivatives
  -- and Hadamard factors.
  obtain ⟨N, hN, hx₀, O, hO, hp₀, hNO, g, hgc, hgs, hgu, hgΦ, hgN, hgNd, hcut⟩ :=
    exists_isOpen_eqOn_homeomorph_family_cutoff (Y := Y) hκ hU h₀ hκ₀
  refine ⟨N, hN, hx₀, O, hO, hp₀, fun a ν _ ι hι hιO φ ψ hφ hφc hφN hψ hψc hψN L hL R hR ↦ ?_⟩
  -- `L` and `R` are only read at `(x, ι y)` with `x` in the supports of `φ` and `ψ`, a compact
  -- subset of `U`; cut off near it, they become smooth on the whole space.
  have hsU : (tsupport φ ∪ tsupport ψ) ×ˢ range ι ⊆ U := by
    rintro ⟨x, p⟩ ⟨hx, y, rfl⟩
    exact hNO ⟨union_subset hφN hψN hx, hιO y⟩
  obtain ⟨χ, hχ, -, hχ1, -, hχU⟩ := ((hφc.isCompact.union hψc.isCompact).prod
    (isCompact_range hι)).exists_contDiff_cutoff_eventuallyEq_one hU hsU
  have hχ1' (y : Y) {x : CoordinateSpace n} (hx : x ∈ tsupport φ ∪ tsupport ψ) :
      χ (x, ι y) = 1 :=
    (hχ1 _ ⟨hx, mem_range_self y⟩).self_of_nhds
  obtain ⟨L', hL', hLL⟩ : ∃ L' : CoordinateSpace n × P → W →L[ℂ] W', ContDiff ℝ ∞ L' ∧
      ∀ y x, φ x ≠ 0 → L' (x, ι y) = L (x, ι y) :=
    ⟨_, hL.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU, fun y x hx ↦ by
      simp only [hχ1' y (.inl (subset_tsupport _ hx)), one_smul]⟩
  obtain ⟨R', hR', hRR⟩ : ∃ R' : CoordinateSpace n × P → V' →L[ℂ] V, ContDiff ℝ ∞ R' ∧
      ∀ y z, ψ z ≠ 0 → R' (z, ι y) = R (z, ι y) :=
    ⟨_, hR.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU, fun y z hz ↦ by
      simp only [hχ1' y (.inr (subset_tsupport _ hz)), one_smul]⟩
  -- Only the positions `κ_{ι y} x` with `x` in the support of `φ` matter, so the symbol may be cut
  -- off in space by `θ`, and `φ` is absorbed into `L'`.
  obtain ⟨θ, hθ, hθc, hθφ⟩ := hcut hι hφc
  have hθ' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ θ) := Complex.ofRealCLM.contDiff.comp hθ
  have hφL : ContDiff ℝ ∞ fun q : CoordinateSpace n × P ↦ (φ q.1 : ℂ) • L' q :=
    ((Complex.ofRealCLM.contDiff.comp hφ).comp contDiff_fst).smul hL'
  obtain ⟨b, hb, hop⟩ := (a.smulLeft hθ').exists_integral_apply_quantizeSchwartzValue_comp_eq
    hθc.isCompact (fun z hz η ↦ by simp [image_eq_zero_of_notMem_tsupport hz]) ν g hgc hgs hι hψ
    hψc (fun y z _ ↦ hgu (ι y) z) (fun y x _ z _ ↦ hgΦ (ι y) x z) hφL hR'
  refine ⟨b, fun x ξ ↦ ?_, fun u v hv hv0 x ↦ ?_⟩
  · rw [hb]
    by_cases hx : φ x * ψ x = 0
    · rcases mul_eq_zero.1 hx with h | h <;> simp [h]
    obtain ⟨hφx, hψx⟩ := mul_ne_zero_iff.1 hx
    have hxN : x ∈ N := hψN (subset_tsupport _ hψx)
    have hint (y : Y) : ((φ x : ℂ) • L' (x, ι y)) ∘L (a.smulLeft hθ').principal.coefficient
          (g (ι y) x, ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (g (ι y)) x)) ξ) ∘L
            R' (x, ι y) =
        φ x • (L (x, ι y) ∘L a.principal.coefficient (κ (x, ι y),
          ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (fun x' ↦ κ (x', ι y)) x)) ξ) ∘L
            R (x, ι y)) := by
      rw [hLL y x hφx, hRR y x hψx, coefficient_principal_smulLeft, Function.comp_apply,
        hθφ y hφx, hgN _ (hιO y) _ hxN, hgNd _ (hιO y) _ hxN]
      ext
      simp [Complex.coe_smul]
    simp only [hint, integral_smul, smul_smul, mul_comm]
  have hv' (y : Y) (z : CoordinateSpace n) : v y (g (ι y) z) = ψ z • R' (z, ι y) (u z) := by
    rw [apply_homeomorph_eq_smul (u := fun z ↦ R (z, ι y) (u z)) (hgN _ (hιO y)) hψN (hv y)
      (hv0 y) z]
    rcases eq_or_ne (ψ z) 0 with h | h
    · simp [h]
    rw [hRR y z h]
  obtain ⟨hi, he⟩ := hop u v hv' x
  have heq : (fun y ↦ φ x • L (x, ι y)
      (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (x, ι y)))) = fun y ↦
        ((φ x : ℂ) • L' (x, ι y))
          (quantizeSchwartzValue (a.smulLeft hθ').toSymbol.coefficient (v y) (g (ι y) x)) := by
    funext y
    by_cases hx : φ x = 0
    · simp [hx]
    rw [hLL y x hx, toSymbol_smulLeft, Symbol.quantizeSchwartzValue_smulLeft, Function.comp_apply,
      hθφ y hx, hgN _ (hιO y) _ (hφN (subset_tsupport _ hx))]
    simp [Complex.coe_smul]
  rw [heq]
  exact ⟨hi, he⟩

end FibreMaps

end TauCeti
