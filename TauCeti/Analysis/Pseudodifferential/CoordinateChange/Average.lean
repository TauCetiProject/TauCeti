/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Integral
public import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Basic
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Extension
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Basis
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Map
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft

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
partition of unity of `Y`. The integrand `y ↦ σ(a)(κ_y x, (Dκ_y(x)*)⁻¹ ξ)` of the principal
symbol is continuous when `κ_y x` and `Dκ_y(x)` depend continuously on `y` and `Dκ_y(x)` is
invertible
(`TauCeti.ClassicalSymbol.continuous_coefficient_principal_adjoint_ringInverse_fderiv`).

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

For operators between vector bundles the conjugates `g · P · g⁻¹` also involve the action of `g`
on the fibres. Read in trivializations, it composes the transported operators with linear maps
`A(x, p)` and `B(z, p)` of finite-dimensional fibres, smooth in the positions and the parameter.
For global changes of coordinates the average of these compositions,

`u ↦ ∫ A(x, ι y) Op(a) ((ψ B(·, ι y) u) ∘ κ_{ι y}⁻¹) (κ_{ι y} x) dν(y)`,

is again `Op(b)` for a classical `b` of order `m`, with principal symbol
`ψ(x) ∫ A(x, ι y) σ(a)(κ_{ι y} x, (Dκ_{ι y}(x)*)⁻¹ ξ) B(x, ι y) dν(y)`
(`TauCeti.ClassicalSymbol.exists_integral_apply_quantizeSchwartzValue_comp_eq`). For a family
`κ (·, p)` of local changes of coordinates as above, and fibre maps `A`, `B` smooth on the same
open set, the same holds for cutoffs `φ`, `ψ` supported near `x₀` and parameters near `p₀`, for the
average of `φ(x) A(x, ι y) Op(a) v_y (κ(x, ι y))`, with the extra factor `φ(x)` in the principal
symbol
(`TauCeti.ClassicalSymbol.exists_isOpen_forall_integral_smul_apply_quantizeSchwartzValue_comp_eq`).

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

The fibre maps reduce to this case. In real bases `(E_l)` and `(F_k)` of the spaces of linear maps
of the fibres, `A = ∑ α_l E_l` and `B = ∑ β_k F_k` with smooth real coefficients. The coefficients
`α_l(x, p)` and `β_k(z, p)` are scalar functions of the positions and the parameter, so they join
the weight `g(x, z, p)` of the amplitude, and the fixed maps `E_l` and `F_k` join the symbol, which
becomes `E_l ∘ a ∘ F_k`. Each of these entries averages as above, and so does their sum.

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
/-- **The average of a family of transported amplitudes.** For smooth data `κ`, `M`, `g` as in
`TauCeti.ClassicalSymbol.compAmplitudeFamily` and a continuous `ι : Y → P` on a compact space with
a finite measure `ν`, the quantizations `y ↦ Op(c_{ι y}) u (x)` of the classical amplitudes
`c_p(x, z, ξ) = g(x, z, p) • a(κ(x, p), M(x, z, p) ξ)` are integrable, and their integral is
`Op(b) u (x)` for a classical symbol `b` of order `m`, whose principal symbol is the average of the
leading terms of the `c_{ι y}` on the diagonal, which are integrable as well. -/
private theorem ClassicalSymbol.exists_integral_quantizeAmplitudeValue_compAmplitudeFamily
    (a : ClassicalSymbol n V W m) {κ : CoordinateSpace n × P → CoordinateSpace n}
    {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    {g : (CoordinateSpace n × CoordinateSpace n) × P → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hM : ContDiff ℝ ∞ M) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgM : ∀ w ∈ tsupport g, IsUnit (M w)) (ν : Measure Y) [IsFiniteMeasure ν] {ι : Y → P}
    (hι : Continuous ι) :
    ∃ b : ClassicalSymbol n V W m,
      (∀ x ξ, Integrable (fun y ↦
          ((a.compAmplitudeFamily hκ hM hg hgc hgM (ι y)).term 0).coefficient ((x, x), ξ)) ν ∧
        b.principal.coefficient (x, ξ) =
          ∫ y, ((a.compAmplitudeFamily hκ hM hg hgc hgM (ι y)).term 0).coefficient ((x, x), ξ)
            ∂ν) ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n),
        Integrable (fun y ↦ quantizeAmplitudeValue
          (a.compAmplitudeFamily hκ hM hg hgc hgM (ι y)).toAmplitude.coefficient u x) ν ∧
        ∫ y, quantizeAmplitudeValue
            (a.compAmplitudeFamily hκ hM hg hgc hgM (ι y)).toAmplitude.coefficient u x ∂ν =
          quantizeSchwartzValue b.toSymbol.coefficient u x := by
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
    fun x ξ ↦ ⟨?_, ClassicalAmplitude.coefficient_principal_leftSymbol_integral ν c hjets htjets
      hbound _ x ξ⟩, fun u x ↦ ⟨ClassicalAmplitude.integrable_quantizeAmplitudeValue ν c hjets
      hbound hsupp u x, ?_⟩⟩
  · -- Away from the zero frequency the leading term is continuous in the parameter.
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    have he : Continuous fun y ↦ (iteratedFDeriv ℝ 0 ((c y).term 0).coefficient ((x, x), ξ))
        (0 : Fin 0 → (CoordinateSpace n × CoordinateSpace n) × CoordinateSpace n) :=
      ((htjets 0 0).comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨mem_univ _, hξ⟩).eval continuous_const
    simp only [iteratedFDeriv_zero_apply] at he
    exact he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (ClassicalAmplitude.quantizeSchwartzValue_leftSymbol_integral ν c hjets htjets hbound
      hsupp u x).symm

omit [FiniteDimensional ℝ P] in
/-- The sum over finitely many entries `(l, k)` of
`TauCeti.ClassicalSymbol.exists_integral_quantizeAmplitudeValue_compAmplitudeFamily`, for the
symbols `a_{lk}` and weights `g_{lk}`. -/
private theorem ClassicalSymbol.exists_integral_sum_sum_quantizeAmplitudeValue {d e : ℕ}
    (a : Fin d → Fin e → ClassicalSymbol n V W m) {κ : CoordinateSpace n × P → CoordinateSpace n}
    {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    {g : Fin d → Fin e → (CoordinateSpace n × CoordinateSpace n) × P → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hM : ContDiff ℝ ∞ M) (hg : ∀ l k, ContDiff ℝ ∞ (g l k))
    (hgc : ∀ l k, HasCompactSupport (g l k)) (hgM : ∀ l k, ∀ w ∈ tsupport (g l k), IsUnit (M w))
    (ν : Measure Y) [IsFiniteMeasure ν] {ι : Y → P} (hι : Continuous ι) :
    ∃ b : ClassicalSymbol n V W m,
      (∀ x ξ, b.principal.coefficient (x, ξ) = ∫ y, ∑ l, ∑ k, (((a l k).compAmplitudeFamily hκ hM
        (hg l k) (hgc l k) (hgM l k) (ι y)).term 0).coefficient ((x, x), ξ) ∂ν) ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n),
        Integrable (fun y ↦ ∑ l, ∑ k, quantizeAmplitudeValue ((a l k).compAmplitudeFamily hκ hM
          (hg l k) (hgc l k) (hgM l k) (ι y)).toAmplitude.coefficient u x) ν ∧
        ∫ y, ∑ l, ∑ k, quantizeAmplitudeValue ((a l k).compAmplitudeFamily hκ hM (hg l k)
            (hgc l k) (hgM l k) (ι y)).toAmplitude.coefficient u x ∂ν =
          quantizeSchwartzValue b.toSymbol.coefficient u x := by
  choose b hb hav using fun l k ↦
    (a l k).exists_integral_quantizeAmplitudeValue_compAmplitudeFamily hκ hM (hg l k) (hgc l k)
      (hgM l k) ν hι
  refine ⟨∑ l, ∑ k, b l k, fun x ξ ↦ ?_, fun u x ↦
    ⟨integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦ (hav l k u x).1, ?_⟩⟩
  · rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦ (hb l k x ξ).1]
    simp only [ClassicalSymbol.principal_sum, HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ (hb l k x ξ).1]
    exact Finset.sum_congr rfl fun k _ ↦ (hb l k x ξ).2
  rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦ (hav l k u x).1,
    ClassicalSymbol.toSymbol_sum, Symbol.quantizeSchwartzValue_sum_left]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (hav l k u x).1, ClassicalSymbol.toSymbol_sum,
    Symbol.quantizeSchwartzValue_sum_left]
  exact Finset.sum_congr rfl fun k _ ↦ (hav l k u x).2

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
  obtain ⟨b, hb, hav⟩ :=
    a.exists_integral_quantizeAmplitudeValue_compAmplitudeFamily hκ hM hg hgc hgM ν hι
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
  exact hav u x

/-! ### Transported operators composed with fibre maps -/

section FibreMaps

/-- The weight `α(x, p) θ(z) β(z, p) g(x, z, p)` of an entry of a transported operator composed
with fibre maps. -/
private def entryWeight (α : CoordinateSpace n × P → ℝ) (θ : CoordinateSpace n → ℝ)
    (β : CoordinateSpace n × P → ℝ) (g : (CoordinateSpace n × CoordinateSpace n) × P → ℝ) :
    (CoordinateSpace n × CoordinateSpace n) × P → ℝ :=
  (fun w ↦ α (w.1.1, w.2) * θ w.1.2 * β (w.1.2, w.2)) * g

variable {θ : CoordinateSpace n → ℝ} {g : (CoordinateSpace n × CoordinateSpace n) × P → ℝ}

omit [FiniteDimensional ℝ P] in
private theorem contDiff_entryWeight {α β : CoordinateSpace n × P → ℝ} (hα : ContDiff ℝ ∞ α)
    (hθ : ContDiff ℝ ∞ θ) (hβ : ContDiff ℝ ∞ β) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (entryWeight α θ β g) :=
  (((hα.comp (by fun_prop)).mul (hθ.comp (by fun_prop))).mul (hβ.comp (by fun_prop))).mul hg

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem hasCompactSupport_entryWeight {α β : CoordinateSpace n × P → ℝ}
    (hgc : HasCompactSupport g) : HasCompactSupport (entryWeight α θ β g) :=
  hgc.mul_left

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
private theorem isUnit_of_mem_tsupport_entryWeight {α β : CoordinateSpace n × P → ℝ}
    {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
    (hgM : ∀ w ∈ tsupport g, IsUnit (M w)) :
    ∀ w ∈ tsupport (entryWeight α θ β g), IsUnit (M w) :=
  fun w hw ↦ hgM w (tsupport_mul_subset_right hw)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {κ : CoordinateSpace n × P → CoordinateSpace n}
  {M : (CoordinateSpace n × CoordinateSpace n) × P → CoordinateSpace n →L[ℝ] CoordinateSpace n}
  (hκ : ContDiff ℝ ∞ κ) (hM : ContDiff ℝ ∞ M) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
  (hgM : ∀ w ∈ tsupport g, IsUnit (M w))

omit [FiniteDimensional ℝ P] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- **Splitting a transported operator composed with fibre maps into entries.** Let Kuranishi's
trick `Op(a') v (κ_p x) = Op(c'_p) u (x)`, for `v ∘ κ_p = ψ u`, hold at the parameter `p` for the
amplitudes `c'_p = g • a'(κ_p, M ·)` of the symbols `a' = E ∘ a` vanishing outside `K`. Write the
fibre maps as `A = ∑ α_l E_l` and `B = ∑ β_k F_k`, and let `θ = 1` on the support of `ψ`. Then, for
`v ∘ κ_p = ψ B u`, `A(x) Op(a) v (κ_p x)` is the sum over `l` and `k` of the quantizations of the
amplitudes of the symbols `E_l ∘ a ∘ F_k` with the weights `α_l(x, p) θ(z) β_k(z, p) g(x, z, p)`. -/
private theorem sum_smul_apply_quantizeSchwartzValue_eq_sum_sum {d e : ℕ}
    {E : Fin d → W →L[ℂ] W} {F : Fin e → V →L[ℂ] V} {α : Fin d → CoordinateSpace n × P → ℝ}
    {β : Fin e → CoordinateSpace n × P → ℝ} (hα : ∀ l, ContDiff ℝ ∞ (α l))
    (hβ : ∀ k, ContDiff ℝ ∞ (β k)) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    {ψ : CoordinateSpace n → ℝ} (hθψ : ∀ z, ψ z ≠ 0 → θ z = 1) (a : ClassicalSymbol n V W m)
    {K : Set (CoordinateSpace n)} (haK : ∀ z ∉ K, ∀ η, a.toSymbol.coefficient (z, η) = 0)
    {p : P} {x : CoordinateSpace n}
    (hop : ∀ a' : Symbol n V W m, (∀ z ∉ K, ∀ η, a'.coefficient (z, η) = 0) →
      ∀ u' v' : 𝓢(CoordinateSpace n, V), (∀ z, v' (κ (z, p)) = ψ z • u' z) →
        quantizeSchwartzValue a'.coefficient v' (κ (x, p)) =
          quantizeSchwartzValue ((a'.compAmplitudeFamily hκ hM hg hgc hgM p).leftSymbol
            (a'.hasProperInputSupport_compAmplitudeFamily hκ hM hg hgc hgM p)).coefficient u' x)
    (u v : 𝓢(CoordinateSpace n, V))
    (huv : ∀ z, v (κ (z, p)) = ψ z • (∑ k, β k (z, p) • F k) (u z)) :
    (∑ l, α l (x, p) • E l) (quantizeSchwartzValue a.toSymbol.coefficient v (κ (x, p))) =
      ∑ l, ∑ k, quantizeAmplitudeValue ((a.map (Symbol.compCompMap (E l) (F k))).compAmplitudeFamily
        hκ hM (contDiff_entryWeight (hα l) hθ (hβ k) hg) (hasCompactSupport_entryWeight hgc)
        (isUnit_of_mem_tsupport_entryWeight hgM) p).toAmplitude.coefficient u x := by
  -- The inputs `θ β_k(·, p) F_k u` of the entries, whose sum is `B u` near the support of `ψ`.
  have htg (k) : (fun z ↦ θ z * β k (z, p)).HasTemperateGrowth :=
    HasCompactSupport.hasTemperateGrowth hθc.mul_right (hθ.mul ((hβ k).comp (by fun_prop)))
  set w : Fin e → 𝓢(CoordinateSpace n, V) := fun k ↦
    SchwartzMap.smulLeftCLM V (fun z ↦ θ z * β k (z, p)) (u.postcompCLM (F k)) with hw_def
  have hw (k z) : w k z = (θ z * β k (z, p)) • F k (u z) := by simp [hw_def, htg k]
  have hvw (z) : v (κ (z, p)) = ψ z • (∑ k, w k) z := by
    rw [huv]
    by_cases hz : ψ z = 0
    · simp [hz]
    simp [hw, hθψ z hz]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  -- Move `E_l` into the symbol, and apply Kuranishi's trick to `E_l ∘ a`.
  have hL : E l (quantizeSchwartzValue a.toSymbol.coefficient v (κ (x, p))) =
      quantizeSchwartzValue (a.toSymbol.map (Symbol.compCompMap (E l) (.id ℂ V))).coefficient v
        (κ (x, p)) := by
    rw [Symbol.coefficient_map_eq_comp_comp (E l) (.id ℂ V) (Symbol.compCompMap_apply _ _),
      Symbol.quantizeSchwartzValue_comp_comp, SchwartzMap.postcompCLM_id]
  rw [smul_apply, hL,
    hop _ (fun z hz η ↦ Symbol.coefficient_map_eq_zero_of_coefficient_eq_zero _ (haK z hz η)) _ v
      hvw, Symbol.quantizeSchwartzValue_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Amplitude.quantizeSchwartzValue_leftSymbol, ← Complex.coe_smul]
  refine (quantizeAmplitudeValue_eq_smul_of_forall (α l (x, p)) fun z ξ ↦ ?_).symm
  rw [ClassicalSymbol.toAmplitude_compAmplitudeFamily, Symbol.coefficient_compAmplitudeFamily,
    Symbol.coefficient_compAmplitudeFamily, hw]
  simp [entryWeight, Symbol.compCompMap_apply, Complex.coe_smul, smul_smul, mul_comm, mul_assoc,
    mul_left_comm]

end FibreMaps

/-- **Averages of transported classical operators with fibre maps are classical.** Let `κ_p`, `ι`,
`ν`, `a`, `K` and `ψ` be as in
`TauCeti.ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq`, with finite-dimensional
`V` and `W`, and let `A(x, p) : W → W` and `B(z, p) : V → V` be linear maps of the fibres, smooth
in `(x, p)` and in `(z, p)`. Then there is a classical symbol `b` of order `m` such that, whenever
`v_y (κ_{ι y} z) = ψ(z) B(z, ι y) u(z)` for every `y` and `z`, the function
`y ↦ A(x, ι y) (Op(a) v_y (κ_{ι y} x))` is integrable and

`∫ A(x, ι y) (Op(a) v_y (κ_{ι y} x)) dν(y) = Op(b) u (x)`,

and the principal symbol of `b` is the average of the pullbacks of that of `a`, composed with the
fibre maps: `σ(b)(x, ξ) = ψ(x) ∫ A(x, ι y) σ(a)(κ_{ι y} x, (Dκ_{ι y}(x)*)⁻¹ ξ) B(x, ι y) dν(y)`.

This is the form in which the average over a compact group of an operator between vector bundles
is read in charts and trivializations: `A` and `B` are the actions of the group on the fibres, read
in the trivializations. -/
theorem ClassicalSymbol.exists_integral_apply_quantizeSchwartzValue_comp_eq
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (a : ClassicalSymbol n V W m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (haK : ∀ z ∉ K, ∀ η, a.toSymbol.coefficient (z, η) = 0) (ν : Measure Y) [IsFiniteMeasure ν]
    (κ : P → CoordinateSpace n ≃ₜ CoordinateSpace n)
    (hκ : ContDiff ℝ ∞ fun q : CoordinateSpace n × P ↦ κ q.2 q.1)
    (hκs : Continuous fun q : CoordinateSpace n × P ↦ (κ q.2).symm q.1) {ι : Y → P}
    (hι : Continuous ι) {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hκ' : ∀ y, ∀ z ∈ tsupport ψ, IsUnit (fderiv ℝ (κ (ι y)) z))
    (hΦ : ∀ y x, κ (ι y) x ∈ K → ∀ z ∈ tsupport ψ, IsUnit (hadamardFactor (κ (ι y)) z x))
    {A : CoordinateSpace n × P → W →L[ℂ] W} (hA : ContDiff ℝ ∞ A)
    {B : CoordinateSpace n × P → V →L[ℂ] V} (hB : ContDiff ℝ ∞ B) :
    ∃ b : ClassicalSymbol n V W m, (∀ x ξ, b.principal.coefficient (x, ξ) =
        ψ x • ∫ y, A (x, ι y) ∘L a.principal.coefficient (κ (ι y) x,
          ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ (ι y)) x)) ξ) ∘L B (x, ι y) ∂ν) ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (v : Y → 𝓢(CoordinateSpace n, V)),
        (∀ y z, v y (κ (ι y) z) = ψ z • B (z, ι y) (u z)) → ∀ x,
          Integrable (fun y ↦ A (x, ι y)
            (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (ι y) x))) ν ∧
          ∫ y, A (x, ι y) (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (ι y) x)) ∂ν =
            quantizeSchwartzValue b.toSymbol.coefficient u x := by
  obtain ⟨M, g, hM, hg, hgc, hgM, hg₁, hM₁, -, hop⟩ :=
    exists_forall_quantizeSchwartzValue_comp_eq_compAmplitudeFamily (V := V) (W := W) hK
      (isCompact_range hι) κ hκ hκs hψ hψc (fun _ ⟨y, hy⟩ ↦ hy ▸ hκ' y) (fun _ ⟨y, hy⟩ ↦ hy ▸ hΦ y)
  -- A cutoff `θ` equal to `1` near the support of `ψ`, and the fibre maps `A = ∑ α_l E_l` and
  -- `B = ∑ β_k F_k` in bases of the spaces of operators.
  obtain ⟨θ, hθ, -, hθ1, hθc, -⟩ :=
    hψc.isCompact.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  have hθψ (z : CoordinateSpace n) (hz : ψ z ≠ 0) : θ z = 1 :=
    (hθ1 z (subset_tsupport _ hz)).self_of_nhds
  have : Module.Finite ℝ (W →L[ℂ] W) := .trans ℂ (W →L[ℂ] W)
  have : Module.Finite ℝ (V →L[ℂ] V) := .trans ℂ (V →L[ℂ] V)
  obtain ⟨d, E, α, hα, hαA⟩ := hA.exists_sum_smul_eq
  obtain ⟨e, F, β, hβ, hβB⟩ := hB.exists_sum_smul_eq
  -- Each entry `E_l ∘ a ∘ F_k` averages to an operator `Op(b_{lk})`.
  obtain ⟨b, hb, hav⟩ := ClassicalSymbol.exists_integral_sum_sum_quantizeAmplitudeValue
    (fun l k ↦ a.map (Symbol.compCompMap (E l) (F k))) hκ hM
    (fun l k ↦ contDiff_entryWeight (hα l) hθ (hβ k) hg)
    (fun _ _ ↦ hasCompactSupport_entryWeight hgc) (fun _ _ ↦ isUnit_of_mem_tsupport_entryWeight hgM)
    ν hι
  refine ⟨b, fun x ξ ↦ ?_, fun u v huv x ↦ ?_⟩
  · -- On the diagonal the leading terms of the entries add up to `ψ(x) A ∘ σ(a) ∘ B`.
    have hdiag (y : Y) := a.coefficient_term_zero_compAmplitudeFamily_self haK hκ hM hg hgc hgM
      (hg₁ _ ⟨y, rfl⟩) (hM₁ _ ⟨y, rfl⟩) x ξ
    simp only [ClassicalSymbol.coefficient_term_compAmplitudeFamily,
      ClassicalSymbol.coefficient_principal] at hdiag
    have hθx : θ x * ψ x = ψ x := by
      rcases eq_or_ne (ψ x) 0 with h | h <;> simp [h, hθψ]
    rw [hb, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    calc _ = ∑ l, ∑ k, (α l (x, ι y) * θ x * β k (x, ι y)) • Symbol.compCompMap (E l) (F k)
          (ψ x • a.principal.coefficient (κ (ι y) x,
            ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ (ι y)) x)) ξ)) :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          simp [ClassicalSymbol.term_map, entryWeight, mul_smul, ← hdiag]
      _ = _ := by
        simp only [← hαA, ← hβB, Symbol.compCompMap_apply, ContinuousLinearMap.finsetSum_comp,
          ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm.trans <| Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl
          fun l _ ↦ congrArg (· • _) (by linear_combination α l (x, ι y) * β k (x, ι y) * hθx)
  rw [show (fun y ↦ A (x, ι y) (quantizeSchwartzValue a.toSymbol.coefficient (v y)
      (κ (ι y) x))) = fun y ↦ ∑ l, ∑ k, quantizeAmplitudeValue ((a.map (Symbol.compCompMap (E l)
        (F k))).compAmplitudeFamily hκ hM (contDiff_entryWeight (hα l) hθ (hβ k) hg)
        (hasCompactSupport_entryWeight hgc) (isUnit_of_mem_tsupport_entryWeight hgM)
        (ι y)).toAmplitude.coefficient u x from funext fun y ↦ by
    rw [← hαA]
    exact sum_smul_apply_quantizeSchwartzValue_eq_sum_sum hκ hM hg hgc hgM hα hβ hθ hθc hθψ a
      haK (fun a' ha' u' v' h ↦ hop a' ha' (ι y) ⟨y, rfl⟩ u' v' h x) u (v y)
      fun z ↦ by rw [hβB]; exact huv y z]
  exact hav u x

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

omit [CompleteSpace V] [CompleteSpace W] [OpensMeasurableSpace Y] in
/-- **Localization of averages over families of local changes of coordinates.** Let `κ`, `U`, `x₀`
and `p₀` be as in
`TauCeti.ClassicalSymbol.exists_isOpen_forall_integral_smul_quantizeSchwartzValue_comp_eq`. There
are open neighbourhoods `N` of `x₀` and `O` of `p₀`, with `N × O ⊆ U`, such that for parameters in
`O` and cutoffs `φ`, `ψ` supported in `N`, the local changes of coordinates composed with fibre maps
`A` and `B` average as their global counterparts do. More precisely, the conclusion holds whenever
the averaging statement holds along every family of global diffeomorphisms, for fibre maps `A'`
and `B'` agreeing with `A` where `φ ≠ 0` and with `B` where `ψ ≠ 0`. Near `(x₀, p₀)`, `κ` agrees
with such a family, and only the positions `κ (x, ι y)` with `φ x ≠ 0` matter, so the symbol may be
cut off in space. -/
private theorem ClassicalSymbol.exists_isOpen_forall_integral_smul_apply_of_forall
    {κ : CoordinateSpace n × P → CoordinateSpace n} {U : Set (CoordinateSpace n × P)}
    (hκ : ContDiffOn ℝ ∞ κ U) (hU : IsOpen U) {x₀ : CoordinateSpace n} {p₀ : P}
    (h₀ : (x₀, p₀) ∈ U) (hκ₀ : IsUnit (fderiv ℝ (fun x ↦ κ (x, p₀)) x₀)) :
    ∃ N : Set (CoordinateSpace n), IsOpen N ∧ x₀ ∈ N ∧ ∃ O : Set P, IsOpen O ∧ p₀ ∈ O ∧
      N ×ˢ O ⊆ U ∧ ∀ (a : ClassicalSymbol n V W m) (ν : Measure Y) {ι : Y → P},
        Continuous ι → (∀ y, ι y ∈ O) → ∀ {φ ψ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ φ →
        HasCompactSupport φ → tsupport φ ⊆ N → tsupport ψ ⊆ N →
        ∀ {A A' : CoordinateSpace n × P → W →L[ℂ] W}
          {B B' : CoordinateSpace n × P → V →L[ℂ] V},
        (∀ y x, φ x ≠ 0 → A' (x, ι y) = A (x, ι y)) →
        (∀ y z, ψ z ≠ 0 → B' (z, ι y) = B (z, ι y)) →
        (∀ (a' : ClassicalSymbol n V W m) {K : Set (CoordinateSpace n)}, IsCompact K →
          (∀ z ∉ K, ∀ η, a'.toSymbol.coefficient (z, η) = 0) →
          ∀ g : P → CoordinateSpace n ≃ₜ CoordinateSpace n,
          ContDiff ℝ ∞ (fun q : CoordinateSpace n × P ↦ g q.2 q.1) →
          Continuous (fun q : CoordinateSpace n × P ↦ (g q.2).symm q.1) →
          (∀ y, ∀ z ∈ tsupport ψ, IsUnit (fderiv ℝ (g (ι y)) z)) →
          (∀ y x, g (ι y) x ∈ K → ∀ z ∈ tsupport ψ, IsUnit (hadamardFactor (g (ι y)) z x)) →
          ∃ b : ClassicalSymbol n V W m, (∀ x ξ, b.principal.coefficient (x, ξ) =
            ψ x • ∫ y, A' (x, ι y) ∘L a'.principal.coefficient (g (ι y) x,
              ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (g (ι y)) x)) ξ) ∘L
                B' (x, ι y) ∂ν) ∧
          ∀ (u : 𝓢(CoordinateSpace n, V)) (v : Y → 𝓢(CoordinateSpace n, V)),
            (∀ y z, v y (g (ι y) z) = ψ z • B' (z, ι y) (u z)) → ∀ x,
              Integrable (fun y ↦ A' (x, ι y)
                (quantizeSchwartzValue a'.toSymbol.coefficient (v y) (g (ι y) x))) ν ∧
              ∫ y, A' (x, ι y)
                  (quantizeSchwartzValue a'.toSymbol.coefficient (v y) (g (ι y) x)) ∂ν =
                quantizeSchwartzValue b.toSymbol.coefficient u x) →
        ∃ b : ClassicalSymbol n V W m, (∀ x ξ, b.principal.coefficient (x, ξ) =
            (φ x * ψ x) • ∫ y, A (x, ι y) ∘L a.principal.coefficient (κ (x, ι y),
              ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (fun x' ↦ κ (x', ι y)) x)) ξ) ∘L
                B (x, ι y) ∂ν) ∧
          ∀ (u : 𝓢(CoordinateSpace n, V)) (v : Y → 𝓢(CoordinateSpace n, V)),
            (∀ y, ∀ z ∈ N, v y (κ (z, ι y)) = ψ z • B (z, ι y) (u z)) →
            (∀ y, ∀ w ∉ (fun z ↦ κ (z, ι y)) '' tsupport ψ, v y w = 0) → ∀ x,
              Integrable (fun y ↦ φ x • A (x, ι y)
                (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (x, ι y)))) ν ∧
              ∫ y, φ x • A (x, ι y)
                  (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (x, ι y))) ∂ν =
                quantizeSchwartzValue b.toSymbol.coefficient u x := by
  -- Near `(x₀, p₀)`, inside `U`, `κ` agrees with a family `g` of global diffeomorphisms.
  obtain ⟨N₁, O₁, hN₁, hx₁, hO₁, hp₁, hNO₁⟩ := mem_nhds_prod_iff'.1 (hU.mem_nhds h₀)
  obtain ⟨N₂, hN₂, hx₂, O₂, hO₂, hp₂, g, hgc, hgs, hgu, hgΦ, hgN₂⟩ :=
    hκ.exists_isOpen_eqOn_homeomorph_family_isUnit_hadamardFactor hU le_top h₀ hκ₀
  have hgN (p) (hp : p ∈ O₁ ∩ O₂) (x) (hx : x ∈ N₁ ∩ N₂) : g p x = κ (x, p) := hgN₂ p hp.2 x hx.2
  have hgNd {p : P} (hp : p ∈ O₁ ∩ O₂) {x : CoordinateSpace n} (hx : x ∈ N₁ ∩ N₂) :
      fderiv ℝ (g p) x = fderiv ℝ (fun x' ↦ κ (x', p)) x :=
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem ((hN₁.inter hN₂).mem_nhds hx) fun _ h ↦ hgN p hp _ h)
  refine ⟨N₁ ∩ N₂, hN₁.inter hN₂, ⟨hx₁, hx₂⟩, O₁ ∩ O₂, hO₁.inter hO₂, ⟨hp₁, hp₂⟩,
    fun q hq ↦ hNO₁ ⟨hq.1.1, hq.2.1⟩,
    fun a ν ι hι hιO φ ψ hφ hφc hφN hψN A A' B B' hA hB hglob ↦ ?_⟩
  -- Only the positions `κ_{ι y} x` with `x` in the support of `φ` matter, so the symbol may be cut
  -- off in space by `θ`, and the theorem for the global diffeomorphisms `g p` applies.
  have hK : IsCompact ((fun q : CoordinateSpace n × Y ↦ g (ι q.2) q.1) '' (tsupport φ ×ˢ univ)) :=
    (hφc.isCompact.prod isCompact_univ).image
      (hgc.continuous.comp (continuous_fst.prodMk (hι.comp continuous_snd)))
  obtain ⟨θ, hθ, -, hθ1, hθc, -⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  have hθφ (y : Y) {x : CoordinateSpace n} (hx : φ x ≠ 0) : θ (g (ι y) x) = 1 :=
    (hθ1 _ ⟨(x, y), ⟨subset_tsupport _ hx, mem_univ y⟩, rfl⟩).self_of_nhds
  have hθ' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ θ) := Complex.ofRealCLM.contDiff.comp hθ
  have hφ' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := Complex.ofRealCLM.contDiff.comp hφ
  obtain ⟨b, hb, hop⟩ := hglob (a.smulLeft hθ') hθc.isCompact
    (fun z hz η ↦ by simp [image_eq_zero_of_notMem_tsupport hz]) g hgc hgs
    (fun y z _ ↦ hgu (ι y) z) fun y x _ z _ ↦ hgΦ (ι y) x z
  refine ⟨b.smulLeft hφ', fun x ξ ↦ ?_, fun u v hv hv0 x ↦ ?_⟩
  · rw [coefficient_principal_smulLeft, hb]
    by_cases hx : φ x * ψ x = 0
    · rcases mul_eq_zero.1 hx with h | h <;> simp [h]
    obtain ⟨hφx, hψx⟩ := mul_ne_zero_iff.1 hx
    have hxN : x ∈ N₁ ∩ N₂ := hψN (subset_tsupport _ hψx)
    simp only [coefficient_principal_smulLeft, Function.comp_apply, hθφ _ hφx, hA _ _ hφx,
      hB _ _ hψx]
    simp [hgN _ (hιO _) _ hxN, hgNd (hιO _) hxN, smul_smul, Complex.coe_smul]
  have hv' (y z) (hz : z ∈ N₁ ∩ N₂) : v y (κ (z, ι y)) = ψ z • B' (z, ι y) (u z) := by
    rcases eq_or_ne (ψ z) 0 with h | h <;> simp [hv y z hz, h, hB]
  obtain ⟨hi, he⟩ := hop u v (fun y ↦ apply_homeomorph_eq_smul (u := fun z ↦ B' (z, ι y) (u z))
    (hgN _ (hιO y)) hψN (hv' y) (hv0 y)) x
  have heq : (fun y ↦ φ x • A (x, ι y)
      (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (x, ι y)))) = fun y ↦ (φ x : ℂ) •
        A' (x, ι y) (quantizeSchwartzValue (a.smulLeft hθ').toSymbol.coefficient (v y)
          (g (ι y) x)) := funext fun y ↦ by
    by_cases hx : φ x = 0
    · simp [hx]
    rw [toSymbol_smulLeft, Symbol.quantizeSchwartzValue_smulLeft, Function.comp_apply, hθφ y hx,
      hgN _ (hιO y) _ (hφN (subset_tsupport _ hx)), hA y x hx]
    simp [Complex.coe_smul]
  rw [heq, toSymbol_smulLeft hφ' b, Symbol.quantizeSchwartzValue_smulLeft, ← he, integral_smul]
  exact ⟨hi.smul _, by rw [Function.comp_apply, Complex.ofRealCLM_apply]⟩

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
  -- The case of the identity fibre maps.
  obtain ⟨N, hN, hx₀, O, hO, hp₀, -, hloc⟩ :=
    exists_isOpen_forall_integral_smul_apply_of_forall (V := V) (W := W) (m := m) (Y := Y) hκ hU
      h₀ hκ₀
  refine ⟨N, hN, hx₀, O, hO, hp₀, fun a ν _ ι hι hιO φ ψ hφ hφc hφN hψ hψc hψN ↦ ?_⟩
  simpa using hloc a ν hι hιO hφ hφc hφN hψN (A := fun _ ↦ .id ℂ W) (A' := fun _ ↦ .id ℂ W)
    (B := fun _ ↦ .id ℂ V) (B' := fun _ ↦ .id ℂ V) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    fun a' K hK haK g hg hgs hgu hgΦ ↦ by
      simpa using a'.exists_integral_quantizeSchwartzValue_comp_eq hK haK ν g hg hgs hι hψ hψc hgu
        hgΦ

/-- **Averages over families of local changes of coordinates, with fibre maps.** Let `κ`, `U`,
`x₀` and `p₀` be as in
`TauCeti.ClassicalSymbol.exists_isOpen_forall_integral_smul_quantizeSchwartzValue_comp_eq`, and let
`V` and `W` be finite-dimensional. Then there are open neighbourhoods `N` of `x₀` and `O` of `p₀`
such that the local changes of coordinates `κ_p = κ (·, p)`, `p ∈ O`, composed with linear maps
`A(x, p) : W → W` and `B(z, p) : V → V` of the fibres, average as in
`TauCeti.ClassicalSymbol.exists_integral_apply_quantizeSchwartzValue_comp_eq`, for cutoffs
supported in `N`: for every classical symbol `a` of order `m`, every compact space `Y` with a finite
measure `ν`, every continuous `ι : Y → P` with values in `O`, all smooth cutoffs `φ`, `ψ` with
compact supports in `N`, and all `A` and `B` smooth on `U`, there is a classical symbol `b` of order
`m` with principal symbol

`σ(b)(x, ξ) = φ(x) ψ(x) ∫ A(x, ι y) σ(a)(κ_{ι y} x, (Dκ_{ι y}(x)*)⁻¹ ξ) B(x, ι y) dν(y)`

such that, whenever `v_y ∘ κ_{ι y} = ψ • B(·, ι y) u` on `N` and `v_y` vanishes off
`κ_{ι y}(supp ψ)` for every `y`, the function `y ↦ φ(x) A(x, ι y) (Op(a) v_y (κ_{ι y} x))` is
integrable with integral `Op(b) u (x)`. For a smooth action of a Lie group on a vector bundle,
`κ (x, p)` is the chart transition map of the group element `g` with chart coordinates `p`, and `A`
and `B` are the actions of `g` and of its inverse on the fibres, read in trivializations. -/
theorem ClassicalSymbol.exists_isOpen_forall_integral_smul_apply_quantizeSchwartzValue_comp_eq
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {κ : CoordinateSpace n × P → CoordinateSpace n} {U : Set (CoordinateSpace n × P)}
    (hκ : ContDiffOn ℝ ∞ κ U) (hU : IsOpen U) {x₀ : CoordinateSpace n} {p₀ : P}
    (h₀ : (x₀, p₀) ∈ U) (hκ₀ : IsUnit (fderiv ℝ (fun x ↦ κ (x, p₀)) x₀)) :
    ∃ N : Set (CoordinateSpace n), IsOpen N ∧ x₀ ∈ N ∧ ∃ O : Set P, IsOpen O ∧ p₀ ∈ O ∧
      ∀ (a : ClassicalSymbol n V W m) (ν : Measure Y) [IsFiniteMeasure ν] {ι : Y → P},
        Continuous ι → (∀ y, ι y ∈ O) → ∀ {φ ψ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ φ →
        HasCompactSupport φ → tsupport φ ⊆ N → ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ N → ∀ {A : CoordinateSpace n × P → W →L[ℂ] W}, ContDiffOn ℝ ∞ A U →
        ∀ {B : CoordinateSpace n × P → V →L[ℂ] V}, ContDiffOn ℝ ∞ B U →
        ∃ b : ClassicalSymbol n V W m, (∀ x ξ, b.principal.coefficient (x, ξ) =
            (φ x * ψ x) • ∫ y, A (x, ι y) ∘L a.principal.coefficient (κ (x, ι y),
              ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (fun x' ↦ κ (x', ι y)) x)) ξ) ∘L
                B (x, ι y) ∂ν) ∧
          ∀ (u : 𝓢(CoordinateSpace n, V)) (v : Y → 𝓢(CoordinateSpace n, V)),
            (∀ y, ∀ z ∈ N, v y (κ (z, ι y)) = ψ z • B (z, ι y) (u z)) →
            (∀ y, ∀ w ∉ (fun z ↦ κ (z, ι y)) '' tsupport ψ, v y w = 0) → ∀ x,
              Integrable (fun y ↦ φ x • A (x, ι y)
                (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (x, ι y)))) ν ∧
              ∫ y, φ x • A (x, ι y)
                  (quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (x, ι y))) ∂ν =
                quantizeSchwartzValue b.toSymbol.coefficient u x := by
  obtain ⟨N, hN, hx₀, O, hO, hp₀, hNO, hloc⟩ :=
    exists_isOpen_forall_integral_smul_apply_of_forall (V := V) (W := W) (m := m) (Y := Y) hκ hU
      h₀ hκ₀
  refine ⟨N, hN, hx₀, O, hO, hp₀, fun a ν _ ι hι hιO φ ψ hφ hφc hφN hψ hψc hψN A hA B hB ↦ ?_⟩
  -- `A` and `B` are only read at `(x, ι y)` with `x` in the supports of `φ` and `ψ`, a compact
  -- subset of `U`; cut off near it, they become smooth on the whole space.
  have hsU : (tsupport φ ∪ tsupport ψ) ×ˢ range ι ⊆ U := by
    rintro ⟨x, p⟩ ⟨hx, y, rfl⟩
    exact hNO ⟨union_subset hφN hψN hx, hιO y⟩
  obtain ⟨χ, hχ, -, hχ1, -, hχU⟩ := ((hφc.isCompact.union hψc.isCompact).prod
    (isCompact_range hι)).exists_contDiff_cutoff_eventuallyEq_one hU hsU
  have hχ1' (y : Y) {x : CoordinateSpace n} (hx : x ∈ tsupport φ ∪ tsupport ψ) :
      χ (x, ι y) = 1 :=
    (hχ1 _ ⟨hx, mem_range_self y⟩).self_of_nhds
  obtain ⟨A', hA', hAA⟩ : ∃ A' : CoordinateSpace n × P → W →L[ℂ] W, ContDiff ℝ ∞ A' ∧
      ∀ y x, φ x ≠ 0 → A' (x, ι y) = A (x, ι y) :=
    ⟨_, hA.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU, fun y x hx ↦ by
      simp only [hχ1' y (.inl (subset_tsupport _ hx)), one_smul]⟩
  obtain ⟨B', hB', hBB⟩ : ∃ B' : CoordinateSpace n × P → V →L[ℂ] V, ContDiff ℝ ∞ B' ∧
      ∀ y z, ψ z ≠ 0 → B' (z, ι y) = B (z, ι y) :=
    ⟨_, hB.contDiff_smul_of_tsupport_subset hU hχ.contDiffOn hχU, fun y z hz ↦ by
      simp only [hχ1' y (.inr (subset_tsupport _ hz)), one_smul]⟩
  exact hloc a ν hι hιO hφ hφc hφN hψN hAA hBB fun a' K hK haK g hg hgs hgu hgΦ ↦
    a'.exists_integral_apply_quantizeSchwartzValue_comp_eq hK haK ν g hg hgs hι hψ hψc hgu hgΦ hA'
      hB'

omit [CompleteSpace V] [CompleteSpace W] in
/-- For maps `κ g` of `ℝⁿ` whose value and derivative at a point `z` depend continuously on `g`,
with the derivative at `z` invertible, the principal symbol of a classical symbol `a`,
transported to `κ g z` and the frequency `(Dκ_g(z)*)⁻¹ η`, depends continuously on `g`. -/
theorem ClassicalSymbol.continuous_coefficient_principal_adjoint_ringInverse_fderiv {X : Type*}
    [TopologicalSpace X] (a : ClassicalSymbol n V W m)
    {κ : X → CoordinateSpace n → CoordinateSpace n} {z η : CoordinateSpace n}
    (hκc : Continuous fun g ↦ κ g z) (hκd : Continuous fun g ↦ fderiv ℝ (κ g) z)
    (hκu : ∀ g, IsUnit (fderiv ℝ (κ g) z)) :
    Continuous fun g ↦ a.principal.coefficient (κ g z,
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ g) z)) η) := by
  by_cases hη : η = 0
  · simpa [hη] using continuous_const
  have hinv : Continuous fun g ↦ Ring.inverse (fderiv ℝ (κ g) z) :=
    continuous_iff_continuousAt.2 fun g ↦ ContinuousAt.ringInverse hκd.continuousAt (hκu g)
  -- The transported frequency is nonzero, since the inverse adjoint of `Dκ_g(z)` is invertible.
  have hne (g : X) : ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ g) z)) η ≠ 0 := by
    have hU := ContinuousLinearMap.isUnit_adjoint_iff.2 (hκu g).ringInverse
    exact fun h ↦ hη ((ContinuousLinearEquiv.unitsEquiv ℝ _ hU.unit).injective (by simpa using h))
  exact a.principal.continuousOn_coefficient.comp_continuous (hκc.prodMk
    ((ContinuousLinearMap.adjoint.continuous.comp hinv).clm_apply continuous_const)) hne

end TauCeti
