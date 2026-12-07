/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Integral
public import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Basic
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Extension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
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
  -- Each transported operator is the quantization of its amplitude `c y`.
  have hcy : (fun y ↦ quantizeSchwartzValue a.toSymbol.coefficient (v y) (κ (ι y) x)) =
      fun y ↦ quantizeAmplitudeValue (c y).toAmplitude.coefficient u x := funext fun y ↦ by
    rw [hop a.toSymbol haK (ι y) ⟨y, rfl⟩ u (v y) (huv y) x,
      Amplitude.quantizeSchwartzValue_leftSymbol, hc_def,
      ClassicalSymbol.toAmplitude_compAmplitudeFamily]
  rw [hcy, ClassicalAmplitude.quantizeSchwartzValue_leftSymbol_integral ν c hjets htjets hbound
    hsupp]
  exact ⟨ClassicalAmplitude.integrable_quantizeAmplitudeValue ν c hjets hbound hsupp u x, rfl⟩

omit [CompleteSpace V] [CompleteSpace W] [FiniteDimensional ℝ P] in
/-- **Transported homogeneous symbols are continuous in the parameter.** Let `κ_p` be maps of `ℝⁿ`,
`C¹` jointly in the point and in a parameter `p`, with `Dκ_p(z)` invertible for every `p`. The
value `a(κ_p z, (Dκ_p(z)*)⁻¹ η)` of a homogeneous symbol `a` at the moved point and the transported
frequency, the integrand of the principal symbol in
`TauCeti.ClassicalSymbol.exists_integral_quantizeSchwartzValue_comp_eq`, depends continuously on
`p`. -/
theorem HomogeneousSymbol.continuous_coefficient_adjoint_ringInverse_fderiv
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m)
    {κ : P → CoordinateSpace n → CoordinateSpace n}
    (hκ : ContDiff ℝ 1 fun q : CoordinateSpace n × P ↦ κ q.2 q.1) {z : CoordinateSpace n}
    (hκu : ∀ p, IsUnit (fderiv ℝ (κ p) z)) (η : CoordinateSpace n) :
    Continuous fun p ↦ a.coefficient (κ p z,
      ContinuousLinearMap.adjoint (Ring.inverse (fderiv ℝ (κ p) z)) η) := by
  rcases eq_or_ne η 0 with rfl | hη
  · simpa using continuous_const
  have hd : Continuous fun p ↦ fderiv ℝ (κ p) z :=
    (ContDiff.fderiv (f := κ) (n := 0) (hκ.comp (contDiff_snd.prodMk contDiff_fst))
      contDiff_const (by simp)).continuous
  have hinv : Continuous fun p ↦ Ring.inverse (fderiv ℝ (κ p) z) :=
    continuous_iff_continuousAt.2 fun p ↦ hd.continuousAt.ringInverse (hκu p)
  refine a.continuousOn_coefficient.comp_continuous
    ((hκ.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
      ((ContinuousLinearMap.adjoint.continuous.comp hinv).clm_apply continuous_const))
    fun p h0 ↦ hη ?_
  -- The adjoint of the invertible map `Dκ_p(z)⁻¹` is invertible, so it does not kill `η ≠ 0`.
  obtain ⟨u, hu⟩ := (hκu p).ringInverse.star
  have h0' : (u : CoordinateSpace n →L[ℝ] CoordinateSpace n) η = 0 := by
    rw [hu, ContinuousLinearMap.star_eq_adjoint]
    exact h0
  calc η = ((↑u⁻¹ * ↑u : CoordinateSpace n →L[ℝ] CoordinateSpace n)) η := by simp
    _ = (↑u⁻¹ : CoordinateSpace n →L[ℝ] CoordinateSpace n)
        ((u : CoordinateSpace n →L[ℝ] CoordinateSpace n) η) := rfl
    _ = 0 := by rw [h0', map_zero]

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
  obtain ⟨N, hN, hx₀, O, hO, hp₀, g, hgc, hgs, hgu, hgΦ, hgN⟩ :=
    hκ.exists_isOpen_eqOn_homeomorph_family_isUnit_hadamardFactor hU le_top h₀ hκ₀
  have hgNd {p : P} (hp : p ∈ O) {x : CoordinateSpace n} (hx : x ∈ N) :
      fderiv ℝ (g p) x = fderiv ℝ (fun x' ↦ κ (x', p)) x :=
    Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem (hN.mem_nhds hx) fun _ h ↦ hgN p hp _ h)
  refine ⟨N, hN, hx₀, O, hO, hp₀, fun a ν _ ι hι hιO φ ψ hφ hφc hφN hψ hψc hψN ↦ ?_⟩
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
        hgNd (hιO y) hxN]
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

end TauCeti
