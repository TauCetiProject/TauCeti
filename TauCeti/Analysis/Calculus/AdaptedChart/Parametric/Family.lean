/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.AdaptedChart.Parametric
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Family

/-!
# Converging families of parameter-dependent adapted charts

When a family of endomorphism fields `J i : P × W → W →L[𝕜] W` converges jointly in the source
parameter and target point, its explicit adapted normal extensions converge jointly in all the
available orders. Only the limit's value at `(s₀, γ x₀)` needs to square to `-1`.
They admit a common chart source and a common open inverse domain. The inverse jets converge
jointly there, including every finite order for smooth input data.

The construction combines `TauCeti.exists_parametricAdaptedChart` with
`TauCeti.exists_openPartialHomeomorph_tendstoContDiffAt_symm`. Joint convergence of the
extensions is an instance of `TauCeti.tendstoContDiffAt_normalExtension`.

This is the converging-family clause of McDuff–Salamon, Exercise B.4.10, with parameters.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Exercise B.4.10.
-/

public noncomputable section

open Filter Function Set Topology
open scoped ContDiff

namespace TauCeti

section Extension

variable {𝕜 P V W : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {γ : V → W}
  {ι : Type*} {l : Filter ι} {J : ι → P × W → W →L[𝕜] W} {J₀ : P × W → W →L[𝕜] W}
  {Z : Set P} {U : Set V} {Ω : Set (P × W)} {ℓ : ℕ∞}

/-- If `J i → J₀` in `C^ℓ` jointly at `(s, γ x)`, then the parametric adapted normal extensions of
`J i` converge in `C^ℓ` to that of `J₀` at every point over `(s, x)`, jointly in the parameter and
the tangential and normal coordinates. -/
theorem tendstoContDiffAt_parametricAdaptedNormalExtension (hZ : IsOpen Z)
    (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hγ : ContDiffOn 𝕜 ((ℓ : ℕ∞ω) + 1) γ U) (hγΩ : MapsTo (Prod.map id γ) (Z ×ˢ U) Ω)
    (hJ : ∀ᶠ i in l, ContDiffOn 𝕜 ℓ (J i) Ω) (hJ₀ : ContDiffOn 𝕜 ℓ J₀ Ω)
    {p : (P × V) × V} (hp : p.1 ∈ Z ×ˢ U)
    (hconv : TendstoContDiffAt 𝕜 ℓ J J₀ l (p.1.1, γ p.1.2)) :
    TendstoContDiffAt 𝕜 ℓ (fun i ↦ parametricAdaptedNormalExtension γ (J i))
      (parametricAdaptedNormalExtension γ J₀) l p := by
  have hR : ContDiffOn 𝕜 ℓ (Prod.map id γ) (Z ×ˢ U) :=
    contDiffOn_id.prodMap (hγ.of_le le_self_add)
  have hD : ContDiffOn 𝕜 ℓ (fun q : P × V ↦ fderiv 𝕜 γ q.2) (Z ×ˢ U) :=
    (hγ.fderiv_of_isOpen hU le_rfl).comp contDiffOn_snd fun _ h ↦ h.2
  -- Compose the varying ambient endomorphism with the fixed base parametrization and frame.
  let assemble : (W →L[𝕜] W) × (V →L[𝕜] W) → V →L[𝕜] P × W :=
    fun q ↦ (ContinuousLinearMap.inr 𝕜 P W).comp (q.1.comp q.2)
  have hassemble : ContDiff 𝕜 ℓ assemble :=
    contDiff_const.clm_comp (contDiff_fst.clm_comp contDiff_snd)
  have hRconv := hconv.comp_const_of_contDiffOn (f := Prod.map id γ) (x := p.1)
    (hZ.prod hU) hΩ hp hR hγΩ hJ hJ₀
  have hFrame : TendstoContDiffAt 𝕜 ℓ (fun i ↦ parametricAdaptedFrame γ (J i))
      (parametricAdaptedFrame γ J₀) l p.1 := by
    simp only [parametricAdaptedFrame_def]
    exact hRconv.comp_prod_const_of_contDiffOn (hZ.prod hU) hp
      (hJ.mono fun _ hi ↦ hi.comp hR hγΩ) (hJ₀.comp hR hγΩ) hD hassemble
  simp only [parametricAdaptedNormalExtension_eq_normalExtension]
  exact tendstoContDiffAt_normalExtension (hZ.prod hU) hp hR
    (hJ.mono fun _ hi ↦ contDiffOn_parametricAdaptedFrame hU hγ hi hγΩ)
    (contDiffOn_parametricAdaptedFrame hU hγ hJ₀ hγΩ) hFrame

end Extension

section Chart

variable {𝕜 P V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {γ : V → W}
  {ι : Type*} {l : Filter ι} {J : ι → P × W → W →L[𝕜] W} {J₀ : P × W → W →L[𝕜] W}
  {Z : Set P} {U : Set V} {Ω : Set (P × W)} {ℓ : ℕ∞}

/-- **Converging families of parametric adapted charts.** If `J i → J₀` in `C^ℓ` jointly on
`Z ×ˢ γ(U)`, and `J₀` satisfies the hypotheses of `exists_parametricAdaptedChart` at `(s₀, x₀)`,
then the parametric adapted normal extension of `J₀` is a chart `e₀` with `C^ℓ` inverse, and
eventually the extension of `J i` is a chart `e i` with the same source `e₀.source`, with `C^ℓ`
inverse, whose target contains a common open set `T ∋ (s₀, γ x₀)`. The charts converge to `e₀` in
`C^ℓ` at every point of `e₀.source`, and their inverses converge to `e₀.symm` in `C^ℓ` at every
point of `T`. -/
theorem exists_parametricAdaptedChart_family [CompleteSpace P] [CompleteSpace V]
    [CompleteSpace W] {s₀ : P} {x₀ : V} (hZ : IsOpen Z) (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hs₀ : s₀ ∈ Z) (hx₀ : x₀ ∈ U) (hℓ : 1 ≤ ℓ)
    (hγ : ContDiffOn 𝕜 ((ℓ : ℕ∞ω) + 1) γ U) (hγΩ : MapsTo (Prod.map id γ) (Z ×ˢ U) Ω)
    (hJ : ∀ᶠ i in l, ContDiffOn 𝕜 ℓ (J i) Ω) (hJ₀ : ContDiffOn 𝕜 ℓ J₀ Ω)
    (hconv : ∀ q ∈ Z ×ˢ U, TendstoContDiffAt 𝕜 ℓ J J₀ l (q.1, γ q.2))
    (hsq : ∀ v, J₀ (s₀, γ x₀) (J₀ (s₀, γ x₀) v) = -v)
    (hinj : Function.Injective (fderiv 𝕜 γ x₀))
    (htr : IsMaximalTotallyReal (J₀ (s₀, γ x₀)).toLinearMap (fderiv 𝕜 γ x₀).range) :
    ∃ (e₀ : OpenPartialHomeomorph ((P × V) × V) (P × W))
      (e : ι → OpenPartialHomeomorph ((P × V) × V) (P × W)) (T : Set (P × W)),
      IsOpen T ∧ (s₀, γ x₀) ∈ T ∧ T ⊆ Ω ∧
      ⇑e₀ = parametricAdaptedNormalExtension γ J₀ ∧ ((s₀, x₀), 0) ∈ e₀.source ∧
      e₀.source ⊆ (Z ×ˢ U) ×ˢ univ ∧ T ⊆ e₀.target ∧
      ContDiffOn 𝕜 ℓ e₀ e₀.source ∧ ContDiffOn 𝕜 ℓ e₀.symm e₀.target ∧
      (∀ᶠ i in l, ⇑(e i) = parametricAdaptedNormalExtension γ (J i) ∧
        (e i).source = e₀.source ∧ T ⊆ (e i).target ∧
        ContDiffOn 𝕜 ℓ (e i) (e i).source ∧ ContDiffOn 𝕜 ℓ (e i).symm (e i).target) ∧
      (∀ p ∈ e₀.source, TendstoContDiffAt 𝕜 ℓ (fun i ↦ ⇑(e i)) e₀ l p) ∧
      ∀ q ∈ T, TendstoContDiffAt 𝕜 ℓ (fun i ↦ ⇑(e i).symm) e₀.symm l q := by
  have hℓ' : (1 : ℕ∞ω) ≤ ℓ := by exact_mod_cast hℓ
  have hℓnz : (ℓ : ℕ∞ω) ≠ 0 := by exact_mod_cast (ne_of_gt (zero_lt_one.trans_le hℓ))
  obtain ⟨c, hc, hc₀, -, -, hd, hdi⟩ := exists_parametricAdaptedChart hZ hU hΩ hs₀ hx₀ hℓ'
    hγ hJ₀ (fun s hs x hx ↦ hγΩ (x := (s, x)) ⟨hs, hx⟩) hsq hinj htr
  have hInv := c.isInvertible_fderiv_of_contDiffOn hd hdi hℓnz hc₀
  rw [hc] at hInv
  have hCD : ∀ᶠ i in l, ContDiffOn 𝕜 ℓ (parametricAdaptedNormalExtension γ (J i))
      ((Z ×ˢ U) ×ˢ univ) :=
    hJ.mono fun _ hi ↦ contDiffOn_parametricAdaptedNormalExtension hU hγ hi hγΩ
  have hCD₀ := contDiffOn_parametricAdaptedNormalExtension hU hγ hJ₀ hγΩ
  have hFD (p : (P × V) × V) (hp : p ∈ (Z ×ˢ U) ×ˢ univ) :
      TendstoContDiffAt 𝕜 ℓ (fun i ↦ parametricAdaptedNormalExtension γ (J i))
        (parametricAdaptedNormalExtension γ J₀) l p :=
    tendstoContDiffAt_parametricAdaptedNormalExtension hZ hU hΩ hγ hγΩ hJ hJ₀ hp.1
      (hconv p.1 hp.1)
  obtain ⟨e₀, e, T, hT, hpT, he₀, hp, he₀S, he₀T, he₀D, hev, hlim⟩ :=
    exists_openPartialHomeomorph_tendstoContDiffAt_symm
      (Φ := fun i ↦ parametricAdaptedNormalExtension γ (J i))
      (x₀ := ((s₀, x₀), (0 : V))) ((hZ.prod hU).prod isOpen_univ)
      ⟨⟨hs₀, hx₀⟩, mem_univ _⟩ hℓ hCD hCD₀ hFD hInv
  rw [parametricAdaptedNormalExtension_apply, adaptedNormalExtension_zero] at hpT
  refine ⟨e₀, e, T ∩ Ω, hT.inter hΩ, ⟨hpT, hγΩ (x := (s₀, x₀)) ⟨hs₀, hx₀⟩⟩, inter_subset_right,
    he₀, hp, he₀S, inter_subset_left.trans he₀T, he₀ ▸ hCD₀.mono he₀S, he₀D, ?_, ?_,
    fun q hq ↦ hlim q hq.1⟩
  · filter_upwards [hev, hCD] with i hi hiD
    exact ⟨hi.1, hi.2.1, inter_subset_left.trans hi.2.2.1,
      hi.1 ▸ hiD.mono (hi.2.1 ▸ he₀S), hi.2.2.2⟩
  · intro p hp
    rw [he₀]
    exact (hFD p (he₀S hp)).congr (hev.mono fun _ hi ↦ hi.1.symm)

end Chart

end TauCeti
