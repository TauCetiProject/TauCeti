/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.AdaptedChart.Parametric
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Family
import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# Converging families of parameter-dependent adapted charts

When a family of almost complex fields converges jointly in the source parameter and target
point, its explicit adapted normal extensions converge jointly in all the available orders.
They admit a common chart source and a common open inverse domain. The inverse jets converge
jointly there, including every finite order for smooth input data.
-/

public noncomputable section

open Filter Function Set Topology
open scoped ContDiff

namespace TauCeti

variable {𝕜 P V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {γ : V → W}
  {ι : Type*} {l : Filter ι} {J : ι → P × W → W →L[𝕜] W} {J₀ : P × W → W →L[𝕜] W}
  {Z : Set P} {U : Set V} {Ω : Set (P × W)} {ℓ : ℕ∞}

/-- Joint regularity of the normal extension on a fixed product domain. -/
theorem contDiffOn_parametricAdaptedNormalExtension
    {K : P × W → W →L[𝕜] W} (hU : IsOpen U)
    (hγ : ContDiffOn 𝕜 ((ℓ : ℕ∞ω) + 1) γ U) (hK : ContDiffOn 𝕜 ℓ K Ω)
    (hγΩ : MapsTo (Prod.map id γ) (Z ×ˢ U) Ω) :
    ContDiffOn 𝕜 ℓ (parametricAdaptedNormalExtension γ K) ((Z ×ˢ U) ×ˢ univ) := by
  have hγn : ContDiffOn 𝕜 ℓ (Prod.map id γ) (Z ×ˢ U) :=
    contDiffOn_id.prodMap (hγ.of_le le_self_add)
  rw [parametricAdaptedNormalExtension_eq_normalExtension]
  exact contDiffOn_normalExtension hγn
    (contDiffOn_const.clm_comp ((hK.comp hγn hγΩ).clm_comp
      ((hγ.fderiv_of_isOpen hU le_rfl).comp contDiffOn_snd fun _ h ↦ h.2)))

/-- The parameter is differentiated jointly with the tangential and normal coordinates. -/
theorem tendstoContDiffAt_parametricAdaptedNormalExtension (hZ : IsOpen Z)
    (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hγ : ContDiffOn 𝕜 ((ℓ : ℕ∞ω) + 1) γ U) (hγΩ : MapsTo (Prod.map id γ) (Z ×ˢ U) Ω)
    (hJ : ∀ᶠ i in l, ContDiffOn 𝕜 ℓ (J i) Ω) (hJ₀ : ContDiffOn 𝕜 ℓ J₀ Ω)
    {p : (P × V) × V} (hp : p.1 ∈ Z ×ˢ U)
    (hconv : TendstoContDiffAt 𝕜 ℓ J J₀ l (p.1.1, γ p.1.2)) :
    TendstoContDiffAt 𝕜 ℓ (fun i ↦ parametricAdaptedNormalExtension γ (J i))
      (parametricAdaptedNormalExtension γ J₀) l p := by
  let D := (Z ×ˢ U) ×ˢ (univ : Set V)
  let R : (P × V) × V → P × W := fun q ↦ (q.1.1, γ q.1.2)
  let H : (P × V) × V → W := fun q ↦ fderiv 𝕜 γ q.1.2 q.2
  let assemble : (W →L[𝕜] W) × ((P × W) × W) → P × W :=
    fun a ↦ (a.2.1.1, a.2.1.2 + a.1 a.2.2)
  have hD : IsOpen D := (hZ.prod hU).prod isOpen_univ
  have hpD : p ∈ D := ⟨hp, mem_univ _⟩
  have hDU : MapsTo (fun q : (P × V) × V ↦ q.1.2) D U := fun _ h ↦ h.1.2
  have hR : ContDiffOn 𝕜 ℓ R D :=
    (contDiff_fst.comp_contDiffOn contDiffOn_fst).prodMk
      ((hγ.of_le le_self_add).comp (contDiff_snd.comp_contDiffOn contDiffOn_fst) hDU)
  have hH : ContDiffOn 𝕜 ℓ H D :=
    ((hγ.fderiv_of_isOpen hU le_rfl).comp
      (contDiff_snd.comp_contDiffOn contDiffOn_fst) hDU).clm_apply contDiffOn_snd
  have hRΩ : MapsTo R D Ω := fun _ h ↦ hγΩ h.1
  have hNear : ∀ᶠ q : ι × ((P × V) × V) in l ×ˢ 𝓝 p, q.2 ∈ D :=
    tendsto_snd.eventually (hD.mem_nhds hpD)
  have hJq : ∀ᶠ q : ι × ((P × V) × V) in l ×ˢ 𝓝 p,
      ContDiffAt 𝕜 ℓ (J q.1) (R q.2) := by
    filter_upwards [hNear, tendsto_fst.eventually hJ] with q hq hqJ
    exact hqJ.contDiffAt (hΩ.mem_nhds (hRΩ hq))
  have hRq : ∀ᶠ q : ι × ((P × V) × V) in l ×ˢ 𝓝 p, ContDiffAt 𝕜 ℓ R q.2 :=
    hNear.mono fun _ hq ↦ hR.contDiffAt (hD.mem_nhds hq)
  have hRp := hR.contDiffAt (hD.mem_nhds hpD)
  have hJp := hJ₀.contDiffAt (hΩ.mem_nhds (hRΩ hpD))
  have hJR : TendstoContDiffAt 𝕜 ℓ (fun i ↦ J i ∘ R) (J₀ ∘ R) l p :=
    TendstoContDiffAt.comp (f := fun _ ↦ R) (f₀ := R) (x₀ := p) hconv
      hRp.tendstoContDiffAt_const hJq hRq hJp hRp
  have hRH := hR.prodMk hH
  have hRHp := hRH.contDiffAt (hD.mem_nhds hpD)
  have hJReq : ∀ᶠ q : ι × ((P × V) × V) in l ×ˢ 𝓝 p, ContDiffAt 𝕜 ℓ (J q.1 ∘ R) q.2 := by
    filter_upwards [hJq, hRq] with q hqJ hqR
    exact hqJ.comp q.2 hqR
  have hRHeq : ∀ᶠ q : ι × ((P × V) × V) in l ×ˢ 𝓝 p,
      ContDiffAt 𝕜 ℓ (fun x ↦ (R x, H x)) q.2 :=
    hNear.mono fun _ hq ↦ hRH.contDiffAt (hD.mem_nhds hq)
  have hJRp := hJp.comp p hRp
  have hPair := hJR.prodMk (g := fun _ q ↦ (R q, H q)) hRHp.tendstoContDiffAt_const
    hJReq hRHeq hJRp hRHp
  have hA : ContDiff 𝕜 ℓ assemble := by fun_prop
  have hOut := hA.contDiffAt.tendstoContDiffAt_const.comp hPair
    (Eventually.of_forall fun _ ↦ hA.contDiffAt) (by
      filter_upwards [hJReq, hRHeq] with q h1 h2
      exact h1.prodMk h2)
    hA.contDiffAt (hJRp.prodMk hRHp)
  have hForm (K : P × W → W →L[𝕜] W) :
      parametricAdaptedNormalExtension γ K = assemble ∘ fun q ↦ ((K ∘ R) q, (R q, H q)) := by
    funext q
    simp only [parametricAdaptedNormalExtension_apply, adaptedNormalExtension_apply,
      Function.comp_apply, assemble, R, H]
  simpa only [hForm] using hOut

/-- A converging family of joint adapted extensions has a common inverse domain. -/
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

end TauCeti
