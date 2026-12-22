/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Product

/-!
# The wave front set of a product in a fixed cone

Let `Γ₁` and `Γ₂` be sets of covectors `(x, ξ)` over a real normed space `E`. The product cone

`Γ₁ + Γ₂ = {(x, ξ + η) ≠ (x, 0) | ξ = 0 or (x, ξ) ∈ Γ₁, η = 0 or (x, η) ∈ Γ₂}`
(`TauCeti.productCone`)

contains the wave front set of the product `S T` (`Distribution.product`) whenever `WF(S) ⊆ Γ₁` and
`WF(T) ⊆ Γ₂` (`Distribution.waveFrontSet_product_subset_productCone`, Hörmander I,
Theorem 8.2.10). Unlike the bound of `Distribution.waveFrontSet_product_subset`, it depends only on
`Γ₁` and `Γ₂`, so it is the fixed target cone of the product on Hörmander's spaces `𝓓'_Γ(Ω)`.

If `Γ₁` and `Γ₂` are cones closed in `Ω × (E \ {0})` over an open set `Ω`, with no covector
`(x, ξ)` of `Γ₁` opposite to a covector `(x, -ξ)` of `Γ₂` at a point of `Ω`, then `Γ₁ + Γ₂` is
again closed in `Ω × (E \ {0})` (`TauCeti.isOpen_diff_productCone`). The proof is a compactness
argument. If covectors `(x, ξ + η)` of the cone converge to `(x₀, ζ₀)` with `x₀ ∈ Ω` and
`ζ₀ ≠ 0`, normalize the pairs `(ξ, η)` to the unit sphere of `E × E` and pass to a limit `(a, b)`
along an ultrafilter. Since `Γ₁` and `Γ₂` are closed cones, `a` and `b` are `0` or frequencies of
`Γ₁` and `Γ₂` at `x₀`. They are not opposite, so `a + b ≠ 0`, the normalizing factors converge, and
`ζ₀` is a positive multiple of `a + b`.

## Main declarations

* `TauCeti.productCone`: the cone `Γ₁ + Γ₂`, with `mem_productCone`, `productCone_mono`,
  `productCone_comm`, the cone properties `ne_zero_of_mem_productCone` and
  `smul_mem_productCone`, and its closedness `isOpen_diff_productCone`.
* `TauCeti.add_ne_zero_of_eq_zero_or_mem`: a sum of two frequencies, each `0` or in its cone and
  not both `0`, is nonzero when the cones have no opposite covectors.
* `Distribution.waveFrontSet_product_subset_productCone`: Hörmander's bound for the wave front set
  of the product, with the fixed cone `Γ₁ + Γ₂`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions and its wave front set).
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped Distributions Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-- The cone `Γ₁ + Γ₂` of the nonzero covectors `(x, ξ + η)` with `ξ` either `0` or a frequency
of `Γ₁` at `x`, and `η` either `0` or a frequency of `Γ₂` at `x`. When `Γ₁` and `Γ₂` contain the
wave front sets of `S` and `T`, it contains that of the product `S T`
(`Distribution.waveFrontSet_product_subset_productCone`), and it depends only on `Γ₁` and `Γ₂`. -/
def productCone (Γ₁ Γ₂ : Set (E × E)) : Set (E × E) :=
  {p | p.2 ≠ 0 ∧ ∃ ξ η, (ξ = 0 ∨ (p.1, ξ) ∈ Γ₁) ∧ (η = 0 ∨ (p.1, η) ∈ Γ₂) ∧ ξ + η = p.2}

variable {Γ₁ Γ₂ : Set (E × E)}

@[simp]
theorem mem_productCone {p : E × E} :
    p ∈ productCone Γ₁ Γ₂ ↔
      p.2 ≠ 0 ∧ ∃ ξ η, (ξ = 0 ∨ (p.1, ξ) ∈ Γ₁) ∧ (η = 0 ∨ (p.1, η) ∈ Γ₂) ∧ ξ + η = p.2 :=
  Iff.rfl

/-- `productCone Γ₁ Γ₂` is monotone in `Γ₁` and in `Γ₂`. -/
theorem productCone_mono {Γ₁' Γ₂' : Set (E × E)} (h₁ : Γ₁ ⊆ Γ₁') (h₂ : Γ₂ ⊆ Γ₂') :
    productCone Γ₁ Γ₂ ⊆ productCone Γ₁' Γ₂' :=
  fun _ ⟨h0, ξ, η, hξ, hη, hξη⟩ ↦ ⟨h0, ξ, η, hξ.imp_right (@h₁ _), hη.imp_right (@h₂ _), hξη⟩

/-- `productCone` is symmetric in its two cones. -/
theorem productCone_comm : productCone Γ₂ Γ₁ = productCone Γ₁ Γ₂ := by
  ext p
  simp only [mem_productCone]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩ <;>
    exact fun ⟨ξ, η, hξ, hη, hξη⟩ ↦ ⟨η, ξ, hη, hξ, by rw [add_comm, hξη]⟩

/-- The covectors of `productCone Γ₁ Γ₂` are nonzero. -/
theorem ne_zero_of_mem_productCone {p : E × E} (hp : p ∈ productCone Γ₁ Γ₂) : p.2 ≠ 0 :=
  hp.1

/-- Being `0` or a frequency of a cone `Γ` at `x` is preserved by positive scaling. -/
private theorem smul_eq_zero_or_mem [Module ℝ E] {Γ : Set (E × E)}
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) {x a : E} (h : a = 0 ∨ (x, a) ∈ Γ)
    {t : ℝ} (ht : 0 < t) : t • a = 0 ∨ (x, t • a) ∈ Γ :=
  h.imp (fun h ↦ by rw [h, smul_zero]) fun h ↦ hcone _ h t ht

/-- `productCone Γ₁ Γ₂` is a cone when `Γ₁` and `Γ₂` are. -/
theorem smul_mem_productCone [Module ℝ E]
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁)
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) {p : E × E}
    (hp : p ∈ productCone Γ₁ Γ₂) {t : ℝ} (ht : 0 < t) : (p.1, t • p.2) ∈ productCone Γ₁ Γ₂ := by
  obtain ⟨h0, ξ, η, hξ, hη, hξη⟩ := hp
  exact ⟨smul_ne_zero ht.ne' h0, t • ξ, t • η, smul_eq_zero_or_mem hcone₁ hξ ht,
    smul_eq_zero_or_mem hcone₂ hη ht, by rw [← smul_add, hξη]⟩

/-- If no covector of `Γ₁` is opposite to a covector of `Γ₂` at `x`, and `a` and `b` are `0` or
frequencies of `Γ₁` and `Γ₂` at `x`, not both `0`, then `a + b ≠ 0`. -/
theorem add_ne_zero_of_eq_zero_or_mem {G : Type*} [AddGroup G] {Γ₁ Γ₂ : Set (G × G)} {x a b : G}
    (hopp : ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (ha : a = 0 ∨ (x, a) ∈ Γ₁)
    (hb : b = 0 ∨ (x, b) ∈ Γ₂) (hab : (a, b) ≠ 0) : a + b ≠ 0 := by
  intro h
  obtain rfl : b = -a := eq_neg_of_add_eq_zero_right h
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hab (by simp)
  exact hopp a (ha.resolve_left ha0) (hb.resolve_left (neg_ne_zero.2 ha0))

/-- If `a i` is `0` or a frequency of `Γ` at `x i`, and `(x i, a i)` tends to `(x₀, a₀)` with
`x₀ ∈ Ω`, then `a₀` is `0` or a frequency of `Γ` at `x₀`, when `Γ` is closed in
`Ω × (E \ {0})`. -/
private theorem eq_zero_or_mem_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {Γ : Set (E × E)}
    {Ω : Set E} (hΓ : IsOpen ((Ω ×ˢ {0}ᶜ) \ Γ)) {x a : ι → E} {x₀ a₀ : E} (hx₀ : x₀ ∈ Ω)
    (hx : Tendsto x l (𝓝 x₀)) (ha : Tendsto a l (𝓝 a₀))
    (hmem : ∀ᶠ i in l, a i = 0 ∨ (x i, a i) ∈ Γ) : a₀ = 0 ∨ (x₀, a₀) ∈ Γ := by
  by_contra! h
  obtain ⟨i, hi, hi'⟩ := (((hx.prodMk_nhds ha).eventually
    (hΓ.mem_nhds ⟨⟨hx₀, h.1⟩, h.2⟩)).and hmem).exists
  rcases hi' with h0 | hΓi
  · exact hi.1.2 h0
  · exact hi.2 hΓi

/-- **Limits of covectors of the product cone.** Let `x i → x₀ ∈ Ω` and let `w i → c ≠ 0` be pairs
whose components are `0` or frequencies of `Γ₁` and `Γ₂` at `x i`. If the rescaled sums
`s i • ((w i).1 + (w i).2)` with `s i > 0` tend to `ζ₀ ≠ 0`, then `(x₀, ζ₀) ∈ productCone Γ₁ Γ₂`:
the components of `c` cannot be opposite, so the scales `s i` converge to a positive limit. -/
private theorem mem_productCone_of_tendsto [NormedSpace ℝ E] {Ω : Set E}
    (hΓ₁ : IsOpen ((Ω ×ˢ {0}ᶜ) \ Γ₁)) (hΓ₂ : IsOpen ((Ω ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁)
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) {ι : Type*} {l : Filter ι} [l.NeBot]
    {x : ι → E} {s : ι → ℝ} {w : ι → E × E} {x₀ ζ₀ : E} {c : E × E} (hx₀ : x₀ ∈ Ω)
    (hζ₀ : ζ₀ ≠ 0) (hc : c ≠ 0) (hx : Tendsto x l (𝓝 x₀)) (hw : Tendsto w l (𝓝 c))
    (hsw : Tendsto (fun i ↦ s i • ((w i).1 + (w i).2)) l (𝓝 ζ₀)) (hs : ∀ᶠ i in l, 0 < s i)
    (hmem : ∀ᶠ i in l, ((w i).1 = 0 ∨ (x i, (w i).1) ∈ Γ₁) ∧ ((w i).2 = 0 ∨ (x i, (w i).2) ∈ Γ₂)) :
    (x₀, ζ₀) ∈ productCone Γ₁ Γ₂ := by
  have hc₁ := eq_zero_or_mem_of_tendsto hΓ₁ hx₀ hx ((continuous_fst.tendsto c).comp hw)
    (hmem.mono fun _ h ↦ h.1)
  have hc₂ := eq_zero_or_mem_of_tendsto hΓ₂ hx₀ hx ((continuous_snd.tendsto c).comp hw)
    (hmem.mono fun _ h ↦ h.2)
  have hσ : Tendsto (fun i ↦ (w i).1 + (w i).2) l (𝓝 (c.1 + c.2)) :=
    ((continuous_fst.add continuous_snd).tendsto c).comp hw
  -- Opposite components of `c` are excluded, so `s i = ‖s i • σ i‖ / ‖σ i‖` converges to
  -- `s₀ = ‖ζ₀‖ / ‖c.1 + c.2‖ > 0`.
  have hsum : c.1 + c.2 ≠ 0 := add_ne_zero_of_eq_zero_or_mem (hopp x₀ hx₀) hc₁ hc₂ hc
  have heq : ∀ᶠ i in l, (‖s i • ((w i).1 + (w i).2)‖ / ‖(w i).1 + (w i).2‖) •
      ((w i).1 + (w i).2) = s i • ((w i).1 + (w i).2) :=
    (hs.and (hσ.eventually_ne hsum)).mono fun i ⟨hsi, hσi⟩ ↦ by
      rw [norm_smul, Real.norm_of_nonneg hsi.le, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hσi)]
  have hζ : ζ₀ = (‖ζ₀‖ / ‖c.1 + c.2‖) • (c.1 + c.2) :=
    tendsto_nhds_unique hsw
      (((hsw.norm.div hσ.norm (norm_ne_zero_iff.2 hsum)).smul hσ).congr' heq)
  have hs₀ : 0 < ‖ζ₀‖ / ‖c.1 + c.2‖ := div_pos (norm_pos_iff.2 hζ₀) (norm_pos_iff.2 hsum)
  refine ⟨hζ₀, (‖ζ₀‖ / ‖c.1 + c.2‖) • c.1, (‖ζ₀‖ / ‖c.1 + c.2‖) • c.2, ?_, ?_,
    by rw [← smul_add, ← hζ]⟩
  · exact smul_eq_zero_or_mem hcone₁ hc₁ hs₀
  · exact smul_eq_zero_or_mem hcone₂ hc₂ hs₀

/-- **The product cone is closed.** If `Γ₁` and `Γ₂` are cones closed in `Ω × (E \ {0})` without
opposite covectors at any point of the open set `Ω`, then `productCone Γ₁ Γ₂` is closed in
`Ω × (E \ {0})`. -/
theorem isOpen_diff_productCone [NormedSpace ℝ E] [ProperSpace E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hΓ₁ : IsOpen ((Ω ×ˢ {0}ᶜ) \ Γ₁)) (hΓ₂ : IsOpen ((Ω ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁)
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) :
    IsOpen ((Ω ×ˢ {0}ᶜ) \ productCone Γ₁ Γ₂) := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨⟨hx₀, hζ₀⟩, hpC⟩ ↦ ?_
  by_contra hnot
  -- Near `p` there are covectors of the cone, so an ultrafilter `U` converges to `p` along them.
  have hfreq : ∃ᶠ q in 𝓝 p, q ∈ productCone Γ₁ Γ₂ :=
    ((Filter.not_eventually.1 hnot).and_eventually
      ((hΩ.prod isOpen_compl_singleton).mem_nhds ⟨hx₀, hζ₀⟩)).mono
      fun q ⟨hq, hq'⟩ ↦ by_contra fun h ↦ hq ⟨hq', h⟩
  have := Filter.frequently_iff_neBot.1 hfreq
  set U := Ultrafilter.of (𝓝 p ⊓ 𝓟 {q | q ∈ productCone Γ₁ Γ₂})
  have hU : (U : Filter (E × E)) ≤ 𝓝 p ⊓ 𝓟 {q | q ∈ productCone Γ₁ Γ₂} := Ultrafilter.of_le _
  have hUC : ∀ᶠ q in (U : Filter (E × E)), q ∈ productCone Γ₁ Γ₂ :=
    Filter.le_principal_iff.1 (hU.trans inf_le_right)
  -- Decompose the covectors `q` of the cone as `q.2 = (w q).1 + (w q).2`.
  have hdec (q : E × E) : ∃ w : E × E, q ∈ productCone Γ₁ Γ₂ →
      ((w.1 = 0 ∨ (q.1, w.1) ∈ Γ₁) ∧ (w.2 = 0 ∨ (q.1, w.2) ∈ Γ₂)) ∧ w.1 + w.2 = q.2 := by
    by_cases hq : q ∈ productCone Γ₁ Γ₂
    · obtain ⟨-, ξ, η, hξ, hη, h⟩ := hq
      exact ⟨(ξ, η), fun _ ↦ ⟨⟨hξ, hη⟩, h⟩⟩
    · exact ⟨0, fun h ↦ (hq h).elim⟩
  choose w hw using hdec
  have hw0 (q : E × E) (hq : q ∈ productCone Γ₁ Γ₂) : 0 < ‖w q‖ :=
    norm_pos_iff.2 fun h ↦ hq.1 (by rw [← (hw q hq).2, h, Prod.fst_zero, Prod.snd_zero, add_zero])
  -- The normalized pairs `‖w q‖⁻¹ • w q` lie on the unit sphere, so they converge along `U`.
  obtain ⟨c, hc, hgc⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_sphere (0 : E × E) 1)
    (U.map fun q ↦ ‖w q‖⁻¹ • w q) (Filter.le_principal_iff.2 (hUC.mono fun q hq ↦
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (norm_pos_iff.1 (hw0 q hq)))))
  have hUp : Tendsto id (U : Filter (E × E)) (𝓝 p) := hU.trans inf_le_left
  refine hpC (mem_productCone_of_tendsto hΓ₁ hΓ₂ hcone₁ hcone₂ hopp hx₀ hζ₀
    (ne_zero_of_mem_sphere one_ne_zero ⟨c, hc⟩) ((continuous_fst.tendsto p).comp hUp) hgc
    (((continuous_snd.tendsto p).comp hUp).congr' (hUC.mono fun q hq ↦ ?_))
    (hUC.mono fun q hq ↦ hw0 q hq) (hUC.mono fun q hq ↦ ?_))
  · simp [← smul_add, smul_smul, (hw0 q hq).ne', (hw q hq).2]
  · obtain ⟨h₁, h₂⟩ := (hw q hq).1
    exact ⟨smul_eq_zero_or_mem hcone₁ h₁ (inv_pos.2 (hw0 q hq)),
      smul_eq_zero_or_mem hcone₂ h₂ (inv_pos.2 (hw0 q hq))⟩

end TauCeti

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {S T : 𝓓'(Ω, ℂ)} {Γ₁ Γ₂ : Set (E × E)}

/-- **The wave front set of a product in a fixed cone.** If `WF(S) ⊆ Γ₁` and `WF(T) ⊆ Γ₂`, then
the wave front set of the product `S T` lies in the cone `productCone Γ₁ Γ₂`, which does not
depend on `S` and `T`. -/
theorem waveFrontSet_product_subset_productCone (h : ∀ x, NoOppositeCovectorsOn S T {x})
    (hS : S.waveFrontSet ⊆ Γ₁) (hT : T.waveFrontSet ⊆ Γ₂) :
    (S.product T h).waveFrontSet ⊆ TauCeti.productCone Γ₁ Γ₂ := by
  intro p hp
  obtain ⟨ξ, hξ, η, hη, hξη⟩ := waveFrontSet_product_subset h hp
  exact ⟨(mem_waveFrontSet_iff.1 hp).2.1, ξ, η, (mem_insert_iff.1 hξ).imp_right fun h ↦ hS h,
    (mem_insert_iff.1 hη).imp_right fun h ↦ hT h, hξη⟩

end Distribution
