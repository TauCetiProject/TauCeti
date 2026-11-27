/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.SmoothMap
public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.TensorProduct
public import TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Product

/-!
# Continuity of the product of distributions in the normal topology

Let `Γ₁` and `Γ₂` be cones of nonzero covectors over an open set `Ω` of a finite-dimensional real
inner product space `E`, closed in `Ω × (E \ {0})`, such that no covector `(x, ξ)` of `Γ₁` is
opposite to a covector `(x, -ξ)` of `Γ₂` at a point `x ∈ Ω`. Then any `u ∈ 𝓓'_{Γ₁}(Ω)` and
`v ∈ 𝓓'_{Γ₂}(Ω)` satisfy Hörmander's condition for the product (Hörmander I, Theorem 8.2.10), so
their product `u v` (`Distribution.product`) is defined, and its wave front set lies in the fixed
cone

`Γ₁ + Γ₂ = {(x, ξ + η) ≠ (x, 0) | ξ = 0 or (x, ξ) ∈ Γ₁, η = 0 or (x, η) ∈ Γ₂}`
(`TauCeti.productCone`)

(`Distribution.waveFrontSet_product_subset_productCone`). This file proves that the product is
separately continuous for the normal topologies of Hörmander's spaces: for fixed `v`, and for
fixed `u`,

`· v : 𝓓'_{Γ₁}(Ω) →L[ℂ] 𝓓'_{Γ₁ + Γ₂}(Ω)` (`TauCeti.WaveFrontSpace.productRightCLM`),
`u · : 𝓓'_{Γ₂}(Ω) →L[ℂ] 𝓓'_{Γ₁ + Γ₂}(Ω)` (`TauCeti.WaveFrontSpace.productLeftCLM`).

The cone `Γ₁ + Γ₂` is again closed in `Ω × (E \ {0})` (`TauCeti.isOpen_diff_productCone`), so
the target spaces are of the same kind as the sources, and products of several factors compose.
Uniformity of these maps over bounded sets of the fixed factor, which would make the product
hypocontinuous, is not treated here.

## The argument

The product is the pullback of the tensor product along the diagonal `Δ x = (x, x)`
(`Distribution.pullback_diagonal_transportCLM_tensorProduct_eq_product`), so `· v` is the
composition of two maps already known to be continuous in the normal topology, with fixed cones in
between:

* `· ⊗ v : 𝓓'_{Γ₁}(Ω) →L[ℂ] 𝓓'_{Γ₁ ⊠ Γ₂}(Ω × Ω)` (`TauCeti.WaveFrontSpace.tensorProductRightCLM`);
* `Δ^* : 𝓓'_{Γ₁ ⊠ Γ₂}(Ω × Ω) →L[ℂ] 𝓓'_{Δ^* (Γ₁ ⊠ Γ₂)}(Ω)` (`TauCeti.WaveFrontSpace.pullbackCLM`).

The transpose of the derivative of `Δ` is `(ξ, η) ↦ ξ + η`, so a covector of `Γ₁ ⊠ Γ₂` over the
diagonal is in the normal set of `Δ` only if it is `(ξ, -ξ)` with `(x, ξ) ∈ Γ₁` and
`(x, -ξ) ∈ Γ₂`, which the hypothesis excludes; and `Δ^* (Γ₁ ⊠ Γ₂) ⊆ Γ₁ + Γ₂`. Continuity in the
second factor follows by commutativity of the product (`Distribution.product_comm`).

The cone `Γ₁ + Γ₂` is closed by a compactness argument. If covectors `(x, ξ + η)` of the cone
converge to `(x₀, ζ₀)` with `x₀ ∈ Ω` and `ζ₀ ≠ 0`, normalize the pairs `(ξ, η)` to the unit sphere
of `E × E` and pass to a limit `(a, b)` along an ultrafilter. Since `Γ₁` and `Γ₂` are closed cones,
`a` and `b` are `0` or frequencies of `Γ₁` and `Γ₂` at `x₀`. They are not opposite, so `a + b ≠ 0`,
the normalizing factors converge, and `ζ₀` is a positive multiple of `a + b`.

## Main declarations

* `TauCeti.productCone`: the cone `Γ₁ + Γ₂`, with `mem_productCone`, `productCone_mono`,
  `productCone_comm`, the cone properties `ne_zero_of_mem_productCone` and
  `smul_mem_productCone`, and its closedness `isOpen_diff_productCone`.
* `Distribution.waveFrontSet_product_subset_productCone`: Hörmander's bound for the wave front set
  of the product, with the fixed cone `Γ₁ + Γ₂`.
* `TauCeti.WaveFrontSpace.productRightCLM`, `TauCeti.WaveFrontSpace.productLeftCLM`: the product
  as a continuous linear map in each factor, with `toDistribution_productRightCLM`,
  `toDistribution_productLeftCLM` and `productLeftCLM_apply`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions and its wave front set).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §6 (the product as the pullback of the tensor product by the
  diagonal, and the continuity of the operations in the normal topology).
-/

public section

noncomputable section

open Filter Function Set TopologicalSpace WithLp
open scoped Distributions Topology ContDiff

/-! ### The product cone -/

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

/-- `productCone Γ₁ Γ₂` is a cone when `Γ₁` and `Γ₂` are. -/
theorem smul_mem_productCone [Module ℝ E]
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁)
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) {p : E × E}
    (hp : p ∈ productCone Γ₁ Γ₂) {t : ℝ} (ht : 0 < t) : (p.1, t • p.2) ∈ productCone Γ₁ Γ₂ := by
  obtain ⟨h0, ξ, η, hξ, hη, hξη⟩ := hp
  refine ⟨smul_ne_zero ht.ne' h0, t • ξ, t • η, ?_, ?_, by rw [← smul_add, hξη]⟩
  · rcases hξ with rfl | h
    · exact Or.inl (smul_zero t)
    · exact Or.inr (hcone₁ _ h t ht)
  · rcases hη with rfl | h
    · exact Or.inl (smul_zero t)
    · exact Or.inr (hcone₂ _ h t ht)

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
  by_cases hsum : c.1 + c.2 = 0
  · -- Opposite components of `c` are excluded by the hypothesis on `Γ₁` and `Γ₂`.
    exfalso
    have h₂ : c.2 = -c.1 := eq_neg_of_add_eq_zero_right hsum
    have h₁ : c.1 ≠ 0 := fun h ↦ hc (Prod.ext h (by rw [h₂, h, neg_zero, Prod.snd_zero]))
    exact hopp x₀ hx₀ c.1 (hc₁.resolve_left h₁) (h₂ ▸ hc₂.resolve_left (h₂ ▸ neg_ne_zero.2 h₁))
  · -- Otherwise `s i = ‖s i • σ i‖ / ‖σ i‖` converges to `s₀ = ‖ζ₀‖ / ‖c.1 + c.2‖ > 0`.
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
    · exact hc₁.imp (fun h ↦ by rw [h, smul_zero]) fun h ↦ hcone₁ _ h _ hs₀
    · exact hc₂.imp (fun h ↦ by rw [h, smul_zero]) fun h ↦ hcone₂ _ h _ hs₀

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
  · dsimp only
    rw [Prod.smul_fst, Prod.smul_snd, ← smul_add, smul_smul,
      mul_inv_cancel₀ (hw0 q hq).ne', one_smul, (hw q hq).2, comp_apply, id]
  · obtain ⟨h₁, h₂⟩ := (hw q hq).1
    exact ⟨h₁.imp (fun h ↦ by rw [Prod.smul_fst, h, smul_zero])
        fun h ↦ hcone₁ _ h _ (inv_pos.2 (hw0 q hq)),
      h₂.imp (fun h ↦ by rw [Prod.smul_snd, h, smul_zero])
        fun h ↦ hcone₂ _ h _ (inv_pos.2 (hw0 q hq))⟩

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

/-! ### The product as a continuous linear map -/

namespace TauCeti

namespace WaveFrontSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}
  {Γ₁ Γ₂ : Set (E × E)}

/-- The open set `Ω ×ˢ Ω` of `E × E`, on which the tensor product of distributions on `Ω` lives. -/
private def prodOpens (Ω : Opens E) : Opens (E × E) :=
  ⟨(Ω : Set E) ×ˢ (Ω : Set E), Ω.isOpen.prod Ω.isOpen⟩

/-- The open set `Ω ×ˢ Ω`, read in the Euclidean product `WithLp 2 (E × E)`. -/
private def prodL2Opens (Ω : Opens E) : Opens (WithLp 2 (E × E)) :=
  ⟨prodContinuousLinearEquiv 2 ℝ E E ⁻¹' ((Ω : Set E) ×ˢ (Ω : Set E)),
    (Ω.isOpen.prod Ω.isOpen).preimage (prodContinuousLinearEquiv 2 ℝ E E).continuous⟩

omit [InnerProductSpace ℝ E] in
private theorem coe_prodOpens (Ω : Opens E) :
    (prodOpens Ω : Set (E × E)) = (Ω : Set E) ×ˢ (Ω : Set E) :=
  rfl

private theorem mapsTo_prodL2Opens (Ω : Opens E) :
    MapsTo (prodContinuousLinearEquiv 2 ℝ E E) (prodL2Opens Ω) (prodOpens Ω) :=
  fun _ hq ↦ hq

private theorem mapsTo_diagonal_prodL2Opens (Ω : Opens E) :
    MapsTo (fun x : E ↦ toLp 2 (x, x)) Ω (prodL2Opens Ω) :=
  fun x hx ↦ by simp [prodL2Opens, hx]

private theorem isOpen_diff_tensorCone_prodL2Opens (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂)) :
    IsOpen (((prodL2Opens Ω : Set (WithLp 2 (E × E))) ×ˢ {0}ᶜ) \ tensorCone Γ₁ Γ₂) :=
  isOpen_diff_tensorCone (prodL2Opens Ω).isOpen (fun _ hp ↦ by simpa [prodL2Opens] using hp)
    hΓ₁ hΓ₂

variable [FiniteDimensional ℝ E]

/-- **The diagonal is admissible for `Γ₁ ⊠ Γ₂`.** If no covector of `Γ₁` is opposite to a
covector of `Γ₂` at a point of `Ω`, then no covector of `Γ₁ ⊠ Γ₂` over the diagonal lies in the
normal set of the diagonal map: the transpose of its derivative is `(ξ, η) ↦ ξ + η`. -/
private theorem adjoint_fderiv_diagonal_ne_zero
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) :
    ∀ x ∈ Ω, ∀ η, (toLp 2 (x, x), η) ∈ tensorCone Γ₁ Γ₂ →
      (fderiv ℝ (fun x : E ↦ toLp 2 (x, x)) x).adjoint η ≠ 0 := by
  intro x hx η hη h0
  obtain ⟨hη0, h₁, h₂⟩ := mem_tensorCone.1 hη
  rw [← coe_diagL2 ℝ E, (diagL2 ℝ E).fderiv, adjoint_diagL2_apply] at h0
  have hsnd : η.snd = -η.fst := eq_neg_of_add_eq_zero_right h0
  have hfst : η.fst ≠ 0 := fun hf ↦ hη0 (ofLp_injective 2 (by ext <;> simp [hf, hsnd]))
  simp only [toLp_fst, toLp_snd] at h₁ h₂
  exact hopp x hx η.fst (h₁.resolve_left hfst)
    (hsnd ▸ h₂.resolve_left (by rw [hsnd]; exact neg_ne_zero.2 hfst))

/-- Pulling `Γ₁ ⊠ Γ₂` back along the diagonal gives covectors of `productCone Γ₁ Γ₂`. -/
private theorem covectorPullback_diagonal_tensorCone_subset
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) :
    covectorPullback (fun x : E ↦ toLp 2 (x, x)) Ω (tensorCone Γ₁ Γ₂) ⊆
      productCone Γ₁ Γ₂ := by
  rintro ⟨x, ζ⟩ hxζ
  obtain ⟨hx, η, hη, hηζ⟩ := mem_covectorPullback.1 hxζ
  have hne := adjoint_fderiv_diagonal_ne_zero hopp x hx η hη
  rw [hηζ] at hne
  rw [← coe_diagL2 ℝ E, (diagL2 ℝ E).fderiv, adjoint_diagL2_apply] at hηζ
  obtain ⟨-, h₁, h₂⟩ := mem_tensorCone.1 hη
  simp only [toLp_fst, toLp_snd] at h₁ h₂
  exact ⟨hne, η.fst, η.snd, h₁, h₂, hηζ⟩

/-- Cones without opposite covectors over `Ω` give distributions satisfying Hörmander's condition
for the product at every point. -/
theorem noOppositeCovectorsOn_toDistribution
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (u : WaveFrontSpace Ω Γ₁)
    (v : WaveFrontSpace Ω Γ₂) (x : E) :
    Distribution.NoOppositeCovectorsOn u.toDistribution v.toDistribution {x} :=
  Distribution.noOppositeCovectorsOn_singleton_iff.2 fun ξ hu hv ↦
    hopp x (Distribution.mem_waveFrontSet_iff.1 hu).1 ξ (u.waveFrontSet_toDistribution_subset hu)
      (v.waveFrontSet_toDistribution_subset hv)

variable [MeasurableSpace E] [BorelSpace E]

/-- **Continuity of the product in the normal topology.** Let `Γ₁` and `Γ₂` be cones of nonzero
covectors over `Ω`, closed in `Ω × (E \ {0})`, with no covector of `Γ₁` opposite to a covector of
`Γ₂` at a point of `Ω`. For a fixed `v ∈ 𝓓'_{Γ₂}(Ω)`, the product `u ↦ u v`
(`Distribution.product`) is a continuous linear map from `𝓓'_{Γ₁}(Ω)` to
`𝓓'_{Γ₁ + Γ₂}(Ω)`, where `Γ₁ + Γ₂` (`TauCeti.productCone`) consists of the nonzero covectors
`(x, ξ + η)` with `ξ` either `0` or a frequency of `Γ₁` at `x`, and `η` either `0` or a frequency
of `Γ₂` at `x`. -/
def productRightCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (v : WaveFrontSpace Ω Γ₂) :
    WaveFrontSpace Ω Γ₁ →L[ℂ] WaveFrontSpace Ω (productCone Γ₁ Γ₂) :=
  inclusionCLM (covectorPullback_diagonal_tensorCone_subset hopp) ∘L
    pullbackCLM (fun x : E ↦ toLp 2 (x, x)) (contDiff_toLp_diag ℝ E).contDiffOn
      (mapsTo_diagonal_prodL2Opens Ω) (isOpen_diff_tensorCone_prodL2Opens hΓ₁ hΓ₂)
      (fun _ hp _ ht ↦ smul_mem_tensorCone hcone₁ hcone₂ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_tensorCone hp) (adjoint_fderiv_diagonal_ne_zero hopp) ∘L
    tensorProductRightCLM (coe_prodOpens Ω) (mapsTo_prodL2Opens Ω) hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂
      hΓ₂0 v

@[simp]
theorem toDistribution_productRightCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (v : WaveFrontSpace Ω Γ₂)
    (u : WaveFrontSpace Ω Γ₁) :
    (productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u).toDistribution =
      u.toDistribution.product v.toDistribution
        (noOppositeCovectorsOn_toDistribution hopp u v) := by
  simp only [productRightCLM, ContinuousLinearMap.comp_apply, toDistribution_inclusionCLM,
    toDistribution_pullbackCLM, toDistribution_tensorProductRightCLM]
  exact Distribution.pullback_diagonal_transportCLM_tensorProduct_eq_product (coe_prodOpens Ω)
    (mapsTo_prodL2Opens Ω) _ (mapsTo_diagonal_prodL2Opens Ω)

/-- **Continuity of the product in the second factor.** Under the hypotheses of
`TauCeti.WaveFrontSpace.productRightCLM`, for a fixed `u ∈ 𝓓'_{Γ₁}(Ω)` the product `v ↦ u v`
(`Distribution.product`) is a continuous linear map from `𝓓'_{Γ₂}(Ω)` to
`𝓓'_{Γ₁ + Γ₂}(Ω)`. Since the product is commutative, it is `productRightCLM` with the roles of
`Γ₁` and `Γ₂` exchanged. -/
def productLeftCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (u : WaveFrontSpace Ω Γ₁) :
    WaveFrontSpace Ω Γ₂ →L[ℂ] WaveFrontSpace Ω (productCone Γ₁ Γ₂) :=
  inclusionCLM productCone_comm.subset ∘L
    productRightCLM hΓ₂ hcone₂ hΓ₂0 hΓ₁ hcone₁ hΓ₁0
      (fun x hx ξ h₂ h₁ ↦ hopp x hx (-ξ) h₁ (by rwa [neg_neg])) u

@[simp]
theorem toDistribution_productLeftCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (u : WaveFrontSpace Ω Γ₁)
    (v : WaveFrontSpace Ω Γ₂) :
    (productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v).toDistribution =
      u.toDistribution.product v.toDistribution
        (noOppositeCovectorsOn_toDistribution hopp u v) := by
  simp only [productLeftCLM, ContinuousLinearMap.comp_apply, toDistribution_inclusionCLM,
    toDistribution_productRightCLM]
  exact Distribution.product_comm _

/-- The two partial maps of the product agree: `productLeftCLM u v = productRightCLM v u`, both
being the product `u v`. -/
theorem productLeftCLM_apply (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (u : WaveFrontSpace Ω Γ₁)
    (v : WaveFrontSpace Ω Γ₂) :
    productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v =
      productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u :=
  ext (by simp)

end WaveFrontSpace

end TauCeti
