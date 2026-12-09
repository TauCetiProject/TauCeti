/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Weak limits of bounded families from a dense set of test vectors

Let `u i` be vectors of a real inner product space, eventually bounded by `C` along a nontrivial
filter `l`. If the inner products `⟪u i, d⟫` converge along `l` for every `d` in a dense set `D`,
then they converge for every vector `g`: near `g` lies some `d ∈ D`, and `⟪u i, g - d⟫` is at most
`C ‖g - d‖` (`TauCeti.abs_inner_sub_inner_le_of_norm_le`). This is
`TauCeti.exists_tendsto_inner_of_dense`. In a Hilbert space the limit is the inner product with a
vector `w` of norm at most `C`, by the Fréchet–Riesz theorem
(`TauCeti.exists_norm_le_forall_tendsto_inner`): the family converges weakly to `w`.

Such limits identify, for instance, the values of weakly continuous representatives of weak
solutions of evolution equations, which are first controlled only against smooth test vectors.
-/

public section

open Filter Topology
open scoped RealInnerProductSpace

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Moving the second argument of a real inner product from `d` to `g` changes the inner product
by at most `C δ` if the first argument has norm at most `C` and `dist g d ≤ δ`. -/
theorem abs_inner_sub_inner_le_of_norm_le {x g d : H} {C δ : ℝ} (hx : ‖x‖ ≤ C)
    (hgd : dist g d ≤ δ) : |⟪x, g⟫ - ⟪x, d⟫| ≤ C * δ := by
  rw [← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hx ?_ (norm_nonneg _) ((norm_nonneg _).trans hx))
  rwa [← dist_eq_norm]

/-- If vectors `u i` of a real inner product space are eventually bounded by `C` along a nontrivial
filter `l`, and `⟪u i, d⟫` converges along `l` for every `d` in a dense set, then `⟪u i, g⟫`
converges along `l` for every `g`. -/
theorem exists_tendsto_inner_of_dense {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → H}
    {C : ℝ} (hC : ∀ᶠ i in l, ‖u i‖ ≤ C) {D : Set H} (hD : Dense D)
    (hlim : ∀ d ∈ D, ∃ L, Tendsto (fun i ↦ ⟪u i, d⟫) l (𝓝 L)) (g : H) :
    ∃ L, Tendsto (fun i ↦ ⟪u i, g⟫) l (𝓝 L) := by
  have hC0 : 0 ≤ C := eventually_const.1 (hC.mono fun _ ↦ (norm_nonneg _).trans)
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
  -- Approximate `g` by `d ∈ D`, then use that `⟪u i, d⟫` converges.
  obtain ⟨d, hd, hgd⟩ := hD.exists_dist_lt g (by positivity : 0 < ε / (4 * (C + 1)))
  obtain ⟨L, hL⟩ := hlim d hd
  obtain ⟨V, hV, hVε⟩ := Metric.cauchy_iff.1 hL.cauchy_map |>.2 (ε / 2) (by positivity)
  refine ⟨_, image_mem_map (inter_mem (mem_map.1 hV) hC), ?_⟩
  rintro _ ⟨i, ⟨hiV, hiC⟩, rfl⟩ _ ⟨j, ⟨hjV, hjC⟩, rfl⟩
  have hCε : C * (ε / (4 * (C + 1))) < ε / 4 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h := abs_lt.1 (Real.dist_eq _ _ ▸ hVε _ hiV _ hjV)
  have h₁ := abs_le.1 (abs_inner_sub_inner_le_of_norm_le hiC hgd.le)
  have h₂ := abs_le.1 (abs_inner_sub_inner_le_of_norm_le hjC hgd.le)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

variable [CompleteSpace H]

/-- **Weak limits from a dense set.** Let vectors `u i` of a real Hilbert space `H` be eventually
bounded by `C` along a nontrivial filter `l`. If `⟪u i, d⟫` converges along `l` for every `d` in a
dense subset of `H`, then there is a vector `w` with `‖w‖ ≤ C` such that `⟪u i, g⟫ → ⟪w, g⟫` along
`l` for every `g ∈ H`. -/
theorem exists_norm_le_forall_tendsto_inner {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → H}
    {C : ℝ} (hC : ∀ᶠ i in l, ‖u i‖ ≤ C) {D : Set H} (hD : Dense D)
    (hlim : ∀ d ∈ D, ∃ L, Tendsto (fun i ↦ ⟪u i, d⟫) l (𝓝 L)) :
    ∃ w : H, ‖w‖ ≤ C ∧ ∀ g, Tendsto (fun i ↦ ⟪u i, g⟫) l (𝓝 ⟪w, g⟫) := by
  have hC0 : 0 ≤ C := eventually_const.1 (hC.mono fun _ ↦ (norm_nonneg _).trans)
  choose ℓ hℓ using exists_tendsto_inner_of_dense hC hD hlim
  -- The limit `ℓ` is a linear functional bounded by `C`, represented by some `w`.
  have hℓbd (g : H) : ‖ℓ g‖ ≤ C * ‖g‖ :=
    le_of_tendsto (hℓ g).norm (hC.mono fun i hi ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))
  let L : StrongDual ℝ H := LinearMap.mkContinuous
    { toFun := ℓ
      map_add' := fun g g' ↦ tendsto_nhds_unique (hℓ (g + g')) <| by
        simpa only [inner_add_right] using (hℓ g).add (hℓ g')
      map_smul' := fun c g ↦ tendsto_nhds_unique (hℓ (c • g)) <| by
        simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using (hℓ g).const_mul c }
    C hℓbd
  refine ⟨(InnerProductSpace.toDual ℝ H).symm L, ?_, fun g ↦ ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ hC0 _
  · rw [InnerProductSpace.toDual_symm_apply]
    exact hℓ g

end TauCeti
