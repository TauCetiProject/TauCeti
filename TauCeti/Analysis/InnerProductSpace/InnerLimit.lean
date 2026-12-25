/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Weak limits of bounded families from a dense set of test vectors

Let `u i` be vectors of a real inner product space, eventually bounded by `C` along a filter `l`.
If the inner products `⟪u i, d⟫` converge along `l` for every `d` in a dense set `D`,
then they converge for every vector `g`: near `g` lies some `d ∈ D`, and `⟪u i, g - d⟫` is at most
`C ‖g - d‖` (`TauCeti.abs_inner_sub_inner_le_of_norm_le`). This is
`TauCeti.exists_tendsto_inner_of_dense`. In a Hilbert space, if `l` is nontrivial, the limit is the
inner product with a vector `w` of norm at most `C`, by the Fréchet–Riesz theorem
(`TauCeti.exists_norm_le_forall_tendsto_inner`): the family converges weakly to `w`.

Such limits identify, for instance, the values of weakly continuous representatives of weak
solutions of evolution equations, which are first controlled only against smooth test vectors.

For operators, the same principle holds in both variables of a matrix coefficient. If operators
`A i` between real or complex inner product spaces are eventually bounded by `C`, and
`⟪y, A i x⟫ → ⟪y, B x⟫` for all `x` and `y` in sets with dense span, then this holds for all `x` and
`y`: `A i` converges to `B` in the weak operator topology
(`ContinuousLinearMap.tendsto_inner_apply_of_dense_span`).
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

/-- If vectors `u i` of a real inner product space are eventually bounded by `C` along a filter
`l`, and `⟪u i, d⟫` converges along `l` for every `d` in a dense set, then `⟪u i, g⟫`
converges along `l` for every `g`. -/
theorem exists_tendsto_inner_of_dense {ι : Type*} {l : Filter ι} {u : ι → H} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖u i‖ ≤ C) {D : Set H} (hD : Dense D)
    (hlim : ∀ d ∈ D, ∃ L, Tendsto (fun i ↦ ⟪u i, d⟫) l (𝓝 L)) (g : H) :
    ∃ L, Tendsto (fun i ↦ ⟪u i, g⟫) l (𝓝 L) := by
  rcases l.eq_or_neBot with rfl | _
  · simp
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

section Operators

open scoped InnerProductSpace

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {l : Filter ι}

/-- **Weak operator limits from dense spans.** Let `A i : E →L[𝕜] F` be eventually bounded by `C`
along `l`. If `⟪y, A i x⟫ → ⟪y, B x⟫` for all `x` in a set with dense span in `E` and all `y` in a
set with dense span in `F`, then this holds for all `x` and `y`. -/
theorem ContinuousLinearMap.tendsto_inner_apply_of_dense_span {D : Set E} {D' : Set F}
    (hD : Dense (Submodule.span 𝕜 D : Set E)) (hD' : Dense (Submodule.span 𝕜 D' : Set F))
    {A : ι → E →L[𝕜] F} {B : E →L[𝕜] F} {C : ℝ} (hA : ∀ᶠ i in l, ‖A i‖ ≤ C)
    (h : ∀ x ∈ D, ∀ y ∈ D', Tendsto (fun i ↦ ⟪y, A i x⟫_𝕜) l (𝓝 ⟪y, B x⟫_𝕜)) (x : E) (y : F) :
    Tendsto (fun i ↦ ⟪y, A i x⟫_𝕜) l (𝓝 ⟪y, B x⟫_𝕜) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  -- First free the vector `x`, using the bounded family of functionals `x ↦ ⟪y, A i x⟫`.
  have h₁ (y : F) (hy : y ∈ D') (x : E) :
      Tendsto (fun i ↦ ⟪y, A i x⟫_𝕜) l (𝓝 ⟪y, B x⟫_𝕜) := by
    obtain ⟨φ, hφ⟩ := exists_tendsto_apply_of_dense_span hD
      (f := fun i ↦ (innerSL 𝕜 y).comp (A i)) (l := l) (C := ‖y‖ * C) (hA.mono fun i hi ↦
        ((innerSL 𝕜 y).opNorm_comp_le (A i)).trans (by rw [innerSL_apply_norm]; gcongr))
      fun x hx ↦ ⟨⟪y, B x⟫_𝕜, h x hx y hy⟩
    have : φ = (innerSL 𝕜 y).comp B := ext_on hD fun x hx ↦
      tendsto_nhds_unique (hφ x) (h x hx y hy)
    simpa [this] using hφ x
  -- Then free `y`, using the conjugate-linear functionals `y ↦ ⟪y, A i x⟫`.
  obtain ⟨φ, hφ⟩ := exists_tendsto_apply_of_dense_span hD'
    (f := fun i ↦ innerSLFlip 𝕜 (A i x)) (l := l) (C := C * ‖x‖) (hA.mono fun i hi ↦
      opNorm_le_bound _ (mul_nonneg ((norm_nonneg _).trans hi) (norm_nonneg x)) fun y ↦ by
        rw [innerSLFlip_apply_apply, mul_comm]
        exact (norm_inner_le_norm y _).trans (by gcongr; exact (A i).le_of_opNorm_le hi x))
    fun y hy ↦ ⟨⟪y, B x⟫_𝕜, h₁ y hy x⟩
  have : φ = innerSLFlip 𝕜 (B x) := ext_on hD' fun y hy ↦
    tendsto_nhds_unique (hφ y) (h₁ y hy x)
  simpa [this] using hφ y

end Operators
