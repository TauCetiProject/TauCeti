/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Norm
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# The completely bounded norm of a Schur multiplier

Let `μ` and `ν` be σ-finite measures on `α` and `β`, with scalars `𝕜 = ℝ` or `ℂ`. For finite
measures `ρ` on `γ` and `σ` on `δ`, the **amplified symbol** of `M ∈ L^∞(μ ⊗ ν)` is

`M_{ρ,σ}((x, i), (y, j)) = M(x, y)`,

a class in `L^∞((μ ⊗ ρ) ⊗ (ν ⊗ σ))` (`TauCeti.amplifySymbol`). Since `(x, i, y, j) ↦ (x, y)`
pushes `(μ ⊗ ρ) ⊗ (ν ⊗ σ)` forward to `ρ(γ) σ(δ) • (μ ⊗ ν)`, the class of `M_{ρ,σ}` depends only
on the class of `M`, and `M ↦ M_{ρ,σ}` is a unital algebra homomorphism which preserves the
essential supremum when `ρ ≠ 0` and `σ ≠ 0` (`TauCeti.norm_amplifySymbol`).

For `m : ℕ` and counting measure on `Fin m` this is the symbol `M_m(x, i, y, j) = M(x, y)` on
`Ω × Fin m`. Identifying `L²(μ ⊗ count)` with the Hilbert sum of `m` copies of `L²(μ)`, an
operator becomes an `m × m` block matrix of operators, and `S_{M_m}` applies `S_M` to every block;
that identification is not made in this file. For `1 ≤ p ≤ ∞` the **completely bounded `S_p`
norm** of the Schur multiplier is

`‖S_M‖_{cb,p} = sup_m ‖S_{M_m}‖_p ∈ [0, ∞]`

(`TauCeti.schurMultiplierCbNorm`), with `‖S_{M_m}‖_p` the `S_p` norm `TauCeti.schurMultiplierNorm`
on `L²(μ ⊗ count) → L²(ν ⊗ count)`; the level `m = 0` is the zero space and contributes `0`.
As a function of the class of `M`, it is unchanged when `M` is changed on a null set.

* `‖S_{M_m}(A)‖_p ≤ ‖S_M‖_{cb,p} ‖A‖_p` for `A` of finite `p`-gauge at every level
  (`TauCeti.schattenGauge_schurMultiplierOperator_amplifySymbol_le`), and
  `‖S_M‖_{cb,p} ≤ c` exactly when `‖S_{M_m}‖_p ≤ c` for every `m`
  (`TauCeti.schurMultiplierCbNorm_le_iff`).
* `M ↦ ‖S_M‖_{cb,p}` is a norm with values in `[0, ∞]` (`TauCeti.schurMultiplierCbNorm_zero`,
  `TauCeti.schurMultiplierCbNorm_smul`, `TauCeti.schurMultiplierCbNorm_add_le`,
  `TauCeti.schurMultiplierCbNorm_eq_zero_iff`), and
  `‖S_{MN}‖_{cb,p} ≤ ‖S_M‖_{cb,p} ‖S_N‖_{cb,p}` in `[0, ∞]` with no exception
  (`TauCeti.schurMultiplierCbNorm_mul_le`).
* At `p = 2` the completely bounded norm is the essential supremum of the symbol,
  `‖S_M‖_{cb,2} = ‖M‖_∞` (`TauCeti.schurMultiplierCbNorm_two`), as is the norm
  (`TauCeti.schurMultiplierNorm_two`): at every level `m ≥ 1`, `‖S_{M_m}‖₂ = ‖M_m‖_∞ = ‖M‖_∞`.
* When `L²(μ) ≠ 0` and `L²(ν) ≠ 0`, the constant symbol `c` has `‖S_c‖_{cb,p} = |c|`
  (`TauCeti.schurMultiplierCbNorm_smul_one`); in particular `‖S_1‖_{cb,p} = 1`
  (`TauCeti.schurMultiplierCbNorm_one`).

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116, Lemma 1.5, for the completely
  bounded norm of a Schur multiplier through amplified symbols, and its value on `S₂`.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp
open scoped ENNReal

namespace TauCeti

variable {α β γ δ 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ} {μ : Measure α} {ν : Measure β}

/-! ### The amplified symbol -/

section Amplify

variable [SFinite ν] (ρ : Measure γ) (σ : Measure δ) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]

/-- The map `((x, i), (y, j)) ↦ (x, y)` pushes `(μ ⊗ ρ) ⊗ (ν ⊗ σ)` forward to
`ρ(γ) σ(δ) • (μ ⊗ ν)`. -/
private theorem map_prodMap_fst_fst :
    ((μ.prod ρ).prod (ν.prod σ)).map (Prod.map Prod.fst Prod.fst) =
      (ρ Set.univ * σ Set.univ) • μ.prod ν := by
  rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst, Measure.map_fst_prod,
    Measure.map_fst_prod, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

private theorem measure_univ_mul_measure_univ_ne_top : ρ Set.univ * σ Set.univ ≠ ∞ :=
  ENNReal.mul_ne_top (measure_ne_top ρ _) (measure_ne_top σ _)

omit [SFinite ν] [IsFiniteMeasure ρ] [IsFiniteMeasure σ] in
private theorem aemeasurable_prodMap_fst_fst :
    AEMeasurable (Prod.map Prod.fst Prod.fst : (α × γ) × β × δ → α × β)
      ((μ.prod ρ).prod (ν.prod σ)) :=
  (measurable_fst.prodMap measurable_fst).aemeasurable

private theorem quasiMeasurePreserving_prodMap_fst_fst :
    QuasiMeasurePreserving (Prod.map Prod.fst Prod.fst)
      ((μ.prod ρ).prod (ν.prod σ)) (μ.prod ν) :=
  .of_map_le_smul (aemeasurable_prodMap_fst_fst ρ σ) (map_prodMap_fst_fst ρ σ).le

/-- The **amplified symbol** `M_{ρ,σ}((x, i), (y, j)) = M(x, y)` of `M ∈ L^∞(μ ⊗ ν)`, for finite
measures `ρ` and `σ`, as a unital algebra homomorphism
`L^∞(μ ⊗ ν) → L^∞((μ ⊗ ρ) ⊗ (ν ⊗ σ))` (`TauCeti.coeFn_amplifySymbol`). -/
def amplifySymbol :
    Lp 𝕜 ∞ (μ.prod ν) →ₐ[𝕜] Lp 𝕜 ∞ ((μ.prod ρ).prod (ν.prod σ)) :=
  AlgHom.ofLinearMap
    (Lp.compOfMapLeSmul 𝕜 (aemeasurable_prodMap_fst_fst ρ σ)
      (measure_univ_mul_measure_univ_ne_top ρ σ) (map_prodMap_fst_fst ρ σ).le).toLinearMap
    (Lp.ext <| by
      filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := 𝕜) (aemeasurable_prodMap_fst_fst ρ σ)
          (measure_univ_mul_measure_univ_ne_top ρ σ) (map_prodMap_fst_fst ρ σ).le
          (1 : Lp 𝕜 ∞ (μ.prod ν)), coeFn_one (E := 𝕜),
        (quasiMeasurePreserving_prodMap_fst_fst ρ σ).ae_eq_comp
          (coeFn_one (E := 𝕜) (μ := μ.prod ν))] with q h₁ h₂ h₃
      simp only [ContinuousLinearMap.coe_coe, Function.comp_apply, Pi.one_apply] at h₁ h₂ h₃ ⊢
      rw [h₁, h₂, ← h₃])
    (fun M N ↦ Lp.ext <| by
      have h := Lp.coeFn_compOfMapLeSmul (𝕜 := 𝕜) (E := 𝕜) (p := ∞)
        (aemeasurable_prodMap_fst_fst (μ := μ) (ν := ν) ρ σ)
        (measure_univ_mul_measure_univ_ne_top ρ σ) (map_prodMap_fst_fst ρ σ).le
      filter_upwards [h (M * N), h M, h N, coeFn_mul (R := 𝕜) _ _,
        (quasiMeasurePreserving_prodMap_fst_fst ρ σ).ae_eq_comp (coeFn_mul M N)]
        with q h₁ h₂ h₃ h₄ h₅
      simp only [ContinuousLinearMap.coe_coe, Function.comp_apply, Pi.mul_apply] at h₁ h₂ h₃ h₄ h₅ ⊢
      rw [h₁, h₄, h₂, h₃, h₅])

private theorem amplifySymbol_apply (M : Lp 𝕜 ∞ (μ.prod ν)) :
    amplifySymbol ρ σ M = Lp.compOfMapLeSmul 𝕜 (aemeasurable_prodMap_fst_fst ρ σ)
      (measure_univ_mul_measure_univ_ne_top ρ σ) (map_prodMap_fst_fst ρ σ).le M :=
  (rfl)

/-- **The defining property of the amplified symbol.**
`M_{ρ,σ}((x, i), (y, j)) = M(x, y)` almost everywhere. -/
theorem coeFn_amplifySymbol (M : Lp 𝕜 ∞ (μ.prod ν)) :
    amplifySymbol ρ σ M =ᵐ[(μ.prod ρ).prod (ν.prod σ)] fun q ↦ M (q.1.1, q.2.1) := by
  rw [amplifySymbol_apply]
  exact Lp.coeFn_compOfMapLeSmul _ _ _ M

/-- Amplifying a symbol does not increase its essential supremum. -/
theorem norm_amplifySymbol_le (M : Lp 𝕜 ∞ (μ.prod ν)) : ‖amplifySymbol ρ σ M‖ ≤ ‖M‖ := by
  rw [amplifySymbol_apply]
  simpa using Lp.norm_compOfMapLeSmul_le (𝕜 := 𝕜) (aemeasurable_prodMap_fst_fst ρ σ)
    (measure_univ_mul_measure_univ_ne_top ρ σ) (map_prodMap_fst_fst ρ σ).le M

/-- **The amplified symbol has the same essential supremum**, `‖M_{ρ,σ}‖_∞ = ‖M‖_∞`, when
`ρ ≠ 0` and `σ ≠ 0`. -/
@[simp]
theorem norm_amplifySymbol [NeZero ρ] [NeZero σ] (M : Lp 𝕜 ∞ (μ.prod ν)) :
    ‖amplifySymbol ρ σ M‖ = ‖M‖ := by
  rw [amplifySymbol_apply]
  simpa using Lp.norm_compOfMapLeSmul (𝕜 := 𝕜) (aemeasurable_prodMap_fst_fst ρ σ)
    (mul_ne_zero (NeZero.ne (ρ Set.univ)) (NeZero.ne (σ Set.univ)))
    (measure_univ_mul_measure_univ_ne_top ρ σ) (map_prodMap_fst_fst ρ σ) M

@[simp]
theorem enorm_amplifySymbol [NeZero ρ] [NeZero σ] (M : Lp 𝕜 ∞ (μ.prod ν)) :
    ‖amplifySymbol ρ σ M‖ₑ = ‖M‖ₑ := by
  rw [← ofReal_norm, norm_amplifySymbol, ofReal_norm]

end Amplify

/-! ### The completely bounded norm -/

variable [SigmaFinite μ] [SigmaFinite ν] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The **completely bounded `S_p` norm** `‖S_M‖_{cb,p} ∈ [0, ∞]` of the Schur multiplier with
symbol `M`: the supremum over `m` of the `S_p` norms of the Schur multipliers of the amplified
symbols `M_m((x, i), (y, j)) = M(x, y)` on `Ω × Fin m`, with counting measure on `Fin m`. -/
def schurMultiplierCbNorm (M : Lp 𝕜 ∞ (μ.prod ν)) : ℝ≥0∞ :=
  ⨆ m : ℕ, schurMultiplierNorm p
    (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M)

theorem schurMultiplierCbNorm_def (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p M = ⨆ m : ℕ, schurMultiplierNorm p
      (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M) :=
  (rfl)

variable {p}

/-- Every level is bounded by the completely bounded norm: `‖S_{M_m}‖_p ≤ ‖S_M‖_{cb,p}`. -/
theorem schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm (M : Lp 𝕜 ∞ (μ.prod ν))
    (m : ℕ) :
    schurMultiplierNorm p
        (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M) ≤
      schurMultiplierCbNorm p M :=
  le_iSup (fun m : ℕ ↦ schurMultiplierNorm p
    (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M)) m

/-- `‖S_M‖_{cb,p} ≤ c` exactly when `‖S_{M_m}‖_p ≤ c` at every level `m`. -/
theorem schurMultiplierCbNorm_le_iff {M : Lp 𝕜 ∞ (μ.prod ν)} {c : ℝ≥0∞} :
    schurMultiplierCbNorm p M ≤ c ↔ ∀ m : ℕ, schurMultiplierNorm p
      (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M) ≤ c :=
  iSup_le_iff

/-- **The defining bound.** At every level `m`, `‖S_{M_m}(A)‖_p ≤ ‖S_M‖_{cb,p} ‖A‖_p` for `A` of
finite `p`-gauge. -/
theorem schattenGauge_schurMultiplierOperator_amplifySymbol_le (M : Lp 𝕜 ∞ (μ.prod ν)) {m : ℕ}
    {A : SchattenClass 𝕜 2 (Lp 𝕜 2 (ν.prod (Measure.count : Measure (Fin m))))
      (Lp 𝕜 2 (μ.prod (Measure.count : Measure (Fin m))))}
    (hA : schattenGauge p A.toContinuousLinearMap ≠ ∞) :
    schattenGauge p (schurMultiplierOperator
        (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M)
        A).toContinuousLinearMap ≤
      schurMultiplierCbNorm p M * schattenGauge p A.toContinuousLinearMap :=
  (schattenGauge_schurMultiplierOperator_le _ hA).trans <|
    mul_le_mul_left (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm M m) _

@[simp]
theorem schurMultiplierCbNorm_zero : schurMultiplierCbNorm p (0 : Lp 𝕜 ∞ (μ.prod ν)) = 0 := by
  simp [schurMultiplierCbNorm_def]

theorem schurMultiplierCbNorm_smul (c : 𝕜) (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p (c • M) = ‖c‖ₑ * schurMultiplierCbNorm p M := by
  simp_rw [schurMultiplierCbNorm_def, map_smul, schurMultiplierNorm_smul, ENNReal.mul_iSup]

@[simp]
theorem schurMultiplierCbNorm_neg (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p (-M) = schurMultiplierCbNorm p M := by
  simp_rw [schurMultiplierCbNorm_def, map_neg, schurMultiplierNorm_neg]

theorem schurMultiplierCbNorm_add_le (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p (M + N) ≤ schurMultiplierCbNorm p M + schurMultiplierCbNorm p N :=
  schurMultiplierCbNorm_le_iff.2 fun m ↦ by
    rw [map_add]
    exact (schurMultiplierNorm_add_le _ _).trans <| add_le_add
      (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm M m)
      (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm N m)

/-- **Definiteness.** `‖S_M‖_{cb,p} = 0` only for `M = 0`: already the level `m = 1` vanishes only
for `M = 0`, since amplification preserves the essential supremum. -/
@[simp]
theorem schurMultiplierCbNorm_eq_zero_iff {M : Lp 𝕜 ∞ (μ.prod ν)} :
    schurMultiplierCbNorm p M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ schurMultiplierCbNorm_zero⟩
  have h₁ := nonpos_iff_eq_zero.1 <|
    (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm M 1).trans_eq h
  rw [schurMultiplierNorm_eq_zero_iff, ← norm_eq_zero, norm_amplifySymbol, norm_eq_zero] at h₁
  exact h₁

/-- **Products of symbols.** `‖S_{MN}‖_{cb,p} ≤ ‖S_M‖_{cb,p} ‖S_N‖_{cb,p}`, read in `[0, ∞]` with
no exception. -/
theorem schurMultiplierCbNorm_mul_le (M N : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p (M * N) ≤ schurMultiplierCbNorm p M * schurMultiplierCbNorm p N :=
  schurMultiplierCbNorm_le_iff.2 fun m ↦ by
    rw [map_mul]
    exact (schurMultiplierNorm_mul_le _ _).trans <| mul_le_mul'
      (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm M m)
      (schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm N m)

/-- **The Hilbert–Schmidt endpoint.** `‖S_M‖_{cb,2} = ‖M‖_∞`: at every level `m ≥ 1`,
`‖S_{M_m}‖₂ = ‖M_m‖_∞ = ‖M‖_∞`. -/
@[simp]
theorem schurMultiplierCbNorm_two (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm 2 M = ‖M‖ₑ := by
  refine le_antisymm (schurMultiplierCbNorm_le_iff.2 fun m ↦ ?_) ?_
  · rw [schurMultiplierNorm_two, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_amplifySymbol_le _ _ M)
  · simpa using schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm (p := 2) M 1

omit [SigmaFinite μ] in
/-- If `L²(μ) ≠ 0`, then `L²(μ ⊗ ρ) ≠ 0` for every finite measure `ρ ≠ 0`. -/
private theorem nontrivial_Lp_two_prod (ρ : Measure γ) [IsFiniteMeasure ρ] [NeZero ρ]
    [Nontrivial (Lp 𝕜 2 μ)] : Nontrivial (Lp 𝕜 2 (μ.prod ρ)) := by
  obtain ⟨h𝕜, s, hs, hμs₀, hμs⟩ :=
    (nontrivial_Lp_iff (E := 𝕜) (p := 2) (μ := μ) ENNReal.ofNat_ne_top).1 inferInstance
  refine (nontrivial_Lp_iff (p := 2) ENNReal.ofNat_ne_top).2
    ⟨h𝕜, s ×ˢ Set.univ, hs.prod .univ, ?_, ?_⟩
  · rw [Measure.prod_prod]
    exact mul_ne_zero hμs₀ (NeZero.ne _)
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hμs (measure_ne_top ρ _)

/-- **The identity multiplier.** When `L²(μ) ≠ 0` and `L²(ν) ≠ 0`, `‖S_1‖_{cb,p} = 1`. -/
@[simp]
theorem schurMultiplierCbNorm_one [Nontrivial (Lp 𝕜 2 μ)] [Nontrivial (Lp 𝕜 2 ν)] :
    schurMultiplierCbNorm p (1 : Lp 𝕜 ∞ (μ.prod ν)) = 1 := by
  refine le_antisymm (schurMultiplierCbNorm_le_iff.2 fun m ↦ ?_) ?_
  · rw [map_one, schurMultiplierNorm_def, schurMultiplierOperator_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.coe_id]
    exact schattenMapNorm_id_le
  · have := nontrivial_Lp_two_prod (𝕜 := 𝕜) (μ := μ) (Measure.count : Measure (Fin 1))
    have := nontrivial_Lp_two_prod (𝕜 := 𝕜) (μ := ν) (Measure.count : Measure (Fin 1))
    simpa using schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm (p := p)
      (1 : Lp 𝕜 ∞ (μ.prod ν)) 1

/-- **The constant symbol.** When `L²(μ) ≠ 0` and `L²(ν) ≠ 0`, the Schur multiplier with the
constant symbol `c` has `‖S_c‖_{cb,p} = |c|`. -/
theorem schurMultiplierCbNorm_smul_one [Nontrivial (Lp 𝕜 2 μ)] [Nontrivial (Lp 𝕜 2 ν)] (c : 𝕜) :
    schurMultiplierCbNorm p (c • (1 : Lp 𝕜 ∞ (μ.prod ν))) = ‖c‖ₑ := by
  rw [schurMultiplierCbNorm_smul, schurMultiplierCbNorm_one, mul_one]

end TauCeti
