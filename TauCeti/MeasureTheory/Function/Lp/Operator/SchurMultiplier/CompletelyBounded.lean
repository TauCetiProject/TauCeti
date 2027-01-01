/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Block
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Norm
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The completely bounded norm of a Schur multiplier

Let `μ` and `ν` be σ-finite measures on `α` and `β`, with scalars `𝕜 = ℝ` or `ℂ`. For s-finite
measures `ρ` on `γ` and `σ` on `δ`, such as counting measure on `Fin m` or on `ℕ`, the
**amplified symbol** of `M ∈ L^∞(μ ⊗ ν)` is

`M_{ρ,σ}((x, i), (y, j)) = M(x, y)`,

a class in `L^∞((μ ⊗ ρ) ⊗ (ν ⊗ σ))` (`TauCeti.amplifySymbol`). Since `(x, i, y, j) ↦ (x, y)`
pushes `(μ ⊗ ρ) ⊗ (ν ⊗ σ)` forward to `ρ(γ) σ(δ) • (μ ⊗ ν)`
(`MeasureTheory.Measure.map_prodMap_fst_fst`), possibly with `ρ(γ) σ(δ) = ∞`, the class of
`M_{ρ,σ}` depends only on the class of `M`, and `M ↦ M_{ρ,σ}` is a unital algebra homomorphism
which preserves the essential supremum when `ρ ≠ 0` and `σ ≠ 0` (`TauCeti.norm_amplifySymbol`).

For `m : ℕ` and counting measure on `Fin m` this is the symbol `M_m(x, i, y, j) = M(x, y)` on
`Ω × Fin m`. For `1 ≤ p ≤ ∞` the **completely bounded `S_p` norm** of the Schur multiplier is

`‖S_M‖_{cb,p} = sup_m ‖S_{M_m}‖_p ∈ [0, ∞]`

(`TauCeti.schurMultiplierCbNorm`), with `‖S_{M_m}‖_p` the `S_p` norm `TauCeti.schurMultiplierNorm`
on `S_p(L²(ν ⊗ count), L²(μ ⊗ count))`; the level `m = 0` is the zero space and contributes `0`.
As a function of the class of `M`, it is unchanged when `M` is changed on a null set.

* `‖S_{M_m}(A)‖_p ≤ ‖S_M‖_{cb,p} ‖A‖_p` for `A` of finite `p`-gauge at every level
  (`TauCeti.schattenGauge_schurMultiplierOperator_amplifySymbol_le`), and
  `‖S_M‖_{cb,p} ≤ c` exactly when `‖S_{M_m}‖_p ≤ c` for every `m`
  (`TauCeti.schurMultiplierCbNorm_le_iff`).
* `M ↦ ‖S_M‖_{cb,p}` is a norm with values in `[0, ∞]` (`TauCeti.schurMultiplierCbNorm_zero`,
  `TauCeti.schurMultiplierCbNorm_smul`, `TauCeti.schurMultiplierCbNorm_add_le`,
  `TauCeti.schurMultiplierCbNorm_eq_zero_iff`), and
  `‖S_{MN}‖_{cb,p} ≤ ‖S_M‖_{cb,p} ‖S_N‖_{cb,p}` in `[0, ∞]` with no exception
  (`TauCeti.schurMultiplierCbNorm_mul_le`). An elementary symbol `(x, y) ↦ f x * g y` has
  `‖S_{f ⊗ g}‖_{cb,p} ≤ ‖f‖_∞ ‖g‖_∞` (`MeasureTheory.Lp.schurMultiplierCbNorm_prodMul_le`).
* Identifying `L²(μ ⊗ count)` with the Hilbert sum `L²(μ)^ι` for a finite type `ι`
  (`TauCeti.SchattenClass.prodCountCompCompₗ`), an operator becomes an `ι × ι` block matrix of
  operators, and `S_{M_ι}` applies `S_M` to every block
  (`TauCeti.block_prodCountCompCompₗ_schurMultiplierOperator_amplifySymbol`): it is the
  amplification `S_M^{(ι)}` (`TauCeti.SchattenClass.amplify`) up to this unitary change of
  variables (`TauCeti.prodCountCompCompₗ_comp_schurMultiplierOperator_amplifySymbol`). Hence
  `‖S_{M_ι}‖_p = ‖S_M^{(ι)}‖_p` (`TauCeti.schurMultiplierNorm_amplifySymbol`), the completely
  bounded norm of the Schur multiplier is that of the map `S_M` on `S₂`,
  `‖S_M‖_{cb,p} = TauCeti.schattenMapCbNorm p S_M`
  (`TauCeti.schurMultiplierCbNorm_eq_schattenMapCbNorm`), the levels `m ↦ ‖S_{M_m}‖_p` are
  nondecreasing (`TauCeti.monotone_schurMultiplierNorm_amplifySymbol`), and
  `‖S_M‖_p ≤ ‖S_M‖_{cb,p}` (`TauCeti.schurMultiplierNorm_le_schurMultiplierCbNorm`).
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

variable [SFinite ν] (ρ : Measure γ) (σ : Measure δ) [SFinite ρ] [SFinite σ]

/-- The **amplified symbol** `M_{ρ,σ}((x, i), (y, j)) = M(x, y)` of `M ∈ L^∞(μ ⊗ ν)`, for s-finite
measures `ρ` and `σ`, as a unital algebra homomorphism
`L^∞(μ ⊗ ν) → L^∞((μ ⊗ ρ) ⊗ (ν ⊗ σ))` (`TauCeti.coeFn_amplifySymbol`). -/
def amplifySymbol :
    Lp 𝕜 ∞ (μ.prod ν) →ₐ[𝕜] Lp 𝕜 ∞ ((μ.prod ρ).prod (ν.prod σ)) :=
  AlgHom.ofLinearMap
    (Lp.compQuasiMeasurePreservingTop 𝕜
      (Measure.quasiMeasurePreserving_prodMap_fst_fst μ ν ρ σ)).toLinearMap
    (Lp.ext <| by
      have hf := Measure.quasiMeasurePreserving_prodMap_fst_fst μ ν ρ σ
      filter_upwards [Lp.coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) hf (1 : Lp 𝕜 ∞ (μ.prod ν)),
        coeFn_one (E := 𝕜),
        hf.ae_eq_comp (coeFn_one (E := 𝕜) (μ := μ.prod ν))] with q h₁ h₂ h₃
      simp only [ContinuousLinearMap.coe_coe, Function.comp_apply, Pi.one_apply] at h₁ h₂ h₃ ⊢
      rw [h₁, h₂, ← h₃])
    (fun M N ↦ Lp.ext <| by
      have hf := Measure.quasiMeasurePreserving_prodMap_fst_fst μ ν ρ σ
      have h := Lp.coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) (E := 𝕜) hf
      filter_upwards [h (M * N), h M, h N, coeFn_mul (R := 𝕜) _ _,
        hf.ae_eq_comp (coeFn_mul M N)] with q h₁ h₂ h₃ h₄ h₅
      simp only [ContinuousLinearMap.coe_coe, Function.comp_apply, Pi.mul_apply] at h₁ h₂ h₃ h₄ h₅ ⊢
      rw [h₁, h₄, h₂, h₃, h₅])

private theorem amplifySymbol_apply (M : Lp 𝕜 ∞ (μ.prod ν)) :
    amplifySymbol ρ σ M = Lp.compQuasiMeasurePreservingTop 𝕜
      (Measure.quasiMeasurePreserving_prodMap_fst_fst μ ν ρ σ) M :=
  (rfl)

/-- **The defining property of the amplified symbol.**
`M_{ρ,σ}((x, i), (y, j)) = M(x, y)` almost everywhere. -/
theorem coeFn_amplifySymbol (M : Lp 𝕜 ∞ (μ.prod ν)) :
    amplifySymbol ρ σ M =ᵐ[(μ.prod ρ).prod (ν.prod σ)] fun q ↦ M (q.1.1, q.2.1) := by
  rw [amplifySymbol_apply]
  exact Lp.coeFn_compQuasiMeasurePreservingTop _ M

/-- Amplifying a symbol does not increase its essential supremum. -/
theorem norm_amplifySymbol_le (M : Lp 𝕜 ∞ (μ.prod ν)) : ‖amplifySymbol ρ σ M‖ ≤ ‖M‖ := by
  rw [amplifySymbol_apply]
  exact Lp.norm_compQuasiMeasurePreservingTop_le _ M

/-- **The amplified symbol has the same essential supremum**, `‖M_{ρ,σ}‖_∞ = ‖M‖_∞`, when
`ρ ≠ 0` and `σ ≠ 0`. -/
@[simp]
theorem norm_amplifySymbol [NeZero ρ] [NeZero σ] (M : Lp 𝕜 ∞ (μ.prod ν)) :
    ‖amplifySymbol ρ σ M‖ = ‖M‖ := by
  rw [amplifySymbol_apply]
  exact Lp.norm_compQuasiMeasurePreservingTop _
    (mul_ne_zero (NeZero.ne (ρ Set.univ)) (NeZero.ne (σ Set.univ)))
    (Measure.map_prodMap_fst_fst μ ν ρ σ) M

@[simp]
theorem enorm_amplifySymbol [NeZero ρ] [NeZero σ] (M : Lp 𝕜 ∞ (μ.prod ν)) :
    ‖amplifySymbol ρ σ M‖ₑ = ‖M‖ₑ := by
  rw [← ofReal_norm, norm_amplifySymbol, ofReal_norm]

/-- **Amplification of an elementary symbol.** The amplified symbol of `(x, y) ↦ f x * g y` is
`((x, i), (y, j)) ↦ f x * g y`, the elementary symbol of `f ∘ fst` and `g ∘ fst`. -/
theorem amplifySymbol_prodMul (f : Lp 𝕜 ∞ μ) (g : Lp 𝕜 ∞ ν) :
    amplifySymbol ρ σ (prodMul f g) =
      prodMul (Lp.compQuasiMeasurePreservingTop 𝕜 Measure.quasiMeasurePreserving_fst f)
        (Lp.compQuasiMeasurePreservingTop 𝕜 Measure.quasiMeasurePreserving_fst g) := by
  refine Lp.ext ?_
  have hf : QuasiMeasurePreserving Prod.fst (μ.prod ρ) μ := Measure.quasiMeasurePreserving_fst
  have hg : QuasiMeasurePreserving Prod.fst (ν.prod σ) ν := Measure.quasiMeasurePreserving_fst
  filter_upwards [coeFn_amplifySymbol ρ σ (prodMul f g),
    (Measure.quasiMeasurePreserving_prodMap_fst_fst μ ν ρ σ).ae (coeFn_prodMul f g),
    coeFn_prodMul (Lp.compQuasiMeasurePreservingTop 𝕜 hf f)
      (Lp.compQuasiMeasurePreservingTop 𝕜 hg g),
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) hf f),
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_compQuasiMeasurePreservingTop (𝕜 := 𝕜) hg g)]
    with q h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₃, h₄, h₅]
  exact h₂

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

/-- **Elementary symbols.** For `f ∈ L^∞(μ)` and `g ∈ L^∞(ν)`, the Schur multiplier with symbol
`(x, y) ↦ f x * g y` has `‖S_{f ⊗ g}‖_{cb,p} ≤ ‖f‖_∞ ‖g‖_∞` for every `p`. -/
theorem _root_.MeasureTheory.Lp.schurMultiplierCbNorm_prodMul_le (f : Lp 𝕜 ∞ μ)
    (g : Lp 𝕜 ∞ ν) : schurMultiplierCbNorm p (prodMul f g) ≤ ‖f‖ₑ * ‖g‖ₑ :=
  schurMultiplierCbNorm_le_iff.2 fun m ↦ by
    rw [amplifySymbol_prodMul]
    refine (schurMultiplierNorm_prodMul_le _ _).trans (mul_le_mul' ?_ ?_) <;>
    · rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Lp.norm_compQuasiMeasurePreservingTop_le _ _)

/-- **The Hilbert–Schmidt endpoint.** `‖S_M‖_{cb,2} = ‖M‖_∞`: at every level `m ≥ 1`,
`‖S_{M_m}‖₂ = ‖M_m‖_∞ = ‖M‖_∞`. -/
@[simp]
theorem schurMultiplierCbNorm_two (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm 2 M = ‖M‖ₑ := by
  refine le_antisymm (schurMultiplierCbNorm_le_iff.2 fun m ↦ ?_) ?_
  · rw [schurMultiplierNorm_two, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_amplifySymbol_le _ _ M)
  · simpa using schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm (p := 2) M 1

/-- **The identity multiplier.** When `L²(μ) ≠ 0` and `L²(ν) ≠ 0`, `‖S_1‖_{cb,p} = 1`. -/
@[simp]
theorem schurMultiplierCbNorm_one [Nontrivial (Lp 𝕜 2 μ)] [Nontrivial (Lp 𝕜 2 ν)] :
    schurMultiplierCbNorm p (1 : Lp 𝕜 ∞ (μ.prod ν)) = 1 := by
  refine le_antisymm (schurMultiplierCbNorm_le_iff.2 fun m ↦ ?_) ?_
  · rw [map_one, schurMultiplierNorm_def, schurMultiplierOperator_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.coe_id]
    exact schattenMapNorm_id_le
  · have : Nontrivial (Lp 𝕜 2 (Measure.count : Measure (Fin 1))) :=
      (nontrivial_Lp_iff (p := 2) ENNReal.ofNat_ne_top).2
        ⟨inferInstance, .univ, .univ, by simp, by simp⟩
    have := nontrivial_Lp_prod (E := 𝕜) (p := 2) (μ := μ) (ν := Measure.count (α := Fin 1))
      ENNReal.ofNat_ne_top
    have := nontrivial_Lp_prod (E := 𝕜) (p := 2) (μ := ν) (ν := Measure.count (α := Fin 1))
      ENNReal.ofNat_ne_top
    simpa using schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm (p := p)
      (1 : Lp 𝕜 ∞ (μ.prod ν)) 1

/-- **The constant symbol.** When `L²(μ) ≠ 0` and `L²(ν) ≠ 0`, the Schur multiplier with the
constant symbol `c` has `‖S_c‖_{cb,p} = |c|`. -/
theorem schurMultiplierCbNorm_smul_one [Nontrivial (Lp 𝕜 2 μ)] [Nontrivial (Lp 𝕜 2 ν)] (c : 𝕜) :
    schurMultiplierCbNorm p (c • (1 : Lp 𝕜 ∞ (μ.prod ν))) = ‖c‖ₑ := by
  rw [schurMultiplierCbNorm_smul, schurMultiplierCbNorm_one, mul_one]

/-! ### Amplified symbols and amplified Schur multipliers -/

section Amplification

open SchattenClass

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **Blocks of an amplified Schur multiplier.** Under `L²(μ ⊗ count) ≅ L²(μ)^ι`, the `(i, j)`
block of `S_{M_ι}(A)` is `S_M` applied to the `(i, j)` block of `A`. -/
theorem block_prodCountCompCompₗ_schurMultiplierOperator_amplifySymbol
    (M : Lp 𝕜 ∞ (μ.prod ν))
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)))
      (Lp 𝕜 2 (μ.prod (Measure.count : Measure ι)))) (i j : ι) :
    block i j (prodCountCompCompₗ μ ν ι (schurMultiplierOperator
        (amplifySymbol (Measure.count : Measure ι) (Measure.count : Measure ι) M) A)) =
      schurMultiplierOperator M (block i j (prodCountCompCompₗ μ ν ι A)) := by
  have hqmp : QuasiMeasurePreserving (fun q : α × β ↦ ((q.1, i), (q.2, j))) (μ.prod ν)
      ((μ.prod (Measure.count : Measure ι)).prod (ν.prod (Measure.count : Measure ι))) :=
    (quasiMeasurePreserving_prodMk_right_count μ i).prodMap
      (quasiMeasurePreserving_prodMk_right_count ν j)
  refine kernel_injective (Lp.ext ?_)
  filter_upwards [kernel_block_prodCountCompCompₗ (schurMultiplierOperator
      (amplifySymbol (Measure.count : Measure ι) (Measure.count : Measure ι) M) A) i j,
    hqmp.ae_eq_comp (kernel_schurMultiplierOperator_ae
      (amplifySymbol (Measure.count : Measure ι) (Measure.count : Measure ι) M) A),
    hqmp.ae_eq_comp (coeFn_amplifySymbol (𝕜 := 𝕜) (Measure.count : Measure ι)
      (Measure.count : Measure ι) M),
    kernel_schurMultiplierOperator_ae M _, kernel_block_prodCountCompCompₗ A i j]
    with q h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₄, h₅]
  simp only [Function.comp_apply] at h₂ h₃
  rw [h₂, h₃]

/-- **The amplified Schur multiplier is the amplification of the Schur multiplier.** Under
`L²(μ ⊗ count) ≅ L²(μ)^ι`, the Schur multiplier `S_{M_ι}` of the amplified symbol becomes the
amplification `S_M^{(ι)}`, `[A_{ij}] ↦ [S_M A_{ij}]`. -/
theorem prodCountCompCompₗ_comp_schurMultiplierOperator_amplifySymbol (M : Lp 𝕜 ∞ (μ.prod ν)) :
    prodCountCompCompₗ μ ν ι ∘ₗ (schurMultiplierOperator
        (amplifySymbol (Measure.count : Measure ι) (Measure.count : Measure ι) M) :
        SchattenClass 𝕜 2 (Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)))
          (Lp 𝕜 2 (μ.prod (Measure.count : Measure ι))) →ₗ[𝕜] _) =
      amplify ι (schurMultiplierOperator M :
        SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →ₗ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) ∘ₗ
        prodCountCompCompₗ μ ν ι :=
  LinearMap.ext fun A ↦ ext_block fun i j ↦ by
    simpa using block_prodCountCompCompₗ_schurMultiplierOperator_amplifySymbol M A i j

/-- **The levels of the completely bounded norm.** `‖S_{M_ι}‖_p = ‖S_M^{(ι)}‖_p`: the Schur
multiplier of the amplified symbol and the amplification of the Schur multiplier have the same
`S_p` norm, since they are conjugate under the unitary `L²(μ ⊗ count) ≅ L²(μ)^ι`. -/
theorem schurMultiplierNorm_amplifySymbol (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p
        (amplifySymbol (Measure.count : Measure ι) (Measure.count : Measure ι) M) =
      schattenMapNorm p (amplify ι (schurMultiplierOperator M : SchattenClass 𝕜 2 (Lp 𝕜 2 ν)
        (Lp 𝕜 2 μ) →ₗ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ))) := by
  have hconj : (schurMultiplierOperator
        (amplifySymbol (Measure.count : Measure ι) (Measure.count : Measure ι) M) :
        SchattenClass 𝕜 2 (Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)))
          (Lp 𝕜 2 (μ.prod (Measure.count : Measure ι))) →ₗ[𝕜] _) =
      compCompₗ ((prodCountEquiv (p := 2) 𝕜 𝕜 μ ι).symm :
          (PiLp 2 fun _ : ι ↦ Lp 𝕜 2 μ) →L[𝕜] Lp 𝕜 2 (μ.prod (Measure.count : Measure ι)))
          (prodCountEquiv (p := 2) 𝕜 𝕜 ν ι :
            Lp 𝕜 2 (ν.prod (Measure.count : Measure ι)) →L[𝕜] PiLp 2 fun _ : ι ↦ Lp 𝕜 2 ν) ∘ₗ
        amplify ι (schurMultiplierOperator M :
          SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →ₗ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) ∘ₗ
        prodCountCompCompₗ μ ν ι := by
    rw [← prodCountCompCompₗ_comp_schurMultiplierOperator_amplifySymbol]
    exact LinearMap.ext fun A ↦ (compCompₗ_symm_prodCountCompCompₗ μ ν ι _).symm
  rw [schurMultiplierNorm_def, hconj, prodCountCompCompₗ_def]
  simpa using schattenMapNorm_compCompₗ_comp_comp_compCompₗ (p := p)
    (prodCountEquiv (p := 2) 𝕜 𝕜 μ ι).symm
    (prodCountEquiv (p := 2) 𝕜 𝕜 ν ι).symm
    (prodCountEquiv (p := 2) 𝕜 𝕜 μ ι).symm
    (prodCountEquiv (p := 2) 𝕜 𝕜 ν ι).symm
    (amplify ι (schurMultiplierOperator M :
      SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →ₗ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)))

/-- **The completely bounded norm of a Schur multiplier is the completely bounded norm of the
map `S_M`**: `‖S_M‖_{cb,p} = sup_m ‖S_{M_m}‖_p = sup_m ‖S_M^{(m)}‖_p`. -/
theorem schurMultiplierCbNorm_eq_schattenMapCbNorm (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierCbNorm p M = schattenMapCbNorm p (schurMultiplierOperator M :
      SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) →ₗ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) := by
  refine le_antisymm (schurMultiplierCbNorm_le_iff.2 fun m ↦ ?_)
    (schattenMapCbNorm_le_iff.2 fun m ↦ ?_)
  · rw [schurMultiplierNorm_amplifySymbol]
    exact schattenMapNorm_amplify_le_schattenMapCbNorm _
  · rw [← schurMultiplierNorm_amplifySymbol]
    exact schurMultiplierNorm_amplifySymbol_le_schurMultiplierCbNorm M m

/-- The levels `m ↦ ‖S_{M_m}‖_p` of the completely bounded norm are nondecreasing. -/
theorem monotone_schurMultiplierNorm_amplifySymbol (M : Lp 𝕜 ∞ (μ.prod ν)) :
    Monotone fun m : ℕ ↦ schurMultiplierNorm p
      (amplifySymbol (Measure.count : Measure (Fin m)) (Measure.count : Measure (Fin m)) M) := by
  simp_rw [schurMultiplierNorm_amplifySymbol]
  exact monotone_schattenMapNorm_amplify _

/-- `‖S_M‖_p ≤ ‖S_M‖_{cb,p}`. -/
theorem schurMultiplierNorm_le_schurMultiplierCbNorm (M : Lp 𝕜 ∞ (μ.prod ν)) :
    schurMultiplierNorm p M ≤ schurMultiplierCbNorm p M := by
  rw [schurMultiplierCbNorm_eq_schattenMapCbNorm, schurMultiplierNorm_def]
  exact schattenMapNorm_le_schattenMapCbNorm _

end Amplification

end TauCeti
