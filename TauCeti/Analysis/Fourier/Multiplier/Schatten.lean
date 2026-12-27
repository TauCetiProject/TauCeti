/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Norm
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.Analysis.Fourier.Multiplier.L2
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.Normed.Operator.HomogeneousBound
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Extension

/-!
# Fourier multipliers on Schatten-valued `Lᵖ`

For `k ≥ 1` let `F_k` be the space of `k × k` complex matrices with the Frobenius inner product.
A bounded scalar symbol `m ∈ L^∞(V)` acts entrywise on `L²(V; F_k)` by the Fourier multiplier
`T_m^{(k)} = MeasureTheory.Lp.fourierMultiplierCLM F_k m`. Measure a matrix-valued function by
its norm in `Lᵖ(V; S_p^k)`,

`‖f‖_{Lᵖ(S_p^k)} = (∫ ‖f(x)‖_{S_p^k}^p dx)^{1/p}`

(`TauCeti.lpSchattenNorm`), where `‖·‖_{S_p^k}` is the Schatten `p`-norm of the matrix acting
on `ℂ^k`. The *level-`k` norm* `‖T_m^{(k)}‖_p` is the supremum of `‖T_m^{(k)} f‖_{Lᵖ(S_p^k)}` over
the square-integrable `f` with `‖f‖_{Lᵖ(S_p^k)} ≤ 1` (`TauCeti.fourierMultiplierLevelNorm`), and
the *completely bounded norm* `‖T_m‖_{cb,p}` is the supremum of the level norms over all `k`
(`TauCeti.fourierMultiplierCbNorm`). Completely bounded Fourier multipliers are the Fourier side
of Fourier–Schur transference.

At level one the Schatten norm of a `1 × 1` matrix is the modulus of its entry
(`TauCeti.lpSchattenNorm_fin_one_eq_eLpNorm`), and for `1 ≤ p < ∞` the level-one norm is the
scalar Fourier multiplier norm of `m` on Bochner `Lᵖ(V; ℂ)`
(`TauCeti.fourierMultiplierLevelNorm_one_eq_fourierMultiplierNorm`). The proof passes through the
comparison of `L²` multipliers with Bochner multiplier bounds on Hilbert-space fibres
(`TauCeti.fourierMultiplierNorm_smul_id_eq_iSup`), applied to the fibre of `1 × 1` matrices.
Consequently the scalar multiplier norm is at most the completely bounded norm
(`TauCeti.fourierMultiplierNorm_le_fourierMultiplierCbNorm`).

On the Schatten classes `S_p(K, H)` of operators between Hilbert spaces, Fourier multiplier
bounds on rectangular classes reduce to square ones. For isometries `U : H → H'` and
`W : K → K'`, the map `A ↦ U A W†` embeds `S_p(K, H)` isometrically into `S_p(K', H')` with the
contractive left inverse `B ↦ U† B W`, so the multiplier norm of a scalar symbol on
`L^q(V; S_p(K, H))` is at most its multiplier norm on `L^q(V; S_p(K', H'))`
(`TauCeti.fourierMultiplierNorm_smul_id_schattenClass_le`). With `H' = K' = H ⊕ K` this is the
restriction of multipliers on `S_p(H ⊕ K)` to the upper right corner `S_p(K, H)`.

## References

* M. Caspers and M. de la Salle, *Schur and Fourier multipliers of an amenable group acting on
  non-commutative Lᵖ-spaces*, Trans. Amer. Math. Soc. 367 (2015), 6997–7013.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.3.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The norm `‖f‖_{Lᵖ(S_p^k)} = (∫ ‖f(x)‖_{S_p^k}^p dx)^{1/p}` (the essential supremum at
`p = ∞`) of a square-integrable `k × k`-matrix-valued function, where `‖a‖_{S_p^k}` is the
Schatten `p`-norm of the operator `a.toEuclideanLin` on `ℂ^k`. -/
def lpSchattenNorm {k : ℕ} (f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)) :
    ℝ≥0∞ :=
  eLpNorm (fun x ↦ UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ (Fin k))
    (EuclideanSpace ℂ (Fin k)) p (f x).toEuclideanLin) p volume

/-- Unfolding `TauCeti.lpSchattenNorm`. -/
theorem lpSchattenNorm_def {k : ℕ} (f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)) :
    lpSchattenNorm p f = eLpNorm (fun x ↦ UnitarilyInvariantSeminorm.schatten ℂ
      (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin k)) p (f x).toEuclideanLin) p volume :=
  (rfl)

/-- The `Lᵖ(S_p^k)` norm is absolutely homogeneous. -/
theorem lpSchattenNorm_const_smul {k : ℕ} (c : ℂ)
    (f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)) :
    lpSchattenNorm p (c • f) = ‖c‖ₑ * lpSchattenNorm p f := by
  rw [lpSchattenNorm, lpSchattenNorm, ← eNorm_norm c, ← eLpNorm_const_smul]
  refine eLpNorm_congr_ae ((Lp.coeFn_smul c f).mono fun x hx ↦ ?_)
  simp [hx, map_smul_eq_mul]

/-- The `Lᵖ(S_p^k)` norm is definite. -/
@[simp]
theorem lpSchattenNorm_eq_zero_iff {k : ℕ}
    {f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)} :
    lpSchattenNorm p f = 0 ↔ f = 0 := by
  rw [lpSchattenNorm, eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne',
    Lp.eq_zero_iff_ae_eq_zero]
  exact Filter.eventually_congr (.of_forall fun x ↦ by simp)

/-- The level-`k` norm `‖T_m^{(k)}‖_p` of the Fourier multiplier with symbol `m ∈ L^∞(V)`: the
supremum of `‖T_m f‖_{Lᵖ(S_p^k)}` over the `f ∈ L²(V; F_k)` with `‖f‖_{Lᵖ(S_p^k)} ≤ 1`, where
`T_m` acts entrywise on `k × k` matrices. -/
def fourierMultiplierLevelNorm (k : ℕ) (m : Lp ℂ ∞ (volume : Measure V)) : ℝ≥0∞ :=
  ⨆ (f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)) (_ : lpSchattenNorm p f ≤ 1),
    lpSchattenNorm p (Lp.fourierMultiplierCLM (Matrix (Fin k) (Fin k) ℂ) m f)

/-- Unfolding `TauCeti.fourierMultiplierLevelNorm`. -/
theorem fourierMultiplierLevelNorm_def (k : ℕ) (m : Lp ℂ ∞ (volume : Measure V)) :
    fourierMultiplierLevelNorm p k m =
      ⨆ (f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)) (_ : lpSchattenNorm p f ≤ 1),
        lpSchattenNorm p (Lp.fourierMultiplierCLM (Matrix (Fin k) (Fin k) ℂ) m f) :=
  (rfl)

/-- A bound on the level-`k` norm is a bound on the unit ball of `Lᵖ(S_p^k)`. -/
theorem fourierMultiplierLevelNorm_le_iff {k : ℕ} {m : Lp ℂ ∞ (volume : Measure V)}
    {C : ℝ≥0∞} : fourierMultiplierLevelNorm p k m ≤ C ↔
      ∀ f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V), lpSchattenNorm p f ≤ 1 →
        lpSchattenNorm p (Lp.fourierMultiplierCLM (Matrix (Fin k) (Fin k) ℂ) m f) ≤ C :=
  iSup₂_le_iff

/-- **The level-`k` norm bounds the multiplier.** For every `f ∈ L²(V; F_k)` of finite
`Lᵖ(S_p^k)` norm, `‖T_m f‖_{Lᵖ(S_p^k)} ≤ ‖T_m^{(k)}‖_p ‖f‖_{Lᵖ(S_p^k)}`. -/
theorem lpSchattenNorm_fourierMultiplierCLM_le {k : ℕ} (m : Lp ℂ ∞ (volume : Measure V))
    {f : Lp (Matrix (Fin k) (Fin k) ℂ) 2 (volume : Measure V)} (hf : lpSchattenNorm p f ≠ ∞) :
    lpSchattenNorm p (Lp.fourierMultiplierCLM (Matrix (Fin k) (Fin k) ℂ) m f) ≤
      fourierMultiplierLevelNorm p k m * lpSchattenNorm p f :=
  (Lp.fourierMultiplierCLM (Matrix (Fin k) (Fin k) ℂ) m).toLinearMap.le_mul_of_forall_le_one
    (lpSchattenNorm_const_smul p) (fun _ ↦ (lpSchattenNorm_eq_zero_iff p).1)
    (lpSchattenNorm_const_smul p) ((fourierMultiplierLevelNorm_le_iff p).1 le_rfl) hf

/-- The completely bounded norm `‖T_m‖_{cb,p}` of the Fourier multiplier with symbol
`m ∈ L^∞(V)`: the supremum over all `k` of the level-`k` norms. -/
def fourierMultiplierCbNorm (m : Lp ℂ ∞ (volume : Measure V)) : ℝ≥0∞ :=
  ⨆ k, fourierMultiplierLevelNorm p k m

/-- Unfolding `TauCeti.fourierMultiplierCbNorm`. -/
theorem fourierMultiplierCbNorm_def (m : Lp ℂ ∞ (volume : Measure V)) :
    fourierMultiplierCbNorm p m = ⨆ k, fourierMultiplierLevelNorm p k m :=
  (rfl)

/-- Each level norm is at most the completely bounded norm. -/
theorem fourierMultiplierLevelNorm_le_fourierMultiplierCbNorm (k : ℕ)
    (m : Lp ℂ ∞ (volume : Measure V)) :
    fourierMultiplierLevelNorm p k m ≤ fourierMultiplierCbNorm p m :=
  le_iSup (fun k ↦ fourierMultiplierLevelNorm p k m) k

/-- A bound on the completely bounded norm is a bound on every level norm. -/
theorem fourierMultiplierCbNorm_le_iff {m : Lp ℂ ∞ (volume : Measure V)} {C : ℝ≥0∞} :
    fourierMultiplierCbNorm p m ≤ C ↔ ∀ k, fourierMultiplierLevelNorm p k m ≤ C :=
  iSup_le_iff

/-- At level one the `Lᵖ(S_p^1)` norm is the `Lᵖ` norm for the Frobenius norm, which is the
modulus of the single entry. -/
@[simp]
theorem lpSchattenNorm_fin_one_eq_eLpNorm
    (f : Lp (Matrix (Fin 1) (Fin 1) ℂ) 2 (volume : Measure V)) :
    lpSchattenNorm p f = eLpNorm f p volume := by
  have hE : Module.finrank ℂ (EuclideanSpace ℂ (Fin 1)) = 1 := by simp
  have h (a : Matrix (Fin 1) (Fin 1) ℂ) : UnitarilyInvariantSeminorm.schatten ℂ
      (EuclideanSpace ℂ (Fin 1)) (EuclideanSpace ℂ (Fin 1)) p a.toEuclideanLin = ‖a‖ := by
    rw [UnitarilyInvariantSeminorm.schatten_eq_opNorm_of_finrank_eq_one p hE,
      ← UnitarilyInvariantSeminorm.schatten_eq_opNorm_of_finrank_eq_one 2 hE,
      UnitarilyInvariantSeminorm.schatten_two, Matrix.frobenius_toEuclideanLin]
  simp only [lpSchattenNorm, h]
  exact eLpNorm_norm _ (Lp.aestronglyMeasurable f)

/-- **The level-one norm is the scalar Fourier multiplier norm.** For `1 ≤ p < ∞` and a bounded
symbol `m`, the level-one norm `‖T_m^{(1)}‖_p`, defined through the `L²` multiplier on
`1 × 1`-matrix-valued functions, is the multiplier norm of `m` on Bochner `Lᵖ(V; ℂ)`. -/
theorem fourierMultiplierLevelNorm_one_eq_fourierMultiplierNorm (hp : p ≠ ∞)
    (m : Lp ℂ ∞ (volume : Measure V)) :
    fourierMultiplierLevelNorm p 1 m =
      fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) := by
  -- A `1 × 1` matrix is isometrically its entry.
  let e : Matrix (Fin 1) (Fin 1) ℂ ≃ₗᵢ[ℂ] ℂ :=
    { Matrix.uniqueLinearEquiv with norm_map' := fun a ↦ by simp }
  rw [fourierMultiplierLevelNorm_def, fourierMultiplierNorm_smul_id_congr e,
    fourierMultiplierNorm_smul_id_eq_iSup hp]
  simp only [lpSchattenNorm_fin_one_eq_eLpNorm]
  -- The two sides differ only in the instance path of the topology on matrices: the product
  -- topology and the Frobenius one, which `Matrix.frobeniusNormedAddCommGroup` keeps
  -- definitionally equal by construction.
  rfl

/-- **The completely bounded norm bounds the scalar multiplier norm.** For `1 ≤ p < ∞` and a
bounded symbol `m`, the multiplier norm of `m` on Bochner `Lᵖ(V; ℂ)` is at most
`‖T_m‖_{cb,p}`. -/
theorem fourierMultiplierNorm_le_fourierMultiplierCbNorm (hp : p ≠ ∞)
    (m : Lp ℂ ∞ (volume : Measure V)) :
    fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ ℂ) ≤
      fourierMultiplierCbNorm p m :=
  (fourierMultiplierLevelNorm_one_eq_fourierMultiplierNorm p hp m).symm.trans_le
    (fourierMultiplierLevelNorm_le_fourierMultiplierCbNorm p 1 m)

section Corner

open scoped InnerProduct

variable {p} {H K H' K' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- **Restriction of scalar multipliers to a corner.** For isometries `U : H → H'` and
`W : K → K'`, the map `A ↦ U A W†` embeds `S_p(K, H)` isometrically into `S_p(K', H')`, with the
contractive left inverse `B ↦ U† B W`. Hence for every time exponent `q` the multiplier norm of
a scalar symbol `m` on `L^q(V; S_p(K, H))` is at most its multiplier norm on
`L^q(V; S_p(K', H'))`. For `H' = K' = H ⊕ K` with the two inclusions, this restricts scalar
multipliers on the square Schatten class `S_p(H ⊕ K)` to its upper right corner `S_p(K, H)`. -/
theorem fourierMultiplierNorm_smul_id_schattenClass_le (q : ℝ≥0∞) (U : H →ₗᵢ[ℂ] H')
    (W : K →ₗᵢ[ℂ] K') (m : V → ℂ) :
    fourierMultiplierNorm q (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K H)) ≤
      fourierMultiplierNorm q
        (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K' H')) := by
  -- The embedding `A ↦ U A W†` and its left inverse `B ↦ U† B W`, as contractions.
  let J : SchattenClass ℂ p K H →L[ℂ] SchattenClass ℂ p K' H' :=
    (SchattenClass.compCompₗ (p := 2) U.toContinuousLinearMap
      (W.toContinuousLinearMap†)).schattenMapExtension
      (U.toContinuousLinearMap.schattenMapNorm_compCompₗ_ne_top _)
  let R : SchattenClass ℂ p K' H' →L[ℂ] SchattenClass ℂ p K H :=
    (SchattenClass.compCompₗ (p := 2) (U.toContinuousLinearMap†)
      W.toContinuousLinearMap).schattenMapExtension
      ((U.toContinuousLinearMap†).schattenMapNorm_compCompₗ_ne_top _)
  have hRJ : R ∘L J = ContinuousLinearMap.id ℂ _ := ContinuousLinearMap.ext fun A ↦
    OperatorGauge.Carrier.ext <| by
      have h := congrArg OperatorGauge.Carrier.toContinuousLinearMap
        (SchattenClass.compCompₗ_adjoint_compCompₗ (p := p) U W A)
      simp only [SchattenClass.toContinuousLinearMap_compCompₗ] at h
      simpa only [R, J, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.toContinuousLinearMap_schattenMapExtension_compCompₗ] using h
  have hJ : ‖J‖ₑ ≤ 1 := by
    simpa [J] using schattenMapNorm_compCompₗ_adjoint_le (p := p) U W
  have hR : ‖R‖ₑ ≤ 1 := by
    simpa [R] using (schattenMapNorm_compCompₗ_le (p := p) (U.toContinuousLinearMap†)
      W.toContinuousLinearMap).trans (mul_le_one (by
        simpa [← ofReal_norm] using U.norm_adjoint_toContinuousLinearMap_le)
        (by simpa [← ofReal_norm] using W.norm_toContinuousLinearMap_le))
  calc _ ≤ ‖R‖ₑ * fourierMultiplierNorm q
          (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K' H')) * ‖J‖ₑ :=
        fourierMultiplierNorm_smul_id_le_of_comp_eq_id J R hRJ m
    _ ≤ 1 * fourierMultiplierNorm q
          (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (SchattenClass ℂ p K' H')) * 1 := by
        gcongr
    _ = _ := by rw [one_mul, mul_one]

end Corner

end TauCeti
