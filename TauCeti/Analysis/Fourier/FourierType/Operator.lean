/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Norm
public import TauCeti.Analysis.Fourier.Torus.TrigonometricSeries
public import TauCeti.Analysis.Normed.Lp.Finsupp
public import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# The coefficient and synthesis operators of a space with Fourier type

Let `X` be a complex Banach space. A torus bound for `X` at `(p, q)`, that is, an inequality
`‖f̂‖_{ℓ^q(ℤᵈ; X)} ≤ A ‖f‖_{Lᵖ(𝕋ᵈ; X)}`, gives a bounded linear operator
`Lᵖ(𝕋ᵈ; X) → ℓ^q(ℤᵈ; X)`, `f ↦ f̂`, the *coefficient operator*. A lattice bound at `(p, q)` is an
inequality `‖∑ₙ eₙ c n‖_{L^q(𝕋ᵈ; X)} ≤ A ‖c‖_{ℓᵖ(ℤᵈ; X)}` for trigonometric polynomials only. For
`p < ∞` it extends to a bounded linear operator `ℓᵖ(ℤᵈ; X) → L^q(𝕋ᵈ; X)`, the *synthesis operator*:
for every `c ∈ ℓᵖ(ℤᵈ; X)` the Fourier series `∑ₙ eₙ c n` converges unconditionally in `L^q(𝕋ᵈ; X)`,
and its sum has the Fourier coefficients `c`. The main case is `1 < p ≤ 2` and `q = p'`, the Fourier
type of `X` on the torus and on the lattice.

Conversely, a bounded operator with either property gives back the bound, so the optimal torus and
lattice bounds are the norms of the two operators. The two operators invert each other when their
exponents match, and the integral pairing of `L^q(𝕋ᵈ; X)` with `L^{q'}(𝕋ᵈ; X⋆)` makes the
coefficient operator of `X⋆` the transpose of the synthesis operator of `X`, and the synthesis
operator of `X⋆` the transpose of the coefficient operator of `X`, up to the reflection `n ↦ -n` of
the frequencies.

## Main definitions

* `TauCeti.TorusBound.mFourierCoeffCLM`: the coefficient operator `Lᵖ(𝕋ᵈ; X) → ℓ^q(ℤᵈ; X)`.
* `TauCeti.LatticeBound.synthesisCLM`: the synthesis operator `ℓᵖ(ℤᵈ; X) → L^q(𝕋ᵈ; X)`.

## Main results

* `TauCeti.torusBound_iff_exists_continuousLinearMap`,
  `TauCeti.latticeBound_iff_exists_continuousLinearMap`: torus and lattice bounds as norms of
  bounded operators.
* `TauCeti.TorusBound.eNorm_mFourierCoeffCLM`, `TauCeti.LatticeBound.eNorm_synthesisCLM`: the norms
  of the two operators are the optimal constants `TauCeti.torusENorm` and `TauCeti.latticeENorm`.
* `TauCeti.LatticeBound.hasSum_synthesisCLM`,
  `TauCeti.LatticeBound.tendsto_eLpNorm_sum_sub_synthesisCLM`: convergence of the Fourier series.
* `TauCeti.LatticeBound.mFourierCoeff_synthesisCLM`: the Fourier coefficients of its sum.
* `TauCeti.LatticeBound.synthesisCLM_ae_eq_of_mFourierCoeff_eq`: Fourier inversion for an integrable
  function with Fourier coefficients in `ℓᵖ(ℤᵈ; X)`.
* `TauCeti.LatticeBound.hasSum_mFourierCoeff_apply`,
  `TauCeti.LatticeBound.hasSum_apply_mFourierCoeff`: the two duality formulas.
-/

public noncomputable section

open Filter MeasureTheory UnitAddTorus TauCeti.UnitAddTorus
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {d : Type*} [Fintype d]
  {p q r : ℝ≥0∞} {A B : ℝ≥0}

/-! ### The coefficient operator -/

/-- Under a torus bound at `(p, q)`, the Fourier coefficients of `f ∈ Lᵖ(𝕋ᵈ; X)` form an element of
`ℓ^q(ℤᵈ; X)`. -/
theorem TorusBound.memℓp_mFourierCoeff (h : TorusBound X d p q A) (hq : q ≠ 0)
    {f : UnitAddTorus d → X} (hf : MemLp f p) : Memℓp (mFourierCoeff f) q :=
  (memℓp_iff_eLpNorm_count_lt_top hq).2 <| (h.eLpNorm_mFourierCoeff_le hf).trans_lt <|
    ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- **The coefficient operator.** A torus bound at `(p, q)` makes `f ↦ f̂` a bounded linear operator
`Lᵖ(𝕋ᵈ; X) → ℓ^q(ℤᵈ; X)`. The operator does not depend on the bound. -/
def TorusBound.mFourierCoeffCLM (h : TorusBound X d p q A) :
    Lp X p (volume : Measure (UnitAddTorus d)) →L[ℂ] lp (fun _ : d → ℤ ↦ X) q :=
  LinearMap.mkContinuous
    { toFun f := ⟨mFourierCoeff f,
        h.memℓp_mFourierCoeff (zero_lt_one.trans_le Fact.out).ne' (Lp.memLp f)⟩
      map_add' f g := lp.ext <| (mFourierCoeff_congr_ae <|
          (Lp.coeFn_add f g).filter_mono (ae_mono volume_eq_pi_haarAddCircle.ge)).trans <|
        funext <| mFourierCoeff_add ((Lp.memLp f).integrable Fact.out)
          ((Lp.memLp g).integrable Fact.out)
      map_smul' a f := lp.ext <| (mFourierCoeff_congr_ae <|
          (Lp.coeFn_smul a f).filter_mono (ae_mono volume_eq_pi_haarAddCircle.ge)).trans <|
        funext <| mFourierCoeff_smul a f }
    A fun f ↦ by
      rw [← toReal_eNorm, ← toReal_eNorm, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul,
        ← lp.eLpNorm_count, Lp.eNorm_def]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f))
        (h.eLpNorm_mFourierCoeff_le (Lp.memLp f))

/-- The coefficient operator sends `f` to its Fourier coefficients. -/
@[simp]
theorem TorusBound.coeFn_mFourierCoeffCLM (h : TorusBound X d p q A)
    (f : Lp X p (volume : Measure (UnitAddTorus d))) :
    ⇑(h.mFourierCoeffCLM f) = mFourierCoeff f :=
  (rfl)

/-- A torus bound bounds the norm of the coefficient operator. -/
theorem TorusBound.norm_mFourierCoeffCLM_le (h : TorusBound X d p q A) : ‖h.mFourierCoeffCLM‖ ≤ A :=
  LinearMap.mkContinuous_norm_le _ A.coe_nonneg _

/-- The coefficient operator is injective: the Fourier coefficients determine a function in
`Lᵖ(𝕋ᵈ; X)`. -/
theorem TorusBound.mFourierCoeffCLM_injective [CompleteSpace X] (h : TorusBound X d p q A) :
    Function.Injective h.mFourierCoeffCLM := fun f g hfg ↦
  Lp.ext <| ((Lp.memLp f).integrable Fact.out).ae_eq_of_forall_mFourierCoeff_eq
    ((Lp.memLp g).integrable Fact.out) fun n ↦ by
      rw [← h.coeFn_mFourierCoeffCLM f, ← h.coeFn_mFourierCoeffCLM g, hfg]

/-- **Torus bounds as operators.** `A` is a torus bound for `X` at `(p, q)` exactly when some
bounded operator `Lᵖ(𝕋ᵈ; X) → ℓ^q(ℤᵈ; X)` of norm at most `A` sends every function to its Fourier
coefficients. -/
theorem torusBound_iff_exists_continuousLinearMap : TorusBound X d p q A ↔
    ∃ U : Lp X p (volume : Measure (UnitAddTorus d)) →L[ℂ] lp (fun _ : d → ℤ ↦ X) q,
      ‖U‖ ≤ A ∧ ∀ f, ⇑(U f) = mFourierCoeff f := by
  refine ⟨fun h ↦ ⟨h.mFourierCoeffCLM, h.norm_mFourierCoeffCLM_le, h.coeFn_mFourierCoeffCLM⟩, ?_⟩
  rintro ⟨U, hUA, hU⟩
  refine torusBound_iff.2 fun f hf ↦ ?_
  have hcoeff : mFourierCoeff (hf.toLp f) = mFourierCoeff f :=
    mFourierCoeff_congr_ae (hf.coeFn_toLp.filter_mono (ae_mono volume_eq_pi_haarAddCircle.ge))
  rw [← hcoeff, ← hU, lp.eLpNorm_count, ← Lp.eNorm_toLp hf]
  exact (U.le_opENorm _).trans (by gcongr; exact_mod_cast hUA)

/-- The optimal torus bound is the norm of the coefficient operator. -/
theorem TorusBound.eNorm_mFourierCoeffCLM (h : TorusBound X d p q A) :
    ‖h.mFourierCoeffCLM‖ₑ = torusENorm X d p q := by
  refine le_antisymm ?_ (TorusBound.torusENorm_le (A := ‖h.mFourierCoeffCLM‖₊) <|
    torusBound_iff_exists_continuousLinearMap.2 ⟨_, le_rfl, h.coeFn_mFourierCoeffCLM⟩)
  rw [torusENorm_def]
  exact le_iInf₂ fun B hB ↦ ENNReal.coe_le_coe.2 hB.norm_mFourierCoeffCLM_le

/-! ### The synthesis operator -/

/-- A lattice bound at `(p, q)` bounds finite sums of modes in `L^q(𝕋ᵈ; X)` by the `ℓᵖ` norm of
their coefficients. -/
theorem LatticeBound.norm_sum_mFourierSMulLp_le [DecidableEq (d → ℤ)] (h : LatticeBound X d p q A)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → X) :
    ‖∑ n ∈ s, mFourierSMulLp q n (c n)‖ ≤
      A * ‖∑ n ∈ s, lp.single (E := fun _ : d → ℤ ↦ X) p n (c n)‖ := by
  let b : (d → ℤ) →₀ X := ∑ n ∈ s, Finsupp.single n (c n)
  have hb : Finsupp.toLp p b = ∑ n ∈ s, lp.single (E := fun _ : d → ℤ ↦ X) p n (c n) := by
    simp [b]
  have hsum (t : UnitAddTorus d) :
      (b.sum fun n x ↦ mFourier n t • x) = ∑ n ∈ s, mFourier n t • c n := by
    rw [← Finsupp.sum_finsetSum_index (fun _ ↦ smul_zero _) fun _ ↦ smul_add _]
    simp
  have hle := h.eLpNorm_finsupp_sum_mFourier_smul_le b
  rw [funext hsum, ← eLpNorm_congr_ae (coeFn_sum_mFourierSMulLp (p := q) s c), ← Lp.eNorm_def,
    ← Finsupp.coeFn_toLp p b, lp.eLpNorm_count, hb] at hle
  rw [← toReal_eNorm, ← toReal_eNorm, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) hle

variable [CompleteSpace X]

/-- Under a lattice bound at `(p, q)` with `p < ∞`, the Fourier series `∑ₙ eₙ c n` of
`c ∈ ℓᵖ(ℤᵈ; X)` converges unconditionally in `L^q(𝕋ᵈ; X)`. -/
theorem LatticeBound.summable_mFourierSMulLp (h : LatticeBound X d p q A) (hp : p ≠ ∞)
    (c : lp (fun _ : d → ℤ ↦ X) p) : Summable fun n ↦ mFourierSMulLp q n (c n) := by
  classical
  refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 (lp.hasSum_single hp c).summable
    (ε / (A + 1)) (by positivity)
  refine ⟨s, fun t ht ↦ (h.norm_sum_mFourierSMulLp_le t c).trans_lt ?_⟩
  calc A * ‖∑ n ∈ t, lp.single p n (c n)‖
      ≤ (A + 1) * ‖∑ n ∈ t, lp.single p n (c n)‖ := by gcongr; simp
    _ < ε := (lt_div_iff₀' (by positivity)).1 (hs t ht)

/-- **The synthesis operator.** A lattice bound at `(p, q)` with `p < ∞` makes the Fourier series
`c ↦ ∑ₙ eₙ c n` a bounded linear operator `ℓᵖ(ℤᵈ; X) → L^q(𝕋ᵈ; X)`. The operator does not depend
on the bound. -/
def LatticeBound.synthesisCLM (h : LatticeBound X d p q A) (hp : p ≠ ∞) :
    lp (fun _ : d → ℤ ↦ X) p →L[ℂ] Lp X q (volume : Measure (UnitAddTorus d)) :=
  LinearMap.mkContinuous
    { toFun c := ∑' n, mFourierSMulLp q n (c n)
      map_add' b c := by
        simp only [FunLike.coe_add, Pi.add_apply, map_add]
        exact (h.summable_mFourierSMulLp hp b).tsum_add (h.summable_mFourierSMulLp hp c)
      map_smul' a c := by
        simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
        exact (h.summable_mFourierSMulLp hp c).tsum_const_smul a }
    A fun c ↦ by
      classical
      exact le_of_tendsto_of_tendsto' (h.summable_mFourierSMulLp hp c).hasSum.norm
        ((lp.hasSum_single hp c).norm.const_mul (A : ℝ)) fun s ↦ h.norm_sum_mFourierSMulLp_le s c

/-- The Fourier series `∑ₙ eₙ c n` converges unconditionally in `L^q(𝕋ᵈ; X)` to the synthesis
operator applied to `c`. -/
theorem LatticeBound.hasSum_synthesisCLM (h : LatticeBound X d p q A) (hp : p ≠ ∞)
    (c : lp (fun _ : d → ℤ ↦ X) p) :
    HasSum (fun n ↦ mFourierSMulLp q n (c n)) (h.synthesisCLM hp c) :=
  (h.summable_mFourierSMulLp hp c).hasSum

/-- The trigonometric polynomials `∑_{n ∈ s} eₙ c n` converge to the synthesis operator applied to
`c`, in the `L^q` seminorm and along the finite sets `s` of frequencies. -/
theorem LatticeBound.tendsto_eLpNorm_sum_sub_synthesisCLM (h : LatticeBound X d p q A) (hp : p ≠ ∞)
    (c : lp (fun _ : d → ℤ ↦ X) p) :
    Tendsto (fun s : Finset (d → ℤ) ↦
      eLpNorm (fun t ↦ (∑ n ∈ s, mFourier n t • c n) - h.synthesisCLM hp c t) q volume)
      atTop (𝓝 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (h.hasSum_synthesisCLM hp c)).congr fun s ↦
    eLpNorm_congr_ae ?_
  exact (coeFn_sum_mFourierSMulLp s c).sub .rfl

/-- The synthesis operator sends a sequence with a single nonzero term to a mode. -/
@[simp]
theorem LatticeBound.synthesisCLM_single [DecidableEq (d → ℤ)] (h : LatticeBound X d p q A)
    (hp : p ≠ ∞) (n : d → ℤ) (x : X) :
    h.synthesisCLM hp (lp.single p n x) = mFourierSMulLp q n x := by
  refine (h.hasSum_synthesisCLM hp _).unique ?_
  simpa using hasSum_single (f := fun m ↦ mFourierSMulLp q m (lp.single p n x m)) n
    fun m hm ↦ by simp [hm]

/-- **Uniqueness.** For `p < ∞`, a bounded operator that sends every sequence with a single nonzero
term to the corresponding mode is the synthesis operator. -/
theorem LatticeBound.eq_synthesisCLM [DecidableEq (d → ℤ)] (h : LatticeBound X d p q A) (hp : p ≠ ∞)
    {U : lp (fun _ : d → ℤ ↦ X) p →L[ℂ] Lp X q (volume : Measure (UnitAddTorus d))}
    (hU : ∀ n x, U (lp.single p n x) = mFourierSMulLp q n x) : U = h.synthesisCLM hp :=
  lp.ext_continuousLinearMap hp fun n ↦ ContinuousLinearMap.ext fun x ↦
    (hU n x).trans (h.synthesisCLM_single hp n x).symm

/-- The synthesis operator sends a finitely supported sequence to its trigonometric polynomial. -/
theorem LatticeBound.coeFn_synthesisCLM_toLp (h : LatticeBound X d p q A) (hp : p ≠ ∞)
    (c : (d → ℤ) →₀ X) :
    h.synthesisCLM hp (Finsupp.toLp p c) =ᵐ[volume] fun t ↦ c.sum fun n x ↦ mFourier n t • x := by
  classical
  rw [Finsupp.toLp_eq_sum_single, map_sum]
  simpa only [synthesisCLM_single, Finsupp.sum] using coeFn_sum_mFourierSMulLp c.support c

/-- **The Fourier coefficients of a synthesized function.** The sum of the Fourier series
`∑ₙ eₙ c n` of `c ∈ ℓᵖ(ℤᵈ; X)` has the Fourier coefficients `c`. -/
@[simp]
theorem LatticeBound.mFourierCoeff_synthesisCLM (h : LatticeBound X d p q A) (hp : p ≠ ∞)
    (c : lp (fun _ : d → ℤ ↦ X) p) : mFourierCoeff (h.synthesisCLM hp c) = c := by
  classical
  funext n
  -- Read off the `n`-th coordinate of the coefficient operator `L^q(𝕋ᵈ; X) → ℓ^∞(ℤᵈ; X)`.
  let U := (torusBound_top (X := X) (d := d) (p := q) Fact.out).mFourierCoeffCLM
  have hsum := (h.hasSum_synthesisCLM hp c).mapL ((lp.evalCLM ℂ (fun _ : d → ℤ ↦ X) ∞ n).comp U)
  simp only [U, ContinuousLinearMap.comp_apply, lp.evalCLM_apply, TorusBound.coeFn_mFourierCoeffCLM,
    mFourierCoeff_mFourierSMulLp] at hsum
  refine hsum.unique ?_
  simpa using hasSum_single (f := fun m ↦ (Pi.single m (c m) : (d → ℤ) → X) n) n
    fun m hm ↦ Pi.single_eq_of_ne hm.symm _

/-- **Fourier inversion.** If `f` is integrable and its Fourier coefficients form an element of
`ℓᵖ(ℤᵈ; X)`, then the synthesis operator recovers `f` from them: its Fourier series converges to `f`
in `L^q(𝕋ᵈ; X)`. -/
theorem LatticeBound.synthesisCLM_ae_eq_of_mFourierCoeff_eq (h : LatticeBound X d p q A)
    (hp : p ≠ ∞) {f : UnitAddTorus d → X} (hf : Integrable f) {c : lp (fun _ : d → ℤ ↦ X) p}
    (hc : mFourierCoeff f = c) : h.synthesisCLM hp c =ᵐ[volume] f :=
  ((Lp.memLp _).integrable Fact.out).ae_eq_of_forall_mFourierCoeff_eq hf fun n ↦ by
    rw [h.mFourierCoeff_synthesisCLM, hc]

/-- The synthesis operator is injective. -/
theorem LatticeBound.synthesisCLM_injective (h : LatticeBound X d p q A) (hp : p ≠ ∞) :
    Function.Injective (h.synthesisCLM hp) := fun b c hbc ↦ lp.ext <| by
  rw [← h.mFourierCoeff_synthesisCLM hp b, hbc, h.mFourierCoeff_synthesisCLM]

/-- A lattice bound bounds the norm of the synthesis operator. -/
theorem LatticeBound.norm_synthesisCLM_le (h : LatticeBound X d p q A) (hp : p ≠ ∞) :
    ‖h.synthesisCLM hp‖ ≤ A :=
  LinearMap.mkContinuous_norm_le _ A.coe_nonneg _

/-- **Lattice bounds as operators.** For `p < ∞`, `A` is a lattice bound for a Banach space `X` at
`(p, q)` exactly when some bounded operator `ℓᵖ(ℤᵈ; X) → L^q(𝕋ᵈ; X)` of norm at most `A` sends every
`c` to a function with Fourier coefficients `c`. -/
theorem latticeBound_iff_exists_continuousLinearMap (hp : p ≠ ∞) : LatticeBound X d p q A ↔
    ∃ U : lp (fun _ : d → ℤ ↦ X) p →L[ℂ] Lp X q (volume : Measure (UnitAddTorus d)),
      ‖U‖ ≤ A ∧ ∀ c, mFourierCoeff (U c) = c := by
  refine ⟨fun h ↦
    ⟨h.synthesisCLM hp, h.norm_synthesisCLM_le hp, h.mFourierCoeff_synthesisCLM hp⟩, ?_⟩
  rintro ⟨U, hUA, hU⟩
  refine latticeBound_iff.2 fun c ↦ ?_
  have hpoly : U (Finsupp.toLp p c) =ᵐ[volume]
      fun t ↦ c.sum fun n x ↦ mFourier n t • x := by
    refine ((Lp.memLp _).integrable Fact.out).ae_eq_of_forall_mFourierCoeff_eq
      ((by unfold Finsupp.sum; fun_prop : Continuous _).integrable_of_hasCompactSupport
        (.of_compactSpace _)) fun n ↦ ?_
    rw [hU]
    simp [Finsupp.sum, eq_comm]
  rw [← eLpNorm_congr_ae hpoly, ← Lp.eNorm_def, ← Finsupp.coeFn_toLp p c, lp.eLpNorm_count]
  exact (U.le_opENorm _).trans (by gcongr; exact_mod_cast hUA)

/-- The optimal lattice bound is the norm of the synthesis operator. -/
theorem LatticeBound.eNorm_synthesisCLM (h : LatticeBound X d p q A) (hp : p ≠ ∞) :
    ‖h.synthesisCLM hp‖ₑ = latticeENorm X d p q := by
  refine le_antisymm ?_ (LatticeBound.latticeENorm_le (A := ‖h.synthesisCLM hp‖₊) <|
    (latticeBound_iff_exists_continuousLinearMap hp).2
      ⟨_, le_rfl, h.mFourierCoeff_synthesisCLM hp⟩)
  rw [latticeENorm_def]
  exact le_iInf₂ fun B hB ↦ ENNReal.coe_le_coe.2 (hB.norm_synthesisCLM_le hp)

/-! ### Composing the two operators -/

/-- Analysis after synthesis is the identity on `ℓᵖ(ℤᵈ; X)`. -/
theorem TorusBound.mFourierCoeffCLM_synthesisCLM (h' : TorusBound X d q p B)
    (h : LatticeBound X d p q A) (hp : p ≠ ∞) (c : lp (fun _ : d → ℤ ↦ X) p) :
    h'.mFourierCoeffCLM (h.synthesisCLM hp c) = c :=
  lp.ext (h.mFourierCoeff_synthesisCLM hp c)

/-- Synthesis after analysis is the identity on `L^q(𝕋ᵈ; X)`. -/
theorem LatticeBound.synthesisCLM_mFourierCoeffCLM (h : LatticeBound X d p q A) (hp : p ≠ ∞)
    (h' : TorusBound X d q p B) (f : Lp X q (volume : Measure (UnitAddTorus d))) :
    h.synthesisCLM hp (h'.mFourierCoeffCLM f) = f :=
  Lp.ext <| h.synthesisCLM_ae_eq_of_mFourierCoeff_eq hp ((Lp.memLp f).integrable Fact.out)
    (h'.coeFn_mFourierCoeffCLM f).symm

/-! ### Duality -/

variable [Fact (1 ≤ r)]

omit [CompleteSpace X] in
/-- Pairing `g ∈ Lʳ(𝕋ᵈ; X⋆)` with the mode `eₙ x` evaluates the Fourier coefficient `ĝ(-n)` at
`x`. -/
theorem bochnerDualMap_mFourierSMulLp_right [r.HolderConjugate q]
    (g : Lp (StrongDual ℂ X) r (volume : Measure (UnitAddTorus d))) (n : d → ℤ) (x : X) :
    bochnerDualMap ℂ X volume q r g (mFourierSMulLp q n x) = mFourierCoeff g (-n) x := by
  rw [bochnerDualMap_apply_of_ae_eq .rfl (coeFn_mFourierSMulLp n x)]
  simpa using ((ContinuousLinearMap.id ℂ (StrongDual ℂ X)).finsupp_sum_apply_mFourierCoeff
    ((Lp.memLp g).integrable Fact.out) (Finsupp.single (-n) x)).symm

/-- Pairing the mode `eₙ ξ`, `ξ ∈ X⋆`, with `f ∈ Lʳ(𝕋ᵈ; X)` evaluates `ξ` at the Fourier coefficient
`f̂(-n)`. -/
theorem bochnerDualMap_mFourierSMulLp_left [q.HolderConjugate r] (n : d → ℤ)
    (ξ : StrongDual ℂ X) (f : Lp X r (volume : Measure (UnitAddTorus d))) :
    bochnerDualMap ℂ X volume r q (mFourierSMulLp q n ξ) f = ξ (mFourierCoeff f (-n)) := by
  rw [bochnerDualMap_apply_of_ae_eq (coeFn_mFourierSMulLp n ξ) .rfl]
  simpa using ((ContinuousLinearMap.id ℂ (StrongDual ℂ X)).flip.finsupp_sum_apply_mFourierCoeff
    ((Lp.memLp f).integrable Fact.out) (Finsupp.single (-n) ξ)).symm

/-- **The transpose of the synthesis operator.** For conjugate exponents `q` and `r`, pairing
`g ∈ Lʳ(𝕋ᵈ; X⋆)` with the Fourier series of `c ∈ ℓᵖ(ℤᵈ; X)` is pairing the reflected Fourier
coefficients of `g` with `c`. -/
theorem LatticeBound.hasSum_mFourierCoeff_apply (h : LatticeBound X d p q A) (hp : p ≠ ∞)
    [r.HolderConjugate q] (g : Lp (StrongDual ℂ X) r (volume : Measure (UnitAddTorus d)))
    (c : lp (fun _ : d → ℤ ↦ X) p) :
    HasSum (fun n ↦ mFourierCoeff g (-n) (c n))
      (bochnerDualMap ℂ X volume q r g (h.synthesisCLM hp c)) := by
  simpa only [bochnerDualMap_mFourierSMulLp_right] using
    (h.hasSum_synthesisCLM hp c).mapL (bochnerDualMap ℂ X volume q r g)

/-- **The transpose of the coefficient operator.** For conjugate exponents `q` and `r`, pairing the
Fourier series of `b ∈ ℓᵖ(ℤᵈ; X⋆)` with `f ∈ Lʳ(𝕋ᵈ; X)` is pairing `b` with the reflected Fourier
coefficients of `f`. -/
theorem LatticeBound.hasSum_apply_mFourierCoeff (h : LatticeBound (StrongDual ℂ X) d p q A)
    (hp : p ≠ ∞) [q.HolderConjugate r] (b : lp (fun _ : d → ℤ ↦ StrongDual ℂ X) p)
    (f : Lp X r (volume : Measure (UnitAddTorus d))) :
    HasSum (fun n ↦ b n (mFourierCoeff f (-n)))
      (bochnerDualMap ℂ X volume r q (h.synthesisCLM hp b) f) := by
  simpa only [ContinuousLinearMap.flip_apply, bochnerDualMap_mFourierSMulLp_left] using
    (h.hasSum_synthesisCLM hp b).mapL ((bochnerDualMap ℂ X volume r q).flip f)

end TauCeti
