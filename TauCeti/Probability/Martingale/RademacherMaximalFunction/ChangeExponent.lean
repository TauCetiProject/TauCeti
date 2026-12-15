/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.RademacherMaximalFunction.Binary
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Weighted
import TauCeti.Probability.Martingale.OnCover.Stopping
import TauCeti.Probability.Martingale.Transform.Maximal.Extrapolation

/-!
# Changing the exponent of the RMF property

A bound for the Rademacher maximal function `R_N f` (`TauCeti.rademacherMaximalFunction`) at one
exponent gives a bound at every other exponent, with a factor depending only on the two exponents:
if `‖R_N u‖_q ≤ C ‖u_N‖_q` for all martingales `u` on a filtration, with `1 ≤ q < ∞`, then for
every `1 < p < ∞` and every martingale `f` on the same filtration

`‖R_N f‖_p ≤ 113 p (1 + p / q) p' C ‖f_N‖_p`, where `p' = p / (p - 1)`.

In particular this holds for the RMF property itself, tested on finite probability spaces
(`TauCeti.RMFBound.change_exponent`), and for its version tested on binary models
(`TauCeti.BinaryRMFBound.change_exponent`). So the best constants at two exponents in `(1, ∞)`
are comparable, uniformly over all spaces with the RMF property.

The proof realizes `R_N` as the norm of a martingale transform with deterministic coefficients
and applies the extrapolation theorem for maximal martingale transforms,
`TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_le`. Write `B` for the
closed unit ball of `ℓ²(Fin (N + 1); 𝕜)`. The column map sends a family `x : Fin (N + 1) → X`
to the bounded function on `B` whose value at `a` is the vector of signed sums
`ε ↦ ∑ k, εₖ aₖ xₖ`, in the `L²` space of the uniform measure on the sign cube. Its norm in the
Banach space `ℓ^∞(B; L²)` is the Rademacher maximal norm of `x`
(`TauCeti.rademacherMaximalNorm`). The coefficient at time `j` sends `y ∈ X` to the column of the
family that is `0` before time `j` and `y` from time `j` on. Its transform of a martingale `u`
is, at time `N`, the column of `(u₀, …, u_N)`, whose norm is `R_N u`. The weak-type hypothesis
of the extrapolation theorem is the bound at exponent `q`, and the coefficients are bounded by
`C`, as the constant martingales show. Doob's inequality then compares the running maximum with
the terminal value, at the cost of `p'`.

## Main results

* `TauCeti.eLpNorm_rademacherMaximalFunction_le_of_forall_martingale`: the change of exponent on
  a fixed filtration of a finite measure space.
* `TauCeti.RMFBound.change_exponent`, `TauCeti.BinaryRMFBound.change_exponent`: the change of
  exponent for the RMF property tested on finite probability spaces and on binary models.

## References

* M. Kemppainen, *On the Rademacher maximal function*, Studia Math. 203 (2011), 1–31.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, §3.5 (extrapolation of martingale transforms) and §3.6.b.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X] [SMulCommClass ℝ 𝕜 X]

section Column

/-! ### The column map -/

variable (𝕜 X) in
/-- The bounded functions on the closed unit ball `B` of `ℓ²(Fin (N + 1); 𝕜)` with values in
`ℓ²` of the sign cube. -/
private abbrev ColumnLp (N : ℕ) : Type _ :=
  lp (fun _ : {a : Fin (N + 1) → 𝕜 // ∑ i, ‖a i‖ ^ 2 ≤ 1} ↦
    PiLp 2 fun _ : Fin (N + 1) → ℤˣ ↦ X) ∞

variable (𝕜 X) in
/-- The Banach space `ℓ^∞(B; L²)` of `TauCeti.ColumnLp`, as a type with its own instances, so that
its norm and its real-linear structure are found without unfolding `lp`. -/
private def ColumnSpace (N : ℕ) : Type _ := ColumnLp 𝕜 X N

omit [SMulCommClass ℝ 𝕜 X] in
private instance (N : ℕ) : NormedAddCommGroup (ColumnSpace 𝕜 X N) :=
  inferInstanceAs (NormedAddCommGroup (ColumnLp 𝕜 X N))

omit [SMulCommClass ℝ 𝕜 X] in
private instance (N : ℕ) : NormedSpace ℝ (ColumnSpace 𝕜 X N) :=
  inferInstanceAs (NormedSpace ℝ (ColumnLp 𝕜 X N))

/-- The value of the column of `x` at the coefficient vector `a`: the signed sums
`∑ k, εₖ aₖ xₖ`, normalized so that the `ℓ²` norm over the sign cube is a quadratic mean. -/
private def columnFun (N : ℕ) (x : Fin (N + 1) → X)
    (a : {a : Fin (N + 1) → 𝕜 // ∑ i, ‖a i‖ ^ 2 ≤ 1}) : PiLp 2 fun _ : Fin (N + 1) → ℤˣ ↦ X :=
  WithLp.toLp 2 fun ε ↦
    (√(Fintype.card (Fin (N + 1) → ℤˣ) : ℝ))⁻¹ • ∑ i, ε i • a.val i • x i

omit [SMulCommClass ℝ 𝕜 X] in
private theorem norm_columnFun (N : ℕ) (x : Fin (N + 1) → X)
    (a : {a : Fin (N + 1) → 𝕜 // ∑ i, ‖a i‖ ^ 2 ≤ 1}) :
    ‖columnFun N x a‖ = rademacherSecondMoment fun i ↦ a.val i • x i := by
  rw [columnFun, PiLp.norm_eq_of_L2, rademacherSecondMoment_def, Finset.expect_univ]
  congr 1
  simp_rw [norm_smul, mul_pow, ← Finset.mul_sum, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp [NNRat.smul_def]

variable (𝕜 X) in
/-- The column map, sending `x` to the bounded function `a ↦ (ε ↦ ∑ k, εₖ aₖ xₖ)` on the closed
unit ball of `ℓ²(Fin (N + 1); 𝕜)`, as a real-linear map into `TauCeti.ColumnLp`. -/
private def columnLpₗ (N : ℕ) : (Fin (N + 1) → X) →ₗ[ℝ] ColumnLp 𝕜 X N where
  toFun x := ⟨columnFun N x, memℓp_infty_iff.2 ⟨rademacherMaximalNorm 𝕜 x,
    Set.forall_mem_range.2 fun a ↦ (norm_columnFun N x a).trans_le
      (rademacherSecondMoment_smul_le_rademacherMaximalNorm x a.property)⟩⟩
  map_add' x y := by
    ext a ε
    simp only [lp.coeFn_add, Pi.add_apply, WithLp.ofLp_add, columnFun]
    simp [smul_add, sum_add_distrib]
  map_smul' r x := by
    ext a ε
    simp [columnFun, smul_sum, smul_comm r]

variable (𝕜 X) in
/-- The column map as a real-linear map into `TauCeti.ColumnSpace`. -/
private def columnₗ (N : ℕ) : (Fin (N + 1) → X) →ₗ[ℝ] ColumnSpace 𝕜 X N := columnLpₗ 𝕜 X N

/-- The column of `x`. -/
private def column (N : ℕ) (x : Fin (N + 1) → X) : ColumnSpace 𝕜 X N := columnₗ 𝕜 X N x

/-- The norm of the column of `x` is the Rademacher maximal norm of `x`. -/
private theorem norm_column (N : ℕ) (x : Fin (N + 1) → X) :
    ‖(column N x : ColumnSpace 𝕜 X N)‖ = rademacherMaximalNorm 𝕜 x := by
  rw [rademacherMaximalNorm_def]
  exact (lp.norm_eq_ciSup (columnLpₗ 𝕜 X N x)).trans (iSup_congr fun a ↦ norm_columnFun N x a)

/-- The family that is `0` before time `j` and `y` from time `j` on, as a linear map of `y`. -/
private def stepₗ (N : ℕ) (j : ℤ) : X →ₗ[ℝ] Fin (N + 1) → X where
  toFun y k := if j ≤ k then y else 0
  map_add' y y' := by
    ext k
    split_ifs <;> simp [*]
  map_smul' r y := by
    ext k
    split_ifs <;> simp [*]

/-- The coefficient at time `j`: `y` is sent to the column of the family that is `0` before time
`j` and `y` from time `j` on. -/
private def columnStep (N : ℕ) (j : ℤ) : X →L[ℝ] ColumnSpace 𝕜 X N :=
  LinearMap.mkContinuous ((columnₗ 𝕜 X N).comp (stepₗ N j)) (N + 1) fun y ↦ by
    refine (norm_column N _).trans_le ((rademacherMaximalNorm_le_sum_norm _).trans ?_)
    refine (sum_le_sum fun k _ ↦ (?_ : _ ≤ ‖y‖)).trans_eq (by simp)
    change ‖if j ≤ (k : ℤ) then y else 0‖ ≤ ‖y‖
    split_ifs <;> simp

private theorem columnStep_apply (N : ℕ) (j : ℤ) (y : X) :
    (columnStep N j y : ColumnSpace 𝕜 X N) = column N fun k ↦ if j ≤ k then y else 0 :=
  rfl

/-- A sum of coefficients is the column of the corresponding sums. -/
private theorem sum_columnStep (N : ℕ) (s : Finset ℤ) (d : ℤ → X) :
    ∑ j ∈ s, (columnStep N j (d j) : ColumnSpace 𝕜 X N) =
      column N fun k ↦ ∑ j ∈ s, if j ≤ k then d j else 0 := by
  simp_rw [columnStep_apply]
  change ∑ j ∈ s, columnₗ 𝕜 X N _ = columnₗ 𝕜 X N _
  rw [← map_sum]
  congr 1 with k
  simp

/-- The coefficients are bounded by the Rademacher maximal norm of the constant family. -/
private theorem norm_columnStep_le (N : ℕ) (j : ℤ) (y : X) :
    ‖(columnStep N j y : ColumnSpace 𝕜 X N)‖ ≤
      rademacherMaximalNorm 𝕜 fun _ : Fin (N + 1) ↦ y := by
  rw [columnStep_apply, norm_column, rademacherMaximalNorm_le_iff]
  intro a ha
  have h := rademacherSecondMoment_smul_le_rademacherMaximalNorm (𝕜 := 𝕜)
    (fun _ : Fin (N + 1) ↦ y) (a := fun k ↦ if j ≤ k then a k else 0)
    ((sum_le_sum fun k _ ↦ by split_ifs <;> simp).trans ha)
  convert h using 2
  funext k
  split_ifs <;> simp

end Column

/-- Telescoping a sum of differences cut off at time `k`. -/
private theorem sum_Ioc_ite_sub {E : Type*} [AddCommGroup E] (w : ℤ → E) {a b : ℤ}
    (hab : a ≤ b) (k : ℤ) :
    ∑ j ∈ Ioc a b, (if j ≤ k then w j - w (j - 1) else 0) = w (max a (min k b)) - w a := by
  rw [← sum_filter]
  have hfilter : (Ioc a b).filter (· ≤ k) = Ioc a (max a (min k b)) := by
    ext j
    simp only [mem_filter, mem_Ioc]
    omega
  rw [hfilter, sum_Ioc_sub_sub_one w (le_max_left _ _)]

/-- The enorm of the column of `x` is the Rademacher maximal norm of `x`. -/
private theorem enorm_column (N : ℕ) (x : Fin (N + 1) → X) :
    ‖(column N x : ColumnSpace 𝕜 X N)‖ₑ = ENNReal.ofReal (rademacherMaximalNorm 𝕜 x) := by
  rw [← ofReal_norm, norm_column]

section ChangeExponent

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Filtration ℕ m}

omit [SMulCommClass ℝ 𝕜 X] in
/-- If the bound at exponent `q` holds for all martingales on `F`, the Rademacher maximal norm
of `N + 1` copies of a vector is at most `C` times its norm, as the constant martingales show. -/
private theorem rademacherMaximalNorm_const_le [NeZero μ] {N : ℕ} {q : ℝ} (hq : 0 < q) {C : ℝ≥0}
    (h : ∀ u : ℕ → Ω → X, Martingale u F μ →
      eLpNorm (rademacherMaximalFunction 𝕜 u N) (.ofReal q) μ ≤ C * eLpNorm (u N) (.ofReal q) μ)
    (y : X) : rademacherMaximalNorm 𝕜 (fun _ : Fin (N + 1) ↦ y) ≤ C * ‖y‖ := by
  have hq' : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have h' := h _ (martingale_const F μ y)
  rw [show rademacherMaximalFunction 𝕜 (fun _ _ ↦ y) N =
      fun _ : Ω ↦ rademacherMaximalNorm 𝕜 (fun _ : Fin (N + 1) ↦ y) from
        funext fun _ ↦ rademacherMaximalFunction_def _ _ _ _,
    eLpNorm_const _ hq' (NeZero.ne μ), eLpNorm_const _ hq' (NeZero.ne μ), ← mul_assoc] at h'
  have h'' := (ENNReal.mul_le_mul_iff_left
    (by simp [NeZero.ne μ, ENNReal.toReal_ofReal hq.le])
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _))).1 h'
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.norm_of_nonneg
      (rademacherMaximalNorm_nonneg _)] at h''
  exact h''

/-- The filtration `j ↦ F j.toNat` indexed by `ℤ`, constant up to time `0`. -/
private abbrev toIntFiltration (F : Filtration ℕ m) : Filtration ℤ m :=
  F.comp fun _ _ h ↦ Int.toNat_le_toNat h

omit [IsFiniteMeasure μ] in
@[simp]
private theorem toIntFiltration_apply (F : Filtration ℕ m) (j : ℤ) :
    toIntFiltration F j = F j.toNat :=
  Filtration.comp_apply _ _ _

/-- A martingale on a cover for `j ↦ F j.toNat` that is constant from time `b` on, with
integrable value at `b`, is a martingale for `F` when read at the natural times. -/
private theorem martingale_natCast_of_martingaleOnCover [CompleteSpace X] {b : ℤ}
    {u : ℤ → Ω → X} (hu : MartingaleOnCover u (toIntFiltration F) μ)
    (hub : ∀ j, b ≤ j → u j = u b) (hint : Integrable (u b) μ) :
    Martingale (fun k : ℕ ↦ u k) F μ := by
  have hF : (toIntFiltration F).comp (Nat.mono_cast.const_add 0) = F :=
    Filtration.ext <| funext fun k ↦ by simp
  have := hu.martingale_min_add_natCast hint 0
  rw [hF] at this
  convert this using 2 with k
  rcases le_total (k : ℤ) b with hk | hk
  · rw [zero_add, min_eq_left hk]
  · rw [zero_add, min_eq_right hk, hub _ hk]

omit [IsFiniteMeasure μ] in
/-- The transform by the column coefficients over a window `(a, b]` of a sequence vanishing up to
time `a` and constant from time `b` on is the column of its values at times `0, …, N`. -/
private theorem enorm_sum_columnStep (N : ℕ) {a b : ℤ} (hab : a ≤ b) {u : ℤ → Ω → X}
    (hua : ∀ j ≤ a, u j = 0) (hub : ∀ j, b ≤ j → u j = u b) (ω : Ω) :
    ‖∑ j ∈ Ioc a b, (columnStep N j (u j ω - u (j - 1) ω) : ColumnSpace 𝕜 X N)‖ₑ =
      ‖rademacherMaximalFunction 𝕜 (fun k : ℕ ↦ u k) N ω‖ₑ := by
  rw [sum_columnStep N _ fun j ↦ u j ω - u (j - 1) ω, enorm_column, ← ofReal_norm,
    Real.norm_of_nonneg (rademacherMaximalFunction_nonneg _ _ _),
    rademacherMaximalFunction_def]
  congr 2 with k
  rw [sum_Ioc_ite_sub (fun j ↦ u j ω) hab, hua a le_rfl, Pi.zero_apply, sub_zero]
  rcases le_or_gt (k : ℤ) a with hka | hka
  · rw [max_eq_left ((min_le_left _ _).trans hka), hua a le_rfl, hua _ hka]
  · rcases le_total (k : ℤ) b with hkb | hkb
    · rw [min_eq_left hkb, max_eq_right hka.le]
    · rw [min_eq_right hkb, max_eq_right hab, hub _ hkb]

/-- **The weak-type hypothesis of the extrapolation theorem.** If the bound at exponent `q ≥ 1`
holds for all martingales on `F`, then the transforms by the column coefficients of the test
martingales of the extrapolation theorem, on the filtration `j ↦ F j.toNat`, are bounded from
`H^q` to `L^{q, ∞}` with constant `C`. -/
private theorem eLorentzNorm_sum_columnStep_le [CompleteSpace X] {N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {C : ℝ≥0}
    (h : ∀ u : ℕ → Ω → X, Martingale u F μ →
      eLpNorm (rademacherMaximalFunction 𝕜 u N) (.ofReal q) μ ≤ C * eLpNorm (u N) (.ofReal q) μ)
    {a b : ℤ} (hab : a ≤ b) {u : ℤ → Ω → X} (hu : MartingaleOnCover u (toIntFiltration F) μ)
    (hua : ∀ j ≤ a, u j = 0) (hub : ∀ j, b ≤ j → u j = u b) (hmem : MemLp (u b) (.ofReal q) μ) :
    eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b,
        (columnStep N j (u j ω - u (j - 1) ω) : ColumnSpace 𝕜 X N)) (.ofReal q) ∞ μ ≤
      C * eLpNorm (runningMax u b) (.ofReal q) μ := by
  have hq₁ : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hu' := martingale_natCast_of_martingaleOnCover hu hub (hmem.integrable hq₁)
  have hum (j : ℤ) : StronglyMeasurable (u j) :=
    (hu.stronglyAdapted j).mono ((toIntFiltration F).le j)
  have hnorm := enorm_sum_columnStep (𝕜 := 𝕜) N hab hua hub
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∑ j ∈ Ioc a b,
      (columnStep N j (u j ω - u (j - 1) ω) : ColumnSpace 𝕜 X N)) μ :=
    (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (columnStep N j).continuous.comp_stronglyMeasurable
        ((hum j).sub (hum (j - 1)))).aestronglyMeasurable
  have hq' : (ENNReal.ofReal q).toReal ≠ 0 := by
    rw [ENNReal.toReal_ofReal (by linarith)]
    positivity
  calc _ ≤ ENNReal.ofReal (((ENNReal.ofReal q).toReal / (ENNReal.ofReal q).toReal) ^
          (ENNReal.ofReal q).toReal⁻¹) * eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b,
            (columnStep N j (u j ω - u (j - 1) ω) : ColumnSpace 𝕜 X N))
            (.ofReal q) (.ofReal q) μ :=
        eLorentzNorm_top_le_eLorentzNorm (by simp; linarith) ENNReal.ofReal_ne_top
          (by simp; linarith)
    _ = eLpNorm (rademacherMaximalFunction 𝕜 (fun k : ℕ ↦ u k) N) (.ofReal q) μ := by
        rw [div_self hq', Real.one_rpow, ENNReal.ofReal_one, one_mul, eLorentzNorm_self]
        exact le_antisymm (eLpNorm_mono_eNorm hmeas fun ω ↦ (hnorm ω).le)
          (eLpNorm_mono_eNorm (((hu'.stronglyAdapted.rademacherMaximalFunction N).mono
            (F.le N)).aestronglyMeasurable) fun ω ↦ (hnorm ω).ge)
    _ ≤ C * eLpNorm (u N) (.ofReal q) μ := h _ hu'
    _ ≤ C * eLpNorm (runningMax u b) (.ofReal q) μ := by
        gcongr
        refine eLpNorm_mono_eNorm (hum _).aestronglyMeasurable fun ω ↦ ?_
        rw [eNorm_eq_self]
        rcases le_total (N : ℤ) b with hNb | hNb
        · exact eNorm_le_runningMax hNb
        · rw [hub _ hNb]
          exact eNorm_le_runningMax le_rfl

omit [IsFiniteMeasure μ] in
/-- The transform by the column coefficients of a martingale `f`, stopped at `N` and read along
`Int.toNat`, is at time `N` the column of `(f₀, …, f_N)`. -/
private theorem enorm_martingaleTransform_columnStep (N : ℕ) (f : ℕ → Ω → X) (ω : Ω) :
    ‖martingaleTransform (fun _ ↦ columnStep (𝕜 := 𝕜) N 0)
      (fun j _ ↦ columnStep (𝕜 := 𝕜) N j) 0 (fun j ↦ f (min j.toNat N)) N ω‖ₑ =
      ‖rademacherMaximalFunction 𝕜 f N ω‖ₑ := by
  rw [martingaleTransform_apply, sum_columnStep, columnStep_apply]
  change ‖columnₗ 𝕜 X N _ + columnₗ 𝕜 X N _‖ₑ = _
  rw [← map_add]
  change ‖(column N _ : ColumnSpace 𝕜 X N)‖ₑ = _
  rw [enorm_column, ← ofReal_norm, Real.norm_of_nonneg (rademacherMaximalFunction_nonneg _ _ _),
    rademacherMaximalFunction_def]
  congr 2 with k
  have hk : (k : ℤ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  simp only [Pi.add_apply]
  rw [sum_Ioc_ite_sub (fun j ↦ f (min j.toNat N) ω) (Int.natCast_nonneg N),
    ite_eq_left (Int.natCast_nonneg _), min_eq_left hk, max_eq_right (Int.natCast_nonneg _),
    add_sub_cancel]
  simp [Nat.le_of_lt_succ k.isLt]

/-- **Changing the exponent of a Rademacher maximal function bound.** Let `F` be a filtration of a
finite measure and `N` a horizon. If for some `1 ≤ q < ∞` every martingale `u` on `F`
satisfies `‖R_N u‖_q ≤ C ‖u_N‖_q`, then for every `1 < p < ∞` every martingale `f` on `F`
satisfies `‖R_N f‖_p ≤ 113 p (1 + p / q) p' C ‖f_N‖_p`, where `p' = p / (p - 1)`. -/
theorem eLpNorm_rademacherMaximalFunction_le_of_forall_martingale [CompleteSpace X] {N : ℕ}
    {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0}
    (h : ∀ u : ℕ → Ω → X, Martingale u F μ →
      eLpNorm (rademacherMaximalFunction 𝕜 u N) (.ofReal q) μ ≤ C * eLpNorm (u N) (.ofReal q) μ)
    {f : ℕ → Ω → X} (hf : Martingale f F μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (rademacherMaximalFunction 𝕜 f N) (.ofReal p) μ ≤
      ENNReal.ofReal (113 * p * (1 + p / q) * (p / (p - 1))) * C *
        eLpNorm (f N) (.ofReal p) μ := by
  obtain rfl | _ := eq_zero_or_neZero μ
  · simp
  have hq₁ : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hp₁ : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have hcoef (j : ℤ) (y : X) : ‖(columnStep N j y : ColumnSpace 𝕜 X N)‖ ≤ C * ‖y‖ :=
    (norm_columnStep_le N j y).trans (rademacherMaximalNorm_const_le (by linarith) h y)
  -- The martingale `f`, stopped at `N` and read along `Int.toNat`.
  have hg : MartingaleOnCover (fun j ↦ f (min j.toNat N)) (toIntFiltration F) μ := by
    have hF : (toIntFiltration F).comp (Nat.mono_cast.const_add 0) = F :=
      Filtration.ext <| funext fun k ↦ by simp
    have h0 : StronglyMeasurable[⨅ j, toIntFiltration F j] (f 0) :=
      (hf.stronglyAdapted 0).mono (le_iInf fun j ↦ by simpa using F.mono (Nat.zero_le _))
    simpa using martingaleOnCover_extend (a := 0) N (by rw [hF]; exact hf) h0
  have hext := hg.eLpNorm_iSup_eNorm_martingaleTransform_le_of_le
    (z := fun _ ↦ columnStep (𝕜 := 𝕜) N 0) (v := fun j _ ↦ columnStep (𝕜 := 𝕜) N j) (L := C)
    (a := 0) (b := N) hq₁ ENNReal.ofReal_ne_top hp₁ ENNReal.ofReal_ne_top
    (fun _ _ hab _ hu hua hub hmem ↦ eLorentzNorm_sum_columnStep_le hq h hab hu hua hub hmem)
    (le_mul_of_one_le_left C.coe_nonneg (Real.one_le_rpow one_le_two (by positivity)))
    (fun _ ↦ aestronglyMeasurable_const) (fun x ↦ .of_forall fun _ ↦ hcoef 0 x)
    (fun _ _ _ ↦ stronglyMeasurable_const) (fun j _ x ↦ .of_forall fun _ ↦ hcoef j x)
    (Int.natCast_nonneg N) (fun j hj ↦ .of_eq (by rw [Int.toNat_eq_zero.2 hj, Int.toNat_zero]))
    (fun j hj ↦ .of_eq (by rw [Int.toNat_natCast, min_self, min_eq_right (by omega)]))
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at hext
  have hRm : AEStronglyMeasurable (rademacherMaximalFunction 𝕜 f N) μ :=
    ((hf.stronglyAdapted.rademacherMaximalFunction N).mono (F.le N)).aestronglyMeasurable
  calc eLpNorm (rademacherMaximalFunction 𝕜 f N) (.ofReal p) μ
      ≤ eLpNorm (fun ω ↦ ⨆ n ∈ Icc (0 : ℤ) N, ‖martingaleTransform
          (fun _ ↦ columnStep (𝕜 := 𝕜) N 0) (fun j _ ↦ columnStep (𝕜 := 𝕜) N j) 0
          (fun j ↦ f (min j.toNat N)) n ω‖ₑ) (.ofReal p) μ :=
        eLpNorm_mono_eNorm hRm fun ω ↦ by
          rw [eNorm_eq_self, ← enorm_martingaleTransform_columnStep]
          exact le_iSup₂_of_le (N : ℤ) (by simp) le_rfl
    _ ≤ ENNReal.ofReal (113 * p * (1 + p / q)) * C *
          eLpNorm (fun ω ↦ ⨆ j ∈ Icc (0 : ℤ) N, ‖f (min j.toNat N) ω‖ₑ) (.ofReal p) μ := hext
    _ ≤ ENNReal.ofReal (113 * p * (1 + p / q)) * C *
          (ENNReal.ofReal (p / (p - 1)) * eLpNorm (f N) (.ofReal p) μ) := by
        gcongr
        have hD := hg.eLpNorm_biSup_eNorm_le hp (n := (N : ℤ))
        rw [Int.toNat_natCast, min_self] at hD
        refine le_trans (eLpNorm_mono_eNorm ?_ fun ω ↦ ?_) hD
        · exact (Measurable.biSup _ (Icc (0 : ℤ) N).countable_toSet fun j _ ↦
            ((hf.stronglyAdapted _).mono (F.le _)).eNorm).aestronglyMeasurable
        · simp only [eNorm_eq_self]
          exact biSup_mono fun j hj ↦ (mem_Icc.1 hj).2
    _ = _ := by
        rw [ENNReal.ofReal_mul (p := 113 * p * (1 + p / q)) (by positivity)]
        ring

end ChangeExponent

section RMF

/-- **Changing the exponent of the RMF property.** If a Banach space `X` has the RMF property
(`TauCeti.RMFBound`) with exponent `1 ≤ q < ∞` and constant `C`, then for every `1 < p < ∞` it has
the RMF property with exponent `p` and constant `113 p (1 + p / q) p' C`, where
`p' = p / (p - 1)`. -/
theorem RMFBound.change_exponent [CompleteSpace X] {q : ℝ} {C : ℝ≥0} (h : RMFBound 𝕜 X q C)
    (hq : 1 ≤ q) {p : ℝ} (hp : 1 < p) :
    RMFBound 𝕜 X p ((113 * p * (1 + p / q) * (p / (p - 1))).toNNReal * C) := by
  rw [rmfBound_iff]
  intro S _ _ ν _ F f hf N
  refine (eLpNorm_rademacherMaximalFunction_le_of_forall_martingale hq (C := C)
    (fun u hu ↦ h.eLpNorm_le hu N) hf hp).trans_eq ?_
  rw [ENNReal.coe_mul]
  rfl

/-- **Changing the exponent of the RMF bound on binary models.** If a Banach space `X` satisfies
the RMF bound on binary models (`TauCeti.BinaryRMFBound`) with exponent `1 ≤ q < ∞` and constant
`C`, then for every `1 < p < ∞` it satisfies it with exponent `p` and constant
`113 p (1 + p / q) p' C`, where `p' = p / (p - 1)`.

Both bounds are tested on the full binary generations of martingales for the dyadic filtration of
the unit interval (`TauCeti.binaryRMFBound_iff_interval`), which form a martingale for a single
filtration. -/
theorem BinaryRMFBound.change_exponent [CompleteSpace X] {q : ℝ} {C : ℝ≥0}
    (h : BinaryRMFBound 𝕜 X q C) (hq : 1 ≤ q) {p : ℝ} (hp : 1 < p) :
    BinaryRMFBound 𝕜 X p ((113 * p * (1 + p / q) * (p / (p - 1))).toNNReal * C) := by
  rw [binaryRMFBound_iff_interval] at h ⊢
  intro g hg N
  have hmono : Monotone fun j : ℕ ↦ 2 ^ j := fun _ _ h ↦ Nat.pow_le_pow_right two_pos h
  refine (eLpNorm_rademacherMaximalFunction_le_of_forall_martingale hq (C := C) (fun u hu ↦ ?_)
    (hg.comp hmono) hp).trans_eq (by rw [ENNReal.coe_mul]; rfl)
  -- A martingale `u` for the full binary generations is, up to time `N`, the sequence of full
  -- binary generations of the dyadic martingale generated by `u N`.
  have hv := h _ (martingale_condExp (u N) unitInterval.dyadicFiltration volume) N
  have hu' (j : ℕ) (hj : j ≤ N) :
      volume[u N | unitInterval.dyadicFiltration (2 ^ j)] =ᵐ[volume] u j := by
    simpa only [Filtration.comp_apply] using hu.condExp_ae_eq hj
  have hae : ∀ᵐ x ∂volume, ∀ j : Fin (N + 1),
      volume[u N | unitInterval.dyadicFiltration (2 ^ (j : ℕ))] x = u j x :=
    ae_all_iff.2 fun j ↦ hu' j (Nat.le_of_lt_succ j.isLt)
  rwa [eLpNorm_congr_ae (hae.mono fun x hx ↦ rademacherMaximalFunction_congr fun j hj ↦
      hx ⟨j, Nat.lt_succ_of_le hj⟩), eLpNorm_congr_ae (hu' N le_rfl)] at hv

end RMF

end TauCeti
