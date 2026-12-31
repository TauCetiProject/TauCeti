/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Comul
import TauCeti.NumberTheory.Padics.Distribution.PolydiscStage
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Triangular

/-!
# Changes of centre on the discs of an analytic stage

A vector `c` of the analytic stage `LA_h(E) = C₀(ZMod (pʰ) × ℕ, E)` stores, on the disc of each
residue class `a` modulo `pʰ`, the coefficients of a power series `∑ₙ c(a, n) wⁿ` in the disc
coordinate `w = (x - a.val) / pʰ` centred at the natural representative `a.val`. This file
expands the same function around any other point `x` of the disc, and shows that the stored
coefficients are one choice among isometrically equivalent ones.

**Translation of coefficient sequences.** For `b ∈ ℤ_p`, substituting `w ↦ b + w` in a power
series `∑ₙ dₙ wⁿ` with coefficients `d ∈ C₀(ℕ, E)` tending to zero gives the series with the
coefficients

`(taylor b d)ⱼ = ∑ₙ (n choose j) bⁿ⁻ʲ • dₙ`,

the re-expansion `TauCeti.AnalyticStage.reexpand b 1 d` along `b + w`. Because `‖b‖ ≤ 1` and the
binomial coefficients are integers, `TauCeti.AnalyticStage.taylor S b` is a linear isometry
equivalence of `C₀(ℕ, E)`, with inverse the translation by `-b`; translations compose by
addition, and the translated series takes at `w` the value of the original one at `b + w`. This
needs neither a field of coefficients nor a multiplicative norm on `E`: it holds for every complete
ultrametric normed `ℤ_p`-module with contractive action, including torsion modules. It is the
module-valued counterpart of the Taylor translations `PowerSeries.IsRestricted.taylor` and
`TauCeti.MvPowerSeries.restrictedTranslateEquiv` of restricted series over a ring.

**Expansion at an arbitrary centre.** For `x ∈ ℤ_p`, write `x = a.val + pʰ u` with `a` the class
of `x` and `u` its disc coordinate (`PadicInt.discHomeomorph`). The expansion of `c` at `x` is

`TauCeti.AnalyticStage.expansionAt S x c = taylor u (c(a, ·))`,

the coefficient sequence of the series of `c` on the disc of `a` re-centred at `x`: its value at
`w` is the value of `c` at `x + pʰ w`, and its constant term is the value of `c` at `x`. It has the
same norm as the coefficients of `c` on the disc of `x`, so re-centring loses nothing, and at the
natural representative `a.val` it returns the stored coefficients. Moving the centre inside the
disc, from `x` to `x + pʰ b`, translates the expansion by `b`. When multiplication by `p` is
injective on `E`, the expansion is the only null sequence whose series takes these values, by the
identity theorem `TauCeti.eq_zero_of_forall_tsum_pow_smul_eq_zero`. Without that hypothesis
uniqueness fails: over `E = ℤ/pℤ` the nonzero coefficients of `w ^ p - w` give a series vanishing at
every point of `ℤ_p`.

**Translation on the stage.** Translation by `x` on the stage
(`TauCeti.AnalyticStage.translate`) is read off from these expansions: on the disc of `a`, the
translate of `c` by `x` has the coefficients of the expansion of `c` at `x + a.val`. More generally,
the expansion at `y` of the translate by `x` is the expansion at `x + y`. In particular,
translation by an element `pʰ b` of `pʰℤ_p` maps every disc to itself and translates each of its
series by `b`.

## Main definitions

* `TauCeti.AnalyticStage.taylor S b`: translation `w ↦ b + w` of null coefficient sequences, as
  an isometric automorphism of `C₀(ℕ, E)`.
* `TauCeti.AnalyticStage.expansionAt S x`: the expansion `LA_h(E) →L[S] C₀(ℕ, E)` of a stage
  vector at the centre `x`.

## Main results

* `TauCeti.AnalyticStage.taylor_taylor`, `TauCeti.AnalyticStage.taylor_symm`,
  `TauCeti.AnalyticStage.tsum_pow_smul_taylor`: translations compose by addition, are inverted by
  the opposite translation and evaluate to `w ↦ ∑ₙ (b + w)ⁿ • dₙ`.
* `TauCeti.AnalyticStage.hasSum_pow_smul_expansionAt`,
  `TauCeti.AnalyticStage.expansionAt_apply_zero`: the expansion at `x` evaluates to
  `w ↦ c(x + pʰ w)`.
* `TauCeti.AnalyticStage.norm_expansionAt`: re-centring preserves the norm of the coefficients.
* `TauCeti.AnalyticStage.expansionAt_natCast_val`,
  `TauCeti.AnalyticStage.expansionAt_add_pow_mul`: the expansion at a natural representative is
  the stored series, and moving the centre by `pʰ b` translates the expansion by `b`.
* `TauCeti.AnalyticStage.eq_expansionAt_iff`: uniqueness of the expansion when multiplication by
  `p` on `E` is injective.
* `TauCeti.AnalyticStage.expansionAt_transition_apply`: raising the level multiplies the
  coefficient of degree `j` of every expansion by `pʲ`.
* `TauCeti.AnalyticStage.taylor_eq_taylor_padicInt`,
  `TauCeti.AnalyticStage.expansionAt_eq_expansionAt_padicInt`,
  `TauCeti.AnalyticStage.taylor_compLeft`, `TauCeti.AnalyticStage.expansionAt_compLeft`:
  independence of the scalar ring and naturality in the coefficient module.
* `TauCeti.AnalyticStage.curryEquiv_translate`,
  `TauCeti.AnalyticStage.curryEquiv_translate_pow_mul`,
  `TauCeti.AnalyticStage.expansionAt_translate`: the coefficients of a translate on each disc, and
  its expansion at every centre.

## References

* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964), 117–180.
* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.4.
* S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean Analysis*, §5.1.
-/

public section

open Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti.AnalyticStage

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

/-! ### Translation of null coefficient sequences -/

omit [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E] in
/-- The column of degree `n` of the matrix of the translation vanishes above degree `n`. -/
private theorem tendsto_reexpandScalar_one (b : ℤ_[p]) (n : ℕ) :
    Tendsto (fun j ↦ reexpandScalar b 1 n j) cofinite (𝓝 0) :=
  tendsto_nhds_of_eventually_eq <| by
    rw [Nat.cofinite_eq_atTop]
    exact (eventually_gt_atTop n).mono fun j hj ↦ reexpandScalar_of_lt b 1 hj

variable (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- **Translation of null coefficient sequences.** For `b ∈ ℤ_p`, the coefficients `d` of a power
series `∑ₙ dₙ wⁿ` go to the coefficients of `∑ₙ dₙ (b + w)ⁿ`, namely
`∑ₙ (n choose j) bⁿ⁻ʲ • dₙ` in degree `j`. This is an isometric automorphism of `C₀(ℕ, E)`, linear
over every scalar ring `S` acting on `E` compatibly with `ℤ_p`: its matrix is upper triangular
with unit diagonal and entries in `ℤ_p`. -/
noncomputable def taylor (b : ℤ_[p]) : C₀(ℕ, E) ≃ₗᵢ[S] C₀(ℕ, E) :=
  Matrix.toZeroAtInftySMulLinearIsometryEquiv S (.of fun j n ↦ reexpandScalar b 1 n j)
    (fun n ↦ by simpa using tendsto_reexpandScalar_one b n) (fun _ _ ↦ PadicInt.norm_le_one _)
    (fun _ ↦ by simp [reexpandScalar_def]) (fun _ _ ↦ by simp [reexpandScalar_def]) (c := 0)
    zero_lt_one fun _ _ hji ↦ by simp [reexpandScalar_of_lt b 1 hji]

/-- The coefficient of `wʲ` in the translate of `∑ₙ dₙ wⁿ` by `b` is the re-expansion
`∑ₙ (n choose j) bⁿ⁻ʲ • dₙ` of `d` along `b + w`. -/
@[simp]
theorem taylor_apply (b : ℤ_[p]) (d : C₀(ℕ, E)) (j : ℕ) : taylor S b d j = reexpand b 1 d j := by
  rw [taylor, Matrix.toZeroAtInftySMulLinearIsometryEquiv_apply, Matrix.toZeroAtInftySMulCLM_apply,
    reexpand_def]
  simp only [Matrix.of_apply]

/-- Translating by `0` is the identity. -/
@[simp]
theorem taylor_zero (d : C₀(ℕ, E)) : taylor S (0 : ℤ_[p]) d = d := by
  ext j
  simp

/-- Translations compose by addition. -/
theorem taylor_taylor (b b' : ℤ_[p]) (d : C₀(ℕ, E)) :
    taylor S b (taylor S b' d) = taylor S (b + b') d := by
  ext j
  rw [taylor_apply, taylor_apply,
    show (taylor S b' d : ℕ → E) = reexpand b' 1 d from funext (taylor_apply S b' d),
    reexpand_reexpand d.tendsto_cofinite, one_mul, one_mul, add_comm]

/-- The inverse of the translation by `b` is the translation by `-b`. -/
@[simp]
theorem taylor_symm (b : ℤ_[p]) : (taylor (E := E) S b).symm = taylor S (-b) :=
  LinearIsometryEquiv.ext fun d ↦ (taylor S b).symm_apply_eq.mpr <| by
    rw [taylor_taylor, add_neg_cancel, taylor_zero]

/-- **Translated series take translated values.** The translate of `∑ₙ dₙ wⁿ` by `b` takes at
`w` the value of the original series at `b + w`. -/
theorem tsum_pow_smul_taylor (b w : ℤ_[p]) (d : C₀(ℕ, E)) :
    ∑' j, w ^ j • taylor S b d j = ∑' n, (b + w) ^ n • d n := by
  simpa using tsum_pow_smul_reexpand d.tendsto_cofinite b 1 w

/-- The translate of a coefficient sequence does not depend on the auxiliary scalar ring `S`. -/
theorem taylor_eq_taylor_padicInt (b : ℤ_[p]) (d : C₀(ℕ, E)) :
    taylor S b d = taylor ℤ_[p] b d := by
  ext j
  rw [taylor_apply, taylor_apply]

/-- Translation commutes with any uniformly bounded coefficient map compatible with `ℤ_p`. -/
theorem taylor_compLeft {F : Type*} [NormedAddCommGroup F] [Module ℤ_[p] F]
    [IsBoundedSMul ℤ_[p] F] [IsUltrametricDist F] [CompleteSpace F] [Module S F]
    [ContinuousConstSMul S F] [SMulCommClass ℤ_[p] S F] [LinearMap.CompatibleSMul E F ℤ_[p] S]
    (φ : E →L[S] F) (hφ : ∃ C, ∀ e, ‖φ e‖ ≤ C * ‖e‖) (b : ℤ_[p]) (d : C₀(ℕ, E)) :
    taylor S b (compLeft φ hφ d) = compLeft φ hφ (taylor S b d) := by
  ext j
  rw [taylor_apply, compLeft_apply, taylor_apply, reexpand_def, reexpand_def]
  simpa only [compLeft_apply, ContinuousLinearMap.map_smul_of_tower] using
    ((summable_smul_of_tendsto_of_norm_le_one d.tendsto_cofinite
      fun n ↦ PadicInt.norm_le_one (reexpandScalar b 1 n j)).hasSum.mapL φ).tsum_eq

/-! ### Expansion at an arbitrary centre -/

variable {h : ℕ}

/-- **The expansion of a stage vector at the centre `x`.** Writing `x = a.val + pʰ u` with `a` the
residue class of `x` modulo `pʰ` and `u` its disc coordinate, the expansion of `c ∈ LA_h(E)` at `x`
is the translate by `u` of the coefficients `c(a, ·)` of its series on the disc of `a`: the
coefficients of the power series in `w` whose value at `w` is the value of `c` at `x + pʰ w`. -/
noncomputable def expansionAt (x : ℤ_[p]) : AnalyticStage p h E →L[S] C₀(ℕ, E) :=
  (taylor S ((PadicInt.discHomeomorph p h).symm x).2).toLinearIsometry.toContinuousLinearMap.comp
    ((evalCLM S ((PadicInt.discHomeomorph p h).symm x).1).comp
      (curryEquiv S E).toLinearIsometry.toContinuousLinearMap)

/-- The expansion at `x` translates the series on the disc of `x` by the disc coordinate of
`x`. -/
theorem expansionAt_eq_taylor (x : ℤ_[p]) (c : AnalyticStage p h E) :
    expansionAt S x c = taylor S ((PadicInt.discHomeomorph p h).symm x).2
      (curryEquiv S E c (PadicInt.toZModPow h x)) := by
  simp [expansionAt]

/-- The coefficient of `wʲ` in the expansion of `c` at `x` is the re-expansion along `u + w` of
the coefficients of `c` on the disc of `x`, where `u` is the disc coordinate of `x`. -/
theorem expansionAt_apply (x : ℤ_[p]) (c : AnalyticStage p h E) (j : ℕ) :
    expansionAt S x c j = reexpand ((PadicInt.discHomeomorph p h).symm x).2 1
      (fun n ↦ c (PadicInt.toZModPow h x, n)) j := by
  rw [expansionAt_eq_taylor, taylor_apply]
  exact congrArg (fun f ↦ reexpand _ 1 f j) (funext fun n ↦ curryEquiv_apply_apply c _ n)

/-- **The expansion at `x` evaluates to `c` near `x`.** Its power series converges at every
`w ∈ ℤ_p` to the value of `c` at `x + pʰ w`. -/
theorem hasSum_pow_smul_expansionAt (x w : ℤ_[p]) (c : AnalyticStage p h E) :
    HasSum (fun j ↦ w ^ j • expansionAt S x c j) (eval S c (x + (p : ℤ_[p]) ^ h * w)) := by
  refine (summable_smul_of_tendsto_of_norm_le_one (expansionAt S x c).tendsto_cofinite
    fun _ ↦ PadicInt.norm_le_one _).hasSum_iff.mpr ?_
  conv_rhs => rw [← PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm h x]
  rw [add_assoc, ← mul_add, eval_natCast_val_add_mul, expansionAt_eq_taylor, tsum_pow_smul_taylor]
  simp

/-- The constant term of the expansion at `x` is the value of `c` at `x`. -/
@[simp]
theorem expansionAt_apply_zero (x : ℤ_[p]) (c : AnalyticStage p h E) :
    expansionAt S x c 0 = eval S c x := by
  simp [expansionAt_apply, reexpand_def, eval_apply]

/-- Re-centring preserves norms: the expansion at `x` has the norm of the coefficients of `c` on
the disc of `x`. -/
@[simp]
theorem norm_expansionAt (x : ℤ_[p]) (c : AnalyticStage p h E) :
    ‖expansionAt S x c‖ = ‖curryEquiv S E c (PadicInt.toZModPow h x)‖ := by
  rw [expansionAt_eq_taylor, LinearIsometryEquiv.norm_map]

/-- The expansion at any centre is bounded by the norm of the stage vector. -/
theorem norm_expansionAt_le (x : ℤ_[p]) (c : AnalyticStage p h E) : ‖expansionAt S x c‖ ≤ ‖c‖ := by
  rw [norm_expansionAt, ← (curryEquiv S E).norm_map c]
  exact norm_coe_le_norm _ _

/-- At the natural representative `a.val` of a class `a`, the expansion is the series of `c` on
the disc of `a`. -/
theorem expansionAt_natCast_val (a : ZMod (p ^ h)) (c : AnalyticStage p h E) :
    expansionAt S (a.val : ℤ_[p]) c = curryEquiv S E c a := by
  have ha : (a.val : ℤ_[p]) = (a.val : ℤ_[p]) + (p : ℤ_[p]) ^ h * 0 := by simp
  rw [expansionAt_eq_taylor, ha, PadicInt.discHomeomorph_symm_natCast_val_add_mul,
    PadicInt.toZModPow_natCast_val_add_mul, taylor_zero]

/-- **Changing the centre within a disc.** Moving the centre from `x` to `x + pʰ b`, in the same
disc, translates the expansion by `b`. -/
theorem expansionAt_add_pow_mul (x b : ℤ_[p]) (c : AnalyticStage p h E) :
    expansionAt S (x + (p : ℤ_[p]) ^ h * b) c = taylor S b (expansionAt S x c) := by
  have hx : x + (p : ℤ_[p]) ^ h * b = ((PadicInt.toZModPow h x).val : ℤ_[p]) +
      (p : ℤ_[p]) ^ h * (((PadicInt.discHomeomorph p h).symm x).2 + b) := by
    conv_lhs => rw [← PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm h x]
    ring
  rw [expansionAt_eq_taylor, hx, PadicInt.discHomeomorph_symm_natCast_val_add_mul,
    PadicInt.toZModPow_natCast_val_add_mul, add_comm, ← taylor_taylor, ← expansionAt_eq_taylor]

/-- **Uniqueness of the expansion.** If multiplication by `p` on `E` is injective, the expansion
of `c` at `x` is the only null sequence whose power series takes at every `w ∈ ℤ_p` the value of
`c` at `x + pʰ w`. -/
theorem eq_expansionAt_iff (hpE : IsSMulRegular E (p : ℤ_[p])) {x : ℤ_[p]}
    {c : AnalyticStage p h E} {d : C₀(ℕ, E)} :
    d = expansionAt S x c ↔
      ∀ w : ℤ_[p], HasSum (fun j ↦ w ^ j • d j) (eval S c (x + (p : ℤ_[p]) ^ h * w)) := by
  refine ⟨fun hd w ↦ hd ▸ hasSum_pow_smul_expansionAt S x w c, fun hd ↦ ?_⟩
  have h0 := eq_zero_of_forall_tsum_pow_smul_eq_zero hpE
    (d - expansionAt S x c).tendsto_cofinite fun w ↦ by
      simpa [smul_sub] using ((hd w).sub (hasSum_pow_smul_expansionAt S x w c)).tsum_eq
  exact sub_eq_zero.mp (DFunLike.coe_injective h0)

/-- The expansion of a stage vector does not depend on the auxiliary scalar ring `S`. -/
theorem expansionAt_eq_expansionAt_padicInt (x : ℤ_[p]) (c : AnalyticStage p h E) :
    expansionAt S x c = expansionAt ℤ_[p] x c := by
  ext j
  rw [expansionAt_apply, expansionAt_apply]

/-- Expansion commutes with any uniformly bounded coefficient map compatible with `ℤ_p`. -/
theorem expansionAt_compLeft {F : Type*} [NormedAddCommGroup F] [Module ℤ_[p] F]
    [IsBoundedSMul ℤ_[p] F] [IsUltrametricDist F] [CompleteSpace F] [Module S F]
    [ContinuousConstSMul S F] [SMulCommClass ℤ_[p] S F] [LinearMap.CompatibleSMul E F ℤ_[p] S]
    (φ : E →L[S] F) (hφ : ∃ C, ∀ e, ‖φ e‖ ≤ C * ‖e‖) (x : ℤ_[p]) (c : AnalyticStage p h E) :
    expansionAt S x (compLeft φ hφ c) = compLeft φ hφ (expansionAt S x c) := by
  rw [expansionAt_eq_taylor, expansionAt_eq_taylor, curryEquiv_compLeft, compLeft_apply,
    taylor_compLeft]

/-- **Expansion after raising the level.** The disc coordinate of level `h + 1` is `p` times
finer than that of level `h`, so the coefficient of degree `j` of the expansion at `x` is
multiplied by `pʲ` by the transition. -/
theorem expansionAt_transition_apply (x : ℤ_[p]) (c : AnalyticStage p h E) (j : ℕ) :
    expansionAt S x (transition S c) j = (p : ℤ_[p]) ^ j • expansionAt S x c j := by
  -- Write `x = a'.val + pʰ⁺¹ v`; then `x = a.val + pʰ (b + p v)` at level `h`, where `a` is the
  -- class of `a'` modulo `pʰ` and `b = ⌊a'.val / pʰ⌋`.
  obtain ⟨⟨a', v⟩, rfl⟩ := (PadicInt.discHomeomorph p (h + 1)).surjective x
  set a : ZMod (p ^ h) := (a'.val : ZMod (p ^ h))
  set b : ℤ_[p] := ((a'.val / p ^ h : ℕ) : ℤ_[p])
  have hx : (a'.val : ℤ_[p]) + (p : ℤ_[p]) ^ (h + 1) * v =
      (a.val : ℤ_[p]) + (p : ℤ_[p]) ^ h * (b + p * v) := by
    rw [PadicInt.natCast_eq_natCast_val_add_mul h a'.val]
    ring
  rw [PadicInt.discHomeomorph_apply]
  conv_rhs => rw [hx]
  simp only [expansionAt_apply, PadicInt.discHomeomorph_symm_natCast_val_add_mul,
    PadicInt.toZModPow_natCast_val_add_mul, transition_apply]
  -- Both sides are re-expansions of `c(a, ·)` along `b + p v` and scaled by `p`.
  rw [reexpand_reexpand (tendsto_apply_mk c a), ← reexpand_zero_left,
    reexpand_reexpand (tendsto_apply_mk c a)]
  simp [b]

/-! ### Translation on the stage in disc coordinates -/

/-- Summing the carry-binomial formula for `comul` against the powers of `w` re-expands along
`q + w`: the coefficient of `uⁱ wʲ` in `∑ₙ (q + u + w)ⁿ • eₙ`, summed against `wʲ`, is the
coefficient of `uⁱ`. -/
private theorem tsum_pow_smul_tsum_comulScalar_smul (q w : ℤ_[p]) {e : ℕ → E}
    (he : Tendsto e cofinite (𝓝 0)) (i : ℕ) :
    ∑' j, w ^ j • ∑' n, (((i + j).choose i : ℤ_[p]) * (n.choose (i + j) : ℤ_[p]) *
      q ^ (n - (i + j))) • e n = reexpand (q + w) 1 e i := by
  -- The inner sum is `((i + j) choose i) • reexpand q 1 e (i + j)`.
  have hinner : ∀ j, ∑' n, (((i + j).choose i : ℤ_[p]) * (n.choose (i + j) : ℤ_[p]) *
      q ^ (n - (i + j))) • e n = ((i + j).choose i : ℤ_[p]) • reexpand q 1 e (i + j) := by
    intro j
    rw [reexpand_def, ← (summable_smul_of_tendsto_of_norm_le_one he
      fun _ ↦ PadicInt.norm_le_one _).tsum_const_smul]
    refine tsum_congr fun n ↦ ?_
    rw [smul_smul, reexpandScalar_def]
    congr 1
    ring
  -- Re-expanding along `q + v` and then along `v = w + u` is re-expanding along `q + w + u`; the
  -- second re-expansion has no terms of degree below `i`, so its sum starts at `n = i`.
  have hcomp : reexpand (q + w) 1 e i = reexpand w 1 (reexpand q 1 e) i := by
    rw [reexpand_reexpand he, one_mul, one_mul]
  have hsupp : Function.support (fun n ↦ reexpandScalar w 1 n i • reexpand q 1 e n) ⊆
      Set.range fun j ↦ j + i := fun n hn ↦ by
    have hin : i ≤ n := by
      by_contra hni
      exact hn (by simp [reexpandScalar_of_lt w 1 (not_le.mp hni)])
    exact ⟨n - i, Nat.sub_add_cancel hin⟩
  rw [hcomp, reexpand_def, ← (add_left_injective i).tsum_eq hsupp]
  refine tsum_congr fun j ↦ ?_
  rw [hinner, smul_smul, reexpandScalar_def, Nat.add_sub_cancel, add_comm j]
  congr 1
  ring

/-- **Translation in disc coordinates.** On the disc of `a`, the translate of `c` by `x` has the
coefficients of the expansion of `c` at `x + a.val`. -/
theorem curryEquiv_translate (x : ℤ_[p]) (c : AnalyticStage p h E) (a : ZMod (p ^ h)) :
    curryEquiv S E (translate S x c) a = expansionAt S (x + (a.val : ℤ_[p])) c := by
  -- The point `x + a.val` lies in the disc of `a + t`, where `t` is the class of `x`, at the
  -- coordinate `q + u`, where `u` is the disc coordinate of `x` and `q` is the carry from adding
  -- the natural representatives of `a` and `t`.
  have hsymm : (PadicInt.discHomeomorph p h).symm (x + (a.val : ℤ_[p])) =
      (a + PadicInt.toZModPow h x, (((a.val + (PadicInt.toZModPow h x).val) / p ^ h : ℕ) : ℤ_[p]) +
        ((PadicInt.discHomeomorph p h).symm x).2) := by
    refine (PadicInt.discHomeomorph p h).symm_apply_eq.mpr ?_
    have hadd := PadicInt.discHomeomorph_add h a (PadicInt.toZModPow h x) 0
      ((PadicInt.discHomeomorph p h).symm x).2
    have hx := PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm h x
    simp only [PadicInt.discHomeomorph_apply, mul_zero, add_zero] at hadd ⊢
    linear_combination hadd - hx
  have h1 : PadicInt.toZModPow h (x + (a.val : ℤ_[p])) = a + PadicInt.toZModPow h x :=
    (PadicInt.fst_discHomeomorph_symm h _).symm.trans (congrArg Prod.fst hsymm)
  ext j
  rw [curryEquiv_apply_apply, ← eval_comulCurried_apply, eval_apply, expansionAt_apply, h1,
    congrArg Prod.snd hsymm]
  simp only [comulCurried_apply_apply, comul_apply]
  exact tsum_pow_smul_tsum_comulScalar_smul _ _ (tendsto_apply_mk c _) j

/-- Translation by an element `pʰ b` of `pʰℤ_p` maps every disc to itself and translates the
series of each disc by `b`. -/
theorem curryEquiv_translate_pow_mul (b : ℤ_[p]) (c : AnalyticStage p h E) (a : ZMod (p ^ h)) :
    curryEquiv S E (translate S ((p : ℤ_[p]) ^ h * b) c) a = taylor S b (curryEquiv S E c a) := by
  rw [curryEquiv_translate, add_comm, expansionAt_add_pow_mul, expansionAt_natCast_val]

/-- **Expansion of a translate.** The expansion at `y` of the translate of `c` by `x` is the
expansion of `c` at `x + y`. -/
@[simp]
theorem expansionAt_translate (x y : ℤ_[p]) (c : AnalyticStage p h E) :
    expansionAt S y (translate S x c) = expansionAt S (x + y) c := by
  conv_rhs => rw [← PadicInt.natCast_val_toZModPow_add_mul_snd_discHomeomorph_symm h y]
  rw [expansionAt_eq_taylor, curryEquiv_translate, ← add_assoc, expansionAt_add_pow_mul]

end TauCeti.AnalyticStage
