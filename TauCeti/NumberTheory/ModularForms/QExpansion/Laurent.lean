/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Residue.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Laurent
public import TauCeti.Analysis.Meromorphic.LaurentSeries
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.RingTheory.LaurentSeries.BoundedDenominators
public import TauCeti.RingTheory.LaurentSeries.Multiplication
public import TauCeti.RingTheory.LaurentSeries.Ramified
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.IdentityTheorem
import TauCeti.Analysis.Complex.UpperHalfPlane.QExpansion.Order
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Laurent `q`-expansions of functions meromorphic at `i∞`

Let `h > 0` and let `f` be a function on the upper half-plane whose cusp function
`UpperHalfPlane.cuspFunction h f`, the function of `q = exp (2 π i τ / h)` attached to `f`, is
meromorphic at `q = 0`. This is the condition that `f` is meromorphic at `i∞`; unlike for modular
forms, `f` may have poles in the upper half-plane, and a pole at the cusp. Such an `f` has a
**Laurent `q`-expansion** `TauCeti.UpperHalfPlane.laurentQExpansion h f`, a formal Laurent series
over `ℂ`: if the pole at `q = 0` has order at most `k`, then `𝕢 ^ k * f` has an analytic cusp
function, and the Laurent `q`-expansion is the `q`-expansion of `𝕢 ^ k * f` shifted down by `k`.
The result does not depend on `k` (`TauCeti.UpperHalfPlane.laurentQExpansion_eq`), and it agrees
with Mathlib's `UpperHalfPlane.qExpansion` when the cusp function is analytic at `0`, in which case
its constant term is the value of the cusp function at `0`.

The Laurent `q`-expansion is compatible with the field operations: it is additive and
multiplicative, and it commutes with scalars, powers, finite sums and products, inverses, quotients
and polynomials. It only depends on the cusp function on a punctured neighbourhood of `0`. Its order
is the order of the cusp function at `0`, so it vanishes exactly when the cusp function vanishes
near `0`, and for a periodic function it converges to the function sufficiently high in the upper
half-plane. This gives the `q`-expansion principle: two periodic functions meromorphic at `i∞` have
the same Laurent `q`-expansion exactly when they agree near `i∞`. Passing from the period `h` to a
multiple `d * h` substitutes `q ^ d` for `q`, so whether the expansion has bounded denominators does
not depend on the period. Meromorphy at `i∞` passes to the multiple `d * h` of the period and, for
holomorphic `h`-periodic functions, descends back from `d * h` to `h`.

These are the expansions at `i∞` through which modular functions, and fields of modular
functions with prescribed Fourier coefficients, are described. Compare
`TauCeti.Subgroup.CuspDatum.laurentQExpansion`, which expands functions holomorphic on the whole
upper half-plane at an arbitrary cusp of a Fuchsian group, for a chosen growth exponent; by
`TauCeti.Subgroup.CuspDatum.laurentQExpansion_eq_upperHalfPlane_laurentQExpansion` it is the
expansion here of the function read in the scaling coordinate of the cusp.

## Main declarations

* `TauCeti.UpperHalfPlane.laurentQExpansion`: the Laurent `q`-expansion at `i∞`.
* `TauCeti.UpperHalfPlane.laurentQExpansion_eq`: its description through any admissible twisting
  exponent, `TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul` for any
  exponent making the twisted cusp function analytic, and
  `TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt` at analytic points, where
  `TauCeti.UpperHalfPlane.qExpansion_eq_map_iff_laurentQExpansion_eq_mapRingHom` compares
  coefficient maps of the two expansions.
* `TauCeti.UpperHalfPlane.laurentQExpansion_eq_laurentSeries_mk`: it is the Laurent expansion of
  the meromorphic germ of the cusp function.
* `TauCeti.UpperHalfPlane.laurentQExpansion_add`, `TauCeti.UpperHalfPlane.laurentQExpansion_mul`,
  `TauCeti.UpperHalfPlane.laurentQExpansion_inv` and their companions: the field operations.
* `TauCeti.UpperHalfPlane.laurentQExpansion_aeval`: the expansion of a polynomial in `f`.
* `TauCeti.UpperHalfPlane.orderTop_laurentQExpansion`: the order at `i∞`.
* `TauCeti.UpperHalfPlane.laurentQExpansion_eq_zero_iff`: uniqueness of the expansion.
* `TauCeti.UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg`: the
  cusp function is analytic at `0` exactly when the expansion has no negative powers of `q`.
* `TauCeti.UpperHalfPlane.hasSum_laurentQExpansion`: convergence near `i∞`.
* `TauCeti.UpperHalfPlane.exists_tendstoLocallyUniformlyOn_poleCleared_laurentQExpansion`:
  locally uniform convergence on a disk after clearing a prescribed bound on the cusp pole.
* `TauCeti.UpperHalfPlane.exists_tendstoLocallyUniformlyOn_poleCleared_laurentQExpansion_atImInfty`:
  the corresponding locally uniform convergence on a sufficiently high half-plane for a periodic
  function.
* `TauCeti.UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero`: without negative powers, the
  function tends to the constant coefficient at `i∞`.
* `TauCeti.UpperHalfPlane.isBoundedAtImInfty_iff_orderTop_laurentQExpansion_nonneg`,
  `TauCeti.UpperHalfPlane.isZeroAtImInfty_iff_orderTop_laurentQExpansion_pos`: boundedness and
  vanishing at `i∞` in terms of the expansion.
* `TauCeti.UpperHalfPlane.laurentQExpansion_eq_laurentQExpansion_iff`: the `q`-expansion
  principle, and `TauCeti.UpperHalfPlane.eq_of_laurentQExpansion_eq`: a holomorphic function
  meromorphic at `i∞` is determined by its expansion.
* `TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul`: the expansion at period `d * h` is the
  expansion at period `h` in the variable `q ^ d`, and
  `TauCeti.UpperHalfPlane.hasBoundedDenominators_laurentQExpansion_pnat_mul_iff`: bounded
  denominators at `i∞` do not depend on the period.
* `TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul` and
  `TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_pnat_mul`: meromorphy at `i∞` passes to a
  multiple of the period and, for holomorphic functions, descends to a smaller period.
* `TauCeti.UpperHalfPlane.laurentQExpansion_qParam_zpow_mul`: multiplying by the `z`-th power of
  the `q`-parameter multiplies the expansion of a function meromorphic at `i∞` by `X ^ z`.
* `TauCeti.UpperHalfPlane.laurentQExpansion_qParam_zpow_mul_pnat_mul`: at width `t * w`,
  multiplying by an integer power of the width-`t * w` parameter reindexes the width-`w`
  expansion by `HahnSeries.single z 1 * LaurentSeries.expand ℂ t a`.
* `TauCeti.Subgroup.CuspDatum.laurentQExpansion_eq_upperHalfPlane_laurentQExpansion`: agreement
  with the Laurent expansion at a cusp of a Fuchsian group.

## References

* Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §2.1 (functions meromorphic at a cusp and their Laurent expansions in
  the local parameter at the cusp).
* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, §1.1 and §2.4.
-/

public noncomputable section

open UpperHalfPlane Filter Topology Function
open scoped Manifold Matrix MatrixGroups

namespace TauCeti.UpperHalfPlane

variable {h : ℝ} {f g : ℍ → ℂ}

local notation "𝕢" => Function.Periodic.qParam

/-! ### Twisting by powers of the `q`-parameter -/

/-- The cusp function of `f` has a pole of order at most `k` at `0` exactly when twisting it by
`q ^ k` gives a nonnegative order. -/
private theorem neg_le_meromorphicOrderAt_iff {k : ℕ} (hf : MeromorphicAt (cuspFunction h f) 0) :
    ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0 ↔
      0 ≤ meromorphicOrderAt (fun q ↦ q ^ k * cuspFunction h f q) 0 := by
  rw [meromorphicOrderAt_pow_mul_cuspFunction hf]
  cases meromorphicOrderAt (cuspFunction h f) 0 using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    rw [WithTop.coe_le_coe, ← WithTop.coe_natCast, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_le_coe]
    omega

/-- If the cusp function of `f` is meromorphic at `0` with a pole of order at most `k`, then the
cusp function of `𝕢 ^ k * f` is analytic at `0`. -/
theorem analyticAt_cuspFunction_qParam_pow_mul {k : ℕ}
    (hf : MeromorphicAt (cuspFunction h f) 0)
    (hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0) :
    AnalyticAt ℂ (cuspFunction h (fun τ ↦ 𝕢 h τ ^ k * f τ)) 0 := by
  rcases le_or_gt h 0 with hh | hh
  · exact analyticAt_const.congr (cuspFunction_eventuallyEq_const_of_nonpos hh _).symm
  have hψ : MeromorphicAt (fun q ↦ q ^ k * cuspFunction h f q) 0 :=
    (analyticAt_id.pow k).meromorphicAt.mul hf
  have han := hψ.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
    ((neg_le_meromorphicOrderAt_iff hf).mp hk)
  refine han.congr (cuspFunction_eventuallyEq_nhds_of_continuousAt ?_ han.continuousAt).symm
  exact (cuspFunction_qParam_pow_mul_eventuallyEq hh k f).trans hψ.eq_nhdsNE_toMeromorphicNFAt

/-! ### The Laurent `q`-expansion -/

/-- The pole order of `f` at `i∞`, as a natural number: the order of the pole at `0` of the cusp
function of `f`, and `0` if there is no pole. -/
private def cuspPoleOrder (h : ℝ) (f : ℍ → ℂ) : ℕ :=
  (-(meromorphicOrderAt (cuspFunction h f) 0).untop₀).toNat

/-- The pole order bounds the order of the cusp function from below. -/
private theorem neg_cuspPoleOrder_le (h : ℝ) (f : ℍ → ℂ) :
    ((-(cuspPoleOrder h f : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0 := by
  cases hn : meromorphicOrderAt (cuspFunction h f) 0 using WithTop.recTopCoe with
  | top => exact le_top
  | coe n =>
    simp only [cuspPoleOrder, hn, WithTop.untop₀_coe]
    exact WithTop.coe_le_coe.mpr (by omega)

/-- Some twisting exponent `k` bounds the order of the cusp function of `f` at `0` from below by
`-k`, so that `𝕢 ^ k * f` has an analytic cusp function when that of `f` is meromorphic. -/
theorem exists_neg_le_meromorphicOrderAt_cuspFunction (h : ℝ) (f : ℍ → ℂ) :
    ∃ k : ℕ, ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0 :=
  ⟨_, neg_cuspPoleOrder_le h f⟩

/-- The orders at zero of a finite family of cusp functions have a common lower bound. -/
theorem exists_forall_neg_le_meromorphicOrderAt_cuspFunction {ι : Type*} [Finite ι]
    (w : ℝ) (f : ι → ℍ → ℂ) :
    ∃ K : ℕ, ∀ i, ((-K : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction w (f i)) 0 := by
  choose k hk using fun i ↦ exists_neg_le_meromorphicOrderAt_cuspFunction w (f i)
  obtain ⟨K, hK⟩ := Finite.exists_le k
  exact ⟨K, fun i ↦ le_trans (WithTop.coe_le_coe.mpr (by
    have := hK i
    omega)) (hk i)⟩

/-- The **Laurent `q`-expansion** of a function `f` on the upper half-plane at `i∞`, in the
`q`-parameter `q = exp (2 π i τ / h)`. When the cusp function of `f` is meromorphic at `q = 0`
with a pole of order `k`, then `𝕢 ^ k * f` has an analytic cusp function, and the Laurent
expansion is its `q`-expansion shifted down by `k`. -/
def laurentQExpansion (h : ℝ) (f : ℍ → ℂ) : LaurentSeries ℂ :=
  HahnSeries.single (-(cuspPoleOrder h f : ℤ)) 1 *
    (qExpansion h (fun τ ↦ 𝕢 h τ ^ cuspPoleOrder h f * f τ) : LaurentSeries ℂ)

/-- Multiplying a twisted `q`-expansion by `X ^ m` twists further by `𝕢 ^ m`. -/
private theorem qExpansion_qParam_pow_add_mul (hh : 0 < h) {k : ℕ} (m : ℕ)
    (hk : AnalyticAt ℂ (cuspFunction h (fun τ ↦ 𝕢 h τ ^ k * f τ)) 0) :
    qExpansion h (fun τ ↦ 𝕢 h τ ^ (k + m) * f τ) =
      PowerSeries.X ^ m * qExpansion h (fun τ ↦ 𝕢 h τ ^ k * f τ) := by
  have hfun : (fun τ : ℍ ↦ 𝕢 h τ ^ (k + m) * f τ) =
      (fun τ : ℍ ↦ 𝕢 h τ ^ m) * fun τ : ℍ ↦ 𝕢 h τ ^ k * f τ := by
    funext τ
    simp only [Pi.mul_apply]
    ring
  rw [hfun, qExpansion_mul (analyticAt_cuspFunction_qParam_pow h m) hk, qExpansion_qParam_pow hh]

/-- **Independence of the twisting exponent.** The Laurent `q`-expansion is the `q`-expansion of
`𝕢 ^ k * f` shifted down by `k`, for every `k` bounding the order of the pole at `i∞`. -/
theorem laurentQExpansion_eq (hh : 0 < h) (hf : MeromorphicAt (cuspFunction h f) 0) {k : ℕ}
    (hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0) :
    laurentQExpansion h f = HahnSeries.single (-(k : ℤ)) 1 *
      (qExpansion h (fun τ ↦ 𝕢 h τ ^ k * f τ) : LaurentSeries ℂ) := by
  have key : ∀ {k : ℕ}, ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0 →
      ∀ m : ℕ, HahnSeries.single (-((k + m : ℕ) : ℤ)) 1 *
        (qExpansion h (fun τ ↦ 𝕢 h τ ^ (k + m) * f τ) : LaurentSeries ℂ) =
        HahnSeries.single (-(k : ℤ)) 1 *
          (qExpansion h (fun τ ↦ 𝕢 h τ ^ k * f τ) : LaurentSeries ℂ) := by
    intro k hk m
    rw [qExpansion_qParam_pow_add_mul hh m (analyticAt_cuspFunction_qParam_pow_mul hf hk)]
    simp [HahnSeries.single_pow, ← mul_assoc, HahnSeries.single_mul_single]
  rw [laurentQExpansion, ← key (neg_cuspPoleOrder_le h f) k, add_comm, key hk]

/-- If the cusp function of `𝕢 ^ k * f` is analytic at `0`, then the Laurent `q`-expansion of `f`
is the `q`-expansion of `𝕢 ^ k * f` shifted down by `k`. -/
theorem laurentQExpansion_eq_of_analyticAt_qParam_pow_mul (hh : 0 < h) {k : ℕ}
    (hk : AnalyticAt ℂ (cuspFunction h (fun τ ↦ 𝕢 h τ ^ k * f τ)) 0) :
    laurentQExpansion h f = HahnSeries.single (-(k : ℤ)) 1 *
      (qExpansion h (fun τ ↦ 𝕢 h τ ^ k * f τ) : LaurentSeries ℂ) := by
  have htw := cuspFunction_qParam_pow_mul_eventuallyEq hh k f
  have heq : cuspFunction h f =ᶠ[𝓝[≠] 0]
      fun q ↦ (q ^ k)⁻¹ * cuspFunction h (fun τ ↦ 𝕢 h τ ^ k * f τ) q := by
    filter_upwards [htw, self_mem_nhdsWithin] with q h₁ hq
    rw [h₁, inv_mul_cancel_left₀ (pow_ne_zero k hq)]
  have hf : MeromorphicAt (cuspFunction h f) 0 :=
    ((analyticAt_id.pow k).meromorphicAt.inv.mul hk.meromorphicAt).congr heq.symm
  refine laurentQExpansion_eq hh hf ((neg_le_meromorphicOrderAt_iff hf).mpr ?_)
  rw [← meromorphicOrderAt_congr htw]
  exact hk.meromorphicOrderAt_nonneg

/-- The Laurent `q`-expansion of `f` is the Laurent expansion at `0` of the meromorphic germ of its
cusp function. -/
theorem laurentQExpansion_eq_laurentSeries_mk (hh : 0 < h)
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    laurentQExpansion h f = meromorphicGerms.laurentSeries 0 (meromorphicGerms.mk _ hf) := by
  obtain ⟨k, hk⟩ := exists_neg_le_meromorphicOrderAt_cuspFunction h f
  have han := analyticAt_cuspFunction_qParam_pow_mul hf hk
  rw [laurentQExpansion_eq hh hf hk, qExpansion_eq_taylorSeries han]
  refine (meromorphicGerms.laurentSeries_eq han ?_).symm
  rw [meromorphicGerms.coe_mk, Germ.coe_eq]
  filter_upwards [cuspFunction_qParam_pow_mul_eventuallyEq hh k f, self_mem_nhdsWithin]
    with q hq hq0
  rw [hq, sub_zero, inv_mul_cancel_left₀ (pow_ne_zero k hq0)]

/-- The pole order only depends on the cusp function off `q = 0`. -/
private theorem cuspPoleOrder_congr (hfg : cuspFunction h f =ᶠ[𝓝[≠] 0] cuspFunction h g) :
    cuspPoleOrder h f = cuspPoleOrder h g := by
  simp only [cuspPoleOrder, meromorphicOrderAt_congr hfg]

/-- When the cusp function of `f` is analytic at `0`, the Laurent `q`-expansion is the
`q`-expansion. -/
theorem laurentQExpansion_of_analyticAt (hf : AnalyticAt ℂ (cuspFunction h f) 0) :
    laurentQExpansion h f = qExpansion h f := by
  have hk : cuspPoleOrder h f = 0 := by simp [cuspPoleOrder, hf.meromorphicOrderAt_nonneg]
  rw [laurentQExpansion, hk]
  simp

/-- The Laurent `q`-expansion of a constant function is the constant Laurent series. -/
@[simp]
theorem laurentQExpansion_const (h : ℝ) (c : ℂ) :
    laurentQExpansion h (fun _ ↦ c) = HahnSeries.C c := by
  have hc : (fun _ : ℍ ↦ c) = c • (1 : ℍ → ℂ) := by
    funext
    simp
  have han : AnalyticAt ℂ (cuspFunction h (1 : ℍ → ℂ)) 0 := by
    rw [cuspFunction_one]
    exact analyticAt_const
  rw [laurentQExpansion_of_analyticAt (by rw [cuspFunction_const]; exact analyticAt_const), hc,
    qExpansion_smul han]
  simpa [qExpansion_one] using (HahnSeries.C_mul_eq_smul (r := c) (x := (1 : LaurentSeries ℂ))).symm

/-- The Laurent `q`-expansion of `1` is `1`. -/
@[simp]
theorem laurentQExpansion_one (h : ℝ) : laurentQExpansion h (1 : ℍ → ℂ) = 1 := by
  rw [Pi.one_def, laurentQExpansion_const, map_one]

/-- The Laurent `q`-expansion of `0` is `0`. -/
@[simp]
theorem laurentQExpansion_zero (h : ℝ) : laurentQExpansion h (0 : ℍ → ℂ) = 0 := by
  rw [Pi.zero_def, laurentQExpansion_const, map_zero]

/-- The Laurent `q`-expansion only depends on the cusp function off `q = 0`. -/
theorem laurentQExpansion_congr (hfg : cuspFunction h f =ᶠ[𝓝[≠] 0] cuspFunction h g) :
    laurentQExpansion h f = laurentQExpansion h g := by
  rcases le_or_gt h 0 with hh | hh
  · rw [laurentQExpansion_of_analyticAt
      (analyticAt_const.congr (cuspFunction_eventuallyEq_const_of_nonpos hh f).symm),
      laurentQExpansion_of_analyticAt
      (analyticAt_const.congr (cuspFunction_eventuallyEq_const_of_nonpos hh g).symm)]
    rw [qExpansion_congr hfg]
  rw [laurentQExpansion, laurentQExpansion, cuspPoleOrder_congr hfg, qExpansion_congr]
  refine (cuspFunction_qParam_pow_mul_eventuallyEq hh _ f).trans ?_
  refine EventuallyEq.trans ?_ (cuspFunction_qParam_pow_mul_eventuallyEq hh _ g).symm
  filter_upwards [hfg] with q hq
  rw [hq]

/-- For `h ≤ 0`, the Laurent `q`-expansion of `f` is the constant series with value
`f (Classical.choice inferInstance)`, the value of `f` at the junk value of `ofComplex`
outside `ℍ`. -/
theorem laurentQExpansion_of_nonpos (hh : h ≤ 0) (f : ℍ → ℂ) :
    laurentQExpansion h f = HahnSeries.C (f (Classical.choice inferInstance)) :=
  (laurentQExpansion_congr (by
    simpa using ((cuspFunction_eventuallyEq_const_of_nonpos hh f).filter_mono
      nhdsWithin_le_nhds : cuspFunction h f =ᶠ[𝓝[≠] 0] _))).trans (laurentQExpansion_const h _)

/-- When the cusp function of `f` is analytic at `0`, the constant term of the Laurent
`q`-expansion is the value of the cusp function at `0`. -/
theorem laurentQExpansion_coeff_zero_of_analyticAt
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) :
    (laurentQExpansion h f).coeff 0 = cuspFunction h f 0 := by
  rw [laurentQExpansion_of_analyticAt hf]
  simpa [UpperHalfPlane.qExpansion_coeff] using
    HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (qExpansion h f) 0

/-- **Coefficient maps of `q`-expansions.** When the cusp functions of `f` and `g` are analytic
at `0`, applying a ring endomorphism `σ` of `ℂ` to the coefficients of the `q`-expansion of `f`
gives that of `g` exactly when it does so for their Laurent `q`-expansions. -/
theorem qExpansion_eq_map_iff_laurentQExpansion_eq_mapRingHom (σ : ℂ →+* ℂ)
    (hf : AnalyticAt ℂ (cuspFunction h f) 0) (hg : AnalyticAt ℂ (cuspFunction h g) 0) :
    qExpansion h g = PowerSeries.map σ (qExpansion h f) ↔
      laurentQExpansion h g = HahnSeries.mapRingHom σ (laurentQExpansion h f) := by
  rw [laurentQExpansion_of_analyticAt hf, laurentQExpansion_of_analyticAt hg,
    HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries,
    HahnSeries.ofPowerSeries_injective.eq_iff]

/-- The coefficients of the Laurent `q`-expansion are those of the `q`-expansion of `𝕢 ^ k * f`,
shifted down by `k`. -/
theorem laurentQExpansion_coeff_natCast_sub (hh : 0 < h)
    (hf : MeromorphicAt (cuspFunction h f) 0) {k : ℕ}
    (hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0) (n : ℕ) :
    (laurentQExpansion h f).coeff ((n : ℤ) - k) =
      (qExpansion h (fun τ ↦ 𝕢 h τ ^ k * f τ)).coeff n := by
  rw [laurentQExpansion_eq hh hf hk, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe]
  simp

/-- The coefficients of the Laurent `q`-expansion vanish below the order of the pole. -/
theorem laurentQExpansion_coeff_eq_zero_of_lt_neg {k : ℕ}
    (hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0) {n : ℤ}
    (hn : n < -k) :
    (laurentQExpansion h f).coeff n = 0 := by
  have hp : cuspPoleOrder h f ≤ k := by
    rw [cuspPoleOrder, Int.toNat_le, Int.neg_le_iff, WithTop.untop₀, WithTop.le_untopD_iff]
    exacts [hk, fun _ ↦ by omega]
  rw [laurentQExpansion, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  split_ifs
  · rfl
  · omega

/-- The Laurent coefficients of a finite family vanish below a common lower bound. -/
theorem exists_forall_laurentQExpansion_coeff_eq_zero_of_lt_neg {ι : Type*} [Finite ι]
    (w : ℝ) (f : ι → ℍ → ℂ) :
    ∃ K : ℕ, ∀ i n, n < -(K : ℤ) → (laurentQExpansion w (f i)).coeff n = 0 := by
  obtain ⟨K, hK⟩ := exists_forall_neg_le_meromorphicOrderAt_cuspFunction w f
  exact ⟨K, fun i _ hn ↦ laurentQExpansion_coeff_eq_zero_of_lt_neg (hK i) hn⟩

/-! ### The order at `i∞` -/

/-- **The order at `i∞`.** The order of the Laurent `q`-expansion is the order at `0` of the cusp
function, with value `⊤` exactly for the zero expansion. -/
theorem orderTop_laurentQExpansion (hf : MeromorphicAt (cuspFunction h f) 0) :
    (laurentQExpansion h f).orderTop = meromorphicOrderAt (cuspFunction h f) 0 := by
  rcases le_or_gt h 0 with hh | hh
  · have hc : cuspFunction h f =ᶠ[𝓝[≠] 0] _ :=
      (cuspFunction_eventuallyEq_const_of_nonpos hh f).filter_mono nhdsWithin_le_nhds
    rw [laurentQExpansion_of_nonpos hh, meromorphicOrderAt_congr hc, meromorphicOrderAt_const]
    by_cases hc0 : f (Classical.choice inferInstance) = 0 <;> simp [hc0]
  have hk := neg_cuspPoleOrder_le h f
  have han := analyticAt_cuspFunction_qParam_pow_mul hf hk
  rw [laurentQExpansion, HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero,
    PowerSeries.orderTop_coe, TauCeti.qExpansion_order_eq_analyticOrderAt_cuspFunction han,
    ← han.meromorphicOrderAt_eq,
    meromorphicOrderAt_congr (cuspFunction_qParam_pow_mul_eventuallyEq hh _ f),
    meromorphicOrderAt_pow_mul_cuspFunction hf]
  cases hn : meromorphicOrderAt (cuspFunction h f) 0 using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    norm_cast
    omega

/-- **Uniqueness of the Laurent `q`-expansion.** The Laurent `q`-expansion vanishes exactly when
the cusp function vanishes on a punctured neighbourhood of `0`. -/
theorem laurentQExpansion_eq_zero_iff (hf : MeromorphicAt (cuspFunction h f) 0) :
    laurentQExpansion h f = 0 ↔ ∀ᶠ q in 𝓝[≠] 0, cuspFunction h f q = 0 := by
  rw [← HahnSeries.orderTop_eq_top, orderTop_laurentQExpansion hf, meromorphicOrderAt_eq_top_iff]

/-- **Holomorphy at `i∞`.** A function meromorphic at `i∞` has a cusp function analytic at `0`
exactly when its Laurent `q`-expansion has no negative powers of `q`. -/
theorem analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    AnalyticAt ℂ (cuspFunction h f) 0 ↔ 0 ≤ (laurentQExpansion h f).orderTop := by
  rw [orderTop_laurentQExpansion hf]
  refine ⟨fun han ↦ han.meromorphicOrderAt_nonneg, fun h0 ↦ ?_⟩
  simpa using analyticAt_cuspFunction_qParam_pow_mul (k := 0) hf (by simpa using h0)

/-! ### Field operations -/

/-- The Laurent `q`-expansion is multiplicative. -/
theorem laurentQExpansion_mul (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    laurentQExpansion h (f * g) = laurentQExpansion h f * laurentQExpansion h g := by
  rcases le_or_gt h 0 with hh | hh
  · simp only [laurentQExpansion_of_nonpos hh, Pi.mul_apply, map_mul]
  have heq : cuspFunction h (f * g) =ᶠ[𝓝[≠] 0] cuspFunction h f * cuspFunction h g :=
    cuspFunction_map₂_eventuallyEq (· * ·) f g
  have hfg : MeromorphicAt (cuspFunction h (f * g)) 0 := meromorphicAt_cuspFunction_mul hf hg
  set k := cuspPoleOrder h f
  set l := cuspPoleOrder h g
  have hk : ((-(k + l : ℕ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h (f * g)) 0 := by
    rw [meromorphicOrderAt_congr heq, meromorphicOrderAt_mul hf hg]
    calc ((-(k + l : ℕ) : ℤ) : WithTop ℤ) = ((-k : ℤ) : WithTop ℤ) + ((-l : ℤ) : WithTop ℤ) := by
          norm_cast
          omega
      _ ≤ _ := add_le_add (neg_cuspPoleOrder_le h f) (neg_cuspPoleOrder_le h g)
  have hfun : (fun τ : ℍ ↦ 𝕢 h τ ^ (k + l) * (f * g) τ) =
      (fun τ : ℍ ↦ 𝕢 h τ ^ k * f τ) * fun τ : ℍ ↦ 𝕢 h τ ^ l * g τ := by
    funext τ
    simp only [Pi.mul_apply]
    ring
  have hs : HahnSeries.single (-((k + l : ℕ) : ℤ)) (1 : ℂ) =
      HahnSeries.single (-(k : ℤ)) 1 * HahnSeries.single (-(l : ℤ)) 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
    congr 2
    push_cast
    ring
  rw [laurentQExpansion_eq hh hfg hk, hfun, qExpansion_mul
    (analyticAt_cuspFunction_qParam_pow_mul hf (neg_cuspPoleOrder_le h f))
    (analyticAt_cuspFunction_qParam_pow_mul hg (neg_cuspPoleOrder_le h g)),
    PowerSeries.coe_mul, hs, laurentQExpansion, laurentQExpansion]
  ring

/-- The Laurent `q`-expansion is additive. -/
theorem laurentQExpansion_add (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    laurentQExpansion h (f + g) = laurentQExpansion h f + laurentQExpansion h g := by
  rcases le_or_gt h 0 with hh | hh
  · rw [laurentQExpansion_of_nonpos hh, laurentQExpansion_of_nonpos hh,
      laurentQExpansion_of_nonpos hh, Pi.add_apply, map_add]
  have heq : cuspFunction h (f + g) =ᶠ[𝓝[≠] 0] cuspFunction h f + cuspFunction h g :=
    cuspFunction_map₂_eventuallyEq (· + ·) f g
  have hfg : MeromorphicAt (cuspFunction h (f + g)) 0 := meromorphicAt_cuspFunction_add hf hg
  set k := max (cuspPoleOrder h f) (cuspPoleOrder h g)
  have hkf : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0 :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) (neg_cuspPoleOrder_le h f)
  have hkg : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h g) 0 :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) (neg_cuspPoleOrder_le h g)
  have hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h (f + g)) 0 := by
    rw [meromorphicOrderAt_congr heq]
    exact (le_min hkf hkg).trans (meromorphicOrderAt_add hf hg)
  have hfun : (fun τ : ℍ ↦ 𝕢 h τ ^ k * (f + g) τ) =
      (fun τ : ℍ ↦ 𝕢 h τ ^ k * f τ) + fun τ : ℍ ↦ 𝕢 h τ ^ k * g τ := by
    funext τ
    simp only [Pi.add_apply]
    ring
  rw [laurentQExpansion_eq hh hfg hk, laurentQExpansion_eq hh hf hkf,
    laurentQExpansion_eq hh hg hkg, hfun, qExpansion_add
    (analyticAt_cuspFunction_qParam_pow_mul hf hkf)
    (analyticAt_cuspFunction_qParam_pow_mul hg hkg), PowerSeries.coe_add, mul_add]

/-- The Laurent `q`-expansion commutes with finite sums. -/
theorem laurentQExpansion_sum {ι : Type*} {s : Finset ι} {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, MeromorphicAt (cuspFunction h (F i)) 0) :
    laurentQExpansion h (∑ i ∈ s, F i) = ∑ i ∈ s, laurentQExpansion h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ k ∈ s, MeromorphicAt (cuspFunction h (F k)) 0 :=
      fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, laurentQExpansion_add
      (hF i (Finset.mem_insert_self i s)) (meromorphicAt_cuspFunction_sum hs), ih hs]

/-- The Laurent `q`-expansion of a finite sum of products `∑ Gᵢ Fᵢ` is computed termwise. -/
theorem laurentQExpansion_sum_mul {ι : Type*} {s : Finset ι} {G F : ι → ℍ → ℂ}
    (hG : ∀ i ∈ s, MeromorphicAt (cuspFunction h (G i)) 0)
    (hF : ∀ i ∈ s, MeromorphicAt (cuspFunction h (F i)) 0) :
    laurentQExpansion h (∑ i ∈ s, G i * F i) =
      ∑ i ∈ s, laurentQExpansion h (G i) * laurentQExpansion h (F i) :=
  (laurentQExpansion_sum fun i hi ↦ meromorphicAt_cuspFunction_mul (hG i hi) (hF i hi)).trans
    (Finset.sum_congr rfl fun i hi ↦ laurentQExpansion_mul (hG i hi) (hF i hi))

/-- The Laurent `q`-expansion commutes with scalar multiplication. -/
theorem laurentQExpansion_smul (hf : MeromorphicAt (cuspFunction h f) 0) (c : ℂ) :
    laurentQExpansion h (c • f) = c • laurentQExpansion h f := by
  have hc : c • f = (fun _ ↦ c) * f := by
    funext
    simp
  rw [hc, laurentQExpansion_mul (meromorphicAt_cuspFunction_const c) hf,
    laurentQExpansion_const, HahnSeries.C_mul_eq_smul]

/-- The Laurent `q`-expansion commutes with negation. -/
@[simp]
theorem laurentQExpansion_neg (hf : MeromorphicAt (cuspFunction h f) 0) :
    laurentQExpansion h (-f) = -laurentQExpansion h f := by
  rw [show -f = (-1 : ℂ) • f by simp, laurentQExpansion_smul hf]
  exact neg_one_smul ℂ (laurentQExpansion h f)

/-- The Laurent `q`-expansion commutes with subtraction. -/
theorem laurentQExpansion_sub (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    laurentQExpansion h (f - g) = laurentQExpansion h f - laurentQExpansion h g := by
  rw [sub_eq_add_neg, laurentQExpansion_add hf (meromorphicAt_cuspFunction_neg hg),
    laurentQExpansion_neg hg, sub_eq_add_neg]

/-- The Laurent `q`-expansion commutes with powers. -/
theorem laurentQExpansion_pow (hf : MeromorphicAt (cuspFunction h f) 0) (n : ℕ) :
    laurentQExpansion h (f ^ n) = laurentQExpansion h f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, laurentQExpansion_mul (meromorphicAt_cuspFunction_pow hf n) hf, ih, pow_succ]

/-- The Laurent `q`-expansion commutes with finite products. -/
theorem laurentQExpansion_prod {ι : Type*} {s : Finset ι} {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, MeromorphicAt (cuspFunction h (F i)) 0) :
    laurentQExpansion h (∏ i ∈ s, F i) = ∏ i ∈ s, laurentQExpansion h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ k ∈ s, MeromorphicAt (cuspFunction h (F k)) 0 :=
      fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, laurentQExpansion_mul
      (hF i (Finset.mem_insert_self i s)) (meromorphicAt_cuspFunction_prod hs), ih hs]

open Polynomial in
/-- A polynomial in a function meromorphic at `i∞` is meromorphic at `i∞`. -/
theorem meromorphicAt_cuspFunction_aeval {R : Type*} [CommSemiring R] [Algebra R ℂ]
    (hf : MeromorphicAt (cuspFunction h f) 0) (P : R[X]) :
    MeromorphicAt (cuspFunction h (aeval f P)) 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact meromorphicAt_cuspFunction_add hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const (algebraMap R ℂ a))
      (meromorphicAt_cuspFunction_pow hf n)

open Polynomial in
/-- The Laurent `q`-expansion of a polynomial in `f` is the polynomial in the Laurent
`q`-expansion of `f`. -/
theorem laurentQExpansion_aeval {R : Type*} [CommSemiring R] [Algebra R ℂ]
    (hf : MeromorphicAt (cuspFunction h f) 0) (P : R[X]) :
    laurentQExpansion h (aeval f P) = aeval (laurentQExpansion h f) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, laurentQExpansion_add (meromorphicAt_cuspFunction_aeval hf p)
      (meromorphicAt_cuspFunction_aeval hf q), hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Pi.algebraMap_def,
      laurentQExpansion_mul (meromorphicAt_cuspFunction_const _)
        (meromorphicAt_cuspFunction_pow hf n),
      laurentQExpansion_pow hf, laurentQExpansion_const, LaurentSeries.algebraMap_eq_C_comp,
      RingHom.comp_apply]

open Polynomial in
/-- The coefficients of a product of linear factors with meromorphic cusp functions are
meromorphic at the cusp, and Laurent expansion commutes with taking each coefficient. -/
private theorem meromorphicAt_and_laurentQExpansion_coeff_prod_X_sub_C {ι : Type*} {s : Finset ι}
    {F : ι → ℍ → ℂ} (hF : ∀ i ∈ s, MeromorphicAt (cuspFunction h (F i)) 0) (k : ℕ) :
    MeromorphicAt (cuspFunction h fun τ ↦ (∏ i ∈ s, (X - C (F i τ))).coeff k) 0 ∧
      laurentQExpansion h (fun τ ↦ (∏ i ∈ s, (X - C (F i τ))).coeff k) =
        (∏ i ∈ s, (X - C (laurentQExpansion h (F i)))).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    refine ⟨meromorphicAt_cuspFunction_const _, ?_⟩
    simp [Finset.prod_empty, coeff_one]
  | insert i s hi ih =>
    have hi' := hF i (Finset.mem_insert_self i s)
    have hs := fun j (hj : j ∈ s) ↦ hF j (Finset.mem_insert_of_mem hj)
    cases k with
    | zero =>
      have heq : (fun τ ↦ (∏ j ∈ insert i s, (X - C (F j τ))).coeff 0) =
          -F i * fun τ ↦ (∏ j ∈ s, (X - C (F j τ))).coeff 0 := by
        ext τ
        simp only [Finset.prod_insert hi, mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero,
          zero_sub, Pi.mul_apply, Pi.neg_apply]
      rw [heq]
      obtain ⟨hm, hq⟩ := ih hs 0
      refine ⟨meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_neg hi') hm, ?_⟩
      rw [laurentQExpansion_mul (meromorphicAt_cuspFunction_neg hi') hm, laurentQExpansion_neg hi',
        hq, Finset.prod_insert hi, mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
    | succ k =>
      have heq : (fun τ ↦ (∏ j ∈ insert i s, (X - C (F j τ))).coeff (k + 1)) =
          (fun τ ↦ (∏ j ∈ s, (X - C (F j τ))).coeff k) -
            F i * fun τ ↦ (∏ j ∈ s, (X - C (F j τ))).coeff (k + 1) := by
        ext τ
        simp only [Finset.prod_insert hi, coeff_X_sub_C_mul, Pi.sub_apply, Pi.mul_apply]
      rw [heq]
      obtain ⟨hm, hq⟩ := ih hs k
      obtain ⟨hm', hq'⟩ := ih hs (k + 1)
      have hmul := meromorphicAt_cuspFunction_mul hi' hm'
      exact ⟨meromorphicAt_cuspFunction_sub hm hmul, by
        rw [laurentQExpansion_sub hm hmul, laurentQExpansion_mul hi' hm', hq, hq',
          Finset.prod_insert hi, coeff_X_sub_C_mul]⟩

open Polynomial in
/-- Each coefficient of a product of linear factors with meromorphic cusp functions is
meromorphic at the cusp. -/
theorem meromorphicAt_cuspFunction_coeff_prod_X_sub_C {ι : Type*} {s : Finset ι}
    {F : ι → ℍ → ℂ} (hF : ∀ i ∈ s, MeromorphicAt (cuspFunction h (F i)) 0) (k : ℕ) :
    MeromorphicAt (cuspFunction h fun τ ↦ (∏ i ∈ s, (X - C (F i τ))).coeff k) 0 :=
  (meromorphicAt_and_laurentQExpansion_coeff_prod_X_sub_C hF k).1

open Polynomial in
/-- Laurent expansion commutes with taking a coefficient of a product of linear factors
whose cusp functions are meromorphic. -/
theorem laurentQExpansion_coeff_prod_X_sub_C {ι : Type*} {s : Finset ι}
    {F : ι → ℍ → ℂ} (hF : ∀ i ∈ s, MeromorphicAt (cuspFunction h (F i)) 0) (k : ℕ) :
    laurentQExpansion h (fun τ ↦ (∏ i ∈ s, (X - C (F i τ))).coeff k) =
      (∏ i ∈ s, (X - C (laurentQExpansion h (F i)))).coeff k :=
  (meromorphicAt_and_laurentQExpansion_coeff_prod_X_sub_C hF k).2

/-- The Laurent `q`-expansion commutes with inverses. This includes the case where the cusp
function vanishes near `q = 0`, where both sides are `0`. -/
theorem laurentQExpansion_inv (hf : MeromorphicAt (cuspFunction h f) 0) :
    laurentQExpansion h f⁻¹ = (laurentQExpansion h f)⁻¹ := by
  have heq : cuspFunction h f⁻¹ =ᶠ[𝓝[≠] 0] (cuspFunction h f)⁻¹ :=
    cuspFunction_map_eventuallyEq (·⁻¹) f
  have hfi : MeromorphicAt (cuspFunction h f⁻¹) 0 := meromorphicAt_cuspFunction_inv hf
  by_cases htop : meromorphicOrderAt (cuspFunction h f) 0 = ⊤
  · have hzero := meromorphicOrderAt_eq_top_iff.mp htop
    rw [(laurentQExpansion_eq_zero_iff hf).mpr hzero, inv_zero,
      laurentQExpansion_eq_zero_iff hfi]
    filter_upwards [heq, hzero] with q h₁ h₂
    rw [h₁, Pi.inv_apply, h₂, inv_zero]
  · have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).mp htop
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← laurentQExpansion_mul hf hfi, ← laurentQExpansion_one h]
    refine laurentQExpansion_congr ?_
    filter_upwards [self_mem_nhdsWithin, hne] with q hq hq'
    rw [cuspFunction_of_ne_zero hq] at hq'
    rw [cuspFunction_of_ne_zero hq, cuspFunction_of_ne_zero hq, Pi.mul_apply, Pi.inv_apply,
      mul_inv_cancel₀ hq', Pi.one_apply]

/-- The Laurent `q`-expansion takes integer powers to integer powers. -/
theorem laurentQExpansion_zpow (hf : MeromorphicAt (cuspFunction h f) 0) (n : ℤ) :
    laurentQExpansion h (f ^ n) = laurentQExpansion h f ^ n := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using laurentQExpansion_pow hf n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, laurentQExpansion_inv (meromorphicAt_cuspFunction_pow hf _),
      laurentQExpansion_pow hf]

/-- The Laurent `q`-expansion commutes with quotients. -/
theorem laurentQExpansion_div (hf : MeromorphicAt (cuspFunction h f) 0)
    (hg : MeromorphicAt (cuspFunction h g) 0) :
    laurentQExpansion h (f / g) = laurentQExpansion h f / laurentQExpansion h g := by
  rw [div_eq_mul_inv, laurentQExpansion_mul hf (meromorphicAt_cuspFunction_inv hg),
    laurentQExpansion_inv hg, div_eq_mul_inv]

/-! ### Convergence and the `q`-expansion principle -/

/-- **Convergence after clearing a prescribed pole bound.** If `k` bounds the pole order of a
periodic function at the cusp, then sufficiently high in the upper half-plane the ordinary
power series obtained by shifting its Laurent coefficients by `k` sums to `𝕢 ^ k * f`.

Unlike `hasSum_laurentQExpansion`, this statement retains the supplied cutoff `k`; in particular,
its coefficient of degree `k` is the constant Laurent coefficient. -/
theorem hasSum_laurentQExpansion_natCast_sub (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) {k : ℕ}
    (hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n : ℕ ↦
        (laurentQExpansion h f).coeff ((n : ℤ) - k) * 𝕢 h τ ^ n)
        (𝕢 h τ ^ k * f τ) := by
  obtain ⟨r, hr, hrF⟩ := (analyticAt_cuspFunction_qParam_pow_mul hf hk).exists_ball_analyticOnNhd
  have hFper := periodic_qParam_pow_mul_comp_ofComplex hfper k
  filter_upwards [(qParam_tendsto_atImInfty hh).eventually (Metric.ball_mem_nhds 0 hr)] with τ hτ
  have hsum := Complex.hasSum_taylorSeries_on_ball hrF.differentiableOn hτ
  rw [eq_cuspFunction τ hh.ne' hFper] at hsum
  convert hsum using 1
  funext n
  rw [laurentQExpansion_coeff_natCast_sub hh hf hk, qExpansion_coeff]
  simp only [smul_eq_mul]
  ring

/-- For positive width and a cusp function meromorphic at zero, multiplying by a power of
the cusp parameter that bounds the pole order gives a shifted Laurent expansion. Its partial
sums converge locally uniformly on a disk to the pole-cleared cusp function. -/
theorem exists_tendstoLocallyUniformlyOn_poleCleared_laurentQExpansion
    (w : ℝ) (f : ℍ → ℂ) (hw : 0 < w)
    (hmer : MeromorphicAt (cuspFunction w f) 0) {k : ℕ}
    (hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction w f) 0) :
    ∃ R : ENNReal, 0 < R ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ (FormalMultilinearSeries.ofScalars ℂ fun m ↦
          (laurentQExpansion w f).coeff ((m : ℤ) - k)).partialSum n)
        (cuspFunction w fun z ↦ Function.Periodic.qParam w z ^ k *
          f z) atTop (Metric.eball 0 R) := by
  have han : AnalyticAt ℂ (cuspFunction w fun z ↦
      Function.Periodic.qParam w z ^ k * f z) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmer hk
  have hp := UpperHalfPlane.hasFPowerSeriesAt_cuspFunction han
  have hseries : (FormalMultilinearSeries.ofScalars ℂ fun m ↦
      (qExpansion w fun z ↦ Function.Periodic.qParam w z ^ k * f z).coeff m) =
      FormalMultilinearSeries.ofScalars ℂ (fun m ↦
        (laurentQExpansion w f).coeff ((m : ℤ) - k)) := by
    congr 1
    funext m
    exact (UpperHalfPlane.laurentQExpansion_coeff_natCast_sub hw hmer hk m).symm
  rw [hseries] at hp
  obtain ⟨R, hR⟩ := hp
  refine ⟨R, hR.r_pos, ?_⟩
  simpa using hR.tendstoLocallyUniformlyOn

/-- **Locally uniform convergence after clearing a prescribed pole bound.** If `f` is periodic
with positive period `w` and `k` bounds its pole order at the cusp, then on some sufficiently high
half-plane the shifted Laurent partial sums, evaluated at the cusp parameter, converge locally
uniformly to `𝕢 ^ k * f`. -/
theorem exists_tendstoLocallyUniformlyOn_poleCleared_laurentQExpansion_atImInfty
    (w : ℝ) (f : ℍ → ℂ) (hw : 0 < w) (hper : Periodic (f ∘ ofComplex) w)
    (hmer : MeromorphicAt (cuspFunction w f) 0) {k : ℕ}
    (hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction w f) 0) :
    ∃ Y : ℝ, TendstoLocallyUniformlyOn
      (fun n (z : ℍ) ↦ (FormalMultilinearSeries.ofScalars ℂ fun m ↦
        (laurentQExpansion w f).coeff ((m : ℤ) - k)).partialSum n
          (Function.Periodic.qParam w z))
      (fun z : ℍ ↦ Function.Periodic.qParam w z ^ k * f z) atTop {z | Y ≤ z.im} := by
  obtain ⟨R, hR, hlocal⟩ :=
    exists_tendstoLocallyUniformlyOn_poleCleared_laurentQExpansion w f hw hmer hk
  have hq : ∀ᶠ z : ℍ in atImInfty,
      Function.Periodic.qParam w z ∈ Metric.eball 0 R :=
    (qParam_tendsto_atImInfty hw).eventually (Metric.eball_mem_nhds 0 hR)
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp hq
  have hqcont : Continuous (fun z : ℍ ↦ Function.Periodic.qParam w z) :=
    (Function.Periodic.continuous_qParam (h := w)).comp continuous_coe
  refine ⟨Y, (hlocal.comp _ (fun z hz ↦ hY z hz) hqcont.continuousOn).congr_right ?_⟩
  intro z _hz
  simpa only [Function.comp_apply] using
    (eq_cuspFunction z hw.ne' (periodic_qParam_pow_mul_comp_ofComplex hper k))

/-- **Convergence of the Laurent `q`-expansion.** A periodic function whose cusp function is
meromorphic at `0` is the sum of its Laurent `q`-expansion sufficiently high in the upper
half-plane. -/
theorem hasSum_laurentQExpansion (hh : 0 < h) (hfper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n : ℤ ↦ (laurentQExpansion h f).coeff n * 𝕢 h τ ^ n) (f τ) := by
  let k := cuspPoleOrder h f
  have hk := neg_cuspPoleOrder_le h f
  filter_upwards [hasSum_laurentQExpansion_natCast_sub (k := k) hh hfper hf hk] with τ hsum
  apply (TauCeti.hasSum_int_iff_natCast_sub fun j hj ↦ by
    rw [laurentQExpansion_coeff_eq_zero_of_lt_neg hk hj, zero_mul]).mpr
  apply (TauCeti.hasSum_mul_zpow_natCast_sub_iff (Periodic.qParam_ne_zero _) (k : ℤ)).mpr
  simpa only [zpow_natCast, mul_comm (𝕢 h τ ^ k)] using hsum

/-- **The constant term as a limit.** A periodic function whose cusp function is meromorphic at
`0` and whose Laurent `q`-expansion has no negative powers tends at `i∞` to the constant
coefficient of that expansion. -/
theorem tendsto_laurentQExpansion_coeff_zero (hh : 0 < h) (hfper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (h0 : 0 ≤ (laurentQExpansion h f).orderTop) :
    Tendsto f atImInfty (𝓝 ((laurentQExpansion h f).coeff 0)) := by
  have han := (analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg hf).mpr h0
  rw [laurentQExpansion_coeff_zero_of_analyticAt han]
  exact (han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)).congr fun τ ↦
    eq_cuspFunction τ hh.ne' hfper

/-- **Boundedness at `i∞`.** A periodic function whose cusp function is meromorphic at `0` is
bounded at `i∞` exactly when its Laurent `q`-expansion has no negative powers. -/
theorem isBoundedAtImInfty_iff_orderTop_laurentQExpansion_nonneg (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) :
    IsBoundedAtImInfty f ↔ 0 ≤ (laurentQExpansion h f).orderTop := by
  refine ⟨fun hbdd ↦ ?_, fun h0 ↦
    (tendsto_laurentQExpansion_coeff_zero hh hfper hf h0).isBigO_one ℝ⟩
  rw [orderTop_laurentQExpansion hf]
  exact (Periodic.boundedAtFilter_cuspFunction hh
    (hbdd.comp_tendsto tendsto_comap_im_ofComplex)).meromorphicOrderAt_nonneg

/-- **Vanishing at `i∞`.** A periodic function whose cusp function is meromorphic at `0` tends to
`0` at `i∞` exactly when its Laurent `q`-expansion has only positive powers. -/
theorem isZeroAtImInfty_iff_orderTop_laurentQExpansion_pos (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0) :
    IsZeroAtImInfty f ↔ 0 < (laurentQExpansion h f).orderTop := by
  refine ⟨fun hzero ↦ ?_, fun h0 ↦ ?_⟩
  · have h0 := (isBoundedAtImInfty_iff_orderTop_laurentQExpansion_nonneg hh hfper hf).mp
      hzero.isBoundedAtImInfty
    have hc := tendsto_nhds_unique (tendsto_laurentQExpansion_coeff_zero hh hfper hf h0) hzero
    exact h0.lt_of_ne fun h ↦ HahnSeries.coeff_orderTop_ne h.symm hc
  · have := tendsto_laurentQExpansion_coeff_zero hh hfper hf h0.le
    rwa [HahnSeries.coeff_eq_zero_of_lt_orderTop h0] at this

/-- Functions which agree sufficiently high in the upper half-plane have the same Laurent
`q`-expansion. -/
theorem laurentQExpansion_eq_of_eventuallyEq (hh : 0 < h) (hfg : f =ᶠ[atImInfty] g) :
    laurentQExpansion h f = laurentQExpansion h g :=
  laurentQExpansion_congr (cuspFunction_eventuallyEq_of_eventuallyEq_atImInfty hh hfg)

/-- **The `q`-expansion principle.** Two periodic functions whose cusp functions are meromorphic
at `0` have the same Laurent `q`-expansion exactly when they agree sufficiently high in the upper
half-plane. -/
theorem laurentQExpansion_eq_laurentQExpansion_iff (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hgper : Periodic (g ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (hg : MeromorphicAt (cuspFunction h g) 0) :
    laurentQExpansion h f = laurentQExpansion h g ↔ f =ᶠ[atImInfty] g := by
  refine ⟨fun H ↦ ?_, laurentQExpansion_eq_of_eventuallyEq hh⟩
  have hzero := (laurentQExpansion_eq_zero_iff (meromorphicAt_cuspFunction_sub hf hg)).mp
    (by rw [laurentQExpansion_sub hf hg, H, sub_self])
  have hq : Tendsto (fun τ : ℍ ↦ 𝕢 h τ) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨qParam_tendsto_atImInfty hh, .of_forall fun τ ↦ Periodic.qParam_ne_zero _⟩
  have hper : Periodic ((f - g) ∘ ofComplex) h := hfper.sub hgper
  filter_upwards [hq.eventually hzero] with τ hτ
  rw [eq_cuspFunction τ hh.ne' hper, Pi.sub_apply, sub_eq_zero] at hτ
  exact hτ

/-- **The `q`-expansion principle for holomorphic functions.** Two holomorphic functions on the
upper half-plane whose cusp functions at a period `h > 0` are meromorphic at `0` are equal if they
have the same Laurent `q`-expansion. They need not be assumed `h`-periodic. -/
theorem eq_of_laurentQExpansion_eq (hh : 0 < h) (hf : MDiff f) (hg : MDiff g)
    (hfm : MeromorphicAt (cuspFunction h f) 0) (hgm : MeromorphicAt (cuspFunction h g) 0)
    (H : laurentQExpansion h f = laurentQExpansion h g) : f = g := by
  have hzero := (laurentQExpansion_eq_zero_iff (meromorphicAt_cuspFunction_sub hfm hgm)).mp
    (by rw [laurentQExpansion_sub hfm hgm, H, sub_self])
  have hlim : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 0) (𝓝[≠] 0) :=
    by simpa using Complex.tendsto_ofReal_nhdsGT_nhdsNE 0
  -- the two cusp functions agree near some real `x` with `0 < x < 1`
  obtain ⟨x, hx, hx0, hx1⟩ := ((hlim.eventually (eventually_eventually_nhdsWithin.mpr hzero)).and
    (Ioo_mem_nhdsGT one_pos)).exists
  have hx0' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  rw [isOpen_compl_singleton.nhdsWithin_eq hx0'] at hx
  -- so `f` and `g` agree near the logarithm `τ` of `x`, where `invQParam` inverts `𝕢`
  let τ : ℍ := ⟨Periodic.invQParam h x, Periodic.im_invQParam_pos_of_norm_lt_one hh
    (by simpa [abs_of_pos hx0] using hx1) hx0'⟩
  have hτ : Tendsto (fun σ : ℍ ↦ 𝕢 h σ) (𝓝 τ) (𝓝 x) :=
    (Periodic.continuous_qParam.comp continuous_coe).tendsto' τ x
      (Periodic.qParam_right_inv hh.ne' hx0')
  refine eq_of_eventuallyEq (τ := τ)
    ((UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet)
    ((UpperHalfPlane.mdifferentiable_iff.mp hg).analyticOnNhd isOpen_upperHalfPlaneSet) ?_
  filter_upwards [hτ.eventually hx, continuous_coe.continuousAt.eventually
    (TauCeti.Periodic.invQParam_qParam_eventuallyEq hh.ne'
      (Complex.ofReal_mem_slitPlane.mpr hx0))] with σ hσ hinv
  rw [cuspFunction_of_ne_zero (Periodic.qParam_ne_zero _), hinv, id, ofComplex_apply] at hσ
  exact sub_eq_zero.mp hσ

/-! ### Changing the period -/

/-- **The Laurent `q`-expansion at period `d * h`.** For an `h`-periodic function whose cusp
function is meromorphic at `0`, the Laurent `q`-expansion at period `d * h` is the expansion at
period `h` in the variable `q ^ d`: since `𝕢 (d * h) ^ d = 𝕢 h`, the coefficient of `q ^ n` at
period `h` becomes the coefficient of `q ^ (d * n)`. -/
theorem laurentQExpansion_pnat_mul (hfper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (d : ℕ+) :
    laurentQExpansion ((d : ℕ) * h) f = LaurentSeries.expand ℂ d (laurentQExpansion h f) := by
  rcases le_or_gt h 0 with hh | hh
  · rw [laurentQExpansion_of_nonpos hh, laurentQExpansion_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hh), HahnSeries.C_apply,
      LaurentSeries.expand_single]
    simp
  set k := cuspPoleOrder h f
  set g : ℍ → ℂ := fun τ ↦ 𝕢 h τ ^ k * f τ
  have han : AnalyticAt ℂ (cuspFunction h g) 0 :=
    analyticAt_cuspFunction_qParam_pow_mul hf (neg_cuspPoleOrder_le h f)
  have hgper : Periodic (g ∘ ofComplex) h := periodic_qParam_pow_mul_comp_ofComplex hfper k
  -- twisting by `𝕢 (d * h) ^ (d * k) = 𝕢 h ^ k` at period `d * h` gives the same function `g`
  have hg : (fun τ : ℍ ↦ 𝕢 ((d : ℕ) * h) τ ^ ((d : ℕ) * k) * f τ) = g := by
    funext τ
    rw [pow_mul, TauCeti.Periodic.qParam_nat_mul_pow d.ne_zero]
  have han' := analyticAt_cuspFunction_nat_mul hh.ne' d.pos hgper han
  rw [← hg] at han'
  rw [laurentQExpansion_eq_of_analyticAt_qParam_pow_mul (by positivity) han', hg,
    TauCeti.qExpansion_nat_mul hh.ne' d.pos hgper han,
    laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hh han, map_mul, LaurentSeries.expand_single,
    LaurentSeries.expand_coe, mul_neg, Nat.cast_mul]

/-- **Bounded denominators at `i∞` do not depend on the period.** For an `h`-periodic function
whose cusp function is meromorphic at `0`, the Laurent `q`-expansion at period `d * h` has bounded
denominators over `R` exactly when the expansion at period `h` does. -/
theorem hasBoundedDenominators_laurentQExpansion_pnat_mul_iff {R : Type*} [CommSemiring R]
    [Algebra R ℂ] (hfper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (cuspFunction h f) 0)
    (d : ℕ+) :
    (laurentQExpansion ((d : ℕ) * h) f).HasBoundedDenominators R ↔
      (laurentQExpansion h f).HasBoundedDenominators R := by
  rw [laurentQExpansion_pnat_mul hfper hf d, LaurentSeries.hasBoundedDenominators_expand_iff]

/-- Meromorphy at `i∞` passes to a multiple of the period: if `f` is `h`-periodic with cusp
function meromorphic at `0`, then its cusp function at period `d h` is meromorphic at `0`. -/
theorem meromorphicAt_cuspFunction_pnat_mul (hh : 0 < h) (hfper : Periodic (f ∘ ofComplex) h)
    (hf : MeromorphicAt (cuspFunction h f) 0) (d : ℕ+) :
    MeromorphicAt (cuspFunction ((d : ℕ) * h) f) 0 :=
  (MeromorphicAt.comp_analyticAt (g := (· ^ (d : ℕ))) (by rwa [zero_pow d.ne_zero])
    (by fun_prop)).congr
    (TauCeti.cuspFunction_nat_mul_eventuallyEq_nhdsNE hh.ne' d.ne_zero hfper).symm

/-- **Meromorphy at `i∞` descends to a smaller period.** If `f` is holomorphic and `h`-periodic
and its cusp function at period `d h` is meromorphic at `0`, then so is its cusp function at
period `h`. -/
theorem meromorphicAt_cuspFunction_of_pnat_mul (hh : 0 < h) (hfper : Periodic (f ∘ ofComplex) h)
    (hfhol : MDiff f) (d : ℕ+) (hf : MeromorphicAt (cuspFunction ((d : ℕ) * h) f) 0) :
    MeromorphicAt (cuspFunction h f) 0 := by
  set k := cuspPoleOrder ((d : ℕ) * h) f
  have hk : ((-((d : ℕ) * k : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (cuspFunction ((d : ℕ) * h) f) 0 := by
    refine le_trans (WithTop.coe_le_coe.mpr ?_) (neg_cuspPoleOrder_le _ f)
    have : (1 : ℤ) ≤ (d : ℕ) := by exact_mod_cast d.pos
    push_cast
    nlinarith [Int.natCast_nonneg k]
  -- twisting by `𝕢 (d h) ^ (d k) = 𝕢 h ^ k` makes the cusp function at period `d h` analytic,
  -- so the twist `g = 𝕢 h ^ k * f` is bounded at `i∞`
  set g : ℍ → ℂ := fun τ ↦ 𝕢 h τ ^ k * f τ
  have htw : (fun τ : ℍ ↦ 𝕢 ((d : ℕ) * h) τ ^ ((d : ℕ) * k) * f τ) = g := by
    funext τ
    rw [pow_mul, TauCeti.Periodic.qParam_nat_mul_pow d.ne_zero]
  have han := analyticAt_cuspFunction_qParam_pow_mul hf hk
  rw [htw] at han
  have hgper : Periodic (g ∘ ofComplex) h := periodic_qParam_pow_mul_comp_ofComplex hfper k
  have hdh : (0 : ℝ) < (d : ℕ) * h := mul_pos (by exact_mod_cast d.pos) hh
  have hgbdd : IsBoundedAtImInfty g := by
    refine Tendsto.isBigO_one ℝ (c := cuspFunction ((d : ℕ) * h) g 0) ?_
    refine (han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hdh)).congr fun τ ↦ ?_
    exact eq_cuspFunction τ hdh.ne' (by simpa using hgper.nat_mul d)
  have hghol : MDiff g :=
    ((Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).pow k).mul hfhol
  have hg : AnalyticAt ℂ (cuspFunction h g) 0 := analyticAt_cuspFunction_zero hh hgper hghol hgbdd
  have heq : cuspFunction h f =ᶠ[𝓝[≠] 0] fun q ↦ (q ^ k)⁻¹ * cuspFunction h g q := by
    filter_upwards [cuspFunction_qParam_pow_mul_eventuallyEq hh k f, self_mem_nhdsWithin]
      with q h₁ hq
    rw [h₁, inv_mul_cancel_left₀ (pow_ne_zero k hq)]
  exact ((analyticAt_id.pow k).meromorphicAt.inv.mul hg.meromorphicAt).congr heq.symm

/-- Multiplying `f` by the `z`-th power of the `q`-parameter preserves meromorphy at `i∞`. -/
theorem meromorphicAt_cuspFunction_qParam_zpow_mul (hf : MeromorphicAt (cuspFunction h f) 0)
    (z : ℤ) : MeromorphicAt (cuspFunction h fun τ ↦ 𝕢 h τ ^ z * f τ) 0 :=
  meromorphicAt_cuspFunction_mul
    (meromorphicAt_cuspFunction_zpow (analyticAt_cuspFunction_qParam h).meromorphicAt z) hf

/-- If `f` is meromorphic at `i∞`, multiplying it by the `z`-th power of the `q`-parameter
multiplies its Laurent `q`-expansion by `X ^ z`. -/
theorem laurentQExpansion_qParam_zpow_mul (hh : 0 < h) (hf : MeromorphicAt (cuspFunction h f) 0)
    (z : ℤ) :
    laurentQExpansion h (fun τ ↦ 𝕢 h τ ^ z * f τ) =
      HahnSeries.single z 1 * laurentQExpansion h f := by
  have hq := analyticAt_cuspFunction_qParam h
  rw [show (fun τ : ℍ ↦ 𝕢 h τ ^ z * f τ) = (fun τ : ℍ ↦ 𝕢 h τ) ^ z * f from
      funext fun τ ↦ by rw [Pi.mul_apply, Pi.pow_apply],
    laurentQExpansion_mul (meromorphicAt_cuspFunction_zpow hq.meromorphicAt z) hf,
    laurentQExpansion_zpow hq.meromorphicAt, laurentQExpansion_of_analyticAt hq,
    qExpansion_qParam hh, HahnSeries.ofPowerSeries_X]
  exact congrArg (· * laurentQExpansion h f) (RatFunc.single_zpow (F := ℂ) z).symm

/-- If `g` is `w`-periodic and meromorphic at the cusp, then the Laurent expansion at width
`t * w` of `q_(t * w) ^ z * g` equals `X ^ z` times the substitution `X ↦ X ^ t` in the
width-`w` Laurent expansion of `g`. -/
theorem laurentQExpansion_qParam_zpow_mul_pnat_mul {w : ℝ} (hw : 0 < w)
    {g : ℍ → ℂ} (hgper : Function.Periodic (g ∘ UpperHalfPlane.ofComplex) w)
    (hg : MeromorphicAt (UpperHalfPlane.cuspFunction w g) 0) (t : ℕ+) (z : ℤ) :
    UpperHalfPlane.laurentQExpansion ((t : ℕ) * w)
        (fun τ ↦ Function.Periodic.qParam ((t : ℕ) * w) τ ^ z * g τ) =
      HahnSeries.single z 1 *
        LaurentSeries.expand ℂ t (UpperHalfPlane.laurentQExpansion w g) := by
  rw [laurentQExpansion_qParam_zpow_mul (mul_pos (by exact_mod_cast t.pos) hw)
    (meromorphicAt_cuspFunction_pnat_mul hw hgper hg t), laurentQExpansion_pnat_mul hgper hg]

/-- The full Laurent expansion of a finite dot product is the sum of component products. -/
theorem laurentQExpansion_dotProduct
    {ι : Type*} [Fintype ι] (width : ℝ) (F G : ℍ → ι → ℂ)
    (hF : ∀ i, MeromorphicAt (UpperHalfPlane.cuspFunction width (fun z ↦ F z i)) 0)
    (hG : ∀ i, MeromorphicAt (UpperHalfPlane.cuspFunction width (fun z ↦ G z i)) 0) :
    UpperHalfPlane.laurentQExpansion width (fun y ↦ F y ⬝ᵥ G y) =
      ∑ i, UpperHalfPlane.laurentQExpansion width (fun z ↦ F z i) *
        UpperHalfPlane.laurentQExpansion width (fun z ↦ G z i) := by
  have hpair : (fun y ↦ F y ⬝ᵥ G y) = ∑ i, (fun z ↦ F z i) * (fun z ↦ G z i) := by
    simpa only [_root_.dotProduct, Pi.mul_apply] using
      (Finset.sum_fn Finset.univ (fun i ↦ (fun z ↦ F z i) * (fun z ↦ G z i))).symm
  rw [hpair]
  exact UpperHalfPlane.laurentQExpansion_sum_mul (fun i _ ↦ hF i) (fun i _ ↦ hG i)

/-- The paired cusp function has the finite coefficient pairing as its constant term. -/
theorem laurentQExpansion_dotProduct_coeff_zero
    {ι : Type*} [Fintype ι] (width : ℝ) (F G : ℍ → ι → ℂ) (p q : ℤ)
    (a b : ℤ → ι → ℂ)
    (hF : ∀ i, MeromorphicAt (cuspFunction width (fun z ↦ F z i)) 0)
    (hG : ∀ i, MeromorphicAt (cuspFunction width (fun z ↦ G z i)) 0)
    (ha : ∀ n < p, a n = 0) (hb : ∀ n < q, b n = 0)
    (hcoeffF : ∀ i n, (laurentQExpansion width (fun z ↦ F z i)).coeff n = a n i)
    (hcoeffG : ∀ i n, (laurentQExpansion width (fun z ↦ G z i)).coeff n = b n i) :
    (laurentQExpansion width (fun y ↦ F y ⬝ᵥ G y)).coeff 0 =
      VectorValuedModularForm.finiteCoefficientPairing p q a b := by
  rw [laurentQExpansion_dotProduct width F G hF hG]
  exact VectorValuedModularForm.laurentSeries_coeff_zero_sum_mul_eq_finiteCoefficientPairing
    p q _ _ a b hcoeffF hcoeffG ha hb


/-- The residue of `H(q) dq/q` is coeff₀ of `H`, including when `H` has a pole. -/
theorem residue_cuspFunction_div_eq_laurentQExpansion_coeff_zero
    (width : ℝ) (hwidth : 0 < width) (F : ℍ → ℂ)
    (hF : MeromorphicAt (UpperHalfPlane.cuspFunction width F) 0) :
    Contour.residue (fun q ↦ UpperHalfPlane.cuspFunction width F q / q) 0 =
      (UpperHalfPlane.laurentQExpansion width F).coeff 0 := by
  obtain ⟨k, hk⟩ := UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction width F
  let ψ := UpperHalfPlane.cuspFunction width
    (fun τ ↦ Function.Periodic.qParam width τ ^ k * F τ)
  have hψ : AnalyticAt ℂ ψ 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hF hk
  have heq : (fun q ↦ UpperHalfPlane.cuspFunction width F q / q) =ᶠ[𝓝[≠] 0]
      fun q ↦ ψ q / (q - 0) ^ (k + 1) := by
    filter_upwards [UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq
      hwidth k F, self_mem_nhdsWithin] with z hz hz0
    dsimp only [ψ]
    rw [hz, sub_zero, pow_succ]
    field_simp [Set.mem_compl_singleton_iff.mp hz0]
  rw [Contour.residue_congr_nhdsNE heq,
    Contour.residue_div_sub_pow_of_analyticAt hψ k]
  calc
    iteratedDeriv k ψ 0 / (k.factorial : ℂ) =
        (UpperHalfPlane.qExpansion width
          (fun τ ↦ Function.Periodic.qParam width τ ^ k * F τ)).coeff k := by
      rw [UpperHalfPlane.qExpansion_coeff]
      simp [ψ, div_eq_mul_inv, mul_comm]
    _ = (UpperHalfPlane.laurentQExpansion width F).coeff 0 := by
      rw [← UpperHalfPlane.laurentQExpansion_coeff_natCast_sub hwidth hF hk]
      congr 1
      omega


end TauCeti.UpperHalfPlane

/-! ### Comparison with the Laurent expansion at a Fuchsian cusp -/

namespace TauCeti.Subgroup.CuspDatum

variable {Γ : Subgroup PSL(2, ℝ)}

/-- The Laurent expansion `laurentQExpansion D k f` at the cusp of `D`, built from a growth bound
`k`, is the Laurent `q`-expansion at `i∞`, in width `D.width`, of `f` read in the scaling
coordinate. -/
theorem laurentQExpansion_eq_upperHalfPlane_laurentQExpansion (D : Γ.CuspDatum) (k : ℤ)
    (f : ℍ → ℂ) (hf : ∀ (g : MulAction.stabilizer Γ D.cusp) (z : ℍ), f (g • z) = f z)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hbound : (fun z : ℍ ↦ f (D.scaling⁻¹ • z)) =O[atImInfty]
      fun z ↦ Real.exp (2 * Real.pi * (k : ℝ) * z.im / D.width)) :
    laurentQExpansion D k f =
      UpperHalfPlane.laurentQExpansion D.width fun z ↦ f (D.scaling⁻¹ • z) := by
  have hk : k ≤ (k.toNat : ℤ) := Int.self_le_toNat k
  have han := analyticAt_twistedExtension_zero D k.toNat f hf (.of_forall fun z ↦ hhol _)
    (TauCeti.UpperHalfPlane.isBigO_exp_of_le D.width_pos.le (by exact_mod_cast hk) hbound)
  simp only [twistedExtension_def, cuspExtension_def, cuspTwist_inv_smul, zpow_natCast] at han
  rw [laurentQExpansion_eq_of_le D f hk hf hhol hbound,
    UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul D.width_pos han,
    laurentQExpansion_def, twistedQExpansion_def]
  simp only [cuspTwist_inv_smul, zpow_natCast]

end TauCeti.Subgroup.CuspDatum
