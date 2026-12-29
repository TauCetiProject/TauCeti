/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Combinatorics.Enumerative.BinomialPoset
import TauCeti.Algebra.Module.Rat
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# The reduced incidence algebra of a binomial poset

Let `P` be a locally finite poset graded by `ℕ`. The length of an interval `[s, t]` with `s ≤ t` is
`grade ℕ t - grade ℕ s`, and an `n`-interval is an interval of length `n`. An incidence function
`f` is *reduced* if `f(s, t)` depends only on the length of `[s, t]`; its value on `n`-intervals is
then written `f(n)`.

Let `P` be a binomial poset with factorial function `B`. An `n`-interval has
`B(n) / (B(i) B(n - i))` elements of rank `i` above its bottom, so the convolution of reduced
functions is reduced, with
`(f * g)(n) = ∑_{i ≤ n} B(n) / (B(i) B(n - i)) • (f(i) g(n - i))`. Hence the reduced functions form
a subalgebra of the incidence algebra, and over a commutative `ℚ`-algebra
`f ↦ ∑_n f(n) xⁿ / B(n)` is an isomorphism from it onto the algebra of formal power series. For
`P = ℕ` these are the ordinary generating functions, and for the finite subsets of an infinite set
the exponential ones.

## Main definitions

* `IncidenceAlgebra.IsReducedFun f`: the incidence function `f` is reduced.
* `TauCeti.IsBinomialPoset.reducedIncidenceAlgebra`: the subalgebra of reduced functions.
* `TauCeti.IsBinomialPoset.reducedEquivPowerSeries`: the isomorphism `f ↦ ∑_n f(n) xⁿ / B(n)`.

## Main results

* `TauCeti.IsBinomialPoset.mul_apply_eq_sum`: the convolution of reduced functions.
* `TauCeti.IsBinomialPoset.isReducedFun_of_mul_eq_one`,
  `TauCeti.IsBinomialPoset.isReducedFun_mu`: the inverse of a reduced function is reduced; in
  particular the Möbius function is.
* `TauCeti.IsBinomialPoset.coe_ringInverse_reducedIncidenceAlgebra`: inverses in the reduced
  incidence algebra are those of the incidence algebra.
* `TauCeti.IsBinomialPoset.mk_smul_mul_mk_smul`: products of the power series `∑_n f(n) xⁿ / B(n)`,
  computed by sums over intervals.
* `TauCeti.IsBinomialPoset.sum_range_mu`,
  `TauCeti.IsBinomialPoset.reducedEquivPowerSeries_mu`: the recursion for the values `μ(n)`, and
  `∑_n μ(n) xⁿ / B(n) = (∑_n xⁿ / B(n))⁻¹`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18: (3.90),
  Theorem 3.18.4, Proposition 3.18.5 and Example 3.18.7.
* P. Doubilet, G.-C. Rota, R. Stanley, *On the foundations of combinatorial theory (VI): the idea of
  generating function*, Proc. Sixth Berkeley Symp. Math. Stat. Prob., Vol. II (1972), 267–318.
* `IncidenceAlgebra.IsReducedFun` is adapted from `EnumerativeCombinatorics.IsReducedIncidence` in
  `EnumerativeCombinatorics/Definitions.lean` of `AxiomMath/EnumerativeCombinatorics` (Colin Defant,
  Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The results are adapted from
  `EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean` of the same repository: those on
  general graded posets from `isReducedIncidence_add`, `isReducedIncidence_sub`,
  `isReducedIncidence_smul`, `isReducedIncidence_one` and `isReducedIncidence_zeta` in the namespace
  `EnumerativeCombinatorics`, and the others from `exists_eq_comp_intervalLength`,
  `mul_apply_eq_sum`, `isReducedIncidence_mul`, `coe_reducedIncidenceAlgebra`,
  `mem_reducedIncidenceAlgebra_iff`, `exists_isReducedIncidence_div_eq_coeff`,
  `exists_algEquiv_powerSeries`, `isReducedIncidence_inv` and `mu_eq_mul_coeff_inv` in the namespace
  `EnumerativeCombinatorics.IsBinomialPoset`.
-/

public section

open Finset PowerSeries
open scoped Ring

variable {P K : Type*}

namespace IncidenceAlgebra

/-! ### Reduced incidence functions -/

section Preorder

variable [Preorder P] [GradeOrder ℕ P]

/-- An incidence function `f` on a poset graded by `ℕ` is *reduced* if its value on an interval
`[s, t]` with `s ≤ t` depends only on the length `grade ℕ t - grade ℕ s` of the interval. -/
def IsReducedFun [Zero K] (f : IncidenceAlgebra K P) : Prop :=
  ∀ ⦃s t s' t' : P⦄, s ≤ t → s' ≤ t' → grade ℕ t - grade ℕ s = grade ℕ t' - grade ℕ s' →
    f s t = f s' t'

/-- The defining property of a reduced incidence function. -/
theorem isReducedFun_def [Zero K] {f : IncidenceAlgebra K P} :
    f.IsReducedFun ↔ ∀ ⦃s t s' t' : P⦄, s ≤ t → s' ≤ t' →
      grade ℕ t - grade ℕ s = grade ℕ t' - grade ℕ s' → f s t = f s' t' :=
  Iff.rfl

/-- An incidence function is reduced exactly when its values on intervals are given by a sequence
evaluated at the length. -/
theorem isReducedFun_iff_exists [Zero K] {f : IncidenceAlgebra K P} :
    f.IsReducedFun ↔ ∃ a : ℕ → K, ∀ s t, s ≤ t → f s t = a (grade ℕ t - grade ℕ s) := by
  refine ⟨fun hf ↦ ?_, fun ⟨a, ha⟩ s t s' t' hst hst' h ↦ by rw [ha s t hst, ha s' t' hst', h]⟩
  obtain ⟨a, ha⟩ := (Function.factorsThrough_iff
    (f := fun x : {x : P × P // x.1 ≤ x.2} ↦ grade ℕ x.val.2 - grade ℕ x.val.1)
    fun x ↦ f x.val.1 x.val.2).1 fun x y h ↦ hf x.property y.property h
  exact ⟨a, fun s t hst ↦ congrFun ha ⟨(s, t), hst⟩⟩

/-- The zero function is reduced. -/
@[simp]
theorem isReducedFun_zero [Zero K] : (0 : IncidenceAlgebra K P).IsReducedFun :=
  fun _ _ _ _ _ _ _ ↦ by simp

/-- The zeta function is reduced: its value on every interval is `1`. -/
@[simp]
theorem isReducedFun_zeta [Zero K] [One K] [DecidableLE P] :
    (zeta K : IncidenceAlgebra K P).IsReducedFun :=
  fun _ _ _ _ hst hst' _ ↦ by rw [zeta_of_le hst, zeta_of_le hst']

/-- The sum of two reduced functions is reduced. -/
theorem IsReducedFun.add [AddZeroClass K] {f g : IncidenceAlgebra K P} (hf : f.IsReducedFun)
    (hg : g.IsReducedFun) : (f + g).IsReducedFun :=
  fun _ _ _ _ hst hst' h ↦ by rw [add_apply, add_apply, hf hst hst' h, hg hst hst' h]

/-- The negative of a reduced function is reduced. -/
theorem IsReducedFun.neg [AddGroup K] {f : IncidenceAlgebra K P} (hf : f.IsReducedFun) :
    (-f).IsReducedFun :=
  fun _ _ _ _ hst hst' h ↦ by rw [neg_apply, neg_apply, hf hst hst' h]

/-- The difference of two reduced functions is reduced. -/
theorem IsReducedFun.sub [AddGroup K] {f g : IncidenceAlgebra K P} (hf : f.IsReducedFun)
    (hg : g.IsReducedFun) : (f - g).IsReducedFun :=
  fun _ _ _ _ hst hst' h ↦ by rw [sub_apply, sub_apply, hf hst hst' h, hg hst hst' h]

/-- A scalar multiple of a reduced function is reduced. -/
theorem IsReducedFun.smul {M : Type*} [Zero K] [SMulZeroClass M K] {f : IncidenceAlgebra K P}
    (hf : f.IsReducedFun) (c : M) : (c • f).IsReducedFun :=
  fun _ _ _ _ hst hst' h ↦ by rw [constSMul_apply, constSMul_apply, hf hst hst' h]

end Preorder

/-- The identity of the incidence algebra is reduced: its value is `1` on the intervals of length
zero and `0` on all others. -/
@[simp]
theorem isReducedFun_one [PartialOrder P] [GradeOrder ℕ P] [DecidableEq P] [Zero K] [One K] :
    (1 : IncidenceAlgebra K P).IsReducedFun :=
  fun _ _ _ _ hst hst' h ↦ by
    simp only [one_apply, ← hst.grade_sub_grade_eq_zero_iff,
      ← hst'.grade_sub_grade_eq_zero_iff, h]

end IncidenceAlgebra

namespace TauCeti.IsBinomialPoset

open IncidenceAlgebra

variable [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P] {B : ℕ → ℕ}

/-! ### Convolution of reduced functions -/

/-- **Convolution of reduced functions** in a binomial poset: if `f` and `g` have the values `a n`
and `b n` on all intervals of length `n`, then `f * g` has the value
`∑ i ≤ n, B n / (B i * B (n - i)) • (a i * b (n - i))` on them. -/
theorem mul_apply_eq_sum (h : IsBinomialPoset P B) [AddCommMonoid K] [Mul K]
    {f g : IncidenceAlgebra K P} {a b : ℕ → K}
    (hf : ∀ s t, s ≤ t → f s t = a (grade ℕ t - grade ℕ s))
    (hg : ∀ s t, s ≤ t → g s t = b (grade ℕ t - grade ℕ s)) {s t : P} (hst : s ≤ t) :
    (f * g) s t = ∑ i ∈ range (grade ℕ t - grade ℕ s + 1),
      (B (grade ℕ t - grade ℕ s) / (B i * B (grade ℕ t - grade ℕ s - i))) •
        (a i * b (grade ℕ t - grade ℕ s - i)) := by
  rw [← h.sum_Icc_eq_sum_range (fun i ↦ a i * b (grade ℕ t - grade ℕ s - i)) hst,
    IncidenceAlgebra.mul_apply]
  refine sum_congr rfl fun u hu ↦ ?_
  obtain ⟨hsu, hut⟩ := mem_Icc.1 hu
  rw [hf s u hsu, hg u t hut, tsub_tsub_tsub_cancel_right (grade_mono hsu)]

/-- In a binomial poset, the convolution of two reduced functions is reduced. -/
theorem isReducedFun_mul (h : IsBinomialPoset P B) [AddCommMonoid K] [Mul K]
    {f g : IncidenceAlgebra K P} (hf : f.IsReducedFun) (hg : g.IsReducedFun) :
    (f * g).IsReducedFun := by
  obtain ⟨a, ha⟩ := isReducedFun_iff_exists.1 hf
  obtain ⟨b, hb⟩ := isReducedFun_iff_exists.1 hg
  intro s t s' t' hst hst' hl
  rw [h.mul_apply_eq_sum ha hb hst, h.mul_apply_eq_sum ha hb hst', hl]

variable [DecidableEq P]

/-! ### Inverses of reduced functions -/

/-- In a binomial poset, the inverse of an invertible reduced function is reduced. -/
theorem isReducedFun_of_mul_eq_one (h : IsBinomialPoset P B) [Semiring K]
    {f g : IncidenceAlgebra K P} (hf : f.IsReducedFun) (hfg : f * g = 1) (hgf : g * f = 1) :
    g.IsReducedFun := by
  have hf' (s s' : P) : f s s = f s' s' := hf le_rfl le_rfl (by simp)
  have hdiag {p q : IncidenceAlgebra K P} (hpq : p * q = 1) (s : P) : p s s * q s s = 1 := by
    simpa using congr($hpq s s)
  intro s t s' t' hst hst' hl
  -- By induction on the length `n`: `g` is reduced on the intervals of length less than `n`.
  induction hn : grade ℕ t - grade ℕ s using Nat.strong_induction_on generalizing s t s' t' with
  | _ n ih =>
  subst hn
  obtain hzero | hpos := (grade ℕ t - grade ℕ s).eq_zero_or_pos
  · obtain rfl := hst.grade_sub_grade_eq_zero_iff.1 hzero
    obtain rfl := hst'.grade_sub_grade_eq_zero_iff.1 (hl ▸ hzero)
    exact left_inv_eq_right_inv (hdiag hgf s) (hf' s s' ▸ hdiag hfg s')
  -- Let `g'` agree with `g` on these shorter intervals and vanish on all others. It is reduced,
  -- hence so is `f * g'`, and `(f * g)(x, y) = f(x, x) g(x, y) + (f * g')(x, y)` in length `n`.
  let g' : IncidenceAlgebra K P :=
    ⟨fun x y ↦ if grade ℕ y - grade ℕ x < grade ℕ t - grade ℕ s then g x y else 0,
      fun x y hxy ↦ by rw [apply_eq_zero_of_not_le hxy, ite_self]⟩
  have hg' : g'.IsReducedFun := fun x y x' y' hxy hxy' hl' ↦ by
    simp only [g', coe_mk, ← hl']
    split_ifs with hlt
    exacts [ih _ hlt hxy hxy' hl' rfl, rfl]
  have key {x y : P} (hxy : x ≤ y) (hl' : grade ℕ t - grade ℕ s = grade ℕ y - grade ℕ x) :
      f x x * g x y + (f * g') x y = 0 := by
    have hne : x ≠ y := fun he ↦ (hl' ▸ hpos).ne' (hxy.grade_sub_grade_eq_zero_iff.2 he)
    have h1 : (f * g) x y = 0 := by rw [hfg, IncidenceAlgebra.one_apply, ite_eq_right hne]
    rw [IncidenceAlgebra.mul_apply, Icc_eq_cons_Ioc hxy, sum_cons] at h1 ⊢
    have hgx : g' x y = 0 := by simp [g', hl']
    rw [hgx, mul_zero, zero_add, ← h1]
    refine congrArg _ (sum_congr rfl fun u hu ↦ ?_)
    obtain ⟨hxu, huy⟩ := mem_Ioc.1 hu
    have hlt : grade ℕ y - grade ℕ u < grade ℕ y - grade ℕ x :=
      Nat.sub_lt_sub_left (grade_strictMono (hxu.trans_le huy)) (grade_strictMono hxu)
    simp [g', hl', hlt]
  have hcancel : f s s * g s t = f s s * g s' t' := by
    refine left_neg_eq_right_neg (key hst rfl) ?_
    rw [add_comm, hf' s s', h.isReducedFun_mul hf hg' hst hst' hl, key hst' hl]
  simpa [← mul_assoc, hdiag hgf s] using congrArg (g s s * ·) hcancel

/-- In a binomial poset, `f⁻¹ʳ` is reduced if `f` is. If `f` is not a unit, then `f⁻¹ʳ = 0`. -/
theorem isReducedFun_ringInverse (h : IsBinomialPoset P B) [Semiring K] {f : IncidenceAlgebra K P}
    (hf : f.IsReducedFun) : (f⁻¹ʳ).IsReducedFun := by
  by_cases hu : IsUnit f
  · exact h.isReducedFun_of_mul_eq_one hf (Ring.mul_inverse_cancel f hu)
      (Ring.inverse_mul_cancel f hu)
  · rw [Ring.inverse_non_unit f hu]
    exact isReducedFun_zero

/-- The Möbius function of a binomial poset is reduced. -/
theorem isReducedFun_mu (h : IsBinomialPoset P B) [AddCommGroup K] [One K] :
    (mu K : IncidenceAlgebra K P).IsReducedFun := by
  classical
  have hZ : (mu ℤ : IncidenceAlgebra ℤ P).IsReducedFun :=
    h.isReducedFun_of_mul_eq_one isReducedFun_zeta zeta_mul_mu (mu_mul_zeta ℤ P)
  intro s t s' t' hst hst' hl
  -- The values of `mu K` are the images of those of `mu ℤ` under `n ↦ n • 1`.
  rw [← map_mu (zmultiplesHom K 1) (one_zsmul 1), ← map_mu (zmultiplesHom K 1) (one_zsmul 1),
    hZ hst hst' hl]

/-- **The recursion for the Möbius function of a binomial poset**: if `μ` has the value `m n` on all
intervals of length `n`, then `∑ i ≤ n, B n / (B i * B (n - i)) • m i` is `1` for `n = 0` and `0`
for `n > 0`. -/
theorem sum_range_mu (h : IsBinomialPoset P B) [AddCommGroup K] [One K] {m : ℕ → K}
    (hm : ∀ s t : P, s ≤ t → mu K s t = m (grade ℕ t - grade ℕ s)) (n : ℕ) :
    ∑ i ∈ range (n + 1), (B n / (B i * B (n - i))) • m i = if n = 0 then 1 else 0 := by
  obtain ⟨t, rfl⟩ := h.exists_grade_eq n
  have hsum := h.sum_Icc_eq_sum_range m (bot_le (a := t))
  have hzero := (bot_le (a := t)).grade_sub_grade_eq_zero_iff
  simp only [grade_bot, bot_eq_zero, tsub_zero] at hsum hzero
  rw [← hsum, if_congr hzero rfl rfl, ← sum_Icc_mu_right]
  exact sum_congr rfl fun u _ ↦ by rw [hm ⊥ u bot_le, grade_bot, bot_eq_zero, tsub_zero]

/-! ### The reduced incidence algebra and power series -/

section CommSemiring

variable (K) [CommSemiring K]

/-- The *reduced incidence algebra* of a binomial poset: the subalgebra of the incidence algebra
which consists of the reduced functions. -/
def reducedIncidenceAlgebra (h : IsBinomialPoset P B) : Subalgebra K (IncidenceAlgebra K P) where
  carrier := {f | f.IsReducedFun}
  mul_mem' := h.isReducedFun_mul
  add_mem' := .add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact isReducedFun_one.smul c

variable {K}

/-- The elements of the reduced incidence algebra are the reduced functions. -/
@[simp]
theorem mem_reducedIncidenceAlgebra (h : IsBinomialPoset P B) {f : IncidenceAlgebra K P} :
    f ∈ h.reducedIncidenceAlgebra K ↔ f.IsReducedFun :=
  Iff.rfl

/-- A reduced function which is invertible in the incidence algebra is invertible in the reduced
incidence algebra. -/
instance isLocalHom_val_reducedIncidenceAlgebra (h : IsBinomialPoset P B) :
    IsLocalHom (h.reducedIncidenceAlgebra K).val where
  map_nonunit f := fun ⟨u, hu⟩ ↦ by
    have hfu : (f : IncidenceAlgebra K P) * ↑u⁻¹ = 1 := by simp [hu]
    have huf : ↑u⁻¹ * (f : IncidenceAlgebra K P) = 1 := by simp [hu]
    have hred := h.isReducedFun_of_mul_eq_one (h.mem_reducedIncidenceAlgebra.1 f.property) hfu huf
    exact ⟨⟨f, ⟨↑u⁻¹, h.mem_reducedIncidenceAlgebra.2 hred⟩, Subtype.ext hfu, Subtype.ext huf⟩, rfl⟩

/-- Inverses in the reduced incidence algebra are computed in the incidence algebra. -/
@[simp]
theorem coe_ringInverse_reducedIncidenceAlgebra (h : IsBinomialPoset P B)
    (f : h.reducedIncidenceAlgebra K) :
    ((f⁻¹ʳ : h.reducedIncidenceAlgebra K) : IncidenceAlgebra K P) =
      (f : IncidenceAlgebra K P)⁻¹ʳ :=
  map_ringInverse (h.reducedIncidenceAlgebra K).val f

open scoped Classical in
/-- The incidence function with value `B n * coeff n p` on the intervals of length `n`. -/
private noncomputable def ofPowerSeriesFun (P : Type*) [PartialOrder P] [GradeOrder ℕ P]
    (B : ℕ → ℕ) (p : K⟦X⟧) : IncidenceAlgebra K P :=
  ⟨fun s t ↦ if s ≤ t then B (grade ℕ t - grade ℕ s) * coeff (grade ℕ t - grade ℕ s) p else 0,
    fun _ _ hst ↦ ite_eq_right hst⟩

omit [OrderBot P] [LocallyFiniteOrder P] [DecidableEq P] in
private theorem ofPowerSeriesFun_apply (p : K⟦X⟧) (s t : P) (hst : s ≤ t) :
    ofPowerSeriesFun P B p s t =
      B (grade ℕ t - grade ℕ s) * coeff (grade ℕ t - grade ℕ s) p :=
  ite_eq_left hst

private theorem ofPowerSeriesFun_one (h : IsBinomialPoset P B) :
    ofPowerSeriesFun P B (1 : K⟦X⟧) = 1 := by
  ext s t hst
  rw [ofPowerSeriesFun_apply _ s t hst, coeff_one, IncidenceAlgebra.one_apply,
    if_congr hst.grade_sub_grade_eq_zero_iff rfl rfl]
  split_ifs with hs
  · simp [hs, h.factorial_zero]
  · exact mul_zero _

omit [DecidableEq P] in
private theorem ofPowerSeriesFun_mul (h : IsBinomialPoset P B) (p q : K⟦X⟧) :
    ofPowerSeriesFun P B (p * q) = ofPowerSeriesFun P B p * ofPowerSeriesFun P B q := by
  ext s t hst
  rw [ofPowerSeriesFun_apply _ s t hst, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    h.mul_apply_eq_sum (a := fun n ↦ B n * coeff n p) (b := fun n ↦ B n * coeff n q)
      (ofPowerSeriesFun_apply p) (ofPowerSeriesFun_apply q) hst, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  generalize grade ℕ t - grade ℕ s = n at hi ⊢
  have hdvd : B i * B (n - i) ∣ B n := by
    simpa [mem_range_succ_iff.1 hi] using h.factorial_mul_factorial_dvd_factorial_add i (n - i)
  have hB : ((B n / (B i * B (n - i)) : ℕ) : K) * (B i * B (n - i)) = B n := by
    exact_mod_cast congrArg (Nat.cast (R := K)) (Nat.div_mul_cancel hdvd)
  rw [nsmul_eq_mul, ← hB]
  ring

/-- The algebra homomorphism which sends `∑ n, c n * X ^ n` to the reduced function with value
`B n * c n` on the intervals of length `n`. -/
private noncomputable def ofPowerSeries (h : IsBinomialPoset P B) :
    K⟦X⟧ →ₐ[K] h.reducedIncidenceAlgebra K :=
  .ofLinearMap
    { toFun p := ⟨ofPowerSeriesFun P B p,
        isReducedFun_iff_exists.2 ⟨fun n ↦ B n * coeff n p, ofPowerSeriesFun_apply p⟩⟩
      map_add' p q := Subtype.ext <| IncidenceAlgebra.ext fun s t hst ↦ by
        simp [ofPowerSeriesFun_apply _ s t hst, mul_add]
      map_smul' c p := Subtype.ext <| IncidenceAlgebra.ext fun s t hst ↦ by
        simp [ofPowerSeriesFun_apply _ s t hst, mul_left_comm] }
    (Subtype.ext h.ofPowerSeriesFun_one)
    fun p q ↦ Subtype.ext (h.ofPowerSeriesFun_mul p q)

private theorem ofPowerSeries_apply (h : IsBinomialPoset P B) (p : K⟦X⟧) {s t : P} (hst : s ≤ t) :
    (h.ofPowerSeries p : IncidenceAlgebra K P) s t =
      B (grade ℕ t - grade ℕ s) * coeff (grade ℕ t - grade ℕ s) p :=
  ofPowerSeriesFun_apply p s t hst

variable [Algebra ℚ K]

private theorem ofPowerSeries_mk_apply (h : IsBinomialPoset P B) (a : ℕ → K) {s t : P}
    (hst : s ≤ t) :
    (h.ofPowerSeries (.mk fun n ↦ (B n : ℚ)⁻¹ • a n) : IncidenceAlgebra K P) s t =
      a (grade ℕ t - grade ℕ s) := by
  rw [h.ofPowerSeries_apply _ hst, coeff_mk, mul_smul_comm,
    inv_natCast_smul_natCast_mul (h.factorial_pos _).ne']

private theorem ofPowerSeries_bijective (h : IsBinomialPoset P B) :
    Function.Bijective (h.ofPowerSeries (K := K)) := by
  refine ⟨fun p q hpq ↦ ?_, fun f ↦ ?_⟩
  · ext n
    obtain ⟨t, rfl⟩ := h.exists_grade_eq n
    have ht := congr((B (grade ℕ t) : ℚ)⁻¹ • ($hpq : IncidenceAlgebra K P) ⊥ t)
    simpa [h.ofPowerSeries_apply _ bot_le, inv_natCast_smul_natCast_mul,
      (h.factorial_pos (grade ℕ t)).ne'] using ht
  · obtain ⟨a, ha⟩ := isReducedFun_iff_exists.1 f.property
    refine ⟨.mk fun n ↦ (B n : ℚ)⁻¹ • a n, Subtype.ext <| IncidenceAlgebra.ext fun s t hst ↦ ?_⟩
    rw [h.ofPowerSeries_mk_apply a hst, ha s t hst]

variable (K) in
/-- **The reduced incidence algebra as an algebra of power series**: over a `ℚ`-algebra `K`, the
isomorphism from the reduced incidence algebra of a binomial poset with factorial function `B` onto
`K⟦X⟧` which sends a function with value `a n` on the intervals of length `n` to
`∑ n, a n / B n * X ^ n`. -/
noncomputable def reducedEquivPowerSeries (h : IsBinomialPoset P B) :
    h.reducedIncidenceAlgebra K ≃ₐ[K] K⟦X⟧ :=
  (AlgEquiv.ofBijective h.ofPowerSeries h.ofPowerSeries_bijective).symm

/-- The value on an interval of length `n` of the reduced function which corresponds to the power
series `p` is `B n` times the coefficient of `X ^ n` in `p`. -/
@[simp]
theorem reducedEquivPowerSeries_symm_apply (h : IsBinomialPoset P B) (p : K⟦X⟧) {s t : P}
    (hst : s ≤ t) :
    ((h.reducedEquivPowerSeries K).symm p : IncidenceAlgebra K P) s t =
      B (grade ℕ t - grade ℕ s) * coeff (grade ℕ t - grade ℕ s) p :=
  h.ofPowerSeries_apply p hst

/-- The coefficient of `X ^ n` in the power series of a reduced function `f` is `f(s, t) / B n`, for
every interval `[s, t]` of length `n`. -/
theorem coeff_reducedEquivPowerSeries (h : IsBinomialPoset P B) (f : h.reducedIncidenceAlgebra K)
    {s t : P} (hst : s ≤ t) :
    coeff (grade ℕ t - grade ℕ s) (h.reducedEquivPowerSeries K f) =
      (B (grade ℕ t - grade ℕ s) : ℚ)⁻¹ • (f : IncidenceAlgebra K P) s t := by
  have hf := h.reducedEquivPowerSeries_symm_apply (h.reducedEquivPowerSeries K f) hst
  rw [AlgEquiv.symm_apply_apply] at hf
  rw [hf, inv_natCast_smul_natCast_mul (h.factorial_pos _).ne']

/-- If a reduced function has value `a n` on the intervals of length `n`, then its power series is
`∑ n, a n / B n * X ^ n`. -/
theorem reducedEquivPowerSeries_eq_mk (h : IsBinomialPoset P B) {f : h.reducedIncidenceAlgebra K}
    {a : ℕ → K} (ha : ∀ s t, s ≤ t →
      (f : IncidenceAlgebra K P) s t = a (grade ℕ t - grade ℕ s)) :
    h.reducedEquivPowerSeries K f = .mk fun n ↦ (B n : ℚ)⁻¹ • a n := by
  ext n
  obtain ⟨t, rfl⟩ := h.exists_grade_eq n
  simpa [ha ⊥ t bot_le] using h.coeff_reducedEquivPowerSeries f (bot_le (a := t))

/-- The reduced function with power series `∑ n, a n / B n * X ^ n` has value `a n` on the intervals
of length `n`. -/
-- The priority is above that of `reducedEquivPowerSeries_symm_apply`, which would leave the factors
-- `B n` and `(B n)⁻¹` in the result.
@[simp high]
theorem reducedEquivPowerSeries_symm_mk (h : IsBinomialPoset P B) (a : ℕ → K) {s t : P}
    (hst : s ≤ t) :
    ((h.reducedEquivPowerSeries K).symm (.mk fun n ↦ (B n : ℚ)⁻¹ • a n) :
      IncidenceAlgebra K P) s t = a (grade ℕ t - grade ℕ s) :=
  h.ofPowerSeries_mk_apply a hst

omit [DecidableEq P] in
/-- The product of `∑ n, a n / B n * X ^ n` and `∑ n, b n / B n * X ^ n` is
`∑ n, c n / B n * X ^ n` if the convolution of the reduced functions with values `a n` and `b n` on
the intervals of length `n` has the values `c n`. -/
theorem mk_smul_mul_mk_smul (h : IsBinomialPoset P B) {a b c : ℕ → K}
    (habc : ∀ s t : P, s ≤ t → ∑ u ∈ Icc s t, a (grade ℕ u - grade ℕ s) *
      b (grade ℕ t - grade ℕ u) = c (grade ℕ t - grade ℕ s)) :
    (.mk fun n ↦ (B n : ℚ)⁻¹ • a n : K⟦X⟧) * .mk (fun n ↦ (B n : ℚ)⁻¹ • b n) =
      .mk fun n ↦ (B n : ℚ)⁻¹ • c n := by
  classical
  refine (h.reducedEquivPowerSeries K).symm.injective (Subtype.ext ?_)
  ext s t hst
  rw [map_mul, Subalgebra.coe_mul, IncidenceAlgebra.mul_apply,
    h.reducedEquivPowerSeries_symm_mk c hst, ← habc s t hst]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [h.reducedEquivPowerSeries_symm_mk a (mem_Icc.1 hu).1,
    h.reducedEquivPowerSeries_symm_mk b (mem_Icc.1 hu).2]

/-- The power series of the zeta function is `∑ n, X ^ n / B n`. -/
theorem reducedEquivPowerSeries_zeta (h : IsBinomialPoset P B) [DecidableLE P] :
    h.reducedEquivPowerSeries K ⟨zeta K, h.mem_reducedIncidenceAlgebra.2 isReducedFun_zeta⟩ =
      .mk fun n ↦ algebraMap ℚ K (B n : ℚ)⁻¹ := by
  rw [h.reducedEquivPowerSeries_eq_mk (a := 1) fun s t hst ↦ zeta_of_le hst]
  simp [Algebra.algebraMap_eq_smul_one]

omit [DecidableEq P] in
/-- The series `∑ n, X ^ n / B n` has constant coefficient `1`. -/
theorem constantCoeff_mk_inv_factorial (h : IsBinomialPoset P B) :
    constantCoeff (.mk fun n ↦ algebraMap ℚ K (B n : ℚ)⁻¹) = 1 := by
  rw [constantCoeff_mk, h.factorial_zero, Nat.cast_one, inv_one, map_one]

end CommSemiring

/-- The power series of the Möbius function of a binomial poset with factorial function `B` is the
inverse of `∑ n, X ^ n / B n`. -/
theorem reducedEquivPowerSeries_mu (h : IsBinomialPoset P B) [CommRing K] [Algebra ℚ K] :
    h.reducedEquivPowerSeries K ⟨mu K, h.mem_reducedIncidenceAlgebra.2 h.isReducedFun_mu⟩ =
      (.mk fun n ↦ algebraMap ℚ K (B n : ℚ)⁻¹)⁻¹ʳ := by
  classical
  rw [← h.reducedEquivPowerSeries_zeta, ← map_ringInverse]
  congr 1
  ext1
  rw [h.coe_ringInverse_reducedIncidenceAlgebra]
  exact (Ring.inverse_unit ⟨zeta K, mu K, zeta_mul_mu, mu_mul_zeta K P⟩).symm

end TauCeti.IsBinomialPoset
