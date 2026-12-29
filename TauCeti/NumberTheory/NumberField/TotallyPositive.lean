/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Units
public import TauCeti.GroupTheory.Index.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.NumberTheory.NumberField.Global.Places.Semilocal
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm

/-!
# Totally positive elements of a number field

An element `x` of a number field `K` is **totally positive** when it is strictly positive under
every real embedding `K →+* ℝ` — equivalently, at every real infinite place. This is the archimedean
positivity condition underlying the *narrow* class group: the narrow class group `Cl⁺(K)` is the
quotient of the fractional ideals by the principal ideals admitting a totally positive generator.
It surjects onto the ordinary class group `Cl(K)` (forgetting the positivity condition), and the
`2`-rank of `Cl⁺(K)` is what the genus-theory `t - 1` formula (with `t` the number of ramified
primes) computes for a **real quadratic** field.

This file introduces the predicate and its multiplicative structure. The totally positive elements
are closed under multiplication and inversion and contain every nonzero square, so the totally
positive units form a subgroup of `Kˣ`. That subgroup is the kernel of the sign (signature) map on
units; the signs *not* realized by units measure the difference between `Cl⁺(K)` and `Cl(K)`.

The file also records that `totallyPositiveUnits` has **finite index** — a finite intersection, over
the real places, of the finite-index preimages of the positive units of `ℝ` — which is what makes
the narrow class group finite (see `NarrowClassGroup.Finite`).

## Main definitions and results

* `NumberField.IsTotallyPositive`: strict positivity at every real place, with
  `isTotallyPositive_iff` its introduction/elimination form, and
  `isTotallyPositive_iff_forall_ringHom`: strict positivity under every ring homomorphism to `ℝ`.
* `NumberField.isTotallyPositive_one`, `IsTotallyPositive.mul`, `IsTotallyPositive.inv`,
  `IsTotallyPositive.map`, `isTotallyPositive_sq`: the multiplicative and functorial structure,
  including that nonzero squares are totally positive, and `IsTotallyPositive.add`: closure under
  addition.
* `IsTotallyPositive.norm`: relative norms preserve total positivity of nonzero elements.
* `NumberField.isTotallyPositive_ratCast`: a positive rational number is totally positive, with
  `NumberField.isTotallyPositive_intCast` its integer special case.
* `NumberField.not_isTotallyPositive_iff_exists_lt_zero`: a nonzero element is not totally
  positive exactly when it is negative at some real place.
* `NumberField.IsTotallyPositive.ne_zero`, `NumberField.IsTotallyPositive.trace_pos`,
  `NumberField.IsTotallyPositive.norm_le_trace`: in a totally real field a totally positive
  element is nonzero, has positive trace, and the trace bounds each of its complex conjugates.
* `NumberField.IsTotallyPositive.sum_mul_pos`: in a totally real field, a totally positive
  element pairs positively with every nonzero vector of nonnegative weights on the infinite places,
  and `NumberField.IsTotallyPositive.one_le_trace_mul_of_mem_traceDual`: it pairs to at least `1`
  under the trace with every nonzero, totally nonnegative element of the trace dual of a lattice
  containing it.
* `NumberField.totallyPositiveUnits`: the subgroup of totally positive units of `Kˣ` (the
  kernel of the unit signature map), with `sq_mem_totallyPositiveUnits`. For a totally complex field
  it is everything (`totallyPositiveUnits_eq_top`), since total positivity is then vacuous
  (`not_isReal_of_isTotallyComplex` makes `IsTotallyPositive` `simp` to `True`).
* `NumberField.totallyPositiveIntegerUnits`: the corresponding subgroup of the arithmetic
  units `(𝓞 K)ˣ`, the preimage of `totallyPositiveUnits` under `(𝓞 K)ˣ → Kˣ`, with
  `mem_totallyPositiveIntegerUnits`, `sq_mem_totallyPositiveIntegerUnits` and
  `square_le_totallyPositiveIntegerUnits`.
* `NumberField.exists_isTotallyPositive_sub_mem`: every residue class modulo a nonzero ideal of
  `𝓞 K` contains a nonzero totally positive integer.
* `NumberField.ratCast_norm_eq_prod_dite`: the signed product formula, writing the norm
  `N_{K/ℚ}(x)` as the product of the real embeddings of `x` at the real places and of `w x ^ 2` at
  the complex places, and `NumberField.norm_pos_iff_even_card_negativeRealPlaces`: the norm of a
  nonzero `x` is positive exactly when `x` is negative at an even number of real places
  (`NumberField.negativeRealPlaces`).
* `NumberField.norm_nonneg_of_isTotallyPositive`: the field norm of a totally positive element is
  nonnegative, and `NumberField.norm_pos_of_isTotallyPositive`: for a nonzero such element it is
  strictly positive. Over a totally complex field,
  `NumberField.RingOfIntegers.norm_nonneg_of_isTotallyComplex` is the unconditional form for the
  norm from `𝓞 K` to `ℤ`, and
  `NumberField.RingOfIntegers.natCast_absNorm_span_singleton_of_isTotallyComplex` identifies it with
  the absolute norm of the principal ideal.
* `Units.norm_eq_one_of_isTotallyPositive`: a totally positive unit of `𝓞 K` has norm `1`; over a
  totally complex field this holds for every unit.
* `NumberField.finiteIndex_totallyPositiveUnits`: `totallyPositiveUnits` has finite index
  (via `Units.instFiniteIndexPosSubgroup` and the general `Subgroup.instFiniteIndexComap`), and
  so does its preimage `totallyPositiveIntegerUnits` in `(𝓞 K)ˣ`
  (`NumberField.finiteIndex_totallyPositiveIntegerUnits`).
* `Submodule.multiplierUnits`: the totally positive multiplier units `U_M⁺` of a `ℤ`-submodule
  `M` of `K`, the totally positive units `u` with `u M = M`, with membership criterion
  `Submodule.mem_multiplierUnits`. They do not change when `M` is rescaled
  (`Submodule.multiplierUnits_smul`), and for an `𝓞 K`-submodule they contain the image of
  `totallyPositiveIntegerUnits` (`Submodule.units_map_mem_multiplierUnits_restrictScalars`). For
  a nonzero finitely generated `𝓞 K`-submodule, such as the ring of integers itself or a nonzero
  fractional ideal, `U⁺` is exactly the image of `totallyPositiveIntegerUnits`
  (`Submodule.multiplierUnits_restrictScalars`, `FractionalIdeal.multiplierUnits_restrictScalars`).
-/

public section

open NumberField InfinitePlace

namespace NumberField

variable {K : Type*} [Field K]

/-- An element of a number field is **totally positive** when it is strictly positive under every
real embedding `K →+* ℝ` (equivalently, at every real infinite place `w`). For a totally complex
field the condition is vacuous; the content is at the real places. -/
def IsTotallyPositive (x : K) : Prop :=
  ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < embedding_of_isReal hw x

/-- Introduction and elimination form of `IsTotallyPositive`: total positivity is exactly strict
positivity at every real infinite place. -/
@[simp, grind =] theorem isTotallyPositive_iff {x : K} :
    IsTotallyPositive x ↔ ∀ (w : InfinitePlace K) (hw : w.IsReal), 0 < embedding_of_isReal hw x :=
  Iff.rfl

/-- Total positivity is strict positivity under every ring homomorphism `K →+* ℝ`: each such
homomorphism is the real embedding of a real infinite place. -/
theorem isTotallyPositive_iff_forall_ringHom {x : K} :
    IsTotallyPositive x ↔ ∀ σ : K →+* ℝ, 0 < σ x := by
  refine ⟨fun hx σ ↦ ?_, fun hx w hw ↦ hx _⟩
  obtain ⟨w, hw, rfl⟩ := InfinitePlace.exists_embedding_of_isReal_eq σ
  exact hx w hw

/-- The element `1` is totally positive: every real embedding sends it to `1 > 0`. -/
theorem isTotallyPositive_one : IsTotallyPositive (1 : K) :=
  isTotallyPositive_iff.mpr fun _ _ => by rw [map_one]; exact one_pos

/-- A homomorphism of number fields sends totally positive elements to totally positive elements:
every real place of the target restricts to a real place of the source. -/
theorem IsTotallyPositive.map {L : Type*} [Field L] (f : K →+* L) {x : K}
    (hx : IsTotallyPositive x) : IsTotallyPositive (f x) := by
  apply isTotallyPositive_iff.mpr
  intro w hw
  have h := (isTotallyPositive_iff.mp hx) (w.comap f) (hw.comap f)
  rw [InfinitePlace.embedding_of_isReal_comap] at h
  simpa only [RingHom.comp_apply] using h

/-- An element whose image in an algebraic extension `L` has positive real part at every infinite
place of `L` is totally positive: every real place lies below a place of `L`, whose embedding
extends its real embedding. -/
theorem IsTotallyPositive.of_forall_re_pos {L : Type*} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {x : K}
    (hx : ∀ v : InfinitePlace L, 0 < (v.embedding (algebraMap K L x)).re) :
    IsTotallyPositive x := by
  refine isTotallyPositive_iff.2 fun w hw ↦ ?_
  obtain ⟨v, rfl⟩ := InfinitePlace.comap_surjective (k := K) (K := L) w
  rw [← Complex.ofReal_re (embedding_of_isReal hw x), embedding_of_isReal_apply,
    InfinitePlace.comap_embedding_of_isReal _ hw, RingHom.comp_apply]
  exact hx v

/-- Totally positive elements are closed under multiplication: a product of positives is positive at
each real place. -/
theorem IsTotallyPositive.mul {x y : K} (hx : IsTotallyPositive x) (hy : IsTotallyPositive y) :
    IsTotallyPositive (x * y) :=
  isTotallyPositive_iff.mpr fun w hw => by rw [map_mul]; exact mul_pos (hx w hw) (hy w hw)

/-- A totally positive element has a totally positive inverse: real embeddings send inverses to
inverses, and the reciprocal of a positive real is positive. -/
theorem IsTotallyPositive.inv {x : K} (hx : IsTotallyPositive x) : IsTotallyPositive x⁻¹ :=
  isTotallyPositive_iff.mpr fun w hw => by rw [map_inv₀]; exact inv_pos.mpr (hx w hw)

/-- Totally positive elements are closed under addition: a sum of positives is positive at each real
place. -/
theorem IsTotallyPositive.add {x y : K} (hx : IsTotallyPositive x) (hy : IsTotallyPositive y) :
    IsTotallyPositive (x + y) :=
  isTotallyPositive_iff.mpr fun w hw => by rw [map_add]; exact add_pos (hx w hw) (hy w hw)

/-- Every nonzero square is totally positive: at each real place its value is the square of a
nonzero real. -/
theorem isTotallyPositive_sq {x : K} (hx : x ≠ 0) : IsTotallyPositive (x ^ 2) :=
  isTotallyPositive_iff.mpr fun w hw => by
    rw [map_pow]; exact sq_pos_iff.mpr ((map_ne_zero _).mpr hx)

/-- A positive rational number is totally positive in any field: every real embedding fixes it.
The cast is `Rat.cast`, which agrees with `algebraMap ℚ K` whenever the latter is available. -/
theorem isTotallyPositive_ratCast {q : ℚ} (hq : 0 < q) :
    IsTotallyPositive ((q : ℚ) : K) :=
  isTotallyPositive_iff.mpr fun w hw => by
    rw [map_ratCast]
    exact_mod_cast hq

/-- A positive rational integer is totally positive: the integer special case of
`isTotallyPositive_ratCast`. -/
theorem isTotallyPositive_intCast {n : ℤ} (hn : 0 < n) :
    IsTotallyPositive ((n : ℤ) : K) := by
  rw [← Rat.cast_intCast (α := K) n]
  exact isTotallyPositive_ratCast (by exact_mod_cast hn)

/-- A nonzero element fails to be totally positive exactly when it is negative at some real
place. The hypothesis `x ≠ 0` is needed: `0` is not totally positive, yet no real embedding
sends it to a negative number. -/
theorem not_isTotallyPositive_iff_exists_lt_zero {x : K} (hx : x ≠ 0) :
    ¬IsTotallyPositive x ↔
      ∃ (w : InfinitePlace K) (hw : w.IsReal), embedding_of_isReal hw x < 0 := by
  simp only [isTotallyPositive_iff, not_forall, not_lt]
  exact exists_congr fun w ↦ exists_congr fun hw ↦ ((map_ne_zero _).mpr hx).le_iff_lt

/-- In a totally real field, a totally positive element pairs positively with every nonzero vector
`v` of nonnegative weights on the infinite places: `0 < ∑_w τ_w(x) v_w`, where `τ_w` is the real
embedding at `w`. The hypothesis `v ≠ 0` is needed, since `v = 0` gives the pairing `0`. -/
theorem IsTotallyPositive.sum_mul_pos [NumberField K] [IsTotallyReal K] {x : K}
    (hx : IsTotallyPositive x) {v : InfinitePlace K → ℝ} (hv : 0 ≤ v) (hv₀ : v ≠ 0) :
    0 < ∑ w, embedding_of_isReal (IsTotallyReal.isReal w) x * v w := by
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hv₀
  exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (hx w _).le (hv w))
    ⟨w, Finset.mem_univ w, mul_pos (hx w _) ((hv w).lt_of_ne' hw)⟩

/-- In a totally real field a totally positive element is nonzero: the field has a real place,
at which `0` is not positive. Over a totally complex field `0` is (vacuously) totally positive. -/
theorem IsTotallyPositive.ne_zero [NumberField K] [IsTotallyReal K] {x : K}
    (hx : IsTotallyPositive x) : x ≠ 0 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rintro rfl
  simpa using hx w (IsTotallyReal.isReal w)

/-- In a totally real field the trace of a totally positive element bounds the norm of each of its
complex conjugates: the conjugates are the positive real numbers `τ_w(x)`, whose sum is the
trace. -/
theorem IsTotallyPositive.norm_le_trace [NumberField K] [IsTotallyReal K] {x : K}
    (hx : IsTotallyPositive x) (φ : K →+* ℂ) : ‖φ x‖ ≤ Algebra.trace ℚ K x := by
  have hw := IsTotallyReal.isReal (InfinitePlace.mk φ)
  rw [← InfinitePlace.apply, ← norm_embedding_of_isReal hw, Real.norm_of_nonneg (hx _ hw).le,
    ← TauCeti.NumberField.InfinitePlace.sum_embedding_of_isReal_eq_trace]
  exact Finset.single_le_sum (f := fun w ↦ embedding_of_isReal (IsTotallyReal.isReal w) x)
    (fun w _ ↦ (hx w _).le) (Finset.mem_univ _)

/-- In a totally real field the trace of a totally positive element is positive, being the sum of
its positive real conjugates. -/
theorem IsTotallyPositive.trace_pos [NumberField K] [IsTotallyReal K] {x : K}
    (hx : IsTotallyPositive x) : 0 < Algebra.trace ℚ K x := by
  have h : (0 : ℝ) < ∑ w : InfinitePlace K, embedding_of_isReal (IsTotallyReal.isReal w) x :=
    Finset.sum_pos (fun w _ ↦ hx w _) Finset.univ_nonempty
  rw [TauCeti.NumberField.InfinitePlace.sum_embedding_of_isReal_eq_trace] at h
  exact_mod_cast h

/-- **Totally positive elements are positive on integral rays of the trace dual.** Let `A ⊆ K` be
an additive subgroup, such as the character lattice of a cusp, and let `v ≠ 0` lie in its trace dual
`{x | Tr_{K/ℚ}(x a) ∈ ℤ for all a ∈ A}`, such as the cocharacter lattice, with `v` nonnegative at
every real place, as is the generator of a ray of a cusp fan. For every totally positive `ξ ∈ A`
the trace pairing `Tr_{K/ℚ}(ξ v)` is a positive integer, so it is at least `1`. -/
theorem IsTotallyPositive.one_le_trace_mul_of_mem_traceDual [NumberField K] [IsTotallyReal K]
    {A : Submodule ℤ K} {ξ v : K} (hξ : IsTotallyPositive ξ) (hξA : ξ ∈ A)
    (hvA : v ∈ Submodule.traceDual ℤ ℚ A) (hv₀ : v ≠ 0)
    (hv : ∀ w : InfinitePlace K, 0 ≤ embedding_of_isReal (IsTotallyReal.isReal w) v) :
    1 ≤ Algebra.trace ℚ K (ξ * v) := by
  obtain ⟨k, hk⟩ := Submodule.mem_traceDual.mp hvA ξ hξA
  rw [algebraMap_int_eq, eq_intCast, Algebra.traceForm_apply, mul_comm] at hk
  -- Over the real places the trace is the pairing of `ξ` with the weights `τ_w(v)`.
  have hv' : (fun w : InfinitePlace K ↦ embedding_of_isReal (IsTotallyReal.isReal w) v) ≠ 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact Function.ne_iff.mpr ⟨w, (map_ne_zero _).mpr hv₀⟩
  have hpos := hξ.sum_mul_pos hv hv'
  simp_rw [← map_mul, TauCeti.NumberField.InfinitePlace.sum_embedding_of_isReal_eq_trace,
    ← hk] at hpos
  have hk₀ : 0 < k := by exact_mod_cast hpos
  rw [← hk]
  exact_mod_cast (show 1 ≤ k by omega)

/-- The subgroup of **totally positive units** of `Kˣ`: the intersection, over the real infinite
places `w`, of the preimages of the positive units of `ℝ` under the real embedding `w`. It is the
kernel of the sign (signature) map on units, and controls the comparison between the narrow class
group `Cl⁺(K)` and the ordinary class group `Cl(K)`. -/
noncomputable def totallyPositiveUnits : Subgroup Kˣ :=
  ⨅ (w : InfinitePlace K) (hw : w.IsReal),
    (Units.posSubgroup ℝ).comap (Units.map (embedding_of_isReal hw).toMonoidHom)

/-- A unit lies in `totallyPositiveUnits` exactly when its underlying field element is totally
positive. -/
@[simp]
theorem mem_totallyPositiveUnits {u : Kˣ} :
    u ∈ totallyPositiveUnits ↔ IsTotallyPositive (u : K) := by
  simp only [totallyPositiveUnits, Subgroup.mem_iInf, Subgroup.mem_comap,
    Units.mem_posSubgroup, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    isTotallyPositive_iff]

/-- Every square of a unit is a totally positive unit. -/
theorem sq_mem_totallyPositiveUnits (u : Kˣ) : u ^ 2 ∈ totallyPositiveUnits := by
  rw [mem_totallyPositiveUnits, Units.val_pow_eq_pow_val]
  exact isTotallyPositive_sq (Units.ne_zero u)

/-- A **totally complex** field has no real infinite places. As a `simp` lemma this discharges the
vacuous real-place hypotheses in totally-positive statements: `IsTotallyPositive x` then reduces to
`True` (via `isTotallyPositive_iff`), so total positivity is automatic for every element. -/
@[simp] theorem not_isReal_of_isTotallyComplex [IsTotallyComplex K] (w : InfinitePlace K) :
    ¬ w.IsReal :=
  not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w)

/-- For a totally complex field every unit is (vacuously) totally positive:
`totallyPositiveUnits = ⊤`. -/
@[simp] theorem totallyPositiveUnits_eq_top [IsTotallyComplex K] :
    totallyPositiveUnits (K := K) = ⊤ := by
  ext u; simp

variable [NumberField K]

/-- The subgroup of **totally positive integer units** of `(𝓞 K)ˣ`: the preimage of
`totallyPositiveUnits` under the inclusion `(𝓞 K)ˣ → Kˣ`, i.e. the integer units whose image in `K`
is totally positive. It is the kernel of the integer-unit signature map; the signatures realized by
units — the quotient of `(𝓞 K)ˣ` by this subgroup — are the archimedean input to the comparison
between the narrow and ordinary class groups. -/
noncomputable def totallyPositiveIntegerUnits : Subgroup (𝓞 K)ˣ :=
  totallyPositiveUnits.comap (Units.map (algebraMap (𝓞 K) K).toMonoidHom)

omit [NumberField K] in
/-- Membership in `totallyPositiveIntegerUnits` is total positivity of the image in `K`. -/
@[simp] theorem mem_totallyPositiveIntegerUnits {u : (𝓞 K)ˣ} :
    u ∈ totallyPositiveIntegerUnits ↔ IsTotallyPositive (algebraMap (𝓞 K) K (u : 𝓞 K)) := by
  simp only [totallyPositiveIntegerUnits, Subgroup.mem_comap, mem_totallyPositiveUnits,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

omit [NumberField K] in
/-- Every square of an integer unit is a totally positive integer unit. -/
theorem sq_mem_totallyPositiveIntegerUnits (u : (𝓞 K)ˣ) :
    u ^ 2 ∈ totallyPositiveIntegerUnits := by
  rw [totallyPositiveIntegerUnits, Subgroup.mem_comap, map_pow]
  exact sq_mem_totallyPositiveUnits _

omit [NumberField K] in
/-- The squares of integer units are totally positive integer units. -/
theorem square_le_totallyPositiveIntegerUnits :
    Subgroup.square (𝓞 K)ˣ ≤ totallyPositiveIntegerUnits := by
  intro u hu
  obtain ⟨v, rfl⟩ := Subgroup.mem_square.mp hu
  simpa only [sq] using sq_mem_totallyPositiveIntegerUnits v

omit [NumberField K] in
/-- For a totally complex field every integer unit is (vacuously) totally positive:
`totallyPositiveIntegerUnits = ⊤`. -/
@[simp] theorem totallyPositiveIntegerUnits_eq_top [IsTotallyComplex K] :
    totallyPositiveIntegerUnits (K := K) = ⊤ := by
  ext u; simp

/-- **Every residue class modulo a nonzero ideal contains a nonzero totally positive integer.**
Adding a large enough multiple of the square of a nonzero element of `H` makes every real embedding
of `a` positive without moving `a` out of its class modulo `H`.

This is the archimedean adjustment behind any construction that has to reconcile an ideal-theoretic
congruence with the real places, such as choosing a coprime representative of a narrow ideal class
or a generator congruent to one modulo a ray-class modulus. -/
theorem exists_isTotallyPositive_sub_mem {H : Ideal (𝓞 K)} (hH : H ≠ ⊥) (a : 𝓞 K) :
    ∃ b : 𝓞 K, b ≠ 0 ∧ b - a ∈ H ∧ IsTotallyPositive (b : K) := by
  classical
  obtain ⟨q, hqH, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH
  -- The square of a nonzero element of `H` lies in `H` and is totally positive.
  have hpH : q ^ 2 ∈ H := by rw [sq]; exact Ideal.mul_mem_left H q hqH
  have hppos : IsTotallyPositive ((q ^ 2 : 𝓞 K) : K) := by
    simpa only [map_pow] using
      isTotallyPositive_sq (K := K) (RingOfIntegers.coe_ne_zero_iff.mpr hq0)
  set B : ℝ := ∑ w : {w : InfinitePlace K // w.IsReal},
    |embedding_of_isReal w.property (a : K)| / embedding_of_isReal w.property
        ((q ^ 2 : 𝓞 K) : K) with hB
  -- Any natural number exceeding `B` clears the negative values of `a` at every real place.
  have key : ∀ m : ℕ, B < m → IsTotallyPositive ((a + (m : 𝓞 K) * q ^ 2 : 𝓞 K) : K) := by
    intro m hm w hw
    have hpw : 0 < embedding_of_isReal hw ((q ^ 2 : 𝓞 K) : K) := hppos w hw
    have hle : |embedding_of_isReal hw (a : K)| /
        embedding_of_isReal hw ((q ^ 2 : 𝓞 K) : K) ≤ B := by
      rw [hB]
      exact Finset.single_le_sum (f := fun v : {w : InfinitePlace K // w.IsReal} =>
          |embedding_of_isReal v.property (a : K)| / embedding_of_isReal v.property
              ((q ^ 2 : 𝓞 K) : K))
        (fun v _ => div_nonneg (abs_nonneg _) (hppos v.val v.property).le)
        (a := (⟨w, hw⟩ : {w : InfinitePlace K // w.IsReal})) (Finset.mem_univ _)
    have hlt : |embedding_of_isReal hw (a : K)| <
        m * embedding_of_isReal hw ((q ^ 2 : 𝓞 K) : K) :=
      (div_lt_iff₀ hpw).mp (hle.trans_lt hm)
    have hval : embedding_of_isReal hw ((a + (m : 𝓞 K) * q ^ 2 : 𝓞 K) : K) =
        embedding_of_isReal hw (a : K) + m * embedding_of_isReal hw ((q ^ 2 : 𝓞 K) : K) := by
      push_cast
      simp
    rw [hval]
    have := neg_abs_le (embedding_of_isReal hw (a : K))
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt B
  -- One of two consecutive shifts is nonzero, and both are large enough.
  set m : ℕ := if a + (n : 𝓞 K) * q ^ 2 = 0 then n + 1 else n with hm
  have hmB : B < m := by
    rw [hm]
    split_ifs with h
    · exact hn.trans (by push_cast; linarith)
    · exact hn
  refine ⟨a + (m : 𝓞 K) * q ^ 2, ?_, by simpa using H.mul_mem_left _ hpH, key m hmB⟩
  rw [hm]
  split_ifs with h
  · have hshift : a + ((n + 1 : ℕ) : 𝓞 K) * q ^ 2 =
        (a + (n : 𝓞 K) * q ^ 2) + q ^ 2 := by
      push_cast
      ring
    rw [hshift, h, zero_add]
    exact pow_ne_zero 2 hq0
  · exact h

open Classical in
/-- The real places at which an element of a number field is negative. -/
noncomputable def negativeRealPlaces (x : K) : Finset (InfinitePlace K) :=
  Finset.univ.filter fun w ↦ ∃ hw : w.IsReal, embedding_of_isReal hw x < 0

/-- A place is a negative real place of `x` when it is real and its real embedding takes `x` to a
negative number. -/
@[simp]
theorem mem_negativeRealPlaces {x : K} {w : InfinitePlace K} :
    w ∈ negativeRealPlaces x ↔ ∃ hw : w.IsReal, embedding_of_isReal hw x < 0 := by
  classical
  simp [negativeRealPlaces]

open Classical in
/-- **The signed product formula.** The norm `N_{K/ℚ}(x)` is the product over the infinite places
of the value of the real embedding at a real place and of `w x ^ 2` at a complex place, and not
merely its absolute value as in `InfinitePlace.prod_eq_abs_norm`: a real place has a single
embedding above it, and a complex place contributes a conjugate pair, whose product is a square. -/
theorem ratCast_norm_eq_prod_dite (x : K) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) =
      ∏ w : InfinitePlace K, if hw : w.IsReal then embedding_of_isReal hw x else w x ^ 2 := by
  classical
  -- Compare in `ℂ`, where the norm is the product over all the embeddings, then descend to `ℝ`.
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, ← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x),
    TauCeti.NumberField.algebraMap_norm_eq_prod_embeddings,
    ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ : K →+* ℂ => φ x),
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  by_cases hw : IsReal w
  · -- A real place has a single embedding above it, namely `embedding w`.
    have hcard : (Finset.univ.filter fun φ : K →+* ℂ => InfinitePlace.mk φ = w).card = 1 := by
      rw [InfinitePlace.card_filter_mk_eq, hw.mult_eq_one]
    have hmem : embedding w ∈ Finset.univ.filter fun φ : K →+* ℂ => InfinitePlace.mk φ = w := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mk_embedding]
    rw [Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hmem, fun y hy => Finset.card_le_one.mp hcard.le y hy _ hmem⟩,
      Finset.prod_singleton]
    simp only [hw, ↓reduceDIte, embedding_of_isReal_apply]
  · -- A complex place has the conjugate pair `embedding w`, `conj (embedding w)` above it.
    have hne : embedding w ≠ ComplexEmbedding.conjugate (embedding w) := fun h =>
      hw (isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr h.symm))
    have hsub : ({embedding w, ComplexEmbedding.conjugate (embedding w)} : Finset (K →+* ℂ)) ⊆
        Finset.univ.filter fun φ : K →+* ℂ => InfinitePlace.mk φ = w := by
      intro φ hφ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hφ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hφ with rfl | rfl
      · exact mk_embedding w
      · rw [mk_conjugate_eq]; exact mk_embedding w
    have hcard : (Finset.univ.filter fun φ : K →+* ℂ => InfinitePlace.mk φ = w).card = 2 := by
      rw [InfinitePlace.card_filter_mk_eq, (not_isReal_iff_isComplex.mp hw).mult_eq_two]
    rw [(Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])).symm,
      Finset.prod_pair hne, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_embedding_eq]
    simp only [hw, ↓reduceDIte, Complex.ofReal_pow]

/-- **The sign of the norm.** The norm `N_{K/ℚ}(x)` of a nonzero element is positive exactly when
`x` is negative at an even number of real places. -/
theorem norm_pos_iff_even_card_negativeRealPlaces {x : K} (hx : x ≠ 0) :
    0 < Algebra.norm ℚ x ↔ Even (negativeRealPlaces x).card := by
  classical
  -- Each factor of the signed product formula is `±` its absolute value, with the sign `-`
  -- exactly at the negative real places.
  set f : InfinitePlace K → ℝ := fun w ↦
    if hw : w.IsReal then embedding_of_isReal hw x else w x ^ 2 with hf_def
  have hf (w : InfinitePlace K) : f w = (if w ∈ negativeRealPlaces x then -1 else 1) * |f w| := by
    by_cases hw : w.IsReal
    · by_cases hneg : embedding_of_isReal hw x < 0
      · simp [hf_def, hw, hneg, abs_of_neg hneg]
      · simp [hf_def, hw, hneg, abs_of_nonneg (not_lt.mp hneg)]
    · simp [hf_def, hw]
  have habs : 0 < ∏ w, |f w| := Finset.prod_pos fun w _ ↦ abs_pos.mpr <| by
    by_cases hw : w.IsReal <;> simpa [hf_def, hw] using hx
  rw [← Rat.cast_pos (K := ℝ), ratCast_norm_eq_prod_dite, ← hf_def,
    Finset.prod_congr rfl fun w _ ↦ hf w, Finset.prod_mul_distrib, Finset.prod_ite_mem,
    Finset.univ_inter, Finset.prod_const, mul_pos_iff_of_pos_right habs]
  rcases Nat.even_or_odd (negativeRealPlaces x).card with h | h
  · simp [h.neg_one_pow, h]
  · simp [h.neg_one_pow, Nat.not_even_iff_odd.mpr h]

section

variable {L : Type*} [Field L] [NumberField L]

open InfinitePlace InfinitePlace.Completion
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-- The relative norm of a nonzero totally positive element is totally positive.
Nonvanishing matters when the top field has no real places. -/
theorem IsTotallyPositive.norm (K : Type*) [Field K] [Algebra K L] {x : L}
    (hx : IsTotallyPositive x) (hx₀ : x ≠ 0) : IsTotallyPositive (Algebra.norm K x) := by
  classical
  refine isTotallyPositive_iff.mpr fun v hv ↦ ?_
  rw [← extensionEmbeddingOfIsReal_algebraMap,
    TauCeti.GlobalNumberFields.algebraMap_norm_eq_prod_norm_infiniteCompletion L v, map_prod]
  refine Finset.prod_pos fun w _ ↦ ?_
  have : w.val.LiesOver v := w.property
  by_cases hw : w.val.IsReal
  · rw [extensionEmbeddingOfIsReal_norm_of_isReal hv hw, extensionEmbeddingOfIsReal_algebraMap]
    exact isTotallyPositive_iff.mp hx _ hw
  · have hr : w.val.IsRamified K := isRamified_iff.mpr
      ⟨not_isReal_iff_isComplex.mp hw, (LiesOver.comap_eq w.val v).symm ▸ hv⟩
    rw [extensionEmbeddingOfIsReal_norm_of_isRamified hr hv]
    exact Complex.normSq_pos.mpr ((map_ne_zero _).mpr ((map_ne_zero _).mpr hx₀))

end

/-- **The norm of a nonzero totally positive element is positive.**

Over a totally complex field the hypothesis `IsTotallyPositive x` is vacuous
(`not_isReal_of_isTotallyComplex`), so this covers imaginary quadratic fields as a special case. -/
theorem norm_pos_of_isTotallyPositive {x : K} (hx : x ≠ 0) (hpos : IsTotallyPositive x) :
    0 < Algebra.norm ℚ x := by
  -- A totally positive element has no negative real places.
  have h : negativeRealPlaces x = ∅ := Finset.eq_empty_of_forall_notMem fun w hw ↦
    let ⟨hw, hneg⟩ := mem_negativeRealPlaces.mp hw
    (hpos w hw).not_gt hneg
  rw [norm_pos_iff_even_card_negativeRealPlaces hx, h, Finset.card_empty]
  exact Even.zero

/-- **The norm of a totally positive element is nonnegative.**

Over a totally complex field the hypothesis is vacuous (`not_isReal_of_isTotallyComplex`), so the
conclusion holds for every `x` there, including `x = 0` whose norm is `0`. -/
theorem norm_nonneg_of_isTotallyPositive {x : K} (hpos : IsTotallyPositive x) :
    0 ≤ Algebra.norm ℚ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (norm_pos_of_isTotallyPositive hx hpos).le

/-- **The integral norm over a totally complex field is nonnegative.** Every element of a totally
complex field is totally positive, so `norm_nonneg_of_isTotallyPositive` applies to the norm from
`𝓞 K` to `ℤ`. -/
theorem RingOfIntegers.norm_nonneg_of_isTotallyComplex [IsTotallyComplex K] (x : 𝓞 K) :
    0 ≤ Algebra.norm ℤ x := by
  have h := norm_nonneg_of_isTotallyPositive (x := (x : K)) (by simp [isTotallyPositive_iff])
  exact_mod_cast Algebra.coe_norm_int x ▸ h

/-- **Over a totally complex field, a principal ideal has the integral norm of its generator as its
absolute norm.** The integral norm is nonnegative by `norm_nonneg_of_isTotallyComplex`, so the
absolute value in `Ideal.absNorm_span_singleton` can be dropped. -/
theorem RingOfIntegers.natCast_absNorm_span_singleton_of_isTotallyComplex [IsTotallyComplex K]
    (x : 𝓞 K) : (Ideal.absNorm (Ideal.span {x}) : ℤ) = Algebra.norm ℤ x := by
  rw [Ideal.absNorm_span_singleton, Int.natAbs_of_nonneg (norm_nonneg_of_isTotallyComplex x)]

/-- **A totally positive unit of `𝓞 K` has norm `1`.** The norm of a unit is `±1`, and it is
positive by `norm_pos_of_isTotallyPositive`.

Over a totally complex field the hypothesis is vacuous (`not_isReal_of_isTotallyComplex`), so
there every unit of `𝓞 K` has norm `1`. -/
theorem _root_.Units.norm_eq_one_of_isTotallyPositive (u : (𝓞 K)ˣ)
    (hu : IsTotallyPositive ((u : 𝓞 K) : K)) : Algebra.norm ℤ (u : 𝓞 K) = 1 := by
  rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with h | h
  · exact h
  · have hpos := norm_pos_of_isTotallyPositive (by simp) hu
    rw [← Algebra.coe_norm_int, h] at hpos
    norm_num at hpos

/-- `totallyPositiveUnits` has **finite index** in `Kˣ`: it is a finite intersection, over the real
infinite places, of the finite-index preimages of the positive units of `ℝ` (via the general
`Units.instFiniteIndexPosSubgroup` and `Subgroup.instFiniteIndexComap`). -/
instance finiteIndex_totallyPositiveUnits : (totallyPositiveUnits (K := K)).FiniteIndex := by
  rw [totallyPositiveUnits, iInf_subtype']
  exact Subgroup.finiteIndex_iInf fun _ => inferInstance

/-- `totallyPositiveIntegerUnits` has **finite index** in `(𝓞 K)ˣ`: it is the preimage of the
finite-index subgroup `totallyPositiveUnits` of `Kˣ`. -/
instance finiteIndex_totallyPositiveIntegerUnits :
    (totallyPositiveIntegerUnits (K := K)).FiniteIndex := by
  rw [totallyPositiveIntegerUnits]
  infer_instance

end NumberField

/-! ### The totally positive multiplier units of a submodule -/

open scoped Pointwise

namespace Submodule

variable {K : Type*} [Field K]

/-- The **totally positive multiplier units** `U_M⁺` of a `ℤ`-submodule `M` of a field `K`: the
totally positive units `u` of `K` with `u M = M`. -/
noncomputable def multiplierUnits (M : Submodule ℤ K) : Subgroup Kˣ :=
  NumberField.totallyPositiveUnits ⊓ MulAction.stabilizer Kˣ (M : Set K)

/-- A unit `u` lies in `U_M⁺` exactly when it is totally positive and multiplication by `u`
preserves membership in `M`. -/
@[simp]
theorem mem_multiplierUnits {M : Submodule ℤ K} {u : Kˣ} :
    u ∈ M.multiplierUnits ↔
      NumberField.IsTotallyPositive (u : K) ∧ ∀ m : K, m ∈ M ↔ (u : K) * m ∈ M := by
  rw [multiplierUnits, Subgroup.mem_inf, NumberField.mem_totallyPositiveUnits,
    TauCeti.mem_stabilizer_set_units_iff]
  simp only [SetLike.mem_coe]

/-- Scaling a submodule does not change its totally positive multiplier units. -/
@[simp]
theorem multiplierUnits_smul (a : Kˣ) (M : Submodule ℤ K) :
    (a • M).multiplierUnits = M.multiplierUnits := by
  rw [multiplierUnits, multiplierUnits, Units.smul_def, coe_pointwise_smul, ← Units.smul_def,
    MulAction.stabilizer_smul_eq_right]

/-- A totally positive unit `u` of `𝓞 K` multiplies every `𝓞 K`-submodule `I` of `K` onto itself,
so its image in `Kˣ` is a totally positive multiplier unit of `I`, viewed as a `ℤ`-submodule. -/
theorem units_map_mem_multiplierUnits_restrictScalars (I : Submodule (𝓞 K) K)
    {u : (𝓞 K)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits) :
    Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u ∈ (I.restrictScalars ℤ).multiplierUnits := by
  refine mem_multiplierUnits.mpr ⟨NumberField.mem_totallyPositiveIntegerUnits.mp hu, fun m ↦ ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_ofClass, restrictScalars_mem]
  simpa [Units.smul_def, Algebra.smul_def] using (I.smul_mem_iff' u).symm

/-- **`U⁺` of a lattice with multiplier ring `𝓞 K`.** For a nonzero finitely generated
`𝓞 K`-submodule `I` of a field `K`, viewed as a `ℤ`-submodule, the totally positive multiplier units
are the images of the totally positive units of `𝓞 K`: a unit `u` of `K` with `u I = I` is integral
over `𝓞 K`, hence over `ℤ`, together with its inverse. -/
theorem multiplierUnits_restrictScalars {I : Submodule (𝓞 K) K} (hI : I ≠ ⊥) (hfg : I.FG) :
    (I.restrictScalars ℤ).multiplierUnits =
      NumberField.totallyPositiveIntegerUnits.map
        (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)) := by
  refine le_antisymm (fun u hu => ?_) (Subgroup.map_le_iff_le_comap.2 fun v hv =>
    units_map_mem_multiplierUnits_restrictScalars I hv)
  obtain ⟨hpos, hmul⟩ := mem_multiplierUnits.1 hu
  -- A unit of `K` preserving `I` is integral over `𝓞 K`, hence over `ℤ`.
  have hint (w : Kˣ) (hw : ∀ m ∈ I, (w : K) * m ∈ I) : (w : K) ∈ integralClosure ℤ K :=
    (mem_integralClosure_iff ℤ K).2
      (isIntegral_trans _ (isIntegral_of_smul_mem_submodule I hI hfg _ hw))
  have h₁ := hint u fun m hm => (hmul m).1 hm
  have h₂ := hint u⁻¹ fun m hm => by simpa using (hmul ((u⁻¹ : Kˣ) * m)).2 (by simpa using hm)
  have h₃ : (⟨_, h₁⟩ : 𝓞 K) * ⟨_, h₂⟩ = 1 := by ext; simp
  have h₄ : (⟨_, h₂⟩ : 𝓞 K) * ⟨_, h₁⟩ = 1 := by ext; simp
  let v : (𝓞 K)ˣ := ⟨_, _, h₃, h₄⟩
  exact ⟨v, NumberField.mem_totallyPositiveIntegerUnits.2 (by simpa [v] using hpos),
    Units.ext (by simp [v])⟩

end Submodule

namespace FractionalIdeal

open scoped nonZeroDivisors

variable {K : Type*} [Field K]

/-- **`U⁺` of a fractional ideal.** The totally positive multiplier units of an invertible
fractional ideal `I` of `𝓞 K`, viewed as a `ℤ`-submodule of `K`, are the images of the totally
positive units of `𝓞 K`. -/
theorem multiplierUnits_restrictScalars (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((I : Submodule (𝓞 K) K).restrictScalars ℤ).multiplierUnits =
      NumberField.totallyPositiveIntegerUnits.map
        (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)) :=
  Submodule.multiplierUnits_restrictScalars (coeToSubmodule_ne_bot.2 I.ne_zero) (fg_unit I)

end FractionalIdeal
