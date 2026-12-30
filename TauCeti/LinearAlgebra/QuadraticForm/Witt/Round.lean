/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Dual
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Quaternion.Splitting.Criterion
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic

/-!
# Round quadratic forms

A quadratic form is *round* when its represented units are exactly its unit similarity factors,
the units `c` with `c • Q ≅ Q`. This file proves that the diagonal one- and two-fold Pfister forms
are round, over any commutative ring and with parameters that need not be units.

It also develops roundness in every characteristic, as needed for quadratic Pfister forms
`⟨⟨a₁, …, aₘ⟩⟩_b ⊗ [1, a₀]`. The binary form `[1, a₀] = x² + x y + a₀ y²` is the norm form of a
quadratic algebra, and multiplication in that algebra shows that it is round. Tensoring with the
binary bilinear Pfister form `⟨⟨a⟩⟩_b = ⟨1, -a⟩_b`, which sends `ρ` to `ρ ⊥ -a ρ`, preserves the
property that every represented unit is a similarity factor. For such a `ρ` that is moreover
nonzero, finite-dimensional and nonsingular, and for a unit `a`, `ρ ⊥ -a ρ` is isotropic exactly
when it is hyperbolic, exactly when `ρ` represents `a`.
These are the base case and the inductive step of the proof that quadratic Pfister forms of every
fold are round. Over any field, the inductive step also gives the roundness of the diagonal Pfister
forms of every fold, `TauCeti.presentedForm_pfisterForm_smul_equivalent_iff` in
`TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Round`.

The file then specializes the two-fold result to the sum of four squares `⟨1, 1, 1, 1⟩`, and
deduces that `4 • ⟨c⟩ = 4 • ⟨1⟩` in `TauCeti.RegularFormClass` over a field when `c` is a sum of
four squares, in particular when `c` is the image of a natural number.

Finally, let `ρ` be a diagonal form in `n` variables with unit weights whose represented units are
similarity factors, over a field `K` in which `2` is invertible, and let `i` be the formal generator
of the quadratic algebra `K[T]/(T² + 1)`. If for all `r` and `s` in `K` the form `⟨r + i s⟩ ⊥ ρ` in
`n + 1` variables over this algebra has a nontrivial zero, then `ρ` represents every sum of two
squares `x ^ 2 + y ^ 2`.

This criterion is the step for two squares in Pfister's theorem on sums of squares. It is applied to
`m`-fold Pfister forms over the field of rational functions in at most `m` variables over a real
closed field, where the Tsen–Lang theorem supplies the zeros.

## Main results

* `TauCeti.oneFoldPfister_smul_equivalent_iff` characterizes similarity factors for
  one-fold Pfister forms.
* `TauCeti.twoFoldPfister_smul_equivalent_iff` characterizes similarity factors for
  two-fold Pfister forms.
* `TauCeti.sumFourSquares_smul_equivalent_iff`: the sum of four squares `⟨1, 1, 1, 1⟩`, the
  two-fold Pfister form `⟨⟨-1, -1⟩⟩`, has as similarity factors exactly the units that are sums
  of four squares.
* `TauCeti.RegularFormClass.four_nsmul_mk_eq_of_mem_unitValueSet`: over a field, a sum of four
  squares `c` satisfies `4 • ⟨c⟩ = 4 • ⟨1⟩` in `TauCeti.RegularFormClass`.
* `TauCeti.RegularFormClass.four_nsmul_mk_eq_of_eq_natCast`: over a field, the image `m` of a
  natural number satisfies `4 • ⟨m⟩ = 4 • ⟨1⟩`, by Lagrange's four-square theorem.
* `TauCeti.binaryQuadraticForm_one_smul_equivalent_iff`: the binary form `[1, a₀]` is round.
* `QuadraticMap.one_sub_smul_prod_neg_smul_equivalent`: `Q ⊥ -b Q` is similar to itself with
  factor `1 - b` whenever `1 - b` is a unit.
* `TauCeti.smul_prod_neg_smul_equivalent_of_represents`: the roundness step, from `ρ` to
  `ρ ⊥ -a ρ`.
* `TauCeti.represents_of_apply_eq_apply_mul`: a form `ρ` whose represented units are similarity
  factors represents `c` if `ρ w = ρ v * c` for some `v` and `w`, not both in the radical of `ρ`.
* `TauCeti.prod_neg_smul_tfae`: for a nonzero, finite-dimensional, nonsingular `ρ` whose
  represented units are similarity factors, and for a unit `a`, `ρ ⊥ -a ρ` is isotropic, exactly
  when it is hyperbolic, exactly when `ρ` represents `a`.
* `TauCeti.represents_sq_add_sq_of_apply_sub_apply_eq`: a form `ρ` whose represented units are
  similarity factors represents `x ^ 2 + y ^ 2` if `ρ u - ρ v = x * m` and `polar ρ u v = y * m` for
  some `u`, `v`, `m` with `u` or `v` outside the radical or `m ≠ 0`.
* `TauCeti.represents_presentedForm_sq_add_sq_of_forall`: a diagonal form `ρ` with unit weights
  whose represented units are similarity factors represents every sum of two squares, if `2` is
  invertible and all forms `⟨r + i s⟩ ⊥ ρ` with `r` and `s` in `K` have a nontrivial zero over the
  quadratic algebra `K[T]/(T² + 1)` with formal generator `i`.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter X, §1.
* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  American Mathematical Society Colloquium Publications 56 (2008), Chapter II, §9
  (Example 9.3 and Proposition 9.8).
* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, proof of
  Theorem 6.4.17 (pp. 120–121), for sums of two squares. There `ρ` is a Pfister form, and for `-1`
  not a square the zero is written in the basis `1`, `x + i y` of `K(i)`, with `x y ≠ 0`. Here it is
  written in the basis `1`, `i`, which allows all `x` and `y`.
-/

public section

open QuadraticMap
open scoped Quaternion

namespace TauCeti

universe u

variable {R : Type u} [CommRing R]

/-- A unit is a similarity factor of the one-fold Pfister form `⟨1, -a⟩` exactly when
the form represents it. -/
@[simp]
theorem oneFoldPfister_smul_equivalent_iff (a : R) (c : Rˣ) :
    ((c : R) • weightedSumSquares R ![1, -a]).Equivalent
      (weightedSumSquares R ![1, -a]) ↔
        c ∈ unitValueSet (weightedSumSquares R ![1, -a]) := by
  have hscale :
      (c : R) • weightedSumSquares R ![1, -a] =
        weightedSumSquares R ![(c : R), (1 : R) * -a * c] := by
    ext x
    simp [weightedSumSquares_apply, Fin.sum_univ_two]
    ring
  rw [hscale]
  exact ⟨fun h => (mem_unitValueSet_binary_iff_equivalent (1 : R) (-a) c).mpr h.symm,
    fun h => ((mem_unitValueSet_binary_iff_equivalent (1 : R) (-a) c).mp h).symm⟩

/-- A unit is a similarity factor of the two-fold Pfister form `⟨1, -a, -b, ab⟩` exactly
when the form represents it. -/
@[simp]
theorem twoFoldPfister_smul_equivalent_iff (a b : R) (c : Rˣ) :
    ((c : R) • weightedSumSquares R ![1, -a, -b, a * b]).Equivalent
      (weightedSumSquares R ![1, -a, -b, a * b]) ↔
        c ∈ unitValueSet (weightedSumSquares R ![1, -a, -b, a * b]) := by
  constructor
  · intro h
    rw [← h.unitValueSet_eq, mem_unitValueSet, represents_iff]
    exact ⟨![1, 0, 0, 0], by simp [weightedSumSquares_apply, Fin.sum_univ_four]⟩
  intro hc
  let e := QuaternionAlgebra.normFormIsometryEquivWeightedSumSquares a b
  have hc' : Represents (QuaternionAlgebra.normForm a 0 b) (c : R) :=
    (e.represents_iff (c : R)).mpr (mem_unitValueSet.mp hc)
  rw [represents_iff, Set.mem_range] at hc'
  obtain ⟨q, hq⟩ := hc'
  have hqUnit : IsUnit q :=
    (QuaternionAlgebra.isUnit_iff_normForm_isUnit a 0 b q).mpr (by
      rw [hq]
      exact c.isUnit)
  let u : ℍ[R,a,b]ˣ := hqUnit.unit
  have hu : QuaternionAlgebra.normForm a 0 b (u : ℍ[R,a,b]) = c := by
    rw [hqUnit.unit_spec]
    exact hq
  refine ⟨{
    toLinearEquiv :=
      (e.symm.toLinearEquiv.trans (Units.mulLeftLinearEquiv R ℍ[R,a,b] u)).trans e.toLinearEquiv
    map_app' := ?_
  }⟩
  intro x
  -- Expose the three maps in the composite linear equivalence to apply their quadratic-form laws.
  change weightedSumSquares R ![1, -a, -b, a * b]
      (e ((u : ℍ[R,a,b]) * e.symm x)) =
    (c : R) * weightedSumSquares R ![1, -a, -b, a * b] x
  rw [e.map_app, QuaternionAlgebra.normForm_mul, hu, e.symm.map_app]

/-- A unit is a similarity factor of the sum of four squares `⟨1, 1, 1, 1⟩` exactly when it is a
sum of four squares. This is `TauCeti.twoFoldPfister_smul_equivalent_iff` for `a = b = -1`. -/
@[simp]
theorem sumFourSquares_smul_equivalent_iff (c : Rˣ) :
    ((c : R) • weightedSumSquares R fun _ : Fin 4 ↦ (1 : R)).Equivalent
      (weightedSumSquares R fun _ : Fin 4 ↦ (1 : R)) ↔
        c ∈ unitValueSet (weightedSumSquares R fun _ : Fin 4 ↦ (1 : R)) := by
  have hone : (![1, -(-1), -(-1), (-1) * (-1)] : Fin 4 → R) = fun _ ↦ 1 := by
    funext i
    fin_cases i <;> simp
  simpa only [hone] using twoFoldPfister_smul_equivalent_iff (-1 : R) (-1) c

/-- Over a field, if the unit `c` is a sum of four squares, then `⟨c, c, c, c⟩ ≅ ⟨1, 1, 1, 1⟩`,
that is, `4 • ⟨c⟩ = 4 • ⟨1⟩` in `TauCeti.RegularFormClass`. -/
theorem RegularFormClass.four_nsmul_mk_eq_of_mem_unitValueSet {K : Type*} [Field K] {c : Kˣ}
    (hc : c ∈ unitValueSet (weightedSumSquares K fun _ : Fin 4 ↦ (1 : K))) :
    4 • Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ c⟩ =
      4 • Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ 1⟩ := by
  rw [← RegularFormClass.mk_const, ← RegularFormClass.mk_const, RegularFormClass.mk_eq_mk_iff,
    presentedForm_eq_weightedSumSquares_coe, presentedForm_eq_weightedSumSquares_coe]
  have hround := (sumFourSquares_smul_equivalent_iff c).2 hc
  rw [smul_weightedSumSquares] at hround
  convert hround using 2
  funext i
  simp

/-- Over a field, if the unit `m` is the image of a natural number `n`, then
`⟨m, m, m, m⟩ ≅ ⟨1, 1, 1, 1⟩`, that is, `4 • ⟨m⟩ = 4 • ⟨1⟩` in `TauCeti.RegularFormClass`: by
Lagrange's four-square theorem `n` is a sum of four squares. -/
theorem RegularFormClass.four_nsmul_mk_eq_of_eq_natCast {K : Type*} [Field K] {m : Kˣ} {n : ℕ}
    (hm : (m : K) = n) :
    4 • Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ m⟩ =
      4 • Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ 1⟩ := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  refine four_nsmul_mk_eq_of_mem_unitValueSet ?_
  rw [mem_unitValueSet, QuadraticMap.represents_iff]
  refine ⟨![(a : K), b, c, d], ?_⟩
  simp only [weightedSumSquares_apply, Fin.sum_univ_four, smul_eq_mul, hm, ← habcd]
  push_cast
  simp [pow_two]

/-! ### The norm form of a quadratic algebra -/

/-- The binary form `[1, a₀] = x² + x y + a₀ y²` is the norm form of the quadratic algebra
`R[ω] / (ω² - ω + a₀)`, read in the basis `1, ω`. -/
theorem binaryQuadraticForm_one_linearEquivTuple (a₀ : R) (z : QuadraticAlgebra R (-a₀) 1) :
    binaryQuadraticForm R 1 a₀ (QuadraticAlgebra.linearEquivTuple (-a₀) 1 z) = z.norm := by
  simp [QuadraticAlgebra.linearEquivTuple_apply, QuadraticAlgebra.norm_def]
  ring

/-- **The binary form `[1, a₀]` is round** (Elman–Karpenko–Merkurjev, Example 9.3): a unit is a
similarity factor of `[1, a₀] = x² + x y + a₀ y²` exactly when the form represents it. Left
multiplication by an element of norm `c` in the quadratic algebra `R[ω] / (ω² - ω + a₀)` is a
similarity with factor `c`. No hypothesis on `a₀` or on the characteristic is needed: the algebra
may be split or nonreduced. -/
@[simp]
theorem binaryQuadraticForm_one_smul_equivalent_iff (a₀ : R) (c : Rˣ) :
    ((c : R) • binaryQuadraticForm R 1 a₀).Equivalent (binaryQuadraticForm R 1 a₀) ↔
      c ∈ unitValueSet (binaryQuadraticForm R 1 a₀) := by
  refine ⟨fun h => mem_unitValueSet.mpr (represents_of_smul_equivalent
    ((represents_iff (binaryQuadraticForm R 1 a₀) 1).mpr ⟨![1, 0], by simp⟩) h), fun hc => ?_⟩
  obtain ⟨v, hv⟩ := (represents_iff _ _).mp (mem_unitValueSet.mp hc)
  let e := QuadraticAlgebra.linearEquivTuple (R := R) (-a₀) 1
  have hnorm (x : Fin 2 → R) : (e.symm x).norm = binaryQuadraticForm R 1 a₀ x := by
    rw [← binaryQuadraticForm_one_linearEquivTuple, e.apply_symm_apply]
  have hz : IsUnit (e.symm v) :=
    QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [hnorm, hv]; exact c.isUnit)
  -- The similarity is `x ↦ e (e.symm v * e.symm x)`: left multiplication by `e.symm v`.
  refine ⟨⟨e.symm ≪≫ₗ Units.mulLeftLinearEquiv R _ hz.unit ≪≫ₗ e, fun x => ?_⟩⟩
  simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    Units.mulLeftLinearEquiv_apply, e, binaryQuadraticForm_one_linearEquivTuple, map_mul,
    hz.unit_spec, hnorm, hv, smul_apply, smul_eq_mul]

/-! ### The roundness step -/

/-- **`Q ⊥ -b Q` is similar to itself with factor `1 - b`**: if `1 - b` is a unit, then
`(1 - b)(Q ⊥ -b Q) ≅ Q ⊥ -b Q`, through `(u, v) ↦ (u + b v, u + v)`. This is the value `1 - b` of
the binary bilinear Pfister form `⟨1, -b⟩`, tensored with `Q`. -/
theorem _root_.QuadraticMap.one_sub_smul_prod_neg_smul_equivalent {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (Q : QuadraticMap R M N) {b : R}
    (hb : IsUnit (1 - b)) :
    ((1 - b) • Q.prod ((-b) • Q)).Equivalent (Q.prod ((-b) • Q)) := by
  obtain ⟨w, hw⟩ := hb.exists_left_inv
  let f : M × M →ₗ[R] M × M :=
    (LinearMap.fst R M M + b • LinearMap.snd R M M).prod
      (LinearMap.fst R M M + LinearMap.snd R M M)
  let g : M × M →ₗ[R] M × M :=
    w • (LinearMap.fst R M M - b • LinearMap.snd R M M).prod
      (LinearMap.snd R M M - LinearMap.fst R M M)
  have hf (x : M × M) : f x = (x.1 + b • x.2, x.1 + x.2) := rfl
  have hg (x : M × M) : g x = (w • (x.1 - b • x.2), w • (x.2 - x.1)) := rfl
  refine ⟨⟨LinearEquiv.ofLinearMap f g ?_ ?_, fun x => ?_⟩⟩
  -- `f` and `g` are mutually inverse because `w (1 - b) = 1`.
  iterate 2
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · simp only [LinearMap.comp_apply, hf, hg, LinearMap.id_apply]
      linear_combination (norm := module) hw • x.1
    · simp only [LinearMap.comp_apply, hf, hg, LinearMap.id_apply]
      linear_combination (norm := module) hw • x.2
  · rw [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofLinearMap]
    have h₁ : Q (x.1 + b • x.2) = Q x.1 + (b * b) • Q x.2 + b • polar Q x.1 x.2 := by
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_right]
    have h₂ : Q (x.1 + x.2) = Q x.1 + Q x.2 + polar Q x.1 x.2 := QuadraticMap.map_add Q _ _
    simp only [hf, QuadraticMap.prod_apply, smul_apply, h₁, h₂]
    module

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If every unit represented by `ρ` is a similarity factor of `ρ`, then every unit represented by
`ρ` is a similarity factor of `ρ ⊥ -b ρ`. -/
private theorem smul_prod_neg_smul_equivalent_of_represents_self {ρ : QuadraticForm K V}
    (hρ : ∀ c : Kˣ, ρ.Represents (c : K) → ((c : K) • ρ).Equivalent ρ) (b : K) {d : Kˣ}
    (hd : ρ.Represents (d : K)) :
    ((d : K) • ρ.prod ((-b) • ρ)).Equivalent (ρ.prod ((-b) • ρ)) := by
  rw [smul_prod, smul_comm (d : K) (-b) ρ]
  exact (hρ d hd).prod ((hρ d hd).smul (-b))

/-- If every unit represented by `ρ` is a similarity factor of `ρ`, then so is the inverse of
every nonzero value of `ρ`. -/
private theorem inv_smul_equivalent_of_represents {ρ : QuadraticForm K V}
    (hρ : ∀ c : Kˣ, ρ.Represents (c : K) → ((c : K) • ρ).Equivalent ρ) {x : K} (hx : x ≠ 0)
    (h : ρ.Represents x) : ((x⁻¹ : K) • ρ).Equivalent ρ := by
  simpa [smul_smul, inv_mul_cancel₀ hx] using ((hρ (Units.mk0 x hx) h).smul x⁻¹).symm

/-- **The roundness step** (Elman–Karpenko–Merkurjev, Proposition 9.8): if every unit represented
by a quadratic form `ρ` is a similarity factor of `ρ`, then the same holds for
`⟨⟨a⟩⟩_b ⊗ ρ = ρ ⊥ -a ρ`, for every scalar `a`. Applied to a round `ρ`, which represents `1`, this
says that `⟨⟨a⟩⟩_b ⊗ ρ` is again round: it represents `1` too, so it represents each of its
similarity factors (`QuadraticMap.represents_of_smul_equivalent`). -/
theorem smul_prod_neg_smul_equivalent_of_represents {ρ : QuadraticForm K V}
    (hρ : ∀ c : Kˣ, ρ.Represents (c : K) → ((c : K) • ρ).Equivalent ρ) (a : K) (c : Kˣ)
    (hc : (ρ.prod ((-a) • ρ)).Represents (c : K)) :
    ((c : K) • ρ.prod ((-a) • ρ)).Equivalent (ρ.prod ((-a) • ρ)) := by
  obtain ⟨⟨u, v⟩, huv⟩ := (represents_iff _ _).mp hc
  simp only [QuadraticMap.prod_apply, smul_apply, smul_eq_mul] at huv
  have hrep (w : V) : ρ.Represents (ρ w) := (represents_iff _ _).mpr ⟨w, rfl⟩
  -- Write `c = x - a y` with `x = ρ u` and `y = ρ v`.
  by_cases hy : ρ v = 0
  · exact smul_prod_neg_smul_equivalent_of_represents_self hρ a (by simpa [hy, ← huv] using hrep u)
  have hyρ := hρ (Units.mk0 _ hy) (hrep v)
  by_cases hx : ρ u = 0
  · -- `c = -a y`: scaling by `c` swaps the two summands up to similarity.
    rw [hx, zero_add] at huv
    have h₁ : ((c : K) • ρ).Equivalent ((-a) • ρ) := by
      rw [← huv, ← smul_smul]
      exact hyρ.smul (-a)
    have h₂ : ((c : K) • (-a) • ρ).Equivalent ρ := by
      have ha : a ≠ 0 := neg_ne_zero.mp (left_ne_zero_of_mul (huv ▸ c.ne_zero))
      have hay := hρ (Units.mk0 (ρ (a • v)) (by simp [QuadraticMap.map_smul, ha, hy])) (hrep _)
      rw [smul_smul, ← huv, show -a * ρ v * -a = ρ (a • v) by
        rw [QuadraticMap.map_smul, smul_eq_mul]; ring]
      exact hay
    rw [smul_prod]
    exact (h₁.prod h₂).trans ⟨IsometryEquiv.prodComm _ _⟩
  -- `c = x (1 - b)` with `b = a y / x`, and `ρ ⊥ -a ρ ≅ ρ ⊥ -b ρ` because `y / x` is a similarity
  -- factor of `ρ`.
  set b := a * (ρ v / ρ u) with hb
  have hcb : (c : K) = ρ u * (1 - b) := by
    rw [← huv, hb]
    field_simp
    ring
  have hinv := inv_smul_equivalent_of_represents hρ hx (hrep u)
  have hE : (ρ.prod ((-a) • ρ)).Equivalent (ρ.prod ((-b) • ρ)) := by
    refine (Equivalent.refl ρ).prod ?_
    rw [show (-b) • ρ = (-a) • (ρ v • ((ρ u)⁻¹ • ρ)) by
      rw [smul_smul, smul_smul, hb]; congr 1; ring]
    exact ((hinv.smul (ρ v)).trans hyρ).smul (-a) |>.symm
  refine (hE.smul (c : K)).trans (Equivalent.trans ?_ hE.symm)
  rw [hcb, ← smul_smul]
  exact ((QuadraticMap.one_sub_smul_prod_neg_smul_equivalent ρ
    (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (hcb ▸ c.ne_zero)))).smul (ρ u)).trans
    (smul_prod_neg_smul_equivalent_of_represents_self hρ b (d := Units.mk0 _ hx) (hrep u))

/-- Let `ρ` be a quadratic form, every represented unit of which is a similarity factor. If
`ρ w = ρ v * c`, where `v` or `w` lies outside the radical of `ρ`, then `ρ` represents `c`. The
value `ρ v` may be zero. -/
theorem represents_of_apply_eq_apply_mul {ρ : QuadraticForm K V}
    (hρ : ∀ c : Kˣ, ρ.Represents (c : K) → ((c : K) • ρ).Equivalent ρ)
    {v w : V} (hvw : v ∉ ρ.radical ∨ w ∉ ρ.radical) {c : K} (h : ρ w = ρ v * c) :
    ρ.Represents c := by
  by_cases hv0 : ρ v = 0
  · -- `v` or `w` is isotropic and pairs nontrivially with some `t`, so `ρ` represents every scalar.
    obtain ⟨z, hz0, hz⟩ : ∃ z, ρ z = 0 ∧ z ∉ ρ.radical :=
      hvw.elim (⟨v, hv0, ·⟩) (⟨w, by rw [h, hv0, zero_mul], ·⟩)
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.mp fun hp ↦ hz (mem_radical_iff.mpr ⟨hz0, hp⟩)
    rw [polarBilin_apply_apply, LinearMap.zero_apply] at ht
    exact represents_of_apply_eq_zero_of_isUnit_polar ρ hz0 ht.isUnit c
  · -- `ρ v • ρ ≅ ρ` represents `ρ w = ρ v * c`, so `ρ` represents `c`.
    obtain ⟨f⟩ := hρ (Units.mk0 _ hv0) (by rw [Units.val_mk0, represents_iff]; exact ⟨v, rfl⟩)
    rw [Units.val_mk0] at f
    refine (represents_smul_same_iff (isUnit_iff_ne_zero.mpr hv0) ρ c).mp
      ((f.represents_iff _).mpr ((represents_iff _ _).mpr ⟨w, ?_⟩))
    rw [h, smul_eq_mul]

/-- **Isotropy of `⟨⟨a⟩⟩_b ⊗ ρ`** (Elman–Karpenko–Merkurjev, Proposition 9.8): let `ρ` be a nonzero
finite-dimensional quadratic form with nondegenerate polar form, every represented unit of which
is a similarity factor (for instance a round form). For a unit `a`, the following are equivalent:
* `ρ ⊥ -a ρ` is isotropic;
* `ρ ⊥ -a ρ` is hyperbolic, isometric to the hyperbolic form on `Module.Dual K V × V`;
* `ρ` represents `a`.

No assumption on the characteristic of `K` is needed. -/
theorem prod_neg_smul_tfae [FiniteDimensional K V] [Nontrivial V] {ρ : QuadraticForm K V}
    (hρ : ∀ c : Kˣ, ρ.Represents (c : K) → ((c : K) • ρ).Equivalent ρ)
    (hρn : ρ.polarBilin.Nondegenerate) (a : Kˣ) :
    [¬(ρ.prod ((-(a : K)) • ρ)).Anisotropic,
      (ρ.prod ((-(a : K)) • ρ)).Equivalent (QuadraticForm.dualProd K V),
      ρ.Represents (a : K)].TFAE := by
  tfae_have 3 → 2 := fun h => by
    have hneg : ((-(a : K)) • ρ).Equivalent (-ρ) := by
      rw [← neg_one_smul K ρ, ← neg_one_mul, ← smul_smul]
      exact (hρ a h).smul _
    exact ((Equivalent.refl ρ).prod hneg).trans
      (ρ.prod_neg_equivalent_dualProd_of_nondegenerate hρn)
  tfae_have 2 → 1 := fun h => by
    rw [h.anisotropic_iff]
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact fun h' => hv (congrArg Prod.snd (h' (0, v) (by simp)))
  tfae_have 1 → 3 := fun h => by
    obtain ⟨⟨u, v⟩, hne, h0⟩ := (not_anisotropic_iff_exists _).mp h
    simp only [QuadraticMap.prod_apply, smul_apply, smul_eq_mul] at h0
    -- `ρ u = ρ v * a` with `u` and `v` not both zero, and the radical of `ρ` is trivial.
    refine represents_of_apply_eq_apply_mul hρ (v := v) (w := u) ?_ (by linear_combination h0)
    rw [(nondegenerate_of_nondegenerate_polarBilin hρn).radical_eq_bot, Submodule.mem_bot,
      Submodule.mem_bot]
    exact not_and_or.mp fun ⟨hv, hu⟩ ↦ hne (Prod.ext hu hv)
  tfae_finish

/-! ### Sums of two squares -/

/-- Let `ρ` be a quadratic form, every represented unit of which is a similarity factor. If
`ρ u - ρ v = x * m` and `polar ρ u v = y * m`, where `u` or `v` lies outside the radical of `ρ` or
`m ≠ 0`, then `ρ` represents `x ^ 2 + y ^ 2`.

The two equations say that `ρ (u + i v) = (x + i y) m` over the quadratic algebra `K[T]/(T² + 1)`
with formal generator `i`. -/
theorem represents_sq_add_sq_of_apply_sub_apply_eq {ρ : QuadraticForm K V}
    (hρ : ∀ c : Kˣ, ρ.Represents (c : K) → ((c : K) • ρ).Equivalent ρ)
    {x y m : K} {u v : V} (h0 : u ∉ ρ.radical ∨ v ∉ ρ.radical ∨ m ≠ 0)
    (hre : ρ u - ρ v = x * m) (him : polar ρ u v = y * m) : ρ.Represents (x ^ 2 + y ^ 2) := by
  by_cases hu : u ∈ ρ.radical
  · by_cases hv : v ∈ ρ.radical
    · -- Both values and the polar term vanish and `m ≠ 0`, so `x = y = 0`.
      have hm : m ≠ 0 := (h0.resolve_left (not_not.mpr hu)).resolve_left (not_not.mpr hv)
      obtain ⟨hu0, hup⟩ := mem_radical_iff.mp hu
      have hx : x = 0 := by simpa [hu0, (mem_radical_iff.mp hv).1, hm] using hre
      have hy : y = 0 := by simpa [← polarBilin_apply_apply, hup, hm] using him
      simp [hx, hy]
    · -- `ρ (y u - x v) = ρ v (x ^ 2 + y ^ 2)`
      refine represents_of_apply_eq_apply_mul hρ (w := y • u + (-x) • v) (.inl hv) ?_
      simp only [ρ.apply_smul_add_smul, smul_eq_mul]
      linear_combination y ^ 2 * hre - x * y * him
  · -- `ρ (x u + y v) = ρ u (x ^ 2 + y ^ 2)`
    refine represents_of_apply_eq_apply_mul hρ (w := x • u + y • v) (.inl hu) ?_
    simp only [ρ.apply_smul_add_smul, smul_eq_mul]
    linear_combination -y ^ 2 * hre + x * y * him

/-- Let `-1` be a nonsquare in `K`, and let `ρ` be a quadratic form, every represented unit of which
is a similarity factor. If `ρ (u + i v) = (x + i y) (s + i t) ^ 2` over `K(i)`, stated as two
equations over `K`, where `u` or `v` lies outside the radical of `ρ` or `s` or `t` is nonzero, then
`ρ` represents `x ^ 2 + y ^ 2`. -/
private theorem represents_sq_add_sq_of_not_isSquare_neg_one {ρ : QuadraticForm K V}
    (hρ : ∀ c : Kˣ, ρ.Represents (c : K) → ((c : K) • ρ).Equivalent ρ)
    (hi : ¬IsSquare (-1 : K)) {x y s t : K} {u v : V}
    (h0 : u ∉ ρ.radical ∨ v ∉ ρ.radical ∨ s ≠ 0 ∨ t ≠ 0)
    (hre : ρ u - ρ v = x * (s ^ 2 - t ^ 2) - 2 * y * s * t)
    (him : polar ρ u v = y * (s ^ 2 - t ^ 2) + 2 * x * s * t) :
    ρ.Represents (x ^ 2 + y ^ 2) := by
  by_cases hN : s ^ 2 + t ^ 2 = 0
  · obtain ⟨hs, ht⟩ := (sq_sub_mul_sq_eq_zero_iff hi (p := s) (q := t)).mp (by simpa using hN)
    exact represents_sq_add_sq_of_apply_sub_apply_eq hρ (u := u) (v := v) (m := 0)
      (by simpa [hs, ht] using h0) (by simpa [hs, ht] using hre) (by simpa [hs, ht] using him)
  · -- Multiply `u + i v` by `s - i t`, which turns `(s + i t) ^ 2` into `(s ^ 2 + t ^ 2) ^ 2`.
    refine represents_sq_add_sq_of_apply_sub_apply_eq hρ (u := s • u + t • v)
      (v := s • v + (-t) • u) (m := (s ^ 2 + t ^ 2) ^ 2) (.inr (.inr (pow_ne_zero 2 hN))) ?_ ?_
    · simp only [ρ.apply_smul_add_smul, polar_comm _ v u, smul_eq_mul]
      linear_combination (s ^ 2 - t ^ 2) * hre + 2 * s * t * him
    · simp only [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, polar_self,
        polar_comm _ v u, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination -2 * s * t * hre + (s ^ 2 - t ^ 2) * him

/-- **Sums of two squares and round forms**: let `2` be invertible in `K`, and let
`ρ = ⟨w 0, …, w (n - 1)⟩` be a diagonal form over `K` with unit weights, every represented unit of
which is a similarity factor. Let `i` be the formal generator of the quadratic algebra
`K[T]/(T² + 1)`, and suppose that for all `r` and `s` in `K` the diagonal form `⟨r + i s⟩ ⊥ ρ` in
`n + 1` variables over this algebra has a zero `z = u + i v` other than the origin, that is, the
coefficients of `1` and of `i` in its value at `u + i v` both vanish. Then `ρ` represents
`x ^ 2 + y ^ 2` for all `x` and `y` in `K`. -/
theorem represents_presentedForm_sq_add_sq_of_forall [Invertible (2 : K)] {n : ℕ} {w : Fin n → Kˣ}
    (hw : ∀ c : Kˣ, (presentedForm ⟨n, w⟩).Represents (c : K) →
      ((c : K) • presentedForm ⟨n, w⟩).Equivalent (presentedForm ⟨n, w⟩))
    (hz : ∀ r s : K, ∃ u v : Fin (n + 1) → K, (u ≠ 0 ∨ v ≠ 0) ∧
      ∑ j, ((Fin.cons r (fun j ↦ (w j : K)) : Fin (n + 1) → K) j * (u j ^ 2 - v j ^ 2) -
        2 * (Fin.cons s 0 : Fin (n + 1) → K) j * u j * v j) = 0 ∧
      ∑ j, ((Fin.cons s 0 : Fin (n + 1) → K) j * (u j ^ 2 - v j ^ 2) +
        2 * (Fin.cons r (fun j ↦ (w j : K)) : Fin (n + 1) → K) j * u j * v j) = 0) (x y : K) :
    (presentedForm ⟨n, w⟩).Represents (x ^ 2 + y ^ 2) := by
  by_cases hi : IsSquare (-1 : K)
  · -- The form `⟨-(x ^ 2 + y ^ 2)⟩ ⊥ ρ` is isotropic.
    by_cases hc : x ^ 2 + y ^ 2 = 0
    · rw [hc]
      exact represents_zero _
    let w' : Fin (n + 1) → Kˣ := Fin.cons (-Units.mk0 _ hc) w
    obtain ⟨u, v, h0, hre, him⟩ := hz (-(x ^ 2 + y ^ 2)) 0
    have h := (not_anisotropic_presentedForm_succ_iff w').mp
      ((presentedForm ⟨n + 1, w'⟩).not_anisotropic_of_isSquare_neg_one
        ((isUnit_of_invertible (2 : K)).isSMulRegular _) hi h0
        (by
          rw [← sub_eq_zero, presentedForm_apply_sub_apply]
          simpa [Fin.sum_univ_succ, w'] using hre)
        (by
          rw [polar_presentedForm]
          simpa [Fin.sum_univ_succ, w'] using him))
    have hw' : (fun j : Fin n ↦ w' j.succ) = w := funext fun j ↦ by simp [w']
    rw [hw', mem_unitValueSet] at h
    simpa [w'] using h
  · -- The form `⟨-(x + i y)⟩ ⊥ ρ` has a zero over `K(i)`.
    obtain ⟨u, v, h0, hre, him⟩ := hz (-x) (-y)
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero, zero_mul,
      sub_zero, zero_add] at hre him
    rw [← presentedForm_apply_sub_apply ⟨n, w⟩ (fun j ↦ u j.succ)] at hre
    rw [← polar_presentedForm ⟨n, w⟩ (fun j ↦ u j.succ)] at him
    refine represents_sq_add_sq_of_not_isSquare_neg_one hw hi (s := u 0) (t := v 0)
      (u := fun j ↦ u j.succ) (v := fun j ↦ v j.succ) ?_
      (by linear_combination hre) (by linear_combination him)
    rw [(nondegenerate_presentedForm ⟨n, w⟩).radical_eq_bot, Submodule.mem_bot, Submodule.mem_bot]
    contrapose! h0
    exact ⟨funext (Fin.cases h0.2.2.1 (congrFun h0.1)),
      funext (Fin.cases h0.2.2.2 (congrFun h0.2.1))⟩

end Field

end TauCeti
