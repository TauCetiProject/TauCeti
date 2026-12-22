/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.CentralSimple.Degree` is imported publicly: `TauCeti.Algebra.deg` occurs in the
-- degree bound below, and `TauCeti.Algebra.deg_sq` is what turns that bound into a dimension
-- count. It re-exports `Mathlib.Algebra.Central.Basic`, hence `Algebra.IsCentral`.
public import TauCeti.Algebra.CentralSimple.Degree
-- `Mathlib.Algebra.Quaternion` is imported publicly because `ℍ[R]` occurs in the statement of the
-- classification.
public import Mathlib.Algebra.Quaternion
-- `Mathlib.Algebra.QuadraticAlgebra.Defs` is imported publicly because the complexification
-- `QuadraticAlgebra R (-1) 0` occurs in the statement of the general classification.
public import Mathlib.Algebra.QuadraticAlgebra.Defs
-- `Mathlib.FieldTheory.IsRealClosed.Basic` is imported publicly because `IsRealClosed` is the
-- hypothesis on the base field of every statement below.
public import Mathlib.FieldTheory.IsRealClosed.Basic
-- Non-public: the maximal subfield supplying the degree bound
-- (`TauCeti.Algebra.exists_subalgebra_isField_isSeparable_finrank_eq_deg`), the quaternion
-- centrality and simplicity, the basis that builds the isomorphism
-- (`QuaternionAlgebra.Basis`), and the classification of the algebraic extensions of a real
-- closed field are all used only inside proofs.
import TauCeti.Algebra.CentralSimple.MaximalSubfield.Separable
-- Proof-only: an integral domain algebra over an algebraically closed field is that field
-- (`TauCeti.nonempty_algEquiv_self_of_isIntegral`), used in the case where the centre is `R[i]`.
import TauCeti.RingTheory.Semisimple.Schur
-- Proof-only: the field structure on the centre of a division algebra
-- (`Subalgebra.instFieldCenter`), which identifies the centre with `R` or `R[i]`.
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.Algebra.Central.Quaternion
import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import Mathlib.Algebra.QuaternionBasis
import Mathlib.FieldTheory.Minpoly.Field
-- Proof-only: `ℝ` and its quaternions, for the worked examples.
import Mathlib.Basic.Real.Basic

/-!
# Frobenius' theorem over a real closed field

Let `R` be a real closed field, for instance `ℝ`. A finite-dimensional division algebra over `R`
whose centre is `R` is `R`-isomorphic either to `R` itself or to the Hamilton quaternions
`ℍ[R] = (-1, -1)_R`. This is the classification the Brauer group of a real closed field needs: it
says that the two Brauer classes already known -- the identity and the class of `ℍ[R]` -- are all
there are.

Without the centrality hypothesis the list grows by exactly one entry, the complexification
`R[i] = QuadraticAlgebra R (-1) 0` (which is `ℂ` when `R = ℝ`): every finite-dimensional division
algebra over `R` is `R`, `R[i]` or `ℍ[R]`. This general form is what the classification of
finite-dimensional real algebras with a positive involution uses, where the simple factors have
centre `ℝ` or `ℂ`. The centre of such an algebra is a finite extension of `R`, so `R` or `R[i]`
(`TauCeti.RealClosure.nonempty_algEquiv_or`). In the first case the central theorem applies. In
the second the algebra is a finite-dimensional division algebra over the algebraically closed field
`R[i]`, hence `R[i]` itself.

The proof of the central theorem runs in three steps, and only the first uses anything about
central simple algebras.

*The degree is at most two.* A central division algebra has a subfield of degree `deg R D`
(`TauCeti.Algebra.exists_subalgebra_isField_isSeparable_finrank_eq_deg`), and a finite extension
of `R` is `R` or `R[i]`, so that degree is `1` or `2` and `finrank R D` is `1` or `4`.

*Every element satisfies a quadratic over `R`.* The minimal polynomial of `y : D` is irreducible,
`D` being a domain, and irreducible polynomials over `R` have degree at most two
(`Polynomial.natDegree_le_two_of_irreducible`); reducing `X ^ 2` modulo it writes `y * y` as an
`R`-combination of `1` and `y` (`TauCeti.exists_mul_self_eq_algebraMap_add_smul`). Completing the
square and rescaling turn any `y` outside `R` into an `i` with `i * i = -1`
(`TauCeti.exists_mul_self_eq_neg_one`): a scalar `r` that is not a square in `R` has `-r` a square.

*A second imaginary unit anticommutes with the first.* Some `x` does not commute with `i`: if every
element did, every `y` outside the plane `span {1, i}` would recentre and rescale to a square root
of `-1` commuting with `i`, hence equal to `±i`, which puts `y` in the plane, and the plane is too
small for a four-dimensional algebra. Then `j = x + i * x * i` satisfies
`i * j = i * x - x * i = -(j * i)`, so it is nonzero and anticommutes with `i`. Anticommutation
forces `j * j` to be a scalar, necessarily a non-square because a square one would factor in
the domain `D` and put `j` in `R`; rescaling `j` makes `j * j = -1`. The pair `(i, j)` is a
`QuaternionAlgebra.Basis`, so `ℍ[R]` maps to `D`, and the map is injective because `ℍ[R]` is a
simple ring and surjective because both sides have dimension `4`.

Beyond the degree bound no maximal subfield, centralizer theorem or Skolem-Noether argument is
needed; the rest is the elementary Frobenius argument.

## Main results

* `TauCeti.exists_mul_self_eq_algebraMap_add_smul`: every element of a finite-dimensional algebra
  over a real closed field that is a domain satisfies a monic quadratic over the base.
* `TauCeti.exists_mul_self_eq_neg_one`: such an algebra other than the base contains a square root
  of `-1`.
* `TauCeti.exists_mul_self_eq_neg_one_and_mul_eq_neg_mul`: a square root of `-1` that is not
  central has an anticommuting partner, again a square root of `-1`.
* `TauCeti.Algebra.deg_le_two`: **a central division algebra over a real closed field has degree
  at most `2`.**
* `TauCeti.nonempty_algEquiv_quaternion_of_finrank_eq_four`: a four-dimensional algebra over a
  real closed field `R` that is a domain is `ℍ[R]`.
* `TauCeti.nonempty_algEquiv_self_or_quaternion`: **Frobenius' theorem**, a central division
  algebra over a real closed field `R` is `R` or `ℍ[R]`.
* `TauCeti.nonempty_algEquiv_self_or_quadraticAlgebra_or_quaternion`: **Frobenius' theorem**
  without the centrality hypothesis, a division algebra over `R` is `R`, `R[i]` or `ℍ[R]`.

## Implementation notes

Mathlib's `NormedAlgebra.Real.exists_isMonicOfDegree_two_and_aeval_eq_zero` is the same quadratic
relation over `ℝ`, but it is stated for an element of a normed `ℝ`-algebra whose norm is
multiplicative. That hypothesis is not available here, `D` carrying no norm; the relation is
therefore reproved from the minimal polynomial.

The three quadratic lemmas are stated for a domain rather than a division ring: no inverse in `D`
is ever taken, only inverses of scalars, so `[Ring D] [IsDomain D]` is what the arguments use. The
division algebras of Frobenius' theorem supply those instances.

## References

See R. S. Pierce, *Associative Algebras*, GTM 88, Chapter 13, and P. Gille, T. Szamuely, *Central
Simple Algebras and Galois Cohomology*, CUP (2006), §1.1. For real closed fields, see J. Bochnak,
M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), §1.3.
-/

public section

namespace TauCeti

open Module

-- `_root_.` is needed because `TauCeti.Quaternion` is also a namespace, so a bare
-- `open scoped Quaternion` would open that one and leave the `ℍ[·]` notation out of scope.
open scoped _root_.Quaternion

variable {R : Type*} [Field R] [IsRealClosed R]

/-! ### Quadratics over a real closed field -/

section Quadratic

variable {D : Type*} [Ring D] [IsDomain D] [Algebra R D] [FiniteDimensional R D]

variable (R) in
/-- **Every element of a finite-dimensional algebra over a real closed field that is a domain
satisfies a monic quadratic over the base**: `y * y = a + b * y` for `a` and `b` in `R`.

The minimal polynomial `p` of `y` is irreducible because `D` is a domain, so it has degree at most
two (`Polynomial.natDegree_le_two_of_irreducible`). The remainder of `X ^ 2` modulo `p` then has
degree at most one, and it takes the value `y * y` at `y` because `p` vanishes there. -/
theorem exists_mul_self_eq_algebraMap_add_smul (y : D) :
    ∃ a b : R, y * y = algebraMap R D a + b • y := by
  have hint : IsIntegral R y := .of_finite R y
  have hmonic : (minpoly R y).Monic := minpoly.monic hint
  have hdeg : (minpoly R y).natDegree ≤ 2 :=
    Polynomial.natDegree_le_two_of_irreducible _ (minpoly.irreducible hint)
  -- The remainder of `X ^ 2` modulo the minimal polynomial is a polynomial of degree at most one.
  set q := (Polynomial.X ^ 2 : Polynomial R) %ₘ minpoly R y
  have hq : q.natDegree ≤ 1 := by
    have : q.natDegree < (minpoly R y).natDegree :=
      Polynomial.natDegree_modByMonic_lt _ hmonic (minpoly.ne_one R y)
    omega
  have hval : Polynomial.aeval y q = y * y := by
    rw [Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval R y), map_pow,
      Polynomial.aeval_X, sq]
  refine ⟨q.coeff 0, q.coeff 1, ?_⟩
  rw [← hval, Polynomial.eq_X_add_C_of_natDegree_le_one hq]
  simp [Algebra.smul_def, add_comm]

omit [FiniteDimensional R D] in
/-- **A non-scalar element whose square is a scalar rescales to a square root of `-1`**: if
`u * u = algebraMap R D r` and `u` is not itself a scalar, then `c • u` squares to `-1` for some
`c` in `R`.

The scalar `r` is not a square, since `r = s * s` would make `u` and the scalar `s` two commuting
elements with the same square, which in a domain forces `u = ±s`
(`Commute.mul_self_eq_mul_self_iff`) and so puts `u` in `R`. As `R` is real closed, `-r` is then a
square `s * s` with `s ≠ 0`, and `c = s⁻¹` normalises the square.

This is the private engine shared by the two square roots of `-1` built below,
`TauCeti.exists_mul_self_eq_neg_one` and
`TauCeti.exists_mul_self_eq_neg_one_and_mul_eq_neg_mul`. -/
private theorem exists_smul_mul_self_eq_neg_one {u : D} {r : R}
    (hu : u * u = algebraMap R D r) (hbot : u ∉ (⊥ : Subalgebra R D)) :
    ∃ c : R, (c • u) * (c • u) = -1 := by
  -- A square would factor and force `u` into `R`.
  have hr : ¬IsSquare r := by
    rintro ⟨s, rfl⟩
    -- `u` and the scalar `s` commute and have the same square, so `u = ±s`.
    have hcomm : Commute u (algebraMap R D s) := (Algebra.commutes _ _).symm
    have hsquares : u * u = algebraMap R D s * algebraMap R D s := by rw [hu, map_mul]
    rcases hcomm.mul_self_eq_mul_self_iff.1 hsquares with h0 | h0
    · exact hbot (h0 ▸ Subalgebra.algebraMap_mem _ _)
    · exact hbot (h0 ▸ neg_mem (Subalgebra.algebraMap_mem _ _))
  -- So `-r` is a nonzero square, and its square root normalises the square of `u`.
  obtain ⟨s, hs⟩ := IsRealClosed.isSquare_neg_of_not_isSquare hr
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hr ⟨0, by simpa using hs⟩
  have hscal : s⁻¹ * s⁻¹ * r = -1 := by
    rw [show r = -(s * s) by rw [← hs, neg_neg]]
    field_simp
  exact ⟨s⁻¹, by
    rw [smul_mul_smul_comm, hu, Algebra.smul_def, ← map_mul, hscal, map_neg, map_one]⟩

/-- **Every non-scalar element can be recentred and rescaled to a square root of `-1`.** -/
private theorem exists_smul_sub_mul_self_eq_neg_one {y : D} (hy : y ∉ (⊥ : Subalgebra R D)) :
    ∃ b c : R, (c • (y - algebraMap R D (b / 2))) * (c • (y - algebraMap R D (b / 2))) = -1 := by
  obtain ⟨a, b, hab⟩ := exists_mul_self_eq_algebraMap_add_smul R y
  obtain ⟨u, hudef⟩ : ∃ u : D, u = y - algebraMap R D (b / 2) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : R, r = a + b / 2 * (b / 2) := ⟨_, rfl⟩
  have hcy : algebraMap R D (b / 2) * y = (b / 2) • y := (Algebra.smul_def _ _).symm
  have hyc : y * algebraMap R D (b / 2) = (b / 2) • y := by rw [← Algebra.commutes, hcy]
  have hu : u * u = algebraMap R D r :=
    calc u * u
        = y * y - y * algebraMap R D (b / 2) - algebraMap R D (b / 2) * y
            + algebraMap R D (b / 2) * algebraMap R D (b / 2) := by
          rw [hudef]; noncomm_ring
      _ = algebraMap R D a + b • y - (b / 2) • y - (b / 2) • y
            + algebraMap R D (b / 2 * (b / 2)) := by rw [hab, hyc, hcy, map_mul]
      _ = algebraMap R D r := by rw [hrdef, map_add]; module
  -- `u` is not a scalar either, since `y = u + b / 2` is not.
  have hune : u ∉ (⊥ : Subalgebra R D) := fun hmem ↦ by
    have hyu : y = u + algebraMap R D (b / 2) := by rw [hudef]; abel
    exact hy (hyu ▸ add_mem hmem (Subalgebra.algebraMap_mem _ _))
  obtain ⟨c, hc⟩ := exists_smul_mul_self_eq_neg_one hu hune
  exact ⟨b, c, hudef ▸ hc⟩

/-- **A finite-dimensional algebra over a real closed field `R` that is a domain and is not `R`
contains a square root of `-1`.** -/
theorem exists_mul_self_eq_neg_one (h : finrank R D ≠ 1) : ∃ i : D, i * i = -1 := by
  -- Some `y` is not a scalar.
  obtain ⟨y, hy⟩ : ∃ y : D, y ∉ (⊥ : Subalgebra R D) := by
    by_contra hc
    refine h (Subalgebra.bot_eq_top_iff_finrank_eq_one.1 (top_le_iff.1 fun x _ ↦ ?_))
    by_contra hx
    exact hc ⟨x, hx⟩
  obtain ⟨b, c, hc⟩ := exists_smul_sub_mul_self_eq_neg_one hy
  exact ⟨_, hc⟩

/-- **A square root of `-1` in a domain of dimension more than `2` over a real closed field is not
central.** -/
private theorem exists_mul_ne_mul_of_two_lt_finrank {i : D} (hi : i * i = -1)
    (h : 2 < finrank R D) : ∃ x : D, x * i ≠ i * x := by
  by_contra hc
  push Not at hc
  -- Otherwise `i` is central, and then every element lies in the plane `span {1, i}`: a recentred
  -- and rescaled non-scalar element is a square root of `-1` commuting with `i`, so it is `±i`.
  obtain ⟨y, hy⟩ : ∃ y : D, y ∉ Submodule.span R (Set.range ![(1 : D), i]) := by
    by_contra hy
    push Not at hy
    have hle := finrank_range_le_card (R := R) ![(1 : D), i]
    have htop : Submodule.span R (Set.range ![(1 : D), i]) = ⊤ := eq_top_iff.2 fun y _ ↦ hy y
    rw [Set.finrank, htop, finrank_top] at hle
    simp at hle
    omega
  have hybot : y ∉ (⊥ : Subalgebra R D) := fun hmem ↦ by
    obtain ⟨t, rfl⟩ := Algebra.mem_bot.1 hmem
    exact hy (by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  obtain ⟨b, c, hjsq⟩ := exists_smul_sub_mul_self_eq_neg_one hybot
  obtain ⟨j, hjdef⟩ : ∃ j : D, j = c • (y - algebraMap R D (b / 2)) := ⟨_, rfl⟩
  rw [← hjdef] at hjsq
  have hij : j = i ∨ j = -i :=
    ((commute_iff_eq j i).2 (hc j)).mul_self_eq_mul_self_iff.mp (hjsq.trans hi.symm)
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [hjdef] at hjsq
  have hyj : y = (b / 2) • (1 : D) + c⁻¹ • j := by
    rw [hjdef, smul_smul, inv_mul_cancel₀ hc0, one_smul, ← Algebra.algebraMap_eq_smul_one]
    abel
  refine hy ?_
  rw [hyj]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ ?_)
  rcases hij with h | h
  · rw [h]
    exact Submodule.subset_span ⟨1, rfl⟩
  · rw [h]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)

variable (R) in
include R in
/-- **A square root of `-1` that does not commute with everything has an anticommuting partner**:
if `i * i = -1` and some `x` fails to commute with `i`, then there is a `j` with `j * j = -1` and
`i * j = -(j * i)`.

The partner is built from `x` as follows. The element `j₀ = x + i * x * i` satisfies
`i * j₀ = i * x - x * i = -(j₀ * i)`, so it is nonzero and anticommutes with `i`. Its square
commutes with `i`, so in the quadratic `j₀ * j₀ = a + b * j₀` the linear coefficient `b` must
vanish, `i * j₀` being nonzero. So `j₀ * j₀` is a scalar while `j₀` itself is not, `j₀` being a
scalar only if it commuted with `i`; `exists_smul_mul_self_eq_neg_one` then rescales `j₀` to a
square root of `-1`, and rescaling keeps the anticommutation. -/
theorem exists_mul_self_eq_neg_one_and_mul_eq_neg_mul {i x : D} (hi : i * i = -1)
    (hx : x * i ≠ i * x) : ∃ j : D, j * j = -1 ∧ i * j = -(j * i) := by
  -- Two elements below come out equal to their own negatives; `CharZero.eq_neg_self_iff` then makes
  -- them zero, `D` being of characteristic zero as a faithful algebra over the semireal field `R`.
  have : CharZero D := Algebra.charZero_of_charZero R D
  obtain ⟨j, hjdef⟩ : ∃ j : D, j = x + i * x * i := ⟨_, rfl⟩
  have hij : i * j = i * x - x * i := by
    have hstep : i * (i * x * i) = -(x * i) := by
      rw [← mul_assoc, ← mul_assoc, hi, neg_one_mul, neg_mul]
    rw [hjdef, mul_add, hstep, ← sub_eq_add_neg]
  have hji : j * i = x * i - i * x := by
    have hstep : i * x * i * i = -(i * x) := by rw [mul_assoc, hi, mul_neg_one]
    rw [hjdef, add_mul, hstep, ← sub_eq_add_neg]
  have hanti : i * j = -(j * i) := by rw [hij, hji]; abel
  have hjii : j * i = -(i * j) := by rw [hij, hji]; abel
  have hijne : i * j ≠ 0 := by rw [hij]; exact sub_ne_zero.2 (Ne.symm hx)
  -- `j * j` commutes with `i`: moving `i` past `j` twice restores the sign.
  have hcomm : i * (j * j) = j * j * i :=
    calc i * (j * j) = i * j * j := (mul_assoc _ _ _).symm
      _ = -(j * i) * j := by rw [hanti]
      _ = -(j * (i * j)) := by rw [neg_mul, mul_assoc]
      _ = -(j * -(j * i)) := by rw [hanti]
      _ = j * j * i := by rw [mul_neg, neg_neg, ← mul_assoc]
  obtain ⟨a, b, hab⟩ := exists_mul_self_eq_algebraMap_add_smul R j
  -- Multiplying the quadratic by `i` on either side flips the sign of its linear term, so that
  -- term is its own negative and hence zero; `i * j ≠ 0` then forces `b = 0`.
  have hb : b = 0 := by
    have h1 : i * (j * j) = algebraMap R D a * i + b • (i * j) := by
      rw [hab, mul_add, mul_smul_comm, ← Algebra.commutes]
    have h2 : j * j * i = algebraMap R D a * i - b • (i * j) := by
      rw [hab, add_mul, smul_mul_assoc, hjii, smul_neg, ← sub_eq_add_neg]
    rw [h1, h2, sub_eq_add_neg] at hcomm
    have hz : b • (i * j) = -(b • (i * j)) := add_left_cancel hcomm
    exact (smul_eq_zero.1 (CharZero.eq_neg_self_iff.1 hz)).resolve_right hijne
  rw [hb, zero_smul, add_zero] at hab
  -- A scalar would commute with `i`, so `j` is not one: `i * j` would be its own negative.
  have hjnotbot : j ∉ (⊥ : Subalgebra R D) := by
    intro hmem
    obtain ⟨t, ht⟩ := Algebra.mem_bot.1 hmem
    have hcomm' : i * j = j * i := by rw [← ht]; exact (Algebra.commutes t i).symm
    exact hijne (CharZero.eq_neg_self_iff.1 (hanti.trans (by rw [hcomm'])))
  -- Rescale so that the square becomes `-1`; rescaling preserves anticommutation with `i`.
  obtain ⟨c, hc⟩ := exists_smul_mul_self_eq_neg_one hab hjnotbot
  exact ⟨c • j, hc, by rw [mul_smul_comm, smul_mul_assoc, hanti, smul_neg]⟩

end Quadratic

/-! ### The degree of a central division algebra over a real closed field -/

namespace Algebra

variable (R) in
/-- **A central division algebra over a real closed field has degree at most `2`.** When `D` is
finite dimensional its degree is `1` or `2`, a maximal subfield being `R` or `R[i]`; otherwise
`finrank R D = 0`, so the degree is `0`. -/
theorem deg_le_two (D : Type*) [DivisionRing D] [Algebra R D] [Algebra.IsCentral R D] :
    deg R D ≤ 2 := by
  by_cases hD : FiniteDimensional R D
  swap
  · rw [deg_eq_of_finrank_eq_sq (n := 0) (by simp [Module.finrank_of_not_finite hD])]
    norm_num
  obtain ⟨L, hL, _, hdeg⟩ := exists_subalgebra_isField_isSeparable_finrank_eq_deg R D
  let _ : Field L := hL.toField
  have _ : Algebra.IsAlgebraic R L := Algebra.IsAlgebraic.of_finite R L
  rw [← hdeg]
  rcases RealClosure.nonempty_algEquiv_or (R := R) L with hL' | hL'
  · rw [hL'.some.toLinearEquiv.finrank_eq, finrank_self]
    norm_num
  · rw [hL'.some.toLinearEquiv.finrank_eq, QuadraticAlgebra.finrank_eq_two]

end Algebra

/-! ### Worked example: a maximal subfield of the real quaternions -/

section Examples

/-- **The real quaternions have a subfield of degree `2`.** The general theorem produces one
without exhibiting a copy of `ℂ` by hand. Which subfield it is takes the classification of the
finite extensions of `ℝ` to say: every degree-`2` extension of `ℝ` is
`ℝ`-isomorphic to `ℂ`. The example in `TauCeti/Algebra/CentralSimple/Subfield.lean` exhibits a
copy of `ℂ` inside `ℍ[ℝ]` by hand instead. -/
example : ∃ L : Subalgebra ℝ ℍ[ℝ], IsField ↥L ∧ Module.finrank ℝ ↥L = 2 := by
  have hdeg : Algebra.deg ℝ ℍ[ℝ] = 2 :=
    Algebra.deg_eq_of_finrank_eq_sq (by rw [Quaternion.finrank_eq_four]; norm_num)
  obtain ⟨L, hfield, _, hdim⟩ :=
    Algebra.exists_subalgebra_isField_isSeparable_finrank_eq_deg ℝ ℍ[ℝ]
  exact ⟨L, hfield, hdim.trans hdeg⟩

/-- **A subalgebra of `ℍ[ℝ]` of degree `2` is not the base field**, so when `deg K D > 1` the
subfield produced above genuinely enlarges the centre; the existence theorem is not answered by
`K` itself. -/
example (L : Subalgebra ℝ ℍ[ℝ]) (h : Module.finrank ℝ ↥L = 2) : L ≠ ⊥ := by
  rintro rfl
  rw [Subalgebra.finrank_bot] at h
  omega

end Examples

/-! ### Frobenius' theorem -/

/-- A four-dimensional algebra without zero divisors over a real closed field `R` is
`R`-isomorphic to the Hamilton quaternions `ℍ[R]`. Such an algebra is automatically a division
algebra, being a domain of finite dimension over a field.

This is the substantive half of Frobenius' theorem, and the form to reach for once the dimension is
known: `TauCeti.nonempty_algEquiv_self_or_quaternion` re-derives the degree bound and hands back a
disjunction that still has to be eliminated. The absence of zero divisors is what rules out the
split central simple algebra `Matrix (Fin 2) (Fin 2) R`. -/
theorem nonempty_algEquiv_quaternion_of_finrank_eq_four (D : Type*) [Ring D] [IsDomain D]
    [Algebra R D] (h4 : finrank R D = 4) :
    Nonempty (D ≃ₐ[R] ℍ[R]) := by
  have : FiniteDimensional R D := .of_finrank_pos (by omega)
  obtain ⟨i, hi⟩ := exists_mul_self_eq_neg_one (R := R) (D := D) (by omega)
  obtain ⟨x, hx⟩ := exists_mul_ne_mul_of_two_lt_finrank (R := R) hi (by omega)
  -- The anticommuting partner, and the quaternion basis the pair forms.
  obtain ⟨j, hj, hanti⟩ := exists_mul_self_eq_neg_one_and_mul_eq_neg_mul R hi hx
  have hanti' : j * i = -(i * j) := by rw [hanti]; abel
  let q : QuaternionAlgebra.Basis D (-1 : R) 0 (-1) :=
    { i := i, j := j, k := i * j
      i_mul_i := by rw [hi]; simp
      j_mul_j := by rw [hj]; simp
      i_mul_j := rfl
      j_mul_i := by rw [hanti']; simp }
  -- `ℍ[R]` is a simple ring, its `j`-square `-1` and discriminant `-4` being nonzero, so its maps
  -- to `D` are injective.
  have : Invertible (2 : R) := invertibleOfNonzero two_ne_zero
  have : IsSimpleRing ℍ[R] := QuaternionAlgebra.isSimpleRing_of_j_sq_mul_discr_ne_zero (by
    rw [QuadraticAlgebra.discr_def]
    norm_num)
  have f : ℍ[R] →ₐ[R] D := q.liftHom
  have hinj : Function.Injective f := f.toRingHom.injective
  have hfr : finrank R ℍ[R] = finrank R D := by
    rw [_root_.Quaternion.finrank_eq_four, h4]
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) hfr).1 hinj
  exact ⟨(AlgEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

variable (R) in
/-- **Frobenius' theorem.** A finite-dimensional division algebra with centre `R` over a real
closed field `R` is `R`-isomorphic either to `R` or to the Hamilton quaternions `ℍ[R]`.

This is the classification to use when nothing is known about `D` beyond the hypotheses. If
`finrank R D = 4` is already in hand, `TauCeti.nonempty_algEquiv_quaternion_of_finrank_eq_four`
gives the quaternion isomorphism directly, with no disjunction to discharge. -/
theorem nonempty_algEquiv_self_or_quaternion (D : Type*) [DivisionRing D] [Algebra R D]
    [Algebra.IsCentral R D] [FiniteDimensional R D] :
    Nonempty (D ≃ₐ[R] R) ∨ Nonempty (D ≃ₐ[R] ℍ[R]) := by
  have hsq : Algebra.deg R D ^ 2 = finrank R D := Algebra.deg_sq R D
  have hcases : Algebra.deg R D = 1 ∨ Algebra.deg R D = 2 := by
    have h1 := Algebra.deg_pos R D
    have h2 := Algebra.deg_le_two R D
    omega
  rcases hcases with hd | hd
  · -- `finrank R D = 1`: the base field is everything.
    left
    rw [hd] at hsq
    have h1 : finrank R D = 1 := by omega
    have hbot : (⊥ : Subalgebra R D) = ⊤ := Subalgebra.bot_eq_top_iff_finrank_eq_one.2 h1
    exact ⟨Subalgebra.topEquiv.symm.trans
      ((Subalgebra.equivOfEq _ _ hbot.symm).trans (Algebra.botEquiv R D))⟩
  · -- `finrank R D = 4`: the quaternions.
    right
    rw [hd] at hsq
    exact nonempty_algEquiv_quaternion_of_finrank_eq_four D (by omega)

/-! ### The general classification -/

open scoped RealClosure in
variable (R) in
/-- **Frobenius' theorem**, general form: every finite-dimensional associative division algebra
over a real closed field `R` is `R`-isomorphic to `R`, to its complexification
`R[i] = QuadraticAlgebra R (-1) 0` or to the Hamilton quaternions `ℍ[R]`. Over `ℝ`, the
complexification is `ℂ` by `QuadraticAlgebra.equivComplex`.

No centrality is assumed; when the centre is known to be `R`,
`TauCeti.nonempty_algEquiv_self_or_quaternion` rules out `R[i]`. -/
theorem nonempty_algEquiv_self_or_quadraticAlgebra_or_quaternion (D : Type*) [DivisionRing D]
    [Algebra R D] [FiniteDimensional R D] :
    Nonempty (D ≃ₐ[R] R) ∨ Nonempty (D ≃ₐ[R] QuadraticAlgebra R (-1) 0) ∨
      Nonempty (D ≃ₐ[R] ℍ[R]) := by
  rcases RealClosure.nonempty_algEquiv_or (R := R) (Subalgebra.center R D) with he | he
  · -- The centre is `R`: every central element `x` is the scalar `e x`.
    obtain ⟨e⟩ := he
    have : Algebra.IsCentral R D := ⟨fun x hx => Algebra.mem_bot.2 ⟨e ⟨x, hx⟩, by
      simpa using congrArg Subtype.val (e.symm.commutes (e ⟨x, hx⟩)).symm⟩⟩
    rcases nonempty_algEquiv_self_or_quaternion R D with h | h
    exacts [Or.inl h, Or.inr (Or.inr h)]
  · -- The centre is `R[i]`: make `D` an `R[i]`-algebra whose structure map is, by construction,
    -- the inclusion `f : R[i] ≅ Z → D`. Then `D` is integral over `R[i]`, which is algebraically
    -- closed, so `D` is `R[i]`.
    obtain ⟨e⟩ := he
    refine Or.inr (Or.inl ?_)
    let f : QuadraticAlgebra R (-1) 0 →ₐ[R] D := (Subalgebra.center R D).val.comp e.symm.toAlgHom
    let _ : Algebra (QuadraticAlgebra R (-1) 0) D := f.toRingHom.toAlgebra' fun c x =>
      (Subalgebra.mem_center_iff.1 (e.symm c).property x).symm
    have : IsScalarTower R (QuadraticAlgebra R (-1) 0) D :=
      .of_algebraMap_eq' f.comp_algebraMap.symm
    have : Algebra.IsIntegral (QuadraticAlgebra R (-1) 0) D :=
      ⟨fun x => (Algebra.IsIntegral.isIntegral (R := R) x).tower_top⟩
    obtain ⟨g⟩ := nonempty_algEquiv_self_of_isIntegral (k := QuadraticAlgebra R (-1) 0) (D := D)
    exact ⟨g.restrictScalars R⟩

end TauCeti
