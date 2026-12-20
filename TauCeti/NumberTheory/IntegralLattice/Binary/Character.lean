/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.SquareClass
public import TauCeti.NumberTheory.IntegralLattice.Binary.Genus
public import TauCeti.NumberTheory.IntegralLattice.Binary.Order
public import TauCeti.NumberTheory.IntegralLattice.LocalDensity.EulerProduct
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# The field discriminant and the quadratic character of a binary lattice

Let `L` be a nondegenerate integral lattice of rank two, with Gram matrix `B` in a basis, primitive
norm discriminant `Δ` and content `g`, so that `g² Δ = -4 det B`
(`TauCeti.IntegralLattice.binaryContent_sq_mul_binaryDiscriminant`). This file attaches to `L` the
discriminant `D` of the quadratic field `ℚ(√Δ) = ℚ(√(-det B))` and the quadratic Dirichlet
character `χ_L = (D / ·)`, the character whose `L`-function enters the mass of a binary genus.

The integer `D` is defined for every binary lattice as the discriminant `Rat.squareClassDiscr Δ`
of the square class of `Δ`, which is also the square class of `-det B`. So `Δ = f² D` with
`f ≠ 0`, and `D = 1` exactly when `Δ` is a square, the split case, in which `χ_L` is the trivial
character of level one. When `Δ` is not a square, `D` is the discriminant of the number field
`ℚ(√Δ)` and `f` is the index of the order `ℤ[(Δ + √Δ)/2]` of `L` in its maximal order.

The character `χ_L` has level `|D|`, is primitive, quadratic, takes the value `sign Δ` at `-1`,
and is trivial exactly in the split case. At a prime `p ∤ 2 det B` its value is the Legendre
symbol `(-det B | p)`, the sign in the rank-two local density `α_p(L) = 2 (1 - (-det B | p) p⁻¹)`,
so the normalized local factor `(α_p(L) / 2)⁻¹` is the Euler factor `(1 - χ_L(p) p⁻¹)⁻¹` of
`L(s, χ_L)` at `s = 1`. The character is `χ_D`, not the Kronecker character of `Δ`: the two can
differ at the primes dividing `f`. For `B = diag(1, 3)`, for instance, `Δ = -12 = 2² · (-3)`,
`χ_L = χ_{-3}` takes the value `-1` at `2`, while the Kronecker character of `-12` vanishes there.

Both `D` and `χ_L` are genus invariants. Removing the Euler factors at a finite set of primes,
that is, passing to `DirichletCharacter.changeLevel`, multiplies `L(s, χ_L)` by the corresponding
factors (Mathlib's `DirichletCharacter.LFunction_changeLevel`), which are nonzero for `Re s ≠ 0`
(`DirichletCharacter.prod_one_sub_mul_prime_cpow_ne_zero`).

## Main definitions

* `TauCeti.IntegralLattice.binaryFieldDiscriminant`: the field discriminant `D` of a binary lattice.
* `TauCeti.IntegralLattice.binaryChar`: the quadratic character `χ_L` of level `|D|`, the character
  `Rat.squareClassCharacter` of the square class of `Δ` with values cast to any commutative ring.

## Main results

* `TauCeti.IntegralLattice.isFundamentalDiscr_binaryFieldDiscriminant`,
  `TauCeti.IntegralLattice.exists_binaryDiscriminant_eq_sq_mul_binaryFieldDiscriminant`: `D` is a
  fundamental discriminant and `Δ = f² D` with `f ≠ 0`.
* `TauCeti.IntegralLattice.binaryFieldDiscriminant_eq_one_iff`: `D = 1` exactly when `Δ` is a
  square.
* `TauCeti.IntegralLattice.discr_binaryQuadraticAlgebra`,
  `TauCeti.IntegralLattice.binaryNumberFieldOrder_index_sq_mul_binaryFieldDiscriminant`: for
  nonsquare `Δ`, `D` is the field discriminant of `ℚ(√Δ)` and `Δ` is the squared index of the
  lattice order times `D`.
* `TauCeti.IntegralLattice.SameGenus.binaryFieldDiscriminant_eq`,
  `TauCeti.IntegralLattice.SameGenus.binaryChar_intCast_eq`: `D` and `χ_L` are genus invariants.
* `TauCeti.IntegralLattice.binaryChar_ringHomComp`: `χ_L` with values in `R`, followed by a ring
  hom `R →+* S`, is `χ_L` with values in `S`.
* `TauCeti.IntegralLattice.binaryChar_eq_fundamentalDiscriminantCharCast`: for nondegenerate `L`,
  `χ_L` is the character `(D / ·)` of the fundamental discriminant `D`.
* `TauCeti.IntegralLattice.isPrimitive_binaryChar`, `TauCeti.IntegralLattice.binaryChar_eq_one_iff`:
  `χ_L` is primitive, and trivial exactly in the split case.
* `TauCeti.IntegralLattice.binaryChar_natCast_eq_legendreSym`: `χ_L(p) = (-det B | p)` for
  `p ∤ 2 det B`.
* `TauCeti.IntegralLattice.inv_half_localDensity_gramMatrix_eq_inv_one_sub_binaryChar`: the
  normalized local density factor at a good prime is `(1 - χ_L(p) p⁻¹)⁻¹`.

## References

* J. H. Conway and N. J. A. Sloane, *Low-dimensional lattices. IV. The mass formula*,
  Proc. Roy. Soc. London A 419 (1988), equation (2) and section 12.
* D. A. Cox, *Primes of the Form x² + ny²*, §7.
-/

public section

open Module
open NumberField.QuadraticField (isFundamentalDiscr_discr)

namespace TauCeti.IntegralLattice

open Multiquadratic

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)

/-! ### The field discriminant -/

/-- The **field discriminant** `D` of a binary lattice: the discriminant `Rat.squareClassDiscr`
of the square class of its primitive discriminant `Δ`. For nonsquare `Δ` it is the discriminant of
the quadratic field `ℚ(√Δ)` (`TauCeti.IntegralLattice.discr_binaryQuadraticAlgebra`), and for a
nonzero square `Δ` it is `1`. -/
noncomputable def binaryFieldDiscriminant (hV : finrank ℚ V = 2) : ℤ :=
  (L.binaryDiscriminant hV : ℚ).squareClassDiscr

/-- Unfolding the field discriminant of a binary lattice. -/
theorem binaryFieldDiscriminant_def (hV : finrank ℚ V = 2) :
    L.binaryFieldDiscriminant hV = (L.binaryDiscriminant hV : ℚ).squareClassDiscr :=
  (rfl)

/-- The field discriminant of a nondegenerate binary lattice is a fundamental discriminant. -/
theorem isFundamentalDiscr_binaryFieldDiscriminant (hV : finrank ℚ V = 2) [L.IsNondegenerate] :
    Int.IsFundamentalDiscr (L.binaryFieldDiscriminant hV) :=
  Rat.isFundamentalDiscr_squareClassDiscr (by exact_mod_cast L.binaryDiscriminant_ne_zero hV)

/-- **The primitive discriminant is a square times the field discriminant**: `Δ = f² D` for a
nonzero integer `f`. -/
theorem exists_binaryDiscriminant_eq_sq_mul_binaryFieldDiscriminant (hV : finrank ℚ V = 2) :
    ∃ f : ℤ, f ≠ 0 ∧ L.binaryDiscriminant hV = f ^ 2 * L.binaryFieldDiscriminant hV := by
  rw [binaryFieldDiscriminant_def]
  exact Int.exists_eq_sq_mul_squareClassDiscr (L.binaryDiscriminant_emod_four_eq_zero_or_one hV)

/-- The primitive discriminant `Δ` and `-det L` have the same square class: `-det L = (g/2)² Δ`
for the content `g`. -/
theorem squarefreePart_binaryDiscriminant (hV : finrank ℚ V = 2) :
    (L.binaryDiscriminant hV : ℚ).squarefreePart = (-L.determinant : ℚ).squarefreePart := by
  have h := L.binaryContent_sq_mul_binaryDiscriminant hV
  by_cases hΔ : L.binaryDiscriminant hV = 0
  · -- a degenerate lattice: both square classes are that of `0`
    have hd : L.determinant = 0 := by rw [hΔ] at h; linarith
    simp [hΔ, hd]
  replace h := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h
  have hg : (L.binaryContent hV : ℚ) ≠ 0 := by
    exact_mod_cast (L.binaryContent_pos hV (L.form_ne_zero_of_binaryDiscriminant_ne_zero hV
      hΔ)).ne'
  rw [show (-L.determinant : ℚ) = L.binaryDiscriminant hV * (L.binaryContent hV / 2 : ℚ) ^ 2 by
    linear_combination (-1 / 4 : ℚ) * h, Rat.squarefreePart_mul_sq _ (div_ne_zero hg two_ne_zero)]

/-- **The field discriminant is that of `ℚ(√(-det L))`**: the discriminant of the square class of
`-det L`. -/
theorem binaryFieldDiscriminant_eq_squareClassDiscr_neg_determinant (hV : finrank ℚ V = 2) :
    L.binaryFieldDiscriminant hV = (-L.determinant : ℚ).squareClassDiscr := by
  rw [binaryFieldDiscriminant_def, Rat.squareClassDiscr_def, Rat.squareClassDiscr_def,
    squarefreePart_binaryDiscriminant]

/-- **The split case.** The field discriminant is `1` exactly when the primitive discriminant is a
square. -/
@[simp]
theorem binaryFieldDiscriminant_eq_one_iff (hV : finrank ℚ V = 2) [L.IsNondegenerate] :
    L.binaryFieldDiscriminant hV = 1 ↔ IsSquare (L.binaryDiscriminant hV) := by
  rw [binaryFieldDiscriminant_def, Rat.squareClassDiscr_eq_one_iff, ← Rat.isSquare_intCast_iff]
  refine ⟨fun ⟨t, _, ht⟩ ↦ ⟨t, by rw [ht, sq]⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_, by rw [ht, sq]⟩⟩
  rintro rfl
  exact L.binaryDiscriminant_ne_zero hV (by exact_mod_cast ht.trans (mul_zero 0))

/-- The field discriminant has the sign of the primitive discriminant. -/
@[simp]
theorem sign_binaryFieldDiscriminant (hV : finrank ℚ V = 2) :
    (L.binaryFieldDiscriminant hV).sign = (L.binaryDiscriminant hV).sign := by
  obtain ⟨f, hf, h⟩ := L.exists_binaryDiscriminant_eq_sq_mul_binaryFieldDiscriminant hV
  rw [h, Int.sign_mul, Int.sign_eq_one_of_pos (even_two.pow_pos hf), one_mul]

/-- The field discriminant is negative exactly when the primitive discriminant is, as for definite
lattices (`TauCeti.IntegralLattice.binaryDiscriminant_neg_of_isPosDef`). -/
@[simp]
theorem binaryFieldDiscriminant_neg_iff (hV : finrank ℚ V = 2) :
    L.binaryFieldDiscriminant hV < 0 ↔ L.binaryDiscriminant hV < 0 := by
  rw [← Int.sign_eq_neg_one_iff_neg, sign_binaryFieldDiscriminant, Int.sign_eq_neg_one_iff_neg]

/-- **The field discriminant of `ℚ(√Δ)`.** For a nonsquare primitive discriminant `Δ`, the
discriminant of the quadratic field `ℚ(√Δ)` is the field discriminant of the lattice. -/
theorem discr_binaryQuadraticAlgebra (hV : finrank ℚ V = 2)
    [Fact (¬ IsSquare (L.binaryDiscriminant hV))] :
    NumberField.discr (QuadraticAlgebra ℚ (L.binaryDiscriminant hV : ℚ) 0) =
      L.binaryFieldDiscriminant hV := by
  have h := (L.binaryNumberFieldOrder hV).discr_eq_index_sq_mul
  rw [binaryNumberFieldOrder_discr] at h
  have hi : ((L.binaryNumberFieldOrder hV).index : ℤ) ≠ 0 := fun h0 ↦
    (Fact.out : ¬ IsSquare (L.binaryDiscriminant hV)) ⟨0, by rw [h, h0]; ring⟩
  rw [binaryFieldDiscriminant_def]
  conv_rhs => rw [h]
  push_cast
  rw [mul_comm, Rat.squareClassDiscr_mul_sq _ (by exact_mod_cast hi),
    Rat.squareClassDiscr_intCast_of_isFundamentalDiscr (@isFundamentalDiscr_discr
      (QuadraticAlgebra ℚ (L.binaryDiscriminant hV : ℚ) 0) _ _
      ⟨QuadraticAlgebra.finrank_eq_two _ _⟩)]

/-- **The conductor factorization `Δ = f² D`.** For a nonsquare primitive discriminant `Δ`, the
index `f` of the lattice order `ℤ[(Δ + √Δ)/2]` in the maximal order of `ℚ(√Δ)` satisfies
`f² D = Δ`. -/
theorem binaryNumberFieldOrder_index_sq_mul_binaryFieldDiscriminant (hV : finrank ℚ V = 2)
    [Fact (¬ IsSquare (L.binaryDiscriminant hV))] :
    ((L.binaryNumberFieldOrder hV).index : ℤ) ^ 2 * L.binaryFieldDiscriminant hV =
      L.binaryDiscriminant hV := by
  rw [← discr_binaryQuadraticAlgebra, ← (L.binaryNumberFieldOrder hV).discr_eq_index_sq_mul,
    binaryNumberFieldOrder_discr]

/-! ### The quadratic character -/

/-- The **quadratic character** `χ_L` of a binary lattice, with values in `R`: the character
`Rat.squareClassCharacter` of the square class of its primitive discriminant `Δ`, with its integer
values cast to `R`. Its level is `|D|` for the field discriminant
`D = Rat.squareClassDiscr Δ` (`TauCeti.IntegralLattice.binaryFieldDiscriminant_def`), and for a
nondegenerate lattice it is the character `(D / ·)`
(`TauCeti.IntegralLattice.binaryChar_eq_fundamentalDiscriminantCharCast`). -/
noncomputable def binaryChar (R : Type*) [CommRing R] (hV : finrank ℚ V = 2) :
    DirichletCharacter R (L.binaryDiscriminant hV : ℚ).squareClassDiscr.natAbs :=
  (L.binaryDiscriminant hV : ℚ).squareClassCharacter.ringHomComp (Int.castRingHom R)

/-- The level `|D|` of the character of a nondegenerate binary lattice is positive, as
`DirichletCharacter.LFunction` requires. -/
instance neZero_natAbs_squareClassDiscr_binaryDiscriminant (hV : finrank ℚ V = 2)
    [L.IsNondegenerate] : NeZero (L.binaryDiscriminant hV : ℚ).squareClassDiscr.natAbs :=
  ⟨Int.natAbs_ne_zero.mpr <| by
    simpa only [binaryFieldDiscriminant_def] using
      (L.isFundamentalDiscr_binaryFieldDiscriminant hV).ne_zero⟩

/-- Unfolding the character of a binary lattice. -/
theorem binaryChar_def (R : Type*) [CommRing R] (hV : finrank ℚ V = 2) :
    L.binaryChar R hV =
      (L.binaryDiscriminant hV : ℚ).squareClassCharacter.ringHomComp (Int.castRingHom R) :=
  (rfl)

/-- The character of a binary lattice at an integer `n` is the cast of the value at `n` of the
character of the square class of `Δ`. -/
theorem binaryChar_intCast (R : Type*) [CommRing R] (hV : finrank ℚ V = 2) (n : ℤ) :
    L.binaryChar R hV n = ((L.binaryDiscriminant hV : ℚ).squareClassCharacter n : R) :=
  MulChar.ringHomComp_apply _ _ _

/-- The character of a binary lattice with values in `R`, followed by a ring hom `R →+* S`, is the
character with values in `S`: both cast the same integer values. -/
@[simp]
theorem binaryChar_ringHomComp {R S : Type*} [CommRing R] [CommRing S] (hV : finrank ℚ V = 2)
    (f : R →+* S) : (L.binaryChar R hV).ringHomComp f = L.binaryChar S hV := by
  ext a
  simp only [binaryChar_def, MulChar.ringHomComp_apply, eq_intCast, map_intCast]

/-- For a nondegenerate lattice, the character is the realization in `R` of the character of the
fundamental discriminant `D`. -/
theorem binaryChar_eq_fundamentalDiscriminantCharCast (R : Type*) [CommRing R]
    (hV : finrank ℚ V = 2) [L.IsNondegenerate] :
    L.binaryChar R hV =
      fundamentalDiscriminantCharCast R (L.binaryDiscriminant hV : ℚ).squareClassDiscr
        (Rat.isFundamentalDiscr_squareClassDiscr
          (by exact_mod_cast L.binaryDiscriminant_ne_zero hV)) := by
  rw [binaryChar_def, Rat.squareClassCharacter_of_ne_zero
    (by exact_mod_cast L.binaryDiscriminant_ne_zero hV), ← fundamentalDiscriminantCharCast_int,
    fundamentalDiscriminantCharCast_ringHomComp]

/-- The character of a binary lattice is quadratic. -/
theorem binaryChar_isQuadratic (R : Type*) [CommRing R] (hV : finrank ℚ V = 2) :
    (L.binaryChar R hV).IsQuadratic := by
  rw [binaryChar_def]
  exact (Rat.isQuadratic_squareClassCharacter _).comp _

/-- The character of a binary lattice is primitive. -/
theorem isPrimitive_binaryChar (R : Type*) [CommRing R] [NeZero (2 : R)] (hV : finrank ℚ V = 2)
    [L.IsNondegenerate] : (L.binaryChar R hV).IsPrimitive := by
  rw [binaryChar_eq_fundamentalDiscriminantCharCast]
  exact isPrimitive_fundamentalDiscriminantCharCast _

/-- The character of a binary lattice has conductor `|D|`. -/
@[simp]
theorem conductor_binaryChar (R : Type*) [CommRing R] [NeZero (2 : R)] (hV : finrank ℚ V = 2)
    [L.IsNondegenerate] :
    (L.binaryChar R hV).conductor = (L.binaryFieldDiscriminant hV).natAbs := by
  rw [binaryFieldDiscriminant_def]
  exact (DirichletCharacter.isPrimitive_def _).mp (L.isPrimitive_binaryChar R hV)

/-- The character of a binary lattice is trivial exactly when the primitive discriminant is a
square. -/
@[simp]
theorem binaryChar_eq_one_iff (R : Type*) [CommRing R] [NeZero (2 : R)] (hV : finrank ℚ V = 2)
    [L.IsNondegenerate] : L.binaryChar R hV = 1 ↔ IsSquare (L.binaryDiscriminant hV) := by
  rw [binaryChar_eq_fundamentalDiscriminantCharCast, fundamentalDiscriminantCharCast_eq_one_iff,
    ← binaryFieldDiscriminant_def, binaryFieldDiscriminant_eq_one_iff]

/-- The character of a binary lattice is odd for negative and even for positive primitive
discriminant: its value at `-1` is the sign of `Δ`. -/
theorem binaryChar_neg_one (R : Type*) [CommRing R] (hV : finrank ℚ V = 2) [L.IsNondegenerate] :
    L.binaryChar R hV (-1) = (L.binaryDiscriminant hV).sign := by
  have hΔ := L.binaryDiscriminant_ne_zero hV
  have h := L.binaryChar_intCast R hV (-1)
  push_cast at h
  rw [h, Rat.squareClassCharacter_neg_one (by exact_mod_cast hΔ)]
  split_ifs with hpos
  · rw [Int.sign_eq_one_of_pos (Int.cast_pos.mp hpos), Int.cast_one]
  · rw [Int.sign_eq_neg_one_of_neg (lt_of_le_of_ne (not_lt.mp (Int.cast_pos.not.mp hpos)) hΔ),
      Int.cast_neg, Int.cast_one]

/-- **The value at a good prime.** At a prime `p ∤ 2 det L` the character of a binary lattice is
the Legendre symbol `(-det L | p)`. -/
theorem binaryChar_natCast_eq_legendreSym (R : Type*) [CommRing R] (hV : finrank ℚ V = 2)
    (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ (2 * L.determinant).natAbs) :
    L.binaryChar R hV p = legendreSym p (-L.determinant) := by
  rw [← Int.natCast_dvd, (Nat.prime_iff_prime_int.mp Fact.out).dvd_mul, not_or] at hp
  obtain ⟨hp2, hpd⟩ := hp
  -- `p ∤ det L` forces `det L ≠ 0`, so `L` is nondegenerate
  have : L.IsNondegenerate :=
    ⟨L.determinant_ne_zero_iff.mp fun h ↦ hpd (h ▸ dvd_zero _)⟩
  replace hp2 : p ≠ 2 := by rintro rfl; exact hp2 (by norm_num)
  obtain ⟨s, -, hs⟩ := Rat.exists_intCast_eq_squarefreePart_mul_sq (-L.determinant)
  -- `-det L = d s²` with `d` the squarefree part, and `p ∤ s` since `p ∤ det L`
  have hps : (s : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h ↦ hpd (dvd_neg.mp (hs ▸ (h.pow two_ne_zero).mul_left _))
  have h := L.binaryChar_intCast R hV p
  rw [Int.cast_natCast] at h
  rw [h, Rat.squareClassCharacter_natCast_eq_legendreSym
    (by exact_mod_cast L.binaryDiscriminant_ne_zero hV) hp2, squarefreePart_binaryDiscriminant]
  rw [Int.cast_neg] at hs
  conv_rhs => rw [hs, legendreSym.mul, legendreSym.sq_one' p hps, mul_one]

/-- **The normalized local density at a good prime is the Euler factor of `χ_L` at `s = 1`.** For
a ℤ-basis `b` of a binary lattice and a prime `p ∤ 2 det L`, the local density
`α_p` of the Gram matrix of `b` satisfies `(α_p / 2)⁻¹ = (1 - χ_L(p) p⁻¹)⁻¹`. -/
theorem inv_half_localDensity_gramMatrix_eq_inv_one_sub_binaryChar {K : Type*} [Field K]
    [CharZero K] (hV : finrank ℚ V = 2) (b : Basis (Fin 2) ℤ L) (p : ℕ)
    [Fact p.Prime] (hp : ¬ p ∣ (2 * L.determinant).natAbs) :
    ((((L.gramMatrix b).map (Int.castRingHom ℤ_[p])).localDensity : K) / 2)⁻¹ =
      (1 - L.binaryChar K hV p * (p : K)⁻¹)⁻¹ := by
  have hdet : L.determinant = (L.gramMatrix b).det :=
    (L.determinant_eq_gramDet b).trans (L.gramDet_def b)
  rw [L.binaryChar_natCast_eq_legendreSym K hV p hp, hdet]
  rw [hdet] at hp
  exact Matrix.inv_half_localDensity_eq_inv_one_sub_legendreSym_of_card_eq_two
    (L.isSymm_gramMatrix b) (Fintype.card_fin 2) p hp

end TauCeti.IntegralLattice

/-! ### Genus invariance -/

namespace TauCeti.IntegralLattice.SameGenus

open Multiquadratic

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L : IntegralLattice V} {M : IntegralLattice W}

/-- **The field discriminant of a binary lattice is a genus invariant.** -/
theorem binaryFieldDiscriminant_eq (h : L.SameGenus M) (hV : finrank ℚ V = 2)
    (hW : finrank ℚ W = 2) : L.binaryFieldDiscriminant hV = M.binaryFieldDiscriminant hW := by
  rw [binaryFieldDiscriminant_def, binaryFieldDiscriminant_def, h.binaryDiscriminant_eq hV hW]

/-- **The character of a binary lattice is a genus invariant**: lattices in one genus have
characters with the same values at every integer. -/
theorem binaryChar_intCast_eq (h : L.SameGenus M) (R : Type*) [CommRing R]
    (hV : finrank ℚ V = 2) (hW : finrank ℚ W = 2) (n : ℤ) :
    L.binaryChar R hV n = M.binaryChar R hW n := by
  rw [binaryChar_intCast, binaryChar_intCast, h.binaryDiscriminant_eq hV hW]

end TauCeti.IntegralLattice.SameGenus

/-! ### Example: the lattice `diag(1, 3)`

The lattice `ℤ²` with Gram matrix `diag(1, 3)` has primitive discriminant `Δ = -12 = 2² · (-3)`,
which is not fundamental: its field discriminant is `D = -3`. Its character `χ_{-3}` takes the
value `-1` at `2`, whereas the Kronecker character of `Δ = -12` vanishes there. -/

namespace TauCeti.IntegralLattice

open Multiquadratic

example (hG : (!![1, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℤ).IsSymm)
    [(ofGramMatrix (Pi.basisFun ℚ (Fin 2)) !![1, 0; 0, 3] hG).IsNondegenerate] :
    (ofGramMatrix (Pi.basisFun ℚ (Fin 2)) !![1, 0; 0, 3] hG).binaryDiscriminant
        (finrank_fin_fun ℚ) = -12 ∧
      (ofGramMatrix (Pi.basisFun ℚ (Fin 2)) !![1, 0; 0, 3] hG).binaryFieldDiscriminant
        (finrank_fin_fun ℚ) = -3 ∧
      (ofGramMatrix (Pi.basisFun ℚ (Fin 2)) !![1, 0; 0, 3] hG).binaryChar ℤ
        (finrank_fin_fun ℚ) 2 = -1 := by
  set L := ofGramMatrix (Pi.basisFun ℚ (Fin 2)) !![1, 0; 0, 3] hG
  have hf : L.binaryNormForm (ofGramMatrix.basis _ _ hG) = ⟨1, 0, 3⟩ := by
    ext <;> simp [L, binaryNormForm_a, binaryNormForm_b, binaryNormForm_c]
  have hΔ : L.binaryDiscriminant (finrank_fin_fun ℚ) = -12 := by
    rw [binaryDiscriminant_eq_discrim_primPart _ (ofGramMatrix.basis _ _ hG), hf,
      BinaryQuadraticForm.IsPrimitive.primPart_eq (by
        simp [BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def])]
    norm_num [BinaryQuadraticForm.discrim_def, discrim]
  have hD : L.binaryFieldDiscriminant (finrank_fin_fun ℚ) = -3 := by
    rw [binaryFieldDiscriminant_def, hΔ, show ((-12 : ℤ) : ℚ) = ((-3 : ℤ) : ℚ) * 2 ^ 2 by norm_num,
      Rat.squareClassDiscr_mul_sq _ two_ne_zero,
      Rat.squareClassDiscr_intCast_of_squarefree Int.prime_three.squarefree.neg,
      fundamentalDiscriminant_of_mod_four_eq_one (by norm_num)]
  refine ⟨hΔ, hD, ?_⟩
  rw [binaryChar_eq_fundamentalDiscriminantCharCast, fundamentalDiscriminantCharCast_apply,
    fundamentalDiscriminantChar_two, ← binaryFieldDiscriminant_def, hD,
    ZMod.χ₈_int_eq_if_mod_eight]
  norm_num

end TauCeti.IntegralLattice
