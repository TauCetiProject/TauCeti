/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.NumberTheory.HeckeRing.GL2.CosetDecomposition
public import TauCeti.NumberTheory.HeckeRing.GL2.Delta0
public import TauCeti.NumberTheory.HeckeRing.GLn.OfIntMatrix
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.SlashActionRat

import Mathlib.Data.ZMod.Units

/-!
# The monoid `Σ₀(N)` of integral matrices

For a natural number `N`, `Σ₀(N)` is the submonoid of `Matrix (Fin 2) (Fin 2) ℤ` of matrices
`!![a, b; c, d]` with `ad - bc ≠ 0`, `N ∣ c` and `a` a unit modulo `N` (that is, `gcd(a, N) = 1`).
It contains `Γ₀(N)`, every `!![1, b; 0, ℓ]` with `ℓ ≠ 0`, and `!![ℓ, 0; 0, 1]` exactly when `ℓ` is
coprime to `N`. For `N = p` prime it is the monoid `S₀(p)` of Pollack and Stevens.

`Σ₀(N)` is the monoid that acts on the coefficients of modular symbols of level `Γ₀(N)` when Hecke
operators are defined: the operators `T_ℓ` for `ℓ ∤ N` and `U_q` for `q ∣ N` are sums of slashes by
matrices of `Σ₀(N)`, and `Σ₀(p)` acts on spaces of `p`-adic distributions with the weight-`k`
action. It differs from the semigroup `HeckeRing.GL2.Delta0 N` of the Hecke rings in two ways. Its
elements are integral matrices rather than elements of `GL₂(ℚ)`, so that it can act on modules
over rings in which `det` is not invertible. And it admits negative determinants: the involution
`ι = !![-1, 0; 0, 1]`, which splits modular symbols into their plus and minus parts, lies in
`Σ₀(N)` but not in `Δ₀(N)`. The two are related by
`HeckeRing.GL2.mem_Delta0_iff_exists_Sigma0`: `Δ₀(N)` is the image in `GL₂(ℚ)` of the
positive-determinant part of `Σ₀(N)`.

## Main definitions

* `HeckeRing.GL2.Sigma0 N`: the submonoid `Σ₀(N)` of `Matrix (Fin 2) (Fin 2) ℤ`.
* `HeckeRing.GL2.gamma0ToSigma0 N`: the inclusion `Γ₀(N) →* Σ₀(N)`.
* `HeckeRing.GL2.Sigma0.toGL N`: the monoid map `Σ₀(N) →* GL₂(ℚ)`, through which `Σ₀(N)` acts
  on the cusps.
* `HeckeRing.GL2.Sigma0.upperTri N p b`, `HeckeRing.GL2.Sigma0.scale N p hp hpN`: the elements
  `!![1, b; 0, p]` (`b < p`) and `!![p, 0; 0, 1]` (`p > 0` coprime to `N`) of the Hecke operators.
* `HeckeRing.GL2.Sigma0.iota N`: the involution `ι = !![-1, 0; 0, 1]`.

## Main results

* `HeckeRing.GL2.mem_Sigma0_iff`, `HeckeRing.GL2.mem_Sigma0_iff_gcd`: membership, with the
  upper-left condition as a unit of `ZMod N` and as `gcd(a, N) = 1`.
* `HeckeRing.GL2.coe_mem_Sigma0_of_mem_Gamma0`: `Γ₀(N) ⊆ Σ₀(N)`.
* `HeckeRing.GL2.upperTriangular_mem_Sigma0_iff`: membership of upper-triangular matrices, with
  the special cases `HeckeRing.GL2.one_upperTriangular_mem_Sigma0`,
  `HeckeRing.GL2.diagonal_mem_Sigma0_iff` and `HeckeRing.GL2.iota_mem_Sigma0` for the matrices of
  the Hecke operators and of the involution.
* `HeckeRing.GL2.Sigma0.coe_toGL`, `HeckeRing.GL2.Sigma0.det_toGL`,
  `HeckeRing.GL2.Sigma0.toGL_injective`, `HeckeRing.GL2.Sigma0.toGL_gamma0ToSigma0`: the map to
  `GL₂(ℚ)` is the entrywise cast, preserves determinants, is injective, and restricts to `mapGL ℚ`
  on `Γ₀(N)`.
* `HeckeRing.GL2.Sigma0.toGL_upperTri`, `HeckeRing.GL2.Sigma0.toGL_scale`: the images of the
  elements `!![1, b; 0, p]` and `!![p, 0; 0, 1]` of `Σ₀(N)` are the representatives
  `upperTriRep p b` and `scaleRep p` of the right cosets of the Hecke double cosets.
* `HeckeRing.GL2.Sigma0.upperTri_mul_upperTri`, `HeckeRing.GL2.Sigma0.commute_scale_scale`,
  `HeckeRing.GL2.Sigma0.exists_scale_mul_upperTri_eq`: the products of the elements of the Hecke
  operators. The products `!![1, a; 0, p] !![1, b; 0, q]` are the elements `!![1, c; 0, p q]`,
  the diagonal elements commute, and for `p` coprime to `q` conjugation by `!![p, 0; 0, 1]`
  permutes the right cosets of `Γ₀(N)` of the elements `!![1, b; 0, q]`.
* `HeckeRing.GL2.Sigma0.iota_mul_iota`, `HeckeRing.GL2.Sigma0.coe_iota_mul_mul_iota`: `ι² = 1`, and
  conjugation by `ι` negates the off-diagonal entries; on `Γ₀(N)` it is
  `Matrix.SpecialLinearGroup.conjJ` (`HeckeRing.GL2.Sigma0.coe_iota_mul_gamma0ToSigma0_mul_iota`),
  so `ι γ = conjJ γ ι` (`HeckeRing.GL2.Sigma0.iota_mul_gamma0ToSigma0`).
* `HeckeRing.GL2.Sigma0.toGL_iota`: the image of `ι` in `GL₂(ℚ)` is the rational reflection
  `TauCeti.UpperHalfPlane.ratJ`, the lift of `UpperHalfPlane.J` by which the slash of a form is
  its conjugate form, and so (`HeckeRing.GL2.Sigma0.toGL_iota_smul_infty`,
  `HeckeRing.GL2.Sigma0.toGL_iota_smul_coe`) `ι` fixes `∞` and acts on the rational cusps by
  `x ↦ -x`.
* `HeckeRing.GL2.Sigma0.commute_iota_scale`, `HeckeRing.GL2.Sigma0.exists_upperTri_mul_iota_eq`:
  `ι` commutes with `!![p, 0; 0, 1]`, and `!![1, b; 0, p] ι` lies in the right coset of `Γ₀(N)` of
  `ι !![1, -b; 0, p]`, so conjugation by `ι` permutes the right cosets of the Hecke operators.
* `HeckeRing.GL2.Sigma0.toGL_mem_Delta0_iff`, `HeckeRing.GL2.mem_Delta0_iff_exists_Sigma0`: the
  comparison with `Δ₀(N)`.

## References

* R. Pollack and G. Stevens, *Overconvergent modular symbols and p-adic L-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 1--42, §2.1.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GLn

open scoped MatrixGroups

namespace HeckeRing.GL2

variable (N : ℕ)

/-- **The monoid `Σ₀(N)`**: integral matrices `!![a, b; c, d]` of nonzero determinant with `N ∣ c`
and `a` a unit modulo `N`. -/
def Sigma0 : Submonoid (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {A | A.det ≠ 0 ∧ (N : ℤ) ∣ A 1 0 ∧ IsUnit (A 0 0 : ZMod N)}
  one_mem' := ⟨by simp, by simp, by simp⟩
  mul_mem' {A B} := by
    rintro ⟨hA, hAN, hAu⟩ ⟨hB, hBN, hBu⟩
    refine ⟨by simpa [det_mul] using mul_ne_zero hA hB, ?_, ?_⟩
    · exact dvd_mul_apply_one_zero hAN hBN
    · rw [intCast_mul_apply_zero_zero hBN]
      exact hAu.mul hBu

variable {N}

/-- Membership in `Σ₀(N)`, unfolded. -/
@[simp]
theorem mem_Sigma0_iff {A : Matrix (Fin 2) (Fin 2) ℤ} :
    A ∈ Sigma0 N ↔ A.det ≠ 0 ∧ (N : ℤ) ∣ A 1 0 ∧ IsUnit (A 0 0 : ZMod N) :=
  (Iff.rfl)

/-- Membership in `Σ₀(N)` with the upper-left condition stated as `gcd(a, N) = 1`. -/
theorem mem_Sigma0_iff_gcd {A : Matrix (Fin 2) (Fin 2) ℤ} :
    A ∈ Sigma0 N ↔ A.det ≠ 0 ∧ (N : ℤ) ∣ A 1 0 ∧ Int.gcd (A 0 0) N = 1 := by
  rw [mem_Sigma0_iff, ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm,
    Int.isCoprime_iff_gcd_eq_one]

/-- An element of `Σ₀(N)` has nonzero determinant. -/
theorem det_ne_zero_of_mem_Sigma0 {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A ∈ Sigma0 N) :
    A.det ≠ 0 :=
  (mem_Sigma0_iff.mp hA).1

/-- **`Γ₀(N) ⊆ Σ₀(N)`.** -/
theorem coe_mem_Sigma0_of_mem_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) ∈ Sigma0 N :=
  ⟨by simp, mem_Gamma0_iff_dvd.mp hγ, isUnit_intCast_apply_zero_zero_of_mem_Gamma0 hγ⟩

variable (N) in
/-- The inclusion `Γ₀(N) →* Σ₀(N)` of `HeckeRing.GL2.coe_mem_Sigma0_of_mem_Gamma0`, sending
`γ` to its underlying integral matrix. -/
def gamma0ToSigma0 : Gamma0 N →* Sigma0 N where
  toFun γ := ⟨γ.val, coe_mem_Sigma0_of_mem_Gamma0 γ.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The matrix of the image of `γ ∈ Γ₀(N)` in `Σ₀(N)` is the matrix of `γ`. -/
@[simp]
theorem coe_gamma0ToSigma0 (γ : Gamma0 N) :
    (gamma0ToSigma0 N γ : Matrix (Fin 2) (Fin 2) ℤ) = ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) :=
  (rfl)

/-- The inclusion `Γ₀(N) →* Σ₀(N)` is injective. -/
theorem gamma0ToSigma0_injective : Function.Injective (gamma0ToSigma0 N) := fun γ δ h ↦
  Subtype.ext <| Subtype.ext <| by
    simpa only [coe_gamma0ToSigma0] using congrArg Subtype.val h

/-- An upper-triangular integral matrix `!![a, b; 0, d]` lies in `Σ₀(N)` exactly when `ad ≠ 0`
and `a` is coprime to `N`. -/
theorem upperTriangular_mem_Sigma0_iff {a b d : ℤ} :
    !![a, b; 0, d] ∈ Sigma0 N ↔ a * d ≠ 0 ∧ Int.gcd a N = 1 := by
  rw [mem_Sigma0_iff_gcd]
  simp

/-- The matrices `!![1, b; 0, ℓ]` with `ℓ ≠ 0`, which appear in the Hecke operators `T_ℓ` and
`U_ℓ`, lie in `Σ₀(N)` for every `N`. -/
theorem one_upperTriangular_mem_Sigma0 (b : ℤ) {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    !![1, b; 0, ℓ] ∈ Sigma0 N :=
  upperTriangular_mem_Sigma0_iff.mpr ⟨by simpa using hℓ, Int.gcd_one_left _⟩

/-- The diagonal matrix `!![ℓ, 0; 0, 1]` with `ℓ ≠ 0`, which appears in the Hecke operator `T_ℓ`,
lies in `Σ₀(N)` exactly when `ℓ` is coprime to `N`. -/
theorem diagonal_mem_Sigma0_iff {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    !![ℓ, 0; 0, 1] ∈ Sigma0 N ↔ Int.gcd ℓ N = 1 := by
  rw [upperTriangular_mem_Sigma0_iff]
  simp [hℓ]

/-- The involution `ι = !![-1, 0; 0, 1]` lies in `Σ₀(N)` for every `N`. -/
theorem iota_mem_Sigma0 : !![-1, 0; 0, 1] ∈ Sigma0 N :=
  upperTriangular_mem_Sigma0_iff.mpr ⟨by simp, by simp⟩

namespace Sigma0

variable (N) in
/-- **The map `Σ₀(N) →* GL₂(ℚ)`**, sending an integral matrix of nonzero determinant to its
entrywise cast. This is the restriction of `HeckeRing.GLn.ofIntMatrix 2` to `Σ₀(N)`, where it is
multiplicative. -/
noncomputable def toGL : Sigma0 N →* GL (Fin 2) ℚ where
  toFun A := ofIntMatrix 2 A
  map_one' := ofIntMatrix_one
  map_mul' A B := ofIntMatrix_mul (det_ne_zero_of_mem_Sigma0 A.property)
      (det_ne_zero_of_mem_Sigma0 B.property)

/-- `Sigma0.toGL N` is `HeckeRing.GLn.ofIntMatrix 2` on the underlying matrix. -/
theorem toGL_apply (A : Sigma0 N) : toGL N A = ofIntMatrix 2 A :=
  (rfl)

/-- The matrix of `Sigma0.toGL N A` is the entrywise cast of `A`. -/
@[simp]
theorem coe_toGL (A : Sigma0 N) :
    (toGL N A : Matrix (Fin 2) (Fin 2) ℚ) = (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) :=
  coe_ofIntMatrix (det_ne_zero_of_mem_Sigma0 A.property)

/-- The determinant of `Sigma0.toGL N A` is the determinant of `A`. -/
theorem det_toGL (A : Sigma0 N) :
    (toGL N A : Matrix (Fin 2) (Fin 2) ℚ).det = (A : Matrix (Fin 2) (Fin 2) ℤ).det :=
  det_ofIntMatrix (det_ne_zero_of_mem_Sigma0 A.property)

/-- `Sigma0.toGL N A` has positive determinant when `A` does. -/
theorem det_toGL_pos {A : Sigma0 N} (hA : 0 < (A : Matrix (Fin 2) (Fin 2) ℤ).det) :
    0 < (toGL N A : Matrix (Fin 2) (Fin 2) ℚ).det := by
  rw [det_toGL]
  exact_mod_cast hA

/-- The map `Σ₀(N) →* GL₂(ℚ)` is injective. -/
theorem toGL_injective : Function.Injective (toGL N) := fun A B h ↦
  Subtype.ext <| ofIntMatrix_injOn (det_ne_zero_of_mem_Sigma0 A.property)
    (det_ne_zero_of_mem_Sigma0 B.property) h

/-- On `Γ₀(N)` the map `Σ₀(N) →* GL₂(ℚ)` is the inclusion `mapGL ℚ` of `SL₂(ℤ)`. -/
@[simp]
theorem toGL_gamma0ToSigma0 (γ : Gamma0 N) :
    toGL N (gamma0ToSigma0 N γ) = mapGL ℚ (γ : SL(2, ℤ)) := by
  rw [toGL_apply, coe_gamma0ToSigma0, ofIntMatrix_coe_SL]

variable (N) in
/-- The element `!![1, b; 0, p]` of `Σ₀(N)` for `b : Fin p`, whose image in `GL₂(ℚ)` is the
upper-triangular representative `upperTriRep p b` (`toGL_upperTri`). -/
def upperTri (p : ℕ) (b : Fin p) : Sigma0 N :=
  ⟨!![1, (b : ℤ); 0, (p : ℤ)], one_upperTriangular_mem_Sigma0 _ (by have := b.pos; omega)⟩

/-- The matrix of `upperTri N p b` is `!![1, b; 0, p]`. -/
@[simp]
theorem coe_upperTri (p : ℕ) (b : Fin p) :
    (upperTri N p b : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (b : ℤ); 0, (p : ℤ)] :=
  (rfl)

/-- The image in `GL₂(ℚ)` of `!![1, b; 0, p] ∈ Σ₀(N)` is the upper-triangular representative
`upperTriRep p b`. -/
@[simp]
theorem toGL_upperTri (p : ℕ) (b : Fin p) : toGL N (upperTri N p b) = upperTriRep p b := by
  ext i j
  rw [coe_toGL, coe_upperTri, coe_upperTriRep]
  fin_cases i <;> fin_cases j <;> simp

variable (N) in
/-- The element `!![p, 0; 0, 1]` of `Σ₀(N)` for `p` positive and coprime to `N`, whose image in
`GL₂(ℚ)` is the scaling representative `scaleRep p` (`toGL_scale`). -/
def scale (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) : Sigma0 N :=
  ⟨!![(p : ℤ), 0; 0, 1], (diagonal_mem_Sigma0_iff (by omega)).mpr (by simpa using hpN)⟩

/-- The matrix of `scale N p hp hpN` is `!![p, 0; 0, 1]`. -/
@[simp]
theorem coe_scale (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) :
    (scale N p hp hpN : Matrix (Fin 2) (Fin 2) ℤ) = !![(p : ℤ), 0; 0, 1] :=
  (rfl)

/-- The image in `GL₂(ℚ)` of `!![p, 0; 0, 1] ∈ Σ₀(N)` is the scaling representative `scaleRep p`. -/
@[simp]
theorem toGL_scale (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) :
    toGL N (scale N p hp hpN) = scaleRep p := by
  ext i j
  rw [coe_toGL, coe_scale, coe_scaleRep p hp]
  fin_cases i <;> fin_cases j <;> simp

/-! ### Products of the elements of the Hecke operators -/

/-- `!![1, 0; 0, 1]` is the only element `upperTri N 1 b`. -/
@[simp]
theorem upperTri_one (b : Fin 1) : upperTri N 1 b = 1 :=
  Subtype.ext <| by simp [Fin.fin_one_eq_zero b, Matrix.one_fin_two]

/-- **`!![1, a; 0, p] !![1, b; 0, q] = !![1, b + q a; 0, p q]`**: the products of the elements of
`U_p` and of `U_q` are the elements of `U_{p q}`, each obtained once, through the mixed-radix
bijection `finProdFinEquiv : Fin p × Fin q ≃ Fin (p q)`, `(a, b) ↦ b + q a`. -/
theorem upperTri_mul_upperTri (p q : ℕ) (a : Fin p) (b : Fin q) :
    upperTri N p a * upperTri N q b = upperTri N (p * q) (finProdFinEquiv (a, b)) :=
  toGL_injective <| by simp only [map_mul, toGL_upperTri, upperTriRep_mul_upperTriRep]

/-- The diagonal elements `!![p, 0; 0, 1]` and `!![q, 0; 0, 1]` of `Σ₀(N)` commute. -/
theorem commute_scale_scale (p q : ℕ) (hp : 0 < p) (hpN : p.Coprime N) (hq : 0 < q)
    (hqN : q.Coprime N) : Commute (scale N p hp hpN) (scale N q hq hqN) :=
  Subtype.ext <| by simp [mul_comm]

/-- **`!![p, 0; 0, 1] !![1, b; 0, q]` and `!![1, p b mod q; 0, q] !![p, 0; 0, 1]` lie in the same
right coset of `Γ₀(N)`**: the two matrices `!![p, p b; 0, q]` and `!![p, p b mod q; 0, q]` differ
by a power of `T = !![1, 1; 0, 1]` on the left. When `p` is coprime to `q`, `b ↦ p b mod q` is a
permutation of `Fin q`, so conjugation by `!![p, 0; 0, 1]` permutes the right cosets of `U_q`. -/
theorem exists_scale_mul_upperTri_eq (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) {q : ℕ}
    (b : Fin q) :
    ∃ γ : Gamma0 N, scale N p hp hpN * upperTri N q b =
      gamma0ToSigma0 N γ * (upperTri N q ⟨p * b % q, Nat.mod_lt _ b.pos⟩ * scale N p hp hpN) := by
  have hT : (ModularGroup.T ^ ((p * b / q : ℕ) : ℤ) : SL(2, ℤ)) ∈ Gamma0 N := by
    rw [Gamma0_mem, ModularGroup.coe_T_zpow]
    simp
  refine ⟨⟨_, hT⟩, Subtype.ext ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, coe_gamma0ToSigma0,
    ModularGroup.coe_T_zpow, coe_scale, coe_upperTri, coe_upperTri]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · -- The upper-right entry: `p b = (p b mod q) + (p b / q) q`.
    have h : ((p * b : ℕ) : ℤ) = ((p * b % q : ℕ) : ℤ) + ((p * b / q : ℕ) : ℤ) * q := by
      rw [mul_comm _ (q : ℤ)]
      exact_mod_cast (Nat.mod_add_div _ _).symm
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  · simp
  · simp

variable (N) in
/-- **The involution `ι = !![-1, 0; 0, 1]`** as an element of `Σ₀(N)`. It has determinant `-1`
(`det_iota`) and square `1` (`iota_mul_iota`), and conjugation by it negates the off-diagonal
entries (`coe_iota_mul_mul_iota`). -/
def iota : Sigma0 N :=
  ⟨!![-1, 0; 0, 1], iota_mem_Sigma0⟩

/-- The matrix of `iota N` is `!![-1, 0; 0, 1]`. -/
@[simp]
theorem coe_iota : (iota N : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, 0; 0, 1] :=
  (rfl)

/-- `ι` has determinant `-1`, so it does not come from `SL(2, ℤ)`. -/
theorem det_iota : (iota N : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  simp [det_fin_two_of]

/-- **`ι² = 1`.** -/
@[simp]
theorem iota_mul_iota : iota N * iota N = 1 :=
  Subtype.ext <| by simp [one_fin_two]

/-- **Conjugation by `ι` negates the off-diagonal entries**: `ι A ι = !![a, -b; -c, d]` for
`A = !![a, b; c, d]`. -/
theorem coe_iota_mul_mul_iota (A : Sigma0 N) :
    ((iota N * A * iota N : Sigma0 N) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(A : Matrix (Fin 2) (Fin 2) ℤ) 0 0, -(A : Matrix (Fin 2) (Fin 2) ℤ) 0 1;
        -(A : Matrix (Fin 2) (Fin 2) ℤ) 1 0, (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1] := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_iota,
    eta_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)]
  simp

/-- On `Γ₀(N)`, conjugation by `ι` is `Matrix.SpecialLinearGroup.conjJ`, conjugation by
`diag(-1, 1)`. -/
theorem coe_iota_mul_gamma0ToSigma0_mul_iota (γ : Gamma0 N) :
    ((iota N * gamma0ToSigma0 N γ * iota N : Sigma0 N) : Matrix (Fin 2) (Fin 2) ℤ) =
      ((conjJ (γ : SL(2, ℤ)) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [coe_iota_mul_mul_iota, coe_gamma0ToSigma0, coe_conjJ]

/-- **`ι γ = conjJ γ ι`** for `γ ∈ Γ₀(N)`: conjugation by `ι` is `Matrix.SpecialLinearGroup.conjJ`
on `Γ₀(N)`, and `ι² = 1`. -/
theorem iota_mul_gamma0ToSigma0 (γ : Gamma0 N) :
    iota N * gamma0ToSigma0 N γ =
      gamma0ToSigma0 N ⟨conjJ (γ : SL(2, ℤ)), TauCeti.conjJ_mem_Gamma0 γ.property⟩ * iota N := by
  rw [← mul_one (iota N * _), ← iota_mul_iota (N := N), ← mul_assoc]
  congr 1
  exact Subtype.ext <| by rw [coe_iota_mul_gamma0ToSigma0_mul_iota, coe_gamma0ToSigma0]

/-- The image of `ι` in `GL₂(ℚ)` is the rational reflection `TauCeti.UpperHalfPlane.ratJ`, the
lift of `UpperHalfPlane.J`: so `ι` acts on `ℍ` by `τ ↦ -conj τ`, and the slash by it is the
conjugate form (`TauCeti.UpperHalfPlane.slash_ratJ_apply`). -/
theorem toGL_iota : toGL N (iota N) = TauCeti.UpperHalfPlane.ratJ :=
  TauCeti.UpperHalfPlane.eq_ratJ_iff.mpr <| by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- `ι` fixes the cusp `∞`. -/
@[simp]
theorem toGL_iota_smul_infty :
    toGL N (iota N) • (OnePoint.infty : OnePoint ℚ) = OnePoint.infty := by
  rw [toGL_iota, TauCeti.UpperHalfPlane.ratJ_smul_infty]

/-- `ι` acts on the rational cusps by `x ↦ -x`. -/
@[simp]
theorem toGL_iota_smul_coe (x : ℚ) :
    toGL N (iota N) • (x : OnePoint ℚ) = ((-x : ℚ) : OnePoint ℚ) := by
  rw [toGL_iota, TauCeti.UpperHalfPlane.ratJ_smul_coe]

/-- `ι` commutes with the diagonal matrix `!![p, 0; 0, 1]`. -/
theorem commute_iota_scale (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) :
    Commute (iota N) (scale N p hp hpN) :=
  Subtype.ext <| by simp

/-- **`!![1, b; 0, p] ι` and `ι !![1, -b; 0, p]` lie in the same right coset of `Γ₀(N)`**, where
`-b` is the negative of `b` modulo `p`: the two matrices `!![-1, b; 0, p]` and
`!![-1, -(-b mod p); 0, p]` differ by a power of `T = !![1, 1; 0, 1]` on the left. -/
theorem exists_upperTri_mul_iota_eq (p : ℕ) (b : Fin p) :
    ∃ γ : Gamma0 N,
      upperTri N p b * iota N = gamma0ToSigma0 N γ * (iota N * upperTri N p (-b)) := by
  have : NeZero p := ⟨fun hp ↦ (hp ▸ b).elim0⟩
  -- `b + (-b mod p)` is a multiple `p m` of `p`, since `b + (-b) = 0` in `Fin p`.
  obtain ⟨m, hm⟩ : (p : ℤ) ∣ (b : ℕ) + ((-b : Fin p) : ℕ) := by
    have h := congrArg Fin.val (add_neg_cancel b)
    rw [Fin.val_add, Fin.val_zero] at h
    exact_mod_cast Nat.dvd_of_mod_eq_zero h
  have hT : (ModularGroup.T ^ m : SL(2, ℤ)) ∈ Gamma0 N := by
    rw [Gamma0_mem, ModularGroup.coe_T_zpow]
    simp
  refine ⟨⟨_, hT⟩, Subtype.ext ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, coe_gamma0ToSigma0,
    ModularGroup.coe_T_zpow, coe_iota, coe_upperTri, coe_upperTri]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · -- The upper-right entry: `b = -(-b mod p) + m p`.
    have h : ((b : ℕ) : ℤ) = -(((-b : Fin p) : ℕ) : ℤ) + m * p := by linear_combination hm
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  · simp
  · simp

/-- The image of `Σ₀(N)` in `GL₂(ℚ)` has integer entries. -/
theorem toGL_mem_intEntries (A : Sigma0 N) : toGL N A ∈ intEntries 2 :=
  ofIntMatrix_mem_intEntries _

/-- The integral matrix of the image of `A ∈ Σ₀(N)` in `GL₂(ℚ)` is `A`. -/
@[simp]
theorem intMatrix_toGL (A : Sigma0 N) :
    intMatrix 2 ⟨toGL N A, toGL_mem_intEntries A⟩ = A :=
  intMatrix_ofIntMatrix (det_ne_zero_of_mem_Sigma0 A.property)

/-- The image of `A ∈ Σ₀(N)` lies in `Δ₀(N)` exactly when `det A > 0`. The `high` priority
makes `simp` use this test before the existential `HeckeRing.GL2.mem_Delta0_iff`. -/
@[simp high]
theorem toGL_mem_Delta0_iff (A : Sigma0 N) :
    toGL N A ∈ Delta0 N ↔ 0 < (A : Matrix (Fin 2) (Fin 2) ℤ).det := by
  obtain ⟨-, hAN, hAu⟩ := mem_Sigma0_iff.mp A.property
  simp [mem_Delta0_iff_of_coe_eq N (coe_toGL A), hAN, hAu]

end Sigma0

/-- **`Δ₀(N)` is the image of the positive-determinant part of `Σ₀(N)`.** -/
theorem mem_Delta0_iff_exists_Sigma0 {g : GL (Fin 2) ℚ} :
    g ∈ Delta0 N ↔
      ∃ A : Sigma0 N, 0 < (A : Matrix (Fin 2) (Fin 2) ℤ).det ∧ Sigma0.toGL N A = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨A, hA, hAg⟩ ↦ hAg ▸ (Sigma0.toGL_mem_Delta0_iff A).mpr hA⟩
  obtain ⟨A, hgA, hdet, hAN, hAu⟩ := (mem_Delta0_iff N).mp hg
  have hdetA : 0 < A.det := by rwa [hgA, ← Int.cast_det, Int.cast_pos] at hdet
  exact ⟨⟨A, hdetA.ne', hAN, hAu⟩, hdetA, Units.ext <| by rw [Sigma0.coe_toGL, hgA]⟩

/-- `ι = !![-1, 0; 0, 1]` has determinant `-1`, so its image in `GL₂(ℚ)` is not in `Δ₀(N)`:
`Σ₀(N)` is strictly larger than the integral form of `Δ₀(N)`. -/
theorem toGL_iota_notMem_Delta0 : Sigma0.toGL N (Sigma0.iota N) ∉ Delta0 N := by
  rw [Sigma0.toGL_mem_Delta0_iff, Sigma0.det_iota]
  decide

end HeckeRing.GL2
