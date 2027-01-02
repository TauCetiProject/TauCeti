/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Smear
public import TauCeti.RingTheory.LaurentSeries.Substitution.Form
public import TauCeti.RingTheory.LaurentSeries.Substitution.Lattice
public import TauCeti.RingTheory.PowerSeries.Coordinate.Recenter
public import TauCeti.RingTheory.PowerSeries.Swap
import TauCeti.RingTheory.Nilpotent.BinomialPow

/-!
# Changes of coordinate for fields

Let `φ` be a formal coordinate. A field `B(z)` on a module `V` has modes `B{zⁿ}`, where
`B{f} = Res f(z) B(z) dz` are the smeared fields. Its transform `φ*B` is the field with the modes
`B{φⁿ}`, so that `(φ*B){f} = B{f ∘ φ}` for all Laurent series `f`. In analytic terms `φ*B` is the
one-form `B(z) dz` written in the coordinate `y = φ(z)`: `(φ*B)(φ(z)) φ'(z) = B(z)`.

The transformation is linear over Laurent series, up to substitution of `φ`, and functorial in `φ`,
but it does not preserve the products `A₍ₙ₎ B` of fields. The reason is that `A₍ₙ₎ B` is the residue
of `(z - w)ⁿ A(z) B(w)` along the diagonal, while `(φ*A)₍ₙ₎ (φ*B)` involves `(φ(z) - φ(w))ⁿ`. In
terms of the recentred coordinate `φ_w(t) = φ(w + t) - φ(w)` the main result is

`(φ*A)₍ₙ₎ (φ*B) = ∑ⱼ φ*(cⱼ(w) A₍ₙ₊ⱼ₎ B)`, where `φ_w(t)ⁿ = ∑ⱼ cⱼ(w) tⁿ⁺ʲ`,

for fields over an arbitrary commutative ring, as soon as `A₍ₘ₎ B = 0` for large `m`. Locality is
not needed.

The proof is the usual residue calculus. For `F(w, z) ∈ R⟦w⟧⟦z⟧` let `ρₙ(F)` be the difference of
the residues of `F (z - w)ⁿ A(z) B(w)`, expanded in `|z| > |w|`, and of `F (z - w)ⁿ B(w) A(z)`,
expanded in `|w| > |z|`. For functions `F` of `w` alone `ρₙ(F)` is the smeared product
`(A₍ₙ₎ B){F}`, and `ρₙ((z - w) F) = ρₙ₊₁(F)`. So `ρₙ(F)` only depends on the Taylor expansion of
`F` along the diagonal. Apply this to `F = Uⁿ`, where `φ(z) - φ(w) = (z - w) U`.

## Main definitions

* `VertexOperator.coordinateChange φ`: the transform `φ*B`.

## Main results

* `VertexOperator.smear_coordinateChange`: `(φ*B){f} = B{f ∘ φ}`.
* `VertexOperator.coordinateChange_smul`, `VertexOperator.coordinateChange_mul`: linearity over
  Laurent series and functoriality.
* `VertexOperator.coordinateChange_inv_coordinateChange`,
  `VertexOperator.coordinateChange_coordinateChange_inv`: the inverse coordinate gives the inverse
  transformation.
* `VertexOperator.coordinateChange_derivative_smul_idField`: `φ*(φ' id) = id`.
* `VertexOperator.coordinateChange_derivative`: the chain rule `φ*(∂B) = ∂(φ*(φ' B))`.
* `VertexOperator.nthProduct_coordinateChange`: the products of transformed fields.
* `VertexOperator.nthProduct_coordinateChange_of_forall_lt`: the highest nonzero product is only
  multiplied by a power of `φ'`.

## References

* Y.-Z. Huang, *Two-Dimensional Conformal Geometry and Vertex Operator Algebras*, Progress in
  Mathematics 148, Birkhäuser, 1997, for changes of coordinate in vertex operator algebras.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §6.5.
* V. Kac, *Vertex Algebras for Beginners*, 2nd ed., §4.8, for the residue calculus of the
  products of fields.
-/

public section

noncomputable section

open scoped LaurentSeries VertexOperator PowerSeries
open Finset HahnSeries TauCeti TauCeti.LaurentSeries

attribute [local instance 1100] HahnSeries.instAlgebra

namespace VertexOperator

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- On each vector, only finitely many coefficients of negative exponent of the transformed field
are nonzero. -/
private theorem bddBelow_support_smear (φ : FormalCoordinate R) (B : VertexOperator R V) (v : V) :
    BddBelow (Function.support fun k : ℤ ↦
      smear (substAlgEquiv φ (single (-k - 1) 1)) B v) := by
  obtain ⟨N, hN⟩ := B.exists_forall_smear_apply_eq_zero v
  refine Function.bddBelow_support_of_eventually_mode_eq_zero _ (N := N) fun n hn ↦ ?_
  rw [show -(-n - 1) - 1 = n by ring]
  exact hN _ (lattice_antitone hn (substAlgEquiv_single_mem_lattice φ n 1))

/-- **The change of coordinate `φ` of a field**: the field `φ*B` with the modes `B{φⁿ}`. In the
coordinate `y = φ(z)` it satisfies `(φ*B)(y) dy = B(z) dz`. -/
def coordinateChange (φ : FormalCoordinate R) : VertexOperator R V →ₗ[R] VertexOperator R V where
  toFun B := of_coeff (fun k ↦ smear (substAlgEquiv φ (single (-k - 1) 1)) B)
    (bddBelow_support_smear φ B)
  map_add' A B := ext_ncoeff fun n ↦ by simp
  map_smul' r B := ext_ncoeff fun n ↦ by simp

/-- The modes of the transformed field are the smeared fields `B{φⁿ}`. -/
@[simp]
theorem ncoeff_coordinateChange (φ : FormalCoordinate R) (B : VertexOperator R V) (n : ℤ) :
    (coordinateChange φ B)[[n]] = smear (substAlgEquiv φ (single n 1)) B := by
  simp [coordinateChange]

/-- **Change of variables:** smearing the transformed field by `f` is smearing the field by `f ∘ φ`.
-/
@[simp]
theorem smear_coordinateChange (φ : FormalCoordinate R) (f : R⸨X⸩) (B : VertexOperator R V) :
    smear f (coordinateChange φ B) = smear (substAlgEquiv φ f) B := by
  ext v
  obtain ⟨N, hN⟩ := B.exists_forall_smear_apply_eq_zero v
  exact (eq_smear_apply (T := ((smear.flip B).flip v).comp (substAlgEquiv φ).toLinearMap)
    (fun f hf ↦ hN _ ((substAlgEquiv_mem_lattice_iff φ).2 hf)) (fun n ↦ by simp) f).symm

/-- The transformation is linear over Laurent series, up to substitution of the coordinate. -/
theorem coordinateChange_smul (φ : FormalCoordinate R) (f : R⸨X⸩) (B : VertexOperator R V) :
    coordinateChange φ (substAlgEquiv φ f • B) = f • coordinateChange φ B := by
  refine ext_ncoeff fun n ↦ ?_
  rw [ncoeff_smul, smear_coordinateChange, map_mul, ← smear_smul, ncoeff_coordinateChange]

/-- The identity coordinate does not change a field. -/
@[simp]
theorem coordinateChange_one (B : VertexOperator R V) : coordinateChange 1 B = B :=
  ext_ncoeff fun n ↦ by simp

/-- **Functoriality:** the composite `φ * ψ = φ ∘ ψ` transforms a field first by `ψ` and then by
`φ`. -/
theorem coordinateChange_mul (φ ψ : FormalCoordinate R) (B : VertexOperator R V) :
    coordinateChange (φ * ψ) B = coordinateChange φ (coordinateChange ψ B) :=
  ext_ncoeff fun n ↦ by simp

/-- The inverse coordinate undoes the transformation of a field. -/
@[simp]
theorem coordinateChange_inv_coordinateChange (φ : FormalCoordinate R) (B : VertexOperator R V) :
    coordinateChange φ⁻¹ (coordinateChange φ B) = B := by
  rw [← coordinateChange_mul, inv_mul_cancel, coordinateChange_one]

/-- The transformation of a field undoes the one by the inverse coordinate. -/
@[simp]
theorem coordinateChange_coordinateChange_inv (φ : FormalCoordinate R) (B : VertexOperator R V) :
    coordinateChange φ (coordinateChange φ⁻¹ B) = B := by
  rw [← coordinateChange_mul, mul_inv_cancel, coordinateChange_one]

/-- **Naturality.** A linear map which intertwines two fields intertwines their transforms. -/
theorem comp_ncoeff_coordinateChange (φ : FormalCoordinate R) (T : V →ₗ[R] W)
    {A : VertexOperator R V} {B : VertexOperator R W}
    (h : ∀ n : ℤ, T ∘ₗ A[[n]] = B[[n]] ∘ₗ T) (n : ℤ) :
    T ∘ₗ (coordinateChange φ A)[[n]] = (coordinateChange φ B)[[n]] ∘ₗ T := by
  rw [ncoeff_coordinateChange, ncoeff_coordinateChange, comp_smear T h]

/-- The identity field, multiplied by the derivative of the coordinate, is transformed to the
identity field: this is the invariance of the residue. -/
theorem coordinateChange_derivative_smul_idField (φ : FormalCoordinate R) :
    coordinateChange φ (_root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩) •
      (idField : VertexOperator R V)) = idField := by
  refine ext_ncoeff fun n ↦ ?_
  rw [ncoeff_coordinateChange, smear_smul, smear_idField,
    coeff_neg_one_substAlgEquiv_mul_derivative, ncoeff_idField]
  split_ifs with hn
  · rw [hn, coeff_single_same, one_smul]
  · rw [coeff_single_of_ne (Ne.symm hn), zero_smul]

/-- **The chain rule for transformed fields:** `φ*(∂B) = ∂(φ*(φ' B))`. -/
theorem coordinateChange_derivative (φ : FormalCoordinate R) (B : VertexOperator R V) :
    coordinateChange φ (derivative B) = derivative (coordinateChange φ
      (_root_.LaurentSeries.derivative R (φ.toPowerSeries : R⸨X⸩) • B)) := by
  refine ext_ncoeff fun n ↦ ?_
  rw [← one_smul R ((derivative _)[[n]]), ← smear_single, smear_derivative, smear_coordinateChange,
    smear_smul, ← derivative_substAlgEquiv, ncoeff_coordinateChange, smear_derivative]

/-! ### Products -/

section Product

/-- Laurent series expansions of two-variable power series, coefficientwise. -/
private abbrev toIter : R⟦X⟧⟦X⟧ →+* R⸨X⸩⟦X⟧ := PowerSeries.map (ofPowerSeries ℤ R)

/-- The functional `G ↦ Res Res G(z, w) A(z) B(w) v`, for `G` a power series in `w` with
coefficients Laurent series in `z`, truncated at order `Q` in `w`. -/
private def iterRes (A B : VertexOperator R V) (v : V) (Q : ℕ) : R⸨X⸩⟦X⟧ →+ V :=
  ∑ q ∈ range Q, ((smear.flip A).flip ((B[[(q : ℤ)]]) v)).toAddMonoidHom.comp
    (PowerSeries.coeff (R := R⸨X⸩) q).toAddMonoidHom

private theorem iterRes_apply (A B : VertexOperator R V) (v : V) (Q : ℕ) (G : R⸨X⸩⟦X⟧) :
    iterRes A B v Q G = ∑ q ∈ range Q, smear (PowerSeries.coeff q G) A ((B[[(q : ℤ)]]) v) := by
  simp [iterRes]

/-- High powers of `w` do not contribute. -/
private theorem iterRes_X_pow_mul (A B : VertexOperator R V) (v : V) {Q N : ℕ} (h : Q ≤ N)
    (G : R⸨X⸩⟦X⟧) : iterRes A B v Q (PowerSeries.X ^ N * G) = 0 := by
  rw [iterRes_apply]
  refine sum_eq_zero fun q hq ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by have := mem_range.1 hq; omega)]
  simp

/-- High powers of `z` do not contribute, uniformly in a power series factor. -/
private theorem exists_iterRes_C_single_mul_eq_zero (A B : VertexOperator R V) (v : V) (Q : ℕ)
    (G : R⸨X⸩⟦X⟧) : ∃ P : ℕ, ∀ F : R⟦X⟧⟦X⟧,
      iterRes A B v Q (PowerSeries.C (single (P : ℤ) 1) * toIter F * G) = 0 := by
  choose N hN using fun q : ℕ ↦ A.exists_forall_smear_apply_eq_zero ((B[[(q : ℤ)]]) v)
  obtain ⟨M, hM⟩ := exists_forall_mem_lattice R fun q : Fin Q ↦ PowerSeries.coeff (q : ℕ) G
  refine ⟨∑ q ∈ range Q, (N q - M).toNat, fun F ↦ ?_⟩
  rw [iterRes_apply]
  refine sum_eq_zero fun q hq ↦ hN q _ ?_
  have hP := single_le_sum (f := fun q ↦ (N q - M).toNat) (fun _ _ ↦ Nat.zero_le _) hq
  rw [mul_assoc, PowerSeries.coeff_C_mul]
  refine lattice_antitone (show N q ≤ _ + M by omega)
    (mul_mem_lattice (single_mem_lattice le_rfl _) ?_)
  rw [PowerSeries.coeff_mul]
  refine sum_mem fun p hp ↦ ?_
  have hp' : p.2 < Q := by have := mem_range.1 hq; have := mem_antidiagonal.1 hp; omega
  rw [PowerSeries.coeff_map, ← zero_add M]
  exact mul_mem_lattice (coe_powerSeries_mem_lattice_zero _) (hM ⟨p.2, hp'⟩)

private theorem iterRes_C_mul_map {A B : VertexOperator R V} {v : V} {Q : ℕ}
    (hQ : ∀ q : ℤ, Q ≤ q → (B[[q]]) v = 0) (f : R⸨X⸩) (g : R⟦X⟧) :
    iterRes A B v Q (PowerSeries.C f * PowerSeries.map HahnSeries.C g) =
      smear f A (smear (g : R⸨X⸩) B v) := by
  rw [smear_coe_apply_eq_sum_range g hQ, iterRes_apply, map_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, mul_comm, C_mul_eq_smul, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply]

/-- The unit `φ(z) - φ(w)`, expanded in the region `|z| > |w|`. -/
private def diffUnit (φ : FormalCoordinate R) : R⸨X⸩⟦X⟧ˣ :=
  IsUnit.unit (a := PowerSeries.C (φ.toPowerSeries : R⸨X⸩) -
    PowerSeries.map HahnSeries.C φ.toPowerSeries) <| by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_map, φ.constantCoeff_toPowerSeries, map_zero, sub_zero]
      exact isUnit_coe_toPowerSeries φ

private theorem val_diffUnit (φ : FormalCoordinate R) : (diffUnit φ : R⸨X⸩⟦X⟧) =
    PowerSeries.C (φ.toPowerSeries : R⸨X⸩) - PowerSeries.map HahnSeries.C φ.toPowerSeries :=
  IsUnit.unit_spec _

/-- The residues of `f(z) g(w) (φ(z) - φ(w))ⁿ A(z) B(w) v`, by the binomial expansion. -/
private theorem iterRes_mul_diffUnit_zpow (φ : FormalCoordinate R) {A B : VertexOperator R V}
    {v : V} {Q K : ℕ} (hQ : ∀ q : ℤ, Q ≤ q → (B[[q]]) v = 0) (hK : Q ≤ K) (f : R⸨X⸩) (g : R⟦X⟧)
    (n : ℤ) :
    iterRes A B v Q (PowerSeries.C f * PowerSeries.map HahnSeries.C g *
        ((diffUnit φ ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧)) =
      ∑ i ∈ range K, ((-1) ^ i * Ring.choose n i : ℤ) •
        smear (f * substAlgEquiv φ (single (n - i) 1)) A
          (smear ((g : R⸨X⸩) * substAlgEquiv φ (single (i : ℤ) 1)) B v) := by
  let a : R⸨X⸩⟦X⟧ˣ := Units.map (PowerSeries.C (R := R⸨X⸩)).toMonoidHom
    (isUnit_coe_toPowerSeries φ).unit
  have ha (k : ℤ) : ((a ^ k : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧) =
      PowerSeries.C (substAlgEquiv φ (single k 1)) := by
    rw [substAlgEquiv_single, map_one, one_mul, ← map_zpow, Units.coe_map]
    simp
  obtain ⟨r, hr⟩ := Units.pow_dvd_zpow_sub_sum_ringChoose a (diffUnit φ)
    (b := PowerSeries.map HahnSeries.C φ.toPowerSeries) (by simp [a, val_diffUnit]) K n
  rw [sub_eq_iff_eq_add'] at hr
  -- The remainder is divisible by `φ(w)ᴷ`, hence by `wᴷ`.
  have hrem : iterRes A B v Q (PowerSeries.C f * PowerSeries.map HahnSeries.C g *
      (PowerSeries.map HahnSeries.C φ.toPowerSeries ^ K * r)) = 0 := by
    rw [φ.toPowerSeries_eq_X_mul, map_mul (PowerSeries.map _), PowerSeries.map_X, mul_pow,
      mul_assoc (PowerSeries.X ^ K), mul_left_comm, iterRes_X_pow_mul A B v hK]
  rw [hr, mul_add, map_add, hrem, add_zero, mul_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hi : ((g * φ.toPowerSeries ^ i : R⟦X⟧) : R⸨X⸩) =
      (g : R⸨X⸩) * substAlgEquiv φ (single (i : ℤ) 1) := by
    rw [PowerSeries.coe_mul, PowerSeries.coe_pow, ← substAlgEquiv_single_one, ← map_pow,
      single_pow, one_pow, nsmul_one]
  rw [mul_smul_comm, map_zsmul, ha, ← map_pow, mul_mul_mul_comm, ← map_mul, ← map_mul,
    iterRes_C_mul_map hQ, hi]

/-- The difference of the residues of `F(z, w) (z - w)ⁿ A(z) B(w) v`, expanded in `|z| > |w|`, and
of `F(z, w) (z - w)ⁿ B(w) A(z) v`, expanded in `|w| > |z|`. Here `z` is the outer variable of `F`.
-/
private def borcherdsRes (A B : VertexOperator R V) (v : V) (Q : ℕ) (n : ℤ) (F : R⟦X⟧⟦X⟧) : V :=
  iterRes A B v Q (toIter (PowerSeries.swap F) * ((diffUnit 1 ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧)) -
    n.negOnePow • iterRes B A v Q (toIter F * ((diffUnit 1 ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧))

private theorem borcherdsRes_add (A B : VertexOperator R V) (v : V) (Q : ℕ) (n : ℤ)
    (F G : R⟦X⟧⟦X⟧) :
    borcherdsRes A B v Q n (F + G) = borcherdsRes A B v Q n F + borcherdsRes A B v Q n G := by
  simp only [borcherdsRes, map_add, add_mul, smul_add]
  abel

private theorem toIter_map_C (g : R⟦X⟧) :
    toIter (PowerSeries.map PowerSeries.C g) = PowerSeries.map HahnSeries.C g := by
  ext1 k
  simp

private theorem toIter_C (g : R⟦X⟧) : toIter (PowerSeries.C g) = PowerSeries.C (g : R⸨X⸩) :=
  PowerSeries.map_C ..

/-- Multiplying `F` by `z - w` raises the exponent `n`. -/
private theorem borcherdsRes_X_sub_C_mul (A B : VertexOperator R V) (v : V) (Q : ℕ) (n : ℤ)
    (F : R⟦X⟧⟦X⟧) : borcherdsRes A B v Q n ((PowerSeries.X - PowerSeries.C PowerSeries.X) * F) =
      borcherdsRes A B v Q (n + 1) F := by
  have h₁ : toIter (PowerSeries.swap (PowerSeries.X - PowerSeries.C PowerSeries.X)) =
      ((diffUnit 1 : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧) := by
    rw [map_sub, PowerSeries.swap_X, PowerSeries.swap_C, map_sub, toIter_C, toIter_map_C,
      val_diffUnit, FormalCoordinate.toPowerSeries_one]
  have h₂ : toIter (PowerSeries.X - PowerSeries.C PowerSeries.X) =
      -((diffUnit 1 : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧) := by
    rw [map_sub, toIter_C, val_diffUnit, FormalCoordinate.toPowerSeries_one, PowerSeries.map_X,
      PowerSeries.map_X, neg_sub]
  have h₃ : ((diffUnit 1 ^ (n + 1) : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧) =
      (diffUnit (1 : FormalCoordinate R) : R⸨X⸩⟦X⟧) * ((diffUnit 1 ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧) := by
    rw [← Units.val_mul, ← zpow_one_add, add_comm]
  have h₄ : toIter (PowerSeries.swap ((PowerSeries.X - PowerSeries.C PowerSeries.X) * F)) *
      ((diffUnit 1 ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧) =
        toIter (PowerSeries.swap F) * ((diffUnit 1 ^ (n + 1) : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧) := by
    rw [map_mul PowerSeries.swap, map_mul toIter, h₁, h₃]
    ring
  have h₅ : toIter ((PowerSeries.X - PowerSeries.C PowerSeries.X) * F) *
      ((diffUnit 1 ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧) =
        -(toIter F * ((diffUnit 1 ^ (n + 1) : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧)) := by
    rw [map_mul toIter, h₂, h₃]
    ring
  rw [borcherdsRes, borcherdsRes, h₄, h₅, map_neg, Int.negOnePow_succ, smul_neg, Units.neg_smul]

/-- If the residues vanish on functions of `w` for all exponents at least `n`, they vanish on the
monomials in `z`. -/
private theorem borcherdsRes_C_mul_X_pow {A B : VertexOperator R V} {v : V} {Q : ℕ} {n : ℤ}
    (h : ∀ m, n ≤ m → ∀ g : R⟦X⟧, borcherdsRes A B v Q m (PowerSeries.C g) = 0)
    (g : R⟦X⟧) (p : ℕ) : borcherdsRes A B v Q n (PowerSeries.C g * PowerSeries.X ^ p) = 0 := by
  induction p generalizing n g with
  | zero => rw [pow_zero, mul_one, h n le_rfl]
  | succ p ih =>
    have hp : PowerSeries.C g * (PowerSeries.X : R⟦X⟧⟦X⟧) ^ (p + 1) =
        (PowerSeries.X - PowerSeries.C PowerSeries.X) * (PowerSeries.C g * PowerSeries.X ^ p) +
          PowerSeries.C (PowerSeries.X * g) * PowerSeries.X ^ p := by
      rw [map_mul]; ring
    rw [hp, borcherdsRes_add, borcherdsRes_X_sub_C_mul, ih h, add_zero]
    exact ih (fun m hm ↦ h m (by omega)) g

/-- If the residues vanish on functions of `w` for all exponents at least `n`, they vanish. -/
private theorem borcherdsRes_eq_zero {A B : VertexOperator R V} {v : V} {Q : ℕ} {n : ℤ}
    (h : ∀ m, n ≤ m → ∀ g : R⟦X⟧, borcherdsRes A B v Q m (PowerSeries.C g) = 0)
    (F : R⟦X⟧⟦X⟧) : borcherdsRes A B v Q n F = 0 := by
  obtain ⟨P, hP⟩ := exists_iterRes_C_single_mul_eq_zero A B v Q
    ((diffUnit 1 ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧)
  -- High powers of `z` do not contribute, and the remaining part is a polynomial in `z`.
  have hX (G : R⟦X⟧⟦X⟧) : borcherdsRes A B v Q n (PowerSeries.X ^ (P + Q) * G) = 0 := by
    have hs : toIter (PowerSeries.swap (PowerSeries.X ^ P : R⟦X⟧⟦X⟧)) =
        PowerSeries.C (single (P : ℤ) 1) := by
      rw [map_pow, PowerSeries.swap_X, map_pow, toIter_C, ← map_pow, PowerSeries.coe_X, single_pow,
        one_pow, nsmul_one]
    have hAB : iterRes A B v Q (toIter (PowerSeries.swap (PowerSeries.X ^ (P + Q) * G)) *
        ((diffUnit 1 ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧)) = 0 := by
      rw [pow_add, mul_assoc, map_mul PowerSeries.swap, map_mul toIter, hs, hP]
    have hBA : iterRes B A v Q (toIter (PowerSeries.X ^ (P + Q) * G) *
        ((diffUnit 1 ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧)) = 0 := by
      rw [map_mul toIter, map_pow toIter, PowerSeries.map_X, mul_assoc,
        iterRes_X_pow_mul B A v (Nat.le_add_left Q P)]
    rw [borcherdsRes, hAB, hBA, smul_zero, sub_zero]
  have hpoly (p : Polynomial R⟦X⟧) : borcherdsRes A B v Q n (p : R⟦X⟧⟦X⟧) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.coe_add, borcherdsRes_add, hp, hq, add_zero]
    | monomial p g =>
      rw [Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow,
        borcherdsRes_C_mul_X_pow h]
  rw [PowerSeries.eq_X_pow_mul_shift_add_trunc (P + Q) F, borcherdsRes_add, hX, zero_add, hpoly]

/-- **Residues and the diagonal.** The residue of `F(z, w) (z - w)ⁿ` against the two fields is
determined by the Taylor expansion of `F` along the diagonal. -/
private theorem borcherdsRes_eq_sum {A B : VertexOperator R V} {v : V} {Q J : ℕ}
    (hC : ∀ m (g : R⟦X⟧), borcherdsRes A B v Q m (PowerSeries.C g) =
      smear (g : R⸨X⸩) (nthProduct m A B) v) {n : ℤ}
    (hJ : ∀ m, n + J ≤ m → nthProduct m A B = 0) (F : R⟦X⟧⟦X⟧) :
    borcherdsRes A B v Q n F = ∑ j ∈ range J,
      smear ((PowerSeries.coeff j (PowerSeries.diagonalTaylor F) : R⟦X⟧) : R⸨X⸩)
        (nthProduct (n + j) A B) v := by
  induction J generalizing n F with
  | zero =>
    rw [range_zero, sum_empty]
    exact borcherdsRes_eq_zero (fun m hm g ↦ by simp [hC, hJ m (by simpa using hm)]) F
  | succ J ih =>
    obtain ⟨G, hG⟩ : ∃ G, PowerSeries.diagonalTaylor F = PowerSeries.C
        (PowerSeries.coeff 0 (PowerSeries.diagonalTaylor F)) +
          PowerSeries.X * PowerSeries.diagonalTaylor G := by
      refine ⟨PowerSeries.diagonalTaylor.symm (PowerSeries.mk fun n ↦
        PowerSeries.coeff (n + 1) (PowerSeries.diagonalTaylor F)), ?_⟩
      rw [RingEquiv.apply_symm_apply, add_comm]
      simpa using PowerSeries.eq_X_mul_shift_add_const (PowerSeries.diagonalTaylor F)
    have hF : F = PowerSeries.C (PowerSeries.coeff 0 (PowerSeries.diagonalTaylor F)) +
        (PowerSeries.X - PowerSeries.C PowerSeries.X) * G := by
      apply (PowerSeries.diagonalTaylor (R := R)).injective
      rw [map_add, map_mul, map_sub, PowerSeries.diagonalTaylor_C, PowerSeries.diagonalTaylor_C,
        PowerSeries.diagonalTaylor_X, add_sub_cancel_right]
      exact hG
    have hcoeff (j : ℕ) : PowerSeries.coeff (j + 1) (PowerSeries.diagonalTaylor F) =
        PowerSeries.coeff j (PowerSeries.diagonalTaylor G) := by
      rw [hG, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C,
        ite_eq_right (Nat.succ_ne_zero j), zero_add]
    rw [sum_range_succ', Nat.cast_zero, add_zero, ← hC n]
    conv_lhs => rw [hF, borcherdsRes_add, borcherdsRes_X_sub_C_mul,
      ih (n := n + 1) (fun m hm ↦ hJ m (by push_cast; omega)) G]
    rw [add_comm]
    simp only [hcoeff, Nat.cast_succ, ← add_assoc, add_right_comm n 1]

/-- The zeroth mode of a product of transformed fields, as a difference of residues. -/
private theorem ncoeff_zero_nthProduct_coordinateChange (φ : FormalCoordinate R)
    {A B : VertexOperator R V} {v : V} {Q : ℕ} (hA : ∀ q : ℤ, Q ≤ q → (A[[q]]) v = 0)
    (hB : ∀ q : ℤ, Q ≤ q → (B[[q]]) v = 0) (n : ℤ) (g : R⟦X⟧) :
    ((nthProduct n (coordinateChange φ A) (coordinateChange φ ((g : R⸨X⸩) • B)))[[0]]) v =
      iterRes A B v Q (PowerSeries.map HahnSeries.C g *
          ((diffUnit φ ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧)) -
        n.negOnePow • iterRes B A v Q (PowerSeries.C (g : R⸨X⸩) *
          ((diffUnit φ ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧)) := by
  have h₁ := iterRes_mul_diffUnit_zpow φ (A := A) hB le_rfl 1 g n
  have h₂ := iterRes_mul_diffUnit_zpow φ (A := B) hA le_rfl (g : R⸨X⸩) 1 n
  simp only [map_one, one_mul, mul_one] at h₁ h₂
  rw [h₁, h₂, ncoeff_nthProduct_apply_eq_sum n _ _ 0 v (K := Q) (fun i hi ↦ ?_) fun i hi ↦ ?_,
    smul_sum, ← sum_sub_distrib]
  · refine sum_congr rfl fun i _ ↦ ?_
    simp only [ncoeff_coordinateChange, smear_smul, zero_add, add_zero, mul_smul, smul_sub,
      Units.smul_def, mul_comm _ (g : R⸨X⸩)]
    rw [smul_comm (n.negOnePow : ℤ), smul_comm (n.negOnePow : ℤ)]
  · rw [ncoeff_coordinateChange]
    exact smear_apply_eq_zero (lattice_antitone (by omega)
      (substAlgEquiv_single_mem_lattice φ i 1)) hA
  · rw [ncoeff_coordinateChange, smear_smul]
    refine smear_apply_eq_zero (lattice_antitone (show (Q : ℤ) ≤ i + 0 by omega) ?_) hB
    rw [zero_add]
    exact mul_mem_lattice (substAlgEquiv_single_mem_lattice φ i 1)
      (coe_powerSeries_mem_lattice_zero g)

/-- Integer powers of a factorization of the unit `φ(z) - φ(w)` through `z - w`. -/
private theorem diffUnit_zpow_eq {φ : FormalCoordinate R} {U : R⟦X⟧⟦X⟧ˣ}
    (ρ : R⟦X⟧⟦X⟧ →+* R⸨X⸩⟦X⟧) (h : (diffUnit φ : R⸨X⸩⟦X⟧) = (diffUnit 1 : R⸨X⸩⟦X⟧ˣ) * ρ U) (n : ℤ) :
    ((diffUnit φ ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧) =
      ρ ((U ^ n : R⟦X⟧⟦X⟧ˣ) : R⟦X⟧⟦X⟧) * ((diffUnit 1 ^ n : R⸨X⸩⟦X⟧ˣ) : R⸨X⸩⟦X⟧) := by
  have hU : diffUnit φ = Units.map ρ.toMonoidHom U * diffUnit 1 :=
    Units.ext (by rw [h, mul_comm]; simp)
  rw [hU, mul_zpow, ← map_zpow]
  simp [-map_zpow]

/-- The coefficients of the powers of the recentred coordinate. -/
private theorem coe_coeff_recenter {φ : FormalCoordinate R} {U : R⟦X⟧⟦X⟧ˣ}
    (hφ : φ.recenter.toPowerSeries = PowerSeries.X * PowerSeries.diagonalTaylor (U : R⟦X⟧⟦X⟧))
    (n : ℤ) (j : ℕ) : (substAlgEquiv φ.recenter (single n 1)).coeff (n + j) =
      PowerSeries.coeff j (PowerSeries.diagonalTaylor ((U ^ n : R⟦X⟧⟦X⟧ˣ) : R⟦X⟧⟦X⟧)) := by
  rw [substAlgEquiv_single_of_eq_X_mul φ.recenter
    (v := Units.map (PowerSeries.diagonalTaylor (R := R)).toMonoidHom U) (by simpa using hφ),
    ← map_zpow, add_comm, coeff_single_mul_add, one_mul, _root_.LaurentSeries.coeff_coe_powerSeries]
  simp [-map_zpow]

/-- **Products of transformed fields.** If `φ_w(t)ⁿ = ∑ⱼ cⱼ(w) tⁿ⁺ʲ` for the recentred coordinate
`φ_w(t) = φ(w + t) - φ(w)`, then `(φ*A)₍ₙ₎ (φ*B) = ∑ⱼ φ*(cⱼ(w) A₍ₙ₊ⱼ₎ B)`. The sum is finite since
the products `A₍ₘ₎ B` are assumed to vanish for `m ≥ n + J`. -/
theorem nthProduct_coordinateChange (φ : FormalCoordinate R) {A B : VertexOperator R V} {n : ℤ}
    {J : ℕ} (hJ : ∀ m, n + J ≤ m → nthProduct m A B = 0) :
    nthProduct n (coordinateChange φ A) (coordinateChange φ B) =
      ∑ j ∈ range J, coordinateChange φ
        (((substAlgEquiv φ.recenter (single n 1)).coeff (n + j) : R⸨X⸩) •
          nthProduct (n + j) A B) := by
  refine ext_ncoeff fun m ↦ LinearMap.ext fun v ↦ ?_
  set B' := substAlgEquiv φ (single m 1) • B with hB'
  obtain ⟨Q₁, h₁⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q₂, h₂⟩ := B'.exists_forall_ncoeff_apply_eq_zero v
  have hA (q : ℤ) (hq : ((Q₁ + Q₂ : ℕ) : ℤ) ≤ q) : (A[[q]]) v = 0 := h₁ q (by omega)
  have hB (q : ℤ) (hq : ((Q₁ + Q₂ : ℕ) : ℤ) ≤ q) : (B'[[q]]) v = 0 := h₂ q (by omega)
  let U : R⟦X⟧⟦X⟧ˣ := (PowerSeries.isUnit_dividedDifference φ.isUnit_coeff_one).unit
  have hU : PowerSeries.map PowerSeries.C φ.toPowerSeries - PowerSeries.C φ.toPowerSeries =
      (PowerSeries.X - PowerSeries.C PowerSeries.X) * (U : R⟦X⟧⟦X⟧) := by
    rw [IsUnit.unit_spec, ← neg_sub, ← PowerSeries.C_X_sub_X_mul_dividedDifference, ← neg_mul,
      neg_sub]
  have hφ : φ.recenter.toPowerSeries =
      PowerSeries.X * PowerSeries.diagonalTaylor (U : R⟦X⟧⟦X⟧) := by
    rw [IsUnit.unit_spec, φ.toPowerSeries_recenter_eq_X_mul]
  have key := ncoeff_zero_nthProduct_coordinateChange φ hA hB n 1
  simp only [one_smul, map_one, one_mul] at key
  have hC (m : ℤ) (g : R⟦X⟧) : borcherdsRes A B' v (Q₁ + Q₂) m (PowerSeries.C g) =
      smear (g : R⸨X⸩) (nthProduct m A B') v := by
    have := ncoeff_zero_nthProduct_coordinateChange 1 hA hB m g
    rw [coordinateChange_one, coordinateChange_one, nthProduct_smul_right, ← smear_apply] at this
    rw [this, borcherdsRes, PowerSeries.swap_C, toIter_map_C, toIter_C]
  have hres := borcherdsRes_eq_sum hC (n := n) (J := J) (fun m hm ↦ by
    rw [hB', nthProduct_smul_right, hJ m hm, smul_zero]) ((U ^ n : R⟦X⟧⟦X⟧ˣ) : R⟦X⟧⟦X⟧)
  -- The unit `φ(z) - φ(w)` is `(z - w) U(z, w)`, in both expansions.
  have hd₁ : (diffUnit φ : R⸨X⸩⟦X⟧) =
      (diffUnit 1 : R⸨X⸩⟦X⟧ˣ) * (toIter.comp PowerSeries.swap) (U : R⟦X⟧⟦X⟧) := by
    have h := congrArg (toIter.comp PowerSeries.swap) hU
    simpa [val_diffUnit, toIter_map_C, toIter_C] using h
  have hd₂ : (diffUnit φ : R⸨X⸩⟦X⟧) = (diffUnit 1 : R⸨X⸩⟦X⟧ˣ) * toIter (U : R⟦X⟧⟦X⟧) := by
    have h := congrArg (fun F ↦ -toIter F) hU
    simpa [val_diffUnit, toIter_map_C, toIter_C, ← neg_mul] using h
  rw [borcherdsRes, ← RingHom.comp_apply, ← diffUnit_zpow_eq _ hd₁, ← diffUnit_zpow_eq _ hd₂]
    at hres
  rw [hres, hB', coordinateChange_smul, nthProduct_smul_right, ncoeff_single_smul, one_smul,
    zero_add] at key
  rw [key, map_sum, Finset.sum_apply, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [ncoeff_coordinateChange, smear_smul, nthProduct_smul_right, smear_smul, mul_comm,
    coe_coeff_recenter hφ]

/-- **The highest product of transformed fields.** If `A₍ₘ₎ B = 0` for all `m > n`, then
`(φ*A)₍ₙ₎ (φ*B) = φ*((φ')ⁿ A₍ₙ₎ B)`. -/
theorem nthProduct_coordinateChange_of_forall_lt (φ : FormalCoordinate R)
    {A B : VertexOperator R V} {n : ℤ} (h : ∀ m, n < m → nthProduct m A B = 0) :
    nthProduct n (coordinateChange φ A) (coordinateChange φ B) =
      coordinateChange φ (((φ.derivativeUnit ^ n : R⸨X⸩ˣ) : R⸨X⸩) • nthProduct n A B) := by
  have hu : φ.derivativeUnit ^ n =
      Units.map (ofPowerSeries ℤ R : R⟦X⟧ →* R⸨X⸩) (φ.recenter.linearCoeff ^ n) := by
    rw [φ.derivativeUnit_eq_map φ.val_linearCoeff_recenter, map_zpow]
  rw [nthProduct_coordinateChange φ (J := 1) fun m hm ↦ h m (by omega), sum_range_one,
    Nat.cast_zero, add_zero, coeff_substAlgEquiv_single_self, one_mul, hu,
    Units.coe_map, MonoidHom.coe_ofClass]

end Product

end VertexOperator
