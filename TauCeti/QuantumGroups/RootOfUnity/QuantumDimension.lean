/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Symmetrizer
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Basic

/-!
# The quantum Weyl dimension

Let `P` be a reduced root datum of finite type, a root pairing over `ℤ` with a base `b`, weight
lattice `M` and Weyl character `χ(λ) ∈ ℤ[M]` (`RootPairing.weylCharacter`), and let `d` be a
family of positive integers, one for each root, playing the role of the half square lengths
`d_β = (β, β)/2` of a `W`-invariant form `(-, -)` with `(β, x) = d_β ⟨x, β^∨⟩`. For a weight `μ`
put `(2ρ, μ) = ∑_{β > 0} d_β ⟨μ, β^∨⟩` (`RootPairing.twoRhoPairing`), an integer even though `ρ`
need not be a weight, and for a weight `λ` and a root `β` put
`(λ + ρ, β) = d_β (⟨λ, β^∨⟩ + ht β^∨)` (`RootPairing.shiftedPairing`), using `⟨ρ, β^∨⟩ = ht β^∨`.

The **quantum Weyl dimension** of `λ` is the Laurent polynomial
`d_λ(v) = ∑_μ χ(λ)_μ v^{(2ρ, μ)} ∈ ℤ[v, v⁻¹]` (`RootPairing.qWeylDimension`), the specialization
of the Weyl character along `e^μ ↦ v^{(2ρ, μ)}`. It is defined for every weight `λ`, dominant or
not. For `λ` in the fundamental alcove and `q` a root of unity of suitable order, its values
`d_λ(q)` are the quantum dimensions of the simple objects of the semisimplified category of
tilting modules over the quantum group (Sawin). For other `λ`, `d_λ(q)` is `±d_{λ'}(q)` for a
weight `λ'` in the alcove, or `0` when `λ` lies on a wall for the dot action of the affine Weyl
group. That `d_λ(q)` is alternating for this action and vanishes on the walls is proved, when `ρ`
lies on no wall, in `TauCeti/QuantumGroups/RootOfUnity/QuantumDimension/AffineWeyl.lean`.

The **quantum Weyl dimension formula** computes it as a product over the positive roots:

`d_λ(v) ∏_{β > 0} [(ρ, β)]_v = ∏_{β > 0} [(λ + ρ, β)]_v`

(`RootPairing.qWeylDimension_mul_qWeylNumerator_zero`), where `[n]_v` is the quantum integer
`TauCeti.laurentQuantumInteger`. Since `[d n]_v = [d]_v [n]_{v^d}`, the quotient of the two
products, in the field of fractions, is `∏_{β > 0} [⟨λ + ρ, β^∨⟩]_{v_β} / [⟨ρ, β^∨⟩]_{v_β}` with
`v_β = v^{d_β}`. The formula needs a form `(-, -)` on the weights with values in `ℚ` to exist (for
`SL₂` the fundamental weight has `(ϖ, ϖ) = 1/2`), though the form does not appear in its statement.

## The argument

The proof is the `q`-analogue of the derivation of Weyl's dimension formula from his character
formula (`TauCeti.sum_coeff_mul_prod_coroot'_weylVector_eq`), carried out in the group algebra
`ℤ[ℚ]` of Laurent polynomials with rational exponents, where `ρ` causes no trouble. Specialize along
`θ_y : e^μ ↦ v^{(y, μ)}` for a weight `y`.

* `v^{(y, ρ)} θ_y(Δ) = ∏_{β>0} (v^{(y, β)/2} - v^{-(y, β)/2})` for the Weyl denominator `Δ`, since
  `2ρ` is the sum of the positive roots (`RootPairing.single_mul_mapDomainRingHom_weylDenominator`).
* Applying `θ_y` to the Weyl denominator identity `J(1) = Δ`
  (`RootPairing.dotAlternatization_one`), which holds for every root datum, gives the alternating
  sum `∑_w sgn(w) v^{(y, w(2ρ))/2}` as the same product
  (`RootPairing.sum_weylSign_smul_single_eq_prod`).
* With `y = 2ρ`, the character formula `Δ χ(λ) = ∑_w sgn(w) e^{w ⬝ λ}` turns
  `v^{(2ρ, ρ)} θ_{2ρ}(Δ) θ_{2ρ}(χ(λ))` into `∑_w sgn(w) v^{(2ρ, w(2λ + 2ρ))/2}`
  (`RootPairing.single_mul_mapDomainRingHom_dotAlternatization_single`), and the
  invariance of the form (`RootPairing.apply_weylGroup_smul_of_apply_root_eq`) together with
  `w ↦ w⁻¹` makes this the alternating sum of the second point for `y = 2λ + 2ρ`.

Comparing the two products and cancelling the common factor `(v - v⁻¹)^{|Φ⁺|}` gives the formula
in `ℤ[v, v⁻¹]`.

## Main definitions

* `RootPairing.twoRhoPairing`: the integer `(2ρ, μ) = ∑_{β > 0} d_β ⟨μ, β^∨⟩`.
* `RootPairing.shiftedPairing`: the integer `(λ + ρ, β) = d_β (⟨λ, β^∨⟩ + ht β^∨)`.
* `RootPairing.qWeylNumerator`: the product `∏_{β > 0} [(λ + ρ, β)]_v`.
* `RootPairing.qWeylDimension`: the quantum Weyl dimension `d_λ(v)`.

## Main results

* `RootPairing.qWeylDimension_mul_qWeylNumerator_zero`: **the quantum Weyl dimension formula**
  `d_λ(v) ∏_{β > 0} [(ρ, β)]_v = ∏_{β > 0} [(λ + ρ, β)]_v`.
* `RootPairing.IsSymmetrizer.qWeylDimension_mul_qWeylNumerator_zero`: the same formula for a
  symmetrizer `d`, without a form in the hypotheses.
* `RootPairing.qWeylDimension_eq_iff` and `RootPairing.IsSymmetrizer.qWeylDimension_eq_iff`:
  `d_λ(v)` is the unique Laurent polynomial with this property, and
  `RootPairing.qWeylNumerator_zero_dvd`: the product formula defines a Laurent polynomial.
* `RootPairing.twoRhoPairing_eq_apply_twoWeylVector` and
  `RootPairing.shiftedPairing_eq_apply_div_two`: the two integers are the pairings `(2ρ, μ)` and
  `(2λ + 2ρ, β)/2` of the form.
* `RootPairing.qWeylDimension_zero`: `d_0(v) = 1`.
* `RootPairing.qWeylDimension_add_of_mem_corootKer`: `d_{λ + z}(v) = d_λ(v)` for a weight `z`
  killed by every coroot.
* `RootPairing.qWeylDimension_latticeDotAction`: `d_{w ⬝ λ}(v) = ε(w) d_λ(v)` for `w` in the Weyl
  group.
* `RootPairing.IsSymmetrizer.twoRhoPairing_root`: `(2ρ, β) = 2 d_β ht β^∨` for a root `β`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), for the quantum dimensions `d_λ(q)` of the simple objects.
* V. G. Kac, *Infinite dimensional Lie algebras*, 3rd ed., Cambridge University Press (1990),
  §10.10, for the specialization of the Weyl denominator identity that gives the `q`-dimension
  formula.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §24.3, for the
  specialization argument at `v = 1`.
-/

public section

noncomputable section

open AddMonoidAlgebra LaurentPolynomial TauCeti

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
  (b : P.Base) (d : ι → ℕ)

/-- **The pairing of `λ + ρ` with a root** `β`, `(λ + ρ, β) = d_β (⟨λ, β^∨⟩ + ⟨ρ, β^∨⟩)`, where
`⟨ρ, β^∨⟩` is the height of the coroot `β^∨` with respect to the simple coroots. It is an integer
even when `ρ` is not a weight. -/
def shiftedPairing (lam : M) (i : ι) : ℤ :=
  d i * (P.coroot' i lam + b.flip.height i)

theorem shiftedPairing_def (lam : M) (i : ι) :
    P.shiftedPairing b d lam i = d i * (P.coroot' i lam + b.flip.height i) :=
  (rfl)

variable [Finite ι]

/-- **The pairing with `2ρ`** of a weight `μ`, `(2ρ, μ) = ∑_{β > 0} d_β ⟨μ, β^∨⟩`, for a family `d`
of half square lengths of the roots: for a `W`-invariant form with `(β, x) = d_β ⟨x, β^∨⟩` it is the
pairing of `μ` with the sum `2ρ` of the positive roots. -/
def twoRhoPairing : M →ₗ[ℤ] ℤ :=
  ∑ i ∈ posRootsFinset P b, (d i : ℤ) • P.coroot' i

theorem twoRhoPairing_apply (x : M) :
    P.twoRhoPairing b d x = ∑ i ∈ posRootsFinset P b, (d i : ℤ) * P.coroot' i x := by
  simp [twoRhoPairing]

variable {P d} in
/-- `(2ρ, β) = 2 d_β ht β^∨` for a root `β`. In particular it is even. -/
theorem IsSymmetrizer.twoRhoPairing_root (hd : P.IsSymmetrizer d) (j : ι) :
    P.twoRhoPairing b d (P.root j) = 2 * (d j * b.flip.height j) := by
  have := b.isReduced
  have h := coroot'_twoWeylVector_eq_two_mul_height_flip P b j
  simp only [twoWeylVector_def, map_sum, root_coroot'_eq_pairing] at h
  rw [twoRhoPairing_apply, mul_left_comm, ← Int.cast_id (n := b.flip.height j), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ]
  exact hd.mul_pairingIn i j

/-- **The numerator of the quantum Weyl dimension formula**, `∏_{β > 0} [(λ + ρ, β)]_v`. -/
def qWeylNumerator (lam : M) : ℤ[T;T⁻¹] :=
  ∏ i ∈ posRootsFinset P b, laurentQuantumInteger (P.shiftedPairing b d lam i)

theorem qWeylNumerator_def (lam : M) :
    P.qWeylNumerator b d lam =
      ∏ i ∈ posRootsFinset P b, laurentQuantumInteger (P.shiftedPairing b d lam i) :=
  (rfl)

/-- **The product formula has a nonzero denominator**: `∏_{β > 0} [(ρ, β)]_v ≠ 0` when `d_β ≠ 0`
for every positive root `β`, since `(ρ, β) = d_β ht β^∨` and no coroot has height zero. -/
theorem qWeylNumerator_zero_ne_zero (hd : ∀ i ∈ posRootsFinset P b, d i ≠ 0) :
    P.qWeylNumerator b d 0 ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi' hi ↦ ?_
  have h := T_sub_T_neg_mul_laurentQuantumInteger (P.shiftedPairing b d 0 i)
  rw [hi, mul_zero, eq_comm] at h
  refine T_sub_T_ne_zero ?_ h
  have hne : P.shiftedPairing b d 0 i ≠ 0 := by
    rw [shiftedPairing_def, map_zero, zero_add]
    exact mul_ne_zero (by exact_mod_cast hd i hi') (b.flip.height_ne_zero i)
  omega

variable [P.IsReduced]

/-- **The quantum Weyl dimension** `d_λ(v) = ∑_μ χ(λ)_μ v^{(2ρ, μ)}` of a weight `λ`: the image of
the Weyl character `χ(λ)` under the specialization `e^μ ↦ v^{(2ρ, μ)}` of `ℤ[M]` to Laurent
polynomials. -/
def qWeylDimension (lam : M) : ℤ[T;T⁻¹] :=
  mapDomain (P.twoRhoPairing b d) (weylCharacter P b lam)

theorem qWeylDimension_def (lam : M) :
    P.qWeylDimension b d lam = mapDomain (P.twoRhoPairing b d) (weylCharacter P b lam) :=
  (rfl)

/-- The quantum Weyl dimension of the zero weight is `1`. -/
@[simp]
theorem qWeylDimension_zero : P.qWeylDimension b d 0 = 1 := by
  rw [qWeylDimension_def, weylCharacter_zero, mapDomain_one]

/-- **The quantum Weyl dimension only sees the pairings with the coroots**: `d_{λ + z}(v) = d_λ(v)`
for a weight `z` killed by every coroot, such as a character of a reductive group. -/
theorem qWeylDimension_add_of_mem_corootKer {z : M} (hz : z ∈ P.corootKer) (lam : M) :
    P.qWeylDimension b d (lam + z) = P.qWeylDimension b d lam := by
  have hz0 : P.twoRhoPairing b d z = 0 := by
    simp [twoRhoPairing_apply, P.mem_corootKer.mp hz]
  rw [qWeylDimension_def, qWeylDimension_def, weylCharacter_add_of_mem_corootKer P b hz,
    mapDomain_mul, mapDomain_single, hz0, ← one_def, one_mul]

/-- **The quantum Weyl dimension is alternating for the dot action of the Weyl group**, as a Laurent
polynomial: `d_{w ⬝ λ}(v) = ε(w) d_λ(v)`. -/
@[simp]
theorem qWeylDimension_latticeDotAction (w : P.weylGroup) (lam : M) :
    P.qWeylDimension b d (latticeDotAction P b w lam) =
      (weylSign P b w : ℤ) • P.qWeylDimension b d lam := by
  rw [qWeylDimension_def, qWeylDimension_def, weylCharacter_latticeDotAction]
  simpa only [AddMonoidAlgebra.mapDomainRingHom_apply, LinearMap.toAddMonoidHom_coe] using
    map_zsmul (AddMonoidAlgebra.mapDomainRingHom ℤ (P.twoRhoPairing b d).toAddMonoidHom) _ _

/-! ### The quantum Weyl dimension formula -/

section Formula

variable {d} {B : M →ₗ[ℤ] M →ₗ[ℤ] ℚ}

/-- The specialized Weyl numerator: `v^{(2ρ, 2ρ)/2} θ_{2ρ}(J(e^λ))` is the alternating sum
`∑_w sgn(w) v^{(2λ + 2ρ, w(2ρ))/2}` in `ℤ[ℚ]`. -/
private theorem single_mul_mapDomainRingHom_dotAlternatization [Fintype P.weylGroup]
    (hsymm : ∀ x y, B x y = B y x)
    (hB : ∀ i x, B (P.root i) x = d i * P.coroot' i x) (lam : M) :
    single (B (twoWeylVector P b) (twoWeylVector P b) / 2) (1 : ℤ) *
        mapDomainRingHom ℤ (B (twoWeylVector P b)).toAddMonoidHom
          (dotAlternatization P b (single lam 1)) =
      ∑ w : P.weylGroup, ((weylSign P b w : ℤ) •
        single (B ((2 : ℤ) • lam + twoWeylVector P b) (w • twoWeylVector P b) / 2) (1 : ℤ)) := by
  have h := single_mul_mapDomainRingHom_dotAlternatization_single P b
    (B (twoWeylVector P b)).toAddMonoidHom lam
  simp only [LinearMap.toAddMonoidHom_coe] at h
  rw [h]
  set σ := twoWeylVector P b
  -- reindex the alternating sum by `w ↦ w⁻¹`, which does not change the sign
  refine Fintype.sum_equiv (Equiv.inv P.weylGroup) _ _ fun w ↦ ?_
  -- move `w` across the form: `(2ρ, w y) = (w⁻¹ (2ρ), y) = (y, w⁻¹ (2ρ))`
  have hinv : B σ (w • ((2 : ℤ) • lam + σ)) = B ((2 : ℤ) • lam + σ) (w⁻¹ • σ) := by
    rw [← apply_weylGroup_smul_of_apply_root_eq (d := fun i ↦ (d i : ℚ)) hsymm
      (by simpa using hB) w⁻¹, inv_smul_smul, hsymm]
  simp only [Equiv.inv_apply, map_inv, Int.units_inv_eq_self, hinv]

/-- **`shiftedPairing` is the pairing of `λ + ρ` with a root** for the form:
`(λ + ρ, β) = (2λ + 2ρ, β)/2` for a symmetric form `B` with values in `ℚ` and
`B(β, x) = d_β ⟨x, β^∨⟩`, where `2ρ` is the sum of the positive roots. -/
theorem shiftedPairing_eq_apply_div_two (hsymm : ∀ x y, B x y = B y x)
    (hB : ∀ i x, B (P.root i) x = d i * P.coroot' i x) (lam : M) (i : ι) :
    (P.shiftedPairing b d lam i : ℚ) = B ((2 : ℤ) • lam + twoWeylVector P b) (P.root i) / 2 := by
  rw [hsymm, hB, map_add, map_zsmul, coroot'_twoWeylVector_eq_two_mul_height_flip,
    shiftedPairing_def, smul_eq_mul]
  push_cast
  ring

omit [P.IsReduced] in
/-- **`twoRhoPairing` is the pairing with `2ρ` for the form**: `(2ρ, μ) = B(2ρ, μ)` for a form `B`
with values in `ℚ` and `B(β, x) = d_β ⟨x, β^∨⟩`, where `2ρ` is the sum of the positive roots. -/
theorem twoRhoPairing_eq_apply_twoWeylVector (hB : ∀ i x, B (P.root i) x = d i * P.coroot' i x)
    (x : M) :
    (P.twoRhoPairing b d x : ℚ) = B (twoWeylVector P b) x := by
  rw [twoRhoPairing_apply, twoWeylVector_def, map_sum, LinearMap.sum_apply]
  push_cast
  exact Finset.sum_congr rfl fun i _ ↦ (hB i x).symm

/-- The inclusion `ℤ[v, v⁻¹] → ℤ[ℚ]` of Laurent polynomials into Laurent polynomials with rational
exponents. -/
private abbrev castExponent : ℤ[T;T⁻¹] →+* AddMonoidAlgebra ℤ ℚ :=
  mapDomainRingHom ℤ (Int.castAddHom ℚ)

private theorem castExponent_injective : Function.Injective castExponent := by
  intro p q h
  simp only [castExponent, mapDomainRingHom_apply] at h
  exact mapDomain_injective Int.cast_injective h

private theorem castExponent_T_sub_T_neg (n : ℤ) :
    castExponent (T n - T (-n)) = single (n : ℚ) (1 : ℤ) - single (-(n : ℚ)) 1 := by
  unfold T
  rw [map_sub, mapDomainRingHom_apply, mapDomainRingHom_apply, mapDomain_single, mapDomain_single,
    Int.coe_castAddHom, Int.cast_neg]

/-- **The quantum Weyl dimension formula, before dividing by `v - v⁻¹`**:
`d_λ(v) ∏_{β>0} (v^{(ρ, β)} - v^{-(ρ, β)}) = ∏_{β>0} (v^{(λ+ρ, β)} - v^{-(λ+ρ, β)})`. -/
private theorem qWeylDimension_mul_prod_T_sub_T_neg (hsymm : ∀ x y, B x y = B y x)
    (hB : ∀ i x, B (P.root i) x = d i * P.coroot' i x) (lam : M) :
    P.qWeylDimension b d lam * ∏ i ∈ posRootsFinset P b,
        (T (P.shiftedPairing b d 0 i) - T (-P.shiftedPairing b d 0 i)) =
      ∏ i ∈ posRootsFinset P b,
        (T (P.shiftedPairing b d lam i) - T (-P.shiftedPairing b d lam i)) := by
  have := P.finite_weylGroup_of_isCrystallographic
  let _ := Fintype.ofFinite P.weylGroup
  apply castExponent_injective
  -- the specialization along `(2ρ, -)` factors through `ℤ[v, v⁻¹]`
  have hθ : castExponent (P.qWeylDimension b d lam) =
      mapDomainRingHom ℤ (B (twoWeylVector P b)).toAddMonoidHom (weylCharacter P b lam) := by
    have hcomp : castExponent.comp (mapDomainRingHom ℤ (P.twoRhoPairing b d).toAddMonoidHom) =
        mapDomainRingHom ℤ (B (twoWeylVector P b)).toAddMonoidHom := by
      rw [← mapDomainRingHom_comp]
      congr 1
      ext x
      simp [twoRhoPairing_eq_apply_twoWeylVector P b hB]
    exact RingHom.congr_fun hcomp _
  have hfac : ∀ x : M, castExponent (∏ i ∈ posRootsFinset P b,
      (T (P.shiftedPairing b d x i) - T (-P.shiftedPairing b d x i))) =
      ∏ i ∈ posRootsFinset P b,
        (single (B ((2 : ℤ) • x + twoWeylVector P b) (P.root i) / 2) (1 : ℤ) -
        single (-(B ((2 : ℤ) • x + twoWeylVector P b) (P.root i) / 2)) 1) := fun x ↦ by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [castExponent_T_sub_T_neg, shiftedPairing_eq_apply_div_two P b hsymm hB]
  rw [map_mul, hθ, hfac, hfac, smul_zero, zero_add]
  -- compare both products with the specialized character formula
  have hden :=
    single_mul_mapDomainRingHom_weylDenominator P b (B (twoWeylVector P b)).toAddMonoidHom
  have hnum := single_mul_mapDomainRingHom_dotAlternatization P b hsymm hB lam
  have hsum := sum_weylSign_smul_single_eq_prod P b
    (B ((2 : ℤ) • lam + twoWeylVector P b)).toAddMonoidHom
  simp only [LinearMap.toAddMonoidHom_coe] at hden hsum
  rw [← weylDenominator_mul_weylCharacter, map_mul, ← mul_assoc, hden, hsum] at hnum
  rw [← hnum, mul_comm]

/-- **The quantum Weyl dimension formula**: for a family `d` of half square lengths of the roots
of a `W`-invariant form `(-, -)` on the weights with values in `ℚ`, symmetric and with
`(β, x) = d_β ⟨x, β^∨⟩`,

`d_λ(v) ∏_{β > 0} [(ρ, β)]_v = ∏_{β > 0} [(λ + ρ, β)]_v`

in `ℤ[v, v⁻¹]`, for every weight `λ`. -/
theorem qWeylDimension_mul_qWeylNumerator_zero (hsymm : ∀ x y, B x y = B y x)
    (hB : ∀ i x, B (P.root i) x = d i * P.coroot' i x) (lam : M) :
    P.qWeylDimension b d lam * P.qWeylNumerator b d 0 = P.qWeylNumerator b d lam := by
  have h := qWeylDimension_mul_prod_T_sub_T_neg P b hsymm hB lam
  -- each factor is `v^n - v^{-n} = (v - v⁻¹) [n]_v`
  have hprod : ∀ x : M, ∏ i ∈ posRootsFinset P b,
      (T (P.shiftedPairing b d x i) - T (-P.shiftedPairing b d x i)) =
        (T 1 - T (-1)) ^ (posRootsFinset P b).card * P.qWeylNumerator b d x := fun x ↦ by
    rw [qWeylNumerator_def, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (T_sub_T_neg_mul_laurentQuantumInteger _).symm
  rw [hprod, hprod, mul_left_comm] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (T_sub_T_ne_zero (by norm_num))) h

/-- **The product formula defines a Laurent polynomial**: `∏_{β > 0} [(ρ, β)]_v` divides
`∏_{β > 0} [(λ + ρ, β)]_v` in `ℤ[v, v⁻¹]`, for every weight `λ`. -/
theorem qWeylNumerator_zero_dvd (hsymm : ∀ x y, B x y = B y x)
    (hB : ∀ i x, B (P.root i) x = d i * P.coroot' i x) (lam : M) :
    P.qWeylNumerator b d 0 ∣ P.qWeylNumerator b d lam :=
  ⟨P.qWeylDimension b d lam, by rw [mul_comm, qWeylDimension_mul_qWeylNumerator_zero P b hsymm hB]⟩

/-- **The quantum Weyl dimension is the quotient of the two products**: when `d_β ≠ 0` for every
positive root `β`, `d_λ(v)` is the unique Laurent polynomial `p` with
`p ∏_{β > 0} [(ρ, β)]_v = ∏_{β > 0} [(λ + ρ, β)]_v`. -/
theorem qWeylDimension_eq_iff (hsymm : ∀ x y, B x y = B y x)
    (hB : ∀ i x, B (P.root i) x = d i * P.coroot' i x) (hd : ∀ i ∈ posRootsFinset P b, d i ≠ 0)
    {lam : M}
    {p : ℤ[T;T⁻¹]} :
    P.qWeylDimension b d lam = p ↔ p * P.qWeylNumerator b d 0 = P.qWeylNumerator b d lam := by
  refine ⟨fun h ↦ h ▸ qWeylDimension_mul_qWeylNumerator_zero P b hsymm hB lam, fun h ↦ ?_⟩
  refine mul_right_cancel₀ (P.qWeylNumerator_zero_ne_zero b d hd) ?_
  rw [h, qWeylDimension_mul_qWeylNumerator_zero P b hsymm hB]

end Formula

variable {P d} in
/-- **The quantum Weyl dimension formula for a symmetrizer**. This is
`RootPairing.qWeylDimension_mul_qWeylNumerator_zero` without a form in the hypotheses. -/
theorem IsSymmetrizer.qWeylDimension_mul_qWeylNumerator_zero [Module.Free ℤ N] [Module.Finite ℤ N]
    (hd : P.IsSymmetrizer d) (lam : M) :
    P.qWeylDimension b d lam * P.qWeylNumerator b d 0 = P.qWeylNumerator b d lam := by
  obtain ⟨B, hsymm, hB⟩ := hd.exists_bilinForm ℚ
  exact P.qWeylDimension_mul_qWeylNumerator_zero b hsymm (by simpa using hB) lam

variable {P d} in
/-- **The quantum Weyl dimension for a symmetrizer is the quotient of the two products**. This is
`RootPairing.qWeylDimension_eq_iff` without a form in the hypotheses. -/
theorem IsSymmetrizer.qWeylDimension_eq_iff [Module.Free ℤ N] [Module.Finite ℤ N]
    (hd : P.IsSymmetrizer d) {lam : M} {p : ℤ[T;T⁻¹]} :
    P.qWeylDimension b d lam = p ↔ p * P.qWeylNumerator b d 0 = P.qWeylNumerator b d lam := by
  obtain ⟨B, hsymm, hB⟩ := hd.exists_bilinForm ℚ
  exact P.qWeylDimension_eq_iff b hsymm (by simpa using hB) fun i _ ↦ (hd.pos i).ne'

end RootPairing
