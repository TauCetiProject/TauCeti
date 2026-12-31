/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Equiv
public import TauCeti.LinearAlgebra.Dimension.Tower

/-!
# The order filtration of a function field at a place

A place `P` of `F / k` filters `F` by the order of vanishing at `P`: for an integer `a`, zero
together with the nonzero functions satisfying `ord_P z ≥ a` forms the `k`-subspace

`𝔪_P^a = {z ∈ F | v_P z ≤ exp (-a)}`

of `F`, decreasing in `a`.  At `a = 0` its membership condition is `v_P z ≤ 1`, that of the
valuation ring `𝒪_P`, and at `a = 1` it is `v_P z < 1`, that of the maximal ideal `𝔪_P` of `𝒪_P`.
For negative `a` it is the fractional ideal of functions with a pole of order at most `-a`, so the
whole filtration lives inside `F` and no completion is taken.

This file constructs that filtration and computes its successive quotients.  Multiplication by a
function of order `-a` identifies `𝔪_P^a / 𝔪_P^(a + 1)` with the residue field `F_P`
(`TauCeti.Place.filtrationQuotientEquivResidueField`), and iterating this along the tower gives
the dimension formula

`dim_k (𝔪_P^a / 𝔪_P^b) = (b - a) · deg P`  for  `a ≤ b`

(`TauCeti.Place.finrank_quotient_filtration`).  This is the local half of the local-to-global
engine of Stichtenoth's Section I.5: the global half identifies the quotient `A_F(E) / A_F(D)`
of two members of the divisor filtration of the repartition space with a finite direct sum of
these local quotients, and so computes `dim_k (A_F(E) / A_F(D)) = deg E - deg D`.

## Main definitions

* `TauCeti.Place.filtration`: the subspace `𝔪_P^a ⊆ F`.
* `TauCeti.Place.integersFiltration`: the same subspace as an `𝒪_P`-submodule of `F`.
* `TauCeti.Place.filtrationResidue`: for `s` of order `-a`, the `k`-linear evaluation
  `𝔪_P^a → F_P`, `z ↦ (s · z)(P)`.
* `TauCeti.Place.filtrationQuotientEquivResidueField`: the induced isomorphism
  `𝔪_P^a / 𝔪_P^(a + 1) ≃ₗ[k] F_P`.

## Main results

* `TauCeti.Place.rank_quotient_filtration_add_one`: one step of the filtration has the rank of the
  residue field.
* `TauCeti.Place.forall_mem_filtration_iff_mul_mem_iff`: multiplication by `s ≠ 0` identifies
  `𝔪_P^a` with `𝔪_P^b` exactly when `ord_P s = b - a`.
* `TauCeti.Place.exists_ne_zero_coe_filtration_eq_preimage`: each step of the filtration is a
  rescaled valuation ring.
* `TauCeti.Place.mem_maximalIdeal_pow_iff_coe_mem_filtration`: the positive part of the place
  filtration is the maximal-ideal filtration of the valuation ring.
* `TauCeti.Place.finrank_quotient_filtration_add` and
  `TauCeti.Place.finrank_quotient_filtration`: `dim_k (𝔪_P^a / 𝔪_P^b) = (b - a) · deg P`, in the
  form indexed by `b = a + n` with `n : ℕ` and in the integer form.
* `TauCeti.Place.finiteDimensional_quotient_filtration`: those quotients are finite-dimensional
  as soon as the residue field is, which for a function field is
  `TauCeti.Place.finiteDimensional_residueField`.
* `TauCeti.Place.apply_mem_filtration_equivOfRingEquiv_iff`: a semilinear field isomorphism
  identifies the order filtrations at a place and at its transport.

## Implementation notes

Membership is stated multiplicatively, as `v_P z ≤ exp (-a)`, and not in the unguarded additive form
`ord_P z ≥ a`, which the junk value `ord_P 0 = 0` would get wrong at `a > 0`: the additive
carrier would not contain `0` at positive `a` and so would not be a subspace.  This is the
convention of `TauCeti.riemannRochSpace` and `TauCeti.adeleFiltration`, of which this filtration
is the one-place shadow; `TauCeti.Place.mem_filtration_iff_le_ord` is the additive form, guarded
by `z ≠ 0`.

The relative quotients are spelled `↥(P.filtration a) ⧸ (P.filtration b).submoduleOf
(P.filtration a)`, using Mathlib's `Submodule.submoduleOf` for the trace of the smaller subspace
on the larger one.  The dimension formula is proved first as a statement about
`Module.rank`, where it needs no finiteness hypothesis at all, and then transported to
`Module.finrank` through `Cardinal.toNat_mul`; it therefore holds unconditionally, both sides
being zero when the residue field is infinite-dimensional over `k`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections I.1 and I.5.
-/

public section

open scoped WithZero

namespace TauCeti

namespace Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### The filtration -/

/-- The subspace `𝔪_P^a` whose nonzero elements are the functions satisfying `ord_P z ≥ a`
at `P`, for `a` an arbitrary integer: for `a ≤ 0` it is the space of functions with a pole of
order at most `-a` at `P`, and for `a > 0` the `a`-th power of the maximal ideal of `𝒪_P`.

The defining condition is the multiplicative `v_P z ≤ exp (-a)`, which is junk-free at `z = 0`;
`TauCeti.Place.mem_filtration_iff_le_ord` is the additive form. -/
noncomputable def filtration (P : Place k F) (a : ℤ) : Submodule k F :=
  letI : Algebra k P.valuation.integer :=
    ((algebraMap k F).codRestrict P.valuation.integer
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one P.valuation)).toAlgebra
  letI : IsScalarTower k P.valuation.integer F := .of_algebraMap_eq fun _ ↦ rfl
  (P.valuation.leSubmodule (WithZero.exp (-a))).restrictScalars k

variable (P : Place k F)

/-- Membership in `𝔪_P^a`, unfolded. -/
@[simp]
theorem mem_filtration_iff {a : ℤ} {z : F} :
    z ∈ P.filtration a ↔ P.valuation z ≤ WithZero.exp (-a) :=
  (Iff.rfl)

/-- The additive form of membership in `𝔪_P^a`.  The nonvanishing hypothesis guards the junk
value `ord_P 0 = 0`: the zero function lies in `𝔪_P^a` for every `a`, whereas the inequality
`a ≤ ord_P 0` fails precisely when `a > 0`. -/
theorem mem_filtration_iff_le_ord {a : ℤ} {z : F} (hz : z ≠ 0) :
    z ∈ P.filtration a ↔ a ≤ P.ord z := by
  rw [mem_filtration_iff, P.valuation_eq_exp_neg_ord hz, WithZero.exp_le_exp]
  omega

/-- `𝔪_P^0` is the valuation ring of `P`. -/
theorem mem_filtration_zero_iff {z : F} : z ∈ P.filtration 0 ↔ z ∈ P.integers := by
  simp [mem_integers_iff]

/-- Membership in `𝔪_P^1` is the maximal-ideal condition `v_P z < 1`
(`TauCeti.Place.mem_maximalIdeal_iff_valuation_lt_one`): `𝔪_P^1` is the maximal ideal of `𝒪_P`,
seen inside `F`. -/
theorem mem_filtration_one_iff {z : F} : z ∈ P.filtration 1 ↔ P.valuation z < 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [P.mem_filtration_iff_le_ord hz, P.valuation_lt_one_iff_ord_pos hz]
    omega

/-- The positive part of the order filtration is the maximal-ideal filtration of the valuation
ring: an integral function belongs to `𝔪_P ^ n` exactly when its image in the function field lies
in `P.filtration n`, that is, when `v_P(x) ≤ exp (-n)`. -/
@[simp]
theorem mem_maximalIdeal_pow_iff_coe_mem_filtration (n : ℕ) (x : P.integers) :
    x ∈ IsLocalRing.maximalIdeal P.integers ^ n ↔ (x : F) ∈ P.filtration n := by
  have hint : P.valuation.Integers P.integers :=
    P.integers_def ▸ Valuation.valuationSubring.integers P.valuation
  obtain ⟨π, hπirr⟩ := IsDiscreteValuationRing.exists_irreducible P.integers
  let e : P.integers ≃+* P.valuation.valuationSubring :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring P.integers_def)
  have heπirr : Irreducible (e π) := hπirr.map e
  have hπuni : P.valuation.IsUniformizer (e π : F) :=
    Valuation.isUniformizer_of_maximalIdeal_eq_span P.valuation heπirr.maximalIdeal_eq
  have heπ : ((e π : P.valuation.valuationSubring) : F) = (π : F) :=
    RingEquiv.coe_subringCongr_apply _ π
  have hπ : P.valuation (algebraMap P.integers F π) = WithZero.exp (-1 : ℤ) := by
    rw [ValuationSubring.algebraMap_apply, ← heπ]
    simpa [Valuation.IsUniformizer.iff, P.generator_eq_exp_neg_one] using hπuni
  have hpow : x ∈ IsLocalRing.maximalIdeal P.integers ^ n ↔
      P.valuation (algebraMap P.integers F x) ≤
        P.valuation (algebraMap P.integers F π) ^ n :=
    Set.ext_iff.mp (hint.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow hπirr n) x
  rw [hpow, P.mem_filtration_iff, ValuationSubring.algebraMap_apply]
  simp only [hπ, ← WithZero.exp_nsmul]
  norm_num

/-- Two functions integral at `P` have the same value at `P` exactly when they differ by a
function of positive order: `𝔪_P^1` is the maximal ideal of `𝒪_P`, seen inside `F`. -/
theorem residue_eq_iff_sub_mem_filtration_one {y z : P.integers} :
    IsLocalRing.residue P.integers y = IsLocalRing.residue P.integers z ↔
      (y : F) - (z : F) ∈ P.filtration 1 := by
  -- Expose subtraction in the valuation subring as subtraction in its fraction field.
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    mem_maximalIdeal_iff_valuation_lt_one, ← mem_filtration_one_iff,
    show ((y - z : P.integers) : F) = (y : F) - (z : F) from rfl]

/-- The filtration decreases: vanishing to higher order is a stronger condition. -/
theorem filtration_antitone : Antitone P.filtration := fun a b hab z hz ↦
  P.mem_filtration_iff.mpr
    ((P.mem_filtration_iff.mp hz).trans (WithZero.exp_le_exp.mpr (by omega)))

/-- A function congruent modulo the `m`-th filtration to a regular function is regular. -/
theorem mem_integers_of_sub_mem_filtration {y w : F} (hy : y ∈ P.integers) {m : ℕ}
    (hw : w - y ∈ P.filtration m) : w ∈ P.integers := by
  have := add_mem (P.filtration_antitone (Nat.cast_nonneg m) hw)
    (P.mem_filtration_zero_iff.mpr hy)
  rwa [sub_add_cancel, mem_filtration_zero_iff] at this

/-- A function of order at least `a` and one of order at least `b` have a product of order at
least `a + b`. -/
theorem mul_mem_filtration {a b : ℤ} {z w : F} (hz : z ∈ P.filtration a)
    (hw : w ∈ P.filtration b) : z * w ∈ P.filtration (a + b) := by
  rw [mem_filtration_iff, map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' (P.mem_filtration_iff.mp hz) (P.mem_filtration_iff.mp hw)

/-- The step `𝔪_P^a` of the filtration of `F` at `P`, for an integer `a`, as an `𝒪_P`-submodule
of `F`. -/
noncomputable def integersFiltration (a : ℤ) : Submodule P.integers F where
  toAddSubmonoid := (P.filtration a).toAddSubmonoid
  smul_mem' s z hz := by
    have h := P.mul_mem_filtration (P.mem_filtration_zero_iff.mpr s.property) hz
    rwa [zero_add] at h

/-- `P.integersFiltration a` has the same elements as `P.filtration a`. -/
@[simp]
theorem mem_integersFiltration_iff {a : ℤ} {z : F} :
    z ∈ P.integersFiltration a ↔ z ∈ P.filtration a := (Iff.rfl)

/-- Over the constant field, `P.integersFiltration a` is the subspace `P.filtration a`. -/
@[simp]
theorem restrictScalars_integersFiltration (a : ℤ) :
    (P.integersFiltration a).restrictScalars k = P.filtration a :=
  Submodule.ext fun _ ↦ P.mem_integersFiltration_iff

/-- Multiplication by a nonzero function shifts the filtration by its order. -/
theorem mul_mem_filtration_add_ord_iff {s z : F} (hs : s ≠ 0) {a : ℤ} :
    s * z ∈ P.filtration (a + P.ord s) ↔ z ∈ P.filtration a := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [P.mem_filtration_iff_le_ord (mul_ne_zero hs hz), P.mem_filtration_iff_le_ord hz,
      P.ord_mul hs hz, add_comm a, add_le_add_iff_left]

/-- Multiplication by a nonzero function `s` maps the functions integral at `P` onto the step of the
filtration given by the order of `s`. -/
theorem mul_mem_filtration_ord_iff {s z : F} (hs : s ≠ 0) :
    s * z ∈ P.filtration (P.ord s) ↔ z ∈ P.integers := by
  simpa only [zero_add, mem_filtration_zero_iff] using P.mul_mem_filtration_add_ord_iff hs (a := 0)

/-- Multiplication by a nonzero function `s` identifies `𝔪_P^a` with `𝔪_P^b` exactly when `s` has
order `b - a`. -/
theorem forall_mem_filtration_iff_mul_mem_iff {s : F} (hs : s ≠ 0) {a b : ℤ} :
    (∀ z, z ∈ P.filtration a ↔ s * z ∈ P.filtration b) ↔ P.ord s = b - a := by
  refine ⟨fun h ↦ ?_, fun h z ↦ ?_⟩
  · obtain ⟨y, hy, hya⟩ := P.exists_ne_zero_ord_eq a
    obtain ⟨z, hz, hzb⟩ := P.exists_ne_zero_ord_eq (b - P.ord s)
    have hy' := h y
    have hz' := h z
    rw [P.mem_filtration_iff_le_ord hy, P.mem_filtration_iff_le_ord (mul_ne_zero hs hy),
      P.ord_mul hs hy] at hy'
    rw [P.mem_filtration_iff_le_ord hz, P.mem_filtration_iff_le_ord (mul_ne_zero hs hz),
      P.ord_mul hs hz] at hz'
    omega
  · rw [← P.mul_mem_filtration_add_ord_iff hs, h, add_sub_cancel]

/-- Each step `𝔪_P^a` of the filtration is a rescaled valuation ring: it is the preimage of `𝒪_P`
under multiplication by some nonzero function. -/
theorem exists_ne_zero_coe_filtration_eq_preimage (a : ℤ) :
    ∃ s : F, s ≠ 0 ∧ (P.filtration a : Set F) = (s * ·) ⁻¹' (P.integers : Set F) := by
  obtain ⟨s, hs0, hs⟩ := P.exists_ne_zero_ord_eq (0 - a)
  refine ⟨s, hs0, Set.ext fun z ↦ ?_⟩
  rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, ← mem_filtration_zero_iff]
  exact (P.forall_mem_filtration_iff_mul_mem_iff hs0).mpr hs z

/-- A finite product of functions of orders at least `a i` has order at least `∑ a i`. -/
theorem prod_mem_filtration {ι : Type*} (s : Finset ι) {a : ι → ℤ} {z : ι → F}
    (hz : ∀ i ∈ s, z i ∈ P.filtration (a i)) : ∏ i ∈ s, z i ∈ P.filtration (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact P.mul_mem_filtration (hz j (Finset.mem_insert_self j s))
      (ih fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))

/-- A function integral at `P` and congruent to `1` to order `a` stays congruent to `1` to
order `a` after being raised to a power. -/
theorem pow_sub_one_mem_filtration {a : ℤ} {u : F} (hu : u ∈ P.integers)
    (h : u - 1 ∈ P.filtration a) (n : ℕ) : u ^ n - 1 ∈ P.filtration a := by
  induction n with
  | zero =>
    rw [pow_zero, sub_self]
    exact Submodule.zero_mem (P.filtration a)
  | succ n ih =>
    -- Split the successor power difference into the induction term and `u - 1`.
    rw [show u ^ (n + 1) - 1 = u * (u ^ n - 1) + (u - 1) by ring]
    refine Submodule.add_mem _ ?_ h
    simpa using P.mul_mem_filtration (P.mem_filtration_zero_iff.mpr hu) ih

/-- A function lies in the step of the filtration cut out by its own order.  At `z = 0` this
reads `0 ∈ 𝔪_P^0`, the junk value `ord_P 0 = 0` doing no harm. -/
theorem mem_filtration_ord (z : F) : z ∈ P.filtration (P.ord z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact (P.mem_filtration_iff_le_ord hz).mpr le_rfl

/-- A finite sum of terms `c d * t ^ d` with every `d` at least `n` lies in the `n`-th
filtration step when `t` is a uniformizer. -/
theorem sum_algebraMap_mul_pow_mem_filtration {t : F} (ht : P.ord t = 1) {n : ℕ} (c : ℕ → k)
    (S : Finset ℕ) (hS : ∀ d ∈ S, n ≤ d) :
    ∑ d ∈ S, algebraMap k F (c d) * t ^ d ∈ P.filtration n := by
  apply Submodule.sum_mem
  intro d hd
  have hpow := P.mem_filtration_ord (t ^ d)
  simp only [P.ord_pow, ht, mul_one] at hpow
  have hdegree : (n : ℤ) ≤ (d : ℤ) := by exact_mod_cast hS d hd
  apply P.filtration_antitone hdegree
  have hm := P.mul_mem_filtration
    (P.mem_filtration_zero_iff.mpr (P.algebraMap_mem_integers (c d))) hpow
  simpa only [zero_add] using hm

/-! ### The successive quotients -/

section Residue

variable {P} {a : ℤ} {s : F}

/-- Multiplying a function of order at least `a` by one of order `-a` lands in the valuation
ring: the integrality behind the evaluation map `TauCeti.Place.filtrationResidue`. -/
theorem mul_mem_integers_of_mem_filtration (hs : P.ord s = -a) {z : F}
    (hz : z ∈ P.filtration a) : s * z ∈ P.integers := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  rw [P.mem_integers_iff_ord_nonneg, P.ord_mul hs0 hz0, hs]
  have := (P.mem_filtration_iff_le_ord hz0).mp hz
  omega

/-- Evaluation of `s · z` at `P`, for a fixed function `s` of order `-a`: a `k`-linear map from
`𝔪_P^a` to the residue field `F_P`, whose kernel is `𝔪_P^(a + 1)` and which is surjective.  It
is the local form of the evaluation map in Stichtenoth's proof of Lemma 1.4.8.

Defining the map needs nothing beyond `hs`; it is only its kernel and its surjectivity
(`TauCeti.Place.ker_filtrationResidue`, `TauCeti.Place.filtrationResidue_surjective`) that fail
at `s = 0`, so those carry the nonvanishing hypothesis. -/
noncomputable def filtrationResidue (hs : P.ord s = -a) :
    P.filtration a →ₗ[k] P.ResidueField where
  toFun z := P.eval ⟨s * (z : F), mul_mem_integers_of_mem_filtration hs z.property⟩
  map_add' z w := by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (by push_cast; ring))
  map_smul' c z := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg _ (Subtype.ext (by push_cast [Algebra.smul_def]; ring))

@[simp]
theorem filtrationResidue_apply (hs : P.ord s = -a) (z : P.filtration a) :
    filtrationResidue hs z =
      IsLocalRing.residue P.integers
        ⟨s * (z : F), mul_mem_integers_of_mem_filtration hs z.property⟩ :=
  P.eval_apply _

/-- The evaluation `z ↦ (s · z)(P)` vanishes exactly on the next step of the filtration. -/
theorem filtrationResidue_eq_zero_iff (hs : P.ord s = -a) (hs0 : s ≠ 0) (z : P.filtration a) :
    filtrationResidue hs z = 0 ↔ (z : F) ∈ P.filtration (a + 1) := by
  rw [filtrationResidue_apply]
  rcases eq_or_ne (z : F) 0 with hz0 | hz0
  · have h0 : (⟨s * (z : F), mul_mem_integers_of_mem_filtration hs z.property⟩ : P.integers) = 0 :=
      Subtype.ext (by simp [hz0])
    rw [h0, map_zero, hz0]
    simp
  · rw [P.residue_eq_zero_iff_ord_pos (mul_ne_zero hs0 hz0), P.ord_mul hs0 hz0, hs,
      P.mem_filtration_iff_le_ord hz0]
    omega

/-- The evaluation `z ↦ (s · z)(P)` kills exactly the next step of the filtration. -/
theorem ker_filtrationResidue (hs : P.ord s = -a) (hs0 : s ≠ 0) :
    LinearMap.ker (filtrationResidue hs) =
      (P.filtration (a + 1)).submoduleOf (P.filtration a) := by
  have hmem : ∀ w : P.filtration a,
      w ∈ (P.filtration (a + 1)).submoduleOf (P.filtration a) ↔ (w : F) ∈ P.filtration (a + 1) :=
    fun _ ↦ Submodule.mem_comap
  ext z
  rw [LinearMap.mem_ker, hmem, filtrationResidue_eq_zero_iff hs hs0]

/-- Every residue is attained: `z ↦ (s · z)(P)` maps `𝔪_P^a` onto the residue field. -/
theorem filtrationResidue_surjective (hs : P.ord s = -a) (hs0 : s ≠ 0) :
    Function.Surjective (filtrationResidue hs) := by
  intro ξ
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective (R := P.integers) ξ
  have hu : s⁻¹ * (u : F) ∈ P.filtration a := by
    rcases eq_or_ne (u : F) 0 with hu0 | hu0
    · simp [hu0]
    · rw [P.mem_filtration_iff_le_ord (mul_ne_zero (inv_ne_zero hs0) hu0),
        P.ord_mul (inv_ne_zero hs0) hu0, P.ord_inv, hs]
      have := P.mem_integers_iff_ord_nonneg.mp u.property
      omega
  refine ⟨⟨s⁻¹ * (u : F), hu⟩, ?_⟩
  rw [filtrationResidue_apply]
  exact congrArg _ (Subtype.ext (by field_simp))

/-- **The local quotient of the order filtration.**  Multiplication by a function `s` of order
`-a`, followed by evaluation at `P`, identifies `𝔪_P^a / 𝔪_P^(a + 1)` with the residue field
`F_P` as `k`-vector spaces. -/
noncomputable def filtrationQuotientEquivResidueField (hs : P.ord s = -a) (hs0 : s ≠ 0) :
    (↥(P.filtration a) ⧸ (P.filtration (a + 1)).submoduleOf (P.filtration a)) ≃ₗ[k]
      P.ResidueField :=
  (Submodule.quotEquivOfEq _ _ (ker_filtrationResidue hs hs0).symm).trans
    ((filtrationResidue hs).quotKerEquivOfSurjective (filtrationResidue_surjective hs hs0))

/-- The quotient equivalence evaluates the residue of `s * z` on a representative `z`. -/
@[simp]
theorem filtrationQuotientEquivResidueField_apply_mk (hs : P.ord s = -a) (hs0 : s ≠ 0)
    (z : P.filtration a) :
    filtrationQuotientEquivResidueField hs hs0 (Submodule.Quotient.mk z) =
      IsLocalRing.residue P.integers ⟨s * (z : F), mul_mem_integers_of_mem_filtration hs z.property⟩
          := by
  simp [filtrationQuotientEquivResidueField]

end Residue

/-- One step of the order filtration has the rank of the residue field. -/
theorem rank_quotient_filtration_add_one (a : ℤ) :
    Module.rank k (↥(P.filtration a) ⧸ (P.filtration (a + 1)).submoduleOf (P.filtration a)) =
      Module.rank k P.ResidueField := by
  obtain ⟨s, hs0, hs⟩ := P.exists_ne_zero_ord_eq (-a)
  exact (filtrationQuotientEquivResidueField hs hs0).rank_eq

/-- Transport of a relative rank along an equality of indices, which lets the induction below
step from `a + (n + 1 : ℕ)` to `(a + n) + 1` without rewriting inside a quotient type. -/
private lemma rank_quotient_filtration_congr (P : Place k F) {a b b' : ℤ} (h : b = b') :
    Module.rank k (↥(P.filtration a) ⧸ (P.filtration b).submoduleOf (P.filtration a)) =
      Module.rank k (↥(P.filtration a) ⧸ (P.filtration b').submoduleOf (P.filtration a)) := by
  subst h
  rfl

/-- **The dimension of a local quotient of the order filtration**, in the form indexed by a
natural number of steps: `dim_k (𝔪_P^a / 𝔪_P^(a + n)) = n · deg P`, at the level of ranks and so
without any finiteness hypothesis on the residue field. -/
theorem rank_quotient_filtration_add (a : ℤ) (n : ℕ) :
    Module.rank k (↥(P.filtration a) ⧸ (P.filtration (a + n)).submoduleOf (P.filtration a)) =
      n * Module.rank k P.ResidueField := by
  induction n with
  | zero =>
    have : (P.filtration a).submoduleOf (P.filtration a) = ⊤ := Submodule.submoduleOf_self _
    simp [this]
  | succ n ih =>
    have hcast : a + ((n + 1 : ℕ) : ℤ) = a + n + 1 := by push_cast; ring
    have hpq : P.filtration (a + n + 1) ≤ P.filtration (a + n) := P.filtration_antitone (by omega)
    have hqr : P.filtration (a + n) ≤ P.filtration a := P.filtration_antitone (by omega)
    rw [rank_quotient_filtration_congr P hcast, rank_quotient_submoduleOf_tower hpq hqr,
      rank_quotient_filtration_add_one, ih]
    push_cast
    ring

/-- **The dimension of a local quotient of the order filtration** (Stichtenoth, Section I.5): the
`k`-dimension of `𝔪_P^a / 𝔪_P^(a + n)` is `n · deg P`.

Both sides are junk — zero — when the residue field is infinite-dimensional over `k`, so no
finiteness hypothesis is needed; for a function field the residue field is always
finite-dimensional (`TauCeti.Place.finiteDimensional_residueField`). -/
theorem finrank_quotient_filtration_add (a : ℤ) (n : ℕ) :
    Module.finrank k (↥(P.filtration a) ⧸ (P.filtration (a + n)).submoduleOf (P.filtration a)) =
      n * P.degree := by
  rw [Module.finrank, rank_quotient_filtration_add, Cardinal.toNat_mul, Cardinal.toNat_natCast,
    degree_eq_finrank, Module.finrank]

/-- **The dimension of a local quotient of the order filtration**, in integer form: for `a ≤ b`,
`dim_k (𝔪_P^a / 𝔪_P^b) = (b - a) · deg P`.  This is the local input of the local-to-global
engine computing `dim_k (A_F(E) / A_F(D)) = deg E - deg D` for the divisor filtration of the
repartition space. -/
theorem finrank_quotient_filtration {a b : ℤ} (hab : a ≤ b) :
    (Module.finrank k (↥(P.filtration a) ⧸ (P.filtration b).submoduleOf (P.filtration a)) : ℤ) =
      (b - a) * P.degree := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  rw [finrank_quotient_filtration_add]
  push_cast
  ring

/-- The local quotients of the order filtration are finite-dimensional as soon as the residue
field is, which for a function field is `TauCeti.Place.finiteDimensional_residueField`.  No
order relation between `a` and `b` is needed: for `b ≤ a` the quotient is trivial. -/
theorem finiteDimensional_quotient_filtration [Module.Finite k P.ResidueField] (a b : ℤ) :
    FiniteDimensional k
      (↥(P.filtration a) ⧸ (P.filtration b).submoduleOf (P.filtration a)) := by
  rcases le_or_gt a b with hab | hab
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
    refine Module.rank_lt_aleph0_iff.mp ?_
    rw [rank_quotient_filtration_add]
    exact Cardinal.mul_lt_aleph0 Cardinal.natCast_lt_aleph0
      (Module.rank_lt_aleph0_iff.mpr ‹Module.Finite k P.ResidueField›)
  · have : (P.filtration b).submoduleOf (P.filtration a) = ⊤ :=
      Submodule.submoduleOf_eq_top.mpr (P.filtration_antitone hab.le)
    rw [this]
    infer_instance

/-! ### Transport along semilinear isomorphisms -/

section Equiv

variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k' F'] (σ : k ≃+* k') (τ : F ≃+* F')
  (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c))

/-- A semilinear field isomorphism identifies the order filtrations at a place and at its
transport. -/
theorem apply_mem_filtration_equivOfRingEquiv_iff {m : ℤ} {z : F} :
    τ z ∈ (equivOfRingEquiv σ τ h P).filtration m ↔ z ∈ P.filtration m := by
  simp only [mem_filtration_iff, valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply]

end Equiv

end Place

end TauCeti
