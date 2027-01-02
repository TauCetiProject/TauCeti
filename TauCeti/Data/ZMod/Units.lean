/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude, Wentao Li
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.Data.ZMod.OrderOf
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import TauCeti.Data.Nat.GCD
import TauCeti.Data.ZMod.GCD
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Units and coprimality over `ZMod d`

Results connecting unit and coprimality data over `ZMod d`, independent of one another:

* `Int.isUnit_intCast_iff_gcd_eq_one` — an integer is a *unit* mod `d` exactly when it is
  coprime to `d`. Its consumers are the Atkin-Lehner and bad-prime double-coset arguments in
  `TauCeti/NumberTheory/HeckeRing/GL2/Gamma0/`, which need the `Int.gcd` form of the unit
  condition carried by membership of `Δ₀(N)`, and `Int.exists_nonneg_lt_and_dvd_mul_sub` in
  `TauCeti/Data/Int/LinearCongruence.lean`, which needs the other direction.
* `ZMod.isUnit_intCast_natAbs_iff_isCoprime`: an integer is a unit modulo the absolute
  value of an integer exactly when those integers are coprime.
* `ZMod.isCoprime_of_intCast_eq_unit` — an integer lifting a unit of `ZMod d` is coprime to `d`.
  Its consumer is the comparison of the lens space region system with the straight genus-one
  diagram in `TauCeti/LowDimTopology/Heegaard/LensSpace/StraightDiagram.lean`.
* `ZMod.isUnit_intCast_two_pow_of_odd` — an odd integer is a unit modulo every power
  of two, including the trivial modulus at exponent zero.
* `ZMod.natAbs_cast` — the absolute value of the integer cast of a residue is its `ZMod.val`, at
  every level including `0`; its consumer is the Eisenstein series lifting lemma
  `TauCeti.EisensteinSeries.nonempty_gammaSet_iff_coprime_val`.
* `IsCoprime.exists_int_lifts` — a *pair* of coprime residues mod `d` lifts to a coprime pair
  of integers. Ported from the AINTLIB `LeanModularForms` project
  (`LeanModularForms/HeckeRIngs/GLn/SL2Surjection.lean`, Chris Birkbeck); its consumers include
  `TauCeti.gamma1CuspLabel_surjective` in
  `TauCeti/NumberTheory/ModularForms/CongruenceSubgroups/Cusp/Gamma1.lean`, and
  `TauCeti.EisensteinSeries.nonempty_gammaSet_iff_isCoprime` in
  `TauCeti/NumberTheory/ModularForms/EisensteinSeries/GammaSet.lean`.
* `ZMod.map_units_neg_one_ne_one_of_injective`: injective unital maps on units distinguish
  `-1` from `1` outside moduli one and two.
* `ZMod.isCoprime_intCast_iff_coprime_gcd` — two integers are coprime modulo `d` exactly when
  their gcd is prime to `d`.
* `ZMod.comp_unitsMap_eq_comp_unitsMap_of_comp_mul_left` — a lowered unit homomorphism
  stays lowered after restricting to a multiple of its modulus.
* `ZMod.exists_unitOfCoprime_eq` — for `d ≠ 0`, every unit of `ZMod d` is `ZMod.unitOfCoprime` of a
  natural number coprime to `d`, so a statement about all units may be checked on those, and
  `ZMod.exists_odd_unitOfCoprime_eq` refines it to an odd such number. The odd form is what a
  statement about the Kronecker symbol, which agrees with the Jacobi symbol only at odd
  arguments, needs: its consumer is `DirichletCharacter.conductor_dvd_iff_forall_odd`.
* `ZMod.exists_isCoprime_mul_intCast_eq` — a unit modulo `d` lifts to an integer coprime to
  `n d`, for every `n ≠ 0`. Its consumers move a diamond label across `diag(1, n)` in
  `TauCeti/NumberTheory/HeckeRing/GL2/Gamma1/CoprimeCosets.lean` and
  `TauCeti/NumberTheory/HeckeRing/GL2/Gamma1/CoprimeMul.lean`.
* `Nat.Coprime.exists_coprime_modEq` — for `d ≠ 0`, a residue class modulo `l` prime to `l`
  contains a natural number prime to `d`: the surjectivity of `ZMod.unitsMap` read on
  representatives. Its consumer is the closure of the moduli of the powering of conjugacy classes
  under `gcd`, which identifies the outer exponent in
  `TauCeti/Algebra/Group/Conj/OuterExponent.lean`.
* `ZMod.unitOfCoprime_mul` — `ZMod.unitOfCoprime` is multiplicative in its numerator.
* `ZMod.val_mul_unitOfCoprime` — the least nonnegative representative of `c b` is `b c₀ mod d`
  for a unit `c` and the class of `b`. Its consumer is the positive smoothing of the Stickelberger
  element in `TauCeti/NumberTheory/Cyclotomic/Stickelberger/Smoothing.lean`.
* `ZMod.unitsMap_unitOfCoprime` — `ZMod.unitsMap` sends the class of `a` modulo `n` to the
  class of `a` modulo a divisor of `n`.
* `ZMod.unitsMap_neg` — `ZMod.unitsMap` commutes with negation. Its consumer is the signed
  Frobenius criterion in `TauCeti/NumberTheory/NumberField/Cyclotomic/Real/Subfield.lean`.
* `ZMod.unitOfCoprime_mem_ker_unitsMap_iff` — the class of `a` prime to `n` lies in the kernel
  of `ZMod.unitsMap` to a divisor `m` of `n` exactly when `a ≡ 1 (mod m)`. Its consumer is the
  group form of the Jacobi symbol on the class of `1` in
  `TauCeti/NumberTheory/LegendreSymbol/JacobiSymbol/ClassOfOne.lean`.
* `ZMod.eq_comp_unitsMap_of_comp_unitsMap_eq` — for `p ∣ M ∣ N' ∣ M'` with `M' ≠ 0`, a unit
  homomorphism modulo `N'` that agrees, after restriction along `ZMod.unitsMap` to level `M'`, with
  one modulo `M` lowered to `M / p` is itself lowered, to `N' / p`. Its consumers are the descent
  arguments of `TauCeti/NumberTheory/ModularForms/Newforms/Descent/`, which carry a nebentypus
  lowered modulo `M / p` along a chain of divisibilities.
* `ZMod.unitsMap_eq_inv_unitOfCoprime_of_intCast_mul_eq` and `ZMod.unitsMap_eq_one_of_intCast_eq` —
  a unit that is the class of an integer `c` with `c n ≡ 1`, respectively `c ≡ 1`, modulo a divisor
  `Q` of the modulus reduces to `ZMod.unitOfCoprime n` inverted, respectively to `1`, modulo `Q`.
  Their consumer is the diamond label of the Atkin-Lehner matrices in
  `TauCeti/NumberTheory/ModularForms/AtkinLehner/Hecke.lean`.
* `ZMod.unit_mul_eq_self_of_mem_ker_unitsMap` — a unit that reduces to `1` modulo
  `N / gcd(t, N)` fixes `t`. Its consumer is the vanishing of the Dirichlet convolution at a
  nonunit in `TauCeti/NumberTheory/DirichletCharacter/Basic.lean`.
* `ZMod.zmultiples_coe_unit_eq_top` — a unit of `ZMod d` generates `ZMod d` additively, so that
  translation by it is a single cycle; its consumer is the genus-one Heegaard diagram of a lens
  space in `TauCeti/LowDimTopology/Heegaard/LensSpace/Diagram.lean`.
* `ZMod.eq_of_cast_eq_of_coprime` — the uniqueness half of the Chinese remainder theorem: two
  residues modulo `a * b`, with `a` and `b` coprime, that agree modulo `a` and modulo `b` are
  equal. Its consumer is the cyclotomic normalization of the local Artin map in
  `TauCeti/NumberTheory/ClassFieldTheory/Local/ExplicitCyclotomicSymbol/ArtinMap.lean`.
  `ZMod.eq_one_of_unitsMap_eq_one_of_coprime` is its form for units: a unit modulo `a * b` that
  reduces to `1` modulo `a` and modulo `b` is `1`. Its consumer is the inertia argument for
  `l`-adic characters of `G_ℚ` in
  `TauCeti/NumberTheory/ClassFieldTheory/ClassFields/PadicCharacter.lean`.
* `ZMod.orderOf_unitOfCoprime_pow_sub_one` — for `q > 1` and `N > 0`, the class of `q`
  in `(ZMod (q ^ N - 1))ˣ` has exact order `N`, by `TauCeti.ZMod.orderOf_natCast_pow_sub_one`;
  the coprimality it needs is
  `Nat.coprime_pow_sub_one` from `TauCeti/Data/Nat/GCD.lean`. Its consumers are the cyclotomic
  input to global class field theory in
  `TauCeti/NumberTheory/ClassFieldTheory/Global/Cyclotomic/Input.lean` and the cyclotomic
  normalization of the local Artin map in
  `TauCeti/NumberTheory/ClassFieldTheory/Local/ExplicitCyclotomicSymbol/ArtinMap.lean`.
* `ZMod.unitOfIsCoprime_div_eq_iff` — two quotients `a / b` and `a' / b'` of integer
  units modulo `n` agree exactly when `n ∣ a b' - a' b`. Its consumer is the cusp label of
  `Γ₀(N)` in `TauCeti/NumberTheory/ModularForms/CongruenceSubgroups/Cusp/Count.lean`.
* `ZMod.mul_val_inv_modEq_one` — for `m` coprime to `n`, `(m⁻¹ : ZMod n).val` is an inverse of
  `m` modulo `n`, as a `Nat.ModEq`. Its consumer is the distribution relation for `1 - ζ` in
  `TauCeti/NumberTheory/Cyclotomic/DistributionRelation.lean`.
* `ZMod.mul_inv_eq_iff_eq_mul_of_isUnit`: for a unit `a` of `ZMod d`, `b a⁻¹ = c` exactly
  when `b = c a`. Its consumer is the moment identities of the multiplicative energy in
  `TauCeti/NumberTheory/Burgess/MultiplicativeEnergy.lean`.
* `ZMod.mem_of_pow_mem_of_odd`: a unit modulo `2 ^ (n + 1)` lies in a subgroup as soon as an
  odd power of it does, since the unit group has order `2 ^ n`. Its consumers are the dyadic
  sign arguments in `TauCeti/NumberTheory/NumberField/Cyclotomic/Real/Subfield.lean` and
  `TauCeti/NumberTheory/NumberField/Cyclotomic/CMDyadicSplitting.lean`.
* `ZMod.natCast_val_intCast_mul_eq` and `ZMod.castHom_unitsMap`: reducing `((ε * u).val : ℕ)`, for
  `n ≠ 0`, and `ZMod.castHom hmk (ZMod m) (ZMod.unitsMap hkn u)` to `ZMod m` along a divisibility
  `m ∣ n`.
* `ZMod.castHom_unit_val`: `ZMod.castHom` applied to the value of a unit is the value of its
  image under `ZMod.unitsMap`.
-/

public section

variable {d : ℕ}

/-- An integer is a unit modulo the absolute value of `d` exactly when it is coprime to `d`.
This includes negative and zero moduli. -/
theorem ZMod.isUnit_intCast_natAbs_iff_isCoprime (n d : ℤ) :
    IsUnit (n : ZMod d.natAbs) ↔ IsCoprime n d := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm]
  simp only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]

/-- An integer lifting a unit of `ZMod d` is coprime to `d`. -/
theorem ZMod.isCoprime_of_intCast_eq_unit {q : (ZMod d)ˣ} {m : ℤ} (hm : (m : ZMod d) = q) :
    IsCoprime m d :=
  ((ZMod.isUnit_intCast_iff_isCoprime m d).1 (hm ▸ q.isUnit)).symm

/-- **An integer is a unit mod `d` exactly when it is coprime to `d`.** The `Int.gcd` form is
what consumers of `Nat.Coprime` want; `ZMod.isUnit_intCast_iff_isCoprime` states the same
equivalence with `IsCoprime` over `ℤ` on the right, in the opposite argument order. -/
theorem Int.isUnit_intCast_iff_gcd_eq_one {a : ℤ} :
    IsUnit (a : ZMod d) ↔ Int.gcd a d = 1 :=
  (ZMod.isUnit_intCast_iff_isCoprime _ _).trans
    (isCoprime_comm.trans Int.isCoprime_iff_gcd_eq_one)

/-- An odd integer is a unit modulo any power of two, including exponent zero. -/
theorem ZMod.isUnit_intCast_two_pow_of_odd (n : ℕ) {a : ℤ} (ha : Odd a) :
    IsUnit (a : ZMod (2 ^ n)) := by
  apply (ZMod.isUnit_intCast_iff_isCoprime a (2 ^ n)).mpr
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ha.isCoprime_two.pow_right (n := n)).symm

/-- The absolute value of the integer `ZMod.cast` of a residue is its `ZMod.val`: for `d ≠ 0` the
cast is the least nonnegative representative, and at level `0` the cast is the identity on `ℤ` and
`ZMod.val` is `Int.natAbs`. -/
@[simp]
theorem ZMod.natAbs_cast (x : ZMod d) : (ZMod.cast x : ℤ).natAbs = x.val := by
  rcases d with _ | d
  · -- level `0`: `ZMod 0` is `ℤ` by definition, `ZMod.cast` is the identity and `ZMod.val` is
    -- `Int.natAbs`
    rfl
  · rw [ZMod.cast_eq_val, Int.natAbs_natCast]

/-- For `m` coprime to `n`, `(m⁻¹ : ZMod n).val` is an inverse of `m` modulo `n`: the
`Nat.ModEq` form of Mathlib's `ZMod.mul_val_inv`. -/
theorem ZMod.mul_val_inv_modEq_one {m n : ℕ} (h : m.Coprime n) :
    m * ((m : ZMod n)⁻¹).val ≡ 1 [MOD n] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
  exact ZMod.mul_val_inv h

/-- **Division by a unit modulo `d`.** For a unit `a` of `ZMod d`, `b a⁻¹ = c` exactly when
`b = c a`, where `a⁻¹` is the inverse of `ZMod`. -/
theorem ZMod.mul_inv_eq_iff_eq_mul_of_isUnit {a : ZMod d} (ha : IsUnit a) {b c : ZMod d} :
    b * a⁻¹ = c ↔ b = c * a := by
  obtain ⟨u, rfl⟩ := ha
  rw [ZMod.inv_coe_unit, Units.mul_inv_eq_iff_eq_mul]

private lemma isCoprime_emod {a₁ c₁ : ℤ}
    (hac : IsCoprime (a₁ : ZMod d) (c₁ : ZMod d)) :
    IsCoprime (c₁ : ZMod d) ((a₁ % c₁ : ℤ) : ZMod d) := by
  have h : (a₁ % c₁ : ℤ) = a₁ + c₁ * (-(a₁ / c₁)) := by rw [Int.emod_def]; ring
  rw [h]
  push_cast
  exact hac.symm.add_mul_left_right _

/-- **A lowered unit homomorphism is determined at the smaller modulus.** Let `p ∣ M ∣ N' ∣ M'`
with `M' ≠ 0`. If `χM` modulo `M` is pulled back from `χ₀` modulo `M / p`, and `χ'` modulo `N'`
agrees with `χM` after restriction to the units modulo `M'`, then `χ'` is itself pulled back from
`χ₀`, along `N' / p`. `ZMod.unitsMap` is surjective onto the units of a divisor, so the restriction
can be cancelled. -/
theorem ZMod.eq_comp_unitsMap_of_comp_unitsMap_eq {G : Type*} [MulOne G] {p M M' N' : ℕ}
    [NeZero M'] (hpM : p ∣ M) (hMN' : M ∣ N') (hN'M' : N' ∣ M')
    {χM : (ZMod M)ˣ →* G} {χ₀ : (ZMod (M / p))ˣ →* G}
    (hcomp : χM = χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpM))) {χ' : (ZMod N')ˣ →* G}
    (h : χ'.comp (ZMod.unitsMap hN'M') = χM.comp (ZMod.unitsMap (hMN'.trans hN'M'))) :
    χ' = (χ₀.comp (ZMod.unitsMap
        ((Nat.div_dvd_div_iff_right hpM (hpM.trans hMN')).mpr hMN'))).comp
      (ZMod.unitsMap (Nat.div_dvd_of_dvd (hpM.trans hMN'))) := by
  rw [hcomp, MonoidHom.comp_assoc, ZMod.unitsMap_comp] at h
  refine (MonoidHom.cancel_right (ZMod.unitsMap_surjective hN'M')).mp (h.trans ?_)
  rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, ZMod.unitsMap_comp, ZMod.unitsMap_comp]

/-- **A lowered unit homomorphism stays lowered after restricting to a multiple.** If `χ` modulo
`N` is pulled back from `χ₀` modulo `N / p`, then restricting `χ` to the units modulo `N * L` is
again a pull-back of `χ₀`, now along `N * L / p`. Both sides collapse to one `ZMod.unitsMap` by
`ZMod.unitsMap_comp`. -/
theorem ZMod.comp_unitsMap_eq_comp_unitsMap_of_comp_mul_left {G : Type*} [MulOne G]
    {p N L : ℕ} (hpN : p ∣ N) {χ : (ZMod N)ˣ →* G} {χ₀ : (ZMod (N / p))ˣ →* G}
    (hcomp : χ = χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpN))) :
    χ.comp (ZMod.unitsMap (dvd_mul_left N L)) =
      (χ₀.comp (ZMod.unitsMap (Nat.mul_div_assoc L hpN ▸ dvd_mul_left (N / p) L))).comp
        (ZMod.unitsMap (Nat.div_dvd_of_dvd (dvd_mul_of_dvd_right hpN L))) := by
  rw [hcomp, MonoidHom.comp_assoc, ZMod.unitsMap_comp, MonoidHom.comp_assoc, ZMod.unitsMap_comp]


/-- Coprime residues modulo `d` lift to coprime integers: if `a` and `c` are coprime in
`ZMod d`, there are integers `a₀`, `c₀` reducing to `a`, `c` with `IsCoprime a₀ c₀`. -/
theorem IsCoprime.exists_int_lifts {a c : ZMod d}
    (hac : IsCoprime a c) :
    ∃ a₀ c₀ : ℤ, (a₀ : ZMod d) = a ∧ (c₀ : ZMod d) = c ∧ IsCoprime a₀ c₀ := by
  obtain ⟨a₁, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨c₁, rfl⟩ := ZMod.intCast_surjective c
  suffices h : ∀ n, ∀ a₁ c₁ : ℤ, c₁.natAbs ≤ n →
      IsCoprime (a₁ : ZMod d) (c₁ : ZMod d) →
      ∃ a₀ c₀ : ℤ, (a₀ : ZMod d) = a₁ ∧ (c₀ : ZMod d) = c₁ ∧ IsCoprime a₀ c₀ from
    h c₁.natAbs a₁ c₁ le_rfl hac
  have zero_case : ∀ a₁ : ℤ, IsCoprime (a₁ : ZMod d) 0 →
      ∃ a₀ c₀ : ℤ,
        (a₀ : ZMod d) = a₁ ∧ (c₀ : ZMod d) = 0 ∧ IsCoprime a₀ c₀ := by
    intro a₁ hac
    have hunit : IsUnit (a₁ : ZMod d) := by rwa [isCoprime_zero_right] at hac
    rw [ZMod.isUnit_intCast_iff_isCoprime] at hunit
    exact ⟨a₁, d, rfl, by simp, hunit.symm⟩
  intro n
  induction n with
  | zero =>
    intro a₁ c₁ hle hac
    have hc₁ : c₁ = 0 := by omega
    subst hc₁
    simpa using zero_case a₁ (by simpa using hac)
  | succ n ih =>
    intro a₁ c₁ hle hac
    by_cases hc₁ : c₁ = 0
    · subst hc₁; simpa using zero_case a₁ (by simpa using hac)
    obtain ⟨c₀, r₀, hc₀, hr₀, hcop⟩ := ih c₁ (a₁ % c₁)
      (Nat.lt_succ_iff.mp ((EuclideanDomain.remainder_lt a₁ hc₁).trans_le hle)) (isCoprime_emod hac)
    refine ⟨r₀ + a₁ / c₁ * c₀, c₀, ?_, hc₀, hcop.symm.add_mul_right_left _⟩
    conv_rhs => rw [← Int.emod_add_ediv_mul a₁ c₁]
    push_cast
    rw [hr₀, hc₀]

/-- Two integers are coprime modulo `d` exactly when their gcd is prime to `d`. -/
theorem ZMod.isCoprime_intCast_iff_coprime_gcd {m n : ℤ} :
    IsCoprime (m : ZMod d) (n : ZMod d) ↔ Nat.Coprime (m.gcd n) d := by
  -- The ideal of `ZMod d` generated by `m` and `n` is generated by their gcd.
  have h := congrArg (Ideal.map (Int.castRingHom (ZMod d))) (span_gcd m n)
  simp only [← Int.coe_gcd, Ideal.map_span, Set.image_singleton, Set.image_pair,
    eq_intCast, Int.cast_natCast] at h
  rw [IsCoprime, ← Ideal.mem_span_pair, ← h, ← Ideal.eq_top_iff_one,
    Ideal.span_singleton_eq_top, ZMod.isUnit_iff_coprime]

/-- **For `d ≠ 0`, every unit of `ZMod d` is `ZMod.unitOfCoprime` of a natural number coprime to
`d`.** A property of all units may therefore be checked on the units of this shape. The unit `-1`
of `ZMod 0 = ℤ` is not of this shape. -/
theorem ZMod.exists_unitOfCoprime_eq [NeZero d] (u : (ZMod d)ˣ) :
    ∃ (m : ℕ) (hm : Nat.Coprime m d), ZMod.unitOfCoprime m hm = u :=
  ⟨(u : ZMod d).val, ZMod.val_coe_unit_coprime u, ZMod.unitsEquivCoprime.symm_apply_apply u⟩

/-- **For `d ≠ 0`, every unit of `ZMod d` is `ZMod.unitOfCoprime` of an odd natural number.** For
even `d` every number coprime to `d` is odd; for odd `d`, one of `m` and `m + d` is odd. -/
theorem ZMod.exists_odd_unitOfCoprime_eq [NeZero d] (u : (ZMod d)ˣ) :
    ∃ (m : ℕ) (hm : Nat.Coprime m d), Odd m ∧ ZMod.unitOfCoprime m hm = u := by
  obtain ⟨m, hm, rfl⟩ := ZMod.exists_unitOfCoprime_eq u
  by_cases hmo : Odd m
  · exact ⟨m, hm, hmo, rfl⟩
  -- `m` is even, so `d` is odd and `m + d` is an odd representative of the same class.
  have hme : Even m := Nat.not_odd_iff_even.mp hmo
  have hd : Odd d := Nat.not_even_iff_odd.mp fun hd ↦
    Nat.not_coprime_of_dvd_of_dvd one_lt_two hme.two_dvd hd.two_dvd hm
  refine ⟨m + d, Nat.coprime_add_self_left.mpr hm, hme.add_odd hd, Units.ext ?_⟩
  simp [ZMod.coe_unitOfCoprime]

/-- **A unit modulo `d` lifts to an integer coprime to `n d`**, for every `n ≠ 0`. For `d ≠ 0`
this is the surjectivity of `ZMod.unitsMap` from `ZMod (n d)`; for `d = 0` the unit is `±1`. -/
theorem ZMod.exists_isCoprime_mul_intCast_eq (n : ℕ) [NeZero n] (u : (ZMod d)ˣ) :
    ∃ t : ℤ, IsCoprime t ((n * d : ℕ) : ℤ) ∧ ((t : ℤ) : ZMod d) = u := by
  rcases eq_or_ne d 0 with rfl | hd
  · obtain ⟨t, ht⟩ := ZMod.intCast_surjective (u : ZMod 0)
    refine ⟨t, ?_, ht⟩
    rw [mul_zero]
    exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.isUnit_intCast_iff_gcd_eq_one.mp (ht ▸ u.isUnit))
  · have : NeZero d := ⟨hd⟩
    obtain ⟨e, he⟩ := ZMod.unitsMap_surjective (Dvd.intro_left n rfl : d ∣ n * d) u
    refine ⟨(e : ZMod (n * d)).val,
      Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime e), ?_⟩
    have := congrArg Units.val he
    rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
      ZMod.cast_eq_val] at this
    rw [Int.cast_natCast]
    exact this

-- Deliberately not `@[simp]`: the right-hand side needs coprimality proofs for `m` and `n`
-- separately, which `simp` cannot synthesise from the left-hand side, so Mathlib's `simpNF`
-- linter reports that the lemma would never apply.
/-- **`ZMod.unitOfCoprime` is multiplicative in its numerator.** -/
theorem ZMod.unitOfCoprime_mul {m n : ℕ} (hm : Nat.Coprime m d) (hn : Nat.Coprime n d) :
    ZMod.unitOfCoprime (m * n) (Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩)
      = ZMod.unitOfCoprime m hm * ZMod.unitOfCoprime n hn :=
  Units.ext (by push_cast [ZMod.coe_unitOfCoprime]; ring)

/-- **The representative of a unit times `ZMod.unitOfCoprime b`.** The least nonnegative
representative of `c b` is `b c₀ mod d`, where `c₀` is that of `c`. -/
theorem ZMod.val_mul_unitOfCoprime {b : ℕ} (hb : b.Coprime d) (c : (ZMod d)ˣ) :
    ((c * ZMod.unitOfCoprime b hb : (ZMod d)ˣ) : ZMod d).val = b * (c : ZMod d).val % d := by
  simp [mul_comm, ZMod.coe_unitOfCoprime, ZMod.val_mul, ZMod.val_natCast]

/-- **Reducing `ZMod.unitOfCoprime` to a divisor of the modulus.** The class of `a` modulo `n`
reduces to the class of `a` modulo `m` for `m ∣ n`. -/
@[simp]
theorem ZMod.unitsMap_unitOfCoprime {m n : ℕ} (hmn : m ∣ n) {a : ℕ} (ha : Nat.Coprime a n) :
    ZMod.unitsMap hmn (ZMod.unitOfCoprime a ha) =
      ZMod.unitOfCoprime a (ha.coprime_dvd_right hmn) :=
  Units.ext (by rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast hmn])

/-- **A coprime representative of a coprime residue class.** For `d ≠ 0`, every residue class
modulo `l` prime to `l` contains a natural number prime to `d`: this is the surjectivity of the
reduction `ZMod.unitsMap` of units from `ZMod (l * d)` to `ZMod l`. The hypothesis `d ≠ 0` is
needed: only `1` is prime to `0`, and `2 ≢ 1 [MOD 3]`. -/
theorem Nat.Coprime.exists_coprime_modEq {c l : ℕ} (hc : c.Coprime l) (hd : d ≠ 0) :
    ∃ c' : ℕ, c'.Coprime d ∧ c' ≡ c [MOD l] := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [Nat.coprime_zero_right] at hc
    exact ⟨1, Nat.coprime_one_left d, by rw [hc]⟩
  have : NeZero (l * d) := ⟨mul_ne_zero hl hd⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective (Nat.dvd_mul_right l d) (ZMod.unitOfCoprime c hc)
  obtain ⟨m, hm, rfl⟩ := ZMod.exists_unitOfCoprime_eq v
  rw [ZMod.unitsMap_unitOfCoprime, Units.ext_iff, ZMod.coe_unitOfCoprime,
    ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff] at hv
  exact ⟨m, hm.coprime_dvd_right (Nat.dvd_mul_left d l), hv⟩

/-- **Reduction of units commutes with negation.** -/
theorem ZMod.unitsMap_neg {m n : ℕ} (hmn : m ∣ n) (u : (ZMod n)ˣ) :
    ZMod.unitsMap hmn (-u) = -ZMod.unitsMap hmn u := by
  rw [ZMod.unitsMap_def, Units.map_neg]

/-- For `m ∣ n` and `a` prime to `n`, the class of `-a` reduces to a sign modulo `m` exactly
when `a ≡ ±1 (mod m)`. -/
theorem ZMod.unitsMap_neg_unitOfCoprime_eq_one_or_neg_one_iff {m n : ℕ} (hmn : m ∣ n) {a : ℕ}
    (ha : Nat.Coprime a n) :
    (ZMod.unitsMap hmn (-ZMod.unitOfCoprime a ha) = 1 ∨
        ZMod.unitsMap hmn (-ZMod.unitOfCoprime a ha) = -1) ↔
      (a : ZMod m) = 1 ∨ (a : ZMod m) = -1 := by
  rw [ZMod.unitsMap_neg, ZMod.unitsMap_unitOfCoprime, Units.ext_iff, Units.ext_iff]
  simp only [Units.val_neg, ZMod.coe_unitOfCoprime, Units.val_one, neg_eq_iff_eq_neg, neg_neg,
    or_comm]

/-- For `m ∣ n`, the class of a natural number `a` prime to `n` lies in the kernel of the reduction
`ZMod.unitsMap : (ZMod n)ˣ →* (ZMod m)ˣ` exactly when `a ≡ 1 (mod m)`. -/
theorem ZMod.unitOfCoprime_mem_ker_unitsMap_iff {m n : ℕ} (hmn : m ∣ n) {a : ℕ}
    (ha : Nat.Coprime a n) :
    ZMod.unitOfCoprime a ha ∈ (ZMod.unitsMap hmn).ker ↔ a ≡ 1 [MOD m] := by
  rw [MonoidHom.mem_ker, ZMod.unitsMap_unitOfCoprime, Units.ext_iff, ZMod.coe_unitOfCoprime,
    Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]

/-- **A unit with an integer lift `c`, `c n ≡ 1` modulo a divisor `Q`, reduces to `n⁻¹`.** If the
unit `u` of `ZMod N` is the class of an integer `c` with `c n = 1 + Q t`, where `Q ∣ N` and `n` is
coprime to `Q`, then `u` reduces modulo `Q` to the inverse of `ZMod.unitOfCoprime n`. -/
theorem ZMod.unitsMap_eq_inv_unitOfCoprime_of_intCast_mul_eq {N Q n : ℕ} (hQN : Q ∣ N)
    (hn : n.Coprime Q) {u : (ZMod N)ˣ} {c t : ℤ} (hu : (u : ZMod N) = c)
    (hc : c * n = 1 + Q * t) : ZMod.unitsMap hQN u = (ZMod.unitOfCoprime n hn)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
  rw [Units.val_mul, ZMod.unitsMap_val, hu, ZMod.cast_intCast hQN, ZMod.coe_unitOfCoprime,
    Units.val_one]
  have := congrArg (Int.cast : ℤ → ZMod Q) hc
  push_cast [ZMod.natCast_self] at this
  simpa using this

/-- **A unit with an integer lift `c ≡ 1` modulo a divisor `d` reduces to `1`.** If the unit `u`
of `ZMod N` is the class of an integer `c` with `c = 1 + d t` and `d ∣ N`, then `u` reduces to
the trivial unit modulo `d`. -/
theorem ZMod.unitsMap_eq_one_of_intCast_eq {N d : ℕ} (hdN : d ∣ N) {u : (ZMod N)ˣ} {c t : ℤ}
    (hu : (u : ZMod N) = c) (hc : c = 1 + (d : ℤ) * t) : ZMod.unitsMap hdN u = 1 := by
  refine Units.ext ?_
  rw [ZMod.unitsMap_val, hu, ZMod.cast_intCast hdN, Units.val_one, hc]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
    Int.cast_one]

/-- **A unit `u ≡ 1` modulo `N / gcd(t, N)` fixes `t`.** If the unit `u` of `ZMod N` reduces to
`1` modulo `N / gcd(t, N)`, then `u t = t`. -/
theorem ZMod.unit_mul_eq_self_of_mem_ker_unitsMap {N : ℕ} {t : ZMod N} {u : (ZMod N)ˣ}
    (hu : u ∈ (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right t.val N))).ker) :
    (u : ZMod N) * t = t := by
  have hg : t.val.gcd N ∣ N := Nat.gcd_dvd_right _ _
  rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, Units.val_one] at hu
  -- `t` is `gcd(t, N)` times a class `a` modulo `N / gcd(t, N)`, and `u` reduces to `1` there.
  obtain ⟨a, ha⟩ := (ZMod.exact_mulCastHom_castHom _ (Nat.div_mul_cancel hg) t).mp
    ((t.dvd_gcd_val_iff_castHom_eq_zero hg).mp dvd_rfl)
  rw [← ha, ← ZMod.mulCastHom_castHom_mul, ZMod.castHom_apply, hu, one_mul]

/-- A unit of `ZMod d` generates `ZMod d` as an additive group. -/
theorem ZMod.zmultiples_coe_unit_eq_top (u : (ZMod d)ˣ) :
    AddSubgroup.zmultiples (u : ZMod d) = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).mpr fun y => ?_
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (y * ((u⁻¹ : (ZMod d)ˣ) : ZMod d))
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by rw [zsmul_eq_mul, hk, Units.inv_mul_cancel_right]⟩

/-- **Chinese remainder uniqueness.** If `a` and `b` are coprime, two elements of `ZMod (a * b)`
with the same reductions modulo `a` and modulo `b` are equal. -/
theorem ZMod.eq_of_cast_eq_of_coprime {a b : ℕ} (h : a.Coprime b) {x y : ZMod (a * b)}
    (ha : (x.cast : ZMod a) = y.cast) (hb : (x.cast : ZMod b) = y.cast) : x = y := by
  refine (ZMod.chineseRemainder h).injective (Prod.ext ?_ ?_)
  · simpa [ZMod.chineseRemainder] using ha
  · simpa [ZMod.chineseRemainder] using hb

/-- **Chinese remainder uniqueness for units.** If `a` and `b` are coprime, a unit of
`ZMod (a * b)` whose reductions modulo `a` and modulo `b` are `1` is `1`. -/
theorem ZMod.eq_one_of_unitsMap_eq_one_of_coprime {a b : ℕ} (h : a.Coprime b)
    {u : (ZMod (a * b))ˣ} (ha : ZMod.unitsMap (dvd_mul_right a b) u = 1)
    (hb : ZMod.unitsMap (dvd_mul_left b a) u = 1) : u = 1 := by
  refine Units.ext (ZMod.eq_of_cast_eq_of_coprime h ?_ ?_) <;>
    simp [← ZMod.unitsMap_val, ha, hb]

namespace ZMod

/-- An injective map on units preserving `1` distinguishes the sign `-1` from `1`
unless the modulus is one or two. -/
theorem map_units_neg_one_ne_one_of_injective {n : ℕ} {F M : Type*} [One M]
    [FunLike F (ZMod n)ˣ M] [OneHomClass F (ZMod n)ˣ M] {f : F}
    (h₁ : n ≠ 1) (h₂ : n ≠ 2) (hf : Function.Injective f) : f (-1) ≠ 1 := by
  rw [map_ne_one_iff f hf, Ne, ← Units.val_eq_one, Units.coe_neg_one, ZMod.neg_one_eq_one_iff]
  exact not_or.mpr ⟨h₁, h₂⟩

/-- **Equality of quotients of integer units.** For integers `a`, `b`, `a'` and `b'` prime to
`n`, the units `a / b` and `a' / b'` of `ZMod n` agree exactly when `n ∣ a b' - a' b`. -/
theorem unitOfIsCoprime_div_eq_iff {n : ℕ} {a b a' b' : ℤ} (ha : IsCoprime a n)
    (hb : IsCoprime b n) (ha' : IsCoprime a' n) (hb' : IsCoprime b' n) :
    ZMod.unitOfIsCoprime a ha / ZMod.unitOfIsCoprime b hb =
        ZMod.unitOfIsCoprime a' ha' / ZMod.unitOfIsCoprime b' hb' ↔
      (n : ℤ) ∣ a * b' - a' * b := by
  rw [div_eq_div_iff_mul_eq_mul, Units.ext_iff]
  simp only [Units.val_mul, ZMod.coe_unitOfIsCoprime, ← Int.cast_mul]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg, neg_sub]

/-- **The order of the residue-cardinality class.** If `q > 1` and `N > 0`, the class of `q` in
`(ZMod (q ^ N - 1))ˣ` has exact order `N`. This is the elementary arithmetic behind the choice of
cyclotomic modulus in Milne's global existence argument. -/
theorem orderOf_unitOfCoprime_pow_sub_one (q N : ℕ) (hq : 1 < q) (hN : N ≠ 0) :
    orderOf (ZMod.unitOfCoprime q (Nat.coprime_pow_sub_one (Nat.ne_zero_of_lt hq) hN)) = N := by
  rw [← orderOf_units, ZMod.coe_unitOfCoprime, TauCeti.ZMod.orderOf_natCast_pow_sub_one hq]

end ZMod

/-- Let `p > 1`, `f = φ(pⁿ)` and `N = p ^ f - 1`, and let `m` be a multiple of both `N` and `pⁿ`.
Two units `a`, `r` of `ℤ/mℤ`, with `r` a power of `a`, which both reduce to the class of `p`
modulo `N`, agree modulo `pⁿ`: modulo `N` the class of `p` has order exactly `f`, and `a ^ f = 1`
modulo `pⁿ`. -/
theorem ZMod.unitsMap_eq_of_zpow_of_unitsMap_eq {p m n : ℕ} (hp : 1 < p)
    (hdN : p ^ (p ^ n).totient - 1 ∣ m) (hdP : p ^ n ∣ m) {r a : (ZMod m)ˣ} {k : ℤ}
    (hra : r = a ^ k) (hqN : (a : ZMod m).cast = (p : ZMod (p ^ (p ^ n).totient - 1)))
    (hqN' : (r : ZMod m).cast = (p : ZMod (p ^ (p ^ n).totient - 1))) :
    ZMod.unitsMap hdP r = ZMod.unitsMap hdP a := by
  have hf : (p ^ n).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos (zero_lt_one.trans hp) n)).ne'
  have hpN : p.Coprime (p ^ (p ^ n).totient - 1) :=
    Nat.coprime_pow_sub_one (Nat.ne_zero_of_lt hp) hf
  have hqN₁ : ZMod.unitsMap hdN a = ZMod.unitOfCoprime p hpN :=
    Units.ext (by rw [ZMod.unitsMap_val, hqN, ZMod.coe_unitOfCoprime])
  have hqN₂ : ZMod.unitsMap hdN r = ZMod.unitOfCoprime p hpN :=
    Units.ext (by rw [ZMod.unitsMap_val, hqN', ZMod.coe_unitOfCoprime])
  obtain ⟨j, hj⟩ : ((p ^ n).totient : ℤ) ∣ k - 1 := by
    rw [← ZMod.orderOf_unitOfCoprime_pow_sub_one p _ hp hf,
      orderOf_dvd_iff_zpow_eq_one, zpow_sub_one, mul_inv_eq_one]
    convert (hqN₂.symm.trans (by rw [hra, map_zpow, hqN₁])).symm
  have hkj : k = (p ^ n).totient * j + 1 := by omega
  rw [hra, map_zpow, hkj, zpow_add_one, zpow_mul, zpow_natCast, ZMod.pow_totient, one_zpow,
    one_mul]

/-- **Odd powers detect subgroup membership modulo `2 ^ (n + 1)`.** The unit group of
`ZMod (2 ^ (n + 1))` has order `2 ^ n`, so raising to an odd power is a bijection on it, and a unit
lies in a subgroup `H` as soon as an odd power of it does. -/
theorem ZMod.mem_of_pow_mem_of_odd {n i : ℕ} (H : Subgroup (ZMod (2 ^ (n + 1)))ˣ)
    {v : (ZMod (2 ^ (n + 1)))ˣ} (hi : Odd i) (hv : v ^ i ∈ H) : v ∈ H := by
  have hcard : Nat.card (ZMod (2 ^ (n + 1)))ˣ = 2 ^ n := by
    simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ Nat.prime_two, Nat.reduceSub, mul_one]
  exact Subgroup.mem_of_pow_mem_of_coprime_index
    ((hi.coprime_two_right.pow_right n).symm.coprime_dvd_left (H.index_dvd_card.trans hcard.dvd)) hv

/-- For `n ≠ 0`, reducing the canonical representative of `ε * u` in `ZMod n` modulo a divisor
`m ∣ n` gives `(ε : ZMod m) * (ZMod.unitsMap hm u : ZMod m)`. -/
theorem ZMod.natCast_val_intCast_mul_eq {n m : ℕ} [NeZero n] (hm : m ∣ n)
    (ε : ℤ) (u : (ZMod n)ˣ) :
    (((ε * (u : ZMod n)).val : ℕ) : ZMod m) = (ε : ZMod m) * (ZMod.unitsMap hm u : ZMod m) := by
  rw [← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := hm), map_mul, map_intCast,
    ZMod.castHom_apply, ← ZMod.unitsMap_val hm]

/-- Applying `ZMod.castHom` after `ZMod.unitsMap` along `m ∣ k ∣ n` agrees with `ZMod.unitsMap`
directly to `ZMod m`. -/
theorem ZMod.castHom_unitsMap {n k m : ℕ} (hmk : m ∣ k) (hkn : k ∣ n) (u : (ZMod n)ˣ) :
    ZMod.castHom hmk (ZMod m) (ZMod.unitsMap hkn u : ZMod k) =
      (ZMod.unitsMap (hmk.trans hkn) u : ZMod m) := by
  rw [ZMod.castHom_apply, ← ZMod.unitsMap_val hmk, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]

/-- Applying `ZMod.castHom` to the value of a unit agrees with the value of its image under
`ZMod.unitsMap`. -/
theorem ZMod.castHom_unit_val {m n : ℕ} (h : n ∣ m) (u : (ZMod m)ˣ) :
    ZMod.castHom h (ZMod n) (u : ZMod m) = (ZMod.unitsMap h u : ZMod n) := by
  rw [ZMod.castHom_apply, ZMod.unitsMap_val]

/-- Negation fixes a unit modulo `m` precisely at levels one and two. -/
theorem Units.zmod_neg_eq_self_iff {m : ℕ} (r : (ZMod m)ˣ) : -r = r ↔ m = 1 ∨ m = 2 := by
  rw [← neg_one_mul r, mul_eq_right, Units.ext_iff, Units.coe_neg_one, Units.val_one,
    ZMod.neg_one_eq_one_iff]

/-- At levels greater than two, the units `±1` form a group of order two. -/
theorem ZMod.natCard_zpowers_neg_one {N : ℕ} (hN : 2 < N) :
    Nat.card (Subgroup.zpowers (-1 : (ZMod N)ˣ)) = 2 :=
  have : Fact (2 < N) := ⟨hN⟩
  Subgroup.card_zpowers_neg_one_of_neg_one_ne_one fun h ↦
    ZMod.neg_one_ne_one (congrArg Units.val h)

/-- At levels greater than two, identifying units up to sign halves their number. -/
theorem ZMod.two_mul_card_units_quotient_zpowers_neg_one {N : ℕ} (hN : 2 < N) :
    2 * Nat.card ((ZMod N)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod N)ˣ)) = N.totient := by
  have : NeZero N := ⟨by omega⟩
  rw [← Subgroup.index, ← ZMod.natCard_zpowers_neg_one hN,
    Subgroup.card_mul_index, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
