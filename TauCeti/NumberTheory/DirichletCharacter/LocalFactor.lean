/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.ExactDivisor
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.Basic

/-!
# The local factors of a Dirichlet character

Let `χ` be a Dirichlet character of level `N` and `p` a prime, with `p ^ k` the exact power of
`p` dividing `N`. The Chinese remainder theorem `(ℤ/N)ˣ ≃ (ℤ/p^k)ˣ × (ℤ/(N/p^k))ˣ` restricts `χ`
to a character of level `p ^ k`, the *local factor* of `χ` at `p`: its value at a unit `a` modulo
`p ^ k` is `χ x` for the unit `x` modulo `N` with `x ≡ a (mod p ^ k)` and `x ≡ 1 (mod N / p ^ k)`.
(This is the `p`-primary component of `χ`, not the Euler factor of its `L`-function at `p`.)

For `N ≠ 0`, `χ` is the product of the lifts of its local factors to level `N`, and the local
factors are the only characters of the levels `p ^ k` with this property. The conductor is
multiplicative over this decomposition: the conductor of `χ` is the product of the conductors of
its local factors, and the conductor of the local factor at `p` is the exact power of `p` dividing
the conductor of `χ`. A character is quadratic exactly when all its local factors are. This
reduces questions about conductors of (quadratic) characters to prime-power levels.

## Main definitions

* `DirichletCharacter.localFactor p`: the local factor at `p`, as a homomorphism from the
  characters of level `N` to the characters of level `p ^ v_p(N)`.

## Main results

* `DirichletCharacter.localFactor_apply_of_unitsMap`: the value of the local factor at a unit `a`
  is `χ x` for any unit `x` that is `a` modulo `p ^ v_p(N)` and `1` modulo the complementary
  divisor.
* `DirichletCharacter.localFactor_changeLevel`: taking local factors commutes with raising the
  level.
* `DirichletCharacter.localFactor_ringHomComp`: taking local factors commutes with a change of
  coefficient ring.
* `DirichletCharacter.prod_changeLevel_localFactor`: for `N ≠ 0`, `χ` is the product over the
  primes `p ∣ N` of the lifts of its local factors.
* `DirichletCharacter.apply_eq_prod_localFactor`: for `N ≠ 0`, `χ(x)` is the product over the
  primes `p ∣ N` of the values of its local factors at the reductions of `x` modulo `p ^ v_p(N)`.
* `DirichletCharacter.localFactor_prod_changeLevel`: the local factors of such a product are its
  factors.
* `DirichletCharacter.prod_changeLevel_eq_iff_eq_localFactor`: for `N ≠ 0`, the local factors are
  the only family of characters of the levels `p ^ v_p(N)` whose lifts multiply to `χ`.
* `DirichletCharacter.conductor_eq_prod_conductor_localFactor`: the conductor of `χ` is the
  product of the conductors of its local factors.
* `DirichletCharacter.conductor_localFactor`: the conductor of the local factor at `p` is
  `p ^ v_p(cond χ)`.
* `DirichletCharacter.isPrimitive_iff_forall_isPrimitive_localFactor`: `χ` is primitive exactly
  when all its local factors are.
* `DirichletCharacter.localFactor_pow_eq_one`: the local factors of a character of order dividing
  `n` have order dividing `n`.
* `DirichletCharacter.orderOf_eq_lcm_orderOf_localFactor`: for `N ≠ 0`, the order of `χ` is the
  least common multiple of the orders of its local factors.
* `DirichletCharacter.isQuadratic_iff_forall_isQuadratic_localFactor`: `χ` is quadratic exactly
  when all its local factors are.

## References

* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics 97 (2006), Lemma 9.3 and §9.3.
-/

public section

open scoped TauCeti.ExactDivisor

namespace DirichletCharacter

open TauCeti.Nat

variable {R : Type*} [CommMonoidWithZero R] {N : ℕ}

/-- **The local factor at `p`** of a Dirichlet character `χ` of level `N`: the character of level
`p ^ v_p(N)` whose value at a unit `a` is `χ x` for the unit `x` modulo `N` that is `a` modulo
`p ^ v_p(N)` and `1` modulo `N / p ^ v_p(N)` (`DirichletCharacter.localFactor_apply_of_unitsMap`).
For `p` not a prime factor of `N` the level is `1`. -/
noncomputable def localFactor (p : ℕ) :
    DirichletCharacter R N →* DirichletCharacter R (ordProj[p] N) where
  toFun χ := MulChar.ofUnitHom <| χ.toUnitHom.comp <|
    (isExactDivisor_primePow (N := N) (p := p)).unitsEquivProd.symm.toMonoidHom.comp
      (MonoidHom.inl _ _)
  map_one' := by ext; simp
  map_mul' χ ψ := by ext; simp

/-- The value of the local factor at a unit `a` is the value of `χ` at the Chinese remainder lift
of `(a, 1)`. -/
@[simp]
theorem localFactor_apply_unit (p : ℕ) (χ : DirichletCharacter R N)
    (a : (ZMod (ordProj[p] N))ˣ) :
    localFactor p χ a = χ (isExactDivisor_primePow.unitsEquivProd.symm (a, 1) : ZMod N) := by
  simp [localFactor]

/-- The value of the local factor at a unit `a` is `χ u` for any unit `u` modulo `N` that is `a`
modulo `p ^ v_p(N)` and `1` modulo `N / p ^ v_p(N)`. -/
theorem localFactor_apply_of_unitsMap (p : ℕ) (χ : DirichletCharacter R N)
    {a : (ZMod (ordProj[p] N))ˣ} {u : (ZMod N)ˣ}
    (ha : ZMod.unitsMap (Nat.ordProj_dvd N p) u = a)
    (h1 : ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.ordProj_dvd N p)) u = 1) :
    localFactor p χ a = χ u := by
  rw [localFactor_apply_unit, (MulEquiv.symm_apply_eq _).mpr (Prod.ext ?_ ?_)]
  · exact (isExactDivisor_primePow.unitsEquivProd_apply_fst u).trans ha |>.symm
  · exact (isExactDivisor_primePow.unitsEquivProd_apply_snd u).trans h1 |>.symm

/-- Taking local factors commutes with a change of coefficient ring, such as Galois conjugation
of the values. -/
@[simp]
theorem localFactor_ringHomComp {S S' : Type*} [CommRing S] [CommRing S'] (p : ℕ)
    (χ : DirichletCharacter S N) (f : S →+* S') :
    localFactor p (χ.ringHomComp f) = (localFactor p χ).ringHomComp f := by
  ext a
  simp [MulChar.ringHomComp_apply]

/-- **Local factors commute with raising the level**: for `M ∣ N` with `N ≠ 0`, the local factor
at `p` of a character of level `M` lifted to level `N` is its local factor at `p` lifted from
level `p ^ v_p(M)` to level `p ^ v_p(N)`. -/
theorem localFactor_changeLevel [NeZero N] {M : ℕ} (hMN : M ∣ N) (p : ℕ)
    (χ : DirichletCharacter R M) :
    localFactor p (changeLevel hMN χ) =
      changeLevel (Nat.ordProj_dvd_ordProj_of_dvd (NeZero.ne N) hMN p) (localFactor p χ) := by
  have hpp := Nat.ordProj_dvd_ordProj_of_dvd (NeZero.ne N) hMN p
  refine MulChar.ext fun a ↦ ?_
  rw [localFactor_apply_unit, changeLevel_apply_unitsMap,
    isExactDivisor_primePow.unitsMap_unitsEquivProd_symm isExactDivisor_primePow hpp
      (Nat.ordCompl_dvd_ordCompl_of_dvd hMN p), map_one,
    changeLevel_apply_unitsMap, localFactor_apply_unit]

/-- **A Dirichlet character is the product of its local factors**: for `N ≠ 0`, `χ` is the
product over the primes `p ∣ N` of its local factors lifted back to level `N`. -/
theorem prod_changeLevel_localFactor [NeZero N] (χ : DirichletCharacter R N) :
    ∏ p ∈ N.primeFactors, changeLevel (Nat.ordProj_dvd N p) (localFactor p χ) = χ := by
  refine MulChar.ext fun u ↦ ?_
  -- evaluate the product of characters at a unit through `MulChar.mulEquivToUnitHom`
  have h (ψ : DirichletCharacter R N) (v : (ZMod N)ˣ) :
      ψ v = (MulChar.mulEquivToUnitHom ψ v : R) := by simp
  conv_rhs => rw [← prod_unitsEquivProd_symm_primePow (NeZero.ne N) u, Units.coe_prod, map_prod]
  rw [h, map_prod, prod_apply, Units.coe_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← h, changeLevel_apply_unitsMap, localFactor_apply_unit]

/-- **A Dirichlet character is the product of its local factors, pointwise**: for `N ≠ 0`, the
value of `χ` at `x` is the product over the primes `p ∣ N` of the values of the local factors at
the reductions of `x` modulo `p ^ v_p(N)`. At a non-unit `x` both sides vanish, since some
reduction of `x` is a non-unit. -/
theorem apply_eq_prod_localFactor [NeZero N] (χ : DirichletCharacter R N) (x : ZMod N) :
    χ x = ∏ p ∈ N.primeFactors,
      localFactor p χ (ZMod.castHom (Nat.ordProj_dvd N p) (ZMod (ordProj[p] N)) x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    -- evaluate the product of characters at a unit through `MulChar.mulEquivToUnitHom`
    have h (ψ : DirichletCharacter R N) (v : (ZMod N)ˣ) :
        ψ v = (MulChar.mulEquivToUnitHom ψ v : R) := by simp
    conv_lhs => rw [← prod_changeLevel_localFactor χ, h, map_prod, prod_apply, Units.coe_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← h, changeLevel_apply_unitsMap, ZMod.unitsMap_val, ZMod.castHom_apply]
  · -- `x` is a unit exactly when all of its reductions are, by the Chinese remainder theorem
    have hu : IsUnit x ↔ ∀ p ∈ N.primeFactors,
        IsUnit (ZMod.castHom (Nat.ordProj_dvd N p) (ZMod (ordProj[p] N)) x) := by
      rw [← isUnit_map_iff (ZMod.equivPi N (NeZero.ne N)), Pi.isUnit_iff, Subtype.forall]
      simp only [ZMod.equivPi_apply]
    obtain ⟨p, hp, hpx⟩ : ∃ p ∈ N.primeFactors,
        ¬IsUnit (ZMod.castHom (Nat.ordProj_dvd N p) (ZMod (ordProj[p] N)) x) := by
      simpa only [hu, not_forall, exists_prop] using hx
    rw [MulChar.map_nonunit _ hx]
    refine (Finset.prod_eq_zero hp ?_).symm
    exact MulChar.map_nonunit _ hpx

/-- **The local factors of a product of lifts**: if `ψ p` is a character of level `p ^ v_p(N)` for
each `p`, then the local factor at `q` of the product over the primes `p ∣ N` of their lifts to
level `N` is `ψ q`. For `q ∤ N` both sides are characters of level `1`. -/
@[simp↓]
theorem localFactor_prod_changeLevel (ψ : ∀ p, DirichletCharacter R (ordProj[p] N)) (q : ℕ) :
    localFactor q (∏ p ∈ N.primeFactors, changeLevel (Nat.ordProj_dvd N p) (ψ p)) = ψ q := by
  by_cases hq : q ∉ N.primeFactors
  · -- `v_q(N) = 0`, so both sides have level `1`
    have h1 : ordProj[q] N = 1 := by
      rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]
    exact (level_one' _ h1).trans (level_one' _ h1).symm
  rw [not_not] at hq
  rw [map_prod, Finset.prod_eq_single q]
  · refine MulChar.ext fun a ↦ ?_
    rw [localFactor_apply_unit, changeLevel_apply_unitsMap,
      isExactDivisor_primePow.unitsMap_unitsEquivProd_symm_of_dvd dvd_rfl, ZMod.unitsMap_self,
      MonoidHom.id_apply]
  · -- for `p ≠ q`, the lift of `(a, 1)` is `1` modulo `p ^ v_p(N)`
    intro p _ hpq
    refine MulChar.ext fun a ↦ ?_
    rw [localFactor_apply_unit, changeLevel_apply_unitsMap,
      isExactDivisor_primePow.unitsMap_unitsEquivProd_symm_of_dvd_div
        (ordProj_dvd_ordCompl_of_ne (Nat.prime_of_mem_primeFactors hq) hpq), map_one,
      MulChar.one_apply_coe, Units.val_one, map_one]
  · exact fun h ↦ (h hq).elim

/-- **Uniqueness of the local decomposition**: for `N ≠ 0`, the product over the primes `p ∣ N` of
the lifts of characters `ψ p` of level `p ^ v_p(N)` is `χ` exactly when each `ψ p` is the local
factor of `χ` at `p`. -/
theorem prod_changeLevel_eq_iff_eq_localFactor [NeZero N]
    (ψ : ∀ p, DirichletCharacter R (ordProj[p] N)) (χ : DirichletCharacter R N) :
    ∏ p ∈ N.primeFactors, changeLevel (Nat.ordProj_dvd N p) (ψ p) = χ ↔
      ∀ p ∈ N.primeFactors, ψ p = localFactor p χ := by
  refine ⟨fun h p _ ↦ h ▸ (localFactor_prod_changeLevel ψ p).symm, fun h ↦ ?_⟩
  rw [Finset.prod_congr rfl fun p hp ↦ congrArg _ (h p hp), prod_changeLevel_localFactor]

/-- **The conductor is the product of the local conductors**: for `N ≠ 0`, the conductor of `χ` is
the product over the primes `p ∣ N` of the conductors of its local factors. -/
theorem conductor_eq_prod_conductor_localFactor [NeZero N] (χ : DirichletCharacter R N) :
    χ.conductor = ∏ p ∈ N.primeFactors, (localFactor p χ).conductor := by
  conv_lhs => rw [← prod_changeLevel_localFactor χ]
  rw [conductor_prod_of_pairwise_coprime ?_ (Or.inr (NeZero.ne N))]
  · exact Finset.prod_congr rfl fun p _ ↦ conductor_changeLevel ..
  · intro p hp q hq hpq
    simp only [conductor_changeLevel]
    exact ((Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hpq).coprime_dvd_left (conductor_dvd_level _))
        |>.coprime_dvd_right (conductor_dvd_level _)

/-- **The local conductor**: the conductor of the local factor of `χ` at `p` is `p ^ v_p(c)`, the
exact power of `p` dividing the conductor `c` of `χ`. -/
@[simp]
theorem conductor_localFactor (p : ℕ) (χ : DirichletCharacter R N) :
    (localFactor p χ).conductor = ordProj[p] χ.conductor := by
  by_cases hp : p ∈ N.primeFactors
  · -- the local conductor is a power of `p`, and the other local conductors are prime to `p`
    have : NeZero N := ⟨(Nat.mem_primeFactors.1 hp).2.2⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hpp).1 (conductor_dvd_level (localFactor p χ))
    rw [conductor_eq_prod_conductor_localFactor χ, Nat.factorization_prod_apply fun q _ ↦
      conductor_eq_zero_iff_level_eq_zero.not.2 (Nat.ordProj_pos N q).ne',
      Finset.sum_eq_single p, hi, hpp.factorization_pow, Finsupp.single_eq_same]
    · intro q hq hqp
      refine Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hqp ?_
      exact (Nat.prime_eq_prime_of_dvd_pow hpp (Nat.prime_of_mem_primeFactors hq)
        (hdvd.trans (conductor_dvd_level _))).symm
    · exact fun h ↦ (h hp).elim
  · -- both `v_p(N)` and `v_p(c)` vanish, so both sides are `1`
    have hN : N.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    have hc : χ.conductor.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      refine fun h ↦ hp (Nat.primeFactors_mono (conductor_dvd_level χ) ?_ h)
      exact conductor_eq_zero_iff_level_eq_zero.not.1 ((Nat.mem_primeFactors.1 h).2.2)
    rw [hc, pow_zero]
    simpa [hN] using conductor_dvd_level (localFactor p χ)

/-- The local factors of a primitive character are primitive. -/
theorem isPrimitive_localFactor {χ : DirichletCharacter R N} (hχ : χ.IsPrimitive) (p : ℕ) :
    (localFactor p χ).IsPrimitive := by
  rw [isPrimitive_def, conductor_localFactor, (isPrimitive_def χ).mp hχ]

/-- For `N ≠ 0`, a Dirichlet character is primitive exactly when all its local factors are. -/
theorem isPrimitive_iff_forall_isPrimitive_localFactor [NeZero N] {χ : DirichletCharacter R N} :
    χ.IsPrimitive ↔ ∀ p, (localFactor p χ).IsPrimitive := by
  refine ⟨fun hχ p ↦ isPrimitive_localFactor hχ p, fun h ↦ ?_⟩
  rw [isPrimitive_def, conductor_eq_prod_conductor_localFactor,
    Finset.prod_congr rfl fun p _ ↦ (isPrimitive_def _).mp (h p),
    ← Nat.prod_primeFactors_pow_factorization (NeZero.ne N)]

/-- The local factors of a character of order dividing `n` have order dividing `n`. -/
theorem localFactor_pow_eq_one {χ : DirichletCharacter R N} {n : ℕ} (hχ : χ ^ n = 1) (p : ℕ) :
    localFactor p χ ^ n = 1 := by
  rw [← map_pow, hχ, map_one]

/-- **The order of a character is the least common multiple of the orders of its local
factors**, for `N ≠ 0`. -/
theorem orderOf_eq_lcm_orderOf_localFactor [NeZero N] (χ : DirichletCharacter R N) :
    orderOf χ = N.primeFactors.lcm fun p ↦ orderOf (localFactor p χ) := by
  set L := N.primeFactors.lcm fun p ↦ orderOf (localFactor p χ)
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_)
    (Finset.lcm_dvd fun p _ ↦ orderOf_map_dvd (localFactor p) χ)
  -- each local factor is killed by `L`, hence so is the product of their lifts, `χ`
  have hpow (p : ℕ) (hp : p ∈ N.primeFactors) : localFactor p χ ^ L = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm hp)
  rw [← prod_changeLevel_localFactor χ, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun p hp ↦ by rw [← map_pow, hpow p hp, map_one]

/-- The local factors of a quadratic character are quadratic. -/
theorem _root_.MulChar.IsQuadratic.localFactor {R : Type*} [CommRing R]
    {χ : DirichletCharacter R N} (hχ : χ.IsQuadratic) (p : ℕ) :
    (localFactor p χ).IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec, localFactor_apply_unit]
    exact hχ _
  · exact Or.inl (MulChar.map_nonunit _ ha)

/-- For `N ≠ 0`, a Dirichlet character is quadratic exactly when all its local factors are. -/
theorem isQuadratic_iff_forall_isQuadratic_localFactor {R : Type*} [CommRing R] [NeZero N]
    {χ : DirichletCharacter R N} : χ.IsQuadratic ↔ ∀ p, (localFactor p χ).IsQuadratic :=
  ⟨fun hχ p ↦ hχ.localFactor p, fun h ↦ prod_changeLevel_localFactor χ ▸
    MulChar.isQuadratic_prod fun p _ ↦ (h p).changeLevel _⟩

end DirichletCharacter
