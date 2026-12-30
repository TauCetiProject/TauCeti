/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.AddCircle
public import TauCeti.Data.Nat.Prime.Basic
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.BigOperators.GroupWithZero.Units

/-!
# Kolyvagin's derivative sums

Fix natural numbers `K`, `k` and `e`, a Dirichlet character `ψ` mod `N` with values in a
`ℤ/k`-algebra `R`, and for each prime `q` a homomorphism `L q : (ℤ/q)ˣ → ℤ/k`. For a finite set `S`
of primes and shifts `d q ∈ ℤ/k`, `kolyvaginDerivativeSum K e ψ L S d` sends `G : ℚ/ℤ → ℤ/k` to

  `∑_{a ∈ (ℤ/K)ˣ} aᵉ ψ(a) (∏_{q ∈ S} ∑_{u ∈ (ℤ/q)ˣ} (L q u - d q) [u / q]) G (a / K)`,

where `[t]` translates a function on `ℚ/ℤ` by `t`: Kolyvagin's derivative operators at the primes of
`S`, followed by a twisted character sum at level `K`.

## Main results

* `TauCeti.GaloisRep.kolyvaginDerivativeSum_insert`: the derivative at one more prime.
* `TauCeti.GaloisRep.natCast_pow_mul_mul_kolyvaginDerivativeSum`: equivariance under the units mod
  `K`, which multiplies the sum by `aᵉ ψ(a)` and changes the shifts.
* `TauCeti.GaloisRep.kolyvaginDerivativeSum_eq_of_sum_eq`: if `G` satisfies the distribution
  relations at the primes of `S`, the sum does not depend on the shifts.
* `TauCeti.GaloisRep.natCast_pow_succ_mul_sub_one_mul_sum_eq_zero`: the relation for the character
  sum of a function `s` with `a s(x) - G(x) = s(a x)`, when the sum of `G` vanishes.

## References

* K. Rubin, *Kolyvagin's system of Gauss sums*, Arithmetic Algebraic Geometry (Texel 1989),
  Progr. Math. 89 (1991), 309–324, for the derivative operators.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press (2000).

## Provenance

Adapted from `New.OddPart.derivativeSum` and the lemmas after it in
`src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from grh-lean (https://github.com/lsernau/grh-lean,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). There
the target is the quotient `O / lⁿ` of a `ℤ_l`-algebra `O`; here it is any `ℤ/k`-algebra `R`.
-/

public section

open Finset Multiplicative

namespace TauCeti.GaloisRep

variable {R : Type*} [CommRing R] {k K N M e : ℕ} [NeZero K] [Algebra (ZMod k) R]
  {ψ : DirichletCharacter R N} {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod k)}
  {S : Finset Nat.Primes} {d f : Nat.Primes → ZMod k} {G G' : AddCircle (1 : ℚ) → ZMod k}

variable (K e ψ L S d) in
/-- **Kolyvagin's derivative sum**, sending `G : ℚ/ℤ → ℤ/k` to

  `∑_{a ∈ (ℤ/K)ˣ} aᵉ ψ(a) (∏_{q ∈ S} ∑_{u ∈ (ℤ/q)ˣ} (L q u - d q) [u / q]) G (a / K)`,

where `[t]` translates a function on `ℚ/ℤ` by `t`. Here `S` is the set of primes at which the
derivative is taken, `L q` is a homomorphism `(ℤ/q)ˣ → ℤ/k`, a discrete logarithm in the
applications, and `d q` is a shift of its values. In `aᵉ ψ(a)` the unit `a` is read as its
representative in `[0, K)`; no divisibility between `K`, the level `N` of `ψ` and `k` is assumed. -/
noncomputable def kolyvaginDerivativeSum : (AddCircle (1 : ℚ) → ZMod k) →ₗ[ZMod k] R :=
  (∑ a : (ZMod K)ˣ, LinearMap.smulRight
      ((a : ZMod K).val ^ e • LinearMap.proj (ZMod.toRatAddCircle K a))
      (ψ (a : ZMod K).val)) ∘ₗ
    Representation.asAlgebraHom (Representation.ofDistribMulAction (ZMod k)
      (Multiplicative (AddCircle (1 : ℚ)))ᵈᵐᵃ (AddCircle (1 : ℚ) → ZMod k))
      (∏ q ∈ S, ∑ u : (ZMod q)ˣ,
        MonoidAlgebra.single (DomMulAct.mk (ofAdd (ZMod.toRatAddCircle q u)))
          ((L q u).toAdd - d q))

/-- With no primes, the derivative sum is the twisted character sum `∑_a aᵉ ψ(a) G (a / K)`. -/
@[simp]
theorem kolyvaginDerivativeSum_empty :
    kolyvaginDerivativeSum K e ψ L ∅ d G = ∑ a : (ZMod K)ˣ,
      (((a : ZMod K).val ^ e : ℕ) * G (ZMod.toRatAddCircle K a)) • (ψ (a : ZMod K).val) := by
  simp [kolyvaginDerivativeSum]

/-- Adding a prime `q ∉ S` to the derivative sum over `S` replaces `G` by
`x ↦ ∑_u (L q u - d q) G (x + u / q)`, with `u` running over the units mod `q`. -/
@[simp]
theorem kolyvaginDerivativeSum_insert {q : Nat.Primes} (hq : q ∉ S) :
    kolyvaginDerivativeSum K e ψ L (insert q S) d G =
      kolyvaginDerivativeSum K e ψ L S d fun x ↦
        ∑ u : (ZMod q)ˣ, ((L q u).toAdd - d q) * G (x + ZMod.toRatAddCircle q u) := by
  have hD : Representation.asAlgebraHom (Representation.ofDistribMulAction (ZMod k)
      (Multiplicative (AddCircle (1 : ℚ)))ᵈᵐᵃ (AddCircle (1 : ℚ) → ZMod k))
      (∑ u : (ZMod q)ˣ, MonoidAlgebra.single (DomMulAct.mk (ofAdd (ZMod.toRatAddCircle q u)))
        ((L q u).toAdd - d q)) G =
      fun x ↦ ∑ u : (ZMod q)ˣ, ((L q u).toAdd - d q) * G (x + ZMod.toRatAddCircle q u) := by
    ext x
    simp [DomMulAct.smul_apply, add_comm, -MonoidAlgebra.single_sub]
  simp only [kolyvaginDerivativeSum, LinearMap.comp_apply, Finset.prod_insert hq,
    mul_comm _ (S.prod _), map_mul, mul_apply_eq_comp, hD]

/-- **Equivariance.** Let `K ∣ M`, `N ∣ K` and `k ∣ K`, let every prime of `S` divide `M`, and let
`c` be a unit mod `K`, represented by the natural number `a`. If `G x = G' (a x)` on the
`M`-torsion of `ℚ/ℤ` and `f q = L q v + d q` with `v ≡ a` mod `q` for each `q ∈ S`, then
`aᵉ ψ(a)` times the derivative sum of `G` with shifts `d` is the derivative sum of `G'` with
shifts `f`. -/
theorem natCast_pow_mul_mul_kolyvaginDerivativeSum (hM : K ∣ M) (hN : N ∣ K) (hk : k ∣ K)
    (hS : ∀ q ∈ S, (q : ℕ) ∣ M) {c : (ZMod K)ˣ} {a : ℕ} (ha : (c : ZMod K) = a)
    (hf : ∀ q ∈ S, ∃ v : (ZMod q)ˣ, f q = (L q v).toAdd + d q ∧ (v : ZMod q) = a)
    (hG : ∀ {x : AddCircle (1 : ℚ)}, M • x = 0 → G x = G' (a • x)) :
    ((a ^ e : ℕ) * ψ a : R) * kolyvaginDerivativeSum K e ψ L S d G =
      kolyvaginDerivativeSum K e ψ L S f G' := by
  induction S using Finset.induction generalizing G G' with
  | empty =>
    rw [kolyvaginDerivativeSum_empty, kolyvaginDerivativeSum_empty, Finset.mul_sum]
    refine Fintype.sum_equiv (.mulLeft c) _ _ fun u ↦ ?_
    have hMu : M • ZMod.toRatAddCircle K (u : ZMod K) = 0 := by
      rw [ZMod.nsmul_toRatAddCircle, (ZMod.natCast_eq_zero_iff M K).mpr hM, zero_mul, map_zero]
    have hval (n : ℕ) (hn : n ∣ K) :
        (((c : ZMod K) * u).val : ZMod n) = a * ((u : ZMod K).val : ZMod n) := by
      have : NeZero n := ⟨fun h ↦ NeZero.ne K (Nat.eq_zero_of_zero_dvd (h ▸ hn))⟩
      rw [ZMod.natCast_val, ZMod.cast_mul hn, ha, ZMod.cast_natCast hn, ZMod.natCast_val]
    have hpow : ((((c : ZMod K) * u).val ^ e : ℕ) : R) =
        (a ^ e : ℕ) * ((u : ZMod K).val ^ e : ℕ) := by
      rw [← map_natCast (algebraMap (ZMod k) R), ← map_natCast (algebraMap (ZMod k) R) (a ^ e),
        ← map_natCast (algebraMap (ZMod k) R) ((u : ZMod K).val ^ e), ← map_mul]
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, hval k hk, mul_pow]
    simp only [Equiv.coe_mulLeft, Algebra.smul_def, map_mul, map_natCast, hG hMu,
      ZMod.nsmul_toRatAddCircle, ← ha, Units.val_mul, hpow, hval N hN]
    ring
  | insert q S hq ih =>
    obtain ⟨hqM, hS⟩ := Finset.forall_mem_insert q S _ |>.mp hS
    obtain ⟨⟨v, hv_shift, hv⟩, hf⟩ := Finset.forall_mem_insert q S _ |>.mp hf
    rw [kolyvaginDerivativeSum_insert hq, kolyvaginDerivativeSum_insert hq]
    refine ih hS hf fun {x} hx ↦ Fintype.sum_equiv (.mulLeft v) _ _ fun u ↦ ?_
    have h_shift : (L q (v * u)).toAdd - f q = (L q u).toAdd - d q := by
      rw [map_mul, toAdd_mul, hv_shift]
      abel
    have h_arg : a • (x + ZMod.toRatAddCircle q u) =
        a • x + ZMod.toRatAddCircle q ((v * u : (ZMod q)ˣ) : ZMod q) := by
      rw [nsmul_add, ZMod.nsmul_toRatAddCircle, Units.val_mul, hv]
    simp only [Equiv.coe_mulLeft]
    rw [hG (ZMod.nsmul_add_toRatAddCircle_eq_zero hqM hx _), h_arg, h_shift]

omit [NeZero K] in
/-- For `r ≡ 1 mod K` with `N ∣ K` and `k ∣ K`, the scalar `rᵉ ψ(r)` is `1`. -/
private theorem natCast_pow_mul_eq_one (hN : N ∣ K) (hk : k ∣ K) {r : ℕ} (hr : r ≡ 1 [MOD K]) :
    ((r ^ e : ℕ) * ψ r : R) = 1 := by
  have h1 (n : ℕ) (hn : n ∣ K) : (r : ZMod n) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hr.of_dvd hn
  rw [h1 N hN, MulChar.map_one, mul_one, ← map_natCast (algebraMap (ZMod k) R), Nat.cast_pow,
    h1 k hk, one_pow, map_one]

/-- **The case of `r ≡ 1 mod K` prime to `S`.** Let `K ∣ M`, `N ∣ K` and `k ∣ K`, let every prime
of `S` divide `M`, and let `r ≡ 1 mod K` be prime to every prime of `S`. If `G x = G' (r x)` on the
`M`-torsion of `ℚ/ℤ`, the derivative sum of `G` with shifts `d` is that of `G'` with the shifts
`f q = L q r + d q`, where `r` is read as a unit mod `q`. -/
theorem kolyvaginDerivativeSum_eq_of_modEq_one (hM : K ∣ M) (hN : N ∣ K) (hk : k ∣ K)
    (hS : ∀ q ∈ S, (q : ℕ) ∣ M) {r : ℕ} (hr : r ≡ 1 [MOD K]) (hrS : ∀ q ∈ S, r.Coprime q)
    (hG : ∀ {x : AddCircle (1 : ℚ)}, M • x = 0 → G x = G' (r • x)) :
    kolyvaginDerivativeSum K e ψ L S d G = kolyvaginDerivativeSum K e ψ L S
      (fun q ↦ (L q (Function.invFun Units.val (r : ZMod q))).toAdd + d q) G' := by
  have r_unit {q : Nat.Primes} (hq : q ∈ S) : IsUnit (r : ZMod q) :=
    ⟨ZMod.unitOfCoprime r (hrS q hq), ZMod.coe_unitOfCoprime _ _⟩
  have h1 : ((1 : (ZMod K)ˣ) : ZMod K) = r := by
    rw [Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hr.symm
  rw [← natCast_pow_mul_mul_kolyvaginDerivativeSum hM hN hk hS h1
    (fun q hq ↦ ⟨_, rfl, Function.invFun_eq (r_unit hq)⟩) hG, natCast_pow_mul_eq_one hN hk hr,
    one_mul]

/-- `kolyvaginDerivativeSum` reads only the shifts at the primes of `S` and the values on the
`M`-torsion of `ℚ/ℤ`, for a multiple `M` of `K` and of the primes of `S`. -/
theorem kolyvaginDerivativeSum_congr (hM : K ∣ M)
    (hS : ∀ q ∈ S, (q : ℕ) ∣ M) (hf : ∀ q ∈ S, f q = d q)
    (hG : ∀ {x : AddCircle (1 : ℚ)}, M • x = 0 → G x = G' x) :
    kolyvaginDerivativeSum K e ψ L S d G = kolyvaginDerivativeSum K e ψ L S f G' := by
  induction S using Finset.induction generalizing G G' with
  | empty =>
    rw [kolyvaginDerivativeSum_empty, kolyvaginDerivativeSum_empty]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hG (by simpa using ZMod.nsmul_add_toRatAddCircle_eq_zero hM (nsmul_zero M) (a : ZMod K))]
  | insert q S hq ih =>
    obtain ⟨hqM, hS⟩ := Finset.forall_mem_insert q S _ |>.mp hS
    obtain ⟨hfq, hf⟩ := Finset.forall_mem_insert q S _ |>.mp hf
    rw [kolyvaginDerivativeSum_insert hq, kolyvaginDerivativeSum_insert hq]
    refine ih hS hf fun hx ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hfq, hG (ZMod.nsmul_add_toRatAddCircle_eq_zero hqM hx _)]

/-- **The relation for the character sum.** Let `N ∣ K` and `k ∣ K`, let `c` be a unit mod `K`
represented by `a`, and let `s : ℚ/ℤ → ℤ` and `G : ℚ/ℤ → ℤ/k` satisfy
`a s(x) - G x = s(a x)` mod `k` on the `K`-torsion. If the character sum of `G` vanishes, then
`aᵉ⁺¹ ψ(a) - 1` kills the character sum `∑_u s(u / K) uᵉ ψ(u)` of `s`. -/
theorem natCast_pow_succ_mul_sub_one_mul_sum_eq_zero (hN : N ∣ K) (hk : k ∣ K)
    {c : (ZMod K)ˣ} {a : ℕ} (ha : (c : ZMod K) = a) {s : AddCircle (1 : ℚ) → ℤ}
    (hG : ∀ {x : AddCircle (1 : ℚ)}, K • x = 0 → a • (s x : ZMod k) - G x = s (a • x))
    (h_zero : kolyvaginDerivativeSum K e ψ L ∅ d G = 0) :
    ((a ^ (e + 1) : ℕ) * ψ a - 1 : R) * ∑ u : (ZMod K)ˣ,
      (s (ZMod.toRatAddCircle K u) : R) * (((u : ZMod K).val ^ e : ℕ) * ψ (u : ZMod K).val) =
      0 := by
  let F : AddCircle (1 : ℚ) → ZMod k := fun x ↦ s x
  have h_sum : ∑ u : (ZMod K)ˣ,
      (s (ZMod.toRatAddCircle K u) : R) * (((u : ZMod K).val ^ e : ℕ) * ψ (u : ZMod K).val) =
      kolyvaginDerivativeSum K e ψ L ∅ d F := by
    rw [kolyvaginDerivativeSum_empty]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [F, Algebra.smul_def, map_mul, map_natCast, map_intCast]
    ring
  have h_equiv : ((a ^ e : ℕ) * ψ a : R) * kolyvaginDerivativeSum K e ψ L ∅ d (a • F - G) =
      kolyvaginDerivativeSum K e ψ L ∅ d F :=
    natCast_pow_mul_mul_kolyvaginDerivativeSum dvd_rfl hN hk (by simp) ha (by simp) fun hx ↦ hG hx
  have h_sub : kolyvaginDerivativeSum K e ψ L ∅ d (a • F - G) =
      (a : R) * kolyvaginDerivativeSum K e ψ L ∅ d F := by
    rw [map_sub, map_nsmul, h_zero, sub_zero, nsmul_eq_mul]
  rw [h_sub] at h_equiv
  rw [h_sum, sub_mul, one_mul, sub_eq_zero]
  calc _ = ((a ^ e : ℕ) * ψ a : R) * ((a : R) * kolyvaginDerivativeSum K e ψ L ∅ d F) := by
        push_cast
        ring
    _ = _ := h_equiv

/-- **Shift independence.** Let `K ∣ M`, `N ∣ K` and `k ∣ K`, let every prime of `S` divide `M`
and be `≡ 1 mod K`, and let `F : ℚ/ℤ → ℤ/k` satisfy the distribution relation
`∑_{b mod q} F (x + b / q) = F (q x)` for every `q ∈ S` and every `x` in the `M`-torsion. Then the
derivative sum of `F` over `S` does not depend on the shifts. -/
theorem kolyvaginDerivativeSum_eq_of_sum_eq (hM : K ∣ M) (hN : N ∣ K) (hk : k ∣ K)
    (hS_dvd : ∀ q ∈ S, (q : ℕ) ∣ M) (hS_one : ∀ q ∈ S, (q : ℕ) ≡ 1 [MOD K])
    {F : AddCircle (1 : ℚ) → ZMod k}
    (hF : ∀ q ∈ S, ∀ {x : AddCircle (1 : ℚ)}, M • x = 0 →
      ∑ b : ZMod q, F (x + ZMod.toRatAddCircle q b) = F ((q : ℕ) • x))
    (d f : Nat.Primes → ZMod k) :
    kolyvaginDerivativeSum K e ψ L S d F = kolyvaginDerivativeSum K e ψ L S f F := by
  classical
  induction S using Finset.strongInduction generalizing d f with
  | H S ih =>
  have step (T : Finset Nat.Primes) (hT : T ⊆ S) :
      kolyvaginDerivativeSum K e ψ L S (T.piecewise d f) F =
        kolyvaginDerivativeSum K e ψ L S f F := by
    induction T using Finset.induction with
    | empty => simp
    | insert r T hrT ihT =>
      obtain ⟨hr, hT⟩ := Finset.insert_subset_iff.mp hT
      refine .trans ?_ (ihT hT)
      have hr_not : r ∉ S.erase r := Finset.notMem_erase r S
      have h_dvd : ∀ q ∈ S.erase r, (q : ℕ) ∣ M := fun q hq ↦
        hS_dvd q (Finset.mem_of_mem_erase hq)
      let G₁ (x : AddCircle (1 : ℚ)) : ZMod k := ∑ u : (ZMod r)ˣ,
        ((L r u).toAdd - (insert r T).piecewise d f r) * F (x + ZMod.toRatAddCircle r u)
      let H (x : AddCircle (1 : ℚ)) : ZMod k := ∑ b : ZMod r, F (x + ZMod.toRatAddCircle r b)
      have h_vanish : kolyvaginDerivativeSum K e ψ L (S.erase r) ((insert r T).piecewise d f) H =
          kolyvaginDerivativeSum K e ψ L (S.erase r) ((insert r T).piecewise d f) F :=
        (kolyvaginDerivativeSum_eq_of_modEq_one hM hN hk h_dvd (hS_one r hr)
          (fun q hq ↦ (Nat.coprime_primes r.prop q.prop).mpr fun h ↦ hr_not (Subtype.ext h ▸ hq))
          (hF r hr)).trans <|
          ih _ (Finset.erase_ssubset hr) h_dvd (fun q hq ↦ hS_one q (Finset.mem_of_mem_erase hq))
            (fun q hq ↦ hF q (Finset.mem_of_mem_erase hq)) _ _
      rw [← Finset.insert_erase hr, kolyvaginDerivativeSum_insert hr_not,
        kolyvaginDerivativeSum_insert hr_not]
      calc kolyvaginDerivativeSum K e ψ L (S.erase r) ((insert r T).piecewise d f) G₁
          = kolyvaginDerivativeSum K e ψ L (S.erase r) ((insert r T).piecewise d f)
              (G₁ + (d r - f r) • (H - F)) := by
            rw [map_add, map_smul, map_sub, h_vanish, sub_self, smul_zero, add_zero]
        _ = kolyvaginDerivativeSum K e ψ L (S.erase r) (T.piecewise d f) _ :=
            kolyvaginDerivativeSum_congr hM h_dvd
              (fun q hq ↦ by simp [Finset.ne_of_mem_erase hq]) fun _ ↦ by
                simp only [G₁, H, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
                  Finset.piecewise_insert_self, Finset.piecewise_eq_of_notMem _ _ _ hrT,
                  Fintype.sum_eq_add_sum_units (fun b : ZMod r ↦ F (_ + ZMod.toRatAddCircle r b)),
                  map_zero, add_zero, add_sub_cancel_left, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                ring
  exact (kolyvaginDerivativeSum_congr hM hS_dvd (fun q hq ↦ by simp [hq]) fun _ ↦ rfl).trans
    (step S le_rfl)

end TauCeti.GaloisRep
