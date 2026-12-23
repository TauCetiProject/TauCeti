/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.Cyclotomic.Kolyvagin.DerivativeSum
public import TauCeti.NumberTheory.Cyclotomic.Kolyvagin.Exponent
public import TauCeti.NumberTheory.DirichletCharacter.GaloisCharacter
public import TauCeti.NumberTheory.GaussSum.JacobiTypeQuotient.Family
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import Mathlib.Tactic.Module
import TauCeti.GroupTheory.SpecificGroups.Cyclic.DiscreteLog
import TauCeti.NumberTheory.Cyclotomic.Place.Decomposition
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup

/-!
# Kolyvagin's derivative cocycles from Gauss sums

Let `l` be a prime, `O` a `ℤ_l`-algebra, `ψ` an `O`-valued Dirichlet character mod `N` and
`Υ = cycᵉ⁺¹ ψ` (`TauCeti.GaloisRep.cyclotomicPowDirichlet`), with `cyc` the `l`-adic cyclotomic
character. Take a prime `p ≡ 1 mod N lⁿ ∏_{q ∈ P} q` for a finite set `P` of primes
`≡ 1 mod c N lⁿ`, a Jacobi family `J` for `p` (`TauCeti.IsJacobiFamily`, built from Gauss sums), and
`lⁿ`-th roots `y x` of the `J x`. For `S ⊆ P` and `g ∈ G_ℚ`, Kolyvagin's cocycle `κ S g ∈ O / lⁿ` is
the derivative sum (`TauCeti.GaloisRep.kolyvaginDerivativeSum`) over `S` of the exponents `t` with
`γ y(x) / (g γ g⁻¹) y(x) = ζᵗ`.

## Main definitions and results

* `TauCeti.GaloisRep.IsKolyvaginSystem`: a family of locally constant `Υ`-cocycles, one for each
  `S ⊆ P`, unramified away from `l`, `p` and `S`, vanishing at `γ`, and linked at each `q ∈ P` by
  the relation between Frobenius and inertia.
* `TauCeti.GaloisRep.exists_isKolyvaginSystem`: Kolyvagin's cocycles form such a system, and if
  `κ ∅` vanishes on the inertia group at a place above `p`, then `Υ γ - 1` kills the twisted
  Stickelberger sum `∑_a m_c(a / N lⁿ) aᵉ ψ(a)` in `O / lⁿ`.

## Provenance

Adapted from `New.OddPart.IsKolyvaginSystem`, `New.OddPart.exists_isKolyvaginSystem` and the lemmas
before them in `src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from grh-lean (https://github.com/lsernau/grh-lean,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). There
the vanishing set is `inertiaOff N l S`, the cocycles lie in `vanishingCocycles`, and places are
bundled structures; here the cocycles lie in `TauCeti.cocycleSelmerModule`, the vanishing set is
`TauCeti.GaloisRep.inertiaAbove` of the places of `ℚ` prime to `l`, `p` and `S`, intersected with
the kernel of the cyclotomic character mod `N`, and places are valuation subrings of the algebraic
closure of `ℚ`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

section Character

variable (l : ℕ) [Fact l.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[l] O] (e : ℕ) {N : ℕ}
  [NeZero N]

/-- **The character `cycᵉ ψ`** of `G_ℚ` with values in `Oˣ`, for the `l`-adic cyclotomic
character `cyc` and a Dirichlet character `ψ` mod `N`, seen on `G_ℚ` through the cyclotomic
character mod `N` (`DirichletCharacter.toGalois`). -/
noncomputable def cyclotomicPowDirichlet (ψ : DirichletCharacter O N) :
    Field.absoluteGaloisGroup ℚ →* Oˣ :=
  ((Units.map (algebraMap ℤ_[l] O : ℤ_[l] →* O)).comp (localCyclotomicCharacter l ℚ)) ^ e *
    ψ.toGalois ℚ

variable {l e} {ψ : DirichletCharacter O N}

theorem coe_cyclotomicPowDirichlet_apply (g : Field.absoluteGaloisGroup ℚ) :
    (cyclotomicPowDirichlet l e ψ g : O) =
      algebraMap ℤ_[l] O (localCyclotomicCharacter l ℚ g) ^ e *
        ψ (localModularCyclotomicCharacter ℚ N g) := by
  simp [cyclotomicPowDirichlet]

/-- If `g` raises the `N lⁿ`-th roots of unity to the power `a`, then on an `O`-module element
killed by `lⁿ` the value of `cycᵉ ψ` at `g` acts as the scalar `aᵉ ψ(a)`. -/
theorem cyclotomicPowDirichlet_smul {g : Field.absoluteGaloisGroup ℚ} {n a : ℕ}
    (hg : (localModularCyclotomicCharacter ℚ (N * l ^ n) g : ZMod (N * l ^ n)) = a) {V : Type*}
    [AddCommGroup V] [Module O V] {x : V} (hx : l ^ n • x = 0) :
    (cyclotomicPowDirichlet l e ψ g : O) • x = ((a ^ e : ℕ) * ψ a : O) • x := by
  have hl : (localModularCyclotomicCharacter ℚ (l ^ n) g : ZMod (l ^ n)) = a := by
    rw [← unitsMap_localModularCyclotomicCharacter ℚ (dvd_mul_left (l ^ n) N) g,
      ZMod.unitsMap_val, hg, ZMod.cast_natCast (dvd_mul_left (l ^ n) N)]
  have hN : (localModularCyclotomicCharacter ℚ N g : ZMod N) = a := by
    rw [← unitsMap_localModularCyclotomicCharacter ℚ (dvd_mul_right N (l ^ n)) g,
      ZMod.unitsMap_val, hg, ZMod.cast_natCast (dvd_mul_right N (l ^ n))]
  have h_adic : ((l : ℤ_[l]) ^ n) ∣ (localCyclotomicCharacter l ℚ g : ℤ_[l]) - a := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      toZModPow_localCyclotomicCharacter, hl, map_natCast, sub_self]
  obtain ⟨b, hb⟩ : ((l : O) ^ n) ∣
      algebraMap ℤ_[l] O (localCyclotomicCharacter l ℚ g) ^ e - (a : O) ^ e := by
    simpa using map_dvd (algebraMap ℤ_[l] O) (h_adic.trans (sub_dvd_pow_sub_pow _ _ e))
  have hx' : ((l : O) ^ n) • x = 0 := by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hx]
  rw [coe_cyclotomicPowDirichlet_apply, hN, Nat.cast_pow]
  rw [sub_eq_iff_eq_add] at hb
  rw [hb, add_mul, add_smul, show (l : O) ^ n * b * ψ a = b * ψ a * (l : O) ^ n by ring, mul_smul,
    hx', smul_zero, zero_add]

end Character

section Units

open Kolyvagin

local notation "Ω" => AlgebraicClosure ℚ

variable {m : ℕ} {ζ : Ωˣ} (hζ : IsPrimitiveRoot ζ m)

section Jacobi

/-! ### The exponents of a family whose `m`-th powers form a Jacobi family -/

variable {p : ℕ} {B : ValuationSubring Ω} {c M : ℕ} {y : AddCircle (1 : ℚ) → Additive Ωˣ}

/-- Let `m • y` be a Jacobi family at level `M`. If `σ` raises the `M`-th roots of unity to the
power `a`, then `σ (y x) / y (a x)` is an `m`-th root of unity, for every `x` killed by `M`. -/
private theorem nsmul_unitsAct_sub_eq_zero_of_isJacobiFamily [NeZero M]
    (hJ : IsJacobiFamily p B c M fun x ↦ (m • y x).toMul) {x : AddCircle (1 : ℚ)}
    (hx : M • x = 0) {σ : Gal(Ω/ℚ)} {a : ℕ} (ha : (cycMod M σ : ZMod M) = a) :
    m • (unitsAct σ (y x) - y (a • x)) = 0 := by
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω M
  set u := (hμ.isUnit (NeZero.ne M)).unit
  have huM : M • Additive.ofMul u = 0 :=
    Additive.toMul.injective (Units.ext (by simp [u, hμ.pow_eq_one]))
  have hσμ : σ μ = μ ^ a := by
    have := congr_arg (fun z : Additive Ωˣ ↦ (z.toMul : Ω)) (unitsAct_eq_nsmul σ huM)
    rw [ha, val_natCast_nsmul huM] at this
    simpa [u, coe_toMul_unitsAct] using this
  have h := hJ.map_apply hx (σ : Ω →+* Ω) hμ hσμ
  rw [nsmul_sub, ← map_nsmul, sub_eq_zero]
  exact Additive.toMul.injective (Units.ext h)

/-- Let `m • y` be a Jacobi family at level `M`, and let `x` be killed by `M`. Then
`commutatorLog` names the root of unity `γ y(x) / (g γ g⁻¹) y(x)`. -/
private theorem rootHom_commutatorLog_of_isJacobiFamily [NeZero m] [NeZero M]
    (hJ : IsJacobiFamily p B c M fun x ↦ (m • y x).toMul) {x : AddCircle (1 : ℚ)}
    (hx : M • x = 0) (γ g : Gal(Ω/ℚ)) :
    rootHom hζ (commutatorLog hζ γ (y x) g) =
      unitsAct γ (y x) - unitsAct (g * γ * g⁻¹) (y x) := by
  apply rootHom_commutatorLog
  -- The commutator `γ⁻¹ g γ g⁻¹` fixes the `M`-th roots of unity.
  have h1 : cycMod M (γ⁻¹ * (g * γ * g⁻¹)) = 1 := by
    simp only [map_mul, map_inv]
    rw [mul_comm (cycMod M g), mul_inv_cancel_right, inv_mul_cancel]
  have h := nsmul_unitsAct_sub_eq_zero_of_isJacobiFamily hJ hx
    (a := 1) (by rw [h1, Units.val_one, Nat.cast_one])
  rw [one_nsmul] at h
  have h' := congr_arg (unitsAct γ) h
  rw [map_nsmul, map_sub, ← unitsAct_mul, mul_inv_cancel_left, map_zero] at h'
  rw [nsmul_sub, sub_eq_zero] at h' ⊢
  exact h'.symm

/-- `M` kills `x + b / r` when it kills `x` and `r ∣ M`. -/
private theorem nsmul_add_toRatAddCircle_eq_zero {r : ℕ} (hrM : r ∣ M) {x : AddCircle (1 : ℚ)}
    (hx : M • x = 0) (b : ZMod r) : M • (x + ZMod.toRatAddCircle r b) = 0 := by
  rw [nsmul_add, hx, zero_add, nsmul_toRatAddCircle, (ZMod.natCast_eq_zero_iff _ _).mpr hrM,
    zero_mul, map_zero]

/-- The distribution relation for `y`: `(∏_{b mod r} y (x + b / r) / y (r x)) ^ m` has finite
order, for `r ∣ M` prime to `c` and `x` killed by `M`. -/
private theorem isOfFinAddOrder_nsmul_sum_sub
    (hJ : IsJacobiFamily p B c M fun x ↦ (m • y x).toMul) {x : AddCircle (1 : ℚ)}
    (hx : M • x = 0) {r : ℕ} [NeZero r] (hrM : r ∣ M) (hc : c.Coprime r) :
    IsOfFinAddOrder (m • (∑ b : ZMod r, y (x + ZMod.toRatAddCircle r b) - y (r • x))) := by
  have h := hJ.isOfFinOrder_prod_div hx r hrM hc
  rw [← isOfFinAddOrder_ofMul_iff] at h
  convert h using 1
  simp [nsmul_sub, Finset.sum_nsmul]

/-- **The distribution relation** for the exponents. Let `m • y` be a Jacobi family at level `M`,
and let `r ∣ M` be prime to `c`. For `x` killed by `M`, the sum of the exponents
`commutatorLog γ (y ·) g` over the points `x + b / r` is their value at `r x`. -/
private theorem sum_commutatorLog_eq_of_isJacobiFamily [NeZero m] [NeZero M]
    (hJ : IsJacobiFamily p B c M fun x ↦ (m • y x).toMul) {r : ℕ} [NeZero r] (hrM : r ∣ M)
    (hc : c.Coprime r) (γ g : Gal(Ω/ℚ)) {x : AddCircle (1 : ℚ)} (hx : M • x = 0) :
    ∑ b : ZMod r, commutatorLog hζ γ (y (x + ZMod.toRatAddCircle r b)) g =
      commutatorLog hζ γ (y (r • x)) g := by
  set D := ∑ b : ZMod r, y (x + ZMod.toRatAddCircle r b) - y (r • x) with hD
  have h_order : IsOfFinAddOrder (m • D) := isOfFinAddOrder_nsmul_sum_sub hJ hx hrM hc
  obtain ⟨k, k_pos, hk⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h_order
  have : NeZero (m * k) := ⟨Nat.mul_ne_zero (NeZero.ne m) k_pos.ne'⟩
  rw [← mul_nsmul] at hk
  have h_conj := unitsAct_conj γ g hk
  have h_level_r : M • (r • x) = 0 := by rw [smul_comm, hx, smul_zero]
  apply rootHom_injective hζ
  rw [map_sum, rootHom_commutatorLog_of_isJacobiFamily hζ hJ h_level_r]
  simp only [rootHom_commutatorLog_of_isJacobiFamily hζ hJ
    (nsmul_add_toRatAddCircle_eq_zero hrM hx _)]
  simp only [hD, map_sub, map_sum] at h_conj
  rw [Finset.sum_sub_distrib]
  exact sub_eq_sub_iff_sub_eq_sub.mp h_conj

/-- Let `m • y` be a Jacobi family at level `M`, with `K ∣ M`, `N ∣ K` and `m ∣ K`, and let every
prime of `I` divide `M` and be `≡ 1 mod c K`. For `S ⊆ I`, the derivative sum of the exponents
`x ↦ commutatorLog γ (y x) g` does not depend on the shifts. -/
private theorem kolyvaginDerivativeSum_commutatorLog_eq_of_isJacobiFamily [NeZero m] [NeZero M]
    {R : Type*} [CommRing R] {K N e : ℕ} [NeZero K] [Algebra (ZMod m) R]
    {ψ : DirichletCharacter R N} {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod m)}
    (hJ : IsJacobiFamily p B c M fun x ↦ (m • y x).toMul) (hM : K ∣ M) (hN : N ∣ K) (hm : m ∣ K)
    {I : Finset Nat.Primes} (hI_dvd : ∀ q ∈ I, (q : ℕ) ∣ M)
    (hI_one : ∀ q ∈ I, (q : ℕ) ≡ 1 [MOD c * K]) (γ g : Gal(Ω/ℚ)) {S : Finset Nat.Primes}
    (hS : S ⊆ I) (d f : Nat.Primes → ZMod m) :
    kolyvaginDerivativeSum K e ψ L S d (fun x ↦ commutatorLog hζ γ (y x) g) =
      kolyvaginDerivativeSum K e ψ L S f (fun x ↦ commutatorLog hζ γ (y x) g) :=
  kolyvaginDerivativeSum_eq_of_sum_eq hM hN hm hI_dvd (fun q hq ↦ (hI_one q hq).of_mul_left c)
    (fun q hq _ hx ↦ have : NeZero (q : ℕ) := ⟨q.prop.ne_zero⟩
      sum_commutatorLog_eq_of_isJacobiFamily hζ hJ (hI_dvd q hq)
        (Nat.Coprime.symm (by simpa using ((hI_one q hq).of_mul_right K).gcd_eq)) γ g hx)
    hS d f

/-- **The exponents at an inertia element.** Let `m • y` be a Jacobi family at level `M`, `m ∣ M`,
let `γ` raise the `M`-th roots of unity to the power `a`, and let `g` lie in the inertia group of a
place `A` where `m` is a unit, fix the `M`-th roots of unity and move `r` by `ζᵇ`. If
`(y x / r ^ {m_c(x)})ᵐ` is a unit at `A` for every `x` killed by `M`, then the exponent of `y x`
at `g` is `a m_c(x) b - m_c(a x) b` for such `x`. -/
private theorem nsmul_floorDiff_mul_sub_commutatorLog_eq_of_isFrob [NeZero m] [NeZero M]
    (hJ : IsJacobiFamily p B c M fun x ↦ (m • y x).toMul) (hM : m ∣ M) {γ : Gal(Ω/ℚ)} {a : ℕ}
    (ha : (cycMod M γ : ZMod M) = a) {g : Gal(Ω/ℚ)} {A : ValuationSubring Ω}
    (hg_cyc : cycMod M g = 1) (hg : A.IsFrob Gal(Ω/ℚ) 1 g) (hm : A.valuation (m : Ω) = 1)
    {b : ZMod m} {r : Additive Ωˣ} (hr : unitsAct g r - r = rootHom hζ b)
    (h_unit : ∀ {x : AddCircle (1 : ℚ)}, M • x = 0 →
      A.valuation ((m • (y x - AddCircle.floorDiff c x • r)).toMul : Ω) = 1)
    {x : AddCircle (1 : ℚ)} (hx : M • x = 0) :
    a • ((AddCircle.floorDiff c x : ZMod m) * b) - commutatorLog hζ γ (y x) g =
      (AddCircle.floorDiff c (a • x) : ZMod m) * b := by
  have hg1 : (cycMod M g : ZMod M) = (1 : ℕ) := by rw [hg_cyc, Units.val_one, Nat.cast_one]
  have h_gy : m • (unitsAct g (y x) - y x) = 0 := by
    simpa using nsmul_unitsAct_sub_eq_zero_of_isJacobiFamily hJ hx hg1
  have h_γy : m • (unitsAct γ (y x) - y (a • x)) = 0 :=
    nsmul_unitsAct_sub_eq_zero_of_isJacobiFamily hJ hx ha
  have hax : M • a • x = 0 := by rw [smul_comm, hx, smul_zero]
  -- `g` fixes the root of unity `γ y(x) / y(a x)`; `γ` raises `g y(x) / y(x)` to the power `a`
  have g_fix : unitsAct g (y (a • x)) =
      unitsAct g (unitsAct γ (y x)) - unitsAct γ (y x) + y (a • x) := by
    have h := unitsAct_eq_nsmul g h_γy
    rw [coe_cycMod_eq_of_dvd hM hg1, val_natCast_nsmul h_γy, one_nsmul, map_sub] at h
    rw [show unitsAct g (y (a • x)) = unitsAct g (unitsAct γ (y x)) -
      (unitsAct g (unitsAct γ (y x)) - unitsAct g (y (a • x))) by abel, h]
    abel
  have γ_pow : unitsAct γ (unitsAct g (y x)) - unitsAct γ (y x) = a • (unitsAct g (y x) - y x) := by
    rw [← map_sub, unitsAct_eq_nsmul γ h_gy, coe_cycMod_eq_of_dvd hM ha, val_natCast_nsmul h_gy]
  have c1 : unitsAct g (unitsAct γ (y x)) =
      unitsAct γ (unitsAct g (y x)) - unitsAct γ (y x) + unitsAct (g * γ * g⁻¹) (y x) := by
    have h := unitsAct_conj γ g h_gy
    have h1 : unitsAct (g * γ * g⁻¹) (unitsAct g (y x)) = unitsAct g (unitsAct γ (y x)) := by
      rw [← unitsAct_mul, ← unitsAct_mul, inv_mul_cancel_right]
    rw [map_sub, map_sub, h1] at h
    rw [h]
    abel
  have h_mem := sub_mem (sub_nsmul_mem_principal_of_isFrob (NeZero.ne m) hg (h_unit hax))
    (AddSubgroup.nsmul_mem _ (sub_nsmul_mem_principal_of_isFrob (NeZero.ne m) hg (h_unit hx)) a)
  refine eq_of_rootHom_sub_mem_principal hζ hm ?_
  convert h_mem using 1
  rw [map_sub, map_sub, map_nsmul, rootHom_commutatorLog_of_isJacobiFamily hζ hJ hx,
    ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul, map_zsmul, ← hr]
  simp only [map_sub, map_zsmul, one_nsmul]
  rw [g_fix, c1, γ_pow]
  module

/-- **The relation for the character sum.** Let `B` lie above the prime `p ≡ 1 mod K`, with
`N ∣ K` and `m ∣ K`, let `m • y` be a Jacobi family at level `K` for `p`, `B` and `c`, and let `γ`
raise the `K`-th roots of unity to the power `a`. If the derivative sum over no primes of the
exponents of `y` at `τ` vanishes for every `τ` in the inertia group of `B`, then
`aᵉ⁺¹ ψ(a) - 1` kills `∑_u m_c(u / K) uᵉ ψ(u)`. -/
private theorem natCast_pow_succ_mul_sub_one_mul_sum_floorDiff_eq_zero [NeZero m] {K : ℕ}
    [NeZero K] {R : Type*} [CommRing R] [Algebra (ZMod m) R] {N e : ℕ}
    {ψ : DirichletCharacter R N} {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod m)}
    (hJ : IsJacobiFamily p B c K fun x ↦ (m • y x).toMul) (hp : p.Prime)
    (hpB : B.valuation (p : Ω) < 1) (hpK : p ≡ 1 [MOD K]) (hN : N ∣ K) (hm : m ∣ K)
    {γ : Gal(Ω/ℚ)} {a : ℕ} (ha : (cycMod K γ : ZMod K) = a)
    (h_vanish : ∀ τ ∈ B.inertiaGroup Gal(Ω/ℚ),
      kolyvaginDerivativeSum K e ψ L ∅ 0 (fun x ↦ commutatorLog hζ γ (y x) τ) = 0) :
    ((a ^ (e + 1) : ℕ) * ψ a - 1 : R) * ∑ u : (ZMod K)ˣ,
      (AddCircle.floorDiff c (ZMod.toRatAddCircle K u) : R) *
        (((u : ZMod K).val ^ e : ℕ) * ψ (u : ZMod K).val) = 0 := by
  have hpK' : p.Coprime K := by simpa using hpK.gcd_eq
  have hmB : B.valuation (m : Ω) = 1 :=
    valuation_natCast_eq_one_of_coprime hp hpB (hpK'.coprime_dvd_right hm)
  obtain ⟨r, hr, τ, hτ, hτr⟩ := exists_mem_inertiaGroup_unitsAct_sub_eq hζ hp hpB hmB
  have hτ_cyc : cycMod K τ = 1 := by
    rw [cycMod_apply]
    exact ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_decompositionGroup hp hpB
      ((Nat.modEq_iff_dvd' hp.one_le).mp hpK.symm) _
      (ValuationSubring.inertiaGroup_le_decompositionGroup _ _ hτ)
  have hp0 : B.valuation (p : Ω) ≠ 0 :=
    (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have h_unit {x : AddCircle (1 : ℚ)} (hx : K • x = 0) :
      B.valuation ((m • (y x - AddCircle.floorDiff c x • r)).toMul : Ω) = 1 := by
    have e1 : m • (AddCircle.floorDiff c x • r) = AddCircle.floorDiff c x • (m • r) := by
      rw [← natCast_zsmul, smul_smul, mul_comm, ← smul_smul, natCast_zsmul]
    rw [nsmul_sub, e1, toMul_sub, toMul_zsmul, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
      map_div₀, map_zpow₀, hr, hJ.valuation_eq_zpow hx, div_self (zpow_ne_zero _ hp0)]
  refine natCast_pow_succ_mul_sub_one_mul_sum_eq_zero dvd_rfl hN hm ha (fun hx ↦ ?_)
    (h_vanish τ hτ)
  simpa only [mul_one] using nsmul_floorDiff_mul_sub_commutatorLog_eq_of_isFrob hζ hJ hm ha
    hτ_cyc ((B.mem_inertiaGroup_iff _).mp hτ) hmB hτr h_unit hx

/-- **The cocycle rule.** Let `m • y` be a Jacobi family at level `M`, with `K ∣ M`, `N ∣ K` and
`m ∣ K`, and let every prime of `I` divide `M` and be `≡ 1 mod c K`. Write `Λ h` for the derivative
sum over `I` of the exponents `x ↦ commutatorLog γ (y x) h`. If `g` raises the `M`-th roots of unity
to the power `a`, then `Λ (g g') = Λ g + aᵉ⁺¹ ψ(a) Λ g'`. -/
private theorem kolyvaginDerivativeSum_commutatorLog_mul_eq_of_isJacobiFamily [NeZero m]
    [NeZero M] {R : Type*} [CommRing R] {K N e : ℕ} [NeZero K] [Algebra (ZMod m) R]
    {ψ : DirichletCharacter R N} {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod m)}
    (hJ : IsJacobiFamily p B c M fun x ↦ (m • y x).toMul) (hM : K ∣ M) (hN : N ∣ K) (hm : m ∣ K)
    {I : Finset Nat.Primes} (hI_dvd : ∀ q ∈ I, (q : ℕ) ∣ M)
    (hI_one : ∀ q ∈ I, (q : ℕ) ≡ 1 [MOD c * K]) (γ g g' : Gal(Ω/ℚ)) {a : ℕ}
    (ha : (cycMod M g : ZMod M) = a) :
    kolyvaginDerivativeSum K e ψ L I 0 (fun x ↦ commutatorLog hζ γ (y x) (g * g')) =
      kolyvaginDerivativeSum K e ψ L I 0 (fun x ↦ commutatorLog hζ γ (y x) g) +
        ((a ^ (e + 1) : ℕ) * ψ a : R) *
          kolyvaginDerivativeSum K e ψ L I 0 (fun x ↦ commutatorLog hζ γ (y x) g') := by
  set F : Gal(Ω/ℚ) → AddCircle (1 : ℚ) → ZMod m := fun h x ↦ commutatorLog hζ γ (y x) h
  -- `F (g g') (a x) = F g (a x) + a F g' x`, carried to the derivative sums by equivariance
  have h_exponent {x : AddCircle (1 : ℚ)} (hx : M • x = 0) :
      (a • F g') x = (F (g * g') - F g) (a • x) := by
    have hax : M • a • x = 0 := by rw [smul_comm, hx, smul_zero]
    exact nsmul_exponent_eq_sub hζ (coe_cycMod_eq_of_dvd (hm.trans hM) ha)
      (nsmul_unitsAct_sub_eq_zero_of_isJacobiFamily hJ hx ha)
      (rootHom_commutatorLog_of_isJacobiFamily hζ hJ hx γ g')
      (rootHom_commutatorLog_of_isJacobiFamily hζ hJ hax γ (g * g'))
      (rootHom_commutatorLog_of_isJacobiFamily hζ hJ hax γ g)
  have a_unit {q : Nat.Primes} (hq : q ∈ I) : IsUnit (a : ZMod q) :=
    ⟨ZMod.unitsMap (hI_dvd q hq) (cycMod M g), by
      rw [ZMod.unitsMap_val, ha, ZMod.cast_natCast (hI_dvd q hq)]⟩
  set f : Nat.Primes → ZMod m := fun q ↦ (L q (Function.invFun Units.val (a : ZMod q))).toAdd
  have h_equiv := natCast_pow_mul_mul_kolyvaginDerivativeSum (e := e) (ψ := ψ) (L := L) (d := 0)
    (f := f) (G := a • F g') (G' := F (g * g') - F g) hM hN hm hI_dvd (coe_cycMod_eq_of_dvd hM ha)
    (fun q hq ↦ ⟨_, by simp [f], Function.invFun_eq (a_unit hq)⟩) h_exponent
  have h_shift (h : Gal(Ω/ℚ)) :
      kolyvaginDerivativeSum K e ψ L I f (F h) = kolyvaginDerivativeSum K e ψ L I 0 (F h) :=
    kolyvaginDerivativeSum_commutatorLog_eq_of_isJacobiFamily hζ hJ hM hN hm hI_dvd hI_one γ h
      subset_rfl f 0
  rw [map_nsmul, map_sub, h_shift, h_shift, nsmul_eq_mul] at h_equiv
  rw [← sub_eq_iff_eq_add', ← h_equiv]
  push_cast
  ring

/-- A prime `q` dividing `p - 1`, for a prime `p`, is prime to `p`. -/
private theorem coprime_of_dvd_sub_one {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (h : q ∣ p - 1) :
    q.Coprime p :=
  (Nat.coprime_primes hq hp).mpr fun hqp ↦ by
    have h2 := hp.two_le
    rw [← hqp] at h h2
    have := Nat.le_of_dvd (by omega) h
    omega

/-- **Frobenius and inertia for the exponents.** Let `m • y` be a Jacobi family at levels `M` and
`q M`, with `m ∣ M`, `q` prime to `M`, `c` prime to `q` and `q ∣ p - 1`, and let `L v = 1`. Let
`φ` be a Frobenius at a place `A` above `q`, and `τ` an element of the inertia group of `A` acting
on the `M`-torsion by `x + v u / q ↦ x + u / q`. For `x` killed by `M`, the exponents of
`y (x + u / q)` at `τ`, weighted by `L u`, sum to the exponent of `y (q x)` at `φ`. -/
private theorem sum_mul_commutatorLog_eq_of_isJacobiFamily [NeZero m] [NeZero M] {q : ℕ}
    [hq : Fact q.Prime] {L : (ZMod q)ˣ →* Multiplicative (ZMod m)}
    (hJ : IsJacobiFamily p B c M fun x ↦ (m • y x).toMul)
    (hJ_q : IsJacobiFamily p B c (q * M) fun x ↦ (m • y x).toMul) (hM : m ∣ M)
    (hq_cop : q.Coprime M) (hcq : c.Coprime q) (hp : p.Prime) (hqp : q ∣ p - 1)
    {v : (ZMod q)ˣ} (hv : L v = Multiplicative.ofAdd 1) {A : ValuationSubring Ω}
    (hqA : A.valuation (q : Ω) < 1) {τ φ : Gal(Ω/ℚ)} (hτ : τ ∈ A.inertiaGroup Gal(Ω/ℚ))
    (hτ_cyc : ∀ x : AddCircle (1 : ℚ), M • x = 0 → ∀ u : ZMod q,
      (cycMod (q * M) τ : ZMod (q * M)).val • (x + ZMod.toRatAddCircle q (v * u)) =
        x + ZMod.toRatAddCircle q u)
    (hφ : A.IsFrob Gal(Ω/ℚ) q φ) (γ : Gal(Ω/ℚ)) {x : AddCircle (1 : ℚ)} (hx : M • x = 0) :
    ∑ u : (ZMod q)ˣ, (L u).toAdd * commutatorLog hζ γ (y (x + ZMod.toRatAddCircle q u)) τ =
      commutatorLog hζ γ (y (q • x)) φ := by
  choose lg hlg using fun u : (ZMod q)ˣ ↦ ZMod.intCast_surjective (L u).toAdd
  set Y : ZMod q → Additive Ωˣ := fun b ↦ y (x + ZMod.toRatAddCircle q b)
  have hqp' : q.Coprime p := coprime_of_dvd_sub_one hq.out hp hqp
  have hMA : A.valuation (M : Ω) = 1 := valuation_natCast_eq_one_of_coprime hq.out hqA hq_cop
  have hmA : A.valuation (m : Ω) = 1 :=
    valuation_natCast_eq_one_of_coprime hq.out hqA (hq_cop.coprime_dvd_right hM)
  have h_level (b : ZMod q) : (q * M) • (x + ZMod.toRatAddCircle q b) = 0 := by
    rw [nsmul_add, nsmul_toRatAddCircle, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul,
      map_zero, add_zero, mul_comm, mul_nsmul, hx, nsmul_zero]
  have hx_q : M • (q • x) = 0 := by rw [smul_comm, hx, smul_zero]
  have hY0 : Y 0 = y x := by simp [Y]
  have h_unit (A' : ValuationSubring Ω) (hqA' : A'.valuation (q : Ω) < 1) (b : ZMod q) :
      A'.valuation ((m • Y b).toMul : Ω) = 1 :=
    hJ_q.valuation_eq_one (h_level b) A' (valuation_natCast_eq_one_of_coprime hq.out hqA' hqp')
  have h_cong (A' : ValuationSubring Ω) (hqA' : A'.valuation (q : Ω) < 1) (b : ZMod q) :
      m • (Y b - Y 0) ∈ principal A' := by
    have h := hJ.valuation_div_sub_one_lt_one hx hq.out hqp (b := ZMod.toRatAddCircle q b)
      (by rw [nsmul_toRatAddCircle, ZMod.natCast_self, zero_mul, map_zero]) A' hqA'
    rw [mem_principal, nsmul_sub, toMul_sub, Units.val_div_eq_div_val, hY0]
    exact h
  have h_lg_step (u : (ZMod q)ˣ) : (m : ℤ) ∣ lg (v * u) - lg u - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hlg, hlg, map_mul, hv, toAdd_mul, toAdd_ofAdd]
    ring
  have hφ_Y : m • (unitsAct φ (Y 0) - y (q • x)) = 0 := by
    rw [hY0]
    exact nsmul_unitsAct_sub_eq_zero_of_isJacobiFamily hJ hx (coe_cycMod_eq_of_isFrob hφ hMA)
  have hτ_Y (u : ZMod q) : m • (unitsAct τ (Y (v * u)) - Y u) = 0 := by
    have h := nsmul_unitsAct_sub_eq_zero_of_isJacobiFamily hJ_q (h_level (v * u)) (σ := τ)
      (ZMod.natCast_zmod_val _).symm
    rwa [hτ_cyc x hx u] at h
  have h_dist : IsOfFinAddOrder (m • (∑ b, Y b - y (q • x))) :=
    isOfFinAddOrder_nsmul_sum_sub hJ_q (x := x) (by
      rw [mul_comm, mul_nsmul, hx, nsmul_zero]) (dvd_mul_right q M) hcq
  apply eq_of_rootHom_sub_mem_principal hζ hmA
  have h_image : rootHom hζ (∑ u : (ZMod q)ˣ,
      (L u).toAdd * commutatorLog hζ γ (y (x + ZMod.toRatAddCircle q u)) τ -
        commutatorLog hζ γ (y (q • x)) φ) =
      ∑ u : (ZMod q)ˣ, lg u • (unitsAct γ (Y u) - unitsAct (τ * γ * τ⁻¹) (Y u)) -
        (unitsAct γ (y (q • x)) - unitsAct (φ * γ * φ⁻¹) (y (q • x))) := by
    rw [map_sub, map_sum, rootHom_commutatorLog_of_isJacobiFamily hζ hJ hx_q]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← hlg u, ← zsmul_eq_mul, map_zsmul,
      rootHom_commutatorLog_of_isJacobiFamily hζ hJ_q (h_level u)]
  rw [h_image]
  exact sum_sub_mem_principal (Y := Y) γ hqA ((A.mem_inertiaGroup_iff _).mp hτ) hφ h_unit h_cong
    h_lg_step hφ_Y hτ_Y h_dist

/-- **Frobenius and inertia for the derivative sums.** Let `M = K ∏_{r ∈ I} r` divide `p - 1`,
with `N ∣ K` and `m ∣ K`, let the primes of `I` and the prime `q ∉ I` be `≡ 1 mod c K`, with
`q ∣ p - 1`, and let `m • y` be a Jacobi family at every level dividing `p - 1`. For a Frobenius
`φ` at a place `A` above `q`, some `τ` in the inertia group of `A` has
`Λ (I ∪ {q}) τ = Λ I φ`, where `Λ S h` is the derivative sum over `S` of the exponents at `h`. -/
private theorem exists_mem_inertiaGroup_kolyvaginDerivativeSum_insert_eq [NeZero m] {R : Type*}
    [CommRing R] {K N e : ℕ} [NeZero K] [Algebra (ZMod m) R] {ψ : DirichletCharacter R N}
    {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod m)} (hp : p.Prime)
    (hJ : ∀ M : ℕ, M ∣ p - 1 → IsJacobiFamily p B c M fun x ↦ (m • y x).toMul)
    {I : Finset Nat.Primes} {M : ℕ} [NeZero M] (hM_eq : K * ∏ r ∈ I, (r : ℕ) = M) (hN : N ∣ K)
    (hm : m ∣ K) (hpM : M ∣ p - 1) (hI_one : ∀ r ∈ I, (r : ℕ) ≡ 1 [MOD c * K])
    {q : Nat.Primes} (hq_one : (q : ℕ) ≡ 1 [MOD c * K]) (hqI : q ∉ I) (hqp : (q : ℕ) ∣ p - 1)
    {v : (ZMod q)ˣ} (hv : L q v = Multiplicative.ofAdd 1) {A : ValuationSubring Ω}
    {φ : Gal(Ω/ℚ)} (hφ : A.IsFrob Gal(Ω/ℚ) q φ) (hqA : A.valuation (q : Ω) < 1)
    (γ : Gal(Ω/ℚ)) :
    ∃ τ ∈ A.inertiaGroup Gal(Ω/ℚ),
      kolyvaginDerivativeSum K e ψ L (insert q I) 0 (fun x ↦ commutatorLog hζ γ (y x) τ) =
        kolyvaginDerivativeSum K e ψ L I 0 (fun x ↦ commutatorLog hζ γ (y x) φ) := by
  have : Fact (q : ℕ).Prime := ⟨q.prop⟩
  have hKM : K ∣ M := hM_eq ▸ dvd_mul_right K _
  have hI_dvd (r : Nat.Primes) (hr : r ∈ I) : (r : ℕ) ∣ M :=
    hM_eq ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hr) K
  have hq_cop : (q : ℕ).Coprime M := by
    rw [← hM_eq]
    refine Nat.Coprime.mul_right (by simpa using (hq_one.of_mul_left c).gcd_eq)
      (Nat.Coprime.prod_right fun r hr ↦ (Nat.coprime_primes q.prop r.prop).mpr fun h ↦ hqI ?_)
    rwa [Subtype.ext h]
  have hMA : A.valuation (M : Ω) = 1 := valuation_natCast_eq_one_of_coprime q.prop hqA hq_cop
  obtain ⟨τ, hτ, hτ_cyc⟩ := exists_mem_inertiaGroup_nsmul_add_eq hqA hMA v
  refine ⟨τ, hτ, ?_⟩
  rw [kolyvaginDerivativeSum_insert hqI]
  simp only [Pi.zero_apply, sub_zero]
  rw [kolyvaginDerivativeSum_eq_of_prime hKM hN hm hI_dvd (hq_one.of_mul_left c) hqI
    (G' := fun x ↦ commutatorLog hζ γ (y x) φ) fun hx ↦
      sum_mul_commutatorLog_eq_of_isJacobiFamily hζ (hJ M hpM)
        (hJ _ (Nat.Coprime.mul_dvd_of_dvd_of_dvd hq_cop hqp hpM)) ((hm.trans hKM)) hq_cop
        (Nat.Coprime.symm (by simpa using (hq_one.of_mul_right K).gcd_eq)) hp hqp hv hqA hτ
        hτ_cyc hφ γ hx]
  exact kolyvaginDerivativeSum_commutatorLog_eq_of_isJacobiFamily hζ (hJ M hpM) hKM hN hm hI_dvd
    hI_one γ φ subset_rfl _ 0

/-- Away from `p`, an element of the inertia group of a place where `m` is a unit, fixing the
`M`-th roots of unity, has exponent `0` at every point killed by `M`. -/
private theorem commutatorLog_eq_zero_of_mem_inertiaGroup [NeZero m] [NeZero M]
    (hJ : IsJacobiFamily p B c M fun x ↦ (m • y x).toMul) (hM : m ∣ M) {g : Gal(Ω/ℚ)}
    {A : ValuationSubring Ω} (hg : g ∈ A.inertiaGroup Gal(Ω/ℚ)) (hg_cyc : cycMod M g = 1)
    (hmA : A.valuation (m : Ω) = 1) (hpA : A.valuation (p : Ω) = 1) (γ : Gal(Ω/ℚ))
    {x : AddCircle (1 : ℚ)} (hx : M • x = 0) : commutatorLog hζ γ (y x) g = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (cycMod M γ : ZMod M) = a := ⟨_, (ZMod.natCast_zmod_val _).symm⟩
  have h := nsmul_floorDiff_mul_sub_commutatorLog_eq_of_isFrob hζ hJ hM ha hg_cyc
    ((A.mem_inertiaGroup_iff _).mp hg) hmA (b := 0) (r := 0) (by rw [map_zero, map_zero, sub_zero])
    (fun hx' ↦ by simpa using hJ.valuation_eq_one hx' A hpA) hx
  simpa using h

end Jacobi

/-! ### Kolyvagin systems -/

/-- **A Kolyvagin system** for a character `Υ : G_ℚ → Oˣ` acting on an `O`-module `V`, an element
`γ ∈ G_ℚ`, a level `N`, primes `l` and `p` and a finite set `P` of primes: maps `κ S : G_ℚ → V`,
one for each `S ⊆ P`, such that
* `κ S` is a locally constant `Υ`-cocycle vanishing on the inertia groups, over `ℚ(ζ_N)`, of the
  places above neither `l`, `p` nor a prime of `S`;
* `κ S` vanishes at `γ`;
* for `q ∈ P ∖ S` and a Frobenius `φ` at a place `A` above `q`, `κ S φ` is a value of
  `κ (S ∪ {q})` on the inertia group of `A`. -/
structure IsKolyvaginSystem {O V : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    (Υ : Gal(Ω/ℚ) →* Oˣ) (γ : Gal(Ω/ℚ)) (N l p : ℕ) [NeZero N] (P : Finset Nat.Primes)
    (κ : Finset Nat.Primes → Gal(Ω/ℚ) → V) : Prop where
  /-- `κ S` is a locally constant `Υ`-cocycle vanishing on the inertia over `ℚ(ζ_N)` at the places
  above neither `l`, `p` nor a prime of `S`. -/
  mem_cocycleSelmerModule (S : Finset Nat.Primes) (hS : S ⊆ P) :
    κ S ∈ cocycleSelmerModule O V (fun g ↦ (Υ g : O))
      (inertiaAbove ℚ Ω {v | (l : 𝓞 ℚ) ∉ v.asIdeal ∧ (p : 𝓞 ℚ) ∉ v.asIdeal ∧
          ∀ q ∈ S, ((q : ℕ) : 𝓞 ℚ) ∉ v.asIdeal} ∩
        {g | localModularCyclotomicCharacter ℚ N g = 1}) ∅
  /-- `κ S` vanishes at `γ`. -/
  apply_eq_zero (S : Finset Nat.Primes) (hS : S ⊆ P) : κ S γ = 0
  /-- For `q ∈ P ∖ S` and a Frobenius `φ` at a place `A` above `q`, `κ S φ` is a value of
  `κ (S ∪ {q})` on the inertia group of `A`. -/
  exists_mem_inertiaGroup_eq (S : Finset Nat.Primes) (hS : S ⊆ P) (q : Nat.Primes) (hqP : q ∈ P)
    (hqS : q ∉ S) (A : ValuationSubring Ω) (φ : Gal(Ω/ℚ)) (hφ : A.IsFrob Gal(Ω/ℚ) q φ)
    (hqA : A.valuation (q : Ω) < 1) :
    ∃ τ ∈ A.inertiaGroup Gal(Ω/ℚ), κ (insert q S) τ = κ S φ

section System

variable {O R : Type*} [CommRing O] [CommRing R] [Algebra O R] {l n : ℕ} [Fact l.Prime]
  [Algebra ℤ_[l] O] [Algebra (ZMod (l ^ n)) R] {N e : ℕ} [NeZero N] {ψ : DirichletCharacter O N}
  {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod (l ^ n))} {p c : ℕ}
  {B : ValuationSubring Ω}
  {y : AddCircle (1 : ℚ) → Additive Ωˣ}

omit [Algebra O R] [Fact l.Prime] in
private theorem natCast_pow_eq_zero : ((l ^ n : ℕ) : R) = 0 := by
  rw [← map_natCast (algebraMap (ZMod (l ^ n)) R), ZMod.natCast_self, map_zero]

/-- `cycᵉ⁺¹ ψ (g)` acts on `R` as `aᵉ⁺¹ ψ(a)`, where `g` raises the `N lⁿ`-th roots of unity to the
power `a`. -/
private theorem cyclotomicPowDirichlet_smul_eq_mul {g : Gal(Ω/ℚ)} {a : ℕ}
    (hg : (cycMod (N * l ^ n) g : ZMod (N * l ^ n)) = a) (x : R) :
    (cyclotomicPowDirichlet l (e + 1) ψ g : O) • x =
      ((a ^ (e + 1) : ℕ) * ψ.ringHomComp (algebraMap O R) a : R) * x := by
  rw [cyclotomicPowDirichlet_smul hg (by rw [nsmul_eq_mul, natCast_pow_eq_zero, zero_mul]),
    Algebra.smul_def, map_mul, map_natCast, MulChar.ringHomComp_apply]

omit [Algebra ℤ_[l] O] in
/-- **The cocycles vanish away from `l`, `p` and `S`.** Let `lⁿ • y` be a Jacobi family at level
`M = N lⁿ ∏_{q ∈ S} q`. At an element `g` of the inertia group of a place above none of `l`, `p` and
the primes of `S`, fixing the `N`-th roots of unity, the derivative sum over `S` of the exponents
vanishes. -/
private theorem kolyvaginDerivativeSum_commutatorLog_eq_zero_of_mem_inertiaAbove {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ (l ^ n)) {S : Finset Nat.Primes}
    (hJ : IsJacobiFamily p B c (N * l ^ n * ∏ q ∈ S, (q : ℕ)) fun x ↦ (l ^ n • y x).toMul)
    (γ : Gal(Ω/ℚ)) {g : Gal(Ω/ℚ)} (hgI : g ∈ inertiaAbove ℚ Ω {v | (l : 𝓞 ℚ) ∉ v.asIdeal ∧
      (p : 𝓞 ℚ) ∉ v.asIdeal ∧ ∀ q ∈ S, ((q : ℕ) : 𝓞 ℚ) ∉ v.asIdeal}) (hgN : cycMod N g = 1) :
    kolyvaginDerivativeSum (N * l ^ n) e (ψ.ringHomComp (algebraMap O R)) L S 0
      (fun x ↦ commutatorLog hζ γ (y x) g) = 0 := by
  have hl := (Fact.out : l.Prime)
  have : NeZero (l ^ n) := ⟨pow_ne_zero n hl.ne_zero⟩
  have : NeZero (l ^ n * ∏ q ∈ S, (q : ℕ)) :=
    ⟨Nat.mul_ne_zero (NeZero.ne _) (Finset.prod_ne_zero_iff.mpr fun q _ ↦ q.prop.ne_zero)⟩
  have hM : N * l ^ n * ∏ q ∈ S, (q : ℕ) = N * (l ^ n * ∏ q ∈ S, (q : ℕ)) := mul_assoc _ _ _
  have : NeZero (N * l ^ n * ∏ q ∈ S, (q : ℕ)) := ⟨hM ▸ NeZero.ne _⟩
  obtain ⟨v, ⟨hlv, hpv, hSv⟩, A, hA, hgA⟩ := mem_inertiaAbove_iff.mp hgI
  rw [← ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup] at hgA
  have hlA : A.valuation (l : Ω) = 1 := valuation_natCast_eq_one_of_liesOver hA hlv
  have hcof : A.valuation ((l ^ n * ∏ q ∈ S, (q : ℕ) : ℕ) : Ω) = 1 := by
    rw [Nat.cast_mul, map_mul, Nat.cast_pow, map_pow, hlA, one_pow, one_mul, Nat.cast_prod,
      map_prod]
    exact Finset.prod_eq_one fun q hq ↦ valuation_natCast_eq_one_of_liesOver hA (hSv q hq)
  -- `g` fixes the `M`-th roots of unity
  have key (M' : ℕ) [NeZero M'] (h : M' = N * (l ^ n * ∏ q ∈ S, (q : ℕ))) : cycMod M' g = 1 := by
    subst h
    exact cycMod_mul_eq_one_of_mem_inertiaGroup hgA hcof hgN
  have hmA : A.valuation ((l ^ n : ℕ) : Ω) = 1 := by rw [Nat.cast_pow, map_pow, hlA, one_pow]
  refine (kolyvaginDerivativeSum_congr (G' := 0) (dvd_mul_right _ _) (dvd_mul_right N _)
    (dvd_mul_left _ N) (fun q hq ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) _)
    (fun _ _ ↦ rfl) fun hx ↦ ?_).trans (map_zero _)
  exact commutatorLog_eq_zero_of_mem_inertiaGroup hζ hJ (dvd_mul_left _ N |>.trans
    (dvd_mul_right _ _)) hgA (key _ hM) hmA (valuation_natCast_eq_one_of_liesOver hA hpv) γ hx

/-- **Kolyvagin's cocycles are cocycles.** Let `lⁿ • y` be a Jacobi family at level
`M = N lⁿ ∏_{q ∈ S} q`, with the primes of `S` `≡ 1 mod c N lⁿ`. Then `g ↦` the derivative sum over
`S` of the exponents at `g` is a locally constant `cycᵉ⁺¹ ψ`-cocycle vanishing on the inertia over
`ℚ(ζ_N)` at the places above none of `l`, `p` and the primes of `S`. -/
private theorem kolyvaginDerivativeSum_commutatorLog_mem_cocycleSelmerModule {ζ : Ωˣ}
    (hζ : IsPrimitiveRoot ζ (l ^ n)) {S : Finset Nat.Primes}
    (hJ : IsJacobiFamily p B c (N * l ^ n * ∏ q ∈ S, (q : ℕ)) fun x ↦ (l ^ n • y x).toMul)
    (hS_one : ∀ q ∈ S, (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)]) (γ : Gal(Ω/ℚ)) :
    (fun g ↦ kolyvaginDerivativeSum (N * l ^ n) e (ψ.ringHomComp (algebraMap O R)) L S 0
        fun x ↦ commutatorLog hζ γ (y x) g) ∈
      cocycleSelmerModule O R (fun g : Gal(Ω/ℚ) ↦ (cyclotomicPowDirichlet l (e + 1) ψ g : O))
        (inertiaAbove ℚ Ω {v | (l : 𝓞 ℚ) ∉ v.asIdeal ∧ (p : 𝓞 ℚ) ∉ v.asIdeal ∧
            ∀ q ∈ S, ((q : ℕ) : 𝓞 ℚ) ∉ v.asIdeal} ∩
          {g : Gal(Ω/ℚ) | localModularCyclotomicCharacter ℚ N g = 1}) ∅ := by
  set M := N * l ^ n * ∏ q ∈ S, (q : ℕ)
  have hl := (Fact.out : l.Prime)
  have : NeZero (l ^ n) := ⟨pow_ne_zero n hl.ne_zero⟩
  have : NeZero (N * l ^ n) := ⟨Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne _)⟩
  have : NeZero M :=
    ⟨Nat.mul_ne_zero (NeZero.ne _) (Finset.prod_ne_zero_iff.mpr fun q _ ↦ q.prop.ne_zero)⟩
  have hKM : N * l ^ n ∣ M := dvd_mul_right _ _
  have hS_dvd (q : Nat.Primes) (hq : q ∈ S) : (q : ℕ) ∣ M :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) _
  refine mem_cocycleSelmerModule_iff.mpr ⟨?_, fun g g' ↦ ?_,
    fun g hg ↦ kolyvaginDerivativeSum_commutatorLog_eq_zero_of_mem_inertiaAbove hζ hJ γ hg.1 hg.2,
    fun _ h ↦ absurd h (Set.notMem_empty _)⟩
  · -- the derivative sums read only the finitely many exponents on the `M`-torsion
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
    filter_upwards [Filter.eventually_all.mpr fun b : ZMod M ↦
      (isLocallyConstant_commutatorLog hζ γ (y (ZMod.toRatAddCircle M b))).eventually_eq g]
      with g' hg'
    refine kolyvaginDerivativeSum_congr hKM (dvd_mul_right N _) (dvd_mul_left _ N) hS_dvd
      (fun _ _ ↦ rfl) fun hx ↦ ?_
    obtain ⟨b, rfl⟩ := ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero _ hx
    exact hg' b
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, (cycMod M g : ZMod M) = a := ⟨_, (ZMod.natCast_zmod_val _).symm⟩
    rw [kolyvaginDerivativeSum_commutatorLog_mul_eq_of_isJacobiFamily hζ hJ hKM
      (dvd_mul_right N _) (dvd_mul_left _ N) hS_dvd hS_one γ g g' ha]
    congr 1
    exact (cyclotomicPowDirichlet_smul_eq_mul (coe_cycMod_eq_of_dvd hKM ha) _).symm

/-- **Kolyvagin's cocycles form a Kolyvagin system.** Let `B` lie above the prime
`p ≡ 1 mod N lⁿ ∏_{q ∈ P} q`, let the primes of `P` be `≡ 1 mod c N lⁿ` with `L q v = 1` for some
`v`, and let `lⁿ • y` be a Jacobi family at every level dividing `p - 1`. Then the derivative sums
of the exponents `commutatorLog γ (y x) g` form a Kolyvagin system for `cycᵉ⁺¹ ψ`. -/
private theorem isKolyvaginSystem_of_isJacobiFamily {ζ : Ωˣ} (hζ : IsPrimitiveRoot ζ (l ^ n))
    (hp : p.Prime)
    (hJ : ∀ M : ℕ, M ∣ p - 1 → IsJacobiFamily p B c M fun x ↦ (l ^ n • y x).toMul)
    {P : Finset Nat.Primes} (hP_one : ∀ q ∈ P, (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)])
    (hp_one : p ≡ 1 [MOD N * l ^ n * ∏ q ∈ P, (q : ℕ)])
    (hL : ∀ q ∈ P, ∃ v : (ZMod q)ˣ, L q v = Multiplicative.ofAdd 1) (γ : Gal(Ω/ℚ)) :
    IsKolyvaginSystem (cyclotomicPowDirichlet l (e + 1) ψ) γ N l p P fun S g ↦
      kolyvaginDerivativeSum (N * l ^ n) e (ψ.ringHomComp (algebraMap O R)) L S 0
        fun x ↦ commutatorLog hζ γ (y x) g := by
  have hl := (Fact.out : l.Prime)
  have : NeZero (l ^ n) := ⟨pow_ne_zero n hl.ne_zero⟩
  have : NeZero (N * l ^ n) := ⟨Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne _)⟩
  have hp1 : N * l ^ n * ∏ q ∈ P, (q : ℕ) ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).mp hp_one.symm
  have hpM {S : Finset Nat.Primes} (hS : S ⊆ P) : N * l ^ n * ∏ q ∈ S, (q : ℕ) ∣ p - 1 :=
    (Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset S P _ hS)).trans hp1
  refine ⟨fun S hS ↦ kolyvaginDerivativeSum_commutatorLog_mem_cocycleSelmerModule hζ
      (hJ _ (hpM hS)) (fun q hq ↦ hP_one q (hS hq)) γ, fun S _ ↦ ?_,
    fun S hS q hqP hqS A φ hφ hqA ↦ ?_⟩
  · simp only [commutatorLog_self]
    exact map_zero _
  · obtain ⟨v, hv⟩ := hL q hqP
    have : NeZero (N * l ^ n * ∏ r ∈ S, (r : ℕ)) :=
      ⟨Nat.mul_ne_zero (NeZero.ne _) (Finset.prod_ne_zero_iff.mpr fun q _ ↦ q.prop.ne_zero)⟩
    exact exists_mem_inertiaGroup_kolyvaginDerivativeSum_insert_eq hζ hp hJ rfl
      (dvd_mul_right N _) (dvd_mul_left _ N) (hpM hS) (fun r hr ↦ hP_one r (hS hr)) (hP_one q hqP)
      hqS (((Finset.dvd_prod_of_mem _ hqP).trans (dvd_mul_left _ _)).trans hp1) hv hφ hqA γ

end System

/-- **`m`-th roots of a Jacobi family.** For a prime `p`, a place `B` of `Ω` and `c`, `m ≠ 0`, some
`y : ℚ/ℤ → Ωˣ` has `m • y` a Jacobi family at every level dividing `p - 1`. -/
private theorem exists_forall_isJacobiFamily_nsmul (m : ℕ) [NeZero m] {p : ℕ} (hp : p.Prime)
    (B : ValuationSubring Ω) (c : ℕ) : ∃ y : AddCircle (1 : ℚ) → Additive Ωˣ,
      ∀ M : ℕ, M ∣ p - 1 → IsJacobiFamily p B c M fun x ↦ (m • y x).toMul := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p * (p - 1)) := ⟨Nat.mul_ne_zero hp.ne_zero (by have := hp.two_le; omega)⟩
  obtain ⟨J, hJ⟩ := exists_isJacobiFamily (p := p) B c
  choose w hw using fun x ↦ IsAlgClosed.exists_pow_nat_eq ((J x : Ωˣ) : Ω) (NeZero.pos m)
  have hw0 (x : AddCircle (1 : ℚ)) : w x ≠ 0 := fun h ↦
    Units.ne_zero (J x) (by rw [← hw x, h, zero_pow (NeZero.ne _)])
  refine ⟨fun x ↦ Additive.ofMul (Units.mk0 (w x) (hw0 x)), fun M hM ↦ ?_⟩
  convert hJ M hM using 1
  exact funext fun x ↦ Units.ext (by rw [toMul_nsmul, Units.val_pow_eq_pow_val]; exact hw x)

/-- **Kolyvagin's cocycles.** Let `l` be a prime, `O` a `ℤ_l`-algebra, `ψ` a Dirichlet character
mod `N ≠ 0` with values in `O`, and `Υ = cycᵉ⁺¹ ψ` (`cyclotomicPowDirichlet`), with `cyc` the
`l`-adic cyclotomic character. Let `γ ∈ G_ℚ`, let `P` be a finite set of primes `≡ 1 mod c N lⁿ`,
and let `B` be a place of `Ω = ℚᵃˡᵍ` above a prime `p ≡ 1 mod N lⁿ ∏_{q ∈ P} q`. There are maps
`κ S : G_ℚ → O / lⁿ`, one for each finite set `S` of primes, that form a Kolyvagin system
(`IsKolyvaginSystem`) for `Υ`, `γ`, `N`, `l`, `p` and `P`, such that if `κ ∅` vanishes on the
inertia group of `B`, then `Υ γ - 1` kills `∑_a m_c(a / N lⁿ) aᵉ ψ(a)` in `O / lⁿ`, where `a` runs
over the units mod `N lⁿ`, read as integers in `[0, N lⁿ)`, and `m_c = AddCircle.floorDiff c`. -/
theorem exists_isKolyvaginSystem {O : Type*} [CommRing O] {l n : ℕ} [Fact l.Prime]
    [Algebra ℤ_[l] O] {N : ℕ} [NeZero N] (ψ : DirichletCharacter O N) (e c : ℕ) (γ : Gal(Ω/ℚ))
    {P : Finset Nat.Primes} (hP_one : ∀ q ∈ P, (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)]) {p : ℕ}
    (hp : p.Prime) (hp_one : p ≡ 1 [MOD N * l ^ n * ∏ q ∈ P, (q : ℕ)])
    {B : ValuationSubring Ω} (hpB : B.valuation (p : Ω) < 1) :
    ∃ κ : Finset Nat.Primes → Gal(Ω/ℚ) → O ⧸ Ideal.span {(l : O) ^ n},
      IsKolyvaginSystem (cyclotomicPowDirichlet l (e + 1) ψ) γ N l p P κ ∧
      ((∀ τ ∈ B.inertiaGroup Gal(Ω/ℚ), κ ∅ τ = 0) →
        (cyclotomicPowDirichlet l (e + 1) ψ γ - 1 : O) •
          Ideal.Quotient.mk (Ideal.span {(l : O) ^ n}) (∑ a : (ZMod (N * l ^ n))ˣ,
            (AddCircle.floorDiff c (ZMod.toRatAddCircle (N * l ^ n) a) : O) *
              (((a : ZMod (N * l ^ n)).val ^ e : ℕ) * ψ (a : ZMod (N * l ^ n)).val)) = 0) := by
  have hl := (Fact.out : l.Prime)
  have : NeZero (l ^ n) := ⟨pow_ne_zero n hl.ne_zero⟩
  have : NeZero (N * l ^ n) := ⟨Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne _)⟩
  set I := Ideal.span {(l : O) ^ n}
  let : Algebra (ZMod (l ^ n)) (O ⧸ I) :=
    ((Ideal.quotientMap I (Int.castRingHom O) (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      simp [I])).comp
      (Int.quotientSpanNatEquivZMod (l ^ n)).symm.toRingHom).toAlgebra
  -- a primitive `lⁿ`-th root of unity
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (l ^ n)
  have hζ : IsPrimitiveRoot (hμ.isUnit (NeZero.ne _)).unit (l ^ n) :=
    IsPrimitiveRoot.coe_units_iff.mp (by rwa [IsUnit.unit_spec])
  obtain ⟨y, hJy⟩ := exists_forall_isJacobiFamily_nsmul (l ^ n) hp B c
  -- discrete logarithms mod `lⁿ` at the primes of `P`
  have hL' (q : Nat.Primes) : ∃ L : (ZMod q)ˣ →* Multiplicative (ZMod (l ^ n)),
      q ∈ P → ∃ v, L v = Multiplicative.ofAdd 1 := by
    by_cases hq : q ∈ P
    · obtain ⟨L, v, hv⟩ := ZMod.exists_monoidHom_units_eq_ofAdd_one q.prop
        (((hP_one q hq).of_mul_left c).of_mul_left N)
      exact ⟨L, fun _ ↦ ⟨v, hv⟩⟩
    · exact ⟨1, fun h ↦ absurd h hq⟩
  choose L hL using hL'
  refine ⟨_, isKolyvaginSystem_of_isJacobiFamily (R := O ⧸ I) (e := e) (ψ := ψ) (L := L) hζ hp
    hJy hP_one hp_one hL γ, fun h_vanish ↦ ?_⟩
  -- the relation is proved at the level `N lⁿ`
  have hp_base : p ≡ 1 [MOD N * l ^ n] := Nat.ModEq.of_dvd (dvd_mul_right _ _) hp_one
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (cycMod (N * l ^ n) γ : ZMod (N * l ^ n)) = a :=
    ⟨_, (ZMod.natCast_zmod_val _).symm⟩
  have h := natCast_pow_succ_mul_sub_one_mul_sum_floorDiff_eq_zero hζ
    (hJy _ ((Nat.modEq_iff_dvd' hp.one_le).mp hp_base.symm)) hp hpB hp_base (dvd_mul_right N _)
    (dvd_mul_left _ N) ha (R := O ⧸ I) (e := e) (ψ := ψ.ringHomComp (algebraMap O (O ⧸ I)))
    (L := L) h_vanish
  have e1 : Ideal.Quotient.mk I (∑ a : (ZMod (N * l ^ n))ˣ,
      (AddCircle.floorDiff c (ZMod.toRatAddCircle (N * l ^ n) a) : O) *
        (((a : ZMod (N * l ^ n)).val ^ e : ℕ) * ψ (a : ZMod (N * l ^ n)).val)) =
      ∑ u : (ZMod (N * l ^ n))ˣ, (AddCircle.floorDiff c (ZMod.toRatAddCircle (N * l ^ n) u) :
        O ⧸ I) * (((u : ZMod (N * l ^ n)).val ^ e : ℕ) *
          ψ.ringHomComp (algebraMap O (O ⧸ I)) (u : ZMod (N * l ^ n)).val) := by
    simp only [map_sum, map_mul, map_intCast, map_natCast, MulChar.ringHomComp_apply,
      Ideal.Quotient.algebraMap_eq]
  rw [sub_smul, one_smul, cyclotomicPowDirichlet_smul_eq_mul ha, e1, ← sub_one_mul]
  exact h

end Units

end TauCeti.GaloisRep
