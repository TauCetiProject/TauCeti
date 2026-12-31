/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.DirichletCharacter.GaloisCharacter

/-!
# A power of the cyclotomic character times a Dirichlet character

Let `K` be a field, `l` a prime, `O` a `ℤ_l`-algebra and `ψ` an `O`-valued Dirichlet character mod
`N`, with `N` nonzero in `K`. This file defines the character `cycᵉ ψ : G_K → Oˣ`, for the `l`-adic
cyclotomic character `cyc`, and computes its action on the elements of an `O`-module killed by `lⁿ`
from the action of `G_K` on the `N lⁿ`-th roots of unity.

## Main definitions and results

* `TauCeti.GaloisRep.cyclotomicPowDirichlet`: the character `cycᵉ ψ`.
* `TauCeti.GaloisRep.cyclotomicPowDirichlet_smul`: if `g` raises the `N lⁿ`-th roots of unity to the
  power `a`, then `cycᵉ ψ` at `g` acts on `lⁿ`-torsion as `aᵉ ψ(a)`; in particular `cycᵉ ψ` and
  its inverse act trivially there when `g` fixes these roots of unity
  (`TauCeti.GaloisRep.cyclotomicPowDirichlet_smul_eq_self`).

## Provenance

Adapted from `src/Lib/Cyclotomic/Kolyvagin/DerivativeCocycles.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.GaloisRep

variable (K : Type*) [Field K] (l : ℕ) [Fact l.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[l] O]
  (e : ℕ) {N : ℕ}

/-- **The character `cycᵉ ψ`** of `G_K` with values in `Oˣ`, for the `l`-adic cyclotomic
character `cyc` and a Dirichlet character `ψ` mod `N`, seen on `G_K` through the cyclotomic
character mod `N` (`DirichletCharacter.toGalois`). -/
noncomputable def cyclotomicPowDirichlet [NeZero (N : K)] (ψ : DirichletCharacter O N) :
    Field.absoluteGaloisGroup K →* Oˣ :=
  ((Units.map (algebraMap ℤ_[l] O : ℤ_[l] →* O)).comp (localCyclotomicCharacter l K)) ^ e *
    ψ.toGalois K

variable {K l e} {ψ : DirichletCharacter O N}

/-- The value of `cycᵉ ψ` at `g` is `cyc(g)ᵉ ψ(χ_N(g))`, with `χ_N` the cyclotomic character mod
`N`. -/
@[simp]
theorem coe_cyclotomicPowDirichlet_apply [NeZero (N : K)] (g : Field.absoluteGaloisGroup K) :
    (cyclotomicPowDirichlet K l e ψ g : O) =
      algebraMap ℤ_[l] O (localCyclotomicCharacter l K g) ^ e *
        ψ (localModularCyclotomicCharacter K N g) := by
  simp [cyclotomicPowDirichlet]

/-- If `g` raises the `N lⁿ`-th roots of unity to the power `a`, then on an `O`-module element
killed by `lⁿ` the value of `cycᵉ ψ` at `g` acts as the scalar `aᵉ ψ(a)`. -/
theorem cyclotomicPowDirichlet_smul [NeZero (N : K)] {n : ℕ} [NeZero ((N * l ^ n : ℕ) : K)]
    {g : Field.absoluteGaloisGroup K} {a : ℕ}
    (hg : (localModularCyclotomicCharacter K (N * l ^ n) g : ZMod (N * l ^ n)) = a) {V : Type*}
    [AddCommGroup V] [Module O V] {x : V} (hx : l ^ n • x = 0) :
    (cyclotomicPowDirichlet K l e ψ g : O) • x = ((a ^ e : ℕ) * ψ a : O) • x := by
  have : NeZero ((l ^ n : ℕ) : K) :=
    ⟨fun h ↦ NeZero.ne ((N * l ^ n : ℕ) : K) (by rw [Nat.cast_mul, h, mul_zero])⟩
  have hl : (localModularCyclotomicCharacter K (l ^ n) g : ZMod (l ^ n)) = a :=
    coe_localModularCyclotomicCharacter_eq_of_dvd (dvd_mul_left (l ^ n) N) hg
  have hN : (localModularCyclotomicCharacter K N g : ZMod N) = a :=
    coe_localModularCyclotomicCharacter_eq_of_dvd (dvd_mul_right N (l ^ n)) hg
  have h_adic : ((l : ℤ_[l]) ^ n) ∣ (localCyclotomicCharacter l K g : ℤ_[l]) - a := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      toZModPow_localCyclotomicCharacter, hl, map_natCast, sub_self]
  obtain ⟨b, hb⟩ : ((l : O) ^ n) ∣
      algebraMap ℤ_[l] O (localCyclotomicCharacter l K g) ^ e - (a : O) ^ e := by
    simpa using map_dvd (algebraMap ℤ_[l] O) (h_adic.trans (sub_dvd_pow_sub_pow _ _ e))
  have hx' : ((l : O) ^ n) • x = 0 := by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hx]
  rw [coe_cyclotomicPowDirichlet_apply, hN, Nat.cast_pow]
  rw [sub_eq_iff_eq_add] at hb
  rw [hb, add_mul, add_smul, show (l : O) ^ n * b * ψ a = b * ψ a * (l : O) ^ n by ring, mul_smul,
    hx', smul_zero, zero_add]

/-- At an element `g` fixing the `N lⁿ`-th roots of unity, `cycᵉ ψ` acts trivially on an
`O`-module element killed by `lⁿ`. -/
theorem cyclotomicPowDirichlet_smul_eq_self [NeZero (N : K)] {n : ℕ}
    [NeZero ((N * l ^ n : ℕ) : K)] {g : Field.absoluteGaloisGroup K}
    (hg : localModularCyclotomicCharacter K (N * l ^ n) g = 1) {V : Type*} [AddCommGroup V]
    [Module O V] {x : V} (hx : l ^ n • x = 0) :
    (cyclotomicPowDirichlet K l e ψ g : O) • x = x := by
  rw [cyclotomicPowDirichlet_smul (a := 1) (by rw [hg, Units.val_one, Nat.cast_one]) hx]
  simp

/-- At an element `g` fixing the `N lⁿ`-th roots of unity, `(cycᵉ ψ)⁻¹` acts trivially on an
`O`-module element killed by `lⁿ`. -/
theorem inv_cyclotomicPowDirichlet_smul_eq_self [NeZero (N : K)] {n : ℕ}
    [NeZero ((N * l ^ n : ℕ) : K)] {g : Field.absoluteGaloisGroup K}
    (hg : localModularCyclotomicCharacter K (N * l ^ n) g = 1) {V : Type*} [AddCommGroup V]
    [Module O V] {x : V} (hx : l ^ n • x = 0) :
    ((cyclotomicPowDirichlet K l e ψ)⁻¹ g : O) • x = x := by
  conv_lhs => rw [← cyclotomicPowDirichlet_smul_eq_self (e := e) (ψ := ψ) hg hx]
  rw [inv_apply, smul_smul, Units.inv_mul, one_smul]

end TauCeti.GaloisRep
