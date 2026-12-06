/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump

/-!
# Period-twisting of Hodge–Tate maps and jumps

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump`, we establish how twisting a
representation `ρ` by an eventually scalar factor `a : Γ → R` (meaning
`∀ x, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x`) shifts Hodge–Tate weight spaces and jumps when
accompanied by a nonzero period `y : ℂ_[p]` satisfying
`γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y` near `1`:

* `PadicComplex.smul_mem_hodgeTateMaps_iff`: scalar multiplication `f ↦ y • f` sends `f` into
  `hodgeTateMaps j ρ' γ (u + v)` iff `f ∈ hodgeTateMaps j ρ γ u`.
* `PadicComplex.hodgeTateMaps.twistEquiv`: scalar multiplication by `y` induces a
  `PadicAlgCl p`-linear equivalence
  `hodgeTateMaps j ρ γ u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ' γ (u + v)`.
* `PadicComplex.hodgeTateJump_twist_of_period`: under the same period-twisting hypothesis,
  `hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u`.
* `PadicComplex.forall_count_map_add_hodgeTateJump_twist_iff_of_period`,
  `PadicComplex.hasHodgeTateJumps_twist_iff_of_period`, and
  `PadicComplex.hasHodgeTateJumps_twist_of_period`: twisting shifts pointwise jump-count relations
  and the Hodge–Tate jump multiset equivalently by `(· + v)`.
* `PadicComplex.hasHodgeTateJumps_of_period`: when `Set.range j ∈ 𝓝 1`, `T` is a finite free
  `R`-module (with `StrongRankCondition R`) with eventually fixed scalars `γ r`, and `Γ` acts via
  `a g` admitting a nonzero period `y` of weight `v`, the jump multiset is
  `Multiset.replicate (Module.finrank R T) v`.
* `PadicComplex.hodgeTateJump_twist_of_cyclotomic`: the period-free cyclotomic specialization
  (`y = 1`) when `γ (a g) = twist c (j g).toRingEquiv` near `1`, shifting jumps by `-c`.
* `PadicComplex.mem_Icc_of_hodgeTateJump_ne_zero_of_cyclotomic_twist`: when
  `γ (a g) = twist (-d) (j g).toRingEquiv` near `1`, twisting by `a` shifts Hodge–Tate jumps at `γ`
  bounded by `d` in absolute value into `[0, 2d]`.
* `PadicComplex.hasHodgeTateJumps_of_cyclotomic`: when `Set.range j ∈ 𝓝 1`, `T` is a finite free
  `R`-module with eventually fixed scalars `γ r`, and `Γ` acts via `a g` with
  `γ (a g) = twist c (j g).toRingEquiv` near `1`, the jump multiset is
  `Multiset.replicate (Module.finrank R T) (-c)`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §2.
* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic, PBC): `src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean`
  (`New.Period.jump_twist_of_period`, `New.Period.jump_twist_cyclotomicGp`,
  `New.Period.hasJumps_of_cyclotomicGp_zpow`) and `src/Lib/PadicHodge/Limit/TraceLimit.lean` at
  commit `72fead102f663d5c7a407964a13dc0cf9d977207` (`isCrystallineUpTo_tateTwistHom`).
-/

public section

open Topology Filter Module

namespace PadicComplex

section Twist

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ ρ' : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- Membership criterion for period-twisted Hodge–Tate maps: if `ρ' g x = a g • ρ g x` near `1`
for each `x` and a nonzero period `y : ℂ_[p]` satisfies
`γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y` near `1`, then `y • f` is a Hodge–Tate map
of weight `u + v` for `ρ'` iff `f` is a Hodge–Tate map of weight `u` for `ρ`. -/
theorem smul_mem_hodgeTateMaps_iff (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ)
    (f : T →ₛₗ[γ] ℂ_[p]) :
    y • f ∈ hodgeTateMaps j ρ' γ (u + v) ↔ f ∈ hodgeTateMaps j ρ γ u := by
  simp only [mem_hodgeTateMaps]
  refine forall_congr' fun x ↦
    eventually_congr ((h_period.and (h_twist x)).mono fun g ⟨hg, ht⟩ ↦ ?_)
  set c : ℂ_[p] := twist (-v) (j g).toRingEquiv * j g • y
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (twist_ne_zero (-v) (j g).toRingEquiv) ((smul_ne_zero_iff_ne (j g)).2 hy)
  have h_lhs : (y • f) (ρ' g x) = c * f (ρ g x) := by
    simp only [LinearMap.smul_apply, ht, map_smulₛₗ, smul_eq_mul, ← mul_assoc, hg, c]
  have h_rhs : twist (-(u + v)) (j g).toRingEquiv * j g • (y • f) x =
      c * (twist (-u) (j g).toRingEquiv * j g • f x) := by
    rw [neg_add_rev, twist_add]
    simp only [c, LinearMap.smul_apply, smul_eq_mul, algEquiv_smul_mul]
    ring
  rw [h_lhs, h_rhs, mul_right_inj' hc_ne]

/-- If `ρ' g x = a g • ρ g x` near `1` for each `x` and a nonzero period `y : ℂ_[p]` satisfies
`γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y` near `1`, then scalar multiplication
`f ↦ y • f` is a `PadicAlgCl p`-linear equivalence from `hodgeTateMaps j ρ γ u` to
`hodgeTateMaps j ρ' γ (u + v)`. -/
noncomputable def hodgeTateMaps.twistEquiv (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ) :
    hodgeTateMaps j ρ γ u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ' γ (u + v) :=
  let e :=
    (LinearEquiv.smulOfNeZero ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) y hy).restrictScalars (PadicAlgCl p)
  have h_eq : hodgeTateMaps j ρ γ u = (hodgeTateMaps j ρ' γ (u + v)).comap e.toLinearMap := by
    ext f
    exact (smul_mem_hodgeTateMaps_iff a hy h_period h_twist u f).symm
  (LinearEquiv.ofEq _ _ h_eq).trans (e.ofSubmodule' (hodgeTateMaps j ρ' γ (u + v)))

@[simp]
theorem hodgeTateMaps.twistEquiv_apply (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ)
    (f : hodgeTateMaps j ρ γ u) :
    ((hodgeTateMaps.twistEquiv a hy h_period h_twist u f :
      hodgeTateMaps j ρ' γ (u + v)) : T →ₛₗ[γ] ℂ_[p]) = y • f.val := by
  rfl

@[simp]
theorem hodgeTateMaps.twistEquiv_symm_apply (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ)
    (f : hodgeTateMaps j ρ' γ (u + v)) :
    (((hodgeTateMaps.twistEquiv a hy h_period h_twist u).symm f :
      hodgeTateMaps j ρ γ u) : T →ₛₗ[γ] ℂ_[p]) = y⁻¹ • f.val := by
  rfl

/-- If `ρ' g x = a g • ρ g x` near `1` for each `x` and a nonzero period `y : ℂ_[p]` satisfies
`γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y` near `1`, then twisting shifts Hodge–Tate
jumps by `v`: `hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_twist_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ) :
    hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (hodgeTateMaps.twistEquiv a hy h_period h_twist u).symm.finrank_eq

/-- Under the period-twisting hypothesis of `hodgeTateJump_twist_of_period`, any pointwise relation
`P` between multiset counts and Hodge–Tate jumps transfers equivalently via `J ↦ J.map (· + v)`. -/
theorem forall_count_map_add_hodgeTateJump_twist_iff_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]}
    (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x)
    (P : ℕ → ℕ → Prop) (J : Multiset ℤ) :
    (∀ w : ℤ, P ((J.map (· + v)).count w) (hodgeTateJump j ρ' γ w)) ↔
      ∀ w : ℤ, P (J.count w) (hodgeTateJump j ρ γ w) := by
  constructor
  · intro h w
    have hw := h (w + v)
    rwa [Multiset.count_map_eq_count' (· + v) J (add_left_injective v) w,
      hodgeTateJump_twist_of_period a hy h_period h_twist w] at hw
  · intro h w
    have hw : w = w - v + v := (sub_add_cancel w v).symm
    rw [hw, Multiset.count_map_eq_count' (· + v) J (add_left_injective v),
      hodgeTateJump_twist_of_period a hy h_period h_twist]
    exact h (w - v)

/-- Under the period-twisting hypothesis of `hodgeTateJump_twist_of_period`, `J.map (· + v)` is the
multiset of Hodge–Tate jumps of `ρ'` iff `J` is the multiset of Hodge–Tate jumps of `ρ`. -/
theorem hasHodgeTateJumps_twist_iff_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' γ (J.map (· + v)) ↔ HasHodgeTateJumps j ρ γ J := by
  simpa only [hasHodgeTateJumps_iff] using
    forall_count_map_add_hodgeTateJump_twist_iff_of_period a hy h_period h_twist
      (fun c k ↦ k = c) J

/-- Under the period-twisting hypothesis of `hodgeTateJump_twist_of_period`, if `J` is the multiset
of Hodge–Tate jumps of `ρ`, then `J.map (· + v)` is the multiset of Hodge–Tate jumps of `ρ'`. -/
theorem hasHodgeTateJumps_twist_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) {J : Multiset ℤ}
    (hJ : HasHodgeTateJumps j ρ γ J) :
    HasHodgeTateJumps j ρ' γ (J.map (· + v)) :=
  (hasHodgeTateJumps_twist_iff_of_period a hy h_period h_twist J).mpr hJ

/-- If `Set.range j ∈ 𝓝 1`, `T` is a finite free `R`-module (with `StrongRankCondition R`),
every scalar `γ r` is eventually fixed by `j g` near `1`, and `Γ` acts on `T` near `1` through a
scalar `a : Γ → R` admitting a nonzero period `y : ℂ_[p]` of weight `v`, then the multiset of
Hodge–Tate jumps of `ρ` at `γ` is `Multiset.replicate (Module.finrank R T) v`. -/
theorem hasHodgeTateJumps_of_period [Module.Free R T] [Module.Finite R T]
    [StrongRankCondition R] (hj : Set.range j ∈ 𝓝 1)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_act : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ g x = a g • x) :
    HasHodgeTateJumps j ρ γ (Multiset.replicate (Module.finrank R T) v) := by
  have htriv := hasHodgeTateJumps_trivial (j := j) (Γ := Γ) (R := R) (T := T) (γ := γ) hj hγ
  have htw := hasHodgeTateJumps_twist_of_period (ρ := Representation.trivial R Γ T) (ρ' := ρ)
    a hy h_period (fun x ↦ (h_act x).mono fun g hg ↦ by simpa using hg) htriv
  simpa only [Multiset.map_replicate, zero_add] using htw

/-- Period-free cyclotomic twist: if `ρ' g x = a g • ρ g x` near `1` for each `x` with
`γ (a g) = twist c (j g).toRingEquiv` near `1`, then
`hodgeTateJump j ρ' γ (u - c) = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_twist_of_cyclotomic (a : Γ → R) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ) :
    hodgeTateJump j ρ' γ (u - c) = hodgeTateJump j ρ γ u := by
  rw [sub_eq_add_neg]
  exact hodgeTateJump_twist_of_period a one_ne_zero
    (h_char.mono fun g hg ↦ by simp [hg]) h_twist u

/-- If `ρ'` is the twist of `ρ` by `a` near `1`, `γ (a g)` agrees with
`twist (-d) (j g).toRingEquiv` near `1`, and every Hodge–Tate jump of `ρ` at `γ` has
`k.natAbs ≤ d`, then every Hodge–Tate jump of `ρ'` at that same `γ` lies in `[0, 2d]`. -/
theorem mem_Icc_of_hodgeTateJump_ne_zero_of_cyclotomic_twist {d : ℕ} (a : Γ → R)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist (-d : ℤ) (j g).toRingEquiv)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x)
    (h_bound : ∀ k : ℤ, hodgeTateJump j ρ γ k ≠ 0 → k.natAbs ≤ d)
    {k : ℤ} (hk : hodgeTateJump j ρ' γ k ≠ 0) : k ∈ Set.Icc 0 (2 * (d : ℤ)) := by
  have h := hodgeTateJump_twist_of_cyclotomic (j := j) (ρ := ρ) (ρ' := ρ') (γ := γ)
    a (-d : ℤ) h_char h_twist (k - d)
  rw [sub_neg_eq_add, sub_add_cancel] at h
  have habs := h_bound (k - d) (h ▸ hk)
  exact ⟨by omega, by omega⟩

/-- If `Set.range j ∈ 𝓝 1`, `T` is a finite free `R`-module (with `StrongRankCondition R`),
every scalar `γ r` is eventually fixed by `j g` near `1`, and `Γ` acts on `T` near `1` through a
scalar `a : Γ → R` with `γ (a g) = twist c (j g).toRingEquiv`, then the multiset of Hodge–Tate
jumps of `ρ` at `γ` is `Multiset.replicate (Module.finrank R T) (-c)`. -/
theorem hasHodgeTateJumps_of_cyclotomic [Module.Free R T] [Module.Finite R T]
    [StrongRankCondition R] (hj : Set.range j ∈ 𝓝 1)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (a : Γ → R) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_act : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ g x = a g • x) :
    HasHodgeTateJumps j ρ γ (Multiset.replicate (Module.finrank R T) (-c)) :=
  hasHodgeTateJumps_of_period hj hγ a one_ne_zero (h_char.mono fun g hg ↦ by simp [hg]) h_act

end Twist

end PadicComplex
