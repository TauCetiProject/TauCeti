/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump

/-!
# Pullback and period-twisting of Hodge–Tate maps and jumps

Building on `TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump`, we establish two basic
functoriality operations on Hodge–Tate weight spaces `hodgeTateMaps j ρ γ u` and jumps
`hodgeTateJump j ρ γ u`:

* `PadicComplex.hodgeTateMaps.pull`: pulling back Hodge–Tate maps along a `φ`-semilinear map
  `i : T' →ₛₗ[φ] T` that is equivariant near `1` induces a `PadicAlgCl p`-linear map
  `hodgeTateMaps j ρ γ u →ₗ[PadicAlgCl p] hodgeTateMaps j σ γ' u`.
* `PadicComplex.hodgeTateMaps.twistEquiv`: if `ρ' g x = a g • ρ g x` and a nonzero period
  `y : ℂ_[p]` satisfies `γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y` near `1`, then
  scalar multiplication by `y` gives a `PadicAlgCl p`-linear equivalence
  `hodgeTateMaps j ρ γ u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ' γ (u + v)`.
* `PadicComplex.hodgeTateJump_twist_of_period`: under the same period-twisting hypothesis,
  `hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u`.
* `PadicComplex.hasHodgeTateJumps_twist_of_period`: twisting shifts the Hodge–Tate jump multiset
  by `(· + v)`.
* `PadicComplex.hodgeTateJump_twist_of_twist`: the period-free specialization (`y = 1`) when
  `γ (a g) = twist c (j g).toRingEquiv` near `1`, shifting jumps by `-c`.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §2.
* Adapted and generalized from `src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC):
  `New.Period.hodgeTateMaps.pull`, `New.Period.jump_twist_of_period`,
  `New.Period.jump_twist_cyclotomicGp`.
-/

public section

open Topology Filter Module

namespace PadicComplex

section Pull

variable {p : ℕ} [Fact p.Prime] {Γ R R' T T' : Type*} [Monoid Γ]
  [CommSemiring R] [AddCommMonoid T] [Module R T]
  [CommSemiring R'] [AddCommMonoid T'] [Module R' T']
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ : Representation R Γ T} {σ : Representation R' Γ T'}
  {γ : R →+* ℂ_[p]} {γ' : R' →+* ℂ_[p]} {φ : R' →+* R}

/-- Pulling back along a `φ`-semilinear map `i : T' →ₛₗ[φ] T` that is equivariant near `1`
(meaning `∀ᶠ g in comap j (𝓝 1), ∀ x, i (σ g x) = ρ g (i x)`) induces a `PadicAlgCl p`-linear
map `f ↦ f ∘ₛₗ i` from `hodgeTateMaps j ρ γ u` to `hodgeTateMaps j σ γ' u`. -/
noncomputable def hodgeTateMaps.pull [RingHomCompTriple φ γ γ'] (u : ℤ) (i : T' →ₛₗ[φ] T)
    (hi : ∀ᶠ g in comap j (𝓝 1), ∀ x : T', i (σ g x) = ρ g (i x)) :
    hodgeTateMaps j ρ γ u →ₗ[PadicAlgCl p] hodgeTateMaps j σ γ' u where
  toFun f :=
    ⟨f.val.comp i, mem_hodgeTateMaps.mpr fun x ↦ by
      filter_upwards [hi, (mem_hodgeTateMaps.mp f.property) (i x)] with g heq hw
      simpa [heq] using hw⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem hodgeTateMaps.pull_apply [RingHomCompTriple φ γ γ'] (u : ℤ) (i : T' →ₛₗ[φ] T)
    (hi : ∀ᶠ g in comap j (𝓝 1), ∀ x : T', i (σ g x) = ρ g (i x))
    (f : hodgeTateMaps j ρ γ u) :
    ((hodgeTateMaps.pull u i hi f : hodgeTateMaps j σ γ' u) : T' →ₛₗ[γ'] ℂ_[p]) =
      f.val.comp i := by
  rfl

end Pull

section Twist

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ ρ' : Representation R Γ T} {γ : R →+* ℂ_[p]}

private theorem smul_mem_hodgeTateMaps_iff (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ g x, ρ' g x = a g • ρ g x) (u : ℤ) (f : T →ₛₗ[γ] ℂ_[p]) :
    y • f ∈ hodgeTateMaps j ρ' γ (u + v) ↔ f ∈ hodgeTateMaps j ρ γ u := by
  simp only [mem_hodgeTateMaps]
  refine forall_congr' fun x ↦ eventually_congr (h_period.mono fun g hg ↦ ?_)
  set c : ℂ_[p] := twist (-v) (j g).toRingEquiv * j g • y
  have hc_ne : c ≠ 0 := by
    refine mul_ne_zero (twist_ne_zero (-v) (j g).toRingEquiv) ?_
    intro h0; exact hy (by simpa using congrArg ((j g)⁻¹ • ·) h0)
  have h_lhs : (y • f) (ρ' g x) = c * f (ρ g x) := by
    simp only [LinearMap.smul_apply, h_twist, map_smulₛₗ, smul_eq_mul, ← mul_assoc,
      hg, c]
  have h_rhs : twist (-(u + v)) (j g).toRingEquiv * j g • (y • f) x =
      c * (twist (-u) (j g).toRingEquiv * j g • f x) := by
    simp only [c, twist_def, neg_add_rev, zpow_add, Units.val_mul, PadicInt.coe_mul,
      map_mul, LinearMap.smul_apply, smul_eq_mul, smul_mul']
    ring
  rw [h_lhs, h_rhs, mul_right_inj' hc_ne]

/-- If `ρ' g x = a g • ρ g x` and a nonzero period `y : ℂ_[p]` satisfies
`γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y` for `g` near `1`, then scalar
multiplication `f ↦ y • f` is a `PadicAlgCl p`-linear equivalence from `hodgeTateMaps j ρ γ u` to
`hodgeTateMaps j ρ' γ (u + v)`. -/
noncomputable def hodgeTateMaps.twistEquiv (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ g x, ρ' g x = a g • ρ g x) (u : ℤ) :
    hodgeTateMaps j ρ γ u ≃ₗ[PadicAlgCl p] hodgeTateMaps j ρ' γ (u + v) where
  toFun f := ⟨y • f.val, (smul_mem_hodgeTateMaps_iff a hy h_period h_twist u f.val).mpr f.property⟩
  invFun f := ⟨y⁻¹ • f.val, (smul_mem_hodgeTateMaps_iff a hy h_period h_twist u (y⁻¹ • f.val)).mp
    (by rw [smul_smul, mul_inv_cancel₀ hy, one_smul]; exact f.property)⟩
  left_inv f := Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hy])
  right_inv f := Subtype.ext (by simp [smul_smul, mul_inv_cancel₀ hy])
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' r f := Subtype.ext (smul_comm y r f.val)

@[simp]
theorem hodgeTateMaps.twistEquiv_apply (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ g x, ρ' g x = a g • ρ g x) (u : ℤ) (f : hodgeTateMaps j ρ γ u) :
    ((hodgeTateMaps.twistEquiv a hy h_period h_twist u f :
      hodgeTateMaps j ρ' γ (u + v)) : T →ₛₗ[γ] ℂ_[p]) = y • f.val := by
  rfl

@[simp]
theorem hodgeTateMaps.twistEquiv_symm_apply (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ g x, ρ' g x = a g • ρ g x) (u : ℤ) (f : hodgeTateMaps j ρ' γ (u + v)) :
    (((hodgeTateMaps.twistEquiv a hy h_period h_twist u).symm f :
      hodgeTateMaps j ρ γ u) : T →ₛₗ[γ] ℂ_[p]) = y⁻¹ • f.val := by
  rfl

/-- If `ρ' g x = a g • ρ g x` and a nonzero period `y : ℂ_[p]` satisfies
`γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y` near `1`, then twisting shifts Hodge–Tate
jumps by `v`: `hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_twist_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ g x, ρ' g x = a g • ρ g x) (u : ℤ) :
    hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u := by
  rw [hodgeTateJump_def, hodgeTateJump_def]
  exact (hodgeTateMaps.twistEquiv a hy h_period h_twist u).symm.finrank_eq

/-- Under the period-twisting hypothesis of `hodgeTateJump_twist_of_period`, if `J` is the multiset
of Hodge–Tate jumps of `ρ`, then `J.map (· + v)` is the multiset of Hodge–Tate jumps of `ρ'`. -/
theorem hasHodgeTateJumps_twist_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g in comap j (𝓝 1),
      γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y)
    (h_twist : ∀ g x, ρ' g x = a g • ρ g x) {J : Multiset ℤ}
    (hJ : HasHodgeTateJumps j ρ γ J) :
    HasHodgeTateJumps j ρ' γ (J.map (· + v)) := by
  rw [hasHodgeTateJumps_iff] at hJ ⊢
  intro u
  have hjump : hodgeTateJump j ρ' γ u = hodgeTateJump j ρ γ (u - v) := by
    simpa [sub_add_cancel] using hodgeTateJump_twist_of_period a hy h_period h_twist (u - v)
  rw [hjump, hJ (u - v), ← Multiset.count_map_eq_count' (· + v) J (add_left_injective v) (u - v),
    sub_add_cancel]

/-- Period-free cyclotomic twist: if `ρ' g x = a g • ρ g x` with
`γ (a g) = twist c (j g).toRingEquiv` near `1`, then
`hodgeTateJump j ρ' γ (u - c) = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_twist_of_twist (a : Γ → R) (c : ℤ)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a g) = twist c (j g).toRingEquiv)
    (h_twist : ∀ g x, ρ' g x = a g • ρ g x) (u : ℤ) :
    hodgeTateJump j ρ' γ (u - c) = hodgeTateJump j ρ γ u := by
  rw [sub_eq_add_neg]
  exact hodgeTateJump_twist_of_period a one_ne_zero
    (h_char.mono fun g hg ↦ by simp [hg]) h_twist u

end Twist

end PadicComplex
