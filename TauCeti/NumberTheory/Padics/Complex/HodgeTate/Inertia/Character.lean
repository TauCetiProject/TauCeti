/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist
import Mathlib.FieldTheory.AlgebraicClosure
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Topology
import TauCeti.NumberTheory.Padics.Complex.CharacterPeriod.Specialization
import TauCeti.RingTheory.WittVector.PadicInt

/-!
# Hodge–Tate jumps of characters trivial on inertia near `1`

For an open embedding `j : Γ → Gal(PadicAlgCl p / ℚ_[p])` and a continuous character
`ν : Γ →* (PadicAlgCl p)ˣ` trivial on inertia near `1`, every `ℚ_[p]`-algebra homomorphism
`γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]` restricts to a `ℚ_[p]`-automorphism
`σ := γ.restrictNormal' (PadicAlgCl p)`. Composing `ν` with `σ` preserves continuity (every
`σ ∈ Gal(PadicAlgCl p / ℚ_[p])` is an isometry) and triviality on inertia, so
`TauCeti.PadicComplexInt.exists_padicComplex_period_of_character` produces a nonzero period
`y : ℂ_[p]` transforming by `γ ∘ ν⁻¹` near `1`
(`PadicComplex.exists_period_of_character_algHom`). Passing to `y⁻¹` and applying period-twisting
(`PadicComplex.hodgeTateJump_twist_of_period`), twisting any representation by `ν` preserves all
Hodge–Tate jumps at every `ℚ_[p]`-algebra map `γ` into `ℂ_[p]`
(`PadicComplex.hodgeTateJump_twist_of_character_trivial_on_inertia`), and a scalar action by `ν`
has the same Hodge–Tate jumps as the trivial representation
(`PadicComplex.hodgeTateJump_of_scalar_character_trivial_on_inertia`).

## Main results

* `PadicComplex.exists_period_of_character_algHom`: a continuous character trivial on inertia
  near `1` admits a nonzero `ℂ_[p]`-period at every `γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]`.
* `PadicComplex.hodgeTateJump_twist_of_character_trivial_on_inertia` and
  `PadicComplex.hasHodgeTateJumps_twist_iff_of_character_trivial_on_inertia`: twisting by `ν`
  preserves Hodge–Tate jumps and `HasHodgeTateJumps` at every `γ : R →ₐ[ℚ_[p]] ℂ_[p]`.
* `PadicComplex.hodgeTateJump_of_scalar_character_trivial_on_inertia`: a scalar action by `ν` has
  the same Hodge–Tate jumps as the trivial representation.

## Provenance

Adapted and generalized from `New.Period.jump_eq_jump_one_of_unramified_char` in
`src/Lib/PadicHodge/Characters.lean` of https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright
2026 Anthropic, PBC). There the action is on a commutative `PadicAlgCl p`-algebra `T` via `ν`
everywhere; here the jump-invariance statement applies to twisting any representation on any module
over a `PadicAlgCl p`-algebra `R`, requiring the twist relation only near `1`.

## References

* B. Conrad, *Lifting global representations with local properties* (preprint, 2011), Appendix B.
* J.-P. Serre, *Abelian `ℓ`-adic representations and elliptic curves* (1968), III, Appendix.
-/

public section

open Filter Topology

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime]

/-- Every continuous character `ν : Γ →* (PadicAlgCl p)ˣ` trivial on inertia near `1` admits a
nonzero period `y : ℂ_[p]` at any `ℚ_[p]`-algebra map `γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]`,
transforming as `j g • y = γ (ν g⁻¹) * y` near `1`. -/
theorem exists_period_of_character_algHom {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : IsOpenEmbedding j)
    {ν : Γ →* (PadicAlgCl p)ˣ} (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1)
    (γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]) :
    ∃ y : ℂ_[p], y ≠ 0 ∧ ∀ᶠ g : Γ in 𝓝 1,
      j g • y = γ (ν g⁻¹ : PadicAlgCl p) * y := by
  let : Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p)) :=
    (TauCeti.WittVector.padicIntHom p _).toAlgebra
  let σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := γ.restrictNormal' (PadicAlgCl p)
  have hσ (x : PadicAlgCl p) : ((σ x : PadicAlgCl p) : ℂ_[p]) = γ x := by
    simpa only [σ, AlgHom.restrictNormal', AlgEquiv.coe_ofBijective, coe_eq,
      Algebra.algebraMap_self, RingHom.id_apply] using
      γ.restrictNormal_commutes (PadicAlgCl p) x
  let ν' : Γ →* (PadicAlgCl p)ˣ := (Units.map σ.toMonoidHom).comp ν
  have hν'_cont : Continuous ν' := by
    rw [Units.continuous_iff]
    refine ⟨(AlgEquiv.continuous_padicAlgCl σ).comp (Units.continuous_val.comp hν), ?_⟩
    have hinv : (fun g : Γ ↦ (↑(ν' g)⁻¹ : PadicAlgCl p)) =
        fun g ↦ σ (↑(ν g)⁻¹ : PadicAlgCl p) := by
      ext g; simp [ν']
    rw [hinv]
    exact (AlgEquiv.continuous_padicAlgCl σ).comp (Units.continuous_coe_inv.comp hν)
  have hν'_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν' g = 1 :=
    hν_inertia.mono fun g hg hI ↦ by simp [ν', hg hI]
  obtain ⟨y, hy, hnear⟩ :=
    TauCeti.PadicComplexInt.exists_padicComplex_period_of_character hj hν'_cont hν'_inertia
  refine ⟨y, hy, hnear.mono fun g hg ↦ ?_⟩
  rw [← hσ]
  exact hg

section HodgeTate

variable {Γ R T : Type*} [Group Γ] [TopologicalSpace Γ] [CommSemiring R] [Algebra ℚ_[p] R]
  [Algebra (PadicAlgCl p) R] [IsScalarTower ℚ_[p] (PadicAlgCl p) R]
  [AddCommMonoid T] [Module R T]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ν : Γ →* (PadicAlgCl p)ˣ} {ρ ρ' : Representation R Γ T}

/-- Period-twisting input from a character trivial on inertia near `1`: there is a nonzero
`y : ℂ_[p]` satisfying `γ (algebraMap _ R (ν g)) * y = twist (-0) (j g).toRingEquiv * j g • y`
along `comap j (𝓝 1)`. -/
private theorem exists_weight_zero_period (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1)
    (γ : R →ₐ[ℚ_[p]] ℂ_[p]) :
    ∃ y : ℂ_[p], y ≠ 0 ∧ ∀ᶠ g in comap j (𝓝 1),
      γ.toRingHom (algebraMap (PadicAlgCl p) R (ν g : PadicAlgCl p)) * y =
        twist (-0) (j g).toRingEquiv * j g • y := by
  let γ₀ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] := γ.comp (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) R)
  obtain ⟨y, hy, hnear⟩ := exists_period_of_character_algHom hj hν hν_inertia γ₀
  rw [hj.nhds_eq_comap, map_one] at hnear
  refine ⟨y⁻¹, inv_ne_zero hy, hnear.mono fun g hg ↦ ?_⟩
  have hinv : γ₀ (ν g⁻¹ : PadicAlgCl p) * γ₀ (ν g : PadicAlgCl p) = 1 := by
    rw [← map_mul, map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hsmul_inv : j g • y⁻¹ = (j g • y)⁻¹ :=
    map_inv₀ (MulSemiringAction.toRingHom _ ℂ_[p] (j g)) y
  rw [neg_zero, twist_zero, one_mul, hsmul_inv]
  change γ₀ (ν g : PadicAlgCl p) * y⁻¹ = (j g • y)⁻¹
  rw [hg, mul_inv, ← eq_inv_of_mul_eq_one_right hinv]

/-- Twisting a representation by a continuous character `ν` trivial on inertia near `1` preserves
all Hodge–Tate jumps at every `ℚ_[p]`-algebra map `γ : R →ₐ[ℚ_[p]] ℂ_[p]`. -/
theorem hodgeTateJump_twist_of_character_trivial_on_inertia (hj : IsOpenEmbedding j)
    (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1)
    (h_twist : ∀ x : T, ∀ᶠ g : Γ in 𝓝 1,
      ρ' g x = algebraMap (PadicAlgCl p) R (ν g : PadicAlgCl p) • ρ g x)
    (γ : R →ₐ[ℚ_[p]] ℂ_[p]) (u : ℤ) :
    hodgeTateJump j ρ' γ.toRingHom u = hodgeTateJump j ρ γ.toRingHom u := by
  obtain ⟨y, hy, h_period⟩ := exists_weight_zero_period hj hν hν_inertia γ
  have h_twist' : ∀ x : T, ∀ᶠ g in comap j (𝓝 1),
      ρ' g x = algebraMap (PadicAlgCl p) R (ν g : PadicAlgCl p) • ρ g x := fun x ↦ by
    simpa only [hj.nhds_eq_comap, map_one] using h_twist x
  simpa only [add_zero] using hodgeTateJump_twist_of_period (v := 0)
    (fun g ↦ algebraMap (PadicAlgCl p) R (ν g : PadicAlgCl p)) hy h_period h_twist' u

/-- Twisting a representation by a continuous character `ν` trivial on inertia near `1` preserves
`HasHodgeTateJumps` at every `ℚ_[p]`-algebra map `γ : R →ₐ[ℚ_[p]] ℂ_[p]`. -/
theorem hasHodgeTateJumps_twist_iff_of_character_trivial_on_inertia (hj : IsOpenEmbedding j)
    (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1)
    (h_twist : ∀ x : T, ∀ᶠ g : Γ in 𝓝 1,
      ρ' g x = algebraMap (PadicAlgCl p) R (ν g : PadicAlgCl p) • ρ g x)
    (γ : R →ₐ[ℚ_[p]] ℂ_[p]) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' γ.toRingHom J ↔ HasHodgeTateJumps j ρ γ.toRingHom J := by
  simp only [hasHodgeTateJumps_iff,
    hodgeTateJump_twist_of_character_trivial_on_inertia hj hν hν_inertia h_twist γ]

/-- A representation acting near `1` by a continuous character `ν` trivial on inertia near `1` has
the same Hodge–Tate jumps as the trivial representation at every `ℚ_[p]`-algebra map
`γ : R →ₐ[ℚ_[p]] ℂ_[p]`. -/
theorem hodgeTateJump_of_scalar_character_trivial_on_inertia (hj : IsOpenEmbedding j)
    (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1)
    (hρ : ∀ x : T, ∀ᶠ g : Γ in 𝓝 1,
      ρ g x = algebraMap (PadicAlgCl p) R (ν g : PadicAlgCl p) • x)
    (γ : R →ₐ[ℚ_[p]] ℂ_[p]) (u : ℤ) :
    hodgeTateJump j ρ γ.toRingHom u =
      hodgeTateJump j (Representation.trivial R Γ T) γ.toRingHom u :=
  hodgeTateJump_twist_of_character_trivial_on_inertia hj hν hν_inertia
    (fun x ↦ (hρ x).mono fun g hg ↦ by simpa only [Representation.trivial_apply] using hg) γ u

end HodgeTate

end PadicComplex
