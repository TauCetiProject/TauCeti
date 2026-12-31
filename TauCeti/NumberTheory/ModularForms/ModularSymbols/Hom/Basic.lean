/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Manin

/-!
# Modular symbols with values in a representation

Let `Δ₀ = Div⁰(ℙ¹(ℚ))` be the integral degree-zero divisors on the cusps
(`TauCeti.ModularSymbols.degreeZero ℤ`), on which `GL(2, ℚ)` acts by Möbius transformations. For a
subgroup `Γ ≤ SL(2, ℤ)` and a representation `ρ` of `Γ` on an `R`-module `V`, the
**`V`-valued modular symbols** for `Γ` are the `Γ`-equivariant additive maps
`Symb_Γ(V) = Hom_{ℤ[Γ]}(Δ₀, V)`, that is, the additive maps `φ : Δ₀ → V` with
`φ(γ D) = ρ(γ) (φ D)` for all `γ ∈ Γ` and `D ∈ Δ₀`. When `ρ(γ) v = v ∣ γ⁻¹` comes from a right
action, this is the condition `φ(γ D) = φ(D) ∣ γ⁻¹` of Pollack–Stevens. They form an
`R`-submodule of the additive maps `Δ₀ →+ V`. The divisors stay integral while the coefficients
are over `R`, so this is not an instance of Mathlib's `Representation.IntertwiningMap` or of the
invariants of `Representation.linHom`, which take both sides over one ring.

This is the cohomological counterpart of the homological module of modular symbols
`TauCeti.ModularSymbols` (a module of coinvariants of `Δ₀ ⊗ V`): its symbols are functions on
paths between cusps, which is the form in which the period symbol of a cusp form, the boundary
map to group cohomology, and the overconvergent symbols of `p`-adic interpolation are written.

The divisor `{b} - {a}`, which is zero when `a = b`, is the oriented path from `a` to `b`
(`TauCeti.ModularSymbols.divisor`). The unimodular divisors `{g 0} - {g ∞}`, `g ∈ SL(2, ℤ)`
(`TauCeti.ModularSymbols.unimodularDivisor`), span `Δ₀` by Manin's lemma
(`TauCeti.ModularSymbols.span_degreeZeroRep_eq_top`), so an additive map on `Δ₀` is determined by
its values on them (`TauCeti.ModularSymbols.addMonoidHom_ext_unimodular`), and a modular symbol
by its values on the unimodular divisors of a set of representatives of the right cosets
`Γ \ SL(2, ℤ)`. With the two-term and three-term Manin
relations among them (`TauCeti.ModularSymbols.unimodularDivisor_mul_S`,
`TauCeti.ModularSymbols.unimodularDivisor_add_mul_T_mul_S_add_mul_T_mul_S_sq`), this shows that
the module of modular symbols of the full modular group with trivial coefficients is zero.

## Main definitions

* `TauCeti.ModularSymbol.symb ρ`: the `R`-module `Symb_Γ(V)` of `V`-valued modular symbols.
* `TauCeti.ModularSymbol.mapCoeffs`: postcomposition by an equivariant coefficient map.

## Main results

* `TauCeti.ModularSymbol.mem_symb_iff_divisor`: equivariance may be checked on paths.
* `TauCeti.ModularSymbol.eq_of_forall_unimodularDivisor_eq`: a modular symbol is determined by its
  values on the unimodular divisors of representatives of `Γ \ SL(2, ℤ)`.
* `TauCeti.ModularSymbol.symb_le_symb_comp_inclusion`: for `Γ' ≤ Γ`, every `Γ`-symbol is a
  `Γ'`-symbol.
* `TauCeti.ModularSymbol.toAddSubmonoid_symb_eq_toAddSubmonoid_symb`: the additive view of
  `Symb_Γ(V)`, forgetting scalars, depends only on the action of `Γ` on `V`.
* `TauCeti.ModularSymbol.symb_trivial_eq_bot`: `Symb_{SL(2, ℤ)}(V) = 0` for a trivial action.

## References

* R. Pollack and G. Stevens, *Overconvergent modular symbols and `p`-adic `L`-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 1–42, §§2.1–2.2.
* Y. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR
  Ser. Mat. **36** (1972), 19–66, §1.
-/

public section

open MonoidAlgebra Matrix.SpecialLinearGroup ModularGroup OnePoint
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

open ModularSymbols

/-! ### Modular symbols -/

section Symbol

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

variable {Γ : Subgroup SL(2, ℤ)} (ρ : Representation R Γ V)

/-- **The module of `V`-valued modular symbols** `Symb_Γ(V) = Hom_{ℤ[Γ]}(Δ₀, V)` for a
representation `ρ` of a subgroup `Γ ≤ SL(2, ℤ)` on `V`: the additive maps `φ` on the integral
degree-zero divisors on the cusps with `φ(γ D) = ρ(γ) (φ D)` for every `γ ∈ Γ`, where `Γ` acts on
the divisors by Möbius transformations. They form an `R`-submodule of the additive maps. -/
def symb : Submodule R (degreeZero ℤ →+ V) where
  carrier := {φ | ∀ (γ : Γ) (D : degreeZero ℤ), φ (degreeZeroRep ℤ (γ : SL(2, ℤ)) D) = ρ γ (φ D)}
  add_mem' {φ ψ} hφ hψ γ D := by
    simp only [add_apply, hφ γ D, hψ γ D, map_add]
  zero_mem' γ D := by simp
  smul_mem' a φ hφ γ D := by
    simp only [AddMonoidHom.smul_apply, hφ γ D, _root_.map_smul]

variable {ρ}

@[simp]
theorem mem_symb_iff {φ : degreeZero ℤ →+ V} :
    φ ∈ symb ρ ↔
      ∀ (γ : Γ) (D : degreeZero ℤ), φ (degreeZeroRep ℤ (γ : SL(2, ℤ)) D) = ρ γ (φ D) :=
  Iff.rfl

/-- The equivariance of a modular symbol: `φ(γ D) = ρ(γ) (φ D)`. -/
theorem apply_degreeZeroRep {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) (γ : Γ)
    (D : degreeZero ℤ) : φ (degreeZeroRep ℤ (γ : SL(2, ℤ)) D) = ρ γ (φ D) :=
  hφ γ D

/-- The value of a modular symbol on the translate by `γ ∈ Γ` of the path from `a` to `b`. -/
theorem apply_divisor_smul {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) (γ : Γ)
    (a b : OnePoint ℚ) :
    φ (divisor ℤ (mapGL ℚ (γ : SL(2, ℤ)) • a) (mapGL ℚ (γ : SL(2, ℤ)) • b)) =
      ρ γ (φ (divisor ℤ a b)) := by
  rw [← apply_degreeZeroRep hφ, degreeZeroRep_apply, degreeZeroGLRep_divisor]

/-- The value of a modular symbol on the unimodular divisor of `γ g`, for `γ ∈ Γ`. -/
theorem apply_unimodularDivisor_mul {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) (γ : Γ)
    (g : SL(2, ℤ)) :
    φ (unimodularDivisor ℤ ((γ : SL(2, ℤ)) * g)) = ρ γ (φ (unimodularDivisor ℤ g)) := by
  rw [← apply_degreeZeroRep hφ, degreeZeroRep_apply, degreeZeroGLRep_mapGL_unimodularDivisor]

/-- The equivariance of a modular symbol may be checked on paths: an additive map `φ` on `Δ₀` is
a modular symbol as soon as `φ({γ b} - {γ a}) = ρ(γ) φ({b} - {a})` for all `γ ∈ Γ` and cusps
`a`, `b`. -/
theorem mem_symb_iff_divisor {φ : degreeZero ℤ →+ V} :
    φ ∈ symb ρ ↔ ∀ (γ : Γ) (a b : OnePoint ℚ),
      φ (divisor ℤ (mapGL ℚ (γ : SL(2, ℤ)) • a) (mapGL ℚ (γ : SL(2, ℤ)) • b)) =
        ρ γ (φ (divisor ℤ a b)) := by
  refine ⟨fun hφ ↦ apply_divisor_smul hφ, fun h γ ↦ ?_⟩
  -- Both sides of the equivariance are additive maps on `Δ₀` agreeing on unimodular divisors.
  refine DFunLike.congr_fun (addMonoidHom_ext_unimodular (V := V)
    (φ := φ.comp (degreeZeroRep ℤ (γ : SL(2, ℤ))).toAddMonoidHom)
    (ψ := (ρ γ).toAddMonoidHom.comp φ) fun g ↦ ?_)
  simpa [degreeZeroRep_apply, unimodularDivisor_def] using h γ _ _

/-- A modular symbol for `Γ` is determined by its values on the unimodular divisors
`{t 0} - {t ∞}` for `t` running over a set `s` meeting every right coset `Γ g` of `SL(2, ℤ)`. -/
theorem eq_of_forall_unimodularDivisor_eq {s : Set SL(2, ℤ)}
    (hs : ∀ g : SL(2, ℤ), ∃ γ ∈ Γ, ∃ t ∈ s, γ * t = g) {φ ψ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb ρ) (hψ : ψ ∈ symb ρ)
    (h : ∀ t ∈ s, φ (unimodularDivisor ℤ t) = ψ (unimodularDivisor ℤ t)) : φ = ψ := by
  refine addMonoidHom_ext_unimodular fun g ↦ ?_
  obtain ⟨γ, hγ, t, ht, rfl⟩ := hs g
  rw [apply_unimodularDivisor_mul hφ ⟨γ, hγ⟩, apply_unimodularDivisor_mul hψ ⟨γ, hγ⟩, h t ht]

/-- For a subgroup `Γ' ≤ Γ`, every modular symbol for `Γ` is a modular symbol for `Γ'`, with the
restricted representation. -/
theorem symb_le_symb_comp_inclusion {Γ' : Subgroup SL(2, ℤ)} (h : Γ' ≤ Γ) :
    symb ρ ≤ symb (ρ.comp (Subgroup.inclusion h)) :=
  fun _ hφ γ D ↦ hφ (Subgroup.inclusion h γ) D

/-- Membership in `Symb_Γ(V)` depends only on the action of `Γ` on `V`, not on the scalars: two
representations of `Γ` on `V` over different semirings with the same underlying maps have the same
modular symbols, as an additive submonoid of `Δ₀ →+ V`. -/
theorem toAddSubmonoid_symb_eq_toAddSubmonoid_symb {S : Type*} [Semiring S] [Module S V]
    {σ : Representation S Γ V} (h : ∀ (γ : Γ) (v : V), ρ γ v = σ γ v) :
    (symb ρ).toAddSubmonoid = (symb σ).toAddSubmonoid := by
  ext φ
  simp only [Submodule.mem_toAddSubmonoid, mem_symb_iff, h]

/-- The modular symbols of the full modular group `SL(2, ℤ)` with values in a trivial
representation vanish. -/
theorem symb_trivial_eq_bot (ρ : Representation R (⊤ : Subgroup SL(2, ℤ)) V) [ρ.IsTrivial] :
    symb ρ = ⊥ := by
  refine eq_bot_iff.2 fun φ hφ ↦ (Submodule.mem_bot R).2 ?_
  -- Every unimodular divisor has the same value `v` as `{0} - {∞}`.
  have hconst (g : SL(2, ℤ)) : φ (unimodularDivisor ℤ g) = φ (unimodularDivisor ℤ 1) := by
    simpa [ρ.isTrivial_apply] using apply_unimodularDivisor_mul hφ ⟨g, Subgroup.mem_top g⟩ 1
  have hv : φ (unimodularDivisor ℤ 1) = 0 := by
    -- `2 v = 0` from the two-term relation.
    have h2 := congrArg φ (neg_add_cancel (unimodularDivisor ℤ 1))
    rw [map_add, map_zero, ← unimodularDivisor_mul_S, hconst (1 * S)] at h2
    -- `3 v = 0` from the three-term relation.
    have h3 := congrArg φ (unimodularDivisor_add_mul_T_mul_S_add_mul_T_mul_S_sq (R := ℤ) 1)
    rwa [map_add, map_add, map_zero, hconst (1 * (T * S)), hconst (1 * (T * S) ^ 2), h2,
      zero_add] at h3
  -- The values on the unimodular divisors determine the symbol.
  exact addMonoidHom_ext_unimodular fun g ↦ by rw [hconst, hv, zero_apply]

end Symbol

section Map

variable {R A V W : Type*} [Semiring R] [Semiring A] [SMul R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [Module A W]
  [IsScalarTower R A W] {Γ : Subgroup SL(2, ℤ)}
  (ρ : Representation R Γ V) (σ : Representation A Γ W)
  (f : V →ₗ[R] W) (hf : ∀ γ v, f (ρ γ v) = σ γ (f v))

/-- Apply an equivariant coefficient map to the values of a modular symbol. -/
noncomputable def mapCoeffs : symb ρ →ₗ[R] symb σ where
  toFun φ := ⟨f.toAddMonoidHom.comp φ.val, mem_symb_iff.mpr fun γ D ↦ by
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      apply_degreeZeroRep φ.property, hf]⟩
  map_add' φ ψ := by ext D; simp
  map_smul' r φ := by ext D; simp

@[simp]
theorem mapCoeffs_apply (φ : symb ρ) (D : degreeZero ℤ) :
    (mapCoeffs ρ σ f hf φ : degreeZero ℤ →+ W) D = f (φ.val D) :=
  (rfl)

end Map

end TauCeti.ModularSymbol
