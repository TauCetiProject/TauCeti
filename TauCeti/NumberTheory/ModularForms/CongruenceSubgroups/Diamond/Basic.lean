/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Units

/-!
# Diamond actions on congruence-subgroup orbit spaces

For any `SL(2, ℤ)`-space `X`, the normalizer action of `Γ₀(N)` on `Γ₁(N) \ X` descends
along the lower-right-entry map to an action of `(ℤ/Nℤ)ˣ`. The permutation homomorphism
`TauCeti.gamma1QuotientDiamond` and its scalar action agree on every orbit class, and
`TauCeti.gamma1QuotientDiamond_comp_toHomUnits` states the factorization that characterizes it.
`TauCeti.gamma1Quotient_map_of_le_units_smul` expresses compatibility with passing to a divisor
of the level.
`TauCeti.units_smul_gamma1Quotient_mk_eq_self_iff` identifies the diamonds fixing an orbit
with the lower-right entries of elements fixing its representative.
This applies both to the upper half-plane and to boundary orbits, at every level.

The same descent applies to a representation `σ` of `Γ₀(N)` that is trivial on `Γ₁(N)`:
`Representation.gamma0Diamond σ` is the right action `d ↦ σ(g)⁻¹` of `(ℤ/Nℤ)ˣ`, for any lift
`g ∈ Γ₀(N)` of `d` (`Representation.gamma0Diamond_apply`). This is the convention of the diamond
operators `⟨d⟩ φ = φ ∣ g` on modular symbols. Its fixed vectors are the `Γ₀(N)`-fixed vectors
(`Representation.forall_gamma0Diamond_apply_eq_self_iff`).
-/

public section

open CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

variable (N : ℕ) {X : Type*} [MulAction SL(2, ℤ) X]

/-- The normalizer action of `Γ₀(N)` on `Γ₁(N) \ X` descends along the lower-right-entry
map to an action of `(ℤ/Nℤ)ˣ`, represented as a homomorphism to permutations. -/
noncomputable def gamma1QuotientDiamond :
    (ZMod N)ˣ →* Equiv.Perm (MulAction.orbitRel.Quotient (Gamma1 N) X) :=
  (Gamma0Map N).toHomUnits.liftOfSurjective Gamma0Map_toHomUnits_surjective
    ⟨(MulAction.normalizerOrbitRelQuotientPermHom (X := X) (Gamma1 N)).comp
      (Subgroup.inclusion (Gamma0_le_normalizer_Gamma1 N)), fun γ hγ ↦
        MulAction.normalizerOrbitRelQuotientPermHom_eq_one_of_mem (Gamma1 N) _
          ((mem_Gamma1_iff_toHomUnits_eq_one γ).mpr hγ)⟩

/-- **The diamond permutations factor the normalizer action**: precomposed with the
lower-right-entry map, `TauCeti.gamma1QuotientDiamond N` is the normalizer permutation
representation restricted to `Γ₀(N)`. Since the lower-right-entry map is surjective, this
characterizes `TauCeti.gamma1QuotientDiamond N`. -/
theorem gamma1QuotientDiamond_comp_toHomUnits :
    (gamma1QuotientDiamond N (X := X)).comp (Gamma0Map N).toHomUnits =
      (MulAction.normalizerOrbitRelQuotientPermHom (X := X) (Gamma1 N)).comp
        (Subgroup.inclusion (Gamma0_le_normalizer_Gamma1 N)) :=
  MonoidHom.liftOfRightInverse_comp _ _ _ _

/-- The diamond permutation associated to the lower-right entry of `γ ∈ Γ₀(N)` translates a
representative by `γ`. -/
theorem gamma1QuotientDiamond_apply_mk (γ : Gamma0 N) (z : X) :
    gamma1QuotientDiamond N ((Gamma0Map N).toHomUnits γ) ⟦z⟧ =
      ⟦(γ : SL(2, ℤ)) • z⟧ := by
  have h := congrArg (fun f ↦ f γ ⟦z⟧)
    (gamma1QuotientDiamond_comp_toHomUnits N (X := X))
  simpa only [MonoidHom.comp_apply,
    MulAction.normalizerOrbitRelQuotientPermHom_apply, Subgroup.coe_inclusion] using h

/-- Units modulo `N` act on `Γ₁(N) \ X` by the descended normalizer action. -/
noncomputable instance instMulActionUnitsZModGamma1Quotient :
    MulAction (ZMod N)ˣ (MulAction.orbitRel.Quotient (Gamma1 N) X) :=
  MulAction.compHom _ (gamma1QuotientDiamond N (X := X))

/-- The diamond permutation agrees with the unit action on every orbit class. -/
@[simp]
theorem gamma1QuotientDiamond_apply (d : (ZMod N)ˣ)
    (q : MulAction.orbitRel.Quotient (Gamma1 N) X) :
    gamma1QuotientDiamond N d q = d • q := by
  rw [MulAction.compHom_smul_def, Equiv.Perm.smul_def]

/-- The diamond action translates representatives by any lift of its unit to `Γ₀(N)`. -/
@[simp]
theorem units_smul_gamma1Quotient_mk (γ : Gamma0 N) (z : X) :
    (Gamma0Map N).toHomUnits γ •
        (⟦z⟧ : MulAction.orbitRel.Quotient (Gamma1 N) X) =
      ⟦(γ : SL(2, ℤ)) • z⟧ := by
  rw [← gamma1QuotientDiamond_apply]
  exact gamma1QuotientDiamond_apply_mk N γ z

/-- A diamond fixes the class of `z` exactly when it admits a lift to `Γ₀(N)` fixing `z`. -/
theorem units_smul_gamma1Quotient_mk_eq_self_iff (d : (ZMod N)ˣ) (z : X) :
    d • (⟦z⟧ : MulAction.orbitRel.Quotient (Gamma1 N) X) = ⟦z⟧ ↔
      ∃ γ : Gamma0 N, (Gamma0Map N).toHomUnits γ = d ∧ (γ : SL(2, ℤ)) • z = z := by
  constructor
  · obtain ⟨γ, rfl⟩ := Gamma0Map_toHomUnits_surjective d
    rw [units_smul_gamma1Quotient_mk]
    intro h
    obtain ⟨δ, hδ⟩ :=
      MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h.symm))
    let δ' := Subgroup.inclusion (Gamma1_le_Gamma0 N) δ
    refine ⟨δ' * γ, ?_, ?_⟩
    · rw [map_mul, (mem_Gamma1_iff_toHomUnits_eq_one δ').mp δ.property, one_mul]
    · rw [Subgroup.coe_mul, mul_smul]
      simpa only [δ', Subgroup.coe_inclusion, Subgroup.smul_def] using hδ
  · rintro ⟨γ, rfl, hγ⟩
    rw [units_smul_gamma1Quotient_mk, hγ]

/-- Passing from level `L` to a divisor `N` of `L` commutes with diamonds, reducing the unit
modulo `N`. -/
@[simp↓]
theorem gamma1Quotient_map_of_le_units_smul {L : ℕ} (h : N ∣ L) (d : (ZMod L)ˣ)
    (q : MulAction.orbitRel.Quotient (Gamma1 L) X) :
    Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (Gamma1_le_Gamma1_of_dvd h)) (d • q) =
      ZMod.unitsMap h d •
        Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le (Gamma1_le_Gamma1_of_dvd h)) q := by
  obtain ⟨γ, rfl⟩ := Gamma0Map_toHomUnits_surjective d
  have hd := (Gamma0Map_toHomUnits_of_dvd h γ (Gamma0_le_Gamma0_of_dvd h γ.property)).symm
  induction q using Quotient.inductionOn with
  | h z =>
    rw [units_smul_gamma1Quotient_mk, Setoid.map_of_le_mk, Setoid.map_of_le_mk, hd,
      units_smul_gamma1Quotient_mk]

end TauCeti

namespace Representation

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {N : ℕ}

/-- **The diamond action induced by a representation of `Γ₀(N)`.** A representation `σ` of `Γ₀(N)`
that is trivial on `Γ₁(N)`, read as the right action `d ↦ σ(g)⁻¹` of `(ℤ/Nℤ)ˣ`, where `g ∈ Γ₀(N)`
is any lift of `d` along the lower-right-entry map (`Representation.gamma0Diamond_apply`). Since
`(ℤ/Nℤ)ˣ` is commutative, a right action is again a monoid homomorphism. -/
noncomputable def gamma0Diamond (σ : Representation R (Gamma0 N) M)
    (hσ : ∀ g : Gamma0 N, (g : SL(2, ℤ)) ∈ Gamma1 N → σ g = 1) :
    Representation R (ZMod N)ˣ M :=
  (Units.coeHom _).comp
    (((Gamma0Map N).toHomUnits.liftOfSurjective Gamma0Map_toHomUnits_surjective
      ⟨σ.toHomUnits, fun g hg ↦ Units.ext <| by
        simpa using hσ g ((mem_Gamma1_iff_toHomUnits_eq_one g).2 hg)⟩).comp invMonoidHom)

/-- The diamond action of `d` is the action of the inverse of any lift `g ∈ Γ₀(N)` of `d`. -/
theorem gamma0Diamond_apply (σ : Representation R (Gamma0 N) M)
    (hσ : ∀ g : Gamma0 N, (g : SL(2, ℤ)) ∈ Gamma1 N → σ g = 1) {d : (ZMod N)ˣ}
    (g : Gamma0 N) (hg : (Gamma0Map N).toHomUnits g = d) :
    σ.gamma0Diamond hσ d = σ g⁻¹ := by
  subst hg
  simp [gamma0Diamond, ← map_inv]

/-- **The diamond-fixed vectors are the `Γ₀(N)`-fixed vectors**: a vector is fixed by every
diamond operator `σ.gamma0Diamond hσ d` exactly when it is fixed by every `σ g`, `g ∈ Γ₀(N)`. -/
theorem forall_gamma0Diamond_apply_eq_self_iff (σ : Representation R (Gamma0 N) M)
    (hσ : ∀ g : Gamma0 N, (g : SL(2, ℤ)) ∈ Gamma1 N → σ g = 1) (x : M) :
    (∀ d : (ZMod N)ˣ, σ.gamma0Diamond hσ d x = x) ↔ ∀ g : Gamma0 N, σ g x = x := by
  refine ⟨fun h g ↦ ?_, fun h d ↦ ?_⟩
  · rw [← inv_inv g, ← σ.gamma0Diamond_apply hσ g⁻¹ rfl, h]
  · obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
    rw [σ.gamma0Diamond_apply hσ g hg, h]

end Representation
