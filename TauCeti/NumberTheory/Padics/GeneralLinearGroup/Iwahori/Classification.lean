/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.Padics.GeneralLinearGroup.Iwahori.Character
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RepresentationTheory.Irreducible.PairwiseCommute
import TauCeti.RepresentationTheory.Smooth.ProP
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Iwahori
import TauCeti.Topology.Algebra.Ring.Compact

/-!
# The irreducible smooth representations of the Iwahori subgroup in characteristic `ℓ`

Let `ℓ` be a prime, `k` a field of characteristic `ℓ` and `U₀(ℓ)` the Iwahori subgroup of
`GL₂(ℤ_ℓ)`. This file proves that the Iwahori characters
`χ_{m₁,m₂} : !![a, b; c, d] ↦ r(a) ^ m₁ * r(d) ^ m₂` (`TauCeti.iwahoriCharacter`) are all the
irreducible smooth representations of `U₀(ℓ)` over `k` (BCDT, §1.3). No assumption that `k` is
algebraically closed is needed: the pro-`ℓ` Iwahori subgroup acts trivially on an irreducible smooth
representation, which therefore factors through `(𝔽_ℓ^×)²`, a group of exponent `ℓ - 1`, and `k`
contains the `(ℓ - 1)`-st roots of unity.

Consequently every nonzero smooth representation of `U₀(ℓ)` over `k`, for instance the restriction
of a smooth representation of `GL₂(ℤ_ℓ)` or `GL₂(ℚ_ℓ)`, contains an eigenvector.

## Main results

* `TauCeti.exists_eq_iwahoriCharacter`: a character of `U₀(ℓ)` with values in `kˣ` which is trivial
  on the pro-`ℓ` Iwahori subgroup is an Iwahori character.
* `TauCeti.exists_nonempty_equiv_ofLinearCharacter_iwahoriCharacter`: every irreducible smooth
  representation of `U₀(ℓ)` in characteristic `ℓ` is an Iwahori character.
* `TauCeti.exists_ne_zero_forall_apply_eq_iwahoriCharacter_smul`: every nonzero smooth
  representation of `U₀(ℓ)` in characteristic `ℓ` has an eigenvector.

## References

* C. Breuil, B. Conrad, F. Diamond and R. Taylor, *On the modularity of elliptic curves over `ℚ`:
  wild 3-adic exercises*, J. Amer. Math. Soc. 14 (2001), §1.3, p. 854.
-/

public section

open Matrix IsLocalRing

namespace TauCeti

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type*} [Field k] [CharP k ℓ]

variable (ℓ k) in
/-- A generator `a` of `𝔽_ℓ^×` gives a unit `u` of `ℤ_ℓ` reducing to `a`, and the image of `a` in
`k` is a primitive root of unity of order `ℓ - 1`. -/
private theorem exists_unit_isPrimitiveRoot :
    ∃ u : ℤ_[ℓ]ˣ, (∀ x : (ZMod ℓ)ˣ, ∃ i : ℕ, PadicInt.toZMod (u : ℤ_[ℓ]) ^ i = (x : ZMod ℓ)) ∧
      IsPrimitiveRoot (ZMod.castHom dvd_rfl k (PadicInt.toZMod (u : ℤ_[ℓ]))) (ℓ - 1) := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := ℓ)) (a : ZMod ℓ)
  have hxu : IsUnit x := (isUnit_map_iff PadicInt.toZMod x).mp (hx ▸ a.isUnit)
  refine ⟨hxu.unit, fun y ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers.mpr (ha y))
    exact ⟨i, by simpa [hx] using congrArg Units.val hi⟩
  · have hord : IsPrimitiveRoot a (ℓ - 1) := by
      have := IsPrimitiveRoot.orderOf a
      rwa [orderOf_eq_card_of_forall_mem_zpowers ha, Nat.card_eq_fintype_card,
        ZMod.card_units] at this
    rw [IsUnit.unit_spec, hx]
    exact (IsPrimitiveRoot.coe_units_iff.mpr hord).map_of_injective
      (ZMod.castHom dvd_rfl k).injective

variable (ℓ) in
/-- The diagonal modulo `ℓ`, as a homomorphism out of `U₀(ℓ)`. -/
private noncomputable def diagHom : iwahori (Fin 2) ℤ_[ℓ] →* (Fin 2 → (ResidueField ℤ_[ℓ])ˣ) :=
  (iwahoriQuotientEquiv (Fin 2) ℤ_[ℓ]).toMonoidHom.comp (QuotientGroup.mk' _)

private theorem coe_diagHom_apply (g : iwahori (Fin 2) ℤ_[ℓ]) (i : Fin 2) :
    (diagHom ℓ g i : ResidueField ℤ_[ℓ]) = residue ℤ_[ℓ] ((g : GL (Fin 2) ℤ_[ℓ]) i i) :=
  iwahoriQuotientEquiv_mk_apply_val g i

/-- A homomorphism out of `U₀(ℓ)` trivial on the pro-`ℓ` Iwahori subgroup factors through the
diagonal modulo `ℓ`. -/
private theorem apply_eq_of_diagHom_eq {H : Type*} [Monoid H] {f : iwahori (Fin 2) ℤ_[ℓ] →* H}
    (hf : ∀ g : iwahori (Fin 2) ℤ_[ℓ], (g : GL (Fin 2) ℤ_[ℓ]) ∈ iwahoriOne (Fin 2) ℤ_[ℓ] → f g = 1)
    {g h : iwahori (Fin 2) ℤ_[ℓ]} (hgh : diagHom ℓ g = diagHom ℓ h) : f g = f h := by
  have h1 := hf _ (Subgroup.mem_subgroupOf.mp
    (QuotientGroup.eq.mp ((iwahoriQuotientEquiv (Fin 2) ℤ_[ℓ]).injective hgh)))
  calc f g = f g * f (g⁻¹ * h) := by rw [h1, mul_one]
    _ = f h := by rw [← map_mul, mul_inv_cancel_left]

/-- A homomorphism out of `U₀(ℓ)` trivial on the pro-`ℓ` Iwahori subgroup only depends on the
diagonal entries modulo `ℓ`. -/
private theorem apply_eq_of_toZMod_eq {H : Type*} [Monoid H] {f : iwahori (Fin 2) ℤ_[ℓ] →* H}
    (hf : ∀ g : iwahori (Fin 2) ℤ_[ℓ], (g : GL (Fin 2) ℤ_[ℓ]) ∈ iwahoriOne (Fin 2) ℤ_[ℓ] → f g = 1)
    {g h : iwahori (Fin 2) ℤ_[ℓ]}
    (hgh : ∀ i, PadicInt.toZMod ((g : GL (Fin 2) ℤ_[ℓ]) i i) =
      PadicInt.toZMod ((h : GL (Fin 2) ℤ_[ℓ]) i i)) : f g = f h := by
  refine apply_eq_of_diagHom_eq hf (funext fun i ↦ Units.ext ?_)
  have := hgh i
  rw [PadicInt.toZMod_eq_residueField_comp_residue] at this
  simpa [coe_diagHom_apply] using this

/-- **Every character of `U₀(ℓ)` in characteristic `ℓ` which is trivial on the pro-`ℓ` Iwahori
subgroup is an Iwahori character** `χ_{m₁,m₂}`. -/
theorem exists_eq_iwahoriCharacter {χ : iwahori (Fin 2) ℤ_[ℓ] →* kˣ}
    (hχ : ∀ g : iwahori (Fin 2) ℤ_[ℓ], (g : GL (Fin 2) ℤ_[ℓ]) ∈ iwahoriOne (Fin 2) ℤ_[ℓ] →
      χ g = 1) :
    ∃ m₁ m₂ : ℤ, χ = iwahoriCharacter ℓ k m₁ m₂ := by
  obtain ⟨u, hu, hprim⟩ := exists_unit_isPrimitiveRoot ℓ k
  have hpos : NeZero (ℓ - 1) := ⟨(Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt).ne'⟩
  let d (t : Fin 2 → ℤ_[ℓ]ˣ) : iwahori (Fin 2) ℤ_[ℓ] :=
    ⟨_, diagGL_mem_upperTriangularCongruenceSubgroup t⟩
  have hdiag (t : Fin 2 → ℤ_[ℓ]ˣ) (r : Fin 2) :
      ((d t : GL (Fin 2) ℤ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) r r = t r := by simp [d]
  have hd (t t' : Fin 2 → ℤ_[ℓ]ˣ) : d (t * t') = d t * d t' := Subtype.ext (map_mul _ t t')
  have hdpow (t : Fin 2 → ℤ_[ℓ]ˣ) (n : ℕ) : d (t ^ n) = d t ^ n := Subtype.ext (map_pow _ t n)
  clear_value d
  have hup : PadicInt.toZMod (u : ℤ_[ℓ]) ^ (ℓ - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (u.isUnit.map PadicInt.toZMod).ne_zero
  -- The values at `diag(u, 1)` and `diag(1, u)` are `(ℓ - 1)`-st roots of unity.
  have hroot (t : Fin 2 → ℤ_[ℓ]ˣ) (ht : ∀ i, PadicInt.toZMod (t i : ℤ_[ℓ]) ^ (ℓ - 1) = 1) :
      ∃ m : ℕ, ZMod.castHom dvd_rfl k (PadicInt.toZMod (u : ℤ_[ℓ])) ^ m = χ (d t) := by
    obtain ⟨m, -, hm⟩ := hprim.eq_pow_of_pow_eq_one (ξ := (χ (d t) : k)) (by
      have h : χ (d t ^ (ℓ - 1)) = χ 1 := by
        refine apply_eq_of_toZMod_eq hχ fun i ↦ ?_
        rw [← hdpow, hdiag, Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow, ht]
        simp
      rw [← Units.val_pow_eq_pow_val, ← map_pow, h, map_one, Units.val_one])
    exact ⟨m, hm⟩
  obtain ⟨m₁, hm₁⟩ := hroot ![u, 1] (Fin.forall_fin_two.mpr ⟨by simpa using hup, by simp⟩)
  obtain ⟨m₂, hm₂⟩ := hroot ![1, u] (Fin.forall_fin_two.mpr ⟨by simp, by simpa using hup⟩)
  refine ⟨m₁, m₂, MonoidHom.ext fun g ↦ Units.ext ?_⟩
  -- Compare `g` with `diag(u, 1) ^ i * diag(1, u) ^ j`, which has the same diagonal modulo `ℓ`.
  have hunit (r : Fin 2) : IsUnit (PadicInt.toZMod ((g : GL (Fin 2) ℤ_[ℓ]) r r)) := by
    rw [PadicInt.toZMod_eq_residueField_comp_residue, RingHom.comp_apply,
      ← coe_diagHom_apply]
    exact (Units.isUnit _).map PadicInt.residueField.toRingHom
  obtain ⟨i, hi⟩ := hu (hunit 0).unit
  obtain ⟨j, hj⟩ := hu (hunit 1).unit
  rw [IsUnit.unit_spec] at hi hj
  have hg : χ g = χ (d ![u, 1] ^ i * d ![1, u] ^ j) := by
    refine apply_eq_of_toZMod_eq hχ fun r ↦ ?_
    rw [← hdpow, ← hdpow, ← hd, hdiag]
    fin_cases r
    · simpa using hi.symm
    · simpa using hj.symm
  rw [hg, map_mul, map_pow, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, ← hm₁, ← hm₂, coe_iwahoriCharacter_apply, ← hi, ← hj]
  simp only [map_pow, zpow_natCast, ← pow_mul, mul_comm]

variable (ℓ) in
private theorem compactSpace_iwahori : CompactSpace (iwahori (Fin 2) ℤ_[ℓ]) :=
  isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono
    iwahoriOne_le_iwahori (isOpen_iwahoriOne (isAdic_maximalIdeal ℤ_[ℓ])))).isCompact

/-- The pro-`ℓ` Iwahori subgroup acts trivially on the irreducible smooth representations of
`U₀(ℓ)` in characteristic `ℓ`. -/
private theorem apply_eq_one_of_mem_iwahoriOne {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k (iwahori (Fin 2) ℤ_[ℓ]) V} [ρ.IsSmooth] (hρ : ρ.IsIrreducible)
    (g : iwahori (Fin 2) ℤ_[ℓ]) (hg : (g : GL (Fin 2) ℤ_[ℓ]) ∈ iwahoriOne (Fin 2) ℤ_[ℓ]) :
    ρ g = 1 := by
  have hadic := isAdic_maximalIdeal ℤ_[ℓ]
  have hopen : IsOpen (iwahoriOne (Fin 2) ℤ_[ℓ] : Set (GL (Fin 2) ℤ_[ℓ])) :=
    isOpen_iwahoriOne hadic
  have := compactSpace_iwahori ℓ
  have : CompactSpace ((iwahoriOne (Fin 2) ℤ_[ℓ]).subgroupOf (iwahori (Fin 2) ℤ_[ℓ])) :=
    isCompact_iff_compactSpace.mp
      (Subgroup.isClosed_of_isOpen _ (hopen.preimage continuous_subtypeVal)).isCompact
  exact hρ.apply_eq_one_of_isProP _
    ((Subgroup.isProP_subgroupOf_iff iwahoriOne_le_iwahori).mpr (isProP_iwahoriOne hadic ℓ))
    (Subgroup.mem_subgroupOf.mpr hg)

/-- **The irreducible smooth representations of `U₀(ℓ)` in characteristic `ℓ` are the Iwahori
characters.** Every irreducible smooth representation of the Iwahori subgroup `U₀(ℓ)` of
`GL₂(ℤ_ℓ)` over a field of characteristic `ℓ` is one-dimensional, with `U₀(ℓ)` acting by some
`χ_{m₁,m₂}`. The exponents are unique modulo `ℓ - 1`
(`TauCeti.iwahoriCharacter_eq_iwahoriCharacter_iff`). -/
theorem exists_nonempty_equiv_ofLinearCharacter_iwahoriCharacter {V : Type*} [AddCommGroup V]
    [Module k V] {ρ : Representation k (iwahori (Fin 2) ℤ_[ℓ]) V} [ρ.IsSmooth]
    (hρ : ρ.IsIrreducible) :
    ∃ m₁ m₂ : ℤ, Nonempty (ρ.Equiv
      (Representation.ofLinearCharacter (iwahoriCharacter ℓ k m₁ m₂))) := by
  have := hρ.nontrivial
  have htriv := apply_eq_one_of_mem_iwahoriOne hρ
  -- `ρ` factors through the finite abelian quotient `(𝔽_ℓ^×)²`, of exponent `ℓ - 1`.
  have hcomm (g h : iwahori (Fin 2) ℤ_[ℓ]) : Commute (ρ g) (ρ h) := by
    rw [commute_iff_eq, ← map_mul, ← map_mul]
    exact apply_eq_of_diagHom_eq htriv (by rw [map_mul, map_mul, mul_comm])
  have hpow (g : iwahori (Fin 2) ℤ_[ℓ]) : ρ g ^ (ℓ - 1) = 1 := by
    rw [← map_pow, ← map_one ρ]
    refine apply_eq_of_diagHom_eq htriv (funext fun i ↦ ?_)
    have h := pow_card_eq_one' (x := diagHom ℓ g i)
    rw [Nat.card_units, PadicInt.card_residueField] at h
    rw [map_pow, map_one, Pi.pow_apply, Pi.one_apply, h]
  have hfin : FiniteDimensional k V := by
    have hfac : Function.FactorsThrough ρ (diagHom ℓ) := fun _ _ h ↦
      apply_eq_of_diagHom_eq htriv h
    refine hρ.finiteDimensional_of_finite_range ?_
    rw [← hfac.extend_comp (fun _ ↦ 0)]
    exact (Set.finite_range _).subset (Set.range_comp_subset_range _ _)
  obtain ⟨u, -, hprim⟩ := exists_unit_isPrimitiveRoot ℓ k
  have hpos : NeZero (ℓ - 1) := ⟨(Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt).ne'⟩
  obtain ⟨χ, hχ⟩ := hρ.exists_nonempty_equiv_ofLinearCharacter_of_pow_eq_one
    (fun g h _ ↦ hcomm g h) hprim hpow
  obtain ⟨m₁, m₂, rfl⟩ := exists_eq_iwahoriCharacter (χ := χ) fun g hg ↦ Units.ext <| by
    have h := (hρ.nonempty_equiv_ofLinearCharacter_iff χ).mp hχ g
    rw [htriv g hg] at h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact smul_left_injective k hv (by simpa using (LinearMap.congr_fun h v).symm)
  exact ⟨m₁, m₂, hχ⟩

/-- **A nonzero smooth representation of `U₀(ℓ)` in characteristic `ℓ` contains an Iwahori
character**: some nonzero vector is an eigenvector of `U₀(ℓ)` with eigencharacter `χ_{m₁,m₂}`. No
finiteness of the representation is assumed. -/
theorem exists_ne_zero_forall_apply_eq_iwahoriCharacter_smul {V : Type*} [AddCommGroup V]
    [Module k V] [Nontrivial V] (ρ : Representation k (iwahori (Fin 2) ℤ_[ℓ]) V) [ρ.IsSmooth] :
    ∃ m₁ m₂ : ℤ, ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = (iwahoriCharacter ℓ k m₁ m₂ g : k) • v := by
  have := compactSpace_iwahori ℓ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hfin : ρ.IsGFinite v := (ρ.isGFinite_iff v).mpr <| FiniteDimensional.span_of_finite k <| by
    simpa only [← funext (ρ.orbitLocallyConstant_apply v)] using
      (ρ.orbitLocallyConstant v).range_finite
  obtain ⟨σ, -, hσ⟩ := Representation.exists_isIrreducible_subrepresentation_of_isGFinite hfin hv
  obtain ⟨m₁, m₂, h⟩ := exists_nonempty_equiv_ofLinearCharacter_iwahoriCharacter hσ
  have := hσ.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : σ.toSubmodule)
  refine ⟨m₁, m₂, w, fun h0 ↦ hw (Subtype.ext h0), fun g ↦ ?_⟩
  exact congrArg Subtype.val
    (LinearMap.congr_fun ((hσ.nonempty_equiv_ofLinearCharacter_iff _).mp h g) w)

end TauCeti
