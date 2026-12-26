/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Quadratic
public import TauCeti.NumberTheory.LocalField.Norm.Character
public import TauCeti.RingTheory.Norm.Character
public import TauCeti.Topology.Algebra.Algebra.Norm.Character
import TauCeti.RingTheory.Norm.RationalPoint

/-!
# The norm character of a quadratic extension of a nonarchimedean local field

Let `K` be a nonarchimedean local field, of either characteristic, and `L/K` a separable quadratic
extension. By local reciprocity the norm group `N_{L/K}(Lˣ)` has index `[L : K] = 2` in `Kˣ`
(`TauCeti.ClassFieldTheory.index_normGroup_of_isMulCommutative`), so the norm character
`η_{L/K} = TauCeti.normCharacter K L` is a nontrivial character `Kˣ →* ℤˣ` with kernel
`N_{L/K}(Lˣ)`. This file gives its descriptions.

* **Reciprocity.** `η_{L/K}(a) = -1` exactly when the local Artin symbol of `a` is the nontrivial
  automorphism of `L/K`, so `η_{L/K}` is the local Artin map followed by the isomorphism
  `Gal(L/K) ≅ {±1}` (`TauCeti.ClassFieldTheory.normCharacter_apply_eq_lift_localArtinMap`).
* **Conductor.** `η_{L/K}` is trivial on the step `U(K,n)` of the unit filtration exactly when `n`
  is at least the conductor exponent of `L/K`
  (`TauCeti.ClassFieldTheory.unitFiltration_le_ker_normCharacter_iff`).
  So the character read in `ℂˣ` has this conductor exponent
  (`TauCeti.ClassFieldTheory.characterConductorExp_normCharacterComplex`).
* **Field or split.** A quadratic étale `K`-algebra has nontrivial norm character exactly when it
  is a field (`TauCeti.ClassFieldTheory.normCharacter_ne_one_iff_isField`).

The descriptions that need no class field theory are in
`TauCeti.NumberTheory.LocalField.Norm.Character` (continuity, and the unramified case
`η_{L/K}(a) = (-1) ^ v(a)`) and `TauCeti.NumberTheory.LocalField.QuadraticForm.Norm.Character`
(the norm character of `K[√d]` is the Hilbert symbol `a ↦ (d, a)`).

## References

* J. S. Milne, *Class Field Theory*, Chapter III, Theorem 3.1, p. 107 (the case `r = -2`).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open Module

/-- If the norm index of a finite separable extension of a nonarchimedean local field divides two,
the complex norm character has the same conductor exponent as the extension. -/
theorem _root_.Dvd.dvd.characterConductorExp_normCharacterComplex_of_index_dvd_two {K L : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (h : (normGroup K L).index ∣ 2) :
    characterConductorExp K (continuous_normCharacter_of_isSeparable K L).normCharacterComplex =
      conductorExponent K L :=
  eq_of_forall_ge_iff fun n ↦ by
    rw [characterConductorExp_le_iff, ContinuousMonoidHom.coe_toMonoidHom,
      Continuous.ker_normCharacterComplex, ker_normCharacter h, conductorExponent_le_iff]

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

section Quadratic

variable (L : Type*) [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]

/-- **The norm group of a separable quadratic extension has index two.** -/
theorem index_normGroup_eq_two : (normGroup K L).index = 2 := by
  rw [index_normGroup_of_isMulCommutative, Algebra.IsQuadraticExtension.finrank_eq_two]

/-- The norm character of a separable quadratic extension is `1` exactly on the norms. -/
theorem normCharacter_eq_one_iff_mem_normGroup {a : Kˣ} :
    normCharacter K L a = 1 ↔ a ∈ normGroup K L :=
  normCharacter_eq_one_iff (index_normGroup_eq_two K L).dvd

/-- The norm character of a separable quadratic extension is `-1` exactly off the norms. -/
theorem normCharacter_eq_neg_one_iff_notMem_normGroup {a : Kˣ} :
    normCharacter K L a = -1 ↔ a ∉ normGroup K L :=
  normCharacter_eq_neg_one_iff (index_normGroup_eq_two K L).dvd

/-- **The kernel of the norm character of a separable quadratic extension is its norm group.** -/
@[simp]
theorem ker_normCharacter_eq_normGroup : (normCharacter K L).ker = normGroup K L :=
  ker_normCharacter (index_normGroup_eq_two K L).dvd

/-- **The norm character of a separable quadratic extension is onto**: some element of `Kˣ` is
not a norm. -/
theorem normCharacter_surjective : Function.Surjective (normCharacter K L) :=
  normCharacter_surjective_of_index_eq_two (index_normGroup_eq_two K L)

/-- The norm character of a separable quadratic extension is nontrivial. -/
theorem normCharacter_ne_one : normCharacter K L ≠ 1 := fun h ↦ by
  obtain ⟨a, ha⟩ := normCharacter_surjective K L (-1)
  rw [h, one_apply] at ha
  exact absurd ha (by decide)

/-- **Reciprocity for the norm character.** For a nontrivial automorphism `τ` of the separable
quadratic extension `L/K` and any embedding `ι` of `L` into a separable closure, the norm
character of `a ∈ Kˣ` is `-1` exactly when the local Artin symbol of `a` is `τ`. -/
theorem normCharacter_eq_neg_one_iff_localArtinMap_eq (ι : L →ₐ[K] SeparableClosure K)
    {τ : Gal(L/K)} (hτ : τ ≠ 1) (a : Kˣ) :
    normCharacter K L a = -1 ↔
      localArtinMap K L ι (Additive.ofMul a) = Additive.ofMul (Group.Abelianization.of τ) := by
  rw [localArtinMap_quadratic_eq_nontrivial_iff_not_norm K L ι
      (Algebra.IsQuadraticExtension.finrank_eq_two K L) hτ,
    normCharacter_eq_neg_one_iff_notMem_normGroup]

/-- **The norm character is the local Artin map followed by `Gal(L/K) ≅ {±1}`.** For every
embedding `ι` of the separable quadratic extension `L` into a separable closure, `η_{L/K}(a)` is
the quadratic character `Algebra.IsQuadraticExtension.quadraticCharacter K L`, read on
`Gal(L/K)^ab`, of the local Artin symbol of `a`. -/
theorem normCharacter_apply_eq_lift_localArtinMap (ι : L →ₐ[K] SeparableClosure K) (a : Kˣ) :
    normCharacter K L a = Group.Abelianization.lift
      (Algebra.IsQuadraticExtension.quadraticCharacter K L)
      (localArtinMap K L ι (Additive.ofMul a)).toMul := by
  obtain ⟨σ, hσ⟩ := Group.Abelianization.surjective_of _
    (localArtinMap K L ι (Additive.ofMul a)).toMul
  rw [← hσ, Group.Abelianization.lift_apply_of]
  -- `σ` is either the identity, whose symbol is trivial, or the nontrivial automorphism
  by_cases hσ1 : σ = 1
  · rw [hσ1, map_one, normCharacter_eq_one_iff_mem_normGroup, ← localArtinMap_eq_zero_iff K L ι,
      ← toMul_eq_one, ← hσ, hσ1, map_one]
  · rw [(Algebra.IsQuadraticExtension.quadraticCharacter_eq_neg_one_iff K L).2 hσ1,
      normCharacter_eq_neg_one_iff_localArtinMap_eq K L ι hσ1,
      ← ofMul_toMul (localArtinMap K L ι _), ← hσ]

/-- **The conductor of the norm character.** The norm character of a separable quadratic
extension is trivial on the step `U(K,n)` of the unit filtration exactly when `n` is at least the
conductor exponent of `L/K`. -/
theorem unitFiltration_le_ker_normCharacter_iff {n : ℕ} :
    unitFiltration K n ≤ (normCharacter K L).ker ↔ conductorExponent K L ≤ n := by
  rw [ker_normCharacter_eq_normGroup, conductorExponent_le_iff]

/-- The complex norm character of a separable quadratic extension has the same conductor
exponent as the extension. -/
@[simp]
theorem characterConductorExp_normCharacterComplex :
    characterConductorExp K (continuous_normCharacter_of_isSeparable K L).normCharacterComplex =
      conductorExponent K L :=
  (index_normGroup_eq_two K L).dvd.characterConductorExp_normCharacterComplex_of_index_dvd_two

end Quadratic

section Etale

/-- **The norm character of a quadratic étale algebra is nontrivial exactly when the algebra is a
field.** A quadratic étale `K`-algebra is either a separable quadratic field extension, whose norm
character is onto, or the split algebra `K × K`, every unit of which is a norm. -/
theorem normCharacter_ne_one_iff_isField (L : Type*) [CommRing L] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] [Algebra.Etale K L] :
    normCharacter K L ≠ 1 ↔ IsField L := by
  classical
  obtain ⟨I, _, A, _, _, e, hA⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K L).1 inferInstance
  choose hfin hsep using hA
  have := Fintype.ofFinite I
  -- the degrees of the factors are positive and add up to `2`
  have hsum : ∑ i, finrank K (A i) = 2 := by
    rw [← Module.finrank_pi_fintype, ← e.toLinearEquiv.finrank_eq,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  have hpos (i : I) : 0 < finrank K (A i) := Module.finrank_pos
  have hcard : Fintype.card I ≤ 2 := by
    have := Finset.card_nsmul_le_sum Finset.univ _ 1 fun i _ ↦ hpos i
    rwa [smul_eq_mul, mul_one, Finset.card_univ, hsum] at this
  have hcard0 : 0 < Fintype.card I := Nat.pos_of_ne_zero fun h ↦ by
    rw [Fintype.card_eq_zero_iff] at h
    simp at hsum
  interval_cases h : Fintype.card I
  · -- one factor: `L` is a separable quadratic field extension
    obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 h
    have : Algebra.IsQuadraticExtension K (A default) :=
      ⟨by simpa [Fintype.sum_unique] using hsum⟩
    let e' : L ≃ₐ[K] A default := e.trans (.ofCommutes (RingEquiv.piUnique A) fun _ ↦ rfl)
    rw [e'.normCharacter_eq]
    exact iff_of_true (normCharacter_ne_one K (A default))
      (e'.toMulEquiv.isField (Field.toIsField _))
  · -- two factors of degree one: projecting to one of them is a `K`-point of `L`, so every unit
    -- is a norm (`AlgHom.normUnits_surjective`), and `L` has zero divisors
    obtain ⟨i, j, hij, huniv⟩ :=
      (Finset.card_eq_two (s := Finset.univ (α := I))).1 (by rwa [Finset.card_univ])
    have hone : finrank K (A i) = 1 := by
      have := hpos i
      have := hpos j
      rw [huniv, Finset.sum_pair hij] at hsum
      omega
    let q : A i ≃ₐ[K] K := (AlgEquiv.ofBijective (Algebra.ofId K (A i))
      (Module.Free.bijective_algebraMap_of_finrank_eq_one hone)).symm
    let f : L →ₐ[K] K := (q : A i →ₐ[K] K).comp ((Pi.evalAlgHom K A i).comp e.toAlgHom)
    have : IsReduced L := Algebra.FormallyUnramified.isReduced_of_field K L
    refine iff_of_false (not_not.2 (normCharacter_eq_one_of_normGroup_eq_top
      (normGroup_eq_top_iff.mpr f.normUnits_surjective))) fun hL ↦ ?_
    obtain ⟨y, hy⟩ := (e.toMulEquiv.symm.isField hL).mul_inv_cancel
      (a := Pi.single i (1 : A i)) (by simp)
    simpa [Pi.single_apply, hij.symm] using congrFun hy j

end Etale

end TauCeti.ClassFieldTheory
