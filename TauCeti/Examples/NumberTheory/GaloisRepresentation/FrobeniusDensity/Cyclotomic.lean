/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Image
import TauCeti.Algebra.Group.Conj
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cyclotomic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# The cyclotomic character mod `N` at Frobenius lifts

This file specialises the Chebotarev density of Frobenius images
(`TauCeti.GaloisRep.hasDirichletDensity_setOf_forall_apply_eq`) to the cyclotomic character mod
`N`. Let `χ_N : G_ℚ → (ℤ/N)ˣ` be the cyclotomic character mod `N`, the action of `G_ℚ` on the
`N`-th roots of unity. It is continuous for the Krull topology and surjective, by irreducibility
of the cyclotomic polynomials over `ℚ`, and `(ℤ/N)ˣ` is commutative, so each of its elements is a
conjugacy class of size `1`. Hence for a set `Pl` of places of Dirichlet density one and any
`a ∈ (ℤ/N)ˣ`, the places of `Pl` at which every arithmetic Frobenius lift `σ` at some prime above
them has `χ_N(σ) = a` have Dirichlet density `1/φ(N)`, and there are infinitely many of them.

At a place whose rational prime `p` does not divide `N`, every arithmetic Frobenius lift has
`χ_N(σ) = p mod N` (`TauCeti.GaloisRep.localModularCyclotomicCharacter_eq_absNorm`), so the density
statement is Dirichlet's theorem: the places of `Pl` with `p ≡ a mod N` have density `1/φ(N)`.
The same identity shows that the Frobenius lifts above finitely many places are not dense in `G_ℚ`:
for a large prime `ℓ`, the cyclotomic character mod `ℓ` takes too few values on them.
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.Examples.CyclotomicFrobeniusDensity

variable (N : ℕ) [NeZero N]

/-- **Dirichlet densities from the cyclotomic character.** For a set `Pl` of places of `ℚ` of
Dirichlet density one and `a ∈ (ℤ/N)ˣ`, the places of `Pl` at which every arithmetic Frobenius
lift `σ` at some prime above them has `χ_N(σ) = a` have Dirichlet density `1/φ(N)`. -/
theorem hasDirichletDensity_setOf_localModularCyclotomicCharacter_eq
    {Pl : Set (HeightOneSpectrum (𝓞 ℚ))} (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (a : (ZMod N)ˣ) :
    NumberField.Set.HasDirichletDensity
      {v | v ∈ Pl ∧ ∃ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal ∧
        Q.under (𝓞 ℚ) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup ℚ,
          GaloisRep.IsArithFrobAtIntegralPrime σ Q → localModularCyclotomicCharacter ℚ N σ = a}
      (1 / N.totient) := by
  obtain ⟨g, rfl⟩ := surjective_localModularCyclotomicCharacter_rat N a
  have h := GaloisRep.hasDirichletDensity_setOf_forall_apply_eq
    (continuous_localModularCyclotomicCharacter ℚ N) hPl g
  have hrange : Nat.card (localModularCyclotomicCharacter ℚ N).range = N.totient := by
    rw [MonoidHom.range_eq_top.2 (surjective_localModularCyclotomicCharacter_rat N),
      Subgroup.card_top, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  -- The image is all of `(ℤ/N)ˣ`, commutative, so the conjugacy class of `χ_N g` is a point.
  rwa [Nat.card_coe_set_eq, ConjClasses.ncard_carrier_mk_of_mem_center
    (Submonoid.mem_center_iff.mpr fun _ ↦ mul_comm _ _), hrange, Nat.cast_one] at h

/-- For a set `Pl` of places of `ℚ` of Dirichlet density one and `a ∈ (ℤ/N)ˣ`, infinitely many
places of `Pl` have a prime above them at which every arithmetic Frobenius lift `σ` has
`χ_N(σ) = a`. -/
theorem infinite_setOf_localModularCyclotomicCharacter_eq
    {Pl : Set (HeightOneSpectrum (𝓞 ℚ))} (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (a : (ZMod N)ˣ) :
    {v | v ∈ Pl ∧ ∃ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal ∧
      Q.under (𝓞 ℚ) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup ℚ,
        GaloisRep.IsArithFrobAtIntegralPrime σ Q →
          localModularCyclotomicCharacter ℚ N σ = a}.Infinite := by
  obtain ⟨g, rfl⟩ := surjective_localModularCyclotomicCharacter_rat N a
  exact GaloisRep.infinite_setOf_forall_apply_eq
    (continuous_localModularCyclotomicCharacter ℚ N) hPl g

/-- **`χ_N(Frob_p) = p mod N`.** At a prime `Q` of `O` above a place `v` of `ℚ` whose rational
prime `p = N(v)` does not divide `N`, every arithmetic Frobenius lift `σ` has `χ_N(σ) = p mod N`. -/
theorem localModularCyclotomicCharacter_eq_absNorm {v : HeightOneSpectrum (𝓞 ℚ)}
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hv : ¬Ideal.absNorm v.asIdeal ∣ N) {σ : Field.absoluteGaloisGroup ℚ}
    (hσ : GaloisRep.IsArithFrobAtIntegralPrime σ Q) :
    (localModularCyclotomicCharacter ℚ N σ : ZMod N) = Ideal.absNorm v.asIdeal := by
  rw [GaloisRep.localModularCyclotomicCharacter_eq_absNorm N hσ, hQv]
  intro hN
  apply hv
  rw [← Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, ← hQv, Ideal.mem_comap,
    map_natCast]
  exact hN

/-- Away from the primes dividing `N`, a place `v` of `ℚ` has a maximal ideal of `O` above it at
which every arithmetic Frobenius lift `σ` has `χ_N(σ) = a` exactly when `N(v) ≡ a mod N`. -/
theorem exists_forall_localModularCyclotomicCharacter_eq_iff {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : ¬Ideal.absNorm v.asIdeal ∣ N) (a : (ZMod N)ˣ) :
    (∃ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal ∧
      Q.under (𝓞 ℚ) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup ℚ,
        GaloisRep.IsArithFrobAtIntegralPrime σ Q → localModularCyclotomicCharacter ℚ N σ = a) ↔
      (Ideal.absNorm v.asIdeal : ZMod N) = a := by
  -- At every maximal ideal above `v` there is a Frobenius lift, at which `χ_N` is `N(v) mod N`.
  have hfrob (Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))) (hQ : Q.IsMaximal)
      (hQv : Q.under (𝓞 ℚ) = v.asIdeal) : ∃ σ, GaloisRep.IsArithFrobAtIntegralPrime σ Q := by
    have := hQ.isPrime
    have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
    exact GaloisRep.exists_isArithFrobAtIntegralPrime_of_ne_bot Q
      (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  refine ⟨fun ⟨Q, hQ, hQv, h⟩ ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := hfrob Q hQ hQv
    rw [← localModularCyclotomicCharacter_eq_absNorm N hQv hv hσ, h σ hσ]
  · obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)) v.asIdeal
    have hQv : Q.under (𝓞 ℚ) = v.asIdeal := ((Ideal.liesOver_iff _ _).1 hQv).symm
    exact ⟨Q, hQ, hQv, fun σ hσ ↦ Units.ext <|
      (localModularCyclotomicCharacter_eq_absNorm N hQv hv hσ).trans ha⟩

/-- **Dirichlet's theorem in density form.** For a set `Pl` of places of `ℚ` of Dirichlet density
one and `a ∈ (ℤ/N)ˣ`, the places `v ∈ Pl` with `N(v) ≡ a mod N` have Dirichlet density `1/φ(N)`.
Away from the finitely many primes dividing `N` they are the places of
`hasDirichletDensity_setOf_localModularCyclotomicCharacter_eq`, by `χ_N(Frob_p) = p mod N`. -/
theorem hasDirichletDensity_setOf_absNorm_eq
    {Pl : Set (HeightOneSpectrum (𝓞 ℚ))} (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (a : (ZMod N)ˣ) :
    NumberField.Set.HasDirichletDensity
      {v | v ∈ Pl ∧ (Ideal.absNorm v.asIdeal : ZMod N) = a} (1 / N.totient) := by
  have hfin : {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ∣ N}.Finite :=
    ((Set.finite_Iic N).preimage Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).subset
      fun _ hv ↦ Nat.le_of_dvd (NeZero.pos N) hv
  refine (hasDirichletDensity_setOf_localModularCyclotomicCharacter_eq N hPl a).of_finite_symmDiff
    (hfin.subset fun v hv ↦ ?_)
  by_contra hN
  rw [Set.mem_ofPred_eq] at hN
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq,
    exists_forall_localModularCyclotomicCharacter_eq_iff N hN a] at hv
  tauto

/-- **The Frobenius lifts above finitely many places are not dense** in `G_ℚ`. For a prime `ℓ`
larger than the rational primes of the places and than their number plus one, the cyclotomic
character mod `ℓ` takes at most as many values on these lifts as there are places, while it is
continuous to a discrete group and onto `(ℤ/ℓ)ˣ`, which has `ℓ - 1` elements. -/
theorem not_dense_frobeniusSet_of_finite {T : Set (HeightOneSpectrum (𝓞 ℚ))} (hT : T.Finite) :
    ¬Dense (GaloisRep.frobeniusSet T) := by
  intro hd
  obtain ⟨ℓ, hℓ, hℓp⟩ := Nat.exists_infinite_primes
    (hT.toFinset.sup (fun v ↦ Ideal.absNorm v.asIdeal) + T.ncard + 2)
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have hcop (v) (hv : v ∈ T) : ¬Ideal.absNorm v.asIdeal ∣ ℓ := by
    intro hdvd
    have hle : Ideal.absNorm v.asIdeal ≤ hT.toFinset.sup (fun v ↦ Ideal.absNorm v.asIdeal) :=
      Finset.le_sup (f := fun v ↦ Ideal.absNorm v.asIdeal) (hT.mem_toFinset.mpr hv)
    have := (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v) hℓp).mp hdvd
    omega
  let f : Field.absoluteGaloisGroup ℚ → ZMod ℓ := fun σ ↦ localModularCyclotomicCharacter ℚ ℓ σ
  let g : HeightOneSpectrum (𝓞 ℚ) → ZMod ℓ := fun v ↦ Ideal.absNorm v.asIdeal
  have hf : Continuous f :=
    Units.continuous_val.comp (continuous_localModularCyclotomicCharacter ℚ ℓ)
  have himg : f '' GaloisRep.frobeniusSet T ⊆ g '' T := by
    rintro _ ⟨σ, hσT, rfl⟩
    obtain ⟨v, hv, Q, -, hQv, hσ⟩ := GaloisRep.mem_frobeniusSet.mp hσT
    exact ⟨v, hv, (localModularCyclotomicCharacter_eq_absNorm ℓ hQv (hcop v hv) hσ).symm⟩
  have hfin : (g '' T).Finite := hT.image g
  have hrange : Set.range (Units.val : (ZMod ℓ)ˣ → ZMod ℓ) ⊆ g '' T := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨σ, rfl⟩ := surjective_localModularCyclotomicCharacter_rat ℓ u
    have hσ : f σ ∈ f '' closure (GaloisRep.frobeniusSet T) := ⟨σ, hd.closure_eq ▸ trivial, rfl⟩
    exact hfin.isClosed.closure_subset_iff.mpr himg (image_closure_subset_closure_image hf hσ)
  have hcard : ℓ - 1 ≤ T.ncard := calc
    ℓ - 1 = (Set.range (Units.val : (ZMod ℓ)ˣ → ZMod ℓ)).ncard := by
      rw [Set.ncard_range_of_injective Units.val_injective, Nat.card_eq_fintype_card,
        ZMod.card_units]
    _ ≤ (g '' T).ncard := Set.ncard_le_ncard hrange hfin
    _ ≤ T.ncard := Set.ncard_image_le hT
  omega

end TauCeti.Examples.CyclotomicFrobeniusDensity
