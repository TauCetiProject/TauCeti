/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.CharpolyIdentity

/-!
# Frobenius identities: characteristic polynomials annihilating a second representation

Let `F` be a number field, `G_F` its absolute Galois group, and `ρ`, `s` continuous
representations of `G_F` on finite free modules `M`, `N` with their module topologies over a
Hausdorff topological commutative ring `A` (for instance an algebraic closure of `ℚ_p` with its
`p`-adic topology). Write `P_ρ(g) = det(X - ρ(g))`. This file proves the *Frobenius identities* of
ArithmeticGaloisRepresentations §5.11: if `P_ρ(Frob_v)(s(Frob_v)) = 0` for the places `v` of a set
`Pl` of Dirichlet density one at which both representations are unramified, then
`P_ρ(g)(s(g)) = 0` for every `g ∈ G_F`.

The condition at `v` is well defined: at a place where both are unramified, any two Frobenius
lifts `Φ`, `Φ'` above `v` satisfy `Φ' = ι τ Φ τ⁻¹` with `ι` in an inertia group killed by `ρ` and
`s`, so `P_ρ(Φ') = P_ρ(Φ)` and `s(Φ')` is `s(Φ)` conjugated by `s(τ)`
(`TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_mem_frobeniusSet`). The Frobenius lifts above
`Pl` are dense in `G_F` (`TauCeti.GaloisRep.dense_frobeniusSet`) and `g ↦ P_ρ(g)(s(g))` is
continuous (`TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_dense`).

## Main results

* `TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_frobeniusSet`: vanishing at every Frobenius
  lift above a set of places of density one gives vanishing on `G_F`.
* `TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_frobenius`: the same from unramifiedness on
  `Pl` and vanishing at one Frobenius lift above each place of `Pl`.

## References

* G. Boxer, F. Calegari, T. Gee and V. Pilloni, *Modularity theorems for abelian surfaces*,
  §4.11, pp. 109–110.
-/

public section

open NumberField IsDedekindDomain Polynomial Pointwise

namespace TauCeti.ContinuousRep

variable {F : Type*} [Field F]

/-- Evaluation of polynomials intertwines semiconjugate elements: if `u * x = y * u`, then
`u * p(x) = p(y) * u`. -/
private theorem mul_aeval_eq_aeval_mul {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
    {u x y : B} (h : SemiconjBy u x y) (p : R[X]) : u * aeval x p = aeval y p * u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← mul_assoc, ← Algebra.commutes, mul_assoc,
      (h.pow_right n).eq, ← mul_assoc]

section Spread

variable [PerfectField F] {A M N : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [Module.Free A M] [Module.Finite A M]
  [AddCommGroup N] [Module A N] [TopologicalSpace N]
  {ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M}
  {s : ContinuousRep (Field.absoluteGaloisGroup F) A N}
  {Pl : Set (HeightOneSpectrum (𝓞 F))}

/-- **The Frobenius identity at an unramified place is well defined.** If `ρ` and `s` are
unramified at every place of `Pl` and `P_ρ(Φ)(s(Φ)) = 0` for one Frobenius lift `Φ` above each
place of `Pl`, then `P_ρ(Φ')(s(Φ')) = 0` for every Frobenius lift `Φ'` above a place of `Pl`. -/
theorem aeval_charpoly_eq_zero_of_mem_frobeniusSet
    (hρ : ∀ v ∈ Pl, ρ.IsUnramifiedAt v) (hs : ∀ v ∈ Pl, s.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        aeval (s Φ) (ρ Φ).charpoly = 0)
    {Φ' : Field.absoluteGaloisGroup F} (hΦ' : Φ' ∈ GaloisRep.frobeniusSet Pl) :
    aeval (s Φ') (ρ Φ').charpoly = 0 := by
  obtain ⟨v, hv, Q', hQ', hQ'v, hΦ'⟩ := GaloisRep.mem_frobeniusSet.1 hΦ'
  obtain ⟨Q, hQ, hQv, Φ, hΦ, hΦ0⟩ := h v hv
  rw [(hρ v hv).charpoly_apply_eq hQ hQ' hQv hQ'v hΦ hΦ']
  -- `Q' = τ • Q`, so `Φ'` and `τ Φ τ⁻¹` differ by inertia at `Q'`, which `s` kills.
  have := hQ.isPrime
  have := hQ'.isPrime
  obtain ⟨τ, rfl⟩ := GaloisRep.exists_smul_eq_of_under_eq Q Q' (hQv.trans hQ'v.symm)
  have hi : Φ' * (τ * Φ * τ⁻¹)⁻¹ ∈ GaloisRep.inertiaGroup F (τ • Q) :=
    hΦ'.mul_inv_mem_inertia (hΦ.conj τ)
  have h1 : s (Φ' * (τ * Φ * τ⁻¹)⁻¹) = 1 := isUnramifiedAt_iff.1 (hs v hv) _ hQ' hQ'v _ hi
  have hΦ'eq : s Φ' = s (τ * Φ * τ⁻¹) := by
    rw [← one_mul (s (τ * Φ * τ⁻¹)), ← h1, ← map_mul, inv_mul_cancel_right]
  have hsc : SemiconjBy (s τ) (s Φ) (s Φ') := by
    rw [hΦ'eq, SemiconjBy, ← map_mul, ← map_mul, inv_mul_cancel_right]
  have hτ : s τ * s τ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 := mul_aeval_eq_aeval_mul hsc (ρ Φ).charpoly
  rw [hΦ0, mul_zero] at h2
  rw [← mul_one (aeval (s Φ') _), ← hτ, ← mul_assoc, ← h2, zero_mul]

end Spread

section Density

variable [NumberField F] {A M N : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [T2Space A]
  [AddCommGroup M] [Module A M] [Module.Free A M] [Module.Finite A M] [TopologicalSpace M]
  [IsModuleTopology A M]
  [AddCommGroup N] [Module A N] [Module.Free A N] [Module.Finite A N] [TopologicalSpace N]
  [IsModuleTopology A N]
  {ρ : ContinuousRep (Field.absoluteGaloisGroup F) A M}
  {s : ContinuousRep (Field.absoluteGaloisGroup F) A N}
  {Pl : Set (HeightOneSpectrum (𝓞 F))}

/-- **Frobenius identities from the Frobenius set.** If `P_ρ(Φ)(s(Φ)) = 0` for every arithmetic
Frobenius lift `Φ` above a set of places of Dirichlet density one, then `P_ρ(g)(s(g)) = 0` for
every `g ∈ G_F`. -/
theorem aeval_charpoly_eq_zero_of_frobeniusSet (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (h : ∀ Φ ∈ GaloisRep.frobeniusSet Pl, aeval (s Φ) (ρ Φ).charpoly = 0)
    (g : Field.absoluteGaloisGroup F) : aeval (s g) (ρ g).charpoly = 0 :=
  aeval_charpoly_eq_zero_of_dense ρ s (GaloisRep.dense_frobeniusSet hPl) h g

/-- **Frobenius identities.** If `ρ` and `s` are unramified at every place of a set `Pl` of
Dirichlet density one and `P_ρ(Frob_v)(s(Frob_v)) = 0` at every place `v` of `Pl`, tested at one
Frobenius lift above each place, then `P_ρ(g)(s(g)) = 0` for every `g ∈ G_F`. No finiteness of
the ramification sets is assumed. -/
theorem aeval_charpoly_eq_zero_of_frobenius (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (hρ : ∀ v ∈ Pl, ρ.IsUnramifiedAt v) (hs : ∀ v ∈ Pl, s.IsUnramifiedAt v)
    (h : ∀ v ∈ Pl, ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∃ Φ, GaloisRep.IsArithFrobAtIntegralPrime Φ Q ∧
        aeval (s Φ) (ρ Φ).charpoly = 0)
    (g : Field.absoluteGaloisGroup F) : aeval (s g) (ρ g).charpoly = 0 :=
  aeval_charpoly_eq_zero_of_frobeniusSet hPl
    (fun _ hΦ ↦ aeval_charpoly_eq_zero_of_mem_frobeniusSet hρ hs h hΦ) g

end Density

end TauCeti.ContinuousRep
