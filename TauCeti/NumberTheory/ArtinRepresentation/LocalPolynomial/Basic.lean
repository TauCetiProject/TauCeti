/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.NumberTheory.ArtinRepresentation.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Local polynomials of Artin representations

The local polynomial is the reverse characteristic polynomial of arithmetic Frobenius on
inertia invariants. It therefore includes the ramified factors, where the space of invariants
can be smaller than the original representation. Changing the Frobenius lift has no effect on
invariants, and changing the prime above the given finite place conjugates the operator.

See J. W. Cogdell, *On Artin L-functions*, p. 12 (local factors and their properties).
-/

public noncomputable section

open NumberField IsDedekindDomain Polynomial TauCeti.GaloisRep
open scoped Pointwise

namespace TauCeti.ArtinRep

variable {F : Type*} [Field F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

local notation "O" => integralClosure (𝓞 F) (AlgebraicClosure F)

/-- The subspace fixed by inertia at a prime of the integral closure in `F^alg`. -/
def inertiaInvariants (ρ : ArtinRep F V) (Q : Ideal O) : Submodule ℂ V :=
  Representation.invariants ((ρ.toRepresentation.comp (decompositionGroup F Q).subtype).comp
    (Q.inertia (decompositionGroup F Q)).subtype)

/-- The inertia invariants are the invariants of the restriction of `ρ` to inertia, viewed inside
the decomposition group. -/
theorem inertiaInvariants_def (ρ : ArtinRep F V) (Q : Ideal O) :
    ρ.inertiaInvariants Q =
      Representation.invariants ((ρ.toRepresentation.comp (decompositionGroup F Q).subtype).comp
        (Q.inertia (decompositionGroup F Q)).subtype) :=
  (rfl)

/-- Membership in the inertia invariants means being fixed by the ambient inertia subgroup. -/
@[simp] theorem mem_inertiaInvariants_iff (ρ : ArtinRep F V) {Q : Ideal O} {x : V} :
    x ∈ ρ.inertiaInvariants Q ↔ ∀ s ∈ inertiaGroup F Q, ρ.toRepresentation s x = x := by
  rw [inertiaInvariants]
  constructor
  · intro hx s hs
    exact (Representation.mem_invariants _ _).mp hx
      ⟨⟨s, Q.inertia_le_stabilizer hs⟩, hs⟩
  · intro hx
    exact (Representation.mem_invariants _ _).mpr fun s ↦ hx s.val.val s.property

/-- The inertia invariants at a prime are the whole space exactly if the inertia group at that prime
acts trivially. -/
theorem inertiaInvariants_eq_top_iff {ρ : ArtinRep F V} {Q : Ideal O} :
    ρ.inertiaInvariants Q = ⊤ ↔ inertiaGroup F Q ≤ ρ.ker := by
  simp only [Submodule.eq_top_iff', mem_inertiaInvariants_iff, ← ker_toRepresentation,
    IsMemLE.le_iff_mem_imp_mem, MonoidHom.mem_ker, LinearMap.ext_iff, one_apply_eq_self]
  exact ⟨fun h _ hs x ↦ h x _ hs, fun h x _ hs ↦ h hs x⟩

/-- The Frobenius operator on the inertia invariants at a chosen prime. -/
def frobeniusOnInertiaInvariants (ρ : ArtinRep F V) {Q : Ideal O} [Q.IsPrime]
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q) :
    Module.End ℂ (ρ.inertiaInvariants Q) :=
  Representation.toInvariants (ρ.toRepresentation.comp (decompositionGroup F Q).subtype)
    (Q.inertia (decompositionGroup F Q)) ⟨σ, hσ.mem_stabilizer⟩

/-- On the underlying vector the restricted Frobenius is the original action. -/
@[simp] theorem coe_frobeniusOnInertiaInvariants_apply (ρ : ArtinRep F V) {Q : Ideal O}
    [Q.IsPrime] {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q)
    (x : ρ.inertiaInvariants Q) : (ρ.frobeniusOnInertiaInvariants hσ x : V) =
      ρ.toRepresentation σ x := (rfl)

/-- The `m`-th power of the Frobenius operator on the inertia invariants is the action of
`σ ^ m`. -/
@[simp]
theorem coe_frobeniusOnInertiaInvariants_pow_apply (ρ : ArtinRep F V) {Q : Ideal O} [Q.IsPrime]
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q) (m : ℕ)
    (x : ρ.inertiaInvariants Q) :
    ((ρ.frobeniusOnInertiaInvariants hσ ^ m) x : V) = ρ.toRepresentation (σ ^ m) x := by
  let σ' : decompositionGroup F Q := ⟨σ, hσ.mem_stabilizer⟩
  let μ := Representation.toInvariants (ρ.toRepresentation.comp (decompositionGroup F Q).subtype)
    (Q.inertia (decompositionGroup F Q))
  -- Unfold `frobeniusOnInertiaInvariants` to `μ σ'`, so `map_pow` can act on its argument.
  change ((μ σ' ^ m) x : V) = _
  rw [← map_pow]
  simp only [μ, σ', Representation.subrepresentation_apply, MonoidHom.comp_apply,
    Subgroup.coe_subtype, SubgroupClass.coe_pow]
  -- `simp` does not rewrite with `LinearMap.coe_restrict_apply` here, as `x` is typed by
  -- `inertiaInvariants` rather than by the `invariants` submodule it unfolds to.
  exact LinearMap.coe_restrict_apply _ x

/-- The Frobenius operator on inertia invariants is independent of the lift at a fixed prime. -/
theorem frobeniusOnInertiaInvariants_eq (ρ : ArtinRep F V) {Q : Ideal O} [Q.IsPrime]
    {σ τ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q)
    (hτ : IsArithFrobAtIntegralPrime τ Q) :
    ρ.frobeniusOnInertiaInvariants hσ = ρ.frobeniusOnInertiaInvariants hτ := by
  ext x : 1
  apply Subtype.ext
  simp only [coe_frobeniusOnInertiaInvariants_apply]
  calc
    ρ.toRepresentation σ x = ρ.toRepresentation (σ * τ⁻¹) (ρ.toRepresentation τ x) := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right]
    _ = ρ.toRepresentation τ x := by
      simpa only [coe_frobeniusOnInertiaInvariants_apply] using
        (ρ.mem_inertiaInvariants_iff.mp (ρ.frobeniusOnInertiaInvariants hτ x).property)
          _ (hσ.mul_inv_mem_inertia hτ)

/-- The action of a conjugate on a transported vector is the transport of the original action. -/
private theorem conj_apply_apply (ρ : ArtinRep F V) (g t : Field.absoluteGaloisGroup F) (x : V) :
    ρ.toRepresentation (MulAut.conj g t) (ρ.toRepresentation g x) =
      ρ.toRepresentation g (ρ.toRepresentation t x) := by
  simp only [MulAut.conj_apply, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right]

/-- Transport the inertia invariants to a conjugate prime using the representing operator. -/
theorem map_inertiaInvariants (ρ : ArtinRep F V) (Q : Ideal O)
    (g : Field.absoluteGaloisGroup F) :
    (ρ.inertiaInvariants Q).map (ρ.toRepresentation g) = ρ.inertiaInvariants (g • Q) := by
  ext y
  rw [Submodule.mem_map, mem_inertiaInvariants_iff]
  have hI : inertiaGroup F (g • Q) = (inertiaGroup F Q).map (MulAut.conj g) :=
    Ideal.inertia_smul g Q
  constructor
  · rintro ⟨x, hx, rfl⟩ s hs
    rw [hI] at hs
    obtain ⟨t, ht, rfl⟩ := Subgroup.mem_map.mp hs
    refine (conj_apply_apply ρ g t x).trans ?_
    rw [ρ.mem_inertiaInvariants_iff.mp hx t ht]
  · intro hy
    refine ⟨ρ.toRepresentation g⁻¹ y, ρ.mem_inertiaInvariants_iff.mpr ?_,
      ρ.toRepresentation.self_inv_apply g y⟩
    intro t ht
    apply (ρ.toRepresentation.apply_bijective g).injective
    rw [← conj_apply_apply, Representation.self_inv_apply]
    exact hy (MulAut.conj g t) (by
      rw [hI]
      exact Subgroup.mem_map.mpr ⟨t, ht, rfl⟩)

/-- Conjugating the prime and the Frobenius lift preserves the characteristic polynomial. -/
private theorem charpoly_frobeniusOnInertiaInvariants_conj (ρ : ArtinRep F V) {Q : Ideal O}
    [Q.IsPrime] {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q)
    (g : Field.absoluteGaloisGroup F) :
    (ρ.frobeniusOnInertiaInvariants (hσ.conj g)).charpoly =
      (ρ.frobeniusOnInertiaInvariants hσ).charpoly := by
  let u : LinearMap.GeneralLinearGroup ℂ V := ρ.toRepresentation.toHomUnits g
  let e := u.toLinearEquiv.ofSubmodules _ _ (map_inertiaInvariants ρ Q g)
  rw [← e.charpoly_conj (ρ.frobeniusOnInertiaInvariants hσ)]
  congr 1
  ext x : 1
  obtain ⟨y, rfl⟩ := e.surjective x
  apply Subtype.ext
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, coe_frobeniusOnInertiaInvariants_apply]
  have he (z : ρ.inertiaInvariants Q) : (e z : V) = ρ.toRepresentation g z := by
    simpa only [LinearMap.GeneralLinearGroup.coe_toLinearEquiv, u, MonoidHom.coe_toHomUnits]
      using u.toLinearEquiv.ofSubmodules_apply (ρ.map_inertiaInvariants Q g) z
  simp only [he, coe_frobeniusOnInertiaInvariants_apply]
  exact conj_apply_apply ρ g σ y

/-- The restricted Frobenius has finite order, since the Artin representation has finite image. -/
theorem isOfFinOrder_frobeniusOnInertiaInvariants (ρ : ArtinRep F V) {Q : Ideal O}
    [Q.IsPrime] {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobAtIntegralPrime σ Q) :
    IsOfFinOrder (ρ.frobeniusOnInertiaInvariants hσ) := by
  let S := Q.inertia (decompositionGroup F Q)
  let σ' : decompositionGroup F Q := ⟨σ, hσ.mem_stabilizer⟩
  let μ := Representation.toInvariants (ρ.toRepresentation.comp (decompositionGroup F Q).subtype) S
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨ρ.ker.index, Nat.pos_of_ne_zero
    Subgroup.index_ne_zero_of_finite, ?_⟩
  -- Name the representation of the decomposition group so `map_pow` can act on its argument.
  change μ σ' ^ ρ.ker.index = 1
  rw [← map_pow]
  ext x : 1
  apply Subtype.ext
  exact LinearMap.congr_fun ((ρ.toRepresentation.map_pow σ _).trans
    (ρ.toRepresentation_pow_index_ker σ)) x

variable [NumberField F]

/-- The Artin local polynomial `det(1 - T Φ | Vᴵ)` at a finite place, with `Φ` arithmetic
Frobenius and `I` inertia. The choices in this definition are eliminated by
`localPolynomial_eq_reverse_charpoly`. -/
def localPolynomial (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F)) : ℂ[X] := by
  classical
  let hQ := exists_prime_and_isArithFrobAtIntegralPrime v.asIdeal
  let Q := hQ.choose
  letI : Q.IsPrime := hQ.choose_spec.choose
  let h := hQ.choose_spec.choose_spec.2
  exact (ρ.frobeniusOnInertiaInvariants h.choose_spec).charpoly.reverse

/-- Compute the local polynomial using any prime above the place and any arithmetic Frobenius
lift at that prime. -/
theorem localPolynomial_eq_reverse_charpoly (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F))
    {Q : Ideal O} [Q.IsPrime] (hQ : Q.under (𝓞 F) = v.asIdeal) {σ : Field.absoluteGaloisGroup F}
    (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ρ.localPolynomial v = (ρ.frobeniusOnInertiaInvariants hσ).charpoly.reverse := by
  classical
  unfold localPolynomial
  let hP := exists_prime_and_isArithFrobAtIntegralPrime v.asIdeal
  let P := hP.choose
  have : P.IsPrime := hP.choose_spec.choose
  obtain ⟨g, hg⟩ := exists_smul_eq_of_under_eq P Q (hP.choose_spec.choose_spec.1.trans hQ.symm)
  let h := hP.choose_spec.choose_spec.2
  have hc := charpoly_frobeniusOnInertiaInvariants_conj ρ h.choose_spec g
  obtain rfl := hg
  exact congrArg Polynomial.reverse
    (hc.symm.trans (congrArg LinearMap.charpoly
      (frobeniusOnInertiaInvariants_eq ρ (h.choose_spec.conj g) hσ)))

/-- The Artin local polynomial has constant term one, including at a ramified place. -/
@[simp] theorem localPolynomial_coeff_zero (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F)) :
    (ρ.localPolynomial v).coeff 0 = 1 := by
  obtain ⟨Q, hQ, hv, σ, hσ⟩ := exists_prime_and_isArithFrobAtIntegralPrime v.asIdeal
  have : Q.IsPrime := hQ
  rw [ρ.localPolynomial_eq_reverse_charpoly v hv hσ, coeff_zero_reverse]
  exact (ρ.frobeniusOnInertiaInvariants hσ).charpoly_monic

/-- Every root of the Artin local polynomial is a root of unity. -/
theorem isOfFinOrder_of_isRoot_localPolynomial (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F))
    {z : ℂ} (hz : (ρ.localPolynomial v).IsRoot z) : IsOfFinOrder z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero, localPolynomial_coeff_zero] at hz
    exact one_ne_zero hz
  obtain ⟨Q, hQ, hv, σ, hσ⟩ := exists_prime_and_isArithFrobAtIntegralPrime v.asIdeal
  have : Q.IsPrime := hQ
  rw [ρ.localPolynomial_eq_reverse_charpoly v hv hσ, IsRoot.def,
    eval_reverse_of_ne_zero _ hz0, mul_eq_zero] at hz
  obtain ⟨n, hn, hpow⟩ := (Module.End.isOfFinOrder_of_isRoot_charpoly
    (ρ.isOfFinOrder_frobeniusOnInertiaInvariants hσ)
    (hz.resolve_left (pow_ne_zero _ hz0))).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa only [inv_pow, inv_eq_one] using hpow⟩

/-- The degree of the Artin local polynomial is the dimension of inertia invariants at any
prime above the given finite place. -/
theorem natDegree_localPolynomial (ρ : ArtinRep F V) (v : HeightOneSpectrum (𝓞 F))
    {Q : Ideal O} [Q.IsPrime] (hQ : Q.under (𝓞 F) = v.asIdeal) :
    (ρ.localPolynomial v).natDegree = Module.finrank ℂ (ρ.inertiaInvariants Q) := by
  have : Finite (𝓞 F ⧸ Q.under (𝓞 F)) := hQ.symm ▸ inferInstance
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAtIntegralPrime Q
  rw [ρ.localPolynomial_eq_reverse_charpoly v hQ hσ]
  exact LinearMap.natDegree_reverse_charpoly_of_det_ne_zero
    (LinearMap.isUnit_det _ (ρ.isOfFinOrder_frobeniusOnInertiaInvariants hσ).isUnit).ne_zero

end TauCeti.ArtinRep
