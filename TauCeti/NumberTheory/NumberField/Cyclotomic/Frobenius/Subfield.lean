/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Cyclotomic exponents on subfields

Restricting the automorphism of a rational cyclotomic field with exponent `a` gives a
surjective map from residue units to the Galois group of each subfield. At a prime not
dividing the level, the residue unit of the prime acts by arithmetic Frobenius on the
subfield, and its order there is the residue degree of the prime. This expresses cyclotomic
reciprocity in residue coordinates even for subfields that are not themselves cyclotomic
fields.
-/

public section

open IsCyclotomicExtension IsCyclotomicExtension.Rat
open scoped NumberField

namespace IntermediateField

variable {N : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [IsCyclotomicExtension {N} ℚ L] (E : IntermediateField ℚ L)

variable (N) in
/-- The Artin map in residue coordinates for a subfield of a rational cyclotomic field of
level `N`: restrict the cyclotomic automorphism with the specified exponent. -/
noncomputable def cyclotomicArtin : (ZMod N)ˣ →* Gal(E/ℚ) := by
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  exact (AlgEquiv.restrictNormalHom E).comp (galEquivZMod N L).symm.toMonoidHom

/-- Acting by the Artin image of `a` on the subfield is the restriction of the cyclotomic
power automorphism with exponent `a`. -/
@[simp] theorem coe_cyclotomicArtin_apply (a : (ZMod N)ˣ) (x : E) :
    ↑(E.cyclotomicArtin N a x) = (galEquivZMod N L).symm a (x : L) := by
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  rw [cyclotomicArtin, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AlgEquiv.restrictNormalHom_apply]

/-- The Artin image of `a` is the restriction of the cyclotomic automorphism with exponent `a`,
for any proof that `E` is normal. -/
theorem cyclotomicArtin_apply [Normal ℚ E] (a : (ZMod N)ˣ) :
    E.cyclotomicArtin N a = ((galEquivZMod N L).symm a).restrictNormal E :=
  AlgEquiv.ext fun x ↦ Subtype.ext <| by
    rw [coe_cyclotomicArtin_apply, AlgEquiv.restrictNormal_apply]

/-- All automorphisms of the subfield arise by restricting a cyclotomic power automorphism. -/
theorem cyclotomicArtin_surjective : Function.Surjective (E.cyclotomicArtin N) := by
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  intro τ
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E) L τ
  refine ⟨galEquivZMod N L σ, ?_⟩
  simpa only [cyclotomicArtin, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply] using hσ

/-- The kernel in residue coordinates is the subgroup of cyclotomic exponents fixing the
subfield pointwise. -/
theorem ker_cyclotomicArtin : (E.cyclotomicArtin N).ker =
    E.fixingSubgroup.comap (galEquivZMod N L).symm.toMonoidHom := by
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  rw [cyclotomicArtin, ← MonoidHom.comap_ker, IntermediateField.restrictNormalHom_ker]

/-- At every prime of the subfield above a rational prime `p` coprime to the level,
the Artin image of `p mod N` acts by arithmetic Frobenius. -/
theorem isArithFrobAt_cyclotomicArtin {p : ℕ} [Fact p.Prime] (hp : p.Coprime N)
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    IsArithFrobAt ℤ (E.cyclotomicArtin N (ZMod.unitOfCoprime p hp)) P := by
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  obtain ⟨Q, -, hQ, hQP⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal (𝓞 L)) (by simp)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  have := Ideal.LiesOver.trans (𝔓 := Q) (P := P) (p := Ideal.span {(p : ℤ)})
  let σ := (galEquivZMod N L).symm (ZMod.unitOfCoprime p hp)
  have hσ := (TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime hp Q σ).2
    ((galEquivZMod N L).apply_symm_apply _)
  have hr := (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).2 hσ
  have h := hr.restrictNormal (M := E)
  rw [hQP] at h
  exact (Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ P).1 h

/-- **The order of the Artin image is the residue degree.** For a rational prime `p` coprime to the
level, the Artin image of `p mod N` on the subfield has order the residue degree over `ℚ` of any
prime of the subfield above `p`. -/
theorem orderOf_cyclotomicArtin_unitOfCoprime {p : ℕ} [Fact p.Prime] (hp : p.Coprime N)
    (P : Ideal (𝓞 E)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    orderOf (E.cyclotomicArtin N (ZMod.unitOfCoprime p hp)) = P.inertiaDeg ℤ := by
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  obtain ⟨⟨Q, hQ, hQP⟩⟩ := P.nonempty_primesOver (S := 𝓞 L)
  have := Ideal.LiesOver.trans (𝔓 := Q) (P := P) (p := Ideal.span {(p : ℤ)})
  have hNQ : (N : 𝓞 ℚ) ∉ Q.under (𝓞 ℚ) := by
    rw [Ideal.mem_under, map_natCast, Q.natCast_mem_iff_dvd_of_liesOver (p := p)]
    exact fun h ↦ (Fact.out : p.Prime).one_lt.ne' (hp.eq_one_of_dvd h)
  have := IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem L N hNQ Q
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) P := Algebra.IsUnramifiedAt.of_liesOver (𝓞 ℚ) P Q
  exact (P.inertiaDeg_eq_orderOf (E.isArithFrobAt_cyclotomicArtin hp P)).symm

end IntermediateField
