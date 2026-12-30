/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.ZpExtension
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import TauCeti.NumberTheory.LocalField.Tame.InertiaCharacter
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Inertia
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.InfiniteGalois
import TauCeti.RingTheory.Ideal.GoingUp

/-!
# Unramifiedness away from p in abelian pro-p extensions

Let `L / K` be an abelian Galois extension of a number field with torsion-free pro-`p` Galois
group. Inertia at every finite place away from `p` is trivial, and each subextension
is unramified there. This applies in particular to every layer of a `ℤ_p`-extension.
The argument uses the full Galois group of the tower. Wild inertia has trivial image by
coprimality, and the tame Frobenius relation makes the inertia image torsion in the abelian
quotient. Thus local inertia acts trivially on the whole tower, which places it inside the
maximal extension unramified outside the primes dividing `p`.

## References

* R. Sharifi, *Iwasawa theory*, Proposition 3.1.9.
* The tame inertia argument was informed by
  `acmepjz/lean-iwasawa` (commit `c03af8634a74ece5bf1c7fabd7e8ec09f03e2d50`),
  `Iwasawalib/NumberTheory/ZpExtension/TameLocalExponent.lean`,
  especially `MvZpExtension.exists_restrictNormalHom_pow_eq_one_of_liesOver_adicAbv`.
  That proof bounds exponents in finite quotients. Here we kill inertia in the full Galois group.
-/

public section

open NumberField IsDedekindDomain IntermediateField ValuativeRel
open scoped NumberField

namespace TauCeti

open RestrictedRamification LocalFieldsRamification

variable {p : ℕ} {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]

namespace IsProP

open scoped IsMulCommutative

/-- An abelian subextension of the separable closure with torsion-free pro-`p` Galois group
lies in the maximal extension unramified outside the primes over `p`. -/
theorem le_maxUnramifiedOutside {F : IntermediateField K (SeparableClosure K)}
    [IsAbelianGalois K F] [IsMulTorsionFree Gal(F/K)] (h : IsProP p Gal(F/K)) :
    F ≤ maxUnramifiedOutside K (SeparableClosure K) {v | (p : 𝓞 K) ∈ v.asIdeal} := by
  let ρ : AbsoluteGaloisGroup K →ₜ* Gal(F/K) :=
    ⟨AlgEquiv.restrictNormalHom F, InfiniteGalois.restrictNormalHom_continuous F⟩
  rw [IntermediateField.le_iff_fixingSubgroup_le, ← F.restrictNormalHom_ker]
  have : T2Space Gal(F/K) := krullTopology_t2
  have : T1Space Gal(F/K) := T2Space.t1Space
  apply fixingSubgroup_maxUnramifiedOutside_le_ker K ρ
  -- Test the kernel on local inertia using the residue characteristic of the completion.
  intro v hv τ σ hσ
  have hp := (CharP.prime_ringChar 𝓀[v.adicCompletion K]).coprime_iff_not_dvd.mpr
    (mt v.ringChar_residueField_adicCompletion_dvd_iff.mp hv)
  rw [separableClosureInertiaSubgroup_def] at hσ
  obtain ⟨g, hg, rfl⟩ := hσ
  let φ := ρ.comp (absoluteGaloisGroupMap τ)
  exact inertiaSubgroup_le_ker_of_isProP h hp
    (φ.comp (absoluteGaloisGroupRestrictEquiv _).toContinuousMonoidHom) hg

variable [IsAbelianGalois K L] [IsMulTorsionFree Gal(L/K)] (h : IsProP p Gal(L/K))

include h

/-- Every subextension of an abelian Galois extension with torsion-free pro-`p`
Galois group is unramified at every finite place away from `p`. -/
theorem isUnramifiedIn_of_natCast_notMem (M : IntermediateField K L)
    {v : HeightOneSpectrum (𝓞 K)} (hv : (p : 𝓞 K) ∉ v.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let e := ι.equivFieldRange.autCongrContinuousMulEquiv
  have : IsAbelianGalois K ι.fieldRange := .of_algHom ι.equivFieldRange.symm.toAlgHom
  have : IsMulTorsionFree Gal(ι.fieldRange/K) :=
    e.symm.injective.isMulTorsionFree e.symm.toMulEquiv.toMonoidHom
  have hle := (h.of_equiv e).le_maxUnramifiedOutside
  have hfin (N : IntermediateField K M) [FiniteDimensional K N] :
      Algebra.IsUnramifiedIn (𝓞 N) v.asIdeal := by
    let j := ι.comp M.val
    have : FiniteDimensional K (N.map j) := (N.equivMap j).toLinearEquiv.finiteDimensional
    have hN : N.map j ≤ ι.fieldRange := by
      rintro _ ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    exact (Ideal.isUnramifiedIn_map_iff _ N j).mp
      (le_maxUnramifiedOutside_iff.mp (hN.trans hle) v hv)
  -- Uniqueness of lifts can be tested one algebraic integer at a time.
  intro Q hQ hQv
  apply Algebra.FormallyUnramified.iff_comp_injective.mpr
  intro B _ _ I hI f g hfg
  apply IsLocalization.algHom_ext Q.primeCompl
  refine AlgHom.ext fun x ↦ ?_
  let N := K⟮(x : M)⟯
  have : FiniteDimensional K N := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (x : M))
  obtain ⟨y, hy⟩ := (RingOfIntegers.mem_range_algebraMap_iff_coe_mem_range (K := N) x).mpr
    ⟨⟨x, mem_adjoin_simple_self K _⟩, rfl⟩
  have := hfin N (Q.under (𝓞 N)) inferInstance (Ideal.LiesOver.tower_bot Q _ _)
  let ψ := Localization.localAlgHom (Q.under (𝓞 N)) Q
    (IsScalarTower.toAlgHom (𝓞 K) (𝓞 N) (𝓞 M)) rfl
  have heq : f.comp ψ = g.comp ψ :=
    Algebra.FormallyUnramified.comp_injective I hI (congrArg (fun k ↦ k.comp ψ) hfg)
  have hψ : ψ (algebraMap (𝓞 N) _ y) = algebraMap (𝓞 M) (Localization.AtPrime Q) x := by
    rw [← hy]
    exact Localization.localRingHom_to_map _ _ _ rfl y
  simpa only [AlgHom.comp_apply, hψ] using!
    DFunLike.congr_fun heq (algebraMap (𝓞 N) _ y)

/-- In an abelian Galois extension with torsion-free pro-`p` Galois group, inertia is trivial
at every ideal above a finite prime away from `p`. -/
theorem inertia_eq_bot_of_natCast_notMem {v : HeightOneSpectrum (𝓞 K)} (hv : (p : 𝓞 K) ∉ v.asIdeal)
    (Q : Ideal (𝓞 L)) (hQv : Q.under (𝓞 K) = v.asIdeal) :
    Q.inertia Gal(L/K) = ⊥ := by
  obtain ⟨P, hP, hQP, hPv⟩ := Ideal.exists_isMaximal_le_and_under_eq (hP := v.isMaximal) hQv
  have := hP.isPrime
  have : P.LiesOver v.asIdeal := ⟨hPv.symm⟩
  refine eq_bot_iff.mpr ((AddSubgroup.inertia_mono _ (Submodule.toAddSubgroup_mono hQP)).trans
    (le_of_eq ((P.inertia_eq_bot_iff_forall_isUnramifiedAt (K := K)).mpr ?_)))
  intro M
  exact h.isUnramifiedIn_of_natCast_notMem M.toIntermediateField hv _ inferInstance
    (Ideal.LiesOver.tower_bot P _ _)

end IsProP

namespace ZpExtension

variable [Fact p.Prime] (E : ZpExtension p K L)

include E

/-- Every layer of a `ℤ_p`-extension is unramified at each finite place away from `p`. -/
theorem isUnramifiedIn_layer_of_natCast_notMem (n : ℕ)
    {v : HeightOneSpectrum (𝓞 K)} (hv : (p : 𝓞 K) ∉ v.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 (E.layer n)) v.asIdeal := by
  have := E.isAbelianGalois
  have : IsMulTorsionFree Gal(L/K) :=
    E.galEquiv.injective.isMulTorsionFree E.galEquiv.toMulEquiv.toMonoidHom
  exact E.isProP.isUnramifiedIn_of_natCast_notMem (E.layer n) hv

/-- In the full `ℤ_p`-extension, inertia is trivial at every ideal whose contraction to the base
is a finite prime away from `p`. -/
theorem inertia_eq_bot_of_natCast_notMem {v : HeightOneSpectrum (𝓞 K)} (hv : (p : 𝓞 K) ∉ v.asIdeal)
    (Q : Ideal (𝓞 L)) (hQv : Q.under (𝓞 K) = v.asIdeal) :
    Q.inertia Gal(L/K) = ⊥ := by
  have := E.isAbelianGalois
  have : IsMulTorsionFree Gal(L/K) :=
    E.galEquiv.injective.isMulTorsionFree E.galEquiv.toMulEquiv.toMonoidHom
  exact E.isProP.inertia_eq_bot_of_natCast_notMem hv Q hQv

end ZpExtension

end TauCeti
