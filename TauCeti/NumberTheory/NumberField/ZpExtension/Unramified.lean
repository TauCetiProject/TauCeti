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
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.InfiniteGalois
import TauCeti.RingTheory.Ideal.GoingUp

/-!
# Finite primes away from p in a ℤₚ-extension

Let `L / K` be a `ℤ_p`-extension with `K` a number field. Inertia at every finite place away
from `p` is trivial, and each finite subextension is unramified there.
The argument uses the full Galois group of the tower. Wild inertia has trivial image by
coprimality, and the tame Frobenius relation makes the inertia image torsion in the abelian
quotient. Thus local inertia acts trivially on the whole tower, which places it inside the
maximal extension unramified outside the primes dividing `p`.

## References

* R. Sharifi, *Iwasawa theory*, Proposition 3.1.9.
-/

public section

open NumberField IsDedekindDomain IntermediateField ValuativeRel
open scoped NumberField

namespace TauCeti.ZpExtension

open RestrictedRamification LocalFieldsRamification

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]

/-- Inside a separable closure, every `ℤ_p`-extension is contained in the maximal extension
unramified outside the primes over `p`. -/
theorem le_maxUnramifiedOutside {F : IntermediateField K (SeparableClosure K)}
    (E : ZpExtension p K F) :
    F ≤ maxUnramifiedOutside K (SeparableClosure K) {v | (p : 𝓞 K) ∈ v.asIdeal} := by
  have := E.isGalois
  -- Restriction to the tower, in the chosen p-adic coordinate.
  let res : AbsoluteGaloisGroup K →ₜ* Gal(F/K) :=
    ⟨AlgEquiv.restrictNormalHom F, InfiniteGalois.restrictNormalHom_continuous F⟩
  let ρ := E.galEquiv.toContinuousMonoidHom.comp res
  rw [← InfiniteGalois.fixedField_fixingSubgroup (maxUnramifiedOutside K _ _),
    le_fixedField_iff_le_fixingSubgroup, ← F.restrictNormalHom_ker,
    ← MonoidHom.ker_mulEquiv_comp _ E.galEquiv.toMulEquiv]
  apply fixingSubgroup_maxUnramifiedOutside_le_ker K ρ
  -- Test the kernel on local inertia using the residue characteristic of the completion.
  intro v hv τ σ hσ
  have hp := (CharP.prime_ringChar 𝓀[v.adicCompletion K]).coprime_iff_not_dvd.mpr
    (mt v.ringChar_residueField_adicCompletion_dvd_iff.mp hv)
  rw [separableClosureInertiaSubgroup_def] at hσ
  obtain ⟨g, hg, rfl⟩ := hσ
  let φ := ρ.comp (absoluteGaloisGroupMap τ)
  exact inertiaSubgroup_le_ker_of_isProP (isProP_multiplicative_padicInt p) hp
    (φ.comp (absoluteGaloisGroupRestrictEquiv _).toContinuousMonoidHom) hg

variable (E : ZpExtension p K L)

include E
/-- Every layer of a `ℤ_p`-extension is unramified at each finite place away from `p`.
They exhaust the finite intermediate fields by `TauCeti.ZpExtension.existsUnique_layer_eq`. -/
theorem isUnramifiedIn_layer_of_natCast_notMem (n : ℕ)
    {v : HeightOneSpectrum (𝓞 K)} (hv : (p : 𝓞 K) ∉ v.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 (E.layer n)) v.asIdeal := by
  let M := E.layer n
  have := E.isGalois
  -- Transport the tower to the separable closure and compare the layer with its image.
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have : FiniteDimensional K (M.map ι) := (M.equivMap ι).toLinearEquiv.finiteDimensional
  have hle : M.map ι ≤ ι.fieldRange :=
    IntermediateField.map_top ι ▸ IntermediateField.map_mono ι le_top
  have h := hle.trans (E.ofAlgEquiv ι.equivFieldRange).le_maxUnramifiedOutside
  exact (Ideal.isUnramifiedIn_map_iff _ M ι).mp (le_maxUnramifiedOutside_iff.mp h v hv)

/-- In the full `ℤ_p`-extension, inertia is trivial at every ideal whose contraction to the base
is a finite prime away from `p`. -/
theorem inertia_eq_bot_of_natCast_notMem {v : HeightOneSpectrum (𝓞 K)} (hv : (p : 𝓞 K) ∉ v.asIdeal)
    (Q : Ideal (𝓞 L)) (hQv : Q.under (𝓞 K) = v.asIdeal) :
    Q.inertia Gal(L/K) = ⊥ := by
  have := E.isGalois
  obtain ⟨P, hP, hQP, hPv⟩ := Ideal.exists_isMaximal_le_and_under_eq (hP := v.isMaximal) hQv
  have := hP.isPrime
  have : P.LiesOver v.asIdeal := ⟨hPv.symm⟩
  refine eq_bot_iff.mpr ((AddSubgroup.inertia_mono _ (Submodule.toAddSubgroup_mono hQP)).trans
    (le_of_eq ((P.inertia_eq_bot_iff_forall_isUnramifiedAt (K := K)).mpr ?_)))
  intro M
  obtain ⟨n, hn, -⟩ := E.existsUnique_layer_eq M.toIntermediateField
  have hur := E.isUnramifiedIn_layer_of_natCast_notMem n hv
  rw [hn] at hur
  exact hur _ inferInstance (Ideal.LiesOver.tower_bot P _ _)

end TauCeti.ZpExtension
