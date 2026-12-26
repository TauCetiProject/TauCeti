/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Transport
public import TauCeti.NumberTheory.NumberField.Ideal.SpecialInert.VerySpecial
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.Ideal.PrimesOver.Transport

/-!
# Transport of very special inert primes

A field isomorphism induces an isomorphism on maximal real subfields. Special inertness
is invariant by `Ideal.isSpecialInert_map_ringEquiv_iff`. For very special inertness one
must also compare splitting in the real parts of the reflexive closures. Any lift of
the base isomorphism to these real parts identifies the counts of primes and the degrees.
In particular very special inertness is independent of the choice of complex embedding.

The predicates are those of Liu, Tian, Xiao, Zhang and Zhu, *On the Beilinson–Bloch–Kato
conjecture for Rankin–Selberg motives*, Invent. Math. 228 (2022), Definition 3.3.4.
-/

public section

open NumberField TauCeti.NumberField TauCeti.CMType

namespace Ideal

variable {F F' : Type*} [Field F] [NumberField F] [StarCompCommute F]
  [Field F'] [NumberField F'] {v : Ideal (𝓞 (maximalRealSubfield F))}

/-- An isomorphism of CM fields transports very special inert primes, for arbitrary
complex embeddings of the two fields. -/
theorem isVerySpecialInert_map_ringEquiv_iff (e : F ≃+* F') (τ : F →+* ℂ) (τ' : F' →+* ℂ) :
    (v.map (RingOfIntegers.mapRingEquiv e.maximalRealSubfieldCongr :
      𝓞 (maximalRealSubfield F) →+* 𝓞 (maximalRealSubfield F'))).IsVerySpecialInert τ' ↔
      v.IsVerySpecialInert τ := by
  obtain ⟨f, hf⟩ := e.exists_maximalRealSubfield_reflexiveClosure_equiv τ τ'
  have h := RingEquiv.algebraMap_comp_mapRingEquiv e.maximalRealSubfieldCongr f hf
  have hcard := ncard_primesOver_map_ringEquiv _ _ h v
  have hdeg := Algebra.finrank_eq_of_equiv_equiv (RingOfIntegers.mapRingEquiv
    e.maximalRealSubfieldCongr) (RingOfIntegers.mapRingEquiv f) h
  have hs := isSpecialInert_map_ringEquiv_iff (v := v) e.maximalRealSubfieldCongr e
    (fun x ↦ (e.coe_maximalRealSubfieldCongr_apply x).symm)
  exact ⟨fun hv ↦ ⟨hs.mp hv.toIsSpecialInert,
    hcard.symm.trans (hv.ncard_primesOver_eq_finrank.trans hdeg.symm)⟩,
    fun hv ↦ ⟨hs.mpr hv.toIsSpecialInert,
      hcard.trans (hv.ncard_primesOver_eq_finrank.trans hdeg)⟩⟩

/-- Very special inertness is independent of the complex embedding used to form
the reflexive closure. -/
theorem isVerySpecialInert_congr (τ τ' : F →+* ℂ) :
    v.IsVerySpecialInert τ ↔ v.IsVerySpecialInert τ' := by
  simpa only [RingEquiv.maximalRealSubfieldCongr_refl, RingOfIntegers.mapRingEquiv_refl,
    RingEquiv.toRingHom_refl, map_id] using
      isVerySpecialInert_map_ringEquiv_iff (v := v) (RingEquiv.refl F) τ' τ

end Ideal
