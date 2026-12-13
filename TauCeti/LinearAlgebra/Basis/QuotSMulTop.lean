/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Testing bijectivity modulo an ideal with a basis

If a linear map sends generators of its source to lifts of a basis modulo `I`, then it
induces an isomorphism modulo `I`. In particular the linear combination map for lifts of
a basis modulo a principal ideal `(r)` becomes bijective on reduction modulo `r`. This
gives the input for lifting such a basis to higher powers of the ideal.
-/

public section

open Function Submodule

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {I : Ideal R} {r : R}

/-- Bijectivity modulo a principal ideal can be tested on the quotient by the action of its
generator. -/
theorem QuotSMulTop.map_bijective_iff_mapQSMulTop (r : R) (f : N →ₗ[R] M) :
    Bijective (QuotSMulTop.map r f) ↔ Bijective ((Ideal.span {r}).mapQSMulTop f) := by
  have h := congrArg DFunLike.coe (QuotSMulTop.map_comp_quotEquivOfEq r f)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    LinearMap.coe_restrictScalars] at h
  rw [← Bijective.of_comp_iff _ (LinearEquiv.bijective
    (quotEquivOfEq _ _ (ideal_span_singleton_smul r (⊤ : Submodule R N)))), h,
    Bijective.of_comp_iff' (LinearEquiv.bijective _)]

namespace Module.Basis

variable (b : Module.Basis ι (R ⧸ I) (M ⧸ (I • ⊤ : Submodule R M)))

/-- A map taking a generating family to lifts of a basis modulo `I` is bijective modulo `I`. -/
theorem bijective_mapQSMulTop_of_lift {c : ι → N} (hc : span R (Set.range c) = ⊤)
    {f : N →ₗ[R] M}
    (hf : ∀ i, Submodule.Quotient.mk (f (c i)) = b i) :
    Bijective (I.mapQSMulTop f) := by
  let w := fun i ↦ Submodule.Quotient.mk (p := I • (⊤ : Submodule R N)) (c i)
  have hw : span (R ⧸ I) (Set.range w) = ⊤ := by
    rw [← restrictScalars_eq_top_iff R,
      ← map_mkQ_span_eq_restrictScalars_span (v := c) (w := w) (fun _ ↦ rfl),
      hc, Submodule.map_top, range_mkQ]
  have he : I.mapQSMulTop f ∘ w = b := by
    funext i
    simp only [comp_apply, w, Ideal.mapQSMulTop_mk, hf]
  apply LinearMap.bijective_of_linearIndependent_of_span_eq_top hw
  · rw [he]
    exact b.linearIndependent
  · rw [he]
    exact b.span_eq

variable (v : ι → M) (hv : ∀ i, Submodule.Quotient.mk (v i) = b i)
  (hI : I = Ideal.span {r})

include hv hI in
/-- The map from the free module sending its generators to the chosen lifts is bijective
modulo `r`. -/
theorem bijective_quotSMulTop_map_linearCombination :
    Bijective (QuotSMulTop.map r (Finsupp.linearCombination R v)) := by
  rw [QuotSMulTop.map_bijective_iff_mapQSMulTop, ← hI]
  exact b.bijective_mapQSMulTop_of_lift Finsupp.basisSingleOne.span_eq
    (fun i ↦ by simp [hv])

end Module.Basis
