/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Reducing modules with a basis modulo an ideal

For a basis over the original ring, reducing each coordinate gives an equivalence
from the reduced module to finitely supported families of residue classes. These
equivalences commute with reduction along an inclusion of ideals.

If a linear map sends generators of its source to lifts of a basis modulo `I`, then it
induces an isomorphism modulo `I`. In particular the linear combination map for lifts of
a basis modulo a principal ideal `(r)` becomes bijective on reduction modulo `r`. This
gives the input for lifting such a basis to higher powers of the ideal.
-/

public section

open Function Submodule

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {I : Ideal R} {r : R}

namespace Module.Basis

section QuotSMulEquiv

/-- Reduce the coordinates of a free module modulo an ideal. This identifies the
quotient by the ideal times the module with finitely supported residue coordinates. -/
noncomputable def quotSMulEquiv (b : Basis ι R N) (J : Ideal R) :
    (N ⧸ J • (⊤ : Submodule R N)) ≃ₗ[R] (ι →₀ R ⧸ J) :=
  (TensorProduct.quotTensorEquivQuotSMul N J).symm ≪≫ₗ
    (b.baseChange (R ⧸ J)).repr.restrictScalars R

@[simp]
theorem quotSMulEquiv_mk (b : Basis ι R N) (J : Ideal R) (x : N) (i : ι) :
    b.quotSMulEquiv J (Submodule.Quotient.mk x) i = Ideal.Quotient.mk J (b.repr x i) := by
  rw [quotSMulEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    TensorProduct.quotTensorEquivQuotSMul_symm_mk, baseChange_repr_tmul]
  simp [Algebra.smul_def]

/-- The coordinate vector with a single residue coefficient lifts to a multiple of a
basis vector modulo the ideal. -/
@[simp↓]
theorem quotSMulEquiv_symm_single_mk (b : Basis ι R N) (J : Ideal R) (i : ι) (r : R) :
    (b.quotSMulEquiv J).symm (Finsupp.single i (Ideal.Quotient.mk J r)) =
      Submodule.Quotient.mk (r • b i) := by
  change TensorProduct.quotTensorEquivQuotSMul N J
    ((b.baseChange (R ⧸ J)).repr.symm (Finsupp.single i (Ideal.Quotient.mk J r))) = _
  rw [baseChange_repr_symm_single, TensorProduct.quotTensorEquivQuotSMul_mk_tmul]

/-- The quotient map for an inclusion of ideals reduces each coordinate by the
corresponding scalar quotient map. -/
@[simp]
theorem quotSMulEquiv_factor (b : Basis ι R N) {J K : Ideal R} (h : J ≤ K)
    (x : N ⧸ J • (⊤ : Submodule R N)) (i : ι) :
    b.quotSMulEquiv K (Submodule.factor (Submodule.smul_mono_left h) x) i =
      Ideal.Quotient.factor h (b.quotSMulEquiv J x i) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
    Submodule.mkQ_apply, quotSMulEquiv_mk, quotSMulEquiv_mk, Ideal.Quotient.factor_mk]

end QuotSMulEquiv

variable (b : Module.Basis ι (R ⧸ I) (M ⧸ (I • ⊤ : Submodule R M)))

/-- A map taking a generating family to lifts of a basis modulo `I` is bijective modulo `I`. -/
theorem bijective_mapQSMulTop_of_lift {c : ι → N} (hc : span R (Set.range c) = ⊤)
    {f : N →ₗ[R] M}
    (hf : ∀ i, Submodule.Quotient.mk (f (c i)) = b i) :
    Bijective (I.mapQSMulTop f) := by
  let w := (I • (⊤ : Submodule R N)).mkQ ∘ c
  have hw : span (R ⧸ I) (Set.range w) = ⊤ := by
    rw [← restrictScalars_eq_top_iff R, Set.range_comp,
      ← map_mkQ_span_eq_restrictScalars_span, hc, Submodule.map_top, range_mkQ]
  have he : I.mapQSMulTop f ∘ w = b := by
    funext i
    simp only [comp_apply, w, mkQ_apply, Ideal.mapQSMulTop_mk, hf]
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
