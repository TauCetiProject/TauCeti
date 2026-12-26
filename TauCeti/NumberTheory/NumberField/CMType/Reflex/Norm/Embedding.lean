/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Basic
import TauCeti.LinearAlgebra.Trace.Pi

/-!
# The reflex norm as a product over the embeddings of the type

Let `Φ` be a CM type on a number field `E` and `k ⊆ ℂ` a subfield containing the images `φ(E)` of
the embeddings `φ ∈ Φ`, for instance a finite extension of the reflex field `E*` containing all
conjugates of `E`. Then `k` contains `E*`, and the reflex norm `N_{k,Φ} : k → E` is

`N_{k,Φ}(a) = ∏_{φ ∈ Φ} φ⁻¹(Nm_{k/φ(E)}(a))`

(Milne, *Complex Multiplication*, Proposition 1.26). Indeed, the direct sum over `φ ∈ Φ` of
copies of `k`, on which `E` acts through `φ`, is a representation of `E` over `k` with the type
trace. The determinant over `E` of `a` on the copy indexed by `φ` is the norm from `k` to `E`
acting through `φ`, which `φ` identifies with the norm from `k` to `φ(E)`.

## Main results

* `TauCeti.CMType.reflexNorm_apply_eq_finprod_norm`: `N_{k,Φ}(a) = ∏_{φ ∈ Φ} φ⁻¹(Nm_{k/φ(E)}(a))`.

## References

* J. S. Milne, *Complex Multiplication*, §1, Proposition 1.26, p.17.
-/

public section

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The reflex norm as a product of relative norms.** If a subfield `k ⊆ ℂ` contains the image
`φ(E)` of every embedding `φ ∈ Φ`, then `k` contains the reflex field and

`N_{k,Φ}(a) = ∏_{φ ∈ Φ} φ⁻¹(Nm_{k/φ(E)}(a))`,

where `φ⁻¹ : φ(E) → E` inverts `φ`. If `k` has infinite degree, both sides are the junk value
`1`. -/
theorem reflexNorm_apply_eq_finprod_norm (Φ : CMType E) {k : IntermediateField ℚ ℂ}
    (hk : ∀ φ ∈ Φ, φ.toRatAlgHom.fieldRange ≤ k) (a : k) :
    Φ.reflexNorm (reflexField_le_of_forall_fieldRange_le hk) a =
      ∏ᶠ φ : Φ, letI := (IntermediateField.inclusion (hk φ.val φ.property)).toRingHom.toAlgebra
        φ.val.toRatAlgHom.equivFieldRange.symm (Algebra.norm φ.val.toRatAlgHom.fieldRange a) := by
  classical
  by_cases hfin : ¬FiniteDimensional ℚ k
  · -- Both sides are the junk value `1`: `k` has infinite degree over each `φ(E)`.
    rw [reflexNorm_eq_one_of_not_finiteDimensional hfin]
    refine (finprod_eq_one_of_forall_eq_one fun φ ↦ ?_).symm
    let := (IntermediateField.inclusion (hk φ.val φ.property)).toRingHom.toAlgebra
    have := φ.val.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
    rw [Algebra.norm_eq_one_of_not_module_finite fun h ↦ hfin (Module.Finite.trans
      φ.val.toRatAlgHom.fieldRange k), map_one]
  rw [not_not] at hfin
  have := Fintype.ofFinite Φ
  -- `E` acts on the copy of `k` indexed by `φ ∈ Φ` through `φ`, and componentwise on their
  -- product `Φ → k`.
  let φk (φ : Φ) : E →+* k := φ.val.codRestrict k.toSubalgebra fun c ↦ hk φ.val φ.property ⟨c, rfl⟩
  let alg (φ : Φ) : Algebra E k := (φk φ).toAlgebra
  let : Module E (Φ → k) := @Pi.module Φ (fun _ ↦ k) E _ _ fun φ ↦ (alg φ).toModule
  have : SMulCommClass E k (Φ → k) :=
    ⟨fun c b v ↦ funext fun φ ↦ mul_left_comm (φk φ c) b (v φ)⟩
  -- This product is a representation of `E` over `k` with the type trace.
  have htrace (c : E) : (LinearMap.trace k (Φ → k) (DistribSMul.toLinearMap k (Φ → k) c) : ℂ) =
      Φ.typeTrace c := by
    -- `c` multiplies the coordinate indexed by `φ` by `φ c`.
    have h : DistribSMul.toLinearMap k (Φ → k) c =
        LinearMap.piMap fun φ ↦ φk φ c • LinearMap.id := LinearMap.ext fun _ ↦ rfl
    rw [h, LinearMap.trace_piMap, typeTrace_apply, ← finsum_set_coe_eq_finsum_mem,
      finsum_eq_sum_of_fintype]
    simp [φk]
  have hfin' (φ : Φ) : @Module.Finite E k _ _ (alg φ).toModule := by
    let := alg φ
    exact Module.Finite.of_restrictScalars_finite ℚ E k
  -- The copies of `k` carry different `E`-module structures, so the instances of the product
  -- formula are given explicitly.
  rw [reflexNorm_eq_smulDet Φ _ (Φ → k) htrace, finprod_eq_prod_of_fintype,
    @smulDet_pi E _ k _ Φ _ (fun _ ↦ k) _ (fun φ ↦ (alg φ).toModule) _
      (fun φ ↦ @Algebra.to_smulCommClass E k _ _ (alg φ))
      (fun φ ↦ @Module.Free.of_divisionRing E k _ _ (alg φ).toModule) hfin' a]
  -- On the copy indexed by `φ` the determinant is the norm from `k` to `E` acting through `φ`,
  -- and `φ : E ≃ φ(E)` carries it to the norm from `k` to `φ(E)`.
  refine Finset.prod_congr rfl fun φ _ ↦ ?_
  let := alg φ
  let := (IntermediateField.inclusion (hk φ.val φ.property)).toRingHom.toAlgebra
  rw [smulDet_self, AlgEquiv.eq_symm_apply]
  -- Both algebra maps `E → k` send `c` to `φ c`.
  exact Algebra.norm_eq_of_ringEquiv φ.val.toRatAlgHom.equivFieldRange.toRingEquiv
    (RingHom.ext fun _ ↦ rfl) a

end TauCeti.CMType
