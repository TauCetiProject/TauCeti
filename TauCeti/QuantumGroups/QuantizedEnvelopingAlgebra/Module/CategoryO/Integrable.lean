/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CategoryO
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.FiniteWeights

/-!
# Integrable modules in the category `O` of the quantized enveloping algebra

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q`. If `M` is integrable and its weights
lie in finitely many cones `λ - Q⁺`, then `M` lies in Kashiwara's category `O_int`, because every
vector is killed by all long enough words in the `Eᵢ`
(`IsTypeOneWeightModule.exists_forall_list_prod_e_smul_eq_zero`). In particular the integrable
modules in the category `O(U)` lie in `O_int`. They are the modules in `O_int` which have
finite-dimensional weight spaces and weights in finitely many cones.

The proofs work for every `q`, but the category `O(U)` is meant for generic `q`: if `q` has finite
order and `X ≠ 0`, it contains only the zero module.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.inOint_of_forall_sub_mem_closure`: integrable
  modules with weights in finitely many cones lie in `O_int`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsCategoryO.inOint`: integrable modules in `O(U)` lie in
  `O_int`.
* `TauCeti.QuantizedEnvelopingAlgebra.isCategoryO_and_isIntegrable_iff`: the integrable modules in
  `O(U)` are the modules in `O_int` with finite-dimensional weight spaces and weights in finitely
  many cones.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- An integrable module with weights in finitely many cones `λ - Q⁺` lies in `O_int`. Its weight
spaces may be infinite-dimensional. -/
theorem IsIntegrable.inOint_of_forall_sub_mem_closure (h : IsIntegrable D q M) {S : Set X}
    (hS : S.Finite) (hcone : ∀ mu, weightSpace D q M mu ≠ ⊥ →
      ∃ lam ∈ S, lam - mu ∈ AddSubmonoid.closure (Set.range D.root)) : InOint D q M :=
  .mk h fun m => (h.isTypeOneWeightModule.exists_forall_list_prod_e_smul_eq_zero hS hcone m).imp
    fun _ hl w hw => hl w hw.ge

/-- **Integrable modules in `O(U)` lie in `O_int`.** -/
theorem IsCategoryO.inOint (hM : IsCategoryO D q M) (h : IsIntegrable D q M) : InOint D q M :=
  let ⟨_, hS, hcone⟩ := hM.exists_finite_forall_sub_mem_closure
  h.inOint_of_forall_sub_mem_closure hS hcone

/-- **Comparison of `O(U)` with `O_int`**: a module is integrable and lies in `O(U)` if and only if
it lies in `O_int`, its weight spaces are finite-dimensional and its weights lie in finitely many
cones `λ - Q⁺`. -/
theorem isCategoryO_and_isIntegrable_iff : IsCategoryO D q M ∧ IsIntegrable D q M ↔
    InOint D q M ∧ (∀ lam, FiniteDimensional K (weightSpace D q M lam)) ∧
      ∃ S : Set X, S.Finite ∧ ∀ mu, weightSpace D q M mu ≠ ⊥ →
        ∃ lam ∈ S, lam - mu ∈ AddSubmonoid.closure (Set.range D.root) :=
  ⟨fun ⟨hM, h⟩ => ⟨hM.inOint h, hM.finiteDimensional_weightSpace,
    hM.exists_finite_forall_sub_mem_closure⟩, fun ⟨hM, hfin, hcone⟩ =>
    ⟨⟨hM.isIntegrable.isTypeOneWeightModule, hfin, hcone⟩, hM.isIntegrable⟩⟩

end TauCeti.QuantizedEnvelopingAlgebra
