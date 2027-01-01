/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TensorProduct

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CategoryO.HighestWeight
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CategoryO.Multiplicity
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CategoryO.TensorProduct
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CompleteReducibility
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.HighestWeight.CharacterFormula
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Multiplicity.ParameterIndependence

/-!
# Tensor product multiplicities do not depend on the generic parameter

Consider a Cartan datum of any symmetrizable type, with any set of simple roots, and two generic
parameters `q ∈ K` and `q' ∈ K'`, where `K` and `K'` can be different fields. The module
`V(λ) ⊗ V(μ)` is semisimple, and it has the same character for `q` and `q'`. So it is a direct sum
of modules `V(ν)`, `ν` dominant, for the same family of weights `ν`, and in any two decompositions
into modules `V(ν)` with all `ν` dominant, one for `q` and one for `q'`, each `V(ν)` occurs equally
often. Also `dim Hom_U(V(ν), V(λ) ⊗ V(μ))` is the same for `q` and `q'`. This uses the comparison of
modules with the same character in `Module/Multiplicity/ParameterIndependence.lean`.

The number of different `ν` can be infinite, but every multiplicity is finite
(`finite_fiber_of_linearEquiv_directSum`, `finiteDimensional_linearMap_irreducibleIntegrable`).

## Main results

All names are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

* `isSemisimpleModule_tensor_irreducibleIntegrable`: `V(λ) ⊗ V(μ)` is semisimple.
* `finrank_weightSpace_tensor_irreducibleIntegrable_eq_finrank`: `V(λ) ⊗ V(μ)` has the same
  character for `q` and `q'`.
* `exists_tensor_irreducibleIntegrable_linearEquiv_directSum`: `V(λ) ⊗ V(μ) ≃ ⨁ₖ V(νₖ)` for `q` and
  `q'`, with one family of dominant weights `νₖ`.
* `natCard_fiber_eq_of_tensor_irreducibleIntegrable_linearEquiv_directSum`: **the multiplicity of
  `V(ν)` in `V(λ) ⊗ V(μ)` is the same for `q` and `q'`**, for any two decompositions into
  modules with dominant weights.
* `finrank_linearMap_tensor_irreducibleIntegrable_eq_finrank`: `dim Hom_U(V(ν), V(λ) ⊗ V(μ))` is the
  same for `q` and `q'`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §1.3.
* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§10.4 and 10.7.
-/

public section

open Module DirectSum TauCeti.BialgebraModule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K K' : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [Field K']
  [DecidableEq ι] {D : CartanDatum ι X Y} {q : K} {q' : K'}

/-- **`V(λ) ⊗ V(μ)` is semisimple** for generic `q`. The set of simple roots can be infinite, in
contrast to `InOint.isSemisimpleModule`, because `V(λ) ⊗ V(μ)` lies in the category `O(U)`. -/
theorem isSemisimpleModule_tensor_irreducibleIntegrable (hq : IsGenericQuantumParameter q)
    (lam mu : X) : IsSemisimpleModule (QuantizedEnvelopingAlgebra D q)
      (Tensor K (QuantizedEnvelopingAlgebra D q) (IrreducibleIntegrable D q lam)
        (IrreducibleIntegrable D q mu)) :=
  ((inOint_irreducibleIntegrable hq).tensor
    (inOint_irreducibleIntegrable hq)).isIntegrable.isSemisimpleModule_of_isPositiveLocallyFinite hq
      ((IrreducibleIntegrable.isCategoryO D hq lam).tensor
        (IrreducibleIntegrable.isCategoryO D hq mu)).isPositiveLocallyFinite

/-- **The character of `V(λ) ⊗ V(μ)` is the same for any two generic parameters** `q ∈ K` and
`q' ∈ K'`. -/
theorem finrank_weightSpace_tensor_irreducibleIntegrable_eq_finrank
    (hq : IsGenericQuantumParameter q) (hq' : IsGenericQuantumParameter q') (lam mu nu : X) :
    finrank K (weightSpace D q (Tensor K (QuantizedEnvelopingAlgebra D q)
        (IrreducibleIntegrable D q lam) (IrreducibleIntegrable D q mu)) nu) =
      finrank K' (weightSpace D q' (Tensor K' (QuantizedEnvelopingAlgebra D q')
        (IrreducibleIntegrable D q' lam) (IrreducibleIntegrable D q' mu)) nu) := by
  have h (x : X) := IrreducibleIntegrable.isCategoryO D hq x
  have h' (x : X) := IrreducibleIntegrable.isCategoryO D hq' x
  have (x : X) := (h x).finiteDimensional_weightSpace
  have (x : X) := (h' x).finiteDimensional_weightSpace
  rw [(h lam).isTypeOneWeightModule.finrank_weightSpace_tensor hq (h mu).isTypeOneWeightModule,
    (h' lam).isTypeOneWeightModule.finrank_weightSpace_tensor hq' (h' mu).isTypeOneWeightModule]
  exact finsum_congr fun a => congrArg₂ (· * ·)
    (finrank_weightSpace_irreducibleIntegrable_eq_finrank hq hq' _ _)
    (finrank_weightSpace_irreducibleIntegrable_eq_finrank hq hq' _ _)

/-- **`V(λ) ⊗ V(μ)` has the same decomposition for any two generic parameters**: for
generic `q ∈ K` and `q' ∈ K'` there is one family of dominant weights `νₖ` such that
`V(λ) ⊗ V(μ) ≃ ⨁ₖ V(νₖ)` for both parameters. The family is chosen for the pair `(q, q')`. -/
theorem exists_tensor_irreducibleIntegrable_linearEquiv_directSum
    (hq : IsGenericQuantumParameter q) (hq' : IsGenericQuantumParameter q') (lam mu : X) :
    ∃ (s : Set (Tensor K (QuantizedEnvelopingAlgebra D q) (IrreducibleIntegrable D q lam)
        (IrreducibleIntegrable D q mu))) (wt : s → X), (∀ k, D.IsDominant (wt k)) ∧
      Nonempty (Tensor K (QuantizedEnvelopingAlgebra D q) (IrreducibleIntegrable D q lam)
        (IrreducibleIntegrable D q mu) ≃ₗ[QuantizedEnvelopingAlgebra D q]
          ⨁ k, IrreducibleIntegrable D q (wt k)) ∧
      Nonempty (Tensor K' (QuantizedEnvelopingAlgebra D q') (IrreducibleIntegrable D q' lam)
        (IrreducibleIntegrable D q' mu) ≃ₗ[QuantizedEnvelopingAlgebra D q']
          ⨁ k, IrreducibleIntegrable D q' (wt k)) := by
  have := ((IrreducibleIntegrable.isCategoryO D hq lam).tensor
    (IrreducibleIntegrable.isCategoryO D hq mu)).finiteDimensional_weightSpace
  have := ((IrreducibleIntegrable.isCategoryO D hq' lam).tensor
    (IrreducibleIntegrable.isCategoryO D hq' mu)).finiteDimensional_weightSpace
  have := isSemisimpleModule_tensor_irreducibleIntegrable (D := D) hq lam mu
  have := isSemisimpleModule_tensor_irreducibleIntegrable (D := D) hq' lam mu
  obtain ⟨s, wt, hwt, ⟨g⟩⟩ := ((inOint_irreducibleIntegrable (D := D) (lam := lam) hq).tensor
    (inOint_irreducibleIntegrable (lam := mu)
      hq)).exists_linearEquiv_directSum_of_isSemisimpleModule hq
  exact ⟨s, wt, hwt, ⟨g⟩, nonempty_linearEquiv_directSum_of_forall_finrank_weightSpace_eq hq hq' g
    ((inOint_irreducibleIntegrable hq').tensor (inOint_irreducibleIntegrable hq'))
    (finrank_weightSpace_tensor_irreducibleIntegrable_eq_finrank hq hq' lam mu)⟩

/-- **The multiplicities in `V(λ) ⊗ V(μ)` are the same for any two generic parameters**: if
`V(λ) ⊗ V(μ) ≃ ⨁ₖ V(νₖ)` for `q ∈ K` and `V(λ) ⊗ V(μ) ≃ ⨁ₖ V(ν'ₖ)` for `q' ∈ K'`, with all `νₖ`
and `ν'ₖ` dominant, then every `V(ν)` occurs equally often in both sums. -/
theorem natCard_fiber_eq_of_tensor_irreducibleIntegrable_linearEquiv_directSum
    (hq : IsGenericQuantumParameter q) (hq' : IsGenericQuantumParameter q') {lam mu : X}
    {κ κ' : Type*} {wt : κ → X} {wt' : κ' → X}
    (hwt : ∀ k, D.IsDominant (wt k)) (hwt' : ∀ k, D.IsDominant (wt' k))
    (g : Tensor K (QuantizedEnvelopingAlgebra D q) (IrreducibleIntegrable D q lam)
      (IrreducibleIntegrable D q mu) ≃ₗ[QuantizedEnvelopingAlgebra D q]
        ⨁ k, IrreducibleIntegrable D q (wt k))
    (g' : Tensor K' (QuantizedEnvelopingAlgebra D q') (IrreducibleIntegrable D q' lam)
      (IrreducibleIntegrable D q' mu) ≃ₗ[QuantizedEnvelopingAlgebra D q']
        ⨁ k, IrreducibleIntegrable D q' (wt' k)) (nu : X) :
    Nat.card {k // wt k = nu} = Nat.card {k // wt' k = nu} := by
  have := ((IrreducibleIntegrable.isCategoryO D hq lam).tensor
    (IrreducibleIntegrable.isCategoryO D hq mu)).finiteDimensional_weightSpace
  have := ((IrreducibleIntegrable.isCategoryO D hq' lam).tensor
    (IrreducibleIntegrable.isCategoryO D hq' mu)).finiteDimensional_weightSpace
  exact natCard_fiber_eq_natCard_fiber_of_forall_finrank_weightSpace_eq hq hq' hwt hwt' g g'
    (finrank_weightSpace_tensor_irreducibleIntegrable_eq_finrank hq hq' lam mu) nu

/-- **`dim Hom_U(V(ν), V(λ) ⊗ V(μ))` is the same for any two generic parameters** `q ∈ K` and
`q' ∈ K'`. For `ν` dominant it is the multiplicity of `V(ν)` in `V(λ) ⊗ V(μ)`, by
`finrank_linearMap_irreducibleIntegrable_eq_natCard_fiber`. The weights are arbitrary. -/
theorem finrank_linearMap_tensor_irreducibleIntegrable_eq_finrank
    (hq : IsGenericQuantumParameter q) (hq' : IsGenericQuantumParameter q') (lam mu nu : X) :
    finrank K (IrreducibleIntegrable D q nu →ₗ[QuantizedEnvelopingAlgebra D q]
        Tensor K (QuantizedEnvelopingAlgebra D q) (IrreducibleIntegrable D q lam)
          (IrreducibleIntegrable D q mu)) =
      finrank K' (IrreducibleIntegrable D q' nu →ₗ[QuantizedEnvelopingAlgebra D q']
        Tensor K' (QuantizedEnvelopingAlgebra D q') (IrreducibleIntegrable D q' lam)
          (IrreducibleIntegrable D q' mu)) := by
  have := ((IrreducibleIntegrable.isCategoryO D hq lam).tensor
    (IrreducibleIntegrable.isCategoryO D hq mu)).finiteDimensional_weightSpace
  have := ((IrreducibleIntegrable.isCategoryO D hq' lam).tensor
    (IrreducibleIntegrable.isCategoryO D hq' mu)).finiteDimensional_weightSpace
  have := isSemisimpleModule_tensor_irreducibleIntegrable (D := D) hq lam mu
  have := isSemisimpleModule_tensor_irreducibleIntegrable (D := D) hq' lam mu
  exact (forall_finrank_weightSpace_eq_iff_forall_finrank_linearMap_eq hq hq'
    ((inOint_irreducibleIntegrable hq).tensor (inOint_irreducibleIntegrable hq))
    ((inOint_irreducibleIntegrable hq').tensor (inOint_irreducibleIntegrable hq'))).mp
      (finrank_weightSpace_tensor_irreducibleIntegrable_eq_finrank hq hq' lam mu) nu

end TauCeti.QuantizedEnvelopingAlgebra
