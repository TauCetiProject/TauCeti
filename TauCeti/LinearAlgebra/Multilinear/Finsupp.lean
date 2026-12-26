/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.DFinsupp

/-!
# Multilinear combinations

A function `v` of tuples of indices extends uniquely to a multilinear map on finitely supported
functions, the *multilinear combination* `(ω i)_i ↦ ∑ a, (∏ i, ω i (a i)) • v a`. For one factor it
is `Finsupp.linearCombination`.

## Main declarations

* `Finsupp.multilinearCombination R v`: the multilinear combination, with the formula
  `Finsupp.multilinearCombination_apply` and its value
  `Finsupp.multilinearCombination_single` at functions supported at one index each.
* `Finsupp.multilinearMap_ext`: a multilinear map on finitely supported functions is determined by
  its values at the functions with value `1` at one index each.
* `Finsupp.multilinearCombination_mapDomain`, `Finsupp.multilinearCombination_comp_equiv`:
  compatibility with maps of the indices and with permutations of the factors.
-/

public section

noncomputable section

namespace Finsupp

variable {ι : Type*} [Fintype ι] {κ κ' : ι → Type*} {N : Type*} (R : Type*) [CommSemiring R]
  [AddCommMonoid N] [Module R N]

open scoped Classical in
/-- The multilinear extension of a function `v` of tuples of indices to finitely supported
functions: `(ω i)_i ↦ ∑ a, (∏ i, ω i (a i)) • v a`. -/
def multilinearCombination (v : (∀ i, κ i) → N) : (Π i, κ i →₀ R) →ₘₗ[R] N :=
  (MultilinearMap.fromDFinsuppEquiv κ (RingHom.id R) fun a ↦
    MultilinearMap.mkPiRing R ι (v a)).compLinearMap fun _ ↦ (finsuppLequivDFinsupp R).toLinearMap

/-- The value of a multilinear combination at functions supported at one index each. -/
@[simp]
theorem multilinearCombination_single (v : (∀ i, κ i) → N) (a : ∀ i, κ i) (t : ι → R) :
    multilinearCombination R v (fun i ↦ single (a i) (t i)) = (∏ i, t i) • v a := by
  classical
  simp [multilinearCombination]

/-- A multilinear combination as a sum over the product of the supports. -/
theorem multilinearCombination_apply [DecidableEq ι] (v : (∀ i, κ i) → N) (ω : ∀ i, κ i →₀ R) :
    multilinearCombination R v ω =
      ∑ a ∈ Fintype.piFinset fun i ↦ (ω i).support, (∏ i, ω i (a i)) • v a := by
  classical
  simp only [multilinearCombination, MultilinearMap.compLinearMap_apply,
    MultilinearMap.fromDFinsuppEquiv_apply]
  refine Finset.sum_congr ?_ fun a _ ↦ by simp
  ext a
  simp

omit [Fintype ι] in
variable {R} in
/-- Two multilinear maps on finitely supported functions agree if they agree at the functions with
value `1` at one index each. -/
theorem multilinearMap_ext [Finite ι] {f g : (Π i, κ i →₀ R) →ₘₗ[R] N}
    (h : ∀ a : ∀ i, κ i, f (fun i ↦ single (a i) 1) = g fun i ↦ single (a i) 1) : f = g :=
  Module.Basis.ext_multilinear (fun _ ↦ Finsupp.basisSingleOne) fun a ↦ by simpa using h a

/-- Pushing the arguments of a multilinear combination forward along maps `e i` of the indices
composes the family of values with these maps. -/
theorem multilinearCombination_mapDomain (e : ∀ i, κ i → κ' i) (v : (∀ i, κ' i) → N)
    (ω : ∀ i, κ i →₀ R) :
    multilinearCombination R v (fun i ↦ (ω i).mapDomain (e i)) =
      multilinearCombination R (fun a ↦ v fun i ↦ e i (a i)) ω := by
  have h : (multilinearCombination R v).compLinearMap (fun i ↦ lmapDomain R R (e i)) =
      multilinearCombination R (fun a ↦ v fun i ↦ e i (a i)) :=
    multilinearMap_ext fun a ↦ by simp
  simpa using congrArg (fun f ↦ f ω) h

/-- Permuting the arguments of a multilinear combination permutes the tuples of indices. -/
theorem multilinearCombination_comp_equiv {ι' κ : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (v : (ι' → κ) → N) (ω : ι → κ →₀ R) :
    multilinearCombination R v (fun i ↦ ω (e i)) =
      multilinearCombination R (fun a : ι → κ ↦ v (a ∘ e)) ω := by
  have h : (multilinearCombination R v).domDomCongr e =
      multilinearCombination R (fun a : ι → κ ↦ v (a ∘ e)) :=
    multilinearMap_ext fun a ↦ by
      rw [MultilinearMap.domDomCongr_apply, multilinearCombination_single,
        multilinearCombination_single]
      simp [Function.comp_def]
  exact congrArg (fun f ↦ f ω) h

end Finsupp
