/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.OfSubmodule
public import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.TensorProduct.Ideal

/-!
# Stable submodules and quotients of relative Hopf modules

Let `A` be an `H`-comodule algebra and `N` a relative Hopf module over `A`. For commutative `H` and
`A`, `N` is an equivariant quasi-coherent module on `Spec A` for the action of `Spec H`. Let `P` be
an `A`-submodule of `N` that is stable under the coaction. Then `P` is a subcomodule over the base
ring, with the coaction `Submodule.toComoduleOfTower`, and the quotient `N ⧸ P` of `A`-modules has
the coaction `Submodule.quotientComodule`. This file shows that `P` and `N ⧸ P` are again relative
Hopf modules. For `P` this needs the inclusion of `P` to stay injective after the tensor product
with `H ⊗ H`, which holds if `H` is flat.

The main example is `P = I • ⊤` for a stable ideal `I` of `A`. Then `N ⧸ I • ⊤` is the restriction
of the equivariant module `N` to the stable closed subscheme `V(I)`. For `N = I` it is the conormal
module of `V(I)`.

## Main results

* `TauCeti.IsRelativeHopfModule.submodule`, `TauCeti.IsRelativeHopfModule.quotient`: a stable
  submodule and the quotient by it are relative Hopf modules.
* `TauCeti.IsRelativeHopfModule.coact_mem_range_rTensor_subtype_smul_top`: the submodule `I • ⊤` is
  stable if the ideal `I` is.
-/

public section

open scoped TensorProduct

namespace TauCeti.IsRelativeHopfModule

open Comodule (coact)

variable {R H A N : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [IsRelativeHopfModule R H A N]

/-- **A stable submodule of a relative Hopf module is a relative Hopf module**, if its inclusion
stays injective after the tensor product with `H ⊗ H`. -/
theorem submodule (P : Submodule A N) (hP : ∀ n ∈ P, coact (R := R) (C := H) n ∈
      LinearMap.range ((P.restrictScalars R).subtype.rTensor H))
    (hinj : Function.Injective ((P.subtype.restrictScalars R).rTensor (H ⊗[R] H))) :
    letI := P.toComoduleOfTower hP hinj
    IsRelativeHopfModule R H A P :=
  letI := P.toComoduleOfTower hP hinj
  .of_injective_rTensor P.subtype
    (Coalgebra.injective_rTensor_of_injective_rTensor_tensorProduct hinj)
    ((P.comoduleSubtypeOfTower hP hinj).coact_apply_of_toLinearMap_eq
      (P.comoduleSubtypeOfTower_toLinearMap hP hinj))

/-- **The quotient of a relative Hopf module by a stable submodule is a relative Hopf module.** -/
theorem quotient {R H A N : Type*} [CommRing R] [Semiring H] [Bialgebra R H]
    [Ring A] [Algebra R A] [ComoduleAlgebra R H A]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
    [IsRelativeHopfModule R H A N] (P : Submodule A N) (hP : ∀ n ∈ P, coact (R := R) (C := H) n ∈
      LinearMap.range ((P.restrictScalars R).subtype.rTensor H)) :
    letI := P.quotientComodule hP
    IsRelativeHopfModule R H A (N ⧸ P) :=
  letI := P.quotientComodule hP
  .of_surjective P.mkQ P.mkQ_surjective (Submodule.Quotient.coact_mk P hP)

/-- If the ideal `I` of `A` is stable under the coaction, then so is the submodule `I • ⊤` of a
relative Hopf module. -/
theorem coact_mem_range_rTensor_subtype_smul_top {I : Ideal A}
    (hI : ∀ a ∈ I, coact (R := R) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)) {n : N}
    (hn : n ∈ I • (⊤ : Submodule A N)) :
    coact (R := R) (C := H) n ∈
      LinearMap.range (((I • (⊤ : Submodule A N)).restrictScalars R).subtype.rTensor H) := by
  refine Submodule.smul_induction_on hn (fun a ha n _ ↦ ?_) fun x y hx hy ↦ by
    rw [map_add]; exact add_mem hx hy
  rw [coact_smul_eq_tensorSMul]
  obtain ⟨t, ht⟩ : coact (R := R) (C := H) a ∈
      LinearMap.range ((I.restrictScalars R).subtype.rTensor H) := by
    rw [← Ideal.mem_leftTensorIdeal_iff, Ideal.leftTensorIdeal_def]
    exact hI a ha
  rw [← ht]
  clear ht
  induction t with
  | add s t hs ht => rw [map_add, map_add, LinearMap.add_apply]; exact add_mem hs ht
  | tmul b h =>
    induction coact (R := R) (C := H) n with
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul m h' =>
      exact ⟨⟨b.val • m, Submodule.smul_mem_smul b.property trivial⟩ ⊗ₜ (h * h'), by simp⟩

end TauCeti.IsRelativeHopfModule
