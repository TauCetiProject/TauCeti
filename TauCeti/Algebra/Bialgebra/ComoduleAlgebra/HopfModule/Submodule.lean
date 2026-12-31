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

/-!
# Stable submodules and quotients of relative Hopf modules

Let `A` be an `H`-comodule algebra and `N` a relative Hopf module over `A`. For commutative `H` and
`A`, `N` is an equivariant quasi-coherent module on `Spec A` for the action of `Spec H`. Let `P` be
an `A`-submodule of `N` that is stable under the coaction. Then `P` is a subcomodule over the base
ring. This file gives the coactions on `P` and on the quotient `N ⧸ P` of `A`-modules, and shows
that `P` and `N ⧸ P` are again relative Hopf modules. For `P` this needs the inclusion of `P` to
stay injective after the tensor product with `H ⊗ H`, which holds if `H` is flat.

The main example is `P = I • ⊤` for a stable ideal `I` of `A`. Then `N ⧸ I • ⊤` is the restriction
of the equivariant module `N` to the stable closed subscheme `V(I)`. For `N = I` it is the conormal
module of `V(I)`.

## Main definitions

* `TauCeti.IsRelativeHopfModule.submoduleComodule`: the coaction on a stable submodule.
* `TauCeti.IsRelativeHopfModule.quotientComodule`: the coaction on the quotient by a stable
  submodule.
* `TauCeti.IsRelativeHopfModule.quotientMkQ`: the quotient map as a morphism of comodules.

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

section Comodule

variable {R H A N : Type*} [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  (P : Submodule A N)
  (hP : ∀ n ∈ P, coact (R := R) (C := H) n ∈
    LinearMap.range ((P.restrictScalars R).subtype.rTensor H))

/-- The coaction on a stable `A`-submodule `P` of a comodule `N` with an action of `A`, if the
inclusion of `P` stays injective after the tensor product with `H ⊗ H`. This holds if `H` is flat,
or if `P` is a direct summand. It is not an instance, since the stability `hP` is data to be given.
-/
@[implicit_reducible]
noncomputable def submoduleComodule
    (hinj : Function.Injective ((P.restrictScalars R).subtype.rTensor (H ⊗[R] H))) :
    Comodule R H P :=
  (P.restrictScalars R).toComodule hinj hP

/-- The inclusion of `P` into `N` commutes with the coactions. -/
theorem coact_subtype
    (hinj : Function.Injective ((P.restrictScalars R).subtype.rTensor (H ⊗[R] H))) (x : P) :
    letI := submoduleComodule P hP hinj
    coact (R := R) (C := H) (P.subtype x) = (P.subtype.restrictScalars R).rTensor H (coact x) := by
  have hinj' := Coalgebra.injective_rTensor_of_injective_rTensor_tensorProduct hinj
  -- By definition `submoduleComodule P hP hinj` is `Submodule.toComodule`.
  have h := LinearMap.congr_fun ((P.restrictScalars R).toComodule_coact hinj' hinj hP) x
  exact ((P.restrictScalars R).subtype_rTensor_inducedCoact hinj' hP x).symm.trans
    (congrArg _ h.symm)

/-- The coaction on the quotient of a comodule `N` with an action of `A` by a stable `A`-submodule
`P`. It is not an instance, since the stability `hP` is data to be given. -/
@[implicit_reducible]
noncomputable def quotientComodule : Comodule R H (N ⧸ P) :=
  inferInstanceAs <| Comodule R H
    (N ⧸ (Subcomodule.ofSubmodule (P.restrictScalars R) hP).toSubmodule)

/-- The quotient map `N → N ⧸ P` commutes with the coactions. -/
theorem coact_mkQ (n : N) :
    letI := quotientComodule P hP
    coact (R := R) (C := H) (P.mkQ n) = (P.mkQ.restrictScalars R).rTensor H (coact n) :=
  Subcomodule.quotientCoact_mk (Subcomodule.ofSubmodule (P.restrictScalars R) hP) n

/-- The quotient map `N → N ⧸ P`, as a morphism of comodules. -/
noncomputable def quotientMkQ :
    letI := quotientComodule P hP
    Comodule.Hom R H N (N ⧸ P) :=
  letI := quotientComodule P hP
  { toLinearMap := P.mkQ.restrictScalars R
    map_coact := LinearMap.ext fun n ↦ (coact_mkQ P hP n).symm }

/-- The linear map of `quotientMkQ` is the quotient map. -/
@[simp]
theorem quotientMkQ_toLinearMap :
    letI := quotientComodule P hP
    (quotientMkQ P hP).toLinearMap = P.mkQ.restrictScalars R :=
  (rfl)

/-- The values of `quotientMkQ` are those of the quotient map. -/
@[simp]
theorem quotientMkQ_apply (n : N) :
    letI := quotientComodule P hP
    quotientMkQ P hP n = P.mkQ n :=
  (rfl)

end Comodule

section HopfModule

variable {R H A N : Type*} [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [IsRelativeHopfModule R H A N]

/-- **A stable submodule of a relative Hopf module is a relative Hopf module**, if its inclusion
stays injective after the tensor product with `H ⊗ H`. -/
theorem submodule (P : Submodule A N) (hP : ∀ n ∈ P, coact (R := R) (C := H) n ∈
      LinearMap.range ((P.restrictScalars R).subtype.rTensor H))
    (hinj : Function.Injective ((P.restrictScalars R).subtype.rTensor (H ⊗[R] H))) :
    letI := submoduleComodule P hP hinj
    IsRelativeHopfModule R H A P :=
  letI := submoduleComodule P hP hinj
  .of_injective P.subtype (Coalgebra.injective_rTensor_of_injective_rTensor_tensorProduct hinj)
    (coact_subtype P hP hinj)

/-- **The quotient of a relative Hopf module by a stable submodule is a relative Hopf module.** -/
theorem quotient (P : Submodule A N) (hP : ∀ n ∈ P, coact (R := R) (C := H) n ∈
      LinearMap.range ((P.restrictScalars R).subtype.rTensor H)) :
    letI := quotientComodule P hP
    IsRelativeHopfModule R H A (N ⧸ P) :=
  letI := quotientComodule P hP
  .of_surjective P.mkQ P.mkQ_surjective (coact_mkQ P hP)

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
  obtain ⟨t, ht⟩ := (I.toSubcomodule hI).coact_mem (m := a) ha
  rw [← ht]
  clear ht
  induction t with
  | add s t hs ht => rw [map_add, map_add, LinearMap.add_apply]; exact add_mem hs ht
  | tmul b h =>
    induction coact (R := R) (C := H) n with
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul m h' =>
      exact ⟨⟨b.val • m, Submodule.smul_mem_smul b.property trivial⟩ ⊗ₜ (h * h'), by simp⟩

end HopfModule

end TauCeti.IsRelativeHopfModule
