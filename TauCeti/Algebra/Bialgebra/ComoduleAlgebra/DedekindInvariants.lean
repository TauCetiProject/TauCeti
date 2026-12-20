/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic

import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Invariants over a Dedekind domain and change of coefficients

Let `R` be a Dedekind domain, let `C` be a flat coalgebra over `R` with a distinguished element `1`,
and let `M` be a flat right `C`-comodule. The map `m ↦ coact m - m ⊗ 1` embeds the quotient of `M`
by its fixed vectors into `M ⊗ C`. So this quotient is torsion-free, and it is flat. It follows that
the fixed vectors stay a submodule of `M` after each change of coefficients, flat or not.

For a comodule algebra `A` over a bialgebra `H`, each coefficient algebra `S` has a canonical map
from `S ⊗ A^{co H}` to the invariants of `S ⊗ A`. It is an isomorphism for flat `S`. This file
proves that it is injective for all `S` if `R` is a Dedekind domain and `H` and `A` are flat. It
is not surjective in general: for the group of order two that acts on `ℤ[x]` by `x ↦ -x`, the
element `x` is invariant modulo `2`, and it is not the image of an invariant polynomial.

## Main definitions

* `TauCeti.ComoduleAlgebra.coinvariantsBaseChange`: the canonical map from `S ⊗ A^{co H}` to the
  invariants of `S ⊗ A`.

## Main results

* `TauCeti.Comodule.mem_fixedSubcomodule_of_smul_mem`: the fixed vectors are closed under division
  by a scalar that is regular on `M ⊗ C`.
* `TauCeti.Comodule.flat_quotient_fixedSubcomodule`: the quotient by the fixed vectors is flat.
* `TauCeti.Comodule.lTensor_subtype_fixedSubcomodule_injective`: the fixed vectors stay a submodule
  after a change of coefficients.
* `TauCeti.ComoduleAlgebra.flat_coinvariants`: the algebra of invariants is flat.
* `TauCeti.ComoduleAlgebra.coinvariantsBaseChange_injective`: the canonical map is injective.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1 and Theorem VIII.5.2](https://arxiv.org/abs/2102.13459)
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.10 and I.4.18
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace Comodule

variable {R C M : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C] [One C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

/-- If a scalar `r` is regular on `M ⊗ C` and `r • m` is a fixed vector, then `m` is a fixed
vector. -/
theorem mem_fixedSubcomodule_of_smul_mem {r : R} (hr : IsSMulRegular (M ⊗[R] C) r) {m : M}
    (hm : r • m ∈ fixedSubcomodule R C M) : m ∈ fixedSubcomodule R C M := by
  rw [mem_fixedSubcomodule] at hm ⊢
  exact hr (by simpa only [map_smul, TensorProduct.smul_tmul'] using hm)

private theorem ker_coact_sub_eq :
    LinearMap.ker (coact (R := R) (C := C) (M := M) - (TensorProduct.mk R M C).flip 1) =
      (fixedSubcomodule R C M).toSubmodule := by
  ext m
  simp [sub_eq_zero]

variable (R C M) [IsDedekindDomain R] [Module.Flat R M] [Module.Flat R C]

omit [Module.Flat R C] in
/-- The module of fixed vectors of a flat comodule over a Dedekind domain is flat. -/
theorem flat_fixedSubcomodule : Module.Flat R (fixedSubcomodule R C M).toSubmodule := by
  infer_instance

/-- The quotient of a flat comodule by its fixed vectors is flat, over a Dedekind domain. -/
theorem flat_quotient_fixedSubcomodule :
    Module.Flat R (M ⧸ (fixedSubcomodule R C M).toSubmodule) := by
  rw [← ker_coact_sub_eq]
  exact Module.Flat.of_linearEquiv (LinearMap.quotKerEquivRange _)

/-- **Fixed vectors and change of coefficients.** Over a Dedekind domain, the fixed vectors of a
flat comodule stay a submodule after the tensor product with an arbitrary module. -/
theorem lTensor_subtype_fixedSubcomodule_injective (N : Type*) [AddCommGroup N] [Module R N] :
    Function.Injective ((fixedSubcomodule R C M).toSubmodule.subtype.lTensor N) := by
  have := flat_quotient_fixedSubcomodule R C M
  exact LinearMap.lTensor_injective_of_exact_of_flat (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    _ (Submodule.injective_subtype _) (LinearMap.exact_subtype_mkQ _) N

end Comodule

namespace ComoduleAlgebra

variable (R H A : Type*) [CommRing R] [CommRing H] [Bialgebra R H] [CommRing A] [Algebra R A]
  [ComoduleAlgebra R H A] (S : Type*) [CommRing S] [Algebra R S]

/-- The canonical map from the scalar extension of the invariants to the invariants of the scalar
extension. For flat `S` it is the isomorphism `coinvariantsScalarExtensionEquiv`. -/
noncomputable def coinvariantsBaseChange :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    S ⊗[R] coinvariants R H A →ₐ[S] coinvariants S (S ⊗[R] H) (S ⊗[R] A) :=
  letI := scalarExtension (R := R) (H := H) (A := A) S
  (Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val).codRestrict _ fun z ↦ by
    induction z with
    | tmul s a =>
      have ha : Comodule.coact (R := R) (C := H) (a : A) = (a : A) ⊗ₜ[R] 1 :=
        (mem_coinvariants ..).mp a.property
      rw [mem_coinvariants, coact_scalarExtension]
      simp [ha, Algebra.TensorProduct.one_def]
    | add z w hz hw => rw [map_add]; exact add_mem hz hw

@[simp]
theorem coe_coinvariantsBaseChange (z : S ⊗[R] coinvariants R H A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (coinvariantsBaseChange R H A S z : S ⊗[R] A) =
      Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val z :=
  (rfl)

/-- For a flat coefficient algebra, the canonical map is the known isomorphism. -/
theorem coinvariantsBaseChange_eq_coinvariantsScalarExtensionEquiv [Module.Flat R S]
    (z : S ⊗[R] coinvariants R H A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    coinvariantsBaseChange R H A S z = coinvariantsScalarExtensionEquiv R H A S z := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  exact Subtype.ext (by rw [coe_coinvariantsBaseChange, coe_coinvariantsScalarExtensionEquiv])

variable [IsDedekindDomain R] [Module.Flat R A]

/-- The algebra of invariants of a flat comodule algebra over a Dedekind domain is flat. -/
theorem flat_coinvariants : Module.Flat R (coinvariants R H A) :=
  inferInstanceAs (Module.Flat R (Subalgebra.toSubmodule (coinvariants R H A)))

/-- **Invariants and change of coefficients.** Over a Dedekind domain, the canonical map from the
scalar extension of the invariants to the invariants of the scalar extension is injective for every
coefficient algebra. -/
theorem coinvariantsBaseChange_injective [Module.Flat R H] :
    Function.Injective (coinvariantsBaseChange R H A S) := by
  have key {p : Submodule R A} (hp : p = (Comodule.fixedSubcomodule R H A).toSubmodule) :
      Function.Injective (p.subtype.lTensor S) := by
    subst hp
    exact Comodule.lTensor_subtype_fixedSubcomodule_injective R H A S
  have h := key (p := Subalgebra.toSubmodule (coinvariants R H A)) (by ext a; simp)
  let := scalarExtension (R := R) (H := H) (A := A) S
  refine Function.Injective.of_comp (f := Subtype.val) ?_
  exact h

end ComoduleAlgebra

end TauCeti
