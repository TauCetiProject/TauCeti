/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AdjoinRoot
public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Finite adeles of a field obtained by adjoining a root

Let `P` be an irreducible polynomial over a number field `E`. The finite adeles of `E[X]/(P)` are
`𝔸_f(E)[X]/(P)`, the adjoined root going to the diagonal image of the root of `P`. Hence every
finite adele of `E[X]/(P)` is `q(root)` for a polynomial `q` over `𝔸_f(E)`, and `q(root) = 0` if
and only if `P` divides `q`.

## Main definitions

* `AdjoinRoot.finiteAdeleAlgEquiv`: the `𝔸_f(E)`-algebra isomorphism
  `𝔸_f(E)[X]/(P) ≃ 𝔸_f(E[X]/(P))`, the composite of `AdjoinRoot.algebraTensorAlgEquiv` and
  `TauCeti.GlobalNumberFields.finiteAdeleBaseChangeAlgEquiv`.

## Main results

* `AdjoinRoot.finiteAdeleAlgEquiv_root`, `AdjoinRoot.finiteAdeleAlgEquiv_mk`: the isomorphism
  sends the root to its diagonal image and the class of `q` to `q(root)`.
* `AdjoinRoot.aeval_finiteAdele_map`: at the diagonal root, a polynomial over `E` takes the
  diagonal image of its value in `E[X]/(P)`.
* `AdjoinRoot.aeval_finiteAdele_surjective`: every finite adele of `E[X]/(P)` is `q(root)`.
* `AdjoinRoot.aeval_finiteAdele_eq_zero_iff`: `q(root) = 0` if and only if `P` divides `q`.

## Provenance

The evaluation statements also occur in grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/General/NumberTheory/CMFields.lean`:
`New.aeval_root_finAdele_surjective` and `New.aeval_root_finAdele_eq_zero_iff`.
-/

public section

open Polynomial NumberField IsDedekindDomain
open scoped NumberField.AdeleRing FiniteAdeleExtension

namespace AdjoinRoot

variable {E : Type*} [Field E] [NumberField E] {P : E[X]} [Fact (Irreducible P)]

/-- At the diagonal image of the root, a polynomial over `E` takes in the finite adeles of
`E[X]/(P)` the diagonal image of its value in `E[X]/(P)`. -/
@[simp]
theorem aeval_finiteAdele_map (q : E[X]) :
    aeval (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P))
        (q.map (algebraMap E 𝔸ᶠ[E])) =
      algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (mk P q) := by
  have h : (algebraMap 𝔸ᶠ[E] 𝔸ᶠ[AdjoinRoot P]).comp (algebraMap E 𝔸ᶠ[E]) =
      (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P]).comp (of P) :=
    RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_finiteAdeleExtensionAlgebra,
        finiteAdeleExtension_algebraMap, algebraMap_eq]
  simpa only [aeval_eq] using (Polynomial.map_aeval_eq_aeval_map h q (root P)).symm

/-- The finite adeles of `E[X]/(P)` are the quotient of the polynomial ring over the
finite adeles of `E` by the image of `P`. -/
noncomputable def finiteAdeleAlgEquiv :
    AdjoinRoot (P.map (algebraMap E 𝔸ᶠ[E])) ≃ₐ[𝔸ᶠ[E]] 𝔸ᶠ[AdjoinRoot P] :=
  (algebraTensorAlgEquiv 𝔸ᶠ[E] P).symm.trans
    (TauCeti.GlobalNumberFields.finiteAdeleBaseChangeAlgEquiv E (AdjoinRoot P))

/-- The quotient presentation sends the adjoined root to its diagonal image. -/
@[simp]
theorem finiteAdeleAlgEquiv_root :
    finiteAdeleAlgEquiv (P := P) (root (P.map (algebraMap E 𝔸ᶠ[E]))) =
      algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P) := by
  simp [finiteAdeleAlgEquiv]

/-- The adelic presentation sends the class of a polynomial to its value at the diagonal root. -/
@[simp]
theorem finiteAdeleAlgEquiv_mk (q : 𝔸ᶠ[E][X]) :
    finiteAdeleAlgEquiv (P := P) (mk (P.map (algebraMap E 𝔸ᶠ[E])) q) =
      aeval (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P)) q := by
  rw [← aeval_eq, ← aeval_algHom_apply, finiteAdeleAlgEquiv_root]

/-- Every finite adele of `E[X]/(P)` is the value at the diagonal image of the root of a
polynomial over the finite adeles of `E`. -/
theorem aeval_finiteAdele_surjective :
    Function.Surjective
      (aeval (R := 𝔸ᶠ[E]) (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P))) := by
  intro x
  obtain ⟨q, hq⟩ := mk_surjective ((finiteAdeleAlgEquiv (P := P)).symm x)
  exact ⟨q, by rw [← finiteAdeleAlgEquiv_mk, hq, AlgEquiv.apply_symm_apply]⟩

/-- A polynomial over the finite adeles of `E` vanishes at the diagonal image of the root of `P` in
the finite adeles of `E[X]/(P)` exactly when the image of `P` divides it. -/
@[simp]
theorem aeval_finiteAdele_eq_zero_iff (q : 𝔸ᶠ[E][X]) :
    aeval (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P)) q = 0 ↔
      P.map (algebraMap E 𝔸ᶠ[E]) ∣ q := by
  rw [← finiteAdeleAlgEquiv_mk, map_eq_zero_iff _ (AlgEquiv.injective _), mk_eq_zero]

end AdjoinRoot
