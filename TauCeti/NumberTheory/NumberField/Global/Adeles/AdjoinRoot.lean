/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AdjoinRoot
public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
public import TauCeti.RingTheory.Polynomial.Factors
import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.BaseChange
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
* `AdjoinRoot.aeval_finiteAdele_eq_iff`: `q(root) = r(root)` if and only if `P` divides `q - r`.
* `AdjoinRoot.finiteAdeleEquiv_aeval_finiteAdele`: a ring isomorphism `g : E[X]/(P) ≃ E[X]/(Q)`
  over an automorphism `σ` of `E` carries `q(root)` to the value at `g(root)` of `q` with `σ`
  applied to its coefficients; the case of adjoined roots of
  `TauCeti.GlobalNumberFields.finiteAdeleEquiv_aeval`.
* `AdjoinRoot.aeval_finiteAdele_map_finiteAdeleEquiv`: for `σ ∈ Aut(E/F)` and `Q` associated to
  `σ(P)`, the value of `σ(b)` at the root of `Q` is the transport of `b(root)` along the
  isomorphism `E[X]/(P) ≃ E[X]/(Q)` induced by `σ`.
* `AdjoinRoot.finiteAdeleNorm_aeval_finiteAdele`: the finite adele norm of `q(root)` is the norm of
  the class of `q` in `𝔸_f(E)[X]/(P)`.
* `AdjoinRoot.exists_forall_aeval_finiteAdele_eq`: the Chinese remainder theorem at adelic roots:
  values at the adelic roots of the prime factors of a polynomial come from one polynomial over
  `𝔸_f(E)`.

## Provenance

The evaluation statements also occur in grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/General/NumberTheory/CMFields.lean`:
`New.aeval_root_finAdele_surjective` and `New.aeval_root_finAdele_eq_zero_iff`.

`AdjoinRoot.finiteAdeleEquiv_aeval_finiteAdele`,
`AdjoinRoot.aeval_finiteAdele_map_finiteAdeleEquiv` and
`AdjoinRoot.exists_forall_aeval_finiteAdele_eq` are adapted from the step `θ_T` of
`New.exists_isSelfAdjoint_principalIdele_of_forall_minimalPeriod` and the step `T_conj` of
`New.IsStep.exists_isSelfAdjoint_principalIdele_of_dvd_pow` in
`src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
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

/-- Two polynomials over the finite adeles of `E` agree at the diagonal image of the root of `P`
exactly when the image of `P` divides their difference. -/
theorem aeval_finiteAdele_eq_iff {q r : 𝔸ᶠ[E][X]} :
    aeval (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P)) q =
        aeval (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P)) r ↔
      P.map (algebraMap E 𝔸ᶠ[E]) ∣ q - r := by
  rw [← sub_eq_zero, ← map_sub, aeval_finiteAdele_eq_zero_iff]

/-- **Transport of the adelic presentation.** Let `g : E[X]/(P) ≃+* E[X]/(Q)` be a ring
isomorphism over an automorphism `σ` of `E`. Transporting the finite adele `q(root P)` along `g`
gives the value at the image of `g (root P)` of `q` with `σ` applied to its coefficients. -/
theorem finiteAdeleEquiv_aeval_finiteAdele {Q : E[X]} [Fact (Irreducible Q)] {σ : E ≃+* E}
    {g : AdjoinRoot P ≃+* AdjoinRoot Q} (hg : ∀ x, g (of P x) = of Q (σ x)) (q : 𝔸ᶠ[E][X]) :
    TauCeti.GlobalNumberFields.finiteAdeleEquiv _ _ g
        (aeval (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P)) q) =
      aeval (algebraMap (AdjoinRoot Q) 𝔸ᶠ[AdjoinRoot Q] (g (root P)))
        (q.map (TauCeti.GlobalNumberFields.finiteAdeleEquiv E E σ : 𝔸ᶠ[E] →+* 𝔸ᶠ[E])) := by
  rw [TauCeti.GlobalNumberFields.finiteAdeleEquiv_aeval E (AdjoinRoot P) (L' := AdjoinRoot Q)
    (fun x ↦ by rw [algebraMap_eq, algebraMap_eq]; exact hg x),
    TauCeti.GlobalNumberFields.finiteAdeleEquiv_algebraMap]

/-- The finite adele norm of the value of `q` at the diagonal root is the norm of the class of
`q` in the quotient of the polynomial ring over the finite adeles of `E` by `P`. -/
theorem finiteAdeleNorm_aeval_finiteAdele (q : 𝔸ᶠ[E][X]) :
    TauCeti.GlobalNumberFields.finiteAdeleNorm E (AdjoinRoot P)
        (aeval (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P)) q) =
      Algebra.norm 𝔸ᶠ[E] (mk (P.map (algebraMap E 𝔸ᶠ[E])) q) := by
  rw [← finiteAdeleAlgEquiv_mk, TauCeti.GlobalNumberFields.finiteAdeleNorm_eq_algebraNorm,
    Algebra.norm_eq_of_algEquiv]

/-- Let `σ` be an automorphism of `E` over `F` and `Q` associated to `σ(P)`. At the diagonal root
of `Q`, the value of `σ(b)` is the transport of the value of `b` at the diagonal root of `P` along
the isomorphism `E[X]/(P) ≃ E[X]/(Q)` induced by `σ`. -/
theorem aeval_finiteAdele_map_finiteAdeleEquiv {F : Type*} [CommRing F] [Algebra F E]
    {σ : E ≃ₐ[F] E} {Q : E[X]} [Fact (Irreducible Q)] (h : Associated (P.map (σ : E →+* E)) Q)
    (b : 𝔸ᶠ[E][X]) :
    aeval (algebraMap (AdjoinRoot Q) 𝔸ᶠ[AdjoinRoot Q] (root Q))
        (b.map (TauCeti.GlobalNumberFields.finiteAdeleEquiv E E σ.toRingEquiv :
          𝔸ᶠ[E] →+* 𝔸ᶠ[E])) =
      TauCeti.GlobalNumberFields.finiteAdeleEquiv _ _ (mapAlgEquiv σ P Q h).toRingEquiv
        (aeval (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P)) b) := by
  have hroot : (mapAlgEquiv σ P Q h).toRingEquiv (root P) = root Q := by
    rw [AlgEquiv.coe_toRingEquiv, coe_mapAlgEquiv, map_root]
  rw [finiteAdeleEquiv_aeval_finiteAdele (σ := σ.toRingEquiv) (fun x ↦ by
      simp [coe_mapAlgEquiv]) b, hroot]

open UniqueFactorizationMonoid in
open scoped Classical in
/-- **Chinese remainder theorem at adelic roots.** Values at the diagonal roots of the prime
factors of `Q` are the values of one polynomial over the finite adeles of `E`. -/
theorem exists_forall_aeval_finiteAdele_eq {Q : E[X]}
    [∀ q : primeFactors Q, Fact (Irreducible q.val)]
    (a : ∀ q : primeFactors Q, 𝔸ᶠ[AdjoinRoot q.val]) :
    ∃ c : 𝔸ᶠ[E][X], ∀ q : primeFactors Q,
      aeval (algebraMap (AdjoinRoot q.val) 𝔸ᶠ[AdjoinRoot q.val] (root q.val)) c = a q := by
  choose b hb using fun q : primeFactors Q ↦ aeval_finiteAdele_surjective (a q)
  obtain ⟨c, hc⟩ := exists_forall_map_dvd_sub_primeFactors (algebraMap E 𝔸ᶠ[E]) Q b
  exact ⟨c, fun q ↦ (aeval_finiteAdele_eq_iff.2 (hc q)).trans (hb q)⟩

end AdjoinRoot
