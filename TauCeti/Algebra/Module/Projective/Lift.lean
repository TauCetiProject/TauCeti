/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.LinearAlgebra.End.Idempotent
import TauCeti.LinearAlgebra.Projection.LeftInverse
import TauCeti.LinearAlgebra.TensorProduct.Hom
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Idempotent
import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Jacobson.TNilpotent
import TauCeti.RingTheory.QuotSMulTop

/-!
# Lifting projective modules from a reduction

Let `R` be a commutative Noetherian ring, complete with respect to a principal ideal `(r)`, and
`A` an `R`-algebra, possibly noncommutative, such as the group algebra `ℤ_p[G]` of a finite group
over `R = ℤ_p` with `r = p`. Let `N` be a projective `A`-module which is finitely generated over
`R`, for instance a finitely generated free `A`-module when `A` is finite over `R`. This file
proves that every direct summand of the reduction `N ⧸ r • N` is the reduction of a direct summand
of `N`. When `A` is finite over `R`, a finitely generated projective module over `A ⧸ r A` is a
direct summand of the reduction of a finitely generated free `A`-module, and is therefore the
reduction of a finitely generated projective `A`-module.

The summand of `N ⧸ r • N` is cut out by an idempotent endomorphism, which lifts to an idempotent
endomorphism of `N`. Reduction of endomorphisms is onto because `N` is projective
(`Ideal.endMapQ_surjective`), and its kernel is `r • End_A(N)`
(`Ideal.endMapQ_span_algebraMap_eq_zero_iff`). The results only assume that the ring
`End_A(N)` is `(r)`-adically complete, which holds in the setting above because `End_A(N)` is
then finite over `R`; `IsAdicComplete.exists_isIdempotentElem_eq` then lifts the
idempotent. Over a semiprimary ring the same lifting needs no completeness, the kernel being nil;
that case is used in `TauCeti/Algebra/Module/ProjectiveCover/Existence.lean`.

When `r` lies in the Jacobson radical of `A`, the lift is unique up to isomorphism by
`Ideal.nonempty_linearEquiv_of_quotient_smul_top`.

Over a commutative ring complete for any ideal `I`, finite projective modules over `R ⧸ I`
lift to finite projective `R`-modules without a Noetherian hypothesis. The proof uses a finite
free presentation and lifts its splitting idempotent; its endomorphism ring is complete because
it is finite free over `R`, by `IsAdicComplete.of_finite_projective`.

When `I = (r)` is principal, such a lift recognizes finite projective modules by their reduction:
an `(r)`-adically separated module `M` without `r`-torsion is finite projective as soon as `M ⧸ r M`
is, because the lift of `M ⧸ r M` maps isomorphically onto `M`.

## Main results

* `TauCeti.exists_isIdempotentElem_endMapQ_eq`: idempotent endomorphisms of `N ⧸ r • N` lift to
  idempotent endomorphisms of `N`.
* `TauCeti.exists_projective_quotient_smul_top_linearEquiv`: every direct summand of
  `N ⧸ r • N` is the reduction of a projective direct summand of `N`.
* `Ideal.exists_isIdempotentElem_endMapQ_eq_of_finite_projective`: idempotents lift on
  reductions of finite projective modules over an adically complete commutative ring.
* `Ideal.exists_projective_lift_of_finite_projective`: direct summands lift on reductions
  of finite projective modules over an adically complete commutative ring.
* `TauCeti.exists_finite_projective_lift`: finite projective modules over `R ⧸ I` lift over an
  `I`-adically complete commutative ring.
* `Module.finite_and_projective_of_quotient_smul_top`: over an `(r)`-adically complete ring, a
  separated module without `r`-torsion is finite projective when its reduction is.
* `LinearMap.bijective_of_baseChange_bijective`: a map to a flat module is bijective if its
  base change along a surjective ring map with nilpotent kernel is bijective.
* `LinearMap.injective_of_surjective_of_ker_le_smul`: a surjection from a finite module onto a
  projective module is injective if its kernel lies in `I M`, for `I` in the Jacobson radical.
* `RingHom.exists_finite_projective_semilinear_lift`: finite projective modules lift along a
  surjection with kernel `I` out of an `I`-adically complete ring.

## References

* C. W. Curtis, I. Reiner, *Methods of Representation Theory, Vol. I*, §6.
* T. Y. Lam, *A First Course in Noncommutative Rings*, §21 and §24.
* [Stacks Project, Lemma 15.13.1](https://stacks.math.columbia.edu/tag/0D4A).
* The last two results are adapted from the W2 drafts in `dadaurs/TauCeti`, file
  `RingTheory/AdicCompletion/SpanSingleton.lean` of `drafts/W2/final/TauCeti`
  at commit `1818de12c886526fc8e7164b51a314b9d85dab2b`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R : Type*} [CommRing R] (r : R) {A : Type*} [Ring A] [Algebra R A]
  {N : Type*} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [Module.Projective A N] [IsAdicComplete (Ideal.span {r}) (Module.End A N)]

/-- **Idempotents lift from the reduction modulo `r`.** For a projective `A`-module `N` whose
endomorphism ring is `(r)`-adically complete, every idempotent endomorphism of `N ⧸ r • N` is the
reduction of an idempotent endomorphism of `N`.

The completeness hypothesis holds when `R` is Noetherian and `(r)`-adically complete and `N` is
finitely generated over `R`, by `TauCeti.isNoetherian_linearMap_of_finite` and
`IsAdicComplete.of_finite`. -/
theorem exists_isIdempotentElem_endMapQ_eq
    {e : Module.End A (N ⧸ Ideal.span {algebraMap R A r} • (⊤ : Submodule A N))}
    (he : IsIdempotentElem e) :
    ∃ f : Module.End A N, IsIdempotentElem f ∧
      Ideal.endMapQ (Ideal.span {algebraMap R A r}) N f = e := by
  refine IsAdicComplete.exists_isIdempotentElem_eq (Ideal.span {r}) _ (fun f ↦ ?_)
    (Ideal.endMapQ_surjective _ N e) he
  rw [Ideal.endMapQ_span_algebraMap_eq_zero_iff, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

/-- The range of a lifted idempotent reduces to the original split summand, compatibly with the
inclusions. This is `LinearMap.IsIdempotentElem.quotSMulTopEquiv`, with the range of `i ∘ q`
identified with `Y`; the ambient module need not be projective. -/
private theorem exists_quotient_range_linearEquiv {B N : Type*} [Ring B] [AddCommGroup N]
    [Module B N] (J : Ideal B) {Y : Type*} [AddCommGroup Y] [Module B Y]
    {e : Module.End B N} (he : IsIdempotentElem e)
    (i : Y →ₗ[B] N ⧸ J • (⊤ : Submodule B N))
    (q : (N ⧸ J • (⊤ : Submodule B N)) →ₗ[B] Y)
    (hqi : q ∘ₗ i = LinearMap.id) (hee : Ideal.endMapQ J N e = i ∘ₗ q) :
    ∃ g : (LinearMap.range e ⧸ J • (⊤ : Submodule B (LinearMap.range e))) ≃ₗ[B] Y,
      ∀ x : LinearMap.range e, i (g (Submodule.Quotient.mk x)) = Submodule.Quotient.mk (x : N) := by
  have hi : Function.Injective i := LinearMap.injective_of_comp_eq_id _ _ hqi
  have h : (i ∘ₗ q) ∘ₗ (J • (⊤ : Submodule B N)).mkQ = (J • (⊤ : Submodule B N)).mkQ ∘ₗ e :=
    LinearMap.ext fun x ↦ by rw [← hee]; exact Ideal.endMapQ_mk ..
  let c := (LinearEquiv.ofInjective i hi).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_comp_of_comp_eq_id hqi).symm)
  have hc (y : Y) : (c y : N ⧸ J • (⊤ : Submodule B N)) = i y := by simp [c]
  refine ⟨(LinearMap.IsIdempotentElem.quotSMulTopEquiv he h).trans c.symm, fun x ↦ ?_⟩
  rw [← LinearMap.IsIdempotentElem.coe_quotSMulTopEquiv_mk he h x, LinearEquiv.trans_apply,
    ← hc, c.apply_symm_apply]

/-- **Direct summands lift from the reduction modulo `r`.** Let `N` be a projective `A`-module
whose endomorphism ring is `(r)`-adically complete, and let `Y` be a direct summand of
`N ⧸ r • N`, given by maps `i : Y → N ⧸ r • N` and `q : N ⧸ r • N → Y` with `q ∘ i = id`. Then
`Y ≃ X ⧸ r • X` for a projective direct summand `X` of `N`, namely the range of an idempotent
lifting `i ∘ q`, and `i` becomes the map `X ⧸ r • X → N ⧸ r • N` induced by the inclusion.

In particular, when `A` is finite over `R` and `R` is Noetherian and `(r)`-adically complete, so
that the completeness hypothesis holds for a finitely generated free `A`-module `N`, a finitely
generated projective module over `A ⧸ r A`, which is a direct summand of the reduction of such an
`N`, is the reduction of a finitely generated projective `A`-module: `X` is a direct summand of
`N`. -/
theorem exists_projective_quotient_smul_top_linearEquiv {Y : Type*}
    [AddCommGroup Y] [Module A Y]
    (i : Y →ₗ[A] N ⧸ Ideal.span {algebraMap R A r} • (⊤ : Submodule A N))
    (q : (N ⧸ Ideal.span {algebraMap R A r} • (⊤ : Submodule A N)) →ₗ[A] Y)
    (hqi : q ∘ₗ i = LinearMap.id) :
    ∃ X : Submodule A N, IsComplemented X ∧ Module.Projective A X ∧
      ∃ g : (X ⧸ Ideal.span {algebraMap R A r} • (⊤ : Submodule A X)) ≃ₗ[A] Y,
        ∀ x : X, i (g (Submodule.Quotient.mk x)) = Submodule.Quotient.mk (x : N) := by
  obtain ⟨e, he, hee⟩ := exists_isIdempotentElem_endMapQ_eq r (e := i ∘ₗ q)
    (LinearMap.isIdempotentElem_comp_of_comp_eq_id hqi)
  exact ⟨LinearMap.range e, ⟨_, LinearMap.IsIdempotentElem.isCompl he⟩,
    LinearMap.IsIdempotentElem.projective_range he,
    exists_quotient_range_linearEquiv _ he i q hqi hee⟩

section ArbitraryIdeal

variable {S : Type*} [CommRing S] (I : Ideal S) {M : Type*}
  [AddCommGroup M] [Module S M] [Module.Projective S M] [Module.Finite S M]
  [IsAdicComplete I S]

/-- Idempotent endomorphisms of the reduction of a finite projective module over an adically
complete commutative ring lift to idempotent endomorphisms of the module. -/
theorem _root_.Ideal.exists_isIdempotentElem_endMapQ_eq_of_finite_projective
    {e : Module.End S (M ⧸ I • (⊤ : Submodule S M))} (he : IsIdempotentElem e) :
    ∃ f : Module.End S M, IsIdempotentElem f ∧ Ideal.endMapQ I M f = e := by
  have : Module.Projective S (Module.End S M) := .of_equiv (dualTensorHomEquiv S M M)
  have : IsAdicComplete I (Module.End S M) := IsAdicComplete.of_finite_projective I _
  refine IsAdicComplete.exists_isIdempotentElem_eq I _ (fun f ↦ ?_)
    (Ideal.endMapQ_surjective I M e) he
  -- `f ↦ f.baseChange (S ⧸ I)` exhibits the scalar extension of `End_S(M)`.
  have h := LinearMap.isBaseChange_baseChangeHom S (S ⧸ I) M M
  have he : (h.equiv.restrictScalars S).toLinearMap ∘ₗ
      TensorProduct.mk S (S ⧸ I) (Module.End S M) 1 = LinearMap.baseChangeHom S (S ⧸ I) M M := by
    ext g x
    simp [h.equiv_tmul]
  -- So its kernel is that of `g ↦ 1 ⊗ g`, which is `I • ⊤`.
  rw [← RingHom.mem_ker, Ideal.mem_ker_endMapQ_iff, ← LinearMap.baseChange_quotient_eq_zero_iff,
    ← LinearMap.baseChangeHom_apply S (S ⧸ I), ← LinearMap.mem_ker, ← he, LinearEquiv.ker_comp,
    LinearMap.ker_tensorProductMk]

/-- A direct summand of the reduction of a finite projective module over an adically complete
commutative ring lifts to a finite projective direct summand `X`. The lift map is surjective with
kernel `I • X`, and is compatible with the inclusions of the two summands. -/
theorem _root_.Ideal.exists_projective_lift_of_finite_projective {Y : Type*}
    [AddCommGroup Y] [Module S Y]
    (i : Y →ₗ[S] M ⧸ I • (⊤ : Submodule S M))
    (q : (M ⧸ I • (⊤ : Submodule S M)) →ₗ[S] Y) (hqi : q ∘ₗ i = LinearMap.id) :
    ∃ X : Submodule S M, IsComplemented X ∧ Module.Finite S X ∧
      Module.Projective S X ∧ ∃ f : X →ₗ[S] Y, Function.Surjective f ∧ LinearMap.ker f = I • ⊤ ∧
        ∀ x, i (f x) = Submodule.Quotient.mk (x : M) := by
  obtain ⟨e, he, hee⟩ :=
    Ideal.exists_isIdempotentElem_endMapQ_eq_of_finite_projective I (e := i ∘ₗ q)
    (LinearMap.isIdempotentElem_comp_of_comp_eq_id hqi)
  obtain ⟨g, hg⟩ := exists_quotient_range_linearEquiv I he i q hqi hee
  exact ⟨LinearMap.range e, ⟨_, LinearMap.IsIdempotentElem.isCompl he⟩, inferInstance,
    LinearMap.IsIdempotentElem.projective_range he, g.toLinearMap ∘ₗ (I • ⊤ : Submodule S _).mkQ,
    g.surjective.comp (Submodule.mkQ_surjective _), by
      rw [LinearEquiv.ker_comp, Submodule.ker_mkQ], hg⟩

end ArbitraryIdeal

/-- A finite projective module modulo an ideal of an adically complete ring lifts to a finite
projective module. The lift map is onto and has kernel `I • P`.

This is the existence part of Stacks Project, Lemma 15.13.1 (Tag 0D4A). -/
theorem exists_finite_projective_lift {S : Type u} [CommRing S] (I : Ideal S)
    [IsAdicComplete I S] (Y : Type*) [AddCommGroup Y] [Module S Y]
    [Module (S ⧸ I) Y] [IsScalarTower S (S ⧸ I) Y]
    [Module.Finite (S ⧸ I) Y] [Module.Projective (S ⧸ I) Y] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module S P),
      Module.Finite S P ∧ Module.Projective S P ∧
      ∃ f : P →ₗ[S] Y, Function.Surjective f ∧ LinearMap.ker f = I • ⊤ := by
  classical
  obtain ⟨n, q, i, _, _, hqi⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective (S ⧸ I) Y
  let b := Pi.basisFun S (Fin n)
  let p : (Fin n → S) →ₗ[S] (Fin n → S ⧸ I) :=
    LinearMap.pi fun j ↦ (Algebra.linearMap S (S ⧸ I)).comp (LinearMap.proj j)
  have hp : Function.Surjective p := fun x ↦ by
    choose y hy using fun j ↦ Ideal.Quotient.mk_surjective (x j)
    exact ⟨y, funext hy⟩
  have hker : LinearMap.ker p = I • (⊤ : Submodule S (Fin n → S)) := by
    ext x
    simp only [LinearMap.mem_ker, p, LinearMap.pi_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.proj_apply, Algebra.linearMap_apply,
      funext_iff, Pi.zero_apply, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    simpa [b] using (b.mem_smul_top_iff (I := I) (x := x)).symm
  let d : ((Fin n → S) ⧸ I • (⊤ : Submodule S (Fin n → S))) ≃ₗ[S]
      (Fin n → S ⧸ I) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (p.quotKerEquivOfSurjective hp)
  obtain ⟨X, -, hfin, hproj, f, hf, hkerf, -⟩ := Ideal.exists_projective_lift_of_finite_projective I
    (d.symm.toLinearMap.comp (i.restrictScalars S))
    ((q.restrictScalars S).comp d.toLinearMap) (by
      ext y
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      exact LinearMap.congr_fun hqi y)
  exact ⟨X, inferInstance, inferInstance, hfin, hproj, f, hf, hkerf⟩

end TauCeti

/-- **Finite projectivity from the reduction modulo `r`.** Let `R` be an `(r)`-adically complete
commutative ring and `M` an `(r)`-adically separated `R`-module without `r`-torsion. If `M ⧸ r M`
is finite projective over `R ⧸ (r)`, then `M` is finite projective over `R`. Neither `R` nor `M`
is assumed Noetherian, and `r` may be a zero divisor in `R`. -/
theorem Module.finite_and_projective_of_quotient_smul_top {R : Type*} [CommRing R] {r : R}
    [IsAdicComplete (Ideal.span {r}) R] {M : Type*} [AddCommGroup M] [Module R M]
    [IsHausdorff (Ideal.span {r}) M] (hr : IsSMulRegular M r)
    [Module.Finite (R ⧸ Ideal.span {r}) (M ⧸ Ideal.span {r} • (⊤ : Submodule R M))]
    [Module.Projective (R ⧸ Ideal.span {r}) (M ⧸ Ideal.span {r} • (⊤ : Submodule R M))] :
    Module.Finite R M ∧ Module.Projective R M := by
  -- Lift the reduction to a finite projective module `P`, and lift `P → M ⧸ r M` to `g : P → M`.
  obtain ⟨P, _, _, _, _, f, hf, hker⟩ := TauCeti.exists_finite_projective_lift (Ideal.span {r})
    (M ⧸ Ideal.span {r} • (⊤ : Submodule R M))
  obtain ⟨g, hg⟩ := Module.projective_lifting_property
    (Ideal.span {r} • ⊤ : Submodule R M).mkQ f (Submodule.mkQ_surjective _)
  have : IsAdicComplete (Ideal.span {r}) P := .of_finite_projective _ _
  have hsurj : Function.Surjective g := surjective_of_mkQ_comp_surjective (hg ▸ hf)
  have hinj : Function.Injective g := by
    refine hr.injective_of_injective_quotSMulTop_map
      (QuotSMulTop.map_injective_iff_comap_smul_top_le.mpr fun x hx ↦ ?_)
    rw [← Submodule.ideal_span_singleton_smul] at hx ⊢
    rwa [← hker, LinearMap.mem_ker, ← hg, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  exact ⟨.of_surjective g hsurj, .of_equiv (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩)⟩

open TensorProduct in
/-- **Isomorphisms are detected along a nilpotent reduction.** Let `R → S` be a surjective map of
commutative rings with nilpotent kernel. A linear map to a flat `R`-module is bijective if its base
change to `S` is. For projective targets over a noncommutative ring see
`Ideal.bijective_of_mapQ_bijective`. -/
theorem LinearMap.bijective_of_baseChange_bijective {R S M N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Flat R N] (hS : Function.Surjective (algebraMap R S))
    (hker : IsNilpotent (RingHom.ker (algebraMap R S))) (f : M →ₗ[R] N)
    (hf : Function.Bijective (f.baseChange S)) : Function.Bijective f := by
  -- Surjectivity is Nakayama's lemma for the nilpotent kernel of `R → S`.
  have hsurj : Function.Surjective f := by
    have hsup : TauCeti.IsSuperfluous (LinearMap.ker (TensorProduct.mk R S N 1)) :=
      TensorProduct.ker_mk_one_of_surjective (M := N) hS ▸
        TauCeti.isSuperfluous_smul_top_of_isNilpotent hker
    refine hsup.surjective_of_surjective_comp ?_
    rw [← LinearMap.lTensor_comp_mk, LinearMap.coe_comp, ← LinearMap.baseChange_eq_lTensor]
    exact hf.surjective.comp (TensorProduct.mk_surjective R M S hS)
  -- Since `N` is flat, base change preserves the kernel of `f`, so Nakayama's lemma applies to it.
  refine ⟨LinearMap.ker_eq_bot.mp <| Submodule.subsingleton_iff_eq_bot.mp <|
    (TauCeti.IsLeftTNilpotent.of_isNilpotent hker).subsingleton_of_smul_top_eq_top <|
      eq_top_iff.mpr fun x _ ↦ ?_, hsurj⟩
  rw [← TensorProduct.ker_mk_one_of_surjective hS, LinearMap.mem_ker]
  have := LinearMap.subsingleton_tensorProduct_ker hsurj hf.injective
  exact Subsingleton.elim _ _

/-- A surjection from a finite module onto a projective module is injective if its
kernel lies in `I M` for an ideal `I` contained in the Jacobson radical. -/
theorem LinearMap.injective_of_surjective_of_ker_le_smul {A M M' : Type*}
    [CommRing A] [AddCommGroup M] [Module A M] {I : Ideal A}
    [AddCommGroup M'] [Module A M'] [Module.Finite A M] [Module.Projective A M'] (φ : M →ₗ[A] M')
    (hr : I ≤ Ring.jacobson A) (hsurj : Function.Surjective φ)
    (h' : LinearMap.ker φ ≤ I • ⊤) : Function.Injective φ := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property φ LinearMap.id hsurj
  have hφσ : Function.LeftInverse φ σ := LinearMap.congr_fun hσ
  -- The section `σ` is surjective modulo `I`, hence surjective, and so `φ` is its inverse.
  refine (hφσ.rightInverse_of_surjective
    (LinearMap.surjective_of_surjective_comp_mkQ σ I hr fun y ↦ ?_)).injective
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨φ x, (Submodule.Quotient.eq _).mpr
    (h' (by rw [LinearMap.mem_ker, map_sub, hφσ, sub_self]))⟩

namespace TauCeti

universe u

/-- Let `σ : A → A'` be a surjection of commutative rings with kernel `I`, where `A` is
`I`-adically complete. Every finite projective `A'`-module `N` is the reduction of a finite
projective `A`-module `P`: there is a surjective semilinear map `P → N` with kernel `I P`. -/
theorem _root_.RingHom.exists_finite_projective_semilinear_lift
    {A : Type u} {A' : Type*} [CommRing A]
    [CommRing A'] {I : Ideal A} (σ : A →+* A') (hσ : Function.Surjective σ)
    (hker : RingHom.ker σ = I) [IsAdicComplete I A] (N : Type*)
    [AddCommGroup N] [Module A' N] [Module.Finite A' N] [Module.Projective A' N] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P), Module.Finite A P ∧
      Module.Projective A P ∧ ∃ g : P →ₛₗ[σ] N, Function.Surjective g ∧
        ∀ x, g x = 0 ↔ x ∈ (I • ⊤ : Submodule A P) := by
  let ε : A ⧸ I ≃+* A' :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hσ)
  -- By the definition of `Module.compHom`, `a • x` is `ε a • x` for `a : A ⧸ I`, and `σ a • x` for
  -- `a : A`. The scalar equations below hold by these two definitions.
  let _ : Module (A ⧸ I) N := Module.compHom N ε.toRingHom
  let _ : Module A N := Module.compHom N σ
  have hε (a : A) : ε (Ideal.Quotient.mk I a) = σ a := by
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
    exact RingHom.quotientKerEquivOfSurjective_apply_mk hσ a
  have : IsScalarTower A (A ⧸ I) N :=
    .of_algebraMap_smul fun a x ↦ congrArg (· • x) (hε a)
  -- The module `N` is finite projective over `A ⧸ I`, by transport along the isomorphism `ε`.
  have : RingHomInvPair ε.toRingHom ε.symm.toRingHom := .of_ringEquiv ε
  have : RingHomInvPair ε.symm.toRingHom ε.toRingHom := .symm _ _
  let e : N ≃ₛₗ[ε.symm.toRingHom] N :=
    { AddEquiv.refl N with
      map_smul' a x := congrArg (· • x) (ε.apply_symm_apply a).symm }
  have : Module.Finite (A ⧸ I) N := .of_surjective e.toLinearMap e.surjective
  have : Module.Projective (A ⧸ I) N := .of_equiv e
  obtain ⟨P, _, _, hfin, hproj, g, hg, hker⟩ := exists_finite_projective_lift I N
  refine ⟨P, _, _, hfin, hproj, g.toSemilinearMapOfCompHom (σ := σ) (fun _ _ ↦ rfl),
    by simpa only [LinearMap.coe_toSemilinearMapOfCompHom] using hg, fun x ↦ ?_⟩
  rw [LinearMap.coe_toSemilinearMapOfCompHom, ← hker, LinearMap.mem_ker]

end TauCeti
