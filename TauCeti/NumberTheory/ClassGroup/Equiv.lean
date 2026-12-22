/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.ExtendedHom

import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Functoriality of class groups under ring equivalences

Mathlib defines `ClassGroup.mulEquiv f`, the multiplicative equivalence on ideal class groups
induced by a ring equivalence `f : R ≃+* S`. This file supplies its basic functorial API: the
induced map respects identity, composition, and inverses, and computes on the class of a unit
fractional ideal.

For a quadratic field, conjugation is a ring automorphism of its ring of integers; showing that
conjugation acts on the class group by inversion first needs that action treated functorially and
computed on ideal classes.

## Main results

* `ClassGroup.mk_eq_mk_iff_exists_mul_toPrincipalIdeal`: two unit fractional ideals have the same
  class exactly when they differ by a principal one, over any fraction field.
* `ClassGroup.mulEquiv_mk_fractionRing`: the `simp`-usable computation of the induced equivalence on
  the class of a unit fractional ideal over the canonical fraction field.
* `ClassGroup.mulEquiv_mk`: the same computation over arbitrary fraction fields, as an `rw`-form
  with the target fraction field explicit.
* `FractionalIdeal.ringEquivOfRingEquiv_toPrincipalIdeal`: transporting a principal fractional
  ideal `(u)` gives the principal fractional ideal of the transported unit.
* `ClassGroup.mulEquiv_refl`: the identity ring equivalence induces the identity on class groups.
* `ClassGroup.mulEquiv_trans`: induced equivalences respect composition.
* `ClassGroup.mulEquiv_symm`: the inverse induced equivalence comes from the inverse ring
  equivalence.
* `ClassGroup.mulEquivHom`: the induced action bundled as a monoid homomorphism
  `(R ≃+* R) →* MulAut (ClassGroup R)`.
* `ClassGroup.mulEquiv_pow`: powers of a ring automorphism induce powers of its class-group
  automorphism.
* `ClassGroup.mulEquiv_involutive`: an involutive ring equivalence acts involutively on the class
  group.
* `ClassGroup.mulEquiv_apply_eq_inv_of_isPrincipal_mul_map`: if `I · (Ideal.map f I)` is principal
  for every nonzero ideal, the induced class-group map is inversion `C ↦ C⁻¹`.
-/

public section

open scoped nonZeroDivisors

namespace ClassGroup

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [IsDomain R] [IsDomain S] [IsDomain T]

/-- Two unit fractional ideals over any fraction field have the same ideal class exactly when they
differ by a principal fractional ideal. -/
theorem mk_eq_mk_iff_exists_mul_toPrincipalIdeal {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {I J : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = ClassGroup.mk K J ↔ ∃ x : Kˣ, I * toPrincipalIdeal R K x = J := by
  rw [← (ClassGroup.equiv K).injective.eq_iff]
  have h (I : (FractionalIdeal R⁰ K)ˣ) :
      Units.mapEquiv (MulEquiv.refl (FractionalIdeal R⁰ K)) I = I := Units.ext rfl
  simp only [equiv_mk, FractionalIdeal.canonicalEquiv_self, RingEquiv.coe_mulEquiv_refl,
    QuotientGroup.mk'_apply, h]
  rw [QuotientGroup.eq]
  simp [eq_inv_mul_iff_mul_eq]

/-- `ClassGroup.mulEquiv f` sends the class of a unit fractional ideal `I` to the class of its
image under `FractionalIdeal.ringEquivOfRingEquiv f`. This is the characteristic computation of the
induced map on ideal classes; the functorial laws below are corollaries. Its fully-determined
left-hand side makes it the `simp`-usable form; `mulEquiv_mk` is the general `rw`-form over
arbitrary fraction fields. -/
@[simp high] theorem mulEquiv_mk_fractionRing (f : R ≃+* S)
    (I : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
    ClassGroup.mulEquiv f (ClassGroup.mk (FractionRing R) I) =
      ClassGroup.mk (FractionRing S)
        (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv
          (FractionRing R) (FractionRing S) f).toMulEquiv I) := by
  erw [← ClassGroup.Quot_mk_eq_mk, ← ClassGroup.Quot_mk_eq_mk,
    ClassGroup.mulEquiv_apply, ClassGroup.map_quotientMk]
  -- Compare the unit representatives of the quotient classes.
  congr 1
  apply Units.ext
  simp only [Units.coe_map, Units.coe_mapEquiv, MonoidHom.coe_ofClass,
    RingHom.toMonoidHom_eq_coe, RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv]
  apply FractionalIdeal.coeToSubmodule_injective
  -- The injectivity lemma leaves the coercions applied as anonymous functions.
  -- Reduce these applications to expose the underlying submodules for the named rewrites.
  dsimp only
  rw [FractionalIdeal.extendedHom'_apply, FractionalIdeal.coeToSubmodule_extended_eq_span,
    ← FractionalIdeal.val_eq_coe, FractionalIdeal.ringEquivOfRingEquiv_apply_val]
  simp only [FractionalIdeal.val_eq_coe]
  rw [← Submodule.span_eq (I : Submodule R (FractionRing R)), Submodule.map_span]
  apply congrArg (Submodule.span S)
  apply congrArg (fun g : FractionRing R → FractionRing S ↦ g '' (I : Set (FractionRing R)))
  funext x
  -- `erw` aligns the inverse-map instances for `f.symm.symm` with those for `f`.
  erw [LinearEquiv.coe_toLinearMap]
  rw [IsFractionRing.semilinearEquivOfRingEquiv_apply,
    IsFractionRing.ringEquivOfRingEquiv_apply]

/-- `ClassGroup.mulEquiv f` sends the class of a unit fractional ideal `I` to the class of its
image under `FractionalIdeal.ringEquivOfRingEquiv f`. This is independent of the chosen fraction
fields. -/
theorem mulEquiv_mk {K : Type*} (L : Type*) [Field K] [Field L] [Algebra R K]
    [Algebra S L] [IsFractionRing R K] [IsFractionRing S L] (f : R ≃+* S)
    (I : (FractionalIdeal R⁰ K)ˣ) :
    ClassGroup.mulEquiv f (ClassGroup.mk K I) =
      ClassGroup.mk L
        (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K L f).toMulEquiv I) := by
  rw [← ClassGroup.mk_canonicalEquiv (K := K) (FractionRing R) I,
    mulEquiv_mk_fractionRing]
  rw [← ClassGroup.mk_canonicalEquiv (K := FractionRing S) L]
  congr 1
  apply Units.ext
  -- Both sides are two-step transports of `I` along ring equivalences: the left changes fraction
  -- field over `R` and then applies `f`, the right applies `f` and then changes fraction field
  -- over `S`. Rewriting the change-of-fraction-field steps as transports along `RingEquiv.refl`
  -- collapses both composites to the single transport along `f`.
  have key (J : FractionalIdeal R⁰ K) :
      FractionalIdeal.ringEquivOfRingEquiv (FractionRing S) L (RingEquiv.refl S)
          (FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing S) f
            (FractionalIdeal.ringEquivOfRingEquiv K (FractionRing R) (RingEquiv.refl R) J)) =
        FractionalIdeal.ringEquivOfRingEquiv K L f J := by
    have hf : ((RingEquiv.refl R).trans f).trans (RingEquiv.refl S) = f := by ext; rfl
    rw [← FractionalIdeal.ringEquivOfRingEquiv_trans_apply K (FractionRing R) (FractionRing S),
      ← FractionalIdeal.ringEquivOfRingEquiv_trans_apply K (FractionRing S) L, hf]
  simpa only [Units.coe_mapEquiv, Units.coe_map,
    FractionalIdeal.canonicalEquiv_eq_ringEquivOfRingEquiv, MonoidHom.coe_ofClass,
    RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv] using key I

/-- `FractionalIdeal.ringEquivOfRingEquiv f` sends the principal fractional ideal of a unit `u` to
the principal fractional ideal of its image under `IsFractionRing.ringEquivOfRingEquiv f`. This is
Mathlib's `FractionalIdeal.ringEquivOfRingEquiv_spanSingleton` on units, the form in which the
classes of principal ideals enter `ClassGroup.mulEquiv_mk`. -/
theorem _root_.FractionalIdeal.ringEquivOfRingEquiv_toPrincipalIdeal {K : Type*} (L : Type*)
    [Field K] [Field L] [Algebra R K] [Algebra S L] [IsFractionRing R K] [IsFractionRing S L]
    (f : R ≃+* S) (u : Kˣ) :
    Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K L f).toMulEquiv
        (toPrincipalIdeal R K u) =
      toPrincipalIdeal S L
        (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv f).toMulEquiv u) := by
  refine Units.ext ?_
  simp only [Units.coe_mapEquiv, coe_toPrincipalIdeal, RingEquiv.toMulEquiv_eq_coe,
    RingEquiv.coe_toMulEquiv]
  exact FractionalIdeal.ringEquivOfRingEquiv_spanSingleton K L f (u : K)

/-- The identity ring equivalence induces the identity class-group equivalence. -/
@[simp] theorem mulEquiv_refl :
    ClassGroup.mulEquiv (RingEquiv.refl R) = MulEquiv.refl (ClassGroup R) := by
  apply MulEquiv.ext
  intro x
  refine ClassGroup.induction (FractionRing R) (fun I => ?_) x
  rw [MulEquiv.refl_apply, mulEquiv_mk (K := FractionRing R) (L := FractionRing R),
    FractionalIdeal.ringEquivOfRingEquiv_refl]
  apply congrArg (ClassGroup.mk (FractionRing R))
  apply Units.ext
  simp

/-- Composition of ring equivalences is carried to composition of the induced class-group
equivalences. -/
@[simp] theorem mulEquiv_trans (f : R ≃+* S) (g : S ≃+* T) :
    ClassGroup.mulEquiv (f.trans g) =
      (ClassGroup.mulEquiv f).trans (ClassGroup.mulEquiv g) := by
  apply MulEquiv.ext
  intro x
  refine ClassGroup.induction (FractionRing R) (fun I => ?_) x
  rw [MulEquiv.trans_apply,
    mulEquiv_mk (K := FractionRing R) (L := FractionRing T),
    mulEquiv_mk (K := FractionRing R) (L := FractionRing S),
    mulEquiv_mk (K := FractionRing S) (L := FractionRing T)]
  apply congrArg (ClassGroup.mk (FractionRing T))
  apply Units.ext
  simpa using FractionalIdeal.ringEquivOfRingEquiv_trans_apply
    (FractionRing R) (FractionRing S) (FractionRing T) f g I

/-- Pointwise form of `ClassGroup.mulEquiv_trans`. This is not a simp lemma because
`ClassGroup.mulEquiv_apply` already rewrites its left-hand side. -/
theorem mulEquiv_trans_apply (f : R ≃+* S) (g : S ≃+* T) (x : ClassGroup R) :
    ClassGroup.mulEquiv (f.trans g) x = ClassGroup.mulEquiv g (ClassGroup.mulEquiv f x) :=
  DFunLike.congr_fun (mulEquiv_trans f g) x

/-- Pointwise form of `ClassGroup.mulEquiv_refl`. This is not a simp lemma because
`ClassGroup.mulEquiv_refl` already proves the bundled normal form. -/
theorem mulEquiv_refl_apply (x : ClassGroup R) :
    ClassGroup.mulEquiv (RingEquiv.refl R) x = x :=
  DFunLike.congr_fun mulEquiv_refl x

/-- The inverse of the class-group equivalence induced by `f` is induced by `f.symm`. -/
@[simp] theorem mulEquiv_symm (f : R ≃+* S) :
    (ClassGroup.mulEquiv f).symm = ClassGroup.mulEquiv f.symm := by
  apply MulEquiv.ext
  intro x
  apply (ClassGroup.mulEquiv f).injective
  rw [MulEquiv.apply_symm_apply]
  have h := DFunLike.congr_fun (mulEquiv_trans f.symm f) x
  rw [f.symm_trans_self, mulEquiv_refl] at h
  exact h

/-- Pointwise form of `ClassGroup.mulEquiv_symm`. This is not a simp lemma because
`ClassGroup.mulEquiv_apply` already rewrites its left-hand side. -/
theorem mulEquiv_symm_apply' (f : R ≃+* S) (x : ClassGroup S) :
    (ClassGroup.mulEquiv f).symm x = ClassGroup.mulEquiv f.symm x :=
  DFunLike.congr_fun (mulEquiv_symm f) x

/-- The action of ring automorphisms of `R` on `ClassGroup R`, bundled as a monoid homomorphism
`(R ≃+* R) →* MulAut (ClassGroup R)`. It is the class-group analogue of
`IsFractionRing.ringEquivOfRingEquivHom`. -/
noncomputable def mulEquivHom : (R ≃+* R) →* MulAut (ClassGroup R) where
  toFun := ClassGroup.mulEquiv
  map_one' := mulEquiv_refl
  map_mul' f g := mulEquiv_trans g f

/-- `ClassGroup.mulEquivHom` acts as `ClassGroup.mulEquiv` on each ring automorphism. -/
@[simp] theorem mulEquivHom_apply (f : R ≃+* R) :
    mulEquivHom f = ClassGroup.mulEquiv f := by
  simp [mulEquivHom]

/-- The `n`-th power of a ring automorphism induces the `n`-th power of its class-group
automorphism. -/
@[simp] theorem mulEquiv_pow (f : R ≃+* R) (n : ℕ) :
    ClassGroup.mulEquiv (f ^ n) = ClassGroup.mulEquiv f ^ n := by
  rw [← mulEquivHom_apply, map_pow, mulEquivHom_apply]

/-- An involutive ring equivalence induces an involution on the class group. This is the form
used for quadratic conjugation; it is the pointwise specialization of `ClassGroup.mulEquivHom`
at an order-two automorphism. -/
theorem mulEquiv_involutive {f : R ≃+* R} (hf : Function.Involutive f) :
    Function.Involutive (ClassGroup.mulEquiv f) := by
  have hff : f * f = 1 := RingEquiv.ext hf
  have h : ClassGroup.mulEquiv f * ClassGroup.mulEquiv f = 1 := by
    rw [← mulEquivHom_apply f, ← map_mul, hff, map_one]
  intro x
  have := DFunLike.congr_fun h x
  rwa [MulAut.mul_apply, MulAut.one_apply] at this

end ClassGroup

namespace ClassGroup

variable {R : Type*} [CommRing R]

/-- **Inversion criterion for the class-group action.** If a ring automorphism `f : R ≃+* R` of a
Dedekind domain makes `I · (Ideal.map f I)` principal for every nonzero ideal `I`, then the induced
map on the class group is inversion: `ClassGroup.mulEquiv f C = C⁻¹`. -/
theorem mulEquiv_apply_eq_inv_of_isPrincipal_mul_map [IsDedekindDomain R] {f : R ≃+* R}
    (hf : ∀ I : (Ideal R)⁰, ((I : Ideal R) * Ideal.map (f : R →+* R) (I : Ideal R)).IsPrincipal)
    (C : ClassGroup R) : ClassGroup.mulEquiv f C = C⁻¹ := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
  rw [mulEquiv_mk0, ClassGroup.mk0_eq_mk0_inv_iff]
  obtain ⟨x, hx⟩ := (hf I).principal
  have hIne : (I : Ideal R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp I.property
  have hmapne : Ideal.map (f : R →+* R) (I : Ideal R) ≠ 0 := by
    rw [ne_eq, Ideal.zero_eq_bot,
      Ideal.map_eq_bot_iff_of_injective (f := (f : R →+* R)) f.injective, ← Ideal.zero_eq_bot]
    exact hIne
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    subst hx0
    rw [Submodule.span_zero_singleton] at hx
    exact mul_ne_zero hIne hmapne (hx.trans Ideal.zero_eq_bot.symm)
  · rw [mul_comm]; exact hx

end ClassGroup
