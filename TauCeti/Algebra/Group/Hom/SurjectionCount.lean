/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.SetTheory.Cardinal.Finite

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.FunLike.Fintype
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.LinearAlgebra.LinearMap.SurjectionCount

/-!
# Counting surjective additive homomorphisms

`TauCeti.surjCard` uses `Nat.card` to count surjective `AddMonoidHom`s.
`TauCeti.surjCard_congr` gives invariance under additive equivalences. The count is bounded
by the number of homomorphisms for a finite source, is one for a trivial target,
and is zero for a finite source smaller than the target. `TauCeti.surjCard_self` identifies
self-surjection counts with automorphism counts for finite types. For finite abelian groups,
these surjection counts are the quantities averaged in Cohen–Lenstra moments.

A surjection `M →+ B` is a subgroup of `M`, its kernel, together with an isomorphism from the
quotient onto `B`, and these isomorphisms are a torsor under the automorphisms of `B`. So
`TauCeti.natCard_surjective_ker_eq_mul` counts the surjections from a commutative group whose
kernel lies in a prescribed family of subgroups through the number of those subgroups with
quotient isomorphic to `B`. For commutative `B` it is the module count
`TauCeti.natCard_linearMap_surjective_ker_eq_mul` over `ℤ`, and for noncommutative `B` both sides
vanish. Similarly,
`TauCeti.natCard_mulExact_eq_mul` counts the group extensions `1 → K → B → G → 1` with fixed
terms: each surjection `B →* G` with kernel isomorphic to `K` is the end of exactly `|Aut K|` of
them. Its additive form is `TauCeti.natCard_exact_eq_mul`.
-/

public section

namespace TauCeti

/-- The natural cardinality of the subtype of surjective additive homomorphisms from
`X` to `A`. As with `Nat.card`, an infinite subtype has count zero. -/
noncomputable def surjCard (X A : Type*) [AddZeroClass X] [AddZeroClass A] : ℕ :=
  Nat.card {f : X →+ A // Function.Surjective f}

/-- The surjection count is the natural cardinality of the subtype of surjective homomorphisms. -/
theorem surjCard_def (X A : Type*) [AddZeroClass X] [AddZeroClass A] :
    surjCard X A = Nat.card {f : X →+ A // Function.Surjective f} := (rfl)

/-- The surjection count is invariant under additive equivalences of source and target. -/
theorem surjCard_congr {X Y A B : Type*}
    [AddZeroClass X] [AddZeroClass Y] [AddZeroClass A] [AddZeroClass B]
    (eX : X ≃+ Y) (eA : A ≃+ B) : surjCard X A = surjCard Y B := by
  let e : (X →+ A) ≃ (Y →+ B) :=
    { toFun := fun f ↦ eA.toAddMonoidHom.comp (f.comp eX.symm.toAddMonoidHom)
      invFun := fun g ↦ eA.symm.toAddMonoidHom.comp (g.comp eX.toAddMonoidHom)
      left_inv := fun f ↦ by
        ext x
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.symm_apply_apply]
      right_inv := fun g ↦ by
        ext y
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.apply_symm_apply] }
  have hsurj (f : X →+ A) : Function.Surjective f ↔ Function.Surjective (e f) := by
    simp only [e, Equiv.coe_fn_mk, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
      Function.Surjective.of_comp_iff' eA.bijective,
      Function.Surjective.of_comp_iff _ eX.symm.surjective]
  rw [surjCard_def, surjCard_def]
  exact Nat.card_congr (e.subtypeEquiv hsurj)

/-- From a finite source, the surjection count is at most the number of additive homomorphisms,
even when the target is infinite. -/
theorem surjCard_le_card_addMonoidHom (X A : Type*) [AddZeroClass X] [AddZeroClass A]
    [Finite X] : surjCard X A ≤ Nat.card (X →+ A) := by
  rcases finite_or_infinite A with hA | hA
  · let : Finite (X →+ A) := FunLike.finite _
    rw [surjCard_def]
    exact Finite.card_subtype_le _
  · have : IsEmpty {f : X →+ A // Function.Surjective f} := ⟨fun f ↦ by
      let : Finite A := Finite.of_surjective f.val f.property
      exact not_finite A⟩
    rw [surjCard_def, Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- The zero homomorphism to a trivial target is the unique surjective homomorphism. -/
@[simp] theorem surjCard_of_subsingleton (X A : Type*) [AddZeroClass X] [AddZeroClass A]
    [Subsingleton A] : surjCard X A = 1 := by
  have h : Function.Surjective (0 : X →+ A) :=
    fun a ↦ ⟨0, Subsingleton.elim _ a⟩
  have : Subsingleton (X →+ A) :=
    ⟨fun f g ↦ AddMonoidHom.ext fun x ↦ Subsingleton.elim (f x) (g x)⟩
  rw [surjCard_def]
  exact Nat.card_of_subsingleton (⟨0, h⟩ : {f : X →+ A // Function.Surjective f})

/-- A finite source with smaller cardinality than the target admits no surjective
additive homomorphisms. -/
theorem surjCard_eq_zero_of_card_lt {X A : Type*} [AddZeroClass X] [AddZeroClass A]
    [Finite X] (h : Nat.card X < Nat.card A) : surjCard X A = 0 := by
  have : IsEmpty {f : X →+ A // Function.Surjective f} :=
    ⟨fun f ↦ h.not_ge (Nat.card_le_card_of_surjective f.val f.property)⟩
  rw [surjCard_def]
  exact Nat.card_of_isEmpty

/-- For a finite additive type, the surjection count to itself counts additive automorphisms. -/
theorem surjCard_self (A : Type*) [AddZeroClass A] [Finite A] :
    surjCard A A = Nat.card (A ≃+ A) := by
  rw [surjCard_def]
  exact Nat.card_congr
    { toFun := fun f ↦ AddEquiv.ofBijective f.val
        ⟨Finite.injective_iff_surjective.mpr f.property, f.property⟩
      invFun := fun e ↦ ⟨e.toAddMonoidHom, e.surjective⟩
      left_inv := fun f ↦ Subtype.ext (AddMonoidHom.ext fun _ ↦ rfl)
      right_inv := fun e ↦ AddEquiv.ext fun _ ↦ rfl }

/-- **Surjections, kernels and automorphisms.** For a family `P` of subgroups of `M`, the number of
surjective homomorphisms `M →+ B` whose kernel belongs to `P` is the number of subgroups `N`
in `P` with `M ⧸ N ≃+ B`, times the number of automorphisms of `B`. -/
theorem natCard_surjective_ker_eq_mul {M B : Type*} [AddCommGroup M] [AddGroup B]
    (P : AddSubgroup M → Prop) :
    Nat.card {f : M →+ B // Function.Surjective f ∧ P f.ker} =
      Nat.card {N : AddSubgroup M // P N ∧ Nonempty (M ⧸ N ≃+ B)} * Nat.card (B ≃+ B) := by
  by_cases hB : ∀ a b : B, a + b = b + a
  swap
  · -- A noncommutative `B` is neither the image of `M` nor a quotient of `M`.
    have hcomm (g : M →+ B) (hg : Function.Surjective g) : False := hB fun a b ↦ by
      obtain ⟨x, rfl⟩ := hg a
      obtain ⟨y, rfl⟩ := hg b
      rw [← map_add, add_comm, map_add]
    have : IsEmpty {f : M →+ B // Function.Surjective f ∧ P f.ker} :=
      ⟨fun f ↦ hcomm f.val f.property.1⟩
    have : IsEmpty {N : AddSubgroup M // P N ∧ Nonempty (M ⧸ N ≃+ B)} := ⟨fun N ↦
      hcomm (N.property.2.some.toAddMonoidHom.comp (QuotientAddGroup.mk' N.val))
        (N.property.2.some.surjective.comp (QuotientAddGroup.mk'_surjective N.val))⟩
    simp
  let : AddCommGroup B := { add_comm := hB }
  -- Transport the count of `ℤ`-linear surjections along `M →+ B ≃ M →ₗ[ℤ] B`.
  let e₁ : {f : M →+ B // Function.Surjective f ∧ P f.ker} ≃
      {f : M →ₗ[ℤ] B // Function.Surjective f ∧ P (LinearMap.ker f).toAddSubgroup} :=
    (addMonoidHomLequivInt ℤ).toEquiv.subtypeEquiv fun _ ↦ Iff.rfl
  let e₂ : {N : AddSubgroup M // P N ∧ Nonempty (M ⧸ N ≃+ B)} ≃
      {L : Submodule ℤ M // P L.toAddSubgroup ∧ Nonempty ((M ⧸ L) ≃ₗ[ℤ] B)} :=
    AddSubgroup.toIntSubmodule.toEquiv.subtypeEquiv fun _ ↦
      and_congr Iff.rfl ⟨fun ⟨e⟩ ↦ ⟨e.toIntLinearEquiv⟩, fun ⟨e⟩ ↦ ⟨e.toAddEquiv⟩⟩
  let e₃ : (B ≃+ B) ≃ (B ≃ₗ[ℤ] B) :=
    { toFun := AddEquiv.toIntLinearEquiv
      invFun := LinearEquiv.toAddEquiv
      left_inv := fun _ ↦ AddEquiv.ext fun _ ↦ rfl
      right_inv := fun _ ↦ LinearEquiv.ext fun _ ↦ rfl }
  rw [Nat.card_congr e₁, Nat.card_congr e₂, Nat.card_congr e₃]
  exact natCard_linearMap_surjective_ker_eq_mul M B fun L ↦ P L.toAddSubgroup

/-- **Group extensions with fixed terms.** The pairs `(ι, f)` making `1 → K → B → G → 1` exact
are `|Aut K|` times as many as the surjections `f : B →* G` with kernel isomorphic to `K`. -/
@[to_additive natCard_exact_eq_mul /-- **Short exact sequences with fixed terms.** The pairs
`(ι, f)` making `0 → K → B → G → 0` exact are `|Aut K|` times as many as the surjections
`f : B →+ G` with kernel isomorphic to `K`. -/]
theorem natCard_mulExact_eq_mul (K B G : Type*) [MulOneClass K] [Group B] [MulOneClass G] :
    Nat.card {q : (K →* B) × (B →* G) // Function.Injective q.fst ∧ Function.Surjective q.snd ∧
        Function.MulExact q.fst q.snd} =
      Nat.card {f : B →* G // Function.Surjective f ∧ Nonempty (f.ker ≃* K)} *
        Nat.card (K ≃* K) := by
  rw [← Nat.card_prod]
  refine (Nat.card_eq_of_bijective
    (fun r : {f : B →* G // Function.Surjective f ∧ Nonempty (f.ker ≃* K)} × (K ≃* K) ↦
      (⟨(r.fst.val.ker.subtype.comp (r.snd.trans r.fst.property.2.some.symm).toMonoidHom,
        r.fst.val), r.fst.val.ker.subtype_injective.comp
          (r.snd.trans r.fst.property.2.some.symm).injective, r.fst.property.1, fun b ↦ by
          refine ⟨fun hb ↦ ⟨(r.snd.trans r.fst.property.2.some.symm).symm ⟨b, hb⟩, ?_⟩, ?_⟩
          · simp
          · rintro ⟨k, rfl⟩
            exact ((r.snd.trans r.fst.property.2.some.symm) k).property⟩ :
        {q : (K →* B) × (B →* G) // Function.Injective q.fst ∧ Function.Surjective q.snd ∧
          Function.MulExact q.fst q.snd})) ⟨?_, ?_⟩).symm
  · rintro ⟨f, σ⟩ ⟨f', σ'⟩ h
    have h' := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨hι, hf⟩ := h'
    have hff : f = f' := Subtype.ext hf
    subst hff
    refine Prod.ext rfl (MulEquiv.ext fun k ↦ f.property.2.some.symm.injective ?_)
    exact Subtype.ext (DFunLike.congr_fun hι k)
  · rintro ⟨⟨ι, f⟩, hι, hf, hιf⟩
    let e : K ≃* f.ker := MulEquiv.ofBijective (ι.codRestrict f.ker fun k ↦ (hιf _).2 ⟨k, rfl⟩)
      ⟨fun k k' h ↦ hι (congrArg Subtype.val h), fun x ↦ by
        obtain ⟨k, hk⟩ := (hιf x).1 x.property
        exact ⟨k, Subtype.ext hk⟩⟩
    -- `e` is `ι` with its codomain restricted to `ker f`.
    have he (k : K) : (e k : B) = ι k := rfl
    refine ⟨(⟨f, hf, ⟨e.symm⟩⟩, e.trans (Nonempty.some ⟨e.symm⟩)), Subtype.ext ?_⟩
    simp only [Prod.mk.injEq, and_true]
    ext k
    simp [he]

end TauCeti
