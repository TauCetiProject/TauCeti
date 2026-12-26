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

import Mathlib.Data.FunLike.Fintype
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.NatCard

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
`TauCeti.natCard_surjective_ker_eq_mul` counts the surjections whose kernel lies in a prescribed
family of subgroups through the number of those subgroups with quotient isomorphic to `B`. It is
the additive-group form, with a constraint on the kernel, of the module count
`TauCeti.natCard_linearMap_surjective_eq_mul`. Similarly, `TauCeti.natCard_exact_eq_mul` counts the
short exact sequences `0 → K → B → G → 0` with fixed terms: each surjection `B →+ G` with kernel
isomorphic to `K` is the end of exactly `|Aut K|` of them.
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
  rw [← Nat.card_prod]
  -- Send `(N, e)` to `M → M ⧸ N ≃ B ≃ B`, using a fixed isomorphism `M ⧸ N ≃+ B` for each `N`.
  refine (Nat.card_eq_of_bijective
    (fun q : {N : AddSubgroup M // P N ∧ Nonempty (M ⧸ N ≃+ B)} × (B ≃+ B) ↦
      (⟨(q.fst.property.2.some.trans q.snd).toAddMonoidHom.comp (QuotientAddGroup.mk' q.fst.val),
        (q.fst.property.2.some.trans q.snd).surjective.comp (QuotientAddGroup.mk'_surjective _), by
          rw [AddMonoidHom.ker_comp_of_injective _ _ (AddEquiv.injective _),
            QuotientAddGroup.ker_mk']
          exact q.fst.property.1⟩ : {f : M →+ B // Function.Surjective f ∧ P f.ker})) ⟨?_, ?_⟩).symm
  · rintro ⟨N, e⟩ ⟨N', e'⟩ h
    have h' := congrArg Subtype.val h
    dsimp only at h'
    have hN : N = N' := Subtype.ext <| by
      have := congrArg AddMonoidHom.ker h'
      rwa [AddMonoidHom.ker_comp_of_injective _ _ (AddEquiv.injective _),
        AddMonoidHom.ker_comp_of_injective _ _ (AddEquiv.injective _),
        QuotientAddGroup.ker_mk', QuotientAddGroup.ker_mk'] at this
    subst hN
    refine Prod.ext rfl (AddEquiv.ext fun b ↦ ?_)
    obtain ⟨x, rfl⟩ := N.property.2.some.surjective b
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective N.val x
    exact DFunLike.congr_fun h' m
  · rintro ⟨f, hf, hP⟩
    let q := QuotientAddGroup.quotientKerEquivOfSurjective f hf
    refine ⟨(⟨f.ker, hP, ⟨q⟩⟩, (Nonempty.some ⟨q⟩).symm.trans q), Subtype.ext ?_⟩
    ext m
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
      QuotientAddGroup.mk'_apply, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    -- `quotientKerEquivOfSurjective` has no evaluation lemma; it is `kerLift f` on elements.
    exact QuotientAddGroup.kerLift_mk f m

/-- **Short exact sequences with fixed terms.** The pairs `(ι, f)` making `0 → K → B → G → 0`
exact are `|Aut K|` times as many as the surjections `f : B →+ G` with kernel isomorphic to `K`. -/
theorem natCard_exact_eq_mul (K B G : Type*) [AddGroup K] [AddGroup B] [AddGroup G] :
    Nat.card {q : (K →+ B) × (B →+ G) // Function.Injective q.fst ∧ Function.Surjective q.snd ∧
        Function.Exact q.fst q.snd} =
      Nat.card {f : B →+ G // Function.Surjective f ∧ Nonempty (f.ker ≃+ K)} *
        Nat.card (K ≃+ K) := by
  rw [← Nat.card_prod]
  -- Send `(f, σ)` to the inclusion `K ≃ K ≃ ker f ↪ B`, using a fixed `ker f ≃+ K` for each `f`.
  refine (Nat.card_eq_of_bijective
    (fun r : {f : B →+ G // Function.Surjective f ∧ Nonempty (f.ker ≃+ K)} × (K ≃+ K) ↦
      (⟨(r.fst.val.ker.subtype.comp (r.snd.trans r.fst.property.2.some.symm).toAddMonoidHom,
        r.fst.val), r.fst.val.ker.subtype_injective.comp
          (r.snd.trans r.fst.property.2.some.symm).injective, r.fst.property.1, fun b ↦ by
          refine ⟨fun hb ↦ ⟨(r.snd.trans r.fst.property.2.some.symm).symm ⟨b, hb⟩, ?_⟩, ?_⟩
          · simp
          · rintro ⟨k, rfl⟩
            exact ((r.snd.trans r.fst.property.2.some.symm) k).property⟩ :
        {q : (K →+ B) × (B →+ G) // Function.Injective q.fst ∧ Function.Surjective q.snd ∧
          Function.Exact q.fst q.snd})) ⟨?_, ?_⟩).symm
  · rintro ⟨f, σ⟩ ⟨f', σ'⟩ h
    have h' := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨hι, hf⟩ := h'
    have hff : f = f' := Subtype.ext hf
    subst hff
    refine Prod.ext rfl (AddEquiv.ext fun k ↦ f.property.2.some.symm.injective ?_)
    exact Subtype.ext (DFunLike.congr_fun hι k)
  · rintro ⟨⟨ι, f⟩, hι, hf, hιf⟩
    let e : K ≃+ f.ker := (AddMonoidHom.ofInjective hι).trans
      (AddEquiv.addSubgroupCongr hιf.addMonoidHom_ker_eq.symm)
    refine ⟨(⟨f, hf, ⟨e.symm⟩⟩, e.trans (Nonempty.some ⟨e.symm⟩)), Subtype.ext ?_⟩
    simp only [Prod.mk.injEq, and_true]
    ext k
    simp [e, AddMonoidHom.ofInjective_apply]

end TauCeti
