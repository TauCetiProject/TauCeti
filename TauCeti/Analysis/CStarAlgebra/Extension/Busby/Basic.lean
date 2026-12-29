/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Basic
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Corona.Basic
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Idealizer
public import TauCeti.Analysis.CStarAlgebra.Pullback.Basic
public import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal.Essential

/-!
# The Busby invariant of an extension of C⋆-algebras

An extension of `A` by `J` is an exact sequence `0 → J → E → A → 0` of C⋆-algebras, given by an
injective star homomorphism `ι : J → E` and a surjective star homomorphism `π : E → A` with
`Function.Exact ι π`. Since `J` is an ideal of `E`, multiplication gives a star homomorphism
`σ : E → 𝓜(ℂ, J)` (`NonUnitalStarAlgHom.idealToMultiplier`). It is the inclusion on `J`, so it
descends to a star homomorphism `τ : A → 𝓜(ℂ, J) ⧸ J` into the corona algebra, the
**Busby invariant** of the extension.

The Busby invariant determines the extension: `e ↦ (σ e, π e)` is an isomorphism from `E` onto the
pullback `{(m, a) | m mod J = τ a}` of the corona extension along `τ`. Every star homomorphism
`τ : A → 𝓜(ℂ, J) ⧸ J` is the Busby invariant of its pullback extension, so extensions of `A` by `J`,
up to isomorphisms that are the identity on `J` and on `A`, are the same as star homomorphisms
from `A` to the corona algebra of `J`.

## Main declarations

* `NonUnitalStarAlgHom.busbyInvariant`: the Busby invariant of an extension.
* `NonUnitalStarAlgHom.busbyInvariant_comp_eq_of_comp_eq`: naturality for morphisms of extensions
  which are the identity on `J`.
* `NonUnitalStarAlgHom.BusbyExtension`: the pullback extension of a star homomorphism
  `τ : A → 𝓜(ℂ, J) ⧸ J`, with Busby invariant `τ` (`busbyInvariant_busbyExtension`).
* `NonUnitalStarAlgHom.equivBusbyExtension`: an extension is isomorphic to the pullback extension of
  its Busby invariant.
* `NonUnitalStarAlgHom.exists_starAlgEquiv_iff_busbyInvariant_eq`: two extensions are isomorphic
  over `J` and `A` if and only if their Busby invariants are equal.
* `NonUnitalStarAlgHom.busbyInvariant_injective_iff`: the Busby invariant is injective if and only
  if the ideal is essential.
* `TauCeti.BusbySplit`: the Busby invariant lifts to a star homomorphism into the multiplier
  algebra.
* `NonUnitalStarAlgHom.busbySplit_busbyInvariant_iff`: this holds if and only if the extension
  splits.

## References

* R. C. Busby, *Double centralizers and extensions of C*-algebras*, Trans. Amer. Math. Soc. 132
  (1968), 79–99.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Sections 15.2–15.3.
-/

public section

noncomputable section

open DoubleCentralizer TwoSidedIdeal.Quotient TauCeti
open scoped MultiplierAlgebra

namespace TauCeti

variable {J A : Type*} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]

/-- A star homomorphism `τ : A → 𝓜(ℂ, J) ⧸ J` into the corona algebra is **split** if it lifts to a
star homomorphism `A → 𝓜(ℂ, J)`. This means that `τ` is the Busby invariant of a split extension
(`NonUnitalStarAlgHom.busbySplit_busbyInvariant_iff`). -/
def BusbySplit (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : Prop :=
  ∃ φ : A →⋆ₙₐ[ℂ] 𝓜(ℂ, J), (mkStarAlgHom (coeTwoSidedIdeal ℂ J)).comp φ = τ

theorem busbySplit_iff {τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J} :
    BusbySplit τ ↔ ∃ φ : A →⋆ₙₐ[ℂ] 𝓜(ℂ, J), (mkStarAlgHom (coeTwoSidedIdeal ℂ J)).comp φ = τ :=
  Iff.rfl

namespace BusbySplit

/-- The zero map is split; it is the Busby invariant of the direct sum `J × A`. -/
@[simp]
protected theorem zero : BusbySplit (0 : A →⋆ₙₐ[ℂ] CoronaAlgebra J) :=
  ⟨0, NonUnitalStarAlgHom.ext fun a ↦ by simp⟩

/-- Split maps stay split under restriction along star homomorphisms. -/
theorem comp {A' : Type*} [NonUnitalCStarAlgebra A'] {τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J}
    (hτ : BusbySplit τ) (f : A' →⋆ₙₐ[ℂ] A) : BusbySplit (τ.comp f) :=
  let ⟨φ, hφ⟩ := hτ
  ⟨φ.comp f, by rw [← hφ, NonUnitalStarAlgHom.comp_assoc]⟩

end BusbySplit

end TauCeti

namespace NonUnitalStarAlgHom

variable {J E A : Type*} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E]
  [NonUnitalCStarAlgebra A]

section BusbyInvariant

variable (ι : J →⋆ₙₐ[ℂ] E) (π : E →⋆ₙₐ[ℂ] A) (hι : Function.Injective ι)
  (hπ : Function.Surjective π) (hex : Function.Exact ι π)

/-- The **Busby invariant** `A → 𝓜(ℂ, J) ⧸ J` of an extension `0 → J → E → A → 0`. It sends `π e` to
the class of the multiplier by which `e` acts on `J`. -/
def busbyInvariant : A →⋆ₙₐ[ℂ] CoronaAlgebra J :=
  π.liftOfSurjective hπ ((mkStarAlgHom (coeTwoSidedIdeal ℂ J)).comp
    (ι.idealToMultiplier hι hex.mul_apply_mem_range)) fun e he ↦ by
      obtain ⟨j, rfl⟩ := (hex e).1 he
      simp [eq_zero_iff_mem]

/-- The Busby invariant sends `π e` to the class of the multiplier by which `e` acts on `J`. -/
@[simp]
theorem busbyInvariant_apply (e : E) :
    ι.busbyInvariant π hι hπ hex (π e) =
      TwoSidedIdeal.Quotient.mk (coeTwoSidedIdeal ℂ J)
        (ι.idealToMultiplier hι hex.mul_apply_mem_range e) := by
  simp [busbyInvariant]

/-- The Busby invariant is the map of quotients induced by `E → 𝓜(ℂ, J)`. -/
theorem busbyInvariant_comp :
    (ι.busbyInvariant π hι hπ hex).comp π = (mkStarAlgHom (coeTwoSidedIdeal ℂ J)).comp
      (ι.idealToMultiplier hι hex.mul_apply_mem_range) :=
  liftOfSurjective_comp ..

variable {ι π}

/-- The Busby invariant is the only map whose composite with `π` is the map `E → 𝓜(ℂ, J) ⧸ J`. -/
theorem eq_busbyInvariant_iff {τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J} :
    τ = ι.busbyInvariant π hι hπ hex ↔ τ.comp π = (mkStarAlgHom (coeTwoSidedIdeal ℂ J)).comp
      (ι.idealToMultiplier hι hex.mul_apply_mem_range) :=
  eq_liftOfSurjective_iff ..

/-- **Naturality of the Busby invariant.** For a morphism `(id, f, g)` from the extension
`0 → J → E → A → 0` to the extension `0 → J → E' → A' → 0`, the Busby invariant of the first is the
composite of `g` with that of the second. In particular the pullback of an extension along `g` has
Busby invariant `τ ∘ g`. -/
theorem busbyInvariant_comp_eq_of_comp_eq {E' A' : Type*} [NonUnitalCStarAlgebra E']
    [NonUnitalCStarAlgebra A'] {ι' : J →⋆ₙₐ[ℂ] E'} {π' : E' →⋆ₙₐ[ℂ] A'}
    (hι' : Function.Injective ι') (hπ' : Function.Surjective π') (hex' : Function.Exact ι' π')
    {f : E →⋆ₙₐ[ℂ] E'} {g : A →⋆ₙₐ[ℂ] A'} (hf : f.comp ι = ι') (hg : π'.comp f = g.comp π) :
    (ι'.busbyInvariant π' hι' hπ' hex').comp g = ι.busbyInvariant π hι hπ hex := by
  rw [eq_busbyInvariant_iff, comp_assoc, ← hg, ← comp_assoc, busbyInvariant_comp, comp_assoc]
  congr 1
  refine DFunLike.coe_injective (eq_idealToMultiplier_of_apply hι _ _ fun j ↦ ?_)
  rw [comp_apply, ← comp_apply f, hf, idealToMultiplier_apply_map]

/-- The Busby invariant of a unital extension is unital. -/
theorem busbyInvariant_one {E A : Type*} [CStarAlgebra E] [CStarAlgebra A] {ι : J →⋆ₙₐ[ℂ] E}
    {π : E →⋆ₙₐ[ℂ] A} (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : Function.Exact ι π) : ι.busbyInvariant π hι hπ hex 1 = 1 := by
  have hπ1 : π 1 = 1 := by
    obtain ⟨e, he⟩ := hπ 1
    rw [← mul_one (π 1), ← he, ← map_mul, one_mul]
  have h1 : ι.idealToMultiplier hι hex.mul_apply_mem_range 1 = 1 :=
    ((eq_idealToMultiplier_iff hι _).2 fun j ↦ by simp).symm
  rw [← hπ1, busbyInvariant_apply, h1, ← mkUnitalStarAlgHom_apply, map_one]

end BusbyInvariant

/-! ### The pullback extension of a star homomorphism into the corona algebra -/

section BusbyExtension

variable (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J)

/-- The C⋆-algebra `{(m, a) ∈ 𝓜(ℂ, J) × A | m mod J = τ a}`, the pullback of the corona extension
`0 → J → 𝓜(ℂ, J) → 𝓜(ℂ, J) ⧸ J → 0` along `τ : A → 𝓜(ℂ, J) ⧸ J`. With the inclusion
`j ↦ (j, 0)` (`busbyInl`) and the projection `(m, a) ↦ a` (`TauCeti.CStarPullback.sndHom`) it is an
extension of `A` by `J`. -/
abbrev BusbyExtension : Type _ :=
  CStarPullback (mkStarAlgHom (coeTwoSidedIdeal ℂ J)) τ

/-- The inclusion `j ↦ (j, 0)` of `J` into the pullback extension of `τ`. -/
def busbyInl : J →⋆ₙₐ[ℂ] τ.BusbyExtension :=
  CStarPullback.inl τ coeHom (ext (CoronaAlgebra.exact_coeHom_mkStarAlgHom J).apply_apply_eq_zero)

@[simp]
theorem fst_busbyInl_apply (j : J) : (τ.busbyInl j).fst = (j : 𝓜(ℂ, J)) :=
  CStarPullback.fst_inl_apply ..

@[simp]
theorem snd_busbyInl_apply (j : J) : (τ.busbyInl j).snd = 0 :=
  CStarPullback.snd_inl_apply ..

theorem busbyInl_injective : Function.Injective τ.busbyInl :=
  CStarPullback.inl_injective _ _ coe_injective

/-- The projection of the pullback extension of `τ` onto `A` is surjective. -/
theorem sndHom_busbyExtension_surjective :
    Function.Surjective (CStarPullback.sndHom (mkStarAlgHom (coeTwoSidedIdeal ℂ J)) τ) :=
  CStarPullback.sndHom_surjective τ (mkStarAlgHom_surjective _)

/-- The sequence `J → {(m, a) | m mod J = τ a} → A` is exact. -/
theorem exact_busbyInl_sndHom :
    Function.Exact τ.busbyInl (CStarPullback.sndHom (mkStarAlgHom (coeTwoSidedIdeal ℂ J)) τ) :=
  CStarPullback.exact_inl_sndHom _ _ (CoronaAlgebra.exact_coeHom_mkStarAlgHom J)

/-- An element `(m, a)` of the pullback extension acts on `J` by the multiplier `m`. -/
theorem idealToMultiplier_busbyInl_apply (x : τ.BusbyExtension) :
    τ.busbyInl.idealToMultiplier τ.busbyInl_injective
      τ.exact_busbyInl_sndHom.mul_apply_mem_range x = x.fst := by
  rw [← CStarPullback.fstHom_apply]
  exact (congrFun (eq_idealToMultiplier_of_apply τ.busbyInl_injective _ _ fun j ↦ by simp) x).symm

/-- Every star homomorphism `τ : A → 𝓜(ℂ, J) ⧸ J` is the Busby invariant of its pullback
extension. -/
@[simp]
theorem busbyInvariant_busbyExtension :
    τ.busbyInl.busbyInvariant (CStarPullback.sndHom (mkStarAlgHom (coeTwoSidedIdeal ℂ J)) τ)
      τ.busbyInl_injective τ.sndHom_busbyExtension_surjective τ.exact_busbyInl_sndHom = τ :=
  Eq.symm <| (eq_busbyInvariant_iff ..).2 <| ext fun x ↦ by
    simpa [idealToMultiplier_busbyInl_apply] using x.condition.symm

end BusbyExtension

/-! ### Reconstruction of an extension from its Busby invariant -/

section Reconstruction

variable (ι : J →⋆ₙₐ[ℂ] E) (π : E →⋆ₙₐ[ℂ] A) (hι : Function.Injective ι)
  (hπ : Function.Surjective π) (hex : Function.Exact ι π)

/-- The star homomorphism `e ↦ (σ e, π e)` from an extension to the pullback extension of its Busby
invariant, where `σ : E → 𝓜(ℂ, J)` is given by multiplication. -/
private def toBusbyExtension : E →⋆ₙₐ[ℂ] (ι.busbyInvariant π hι hπ hex).BusbyExtension :=
  CStarPullback.lift _ _ (ι.idealToMultiplier hι hex.mul_apply_mem_range) π
    (ι.busbyInvariant_comp π hι hπ hex).symm

private theorem toBusbyExtension_bijective :
    Function.Bijective (ι.toBusbyExtension π hι hπ hex) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun e he ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := (hex e).1 (by simpa [toBusbyExtension] using congrArg CStarPullback.snd he)
    have hj : (j : 𝓜(ℂ, J)) = (0 : J) := by
      simpa [toBusbyExtension] using congrArg CStarPullback.fst he
    rw [coe_injective hj, map_zero]
  · obtain ⟨e, he⟩ := hπ x.snd
    have hx : x.fst - ι.idealToMultiplier hι hex.mul_apply_mem_range e ∈
        coeTwoSidedIdeal ℂ J := by
      rw [← eq_zero_iff_mem, map_sub, ← busbyInvariant_apply ι π hι hπ hex, he, sub_eq_zero]
      simpa using x.condition
    obtain ⟨j, hj⟩ := mem_coeTwoSidedIdeal.1 hx
    refine ⟨ι j + e, CStarPullback.ext ?_ ?_⟩
    · simp [toBusbyExtension, hj]
    · simp [toBusbyExtension, he, hex.apply_apply_eq_zero]

/-- **Reconstruction of an extension from its Busby invariant.** An extension `0 → J → E → A → 0` is
isomorphic to the pullback extension of its Busby invariant by `e ↦ (σ e, π e)`, where
`σ : E → 𝓜(ℂ, J)` is given by multiplication. -/
def equivBusbyExtension : E ≃⋆ₐ[ℂ] (ι.busbyInvariant π hι hπ hex).BusbyExtension :=
  StarAlgEquiv.ofBijective (ι.toBusbyExtension π hι hπ hex)
    (ι.toBusbyExtension_bijective π hι hπ hex)

@[simp]
theorem fst_equivBusbyExtension_apply (e : E) :
    (ι.equivBusbyExtension π hι hπ hex e).fst =
      ι.idealToMultiplier hι hex.mul_apply_mem_range e := by
  simp [equivBusbyExtension, toBusbyExtension]

@[simp]
theorem snd_equivBusbyExtension_apply (e : E) :
    (ι.equivBusbyExtension π hι hπ hex e).snd = π e := by
  simp [equivBusbyExtension, toBusbyExtension]

/-- The isomorphism with the pullback extension is the identity on `J`. -/
@[simp]
theorem equivBusbyExtension_apply_map (j : J) :
    ι.equivBusbyExtension π hι hπ hex (ι j) = (ι.busbyInvariant π hι hπ hex).busbyInl j :=
  CStarPullback.ext (by simp) (by simp [hex.apply_apply_eq_zero])

variable {ι π} {E' : Type*} [NonUnitalCStarAlgebra E'] {ι' : J →⋆ₙₐ[ℂ] E'} {π' : E' →⋆ₙₐ[ℂ] A}

/-- **Extensions are classified by their Busby invariants.** Two extensions of `A` by `J` are
isomorphic by an isomorphism that is the identity on `J` and on `A` if and only if their Busby
invariants are equal. -/
theorem exists_starAlgEquiv_iff_busbyInvariant_eq (hι' : Function.Injective ι')
    (hπ' : Function.Surjective π') (hex' : Function.Exact ι' π') :
    (∃ f : E ≃⋆ₐ[ℂ] E', (∀ j, f (ι j) = ι' j) ∧ ∀ e, π' (f e) = π e) ↔
      ι.busbyInvariant π hι hπ hex = ι'.busbyInvariant π' hι' hπ' hex' := by
  constructor
  · rintro ⟨f, hfι, hfπ⟩
    simpa using (busbyInvariant_comp_eq_of_comp_eq hι hπ hex hι' hπ' hex'
      (f := f.toNonUnitalStarAlgHom) (g := .id ℂ A) (ext hfι) (ext hfπ)).symm
  · intro h
    have key (τ) (hτ : ι'.busbyInvariant π' hι' hπ' hex' = τ) :
        ∃ f : τ.BusbyExtension ≃⋆ₐ[ℂ] E', (∀ j, f (τ.busbyInl j) = ι' j) ∧
          ∀ x, π' (f x) = x.snd := by
      subst hτ
      refine ⟨(ι'.equivBusbyExtension π' hι' hπ' hex').symm, fun j ↦ ?_, fun x ↦ ?_⟩
      · rw [← equivBusbyExtension_apply_map, StarAlgEquiv.symm_apply_apply]
      · rw [← snd_equivBusbyExtension_apply ι' π' hι' hπ' hex', StarAlgEquiv.apply_symm_apply]
    obtain ⟨f, hfι, hfπ⟩ := key _ h.symm
    exact ⟨(ι.equivBusbyExtension π hι hπ hex).trans f, fun j ↦ by simp [hfι],
      fun e ↦ by simp [hfπ]⟩

/-! ### Essential and split extensions -/

/-- The **Busby invariant is injective exactly for essential extensions**, those whose ideal
`ker π = ι(J)` meets every nonzero closed ideal of `E`. -/
theorem busbyInvariant_injective_iff :
    Function.Injective (ι.busbyInvariant π hι hπ hex) ↔
      (TwoSidedIdeal.ker π).IsClosedEssential := by
  rw [TwoSidedIdeal.isClosedEssential_iff_annihilator_eq_bot, eq_bot_iff,
    injective_iff_map_eq_zero]
  have hann (e : E) : e ∈ (TwoSidedIdeal.ker π).annihilator ↔
      ι.idealToMultiplier hι hex.mul_apply_mem_range e = 0 := by
    rw [idealToMultiplier_eq_zero_iff, TwoSidedIdeal.mem_annihilator]
    simp only [TwoSidedIdeal.mem_ker, hex _, Set.forall_mem_range]
  constructor
  · intro h e he
    have hσ := (hann e).1 he
    obtain ⟨j, rfl⟩ := (hex e).1 (h (π e) (by rw [busbyInvariant_apply, hσ, map_zero]))
    have hj : (j : 𝓜(ℂ, J)) = (0 : J) := by simpa using hσ
    rw [coe_injective hj, map_zero]
    exact zero_mem _
  · intro h a ha
    obtain ⟨e, rfl⟩ := hπ a
    rw [busbyInvariant_apply, eq_zero_iff_mem, mem_coeTwoSidedIdeal] at ha
    obtain ⟨j, hj⟩ := ha
    have he : e - ι j = 0 := (TwoSidedIdeal.mem_bot _).1 <| h <| (hann _).2 <| by simp [hj]
    rw [sub_eq_zero.1 he, hex.apply_apply_eq_zero]

/-- An extension **splits exactly when its Busby invariant lifts to the multiplier algebra**: there
is a star homomorphism `φ : A → 𝓜(ℂ, J)` whose composite with the quotient map is the Busby
invariant if and only if there is a star homomorphism `s : A → E` with `π ∘ s = id`. -/
theorem busbySplit_busbyInvariant_iff :
    BusbySplit (ι.busbyInvariant π hι hπ hex) ↔ ∃ s : A →⋆ₙₐ[ℂ] E, π.comp s = .id ℂ A := by
  refine Iff.symm ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    refine ⟨(ι.idealToMultiplier hι hex.mul_apply_mem_range).comp s, ?_⟩
    rw [← comp_assoc, ← busbyInvariant_comp ι π hι hπ hex, comp_assoc, hs, comp_id]
  · rintro ⟨φ, hφ⟩
    refine ⟨(ι.equivBusbyExtension π hι hπ hex).symm.toNonUnitalStarAlgHom.comp
      (CStarPullback.lift _ _ φ (.id ℂ A) (by rw [hφ, comp_id])), ext fun a ↦ ?_⟩
    simp [← snd_equivBusbyExtension_apply ι π hι hπ hex]

end Reconstruction

end NonUnitalStarAlgHom
