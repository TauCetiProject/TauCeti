/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Extension.Busby.Basic

/-!
# Strong and weak equivalence of Busby invariants

Let `J` and `A` be C⋆-algebras. Star homomorphisms `τ : A → 𝓜(ℂ, J) ⧸ J` into the corona algebra are
the Busby invariants of the extensions of `A` by `J`. Besides equality, which means isomorphism of
extensions over `J` and `A`, there are two coarser relations:

* *strong equivalence*, conjugacy by the image of a unitary of the multiplier algebra `𝓜(ℂ, J)`. It
  means that the extensions are isomorphic by an isomorphism over `A` that restricts to conjugation
  by a unitary multiplier on `J`;
* *weak equivalence*, conjugacy by a unitary of the corona algebra. Such a unitary need not be the
  image of a unitary multiplier.

## Main declarations

* `TauCeti.BusbyStronglyEquivalent`, `TauCeti.BusbyWeaklyEquivalent`: the two relations, with
  `TauCeti.equivalence_busbyStronglyEquivalent` and `TauCeti.equivalence_busbyWeaklyEquivalent`.
* `TauCeti.BusbyStronglyEquivalent.busbyWeaklyEquivalent`: strong equivalence implies weak
  equivalence.
* `TauCeti.BusbyStronglyEquivalent.busbySplit_iff`: strong equivalence preserves splitness.
* `NonUnitalStarAlgHom.busbyStronglyEquivalent_busbyInvariant_iff`: strong equivalence of Busby
  invariants in terms of the extensions.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Section 15.4.
-/

public section

noncomputable section

open DoubleCentralizer TwoSidedIdeal.Quotient
open scoped MultiplierAlgebra

namespace TauCeti

variable {J A : Type*} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]

/-! ### Strong and weak equivalence -/

/-- **Weak equivalence** of Busby invariants: conjugacy by a unitary of the corona algebra. -/
def BusbyWeaklyEquivalent (τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : Prop :=
  ∃ u : unitary (CoronaAlgebra J), ∀ a, u * τ a * star (u : CoronaAlgebra J) = σ a

/-- **Strong equivalence** of Busby invariants: conjugacy by the image in the corona algebra of a
unitary of the multiplier algebra. -/
def BusbyStronglyEquivalent (τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : Prop :=
  ∃ u : unitary 𝓜(ℂ, J), ∀ a,
    CoronaAlgebra.mkUnitary J u * τ a * star (CoronaAlgebra.mkUnitary J u : CoronaAlgebra J) = σ a

variable {τ σ ρ : A →⋆ₙₐ[ℂ] CoronaAlgebra J}

theorem busbyWeaklyEquivalent_iff : BusbyWeaklyEquivalent τ σ ↔
    ∃ u : unitary (CoronaAlgebra J), ∀ a, u * τ a * star (u : CoronaAlgebra J) = σ a :=
  Iff.rfl

theorem busbyStronglyEquivalent_iff : BusbyStronglyEquivalent τ σ ↔ ∃ u : unitary 𝓜(ℂ, J), ∀ a,
    CoronaAlgebra.mkUnitary J u * τ a * star (CoronaAlgebra.mkUnitary J u : CoronaAlgebra J) =
      σ a :=
  Iff.rfl

/-- Strongly equivalent Busby invariants are weakly equivalent. -/
theorem BusbyStronglyEquivalent.busbyWeaklyEquivalent (h : BusbyStronglyEquivalent τ σ) :
    BusbyWeaklyEquivalent τ σ :=
  let ⟨u, hu⟩ := h
  ⟨CoronaAlgebra.mkUnitary J u, hu⟩

/-- Conjugacy under a group of unitaries is an equivalence relation. -/
private theorem equivalence_conj {G : Type*} [Group G] (f : G →* unitary (CoronaAlgebra J)) :
    Equivalence fun τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J ↦
      ∃ g, ∀ a, f g * τ a * star (f g : CoronaAlgebra J) = σ a where
  refl τ := ⟨1, fun a ↦ by simp⟩
  symm {τ σ} := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, fun a ↦ by
    have h : (Unitary.conjStarAlgAut ℂ _ (f g)).symm (σ a) = τ a :=
      (StarAlgEquiv.symm_apply_eq _).2 (by simp [hg])
    simpa [← Unitary.star_eq_inv] using h⟩
  trans := fun ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨h * g, fun a ↦ by simp [← hh, ← hg, mul_assoc]⟩

/-- Strong equivalence of Busby invariants is an equivalence relation. -/
theorem equivalence_busbyStronglyEquivalent :
    Equivalence (BusbyStronglyEquivalent : (A →⋆ₙₐ[ℂ] CoronaAlgebra J) → _ → Prop) :=
  equivalence_conj (CoronaAlgebra.mkUnitary J).toMonoidHom

/-- Weak equivalence of Busby invariants is an equivalence relation. -/
theorem equivalence_busbyWeaklyEquivalent :
    Equivalence (BusbyWeaklyEquivalent : (A →⋆ₙₐ[ℂ] CoronaAlgebra J) → _ → Prop) :=
  equivalence_conj (MonoidHom.id _)

namespace BusbyStronglyEquivalent

@[refl, simp]
theorem refl (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : BusbyStronglyEquivalent τ τ :=
  equivalence_busbyStronglyEquivalent.refl τ

@[symm]
theorem symm (h : BusbyStronglyEquivalent τ σ) : BusbyStronglyEquivalent σ τ :=
  equivalence_busbyStronglyEquivalent.symm h

@[trans]
theorem trans (h : BusbyStronglyEquivalent τ σ) (h' : BusbyStronglyEquivalent σ ρ) :
    BusbyStronglyEquivalent τ ρ :=
  equivalence_busbyStronglyEquivalent.trans h h'

/-- Strong equivalence is preserved by restriction along star homomorphisms, that is by pullbacks
of extensions. -/
theorem comp {A' : Type*} [NonUnitalCStarAlgebra A'] (h : BusbyStronglyEquivalent τ σ)
    (f : A' →⋆ₙₐ[ℂ] A) : BusbyStronglyEquivalent (τ.comp f) (σ.comp f) :=
  let ⟨u, hu⟩ := h
  ⟨u, fun a ↦ hu (f a)⟩

/-- Strong equivalence preserves splitness. -/
theorem busbySplit (h : BusbyStronglyEquivalent τ σ) (hτ : BusbySplit τ) : BusbySplit σ := by
  -- Conjugate the lift by the unitary multiplier.
  obtain ⟨u, hu⟩ := h
  obtain ⟨φ, rfl⟩ := busbySplit_iff.1 hτ
  exact busbySplit_iff.2 ⟨(Unitary.conjStarAlgAut ℂ _ u).toNonUnitalStarAlgHom.comp φ,
    NonUnitalStarAlgHom.ext fun a ↦ by simp [← hu, Unitary.conjStarAlgAut_apply]⟩

theorem busbySplit_iff (h : BusbyStronglyEquivalent τ σ) : BusbySplit τ ↔ BusbySplit σ :=
  ⟨h.busbySplit, h.symm.busbySplit⟩

end BusbyStronglyEquivalent

namespace BusbyWeaklyEquivalent

@[refl, simp]
theorem refl (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : BusbyWeaklyEquivalent τ τ :=
  equivalence_busbyWeaklyEquivalent.refl τ

@[symm]
theorem symm (h : BusbyWeaklyEquivalent τ σ) : BusbyWeaklyEquivalent σ τ :=
  equivalence_busbyWeaklyEquivalent.symm h

@[trans]
theorem trans (h : BusbyWeaklyEquivalent τ σ) (h' : BusbyWeaklyEquivalent σ ρ) :
    BusbyWeaklyEquivalent τ ρ :=
  equivalence_busbyWeaklyEquivalent.trans h h'

/-- Weak equivalence is preserved by restriction along star homomorphisms, that is by pullbacks of
extensions. -/
theorem comp {A' : Type*} [NonUnitalCStarAlgebra A'] (h : BusbyWeaklyEquivalent τ σ)
    (f : A' →⋆ₙₐ[ℂ] A) : BusbyWeaklyEquivalent (τ.comp f) (σ.comp f) :=
  let ⟨u, hu⟩ := h
  ⟨u, fun a ↦ hu (f a)⟩

/-- Weak equivalence preserves unitality. -/
theorem map_one_iff {A : Type*} [CStarAlgebra A] {τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J}
    (h : BusbyWeaklyEquivalent τ σ) : τ 1 = 1 ↔ σ 1 = 1 := by
  obtain ⟨u, hu⟩ := h
  rw [← hu, ← Unitary.conjStarAlgAut_apply (S := ℂ), map_eq_one_iff _ (EquivLike.injective _)]

end BusbyWeaklyEquivalent

end TauCeti

namespace NonUnitalStarAlgHom

open TauCeti

variable {J E E' A : Type*} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E]
  [NonUnitalCStarAlgebra E'] [NonUnitalCStarAlgebra A] {ι : J →⋆ₙₐ[ℂ] E} {π : E →⋆ₙₐ[ℂ] A}
  {ι' : J →⋆ₙₐ[ℂ] E'} {π' : E' →⋆ₙₐ[ℂ] A}

/-- If the inclusion of the ideal is precomposed with conjugation by a unitary multiplier `u`, the
Busby invariant is conjugated by the image of `u⋆` in the corona algebra. -/
theorem busbyInvariant_comp_conjStarAlgAut (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (hex : Function.Exact ι π) (u : unitary 𝓜(ℂ, J))
    (hι' : Function.Injective (ι.comp (conjStarAlgAut u).toNonUnitalStarAlgHom))
    (hex' : Function.Exact (ι.comp (conjStarAlgAut u).toNonUnitalStarAlgHom) π) (a : A) :
    (ι.comp (conjStarAlgAut u).toNonUnitalStarAlgHom).busbyInvariant π hι' hπ hex' a =
      star (CoronaAlgebra.mkUnitary J u : CoronaAlgebra J) * ι.busbyInvariant π hι hπ hex a *
        CoronaAlgebra.mkUnitary J u := by
  obtain ⟨e, rfl⟩ := hπ a
  set m := ι.idealToMultiplier hι hex.mul_apply_mem_range e with hm
  have huu : (u : 𝓜(ℂ, J)) * star (u : 𝓜(ℂ, J)) = 1 := Unitary.mul_star_self_of_mem u.property
  have key (j : J) : conjStarAlgAut u ((star (u : 𝓜(ℂ, J)) * m * u).fst j) =
      m.fst (conjStarAlgAut u j) := by
    apply coe_injective (𝕜 := ℂ)
    simp only [coe_conjStarAlgAut_apply, ← mul_coe_eq_coe_fst, ← mul_assoc]
    rw [huu, one_mul]
  have hσ : star (u : 𝓜(ℂ, J)) * m * u = (ι.comp (conjStarAlgAut u).toNonUnitalStarAlgHom
      |>.idealToMultiplier hι' hex'.mul_apply_mem_range) e :=
    (eq_idealToMultiplier_iff hι' _).2 fun j ↦ by
      simp only [comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply]
      rw [key, hm, map_idealToMultiplier_fst]
  rw [busbyInvariant_apply, busbyInvariant_apply, ← hσ, map_mul, map_mul, mk_star,
    CoronaAlgebra.coe_mkUnitary]

/-- **Strong equivalence in terms of extensions.** The Busby invariants of two extensions of `A` by
`J` are strongly equivalent if and only if there is an isomorphism of the extensions which is the
identity on `A` and conjugation by a unitary multiplier on `J`. -/
theorem busbyStronglyEquivalent_busbyInvariant_iff (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (hex : Function.Exact ι π) (hι' : Function.Injective ι')
    (hπ' : Function.Surjective π') (hex' : Function.Exact ι' π') :
    BusbyStronglyEquivalent (ι.busbyInvariant π hι hπ hex) (ι'.busbyInvariant π' hι' hπ' hex') ↔
      ∃ (u : unitary 𝓜(ℂ, J)) (f : E ≃⋆ₐ[ℂ] E'),
        (∀ j, f (ι j) = ι' (conjStarAlgAut u j)) ∧ ∀ e, π' (f e) = π e := by
  rw [busbyStronglyEquivalent_iff]
  refine exists_congr fun u ↦ ?_
  have hu : Function.Injective (ι'.comp (conjStarAlgAut u).toNonUnitalStarAlgHom) :=
    hι'.comp (conjStarAlgAut u).injective
  have hexu : Function.Exact (ι'.comp (conjStarAlgAut u).toNonUnitalStarAlgHom) π' := fun x ↦ by
    simp only [hex' x, Set.mem_range, comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply]
    exact (conjStarAlgAut u).surjective.exists
  refine Iff.trans ?_ (exists_starAlgEquiv_iff_busbyInvariant_eq hι hπ hex hu hπ' hexu).symm
  rw [DFunLike.ext_iff]
  refine forall_congr' fun a ↦ ?_
  rw [busbyInvariant_comp_conjStarAlgAut hι' hπ' hex' u,
    ← Unitary.conjStarAlgAut_apply (S := ℂ), ← Unitary.conjStarAlgAut_symm_apply (S := ℂ)]
  exact (StarAlgEquiv.eq_symm_apply _).symm

end NonUnitalStarAlgHom
