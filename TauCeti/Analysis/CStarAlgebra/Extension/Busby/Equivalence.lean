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

* `TauCeti.BusbyStrongEquiv`, `TauCeti.BusbyWeakEquiv`: the two relations, with
  `TauCeti.equivalence_busbyStrongEquiv` and `TauCeti.equivalence_busbyWeakEquiv`.
* `TauCeti.BusbyStrongEquiv.busbyWeakEquiv`: strong equivalence implies weak equivalence.
* `TauCeti.CoronaAlgebra.mkUnitary`: the map from unitary multipliers to corona unitaries.
* `NonUnitalStarAlgHom.busbyStrongEquiv_busbyInvariant_iff`: strong equivalence of Busby invariants
  in terms of the extensions.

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

variable (J) in
/-- The homomorphism from the unitary group of the multiplier algebra to that of the corona algebra
induced by the quotient map. -/
def CoronaAlgebra.mkUnitary : unitary 𝓜(ℂ, J) →⋆* unitary (CoronaAlgebra J) :=
  Unitary.map (StarMonoidHom.ofClass (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ J)))

@[simp]
theorem CoronaAlgebra.coe_mkUnitary (u : unitary 𝓜(ℂ, J)) :
    (CoronaAlgebra.mkUnitary J u : CoronaAlgebra J) =
      TwoSidedIdeal.Quotient.mk (coeTwoSidedIdeal ℂ J) (u : 𝓜(ℂ, J)) := by
  simp [CoronaAlgebra.mkUnitary]

/-! ### Strong and weak equivalence -/

/-- **Weak equivalence** of Busby invariants: conjugacy by a unitary of the corona algebra. -/
def BusbyWeakEquiv (τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : Prop :=
  ∃ u : unitary (CoronaAlgebra J), ∀ a, u * τ a * star (u : CoronaAlgebra J) = σ a

/-- **Strong equivalence** of Busby invariants: conjugacy by the image in the corona algebra of a
unitary of the multiplier algebra. -/
def BusbyStrongEquiv (τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : Prop :=
  ∃ u : unitary 𝓜(ℂ, J), ∀ a,
    CoronaAlgebra.mkUnitary J u * τ a * star (CoronaAlgebra.mkUnitary J u : CoronaAlgebra J) = σ a

variable {τ σ ρ : A →⋆ₙₐ[ℂ] CoronaAlgebra J}

theorem busbyWeakEquiv_iff : BusbyWeakEquiv τ σ ↔
    ∃ u : unitary (CoronaAlgebra J), ∀ a, u * τ a * star (u : CoronaAlgebra J) = σ a :=
  Iff.rfl

theorem busbyStrongEquiv_iff : BusbyStrongEquiv τ σ ↔ ∃ u : unitary 𝓜(ℂ, J), ∀ a,
    CoronaAlgebra.mkUnitary J u * τ a * star (CoronaAlgebra.mkUnitary J u : CoronaAlgebra J) =
      σ a :=
  Iff.rfl

/-- Strongly equivalent Busby invariants are weakly equivalent. -/
theorem BusbyStrongEquiv.busbyWeakEquiv (h : BusbyStrongEquiv τ σ) : BusbyWeakEquiv τ σ :=
  let ⟨u, hu⟩ := h
  ⟨CoronaAlgebra.mkUnitary J u, hu⟩

/-- Conjugacy under a group of unitaries is an equivalence relation. -/
private theorem equivalence_conj {G : Type*} [Group G] (f : G →* unitary (CoronaAlgebra J)) :
    Equivalence fun τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J ↦
      ∃ g, ∀ a, f g * τ a * star (f g : CoronaAlgebra J) = σ a where
  refl τ := ⟨1, fun a ↦ by simp⟩
  symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, fun a ↦ by
    rw [← hg, ← Unitary.conjStarAlgAut_apply (S := ℂ), ← Unitary.conjStarAlgAut_apply (S := ℂ),
      ← StarAlgEquiv.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
      StarAlgEquiv.one_apply]⟩
  trans := fun ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨h * g, fun a ↦ by simp [← hh, ← hg, mul_assoc]⟩

/-- Strong equivalence of Busby invariants is an equivalence relation. -/
theorem equivalence_busbyStrongEquiv :
    Equivalence (BusbyStrongEquiv : (A →⋆ₙₐ[ℂ] CoronaAlgebra J) → _ → Prop) :=
  equivalence_conj (CoronaAlgebra.mkUnitary J).toMonoidHom

/-- Weak equivalence of Busby invariants is an equivalence relation. -/
theorem equivalence_busbyWeakEquiv :
    Equivalence (BusbyWeakEquiv : (A →⋆ₙₐ[ℂ] CoronaAlgebra J) → _ → Prop) :=
  equivalence_conj (MonoidHom.id _)

namespace BusbyStrongEquiv

@[refl, simp]
theorem refl (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : BusbyStrongEquiv τ τ :=
  equivalence_busbyStrongEquiv.refl τ

@[symm]
theorem symm (h : BusbyStrongEquiv τ σ) : BusbyStrongEquiv σ τ :=
  equivalence_busbyStrongEquiv.symm h

@[trans]
theorem trans (h : BusbyStrongEquiv τ σ) (h' : BusbyStrongEquiv σ ρ) : BusbyStrongEquiv τ ρ :=
  equivalence_busbyStrongEquiv.trans h h'

end BusbyStrongEquiv

namespace BusbyWeakEquiv

@[refl, simp]
theorem refl (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : BusbyWeakEquiv τ τ :=
  equivalence_busbyWeakEquiv.refl τ

@[symm]
theorem symm (h : BusbyWeakEquiv τ σ) : BusbyWeakEquiv σ τ :=
  equivalence_busbyWeakEquiv.symm h

@[trans]
theorem trans (h : BusbyWeakEquiv τ σ) (h' : BusbyWeakEquiv σ ρ) : BusbyWeakEquiv τ ρ :=
  equivalence_busbyWeakEquiv.trans h h'

/-- Weak equivalence preserves unitality. -/
theorem map_one_iff {A : Type*} [CStarAlgebra A] {τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J}
    (h : BusbyWeakEquiv τ σ) : τ 1 = 1 ↔ σ 1 = 1 := by
  obtain ⟨u, hu⟩ := h
  rw [← hu, ← Unitary.conjStarAlgAut_apply (S := ℂ), map_eq_one_iff _ (EquivLike.injective _)]

end BusbyWeakEquiv

end TauCeti

namespace NonUnitalStarAlgHom

open TauCeti

variable {J E E' A : Type*} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E]
  [NonUnitalCStarAlgebra E'] [NonUnitalCStarAlgebra A] {ι : J →⋆ₙₐ[ℂ] E} {π : E →⋆ₙₐ[ℂ] A}
  {ι' : J →⋆ₙₐ[ℂ] E'} {π' : E' →⋆ₙₐ[ℂ] A}

/-- Precomposing the inclusion of the ideal with an automorphism of the ideal does not affect
exactness. -/
private theorem exact_comp_starAlgEquiv (hex : Function.Exact ι π) (e : J ≃⋆ₐ[ℂ] J) :
    Function.Exact (ι.comp e.toNonUnitalStarAlgHom) π := fun x ↦ by
  rw [hex x, coe_comp]
  exact Set.ext_iff.1 (e.surjective.range_comp ι).symm x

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
  set m := ι.idealToMultiplier hι (mul_apply_mem_range_of_exact hex) e with hm
  have huu : (u : 𝓜(ℂ, J)) * star (u : 𝓜(ℂ, J)) = 1 := Unitary.mul_star_self_of_mem u.property
  have key (j : J) : conjStarAlgAut u ((star (u : 𝓜(ℂ, J)) * m * u).fst j) =
      m.fst (conjStarAlgAut u j) := by
    apply coe_injective (𝕜 := ℂ)
    simp only [coe_conjStarAlgAut_apply, ← mul_coe_eq_coe_fst, ← mul_assoc]
    rw [huu, one_mul]
  have hσ : star (u : 𝓜(ℂ, J)) * m * u = (ι.comp (conjStarAlgAut u).toNonUnitalStarAlgHom
      |>.idealToMultiplier hι' (mul_apply_mem_range_of_exact hex')) e :=
    (eq_idealToMultiplier_iff hι' _).2 fun j ↦ by
      rw [comp_apply, comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
        StarAlgEquiv.toNonUnitalStarAlgHom_apply, key, hm, map_idealToMultiplier_fst]
  rw [busbyInvariant_apply, busbyInvariant_apply, ← hσ, map_mul, map_mul, mk_star,
    CoronaAlgebra.coe_mkUnitary]

/-- **Strong equivalence in terms of extensions.** The Busby invariants of two extensions of `A` by
`J` are strongly equivalent if and only if there is an isomorphism of the extensions which is the
identity on `A` and conjugation by a unitary multiplier on `J`. -/
theorem busbyStrongEquiv_busbyInvariant_iff (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (hex : Function.Exact ι π) (hι' : Function.Injective ι')
    (hπ' : Function.Surjective π') (hex' : Function.Exact ι' π') :
    BusbyStrongEquiv (ι.busbyInvariant π hι hπ hex) (ι'.busbyInvariant π' hι' hπ' hex') ↔
      ∃ (u : unitary 𝓜(ℂ, J)) (f : E ≃⋆ₐ[ℂ] E'),
        (∀ j, f (ι j) = ι' (conjStarAlgAut u j)) ∧ ∀ e, π' (f e) = π e := by
  rw [busbyStrongEquiv_iff]
  refine exists_congr fun u ↦ ?_
  have hu : Function.Injective (ι'.comp (conjStarAlgAut u).toNonUnitalStarAlgHom) :=
    hι'.comp (conjStarAlgAut u).injective
  refine Iff.trans ?_ (exists_starAlgEquiv_iff_busbyInvariant_eq hι hπ hex hu hπ'
    (exact_comp_starAlgEquiv hex' _)).symm
  rw [DFunLike.ext_iff]
  refine forall_congr' fun a ↦ ?_
  rw [busbyInvariant_comp_conjStarAlgAut hι' hπ' hex' u,
    ← Unitary.conjStarAlgAut_apply (S := ℂ), ← Unitary.conjStarAlgAut_symm_apply (S := ℂ)]
  exact (StarAlgEquiv.eq_symm_apply _).symm

end NonUnitalStarAlgHom
