/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CentralSimple.MaximalEtale.Basic
public import TauCeti.FieldTheory.Galois.GaloisSet.Basic
import TauCeti.Algebra.CentralSimple.ReducedCharpoly.Separable
import TauCeti.FieldTheory.Galois.GaloisSet.Etale
import TauCeti.RingTheory.Etale.Field
import TauCeti.RingTheory.Etale.Splitting

/-!
# Representatives of the conjugacy classes of maximal étale subalgebras

Let `A` be a central simple algebra of degree `n` over a field `K`. A set `S` of maximal étale
subalgebras of `A` is a *transversal* (`Subalgebra.IsMaximalEtaleTransversal`) if each maximal étale
subalgebra is conjugate, by a unit of `A`, to exactly one member of `S`. In other words, `S`
represents the conjugacy classes of maximal tori of `Aˣ`. A transversal also sorts the elements of
`A` with separable reduced characteristic polynomial: each of them is conjugate into exactly one
member of `S`.

Maximal étale subalgebras are conjugate exactly when they are isomorphic, and isomorphism classes of
étale algebras of degree `n` are relabelling orbits of Galois sets of size `n`. So if there are
finitely many labelled Galois sets of size `n` over `K`, then every transversal is finite.

## Main definitions

* `Subalgebra.IsMaximalEtaleTransversal`: a set of representatives of the conjugacy classes of
  maximal étale subalgebras.

## Main results

* `Subalgebra.exists_isMaximalEtaleTransversal`: a transversal exists.
* `Subalgebra.IsMaximalEtaleTransversal.finite`: a transversal is finite if `GaloisSet K (deg K A)`
  is finite.
* `Subalgebra.IsMaximalEtaleTransversal.existsUnique_smul_mem`: an element with separable reduced
  characteristic polynomial is conjugate into exactly one member of a transversal.
-/

public section

open Module TauCeti TauCeti.Algebra

open scoped IsMulCommutative

namespace Subalgebra

section Def

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- A set `S` of subalgebras of a central simple algebra `A` is a **transversal** for the maximal
étale subalgebras if its members are maximal étale and every maximal étale subalgebra is conjugate,
by a unit of `A`, to exactly one of them. -/
structure IsMaximalEtaleTransversal (S : Set (Subalgebra K A)) : Prop where
  /-- The members of the set are maximal étale. -/
  isMaximalEtale : ∀ E ∈ S, E.IsMaximalEtale
  /-- Every maximal étale subalgebra is conjugate to exactly one member of the set. -/
  existsUnique_map_eq : ∀ E : Subalgebra K A, E.IsMaximalEtale →
    ∃! F, F ∈ S ∧ ∃ u : ConjAct Aˣ, F.map (MulSemiringAction.toAlgHom K A u) = E

private theorem mem_map_conj_iff {u : ConjAct Aˣ} {E : Subalgebra K A} {x : A} :
    x ∈ E.map (MulSemiringAction.toAlgHom K A u) ↔ u⁻¹ • x ∈ E := by
  simp [mem_map, ← eq_inv_smul_iff]

variable (K A) in
/-- The maximal étale subalgebras have a transversal. -/
theorem exists_isMaximalEtaleTransversal :
    ∃ S : Set (Subalgebra K A), IsMaximalEtaleTransversal S := by
  let r : Setoid {E : Subalgebra K A // E.IsMaximalEtale} :=
    { r E F := ∃ u : ConjAct Aˣ, E.val.map (MulSemiringAction.toAlgHom K A u) = F.val
      iseqv := by
        refine ⟨fun E ↦ ⟨1, ?_⟩, fun {E F} ⟨u, hu⟩ ↦ ⟨u⁻¹, ?_⟩,
          fun {E F G} ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨v * u, ?_⟩⟩
        · exact ext fun x ↦ by simp
        · exact ext fun x ↦ by simp [← hu]
        · exact ext fun x ↦ by simp [← hv, ← hu, mul_smul] }
  have hconj (ω : Quotient r) (E : {E : Subalgebra K A // E.IsMaximalEtale}) :
      (∃ u : ConjAct Aˣ, ω.out.val.map (MulSemiringAction.toAlgHom K A u) = E.val) ↔
        ω = ⟦E⟧ :=
    (Quotient.out_eq ω ▸ Quotient.eq (r := r) (x := ω.out) (y := E)).symm
  refine ⟨Set.range fun ω : Quotient r ↦ ω.out.val, ?_, fun E hE ↦
    ⟨_, ⟨⟨⟦⟨E, hE⟩⟧, rfl⟩, (hconj _ ⟨E, hE⟩).2 rfl⟩, ?_⟩⟩
  · rintro _ ⟨ω, rfl⟩
    exact ω.out.property
  · rintro _ ⟨⟨ω, rfl⟩, hω⟩
    rw [(hconj ω ⟨E, hE⟩).1 hω]

variable (K A) in
/-- To a maximal étale subalgebra one can attach a relabelling orbit of Galois sets that determines
the subalgebra up to isomorphism. -/
private theorem exists_orbit_forall_nonempty_algEquiv [FiniteDimensional K A] :
    ∃ Φ : {E : Subalgebra K A // E.IsMaximalEtale} →
        MulAction.orbitRel.Quotient (Equiv.Perm (Fin (deg K A))) (GaloisSet K (deg K A)),
      ∀ E F, Φ E = Φ F → Nonempty (F.val ≃ₐ[K] E.val) := by
  have (E : {E : Subalgebra K A // E.IsMaximalEtale}) := E.property.isMulCommutative
  have (E : {E : Subalgebra K A // E.IsMaximalEtale}) : Algebra.Etale K E.val :=
    have := E.property.isSeparable
    .of_isSeparable K E.val
  have hℓ (E : {E : Subalgebra K A // E.IsMaximalEtale}) :
      Nonempty (Fin (deg K A) ≃ (E.val →ₐ[K] SeparableClosure K)) :=
    ⟨(Finite.equivFinOfCardEq
      ((Algebra.Etale.card_algHom_eq_finrank K E.val _).trans E.property.finrank_eq)).symm⟩
  refine ⟨fun E ↦ Quotient.mk'' (GaloisSet.ofAlgebra E.val (hℓ E).some), fun E F h ↦ ?_⟩
  rwa [Quotient.eq'', MulAction.orbitRel_apply, GaloisSet.ofAlgebra_mem_orbit_ofAlgebra_iff] at h

end Def

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A]

namespace IsMaximalEtaleTransversal

variable {S : Set (Subalgebra K A)}

/-- Isomorphic members of a transversal are equal. -/
theorem eq_of_nonempty_algEquiv (hS : IsMaximalEtaleTransversal S) {E F : Subalgebra K A}
    (hE : E ∈ S) (hF : F ∈ S) (h : Nonempty (E ≃ₐ[K] F)) : E = F :=
  have hF' := hS.isMaximalEtale F hF
  (hS.existsUnique_map_eq F hF').unique
    ⟨hE, (hS.isMaximalEtale E hE).nonempty_algEquiv_iff.1 h⟩
    ⟨hF, hF'.nonempty_algEquiv_iff.1 ⟨.refl⟩⟩

/-- **Finitely many conjugacy classes of maximal étale subalgebras.** If there are finitely many
labelled Galois sets of size `deg K A` over `K`, then every transversal for the maximal étale
subalgebras of `A` is finite. -/
protected theorem finite [Finite (GaloisSet K (deg K A))] (hS : IsMaximalEtaleTransversal S) :
    S.Finite := by
  obtain ⟨Φ, hΦ⟩ := exists_orbit_forall_nonempty_algEquiv K A
  exact Finite.of_injective (fun E : S ↦ Φ ⟨E, hS.isMaximalEtale E E.property⟩) fun E F h ↦
    Subtype.ext (hS.eq_of_nonempty_algEquiv F.property E.property (hΦ _ _ h)).symm

/-- An element of a central simple algebra `A` with separable reduced characteristic polynomial is
conjugate, by a unit of `A`, to an element of exactly one member of a transversal. -/
theorem existsUnique_smul_mem (hS : IsMaximalEtaleTransversal S) {a : A}
    (ha : (reducedCharpoly K A a).Separable) : ∃! F, F ∈ S ∧ ∃ u : ConjAct Aˣ, u • a ∈ F := by
  -- `u • a` lies in `F` exactly when `u⁻¹` conjugates `F` to `K[a]`.
  refine (existsUnique_congr fun F ↦ and_congr_right fun hF ↦ ?_).1
    (hS.existsUnique_map_eq _ (isMaximalEtale_adjoin_singleton ha))
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u⁻¹, mem_map_conj_iff.1 (hu ▸ Algebra.self_mem_adjoin_singleton K a)⟩
  · rintro ⟨u, hu⟩
    exact ⟨u⁻¹, ((hS.isMaximalEtale F hF).map
      (MulSemiringAction.toAlgEquiv K A u⁻¹)).eq_adjoin_singleton
      (mem_map_conj_iff.2 (by rwa [inv_inv])) ha⟩

end IsMaximalEtaleTransversal

end Subalgebra
