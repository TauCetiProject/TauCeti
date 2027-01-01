/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.FieldTheory.Separable
public import TauCeti.Algebra.CentralSimple.ReducedCharpoly
import TauCeti.Algebra.CentralSimple.MaximalEtale.Embedding
import TauCeti.Algebra.CentralSimple.ReducedCharpoly.Separable
import TauCeti.FieldTheory.Separable.Adjoin
import TauCeti.RingTheory.Adjoin.Polynomial.Basic

/-!
# Maximal étale subalgebras of a central simple algebra

Let `A` be a central simple algebra of degree `n` over a field `K`. This file studies the
commutative separable subalgebras `E` of `A` of dimension `n`, the *maximal étale subalgebras*
(`Subalgebra.IsMaximalEtale`). Their groups of units are the groups of rational points of the
maximal tori of the reductive group `Aˣ`, for example of `GL_n` and of the unit group of a
quaternion algebra.

Such an `E` is its own centralizer, hence maximal among all commutative subalgebras. Two maximal
étale subalgebras are conjugate by a unit of `A` exactly when they are isomorphic as `K`-algebras,
so the classification of maximal tori of `Aˣ` up to conjugacy is that of the étale algebras of
degree `n` that embed into `A`.

If the reduced characteristic polynomial of `a : A` is separable, then `K[a]` is a maximal étale
subalgebra, and it is the only one that contains `a`. Since such elements exist, every central
simple algebra has a maximal étale subalgebra. For a division algebra this is the existence of a
separable maximal subfield (`TauCeti.Algebra.exists_subalgebra_isField_isSeparable_finrank_eq_deg`).

## Main definitions

* `Subalgebra.IsMaximalEtale`: a commutative separable subalgebra of dimension `deg K A`.

## Main results

* `Subalgebra.IsMaximalEtale.centralizer_eq`: a maximal étale subalgebra is its own centralizer.
* `Subalgebra.IsMaximalEtale.nonempty_algEquiv_iff`: two maximal étale subalgebras are isomorphic
  exactly when they are conjugate.
* `Subalgebra.isMaximalEtale_adjoin_singleton`: `K[a]` is maximal étale if the reduced
  characteristic polynomial of `a` is separable.
* `Subalgebra.IsMaximalEtale.eq_adjoin_singleton`: then `K[a]` is the only maximal étale subalgebra
  that contains `a`.
* `Subalgebra.exists_isMaximalEtale`: existence of a maximal étale subalgebra.
-/

public section

open Module TauCeti.Algebra

open scoped IsMulCommutative

namespace Subalgebra

section Def

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- A **maximal étale subalgebra** of a central simple algebra `A` over a field `K`: a commutative
separable subalgebra whose dimension is the degree of `A`, the largest dimension possible. -/
structure IsMaximalEtale (E : Subalgebra K A) : Prop where
  /-- The subalgebra is commutative. -/
  isMulCommutative : IsMulCommutative E
  /-- The subalgebra is separable over the base field. -/
  isSeparable : Algebra.IsSeparable K E
  /-- The dimension of the subalgebra is the degree of the ambient algebra. -/
  finrank_eq : finrank K E = deg K A

/-- The image of a maximal étale subalgebra under an isomorphism of algebras is maximal étale. -/
theorem IsMaximalEtale.map {B : Type*} [Ring B] [Algebra K B] {E : Subalgebra K A}
    (h : E.IsMaximalEtale) (f : A ≃ₐ[K] B) : (E.map f.toAlgHom).IsMaximalEtale := by
  have := h.isMulCommutative
  have := h.isSeparable
  let e : E ≃ₐ[K] E.map f.toAlgHom := E.equivMapOfInjective f.toAlgHom f.injective
  exact ⟨⟨⟨fun x y ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩,
    AlgEquiv.Algebra.isSeparable e, by
      rw [← e.toLinearEquiv.finrank_eq, h.finrank_eq, deg_eq_of_algEquiv f]⟩

/-- A maximal étale subalgebra is reduced. -/
theorem IsMaximalEtale.isReduced {E : Subalgebra K A} (h : E.IsMaximalEtale) : IsReduced E := by
  have := h.isMulCommutative
  have := h.isSeparable
  refine ⟨fun x ⟨k, hk⟩ ↦ ?_⟩
  -- The minimal polynomial of `x` is squarefree and divides `X ^ k`, so it divides `X`.
  have hsq := (Algebra.IsSeparable.isSeparable K x).squarefree
  have hdvd : minpoly K x ∣ Polynomial.X :=
    hsq.isRadical k _ (minpoly.dvd K x (by simpa using hk))
  simpa using Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval K x)

end Def

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A] {E F : Subalgebra K A}

/-- A maximal étale subalgebra is its own centralizer. -/
theorem IsMaximalEtale.centralizer_eq (h : E.IsMaximalEtale) :
    centralizer K (E : Set A) = E := by
  have := h.isMulCommutative
  have := h.isReduced
  refine le_antisymm (fun a ha ↦ ?_) fun a ha ↦
    (mem_centralizer_iff K).2 fun b hb ↦ setLike_mul_comm hb ha
  simpa using mem_range_of_forall_commute h.finrank_eq (f := E.val) Subtype.val_injective
    fun x ↦ ((mem_centralizer_iff K).1 ha x x.property).symm

/-- A maximal étale subalgebra is maximal among all commutative subalgebras, reduced or not. -/
theorem IsMaximalEtale.eq_of_le (h : E.IsMaximalEtale) [IsMulCommutative F] (hEF : E ≤ F) :
    E = F :=
  le_antisymm hEF fun _ ha ↦ h.centralizer_eq ▸
    (mem_centralizer_iff K).2 fun _ hb ↦ setLike_mul_comm (hEF hb) ha

/-- **Isomorphic maximal étale subalgebras are conjugate.** A maximal étale subalgebra of a central
simple algebra `A` is isomorphic to another subalgebra exactly when a unit of `A` conjugates the
first to the second. -/
theorem IsMaximalEtale.nonempty_algEquiv_iff (hE : E.IsMaximalEtale) :
    Nonempty (E ≃ₐ[K] F) ↔
      ∃ u : ConjAct Aˣ, E.map (MulSemiringAction.toAlgHom K A u) = F := by
  constructor
  · rintro ⟨e⟩
    have := hE.isMulCommutative
    have := hE.isReduced
    obtain ⟨u, hu⟩ := exists_units_conj_of_finrank_eq_deg hE.finrank_eq (f := E.val)
      (g := F.val.comp e.toAlgHom) Subtype.val_injective (Subtype.val_injective.comp e.injective)
    have hu (x : E) : ConjAct.toConjAct u • (x : A) = e x := by
      rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]
      exact (hu x).symm
    refine ⟨ConjAct.toConjAct u, ext fun x ↦ ?_⟩
    simp only [mem_map, MulSemiringAction.toAlgHom_apply]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hu ⟨y, hy⟩ ▸ (e ⟨y, hy⟩).property,
      fun hx ↦ ⟨e.symm ⟨x, hx⟩, (e.symm ⟨x, hx⟩).property, by simp [hu]⟩⟩
  · rintro ⟨u, rfl⟩
    exact ⟨E.equivMapOfInjective _ (MulAction.injective u)⟩

/-- If the reduced characteristic polynomial of `a` is separable, then `K[a]` is a maximal étale
subalgebra. -/
theorem isMaximalEtale_adjoin_singleton {a : A} (h : (reducedCharpoly K A a).Separable) :
    (Algebra.adjoin K {a}).IsMaximalEtale := by
  have hmin := minpoly_eq_reducedCharpoly h.squarefree
  refine ⟨Algebra.isMulCommutative_adjoin K (Set.pairwise_singleton _ _),
    isSeparable_adjoin_singleton_iff.2 (by rwa [IsSeparable, hmin]), ?_⟩
  rw [finrank_adjoin_singleton_eq_natDegree_minpoly (.of_finite K a), hmin,
    natDegree_reducedCharpoly]

/-- If the reduced characteristic polynomial of `a` is separable, then `K[a]` is the only maximal
étale subalgebra that contains `a`. -/
theorem IsMaximalEtale.eq_adjoin_singleton (hE : E.IsMaximalEtale) {a : A} (ha : a ∈ E)
    (h : (reducedCharpoly K A a).Separable) : E = Algebra.adjoin K {a} :=
  have := hE.isMulCommutative
  ((isMaximalEtale_adjoin_singleton h).eq_of_le (Algebra.adjoin_singleton_le ha)).symm

variable (K A) in
/-- Every central simple algebra, over any field, has a maximal étale subalgebra. -/
theorem exists_isMaximalEtale : ∃ E : Subalgebra K A, E.IsMaximalEtale :=
  let ⟨_, ha⟩ := exists_separable_reducedCharpoly K A
  ⟨_, isMaximalEtale_adjoin_singleton ha⟩

end Subalgebra
