/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.CentralSimple.ReducedCharpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.CentralSimple.MaximalEtale.Embedding
import TauCeti.Algebra.CentralSimple.ReducedCharpoly.Separable
import TauCeti.FieldTheory.Separable.Adjoin
import TauCeti.RingTheory.Etale.Field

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

* `Subalgebra.isMaximalEtale_map_toAlgHom_iff`: the image of a subalgebra under an automorphism
  given by a group action, such as conjugation, is maximal étale exactly when the subalgebra is.
* `Subalgebra.IsMaximalEtale.centralizer_eq`: a maximal étale subalgebra is its own centralizer.
* `Subalgebra.IsMaximalEtale.nonempty_algEquiv_iff`: two maximal étale subalgebras are isomorphic
  exactly when they are conjugate.
* `TauCeti.Algebra.isMaximalEtale_adjoin_singleton`: `K[a]` is maximal étale if the reduced
  characteristic polynomial of `a` is separable.
* `Subalgebra.IsMaximalEtale.eq_adjoin_singleton`: a maximal étale subalgebra that contains `a` is
  `K[a]` if the reduced characteristic polynomial of `a` is squarefree.
* `TauCeti.Algebra.exists_isMaximalEtale`: existence of a maximal étale subalgebra.
-/

public section

open Module TauCeti.Algebra

open scoped IsMulCommutative

namespace Subalgebra

section Def

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- A **maximal étale subalgebra** of a central simple algebra `A` over a field `K`: a commutative
separable subalgebra whose dimension is the degree of `A`. -/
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
  have := h.isSeparable
  let e : E ≃ₐ[K] E.map f.toAlgHom := E.equivMapOfInjective f.toAlgHom f.injective
  exact ⟨e.toMulEquiv.isMulCommutative.1 h.isMulCommutative,
    AlgEquiv.Algebra.isSeparable e, by
      rw [← e.toLinearEquiv.finrank_eq, h.finrank_eq, deg_eq_of_algEquiv f]⟩

/-- If a group acts on `A` by algebra automorphisms, for example `ConjAct Aˣ` by conjugation, then
the image of a subalgebra under an element of the group is maximal étale exactly when the subalgebra
is. -/
@[simp]
theorem isMaximalEtale_map_toAlgHom_iff {G : Type*} [Group G] [MulSemiringAction G A]
    [SMulCommClass G K A] {E : Subalgebra K A} (g : G) :
    (E.map (MulSemiringAction.toAlgHom K A g)).IsMaximalEtale ↔ E.IsMaximalEtale := by
  have key {F : Subalgebra K A} (g : G) (h : F.IsMaximalEtale) :
      (F.map (MulSemiringAction.toAlgHom K A g)).IsMaximalEtale := by
    have hg : (MulSemiringAction.toAlgEquiv K A g).toAlgHom = MulSemiringAction.toAlgHom K A g :=
      AlgHom.ext fun x ↦ by simp
    exact hg ▸ h.map (MulSemiringAction.toAlgEquiv K A g)
  have hE : (E.map (MulSemiringAction.toAlgHom K A g)).map (MulSemiringAction.toAlgHom K A g⁻¹) =
      E := Subalgebra.ext fun x ↦ by simp
  exact ⟨fun h ↦ hE ▸ key g⁻¹ h, key g⟩

/-- A maximal étale subalgebra of a finite-dimensional algebra is an étale algebra over the base
field. -/
theorem IsMaximalEtale.etale [FiniteDimensional K A] {E : Subalgebra K A} (h : E.IsMaximalEtale) :
    have := h.isMulCommutative
    Algebra.Etale K E :=
  have := h.isMulCommutative
  have := h.isSeparable
  .of_isSeparable K E

/-- A maximal étale subalgebra is reduced: the minimal polynomial of each of its elements is
squarefree. -/
theorem IsMaximalEtale.isReduced {E : Subalgebra K A} (h : E.IsMaximalEtale) : IsReduced E where
  eq_zero x := fun ⟨n, hn⟩ ↦ by
    have := h.isSeparable
    have hX : minpoly K x ∣ .X :=
      (Algebra.IsSeparable.isSeparable K x).squarefree.isRadical n _ (minpoly.dvd K x (by simpa))
    simpa using Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hX (minpoly.aeval K x)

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
    E = F := by
  refine le_antisymm hEF fun a ha ↦ ?_
  rw [← h.centralizer_eq]
  exact (mem_centralizer_iff K).2 fun b hb ↦ setLike_mul_comm (hEF hb) ha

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
    obtain ⟨u, hu⟩ := exists_unit_conj_of_finrank_eq_deg hE.finrank_eq (f := E.val)
      (g := F.val.comp e.toAlgHom) Subtype.val_injective (Subtype.val_injective.comp e.injective)
    have h : (MulSemiringAction.toAlgHom K A (ConjAct.toConjAct u)).comp E.val =
        F.val.comp e.toAlgHom := AlgHom.ext fun x ↦ by simp [hu, ConjAct.units_smul_def]
    refine ⟨ConjAct.toConjAct u, ?_⟩
    rw [← range_comp_val, h]
    simp [AlgHom.range_comp, (AlgHom.range_eq_top e.toAlgHom).2 e.surjective, range_val]
  · rintro ⟨u, rfl⟩
    exact ⟨E.equivMapOfInjective _ (MulAction.injective u)⟩

/-- If the reduced characteristic polynomial of `a` is squarefree, for example separable, then no
maximal étale subalgebra other than `K[a]` contains `a`. -/
theorem IsMaximalEtale.eq_adjoin_singleton (hE : E.IsMaximalEtale) {a : A} (ha : a ∈ E)
    (h : Squarefree (reducedCharpoly K A a)) : E = Algebra.adjoin K {a} :=
  (eq_of_le_of_finrank_eq (Algebra.adjoin_singleton_le ha)
    ((finrank_adjoin_singleton_eq_deg h).trans hE.finrank_eq.symm)).symm

end Subalgebra

namespace TauCeti.Algebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A]

/-- If the reduced characteristic polynomial of `a` is separable, then `K[a]` is a maximal étale
subalgebra. -/
theorem isMaximalEtale_adjoin_singleton {a : A} (h : (reducedCharpoly K A a).Separable) :
    (Algebra.adjoin K {a}).IsMaximalEtale :=
  ⟨Algebra.isMulCommutative_adjoin K (Set.pairwise_singleton _ _),
    isSeparable_adjoin_singleton_iff.2
      (by rwa [IsSeparable, minpoly_eq_reducedCharpoly h.squarefree]),
    finrank_adjoin_singleton_eq_deg h.squarefree⟩

variable (K A) in
/-- Every central simple algebra, over any field, has a maximal étale subalgebra. -/
theorem exists_isMaximalEtale : ∃ E : Subalgebra K A, E.IsMaximalEtale :=
  let ⟨_, ha⟩ := exists_separable_reducedCharpoly K A
  ⟨_, isMaximalEtale_adjoin_singleton ha⟩

end TauCeti.Algebra
