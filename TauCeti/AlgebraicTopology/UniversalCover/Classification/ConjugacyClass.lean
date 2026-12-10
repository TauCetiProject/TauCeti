/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.CosetRepresentation
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Equivalence
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Unpointed

/-!
# Connected covers of degree `n` are the conjugacy classes of index-`n` subgroups

A pointed connected cover of `(X, x₀)` recovers a subgroup of `π₁(X, x₀)`, and over a locally
path-connected, semilocally simply connected base the classes of pointed connected covers of
degree `n ≠ 0` are exactly the subgroups of index `n`
(`TauCeti.ConnectedPointedCoverClass.subgroupEquiv`). This file forgets the point.

Forgetting the point of two pointed covers gives the same class of covers exactly when their
recovered subgroups are conjugate
(`TauCeti.ConnectedPointedCoverClass.forgetPoint_eq_forgetPoint_iff`), by the unpointed
comparison theorem `IsCoveringMap.exists_homeomorph_comp_eq_iff_exists_range_eq_map_conj`. So a
class of connected covers of degree `n ≠ 0` determines the conjugacy class of the subgroup
recovered from any of its points (`TauCeti.ConnectedCoverClass.subgroupClass`), an element of the
orbit space of the conjugation action of `ConjAct π₁(X, x₀)` on the index-`n` subgroups
`Subgroup.ofIndex π₁(X, x₀) n`, and this is a bijection
(`TauCeti.ConnectedCoverClass.subgroupClassEquiv`).

Conjugacy is the orbit relation of `ConjAct π₁(X, x₀)` acting on subgroups by pointwise
conjugation, `MulAction.orbitRel (ConjAct G) (Subgroup G)`, not `ConjClasses (Subgroup G)`, which
would conjugate subgroups as elements of a monoid. That an orbit of this action consists of the
images `H.map (MulAut.conj γ)` is `TauCeti.mem_orbit_conjAct_iff`.

## Main definitions

* `TauCeti.ConnectedPointedCoverClass.subgroupClass`: the conjugacy class of the recovered
  subgroup.
* `TauCeti.ConnectedCoverClass.subgroupClass`: the same, read through any point of the cover.
* `TauCeti.ConnectedCoverClass.subgroupClassEquiv`: **classes of connected covers of degree
  `n ≠ 0` are the conjugacy classes of subgroups of index `n`.**

## Main results

* `TauCeti.ConnectedPointedCoverClass.forgetPoint_eq_forgetPoint_iff`: forgetting the point is
  passing to the conjugacy class of the recovered subgroup.
* `TauCeti.ConnectedCoverClass.subgroupClass_forgetPoint`: the conjugacy class of a cover is that
  of the subgroup recovered from any of its points.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 1.38, p. 67:
  forgetting basepoints, connected covers correspond to conjugacy classes of subgroups.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti

variable {X : TopCat.{u}} {x₀ : X} {n : ℕ}

namespace ConnectedPointedCover

/-- **Two pointed connected covers have isomorphic underlying covers exactly when the subgroups
they recover are conjugate.** -/
theorem isIsomorphic_cover_iff [LocallyPathConnectedSpace X]
    {c c' : ConnectedPointedCover x₀ n} :
    IsIsomorphic c.cover c'.cover ↔
      ∃ γ : FundamentalGroup X x₀, c.subgroup.map (MulAut.conj γ).toMonoidHom = c'.subgroup := by
  rw [subgroup_def, subgroup_def]
  constructor
  · rintro ⟨f⟩
    obtain ⟨γ, hγ⟩ := IsCoveringMap.exists_range_eq_map_conj_of_homeomorph_comp_eq
      c'.cover.isCoveringMap_proj c.e.property c'.e.property
      (TopCat.homeoOfIso ((CoveringSpace.FullSubcategory.totalSpace X _).mapIso f))
      (funext fun e ↦ ConcreteCategory.congr_hom (CoveringSpace.FullSubcategory.w f.hom) e)
      (PathConnectedSpace.joined _ _)
    exact ⟨γ, hγ.symm⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨e, he⟩ := IsCoveringMap.exists_homeomorph_comp_eq_of_range_eq_map_conj
      c.cover.isCoveringMap_proj c'.cover.isCoveringMap_proj c.e.property c'.e.property γ hγ.symm
    exact ⟨CoveringSpace.FullSubcategory.isoMk (TopCat.isoOfHomeo e)
      (by ext x : 1; exact congrFun he x)⟩

end ConnectedPointedCover

namespace ConnectedPointedCoverClass

variable [LocallyPathConnectedSpace X]

/-- **Forgetting the point is passing to the conjugacy class of the recovered subgroup.** Two
classes of pointed connected covers have the same underlying class of covers exactly when the
subgroups they recover are conjugate in `π₁(X, x₀)`. -/
theorem forgetPoint_eq_forgetPoint_iff {C C' : ConnectedPointedCoverClass x₀ n} :
    C.forgetPoint = C'.forgetPoint ↔
      ∃ γ : FundamentalGroup X x₀,
        C.subgroup.val.map (MulAut.conj γ).toMonoidHom = C'.subgroup.val := by
  induction C using ind with | h c =>
  induction C' using ind with | h c' =>
  rw [forgetPoint_mk, forgetPoint_mk, ConnectedCoverClass.mk_eq_mk_iff,
    ConnectedPointedCover.forgetPoint_cover, ConnectedPointedCover.forgetPoint_cover, subgroup_mk,
    subgroup_mk]
  exact ConnectedPointedCover.isIsomorphic_cover_iff (c := c) (c' := c')

/-- The conjugacy class of the subgroup recovered by a class of pointed connected covers of
degree `n`, an orbit of the conjugation action on the subgroups of index `n`. -/
def subgroupClass (C : ConnectedPointedCoverClass x₀ n) :
    MulAction.orbitRel.Quotient (ConjAct (FundamentalGroup X x₀))
      (Subgroup.ofIndex (FundamentalGroup X x₀) n) :=
  Quotient.mk'' ⟨C.subgroup.val, Subgroup.mem_ofIndex.2 C.subgroup.property⟩

/-- The conjugacy class of a class of pointed connected covers is the orbit of its recovered
subgroup. -/
theorem subgroupClass_def (C : ConnectedPointedCoverClass x₀ n) :
    C.subgroupClass = Quotient.mk'' ⟨C.subgroup.val, Subgroup.mem_ofIndex.2 C.subgroup.property⟩ :=
  (rfl)

/-- Two classes of pointed connected covers have the same conjugacy class of recovered subgroups
exactly when the recovered subgroups are conjugate. -/
theorem subgroupClass_eq_subgroupClass_iff {C C' : ConnectedPointedCoverClass x₀ n} :
    C.subgroupClass = C'.subgroupClass ↔
      ∃ γ : FundamentalGroup X x₀,
        C.subgroup.val.map (MulAut.conj γ).toMonoidHom = C'.subgroup.val :=
  Subgroup.ofIndex_mk_eq_mk_iff

/-- Forgetting the point of two classes of pointed connected covers gives the same class of covers
exactly when their conjugacy classes of recovered subgroups agree. -/
theorem forgetPoint_eq_forgetPoint_iff_subgroupClass_eq {C C' : ConnectedPointedCoverClass x₀ n} :
    C.forgetPoint = C'.forgetPoint ↔ C.subgroupClass = C'.subgroupClass :=
  forgetPoint_eq_forgetPoint_iff.trans subgroupClass_eq_subgroupClass_iff.symm

end ConnectedPointedCoverClass

namespace ConnectedCoverClass

variable [LocallyPathConnectedSpace X] [NeZero n]

/-- The conjugacy class of index-`n` subgroups of `π₁(X, x₀)` determined by a class of connected
covers of degree `n ≠ 0`: the conjugacy class of the subgroup recovered from any point of the
fibre over `x₀` (`TauCeti.ConnectedCoverClass.subgroupClass_forgetPoint`). -/
def subgroupClass (C : ConnectedCoverClass x₀ n) :
    MulAction.orbitRel.Quotient (ConjAct (FundamentalGroup X x₀))
      (Subgroup.ofIndex (FundamentalGroup X x₀) n) :=
  lift (fun c ↦ (ConnectedPointedCoverClass.mk (c.numbering.markLabel 0)).subgroupClass)
    (fun c c' h ↦ ConnectedPointedCoverClass.forgetPoint_eq_forgetPoint_iff_subgroupClass_eq.1 <| by
      rw [ConnectedPointedCoverClass.forgetPoint_mk, ConnectedPointedCoverClass.forgetPoint_mk,
        ConnectedFiberNumberedCover.forgetPoint_markLabel,
        ConnectedFiberNumberedCover.forgetPoint_markLabel, ConnectedCover.forgetNumbering_numbering,
        ConnectedCover.forgetNumbering_numbering]
      exact mk_eq_mk_iff.2 h) C

/-- **The conjugacy class of a cover is that of the subgroup recovered from any of its points.** -/
@[simp]
theorem subgroupClass_forgetPoint (C : ConnectedPointedCoverClass x₀ n) :
    C.forgetPoint.subgroupClass = C.subgroupClass := by
  induction C using ConnectedPointedCoverClass.ind with | h c =>
  rw [ConnectedPointedCoverClass.forgetPoint_mk, subgroupClass, lift_mk]
  refine ConnectedPointedCoverClass.forgetPoint_eq_forgetPoint_iff_subgroupClass_eq.1 ?_
  rw [ConnectedPointedCoverClass.forgetPoint_mk, ConnectedPointedCoverClass.forgetPoint_mk,
    ConnectedFiberNumberedCover.forgetPoint_markLabel, ConnectedCover.forgetNumbering_numbering]

/-- A connected cover of degree `n ≠ 0` is determined up to isomorphism by its conjugacy class of
subgroups. -/
theorem subgroupClass_injective :
    Function.Injective (subgroupClass : ConnectedCoverClass x₀ n → _) := by
  intro C C' h
  obtain ⟨D, rfl⟩ := ConnectedPointedCoverClass.forgetPoint_surjective (NeZero.ne n) C
  obtain ⟨D', rfl⟩ := ConnectedPointedCoverClass.forgetPoint_surjective (NeZero.ne n) C'
  rw [subgroupClass_forgetPoint, subgroupClass_forgetPoint] at h
  exact ConnectedPointedCoverClass.forgetPoint_eq_forgetPoint_iff_subgroupClass_eq.2 h

/-- Over a semilocally simply connected base, every conjugacy class of subgroups of index `n ≠ 0`
is the conjugacy class of a connected cover of degree `n`. -/
theorem subgroupClass_surjective [SemilocallySimplyConnectedSpace X] :
    Function.Surjective (subgroupClass : ConnectedCoverClass x₀ n → _) := by
  rintro ⟨H, hH⟩
  obtain ⟨D, hD⟩ :=
    ConnectedPointedCoverClass.subgroup_surjective (x₀ := x₀) ⟨H, Subgroup.mem_ofIndex.1 hH⟩
  refine ⟨D.forgetPoint, ?_⟩
  rw [subgroupClass_forgetPoint, ConnectedPointedCoverClass.subgroupClass_def]
  exact congrArg Quotient.mk'' (Subtype.ext (show D.subgroup.val = H from congrArg Subtype.val hD))

/-- **Classes of connected covers of degree `n ≠ 0` are the conjugacy classes of subgroups of
index `n`.** Over a locally path-connected, semilocally simply connected base, a class of
connected covers of degree `n` goes to the conjugacy class of the subgroup of `π₁(X, x₀)` recovered
from any point of its fibre over `x₀`, and this is a bijection. -/
def subgroupClassEquiv [SemilocallySimplyConnectedSpace X] :
    ConnectedCoverClass x₀ n ≃
      MulAction.orbitRel.Quotient (ConjAct (FundamentalGroup X x₀))
        (Subgroup.ofIndex (FundamentalGroup X x₀) n) :=
  Equiv.ofBijective subgroupClass ⟨subgroupClass_injective, subgroupClass_surjective⟩

/-- The classification sends a class of covers to its conjugacy class of subgroups. -/
@[simp]
theorem subgroupClassEquiv_apply [SemilocallySimplyConnectedSpace X]
    (C : ConnectedCoverClass x₀ n) : subgroupClassEquiv C = C.subgroupClass :=
  (rfl)

end ConnectedCoverClass

end TauCeti
