/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.Smooth
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Sites.JointlySurjective
public import Mathlib.CategoryTheory.Sites.Pretopology
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# The jointly surjective site of smooth `G`-sets

The category `Action.SmoothSet G` of sets with an action of a topological group `G` with open
stabilizers is closed in `Action (Type u) G` under finite limits and, for a topological group,
under small colimits. So these are computed on underlying sets with the induced actions. The
jointly surjective families form a pretopology, `Action.SmoothSet.pretopology`, on the underlying
sets given by `Action.SmoothSet.forgetToType`. A presieve covers exactly when the images of its
maps exhaust the target (`Action.SmoothSet.mem_pretopology_iff`), and so does a sieve for the
generated topology (`Action.SmoothSet.mem_toGrothendieck_pretopology_iff`).

For finite sets, and the fiber functor of a Galois category, see
`ContAction.jointlySurjectiveTopology`.
-/

public section

universe u

open CategoryTheory Limits

namespace Action

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- A `G`-set isomorphic to a smooth `G`-set is smooth. -/
instance : (isSmooth G).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    refine (isSmooth_iff Y).2 fun y ↦ ?_
    have h : ∀ g : G, g • y = y ↔ g • e.inv.hom y = e.inv.hom y := fun g ↦ by
      have hcomm : e.inv.hom (g • y) = g • e.inv.hom y :=
        ConcreteCategory.congr_hom (e.inv.comm g) y
      have hinj : Function.Injective e.inv.hom :=
        ((Action.forget (Type u) G).mapIso e).symm.toEquiv.injective
      rw [← hcomm, hinj.eq_iff]
    have hs : (MulAction.stabilizer G y : Set G) = MulAction.stabilizer G (e.inv.hom y) :=
      Set.ext h
    rw [hs]
    exact (isSmooth_iff X).1 hX _

/-- A limit of smooth `G`-sets over a finite category has open stabilizers. -/
instance (J : Type*) [Category J] [Finite J] [Small.{u} J] :
    (isSmooth G).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p, hp⟩
    refine (isSmooth_iff X).2 fun x ↦ ?_
    have hlim := isLimitOfPreserves (forget (Type u) G) p.isLimit
    have hcomm : ∀ (g : G) (j : J), (p.π.app j).hom (g • x) = g • (p.π.app j).hom x := fun g j ↦
      ConcreteCategory.congr_hom ((p.π.app j).comm g) x
    have h : (MulAction.stabilizer G x : Set G) =
        ⋂ j, (MulAction.stabilizer G ((p.π.app j).hom x) : Set G) := by
      ext g
      simp only [Set.mem_iInter, SetLike.mem_coe, MulAction.mem_stabilizer_iff, ← hcomm]
      exact ⟨fun hg j ↦ by rw [hg], fun hg ↦ Concrete.isLimit_ext _ hlim _ _ hg⟩
    rw [h]
    exact isOpen_iInter_of_finite fun j ↦ (isSmooth_iff _).1 (hp j) _

/-- A colimit of smooth `G`-sets has open stabilizers. -/
instance [IsTopologicalGroup G] (J : Type*) [Category J] [Small.{u} J] :
    (isSmooth G).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p, hp⟩
    refine (isSmooth_iff X).2 fun x ↦ ?_
    have hcolim := isColimitOfPreserves (forget (Type u) G) p.isColimit
    obtain ⟨j, y, rfl⟩ : ∃ (j : J) (y : (p.diag.obj j).V), (p.ι.app j).hom y = x :=
      Types.jointly_surjective _ hcolim x
    have hle : MulAction.stabilizer G y ≤ MulAction.stabilizer G ((p.ι.app j).hom y) := by
      intro g hg
      have hcomm : (p.ι.app j).hom (g • y) = g • (p.ι.app j).hom y :=
        ConcreteCategory.congr_hom ((p.ι.app j).comm g) y
      rw [MulAction.mem_stabilizer_iff] at hg ⊢
      rw [← hcomm, hg]
    exact Subgroup.isOpen_mono hle ((isSmooth_iff _).1 (hp j) y)

namespace SmoothSet

/-- The underlying set of a smooth `G`-set. -/
-- An `abbrev`, so that instances for the two composed functors apply to it.
abbrev forgetToType : SmoothSet G ⥤ Type u :=
  (isSmooth G).ι ⋙ Action.forget (Type u) G

/-- The jointly surjective pretopology on smooth `G`-sets. -/
noncomputable def pretopology : Pretopology (SmoothSet G) :=
  (Types.jointlySurjectivePrecoverage.comap (forgetToType G)).toPretopology

variable {G}

/-- A presieve is a covering for the jointly surjective pretopology exactly when the images of
its maps exhaust the target. -/
theorem mem_pretopology_iff {X : SmoothSet G} {R : Presieve X} :
    R ∈ pretopology G X ↔ ∀ x : (forgetToType G).obj X, ∃ (Y : SmoothSet G) (f : Y ⟶ X),
      R f ∧ x ∈ Set.range ((forgetToType G).map f) :=
  Presieve.mem_comap_jointlySurjectivePrecoverage_iff _

/-- A sieve covers exactly when the images of its maps exhaust the target. -/
theorem mem_toGrothendieck_pretopology_iff {X : SmoothSet G} {S : Sieve X} :
    S ∈ (pretopology G).toGrothendieck X ↔
      ∀ x : (forgetToType G).obj X, ∃ (Y : SmoothSet G) (f : Y ⟶ X),
        S f ∧ x ∈ Set.range ((forgetToType G).map f) := by
  rw [Pretopology.mem_toGrothendieck]
  refine ⟨fun ⟨R, hR, hle⟩ x ↦ ?_, fun h ↦ ⟨S.arrows, mem_pretopology_iff.2 h, le_rfl⟩⟩
  obtain ⟨Y, f, hf, hx⟩ := mem_pretopology_iff.1 hR x
  exact ⟨Y, f, hle _ _ hf, hx⟩

end SmoothSet

end Action
