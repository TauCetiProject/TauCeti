/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.Action.Smooth.Site
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Detecting isomorphisms on smooth transitive sets

For a group with separately continuous multiplication, `Action.isSmooth_quotient` gives
smoothness of the action on the cosets of any open subgroup.
For sheaves of modules on smooth sets with jointly surjective covers,
`Action.SmoothSet.isIso_of_isIso_app_of_quotient` detects isomorphisms on these quotients.

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, §V.1.
* The stabilizer calculation follows `Representation.isSmooth_ofMulAction_quotient`.
* The local criterion is `CategoryTheory.Sheaf.isLocallyBijective_iff_isIso`.
-/

public section

open CategoryTheory Opposite

universe u v

namespace Action

variable {G : Type u} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The left action on the cosets of an open subgroup has open stabilizers. -/
theorem isSmooth_quotient (H : OpenSubgroup G) :
    isSmooth G (ofMulAction G (G ⧸ (H : Subgroup G))) := by
  rw [isSmooth_iff]
  intro x
  -- The carrier of ofMulAction is the given set with its original action.
  change G ⧸ (H : Subgroup G) at x
  change IsOpen (MulAction.stabilizer G x : Set G)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hg : (g : G ⧸ (H : Subgroup G)) = g • ((1 : G) : G ⧸ (H : Subgroup G)) := by simp
  rw [hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient,
    MulEquiv.toMonoidHom_eq_coe, Subgroup.isOpen_map_conj_iff]
  exact H.isOpen

namespace SmoothSet

/-- A morphism of module sheaves for jointly surjective covers of smooth sets is an isomorphism
if it is an isomorphism on the cosets of every open subgroup. -/
theorem isIso_of_isIso_app_of_quotient {Λ : Type v} [Ring Λ]
    {F K : Sheaf (jointlySurjectivePretopology G).toGrothendieck (ModuleCat.{v} Λ)}
    (f : F ⟶ K)
    (h : ∀ H : OpenSubgroup G, IsIso (f.hom.app (op ⟨_, isSmooth_quotient H⟩))) :
    IsIso f := by
  have cover (X : SmoothSet G) (S : Sieve X)
      (hs : ∀ (Y : SmoothSet G) (i : Y ⟶ X), IsIso (f.hom.app (op Y)) → S i) :
      S ∈ (jointlySurjectivePretopology G).toGrothendieck X := by
    refine mem_toGrothendieck_jointlySurjectivePretopology_iff.mpr fun x ↦ ?_
    -- The underlying set of a smooth set is the carrier of its action.
    change X.obj.V at x
    let H : OpenSubgroup G := ⟨MulAction.stabilizer G x, (isSmooth_iff X.obj).mp X.property x⟩
    let Y : SmoothSet G := ⟨_, isSmooth_quotient H⟩
    let φ : Y.obj.V →[G] X.obj.V :=
      ⟨MulAction.ofQuotientStabilizer G x, MulAction.ofQuotientStabilizer_smul G x⟩
    let i : Y ⟶ X := ⟨Action.Hom.ofMulActionHom φ⟩
    refine ⟨Y, i, hs Y i (h H), ((1 : G) : G ⧸ (H : Subgroup G)), ?_⟩
    -- The forgetful functor applies the underlying action morphism.
    exact (Action.Hom.ofMulActionHom_hom_apply φ _).trans
      ((MulAction.ofQuotientStabilizer_mk G x 1).trans (one_smul G x))
  apply (Sheaf.isLocallyBijective_iff_isIso f).mp
  constructor
  · refine ⟨fun {X} x y e ↦ cover X.unop _ fun Y i hi ↦ ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (f.hom.app (op Y))).1
    exact (f.hom.naturality_apply i.op x).trans
      ((congrArg (K.obj.map i.op) e).trans (f.hom.naturality_apply i.op y).symm)
  · refine ⟨fun {X} s ↦ cover X _ fun Y i hi ↦ ?_⟩
    exact (ConcreteCategory.bijective_of_isIso (f.hom.app (op Y))).2 (K.obj.map i.op s)

end SmoothSet
end Action
