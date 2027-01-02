/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.QuasiSection

/-!
# Étale local triviality of torsors under smooth group schemes

A scheme with a simply transitive action which is smooth and surjective over its base is an
étale torsor: smooth surjections have sections étale locally. Consequently, for a smooth group
scheme, the notions of scheme torsor for the étale, fppf and fpqc topologies agree. More generally
they agree for any topology between the étale and fpqc topologies.

This is the geometric local triviality input to comparison of étale and fppf torsor classes.
No affineness or commutativity is assumed on the group scheme. The statements concern torsors
represented by schemes; they do not assert representability of arbitrary torsor sheaves.

## References

* The Stacks Project, Lemma 37.38.6 (Tag 055U), on étale local sections of smooth surjections.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} [ModObj G.X X]

/-- A smooth surjective pseudo-torsor is an étale torsor. Smoothness of the group scheme is not
needed: the hypotheses are on the structure morphism of the pseudo-torsor itself. -/
theorem isTorsor_etaleTopology_of_isIso_leftSMul (h : IsIso (ModObj.leftSMul G.X X))
    [Smooth X.hom] [Surjective X.hom] : (Scheme.etaleTopology.over S).IsTorsor G X := by
  obtain ⟨T, f, s, hf, hsurj, hs⟩ := Smooth.exists_etale_surjective_comp_eq X.hom
  refine ⟨h, (Scheme.etaleTopology.coversTop_over_iff X).2 ?_⟩
  refine Scheme.etaleTopology.superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck
      ((Scheme.singleton_mem_precoverage_iff @Etale f).2 ⟨hsurj.surj, hf⟩))
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact ⟨_, s, _, Presieve.singleton.mk, hs⟩

/-- A torsor under a smooth group scheme for any topology coarser than fpqc is already an étale
torsor. In particular, this applies to fppf and fpqc torsors without an affineness hypothesis. -/
theorem isTorsor_etaleTopology_of_isTorsor [Smooth G.X.hom]
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology)
    (h : (J.over S).IsTorsor G X) : (Scheme.etaleTopology.over S).IsTorsor G X := by
  have := smooth_of_isTorsor hJ h
  have := surjective_of_isTorsor hJ h
  exact isTorsor_etaleTopology_of_isIso_leftSMul h.isIso_leftSMul

/-- For a smooth group scheme, the scheme torsors for any topology between étale and fpqc are
exactly the étale torsors. -/
theorem isTorsor_etaleTopology_iff_isTorsor [Smooth G.X.hom]
    {J : GrothendieckTopology Scheme.{u}} (h₁ : Scheme.etaleTopology ≤ J)
    (h₂ : J ≤ Scheme.fpqcTopology) :
    (Scheme.etaleTopology.over S).IsTorsor G X ↔ (J.over S).IsTorsor G X := by
  exact ⟨fun h ↦ h.mono (GrothendieckTopology.over_mono h₁ S),
    isTorsor_etaleTopology_of_isTorsor h₂⟩

end TauCeti.GroupScheme

namespace CategoryTheory.GrothendieckTopology

variable {S : Scheme.{u}} (J K : GrothendieckTopology Scheme.{u})
  (hJ₁ : Scheme.etaleTopology ≤ J) (hJ₂ : J ≤ Scheme.fpqcTopology)
  (hK₁ : Scheme.etaleTopology ≤ K) (hK₂ : K ≤ Scheme.fpqcTopology)
  (G : Grp (Over S)) [Smooth G.X.hom]

/-- The categories of scheme torsors under a smooth group scheme agree for any two topologies
between étale and fpqc. Both functors retain the underlying scheme, action and equivariant maps.
In particular this compares the categories of étale, fppf and fpqc scheme torsors. -/
-- Expose the body so that the map lemmas compare morphisms with their original source and
-- target, without transports along the object equalities.
@[expose, simps! functor_obj_obj functor_map_hom inverse_obj_obj inverse_map_hom
  unitIso_hom_app_hom unitIso_inv_app_hom counitIso_hom_app_hom counitIso_inv_app_hom]
noncomputable def smoothTorsorEquivalence :
    ((J.over S).torsorProperty G).FullSubcategory ≌
      ((K.over S).torsorProperty G).FullSubcategory :=
  ObjectProperty.fullSubcategoryCongr (funext fun _ ↦ propext
    ((TauCeti.GroupScheme.isTorsor_etaleTopology_iff_isTorsor hJ₁ hJ₂).symm.trans
      (TauCeti.GroupScheme.isTorsor_etaleTopology_iff_isTorsor hK₁ hK₂)))

/-- The forward comparison commutes with forgetting the torsor condition, on objects and maps. -/
@[simp]
theorem smoothTorsorEquivalence_functor_comp_ι :
    (smoothTorsorEquivalence J K hJ₁ hJ₂ hK₁ hK₂ G).functor ⋙ ((K.over S).torsorProperty G).ι =
      ((J.over S).torsorProperty G).ι :=
  (rfl)

/-- The inverse comparison commutes with forgetting the torsor condition, on objects and maps. -/
@[simp]
theorem smoothTorsorEquivalence_inverse_comp_ι :
    (smoothTorsorEquivalence J K hJ₁ hJ₂ hK₁ hK₂ G).inverse ⋙ ((J.over S).torsorProperty G).ι =
      ((K.over S).torsorProperty G).ι :=
  (rfl)

end CategoryTheory.GrothendieckTopology
