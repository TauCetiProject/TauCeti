/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.AlgebraicTopology.PlusConstruction.SimplyConnected
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Basic
import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible
import TauCeti.Topology.Homotopy.Extension.Basepoint

/-!
# The Steinberg plus space

For an associative unital ring `R`, take Milnor's classifying space of the stable Steinberg
group and apply the plus construction relative to its whole fundamental group. The canonical
inclusion is acyclic and the resulting CW-type space is simply connected. Its singular homology
identifies with the group homology of the stable Steinberg group with trivial coefficients.
Ring homomorphisms induce based maps, with identity and composition laws up to based homotopy.

## Reference

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV, Exercise 1.9.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Set

namespace TauCeti

universe u

variable (R : Type u) [Ring R]

/-- The fundamental group of the stable Steinberg classifying space is perfect. -/
instance : Group.IsPerfect
    (FundamentalGroup (classifyingSpace (SteinbergGroup R))
      (classifyingSpaceBasepoint (SteinbergGroup R))) := by
  let e := (classifyingSpaceFundamentalGroupMulEquiv (SteinbergGroup R)).symm
  exact Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective

/-- The plus space of the stable Steinberg group, formed along its whole fundamental group. -/
abbrev bStPlus : Type u :=
  PlusConstruction (⊤ : Subgroup (FundamentalGroup (classifyingSpace (SteinbergGroup R))
    (classifyingSpaceBasepoint (SteinbergGroup R)))).loops

namespace bStPlus

/-- The canonical inclusion of the classifying space of the stable Steinberg group. -/
def incl : C(classifyingSpace (SteinbergGroup R), bStPlus R) :=
  PlusConstruction.incl _

/-- The basepoint is the image of the classifying space basepoint under the inclusion. -/
def basepoint : bStPlus R :=
  incl R (classifyingSpaceBasepoint (SteinbergGroup R))

/-- The plus inclusion preserves the chosen basepoints. -/
@[simp]
theorem incl_basepoint : incl R (classifyingSpaceBasepoint (SteinbergGroup R)) = basepoint R :=
  (rfl)

instance : SimplyConnectedSpace (bStPlus R) := by
  exact PlusConstruction.simplyConnectedSpace_of_loopNormalClosure_eq_top
    (TwoCellAttachment.loopNormalClosure_subgroupLoops ⊤)

/-- The inclusion into the Steinberg plus space is acyclic and kills the entire fundamental
group of the stable Steinberg classifying space. -/
theorem isPlusConstruction_incl :
    (incl R).IsPlusConstruction (classifyingSpaceBasepoint (SteinbergGroup R)) ⊤ := by
  exact PlusConstruction.isPlusConstruction_incl_of_loopNormalClosure_eq_top
    (TwoCellAttachment.loopNormalClosure_subgroupLoops ⊤)

/-- Over the zero ring the Steinberg plus space is contractible. -/
theorem contractibleSpace_of_subsingleton [Subsingleton R] : ContractibleSpace (bStPlus R) := by
  have := (classifyingSpaceFundamentalGroupMulEquiv (SteinbergGroup R)).injective.subsingleton
  let P : Subgroup (FundamentalGroup (classifyingSpace (SteinbergGroup R))
    (classifyingSpaceBasepoint (SteinbergGroup R))) := ⊤
  have : IsEmpty {g : _ // g ∈ P ∧ g ≠ 1} := ⟨fun g ↦ g.property.2 (Subsingleton.elim _ _)⟩
  exact (PlusConstruction.inclHomeomorphOfIsEmpty P.loops).symm.toHomotopyEquiv.contractibleSpace

section Map

variable {R} {S T : Type u} [Ring S] [Ring T]

/-- A ring homomorphism induces a map of Steinberg plus spaces extending its classifying space
map composed with the target plus inclusion. -/
def map (f : R →+* S) : C(bStPlus R, bStPlus S) :=
  (PlusConstruction.exists_comp_incl_eq_of_simplyConnectedSpace
    (TwoCellAttachment.loopNormalClosure_subgroupLoops ⊤)
    ((incl S).comp (IndexedSteinbergGroup.map (ι := ℕ) f).classifyingSpaceMap)).choose

/-- The map on plus spaces commutes strictly with the inclusions from the classifying spaces. -/
@[simp]
theorem map_comp_incl (f : R →+* S) :
    (map f).comp (incl R) =
      (incl S).comp (IndexedSteinbergGroup.map (ι := ℕ) f).classifyingSpaceMap :=
  (PlusConstruction.exists_comp_incl_eq_of_simplyConnectedSpace
    (TwoCellAttachment.loopNormalClosure_subgroupLoops ⊤)
    ((incl S).comp (IndexedSteinbergGroup.map (ι := ℕ) f).classifyingSpaceMap)).choose_spec

/-- The map induced by a ring homomorphism preserves the basepoint. -/
@[simp]
theorem map_basepoint (f : R →+* S) : map f (basepoint R) = basepoint S := by
  simpa only [ContinuousMap.comp_apply, incl_basepoint, MonoidHom.classifyingSpaceMap_basepoint]
    using DFunLike.congr_fun (map_comp_incl f) (classifyingSpaceBasepoint (SteinbergGroup R))

/-- The induced map of Steinberg plus spaces is unique up to based homotopy among maps
extending the given classifying space map followed by the target inclusion. -/
theorem homotopicRel_map (f : R →+* S) {k : C(bStPlus R, bStPlus S)}
    (hk : k.comp (incl R) =
      (incl S).comp (IndexedSteinbergGroup.map (ι := ℕ) f).classifyingSpaceMap) :
    k.HomotopicRel (map f) {basepoint R} := by
  have hk₀ : k (basepoint R) = basepoint S := by
    simpa using DFunLike.congr_fun hk (classifyingSpaceBasepoint (SteinbergGroup R))
  have hcomp : (k.comp (incl R)).Homotopic ((map f).comp (incl R)) := by
    rw [hk, map_comp_incl]
  obtain ⟨H⟩ := (isPlusConstruction_incl R).isAcyclicMap.homotopic_of_comp_homotopic hcomp
  have hHEP : HasHomotopyExtensionProperty ({basepoint R} : Set (bStPlus R)) := by
    let loops := (⊤ : Subgroup (FundamentalGroup (classifyingSpace (SteinbergGroup R))
      (classifyingSpaceBasepoint (SteinbergGroup R)))).loops
    have h := (hasHomotopyExtensionProperty_singleton_of_cwComplex
      (classifyingSpaceBasepoint (SteinbergGroup R))).image_of_isEmbedding
        (PlusConstruction.isClosedEmbedding_incl loops).isEmbedding
        (PlusConstruction.hasHomotopyExtensionProperty_range_incl (γ := loops))
    have hincl : incl R = PlusConstruction.incl loops := rfl
    rw [image_singleton, ← hincl] at h
    rw [← incl_basepoint]
    exact h
  exact hHEP.homotopicRel_singleton_of_homotopic_refl isClosed_singleton H hk₀ (map_basepoint f)
    (SimplyConnectedSpace.paths_homotopic _ _)

/-- The identity ring map induces the identity up to based homotopy. -/
theorem map_id_homotopicRel :
    (map (RingHom.id R)).HomotopicRel (.id (bStPlus R)) {basepoint R} :=
  (homotopicRel_map (RingHom.id R) (by simp [MonoidHom.classifyingSpaceMap_id])).symm

/-- A composite of ring maps induces the composite of the plus maps up to based homotopy. -/
theorem map_comp_homotopicRel (g : S →+* T) (f : R →+* S) :
    (map (g.comp f)).HomotopicRel ((map g).comp (map f)) {basepoint R} :=
  (homotopicRel_map (g.comp f) (by
    simp only [ContinuousMap.comp_assoc, map_comp_incl, IndexedSteinbergGroup.map_comp,
      MonoidHom.classifyingSpaceMap_comp]
    rw [← ContinuousMap.comp_assoc (map g), map_comp_incl, ContinuousMap.comp_assoc])).symm

end Map

/-- In every degree, the inclusion induces an isomorphism on integral singular homology.
The coefficient ring is lifted to the universe of the stable Steinberg group. -/
theorem isIso_singularHomologyMap_incl (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map (TopCat.ofHom (incl R))) :=
  (isPlusConstruction_incl R).isAcyclicMap.isIso_singularHomologyMap n

/-- The singular homology of the Steinberg plus space is the integral group homology of the
stable Steinberg group. The comparison first inverts the map induced by the plus inclusion
and then uses the classifying space comparison. -/
def singularHomologyIsoGroupHomology (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of (bStPlus R)) ≅
      groupHomology (Rep.trivial (ULift.{u} ℤ) (SteinbergGroup R) (ULift.{u} ℤ)) n :=
  letI := isIso_singularHomologyMap_incl R n
  (asIso (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
    (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map (TopCat.ofHom (incl R)))).symm ≪≫
    classifyingSpaceSingularHomologyIsoGroupHomologyTrivial (ULift.{u} ℤ) (ULift.{u} ℤ)
      (SteinbergGroup R) n

/-- Precomposing the comparison with the map induced by the plus inclusion gives the
classifying space comparison. -/
@[reassoc (attr := simp)]
theorem singularHomologyMap_incl_comp_singularHomologyIsoGroupHomology_hom (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map (TopCat.ofHom (incl R)) ≫
        (singularHomologyIsoGroupHomology R n).hom =
      (classifyingSpaceSingularHomologyIsoGroupHomologyTrivial (ULift.{u} ℤ) (ULift.{u} ℤ)
        (SteinbergGroup R) n).hom := by
  have := isIso_singularHomologyMap_incl R n
  simp [singularHomologyIsoGroupHomology]

/-- Under the homology comparison for the Steinberg plus space, the map induced by a ring
homomorphism agrees with the change-of-group map on integral homology. -/
@[reassoc]
theorem singularHomologyIsoGroupHomology_hom_naturality {S : Type u} [Ring S]
    (f : R →+* S) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map (TopCat.ofHom (map f)) ≫
        (singularHomologyIsoGroupHomology S n).hom =
      (singularHomologyIsoGroupHomology R n).hom ≫
        groupHomology.map (IndexedSteinbergGroup.map (ι := ℕ) f)
          (A := Rep.trivial (ULift.{u} ℤ) (SteinbergGroup R) (ULift.{u} ℤ))
          (B := Rep.trivial (ULift.{u} ℤ) (SteinbergGroup S) (ULift.{u} ℤ)) (𝟙 _) n := by
  have := isIso_singularHomologyMap_incl R n
  let H := (singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
    (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
  rw [← cancel_epi (H.map (TopCat.ofHom (incl R)))]
  rw [singularHomologyMap_incl_comp_singularHomologyIsoGroupHomology_hom_assoc,
    ← Category.assoc, ← Functor.map_comp, ← TopCat.ofHom_comp, map_comp_incl]
  simp only [H, TopCat.ofHom_comp, Functor.map_comp,
    Category.assoc, singularHomologyMap_incl_comp_singularHomologyIsoGroupHomology_hom]
  exact MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality
    (IndexedSteinbergGroup.map (ι := ℕ) f) (ULift.{u} ℤ) (ULift.{u} ℤ) n

end bStPlus

end TauCeti
