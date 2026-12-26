/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.DirectSum.Internal

/-!
# Internal gradings on the homology of complexes of modules

When each term has an internal grading preserved by the differentials, the homology inherits
an internal grading. Its degree-`p` piece consists of classes represented by degree-`p` cycles.

To bound the support of homology it suffices to lift cycles through a chain map that acts
by zero on homology. We give a criterion in terms of surjectivity on one piece and injectivity
on the piece containing the differential of a lift.
-/

public section

open TauCeti CategoryTheory

namespace HomologicalComplex

variable {R ι Γ : Type*} [Ring R] {c : ComplexShape ι} [DecidableEq Γ]
  [AddRightCancelMonoid Γ] (K : HomologicalComplex (ModuleCat R) c)
  (G : ∀ i, InternalGrading R (K.X i) Γ)
  (hd : ∀ i j, LinearMap.IsHomogeneous (K.d i j).hom (G i).piece (G j).piece 0)

include hd in
/-- Projection of a cycle onto an internal degree respects equality of homology classes. -/
private theorem kerHomologyClass_decompose_eq (i : ι)
    (x y : LinearMap.ker (K.d i (c.next i)).hom)
    (h : K.moduleCatKerHomologyClass rfl x = K.moduleCatKerHomologyClass rfl y) (p : Γ) :
    K.moduleCatKerHomologyClass (n := i) rfl
        (_root_.DirectSum.decompose ((G i).ker (hd i _)).piece x p) =
      K.moduleCatKerHomologyClass (n := i) rfl
        (_root_.DirectSum.decompose ((G i).ker (hd i _)).piece y p) := by
  have he := K.exact_inclusion_moduleCatKerHomologyClass (n := i) rfl rfl
  rw [← sub_eq_zero, ← map_sub, he] at h ⊢
  obtain ⟨⟨_, b, rfl⟩, hb⟩ := h
  refine ⟨⟨_, _root_.DirectSum.decompose (G (c.prev i)).piece b p, rfl⟩, ?_⟩
  rw [← Submodule.coe_sub, ← _root_.DirectSum.sub_apply, ← _root_.DirectSum.decompose_sub,
    ← hb]
  apply Subtype.ext
  simp only [Submodule.coe_inclusion, InternalGrading.coe_decompose_ker,
    (hd _ _).map_decompose]
  rw [add_zero]

/-- The grading on homology induced by internal gradings of the terms for which the differentials
have degree zero. -/
noncomputable def homologyGrading (i : ι) : InternalGrading R (K.homology i) Γ where
  piece p := (((G i).ker (hd i _)).piece p).map (K.moduleCatKerHomologyClass (n := i) rfl)
  isInternal := TauCeti.DirectSum.isInternal_map _ _ _
    (K.moduleCatKerHomologyClass_surjective (n := i) rfl) (fun _ _ ↦ Submodule.mem_map)
    (K.kerHomologyClass_decompose_eq G hd i)

/-- A homogeneous class is represented by a homogeneous cycle of the same internal degree. -/
theorem mem_homologyGrading_piece_iff {i : ι} {p : Γ} {x : K.homology i} :
    x ∈ (K.homologyGrading G hd i).piece p ↔
      ∃ z : LinearMap.ker (K.d i (c.next i)).hom,
        z.val ∈ (G i).piece p ∧ K.moduleCatKerHomologyClass rfl z = x := by
  simp only [homologyGrading, Submodule.mem_map, InternalGrading.mem_ker_piece]

/-- The class of a degree-`p` cycle has degree `p` in homology. -/
theorem moduleCatKerHomologyClass_mem_homologyGrading_piece {i : ι} {p : Γ}
    {z : LinearMap.ker (K.d i (c.next i)).hom} (hz : z.val ∈ (G i).piece p) :
    K.moduleCatKerHomologyClass rfl z ∈ (K.homologyGrading G hd i).piece p :=
  (K.mem_homologyGrading_piece_iff G hd).mpr ⟨z, hz, rfl⟩

/-- Projecting a class to degree `p` amounts to projecting its cycle representative. -/
@[simp]
theorem decompose_moduleCatKerHomologyClass {i : ι}
    (z : LinearMap.ker (K.d i (c.next i)).hom) (p : Γ) :
    (_root_.DirectSum.decompose (K.homologyGrading G hd i).piece
      (K.moduleCatKerHomologyClass rfl z) p : K.homology i) =
      K.moduleCatKerHomologyClass rfl (_root_.DirectSum.decompose ((G i).ker (hd i _)).piece z p) :=
  (_root_.DirectSum.map_decompose_shift ((G i).ker (hd i _)).piece
    (K.homologyGrading G hd i).piece (K.moduleCatKerHomologyClass (n := i) rfl).toAddMonoidHom
    _root_.id Function.injective_id (fun _ _ hz ↦
      K.moduleCatKerHomologyClass_mem_homologyGrading_piece G hd
        (((G i).mem_ker_piece (hd i _)).mp hz)) p z).symm

/-- Homology vanishes in each internal degree where the corresponding term vanishes. -/
theorem homologyGrading_piece_eq_bot {i : ι} {p : Γ} (h : (G i).piece p = ⊥) :
    (K.homologyGrading G hd i).piece p = ⊥ := by
  simp only [homologyGrading, (G i).ker_piece_eq_bot (hd i _) h, Submodule.map_bot]

/-- A chain map homogeneous of degree `a` in every term induces a map of degree `a` on homology. -/
theorem isHomogeneous_homologyMap {L : HomologicalComplex (ModuleCat R) c}
    (H : ∀ i, InternalGrading R (L.X i) Γ)
    (hd' : ∀ i j, LinearMap.IsHomogeneous (L.d i j).hom (H i).piece (H j).piece 0)
    (φ : K ⟶ L) {a : Γ}
    (hφ : ∀ i, LinearMap.IsHomogeneous (φ.f i).hom (G i).piece (H i).piece a) (i : ι) :
    LinearMap.IsHomogeneous (homologyMap φ i).hom (K.homologyGrading G hd i).piece
      (L.homologyGrading H hd' i).piece a := by
  refine LinearMap.isHomogeneous_def.mpr fun p x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := (K.mem_homologyGrading_piece_iff G hd).mp hx
  -- The underlying linear map acts by the ModuleCat morphism on classes.
  erw [homologyMap_moduleCatKerHomologyClass]
  exact L.moduleCatKerHomologyClass_mem_homologyGrading_piece H hd' ((hφ i).map_mem hz)

/-- A homogeneous piece of homology lies in the image of a chain map if representatives lift
to a submodule whose differentials are detected by the map in the next term. -/
theorem homologyGrading_piece_le_range_homologyMap
    {L : HomologicalComplex (ModuleCat R) c} (φ : L ⟶ K) {i : ι} {p : Γ}
    (U : Submodule R (L.X i))
    (hs : Set.SurjOn (φ.f i) U ((G i).piece p))
    (hi : Set.InjOn (φ.f (c.next i)) (U.map (L.d i (c.next i)).hom)) :
    (K.homologyGrading G hd i).piece p ≤ LinearMap.range (homologyMap φ i).hom := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := (K.mem_homologyGrading_piece_iff G hd).mp hx
  obtain ⟨y, hy, hyz⟩ := hs hz
  have hdy : L.d i (c.next i) y = 0 := by
    apply hi (Submodule.mem_map_of_mem hy) (Submodule.zero_mem _)
    rw [← Hom.comm_apply, hyz, map_zero]
    exact z.property
  refine ⟨L.moduleCatKerHomologyClass rfl ⟨y, hdy⟩, ?_⟩
  exact (homologyMap_moduleCatKerHomologyClass rfl φ _).trans
    (congrArg (K.moduleCatKerHomologyClass rfl) (Subtype.ext hyz))

end HomologicalComplex
