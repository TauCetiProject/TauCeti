/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import TauCeti.LinearAlgebra.Basis.NonnegRepr.Incidence
public import TauCeti.LinearAlgebra.Basis.Projection
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.LinearAlgebra.Dual.Lexicographic
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Chambers on the annihilator of a face normal space

Fix a surjection `f` whose kernel is spanned by some of the vectors of a chamber
basis. The dual of its target identifies with the annihilator of the kernel.
The chambers there are the distinct ambient faces with that normal space.
Choose any presentation of each such face and project its free basis vectors.

* `Module.Basis.exists_forall_nonneg_projectedBasis` gives coverage, including
  at points on smaller faces. Perturb within the annihilator to avoid every wall
  that does not contain it. The active normals then span exactly the kernel.
* `Module.Basis.pairwise_disjoint_open_projectedBasis` separates the resulting open
  chambers, even if several ambient chambers present the same face.
* `Module.Basis.projectedBasis_repr_sign` transports sign coherence to these bases.

Together these give the hypotheses for pairing the facets of the projected chambers.
-/

public noncomputable section

open Submodule

namespace Module.Basis

variable {𝕜 E V P : Type*} {J : P → Type*} [Fintype P] [∀ p, Fintype (J p)]
  [∀ p, DecidableEq (J p)]

section Faces

variable [CommSemiring 𝕜] [LE 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  (b : ∀ p, Basis (J p) 𝕜 E) (W : Submodule 𝕜 E)

open scoped Classical in
/-- Distinct closed chamber faces with normal space `W`. -/
def dualFacesOfNormal : Finset (Set (Dual 𝕜 E)) :=
  (Finset.univ.image fun u : Σ p, Finset (J p) ↦ (b u.1).dualFace ↑(u.2ᶜ)).filter
    fun D ↦ (span 𝕜 D).dualCoannihilator = W

/-- Membership amounts to having a presentation and the prescribed normal space. -/
@[simp] theorem mem_dualFacesOfNormal {D : Set (Dual 𝕜 E)} :
    D ∈ dualFacesOfNormal b W ↔
      Nonempty (DualFaceFiber b D) ∧ (span 𝕜 D).dualCoannihilator = W := by
  classical
  simp [dualFacesOfNormal, DualFaceFiber, nonempty_subtype]

end Faces

section Projection

variable [CommRing 𝕜] [Preorder 𝕜] [ZeroLEOneClass 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup V] [Module 𝕜 V]
  (b : ∀ p, Basis (J p) 𝕜 E) {f : E →ₗ[𝕜] V} (hf : Function.Surjective f)
  (r : ∀ D : ↥(dualFacesOfNormal b (LinearMap.ker f)), DualFaceFiber b D.val)

/-- Choose one presentation per geometric face with normal space `ker f`. Its
free vectors project to a basis of the target of `f`. -/
abbrev projectedBasis (D : ↥(dualFacesOfNormal b (LinearMap.ker f))) :
    Basis (r D).val.2 𝕜 V :=
  (b (r D).val.1).mapOfKerEqSpan hf (s := ↑(r D).val.2) (by
    refine (((mem_dualFacesOfNormal b _).mp D.property).2.symm.trans ?_)
    conv_lhs => rw [← (r D).property]
    rw [dualCoannihilator_span_dualFace, Finset.coe_compl])

/-- Evaluate the projected basis at a free index of the chosen presentation. -/
@[simp] theorem projectedBasis_apply (D : ↥(dualFacesOfNormal b (LinearMap.ker f)))
    (i : (r D).val.2) : projectedBasis b hf r D i = f (b (r D).val.1 i) :=
  mapOfKerEqSpan_apply _ _ _ i

-- The complementary indices are the normals of the chosen presentation.
private theorem apply_eq_zero_of_mem_compl (D : ↥(dualFacesOfNormal b (LinearMap.ker f)))
    (j) (hj : j ∈ (r D).val.2ᶜ) : f (b (r D).val.1 j) = 0 := by
  rw [← LinearMap.mem_ker]
  have he := ((mem_dualFacesOfNormal b _).mp D.property).2
  rw [← (r D).property, dualCoannihilator_span_dualFace] at he
  exact he.le (subset_span (Set.mem_image_of_mem _ hj))

/-- The free images generate the same submodule as all images, even with
coefficients in another semiring, for instance the integers. -/
theorem span_range_projectedBasis (S : Type*) [Semiring S] [Module S V]
    (D : ↥(dualFacesOfNormal b (LinearMap.ker f))) :
    span S (Set.range (projectedBasis b hf r D)) =
      span S (Set.range (f ∘ b (r D).val.1)) := by
  have he : ⇑(projectedBasis b hf r D) = (f ∘ b (r D).val.1) ∘ Subtype.val :=
    funext (projectedBasis_apply b hf r D)
  rw [he]
  exact (span_range_eq_span_range_comp_of_eq_zero _ fun j hj ↦
    apply_eq_zero_of_mem_compl b r D j (by simpa using hj)).symm

/-- Pulling back a point of the projected chamber gives exactly the original face. -/
theorem forall_nonneg_projectedBasis_iff (D : ↥(dualFacesOfNormal b (LinearMap.ker f)))
    (x : Dual 𝕜 V) :
    (∀ i, 0 ≤ x (projectedBasis b hf r D i)) ↔ x.comp f ∈ D.val := by
  have hz := apply_eq_zero_of_mem_compl b r D
  conv_rhs => rw [← (r D).property, mem_dualFace_iff]
  simp only [projectedBasis_apply, LinearMap.comp_apply]
  refine ⟨fun h ↦ ⟨fun j hj ↦ by rw [hz j hj, map_zero], fun j ↦ ?_⟩, fun h i ↦ h.2 i⟩
  by_cases hj : j ∈ (r D).val.2
  · exact h ⟨j, hj⟩
  rw [hz j (Finset.mem_compl.mpr hj), map_zero]

/-- Coordinates in the projected bases still have one sign if the original
bases have this property. -/
theorem projectedBasis_repr_sign
    (hs : ∀ p q j, (∀ i, 0 ≤ (b p).repr (b q j) i) ∨ ∀ i, (b p).repr (b q j) i ≤ 0)
    (D D' : ↥(dualFacesOfNormal b (LinearMap.ker f))) (j : (r D').val.2) :
    (∀ i, 0 ≤ (projectedBasis b hf r D).repr (projectedBasis b hf r D' j) i) ∨
      ∀ i, (projectedBasis b hf r D).repr (projectedBasis b hf r D' j) i ≤ 0 := by
  have he (i : (r D).val.2) : (projectedBasis b hf r D).repr (projectedBasis b hf r D' j) i =
      (b (r D).val.1).repr (b (r D').val.1 j) i.val := by
    rw [projectedBasis_apply]
    exact mapOfKerEqSpan_repr _ _ _ _ i
  simp only [he]
  exact (hs (r D).val.1 (r D').val.1 j).imp (fun h i ↦ h i) (fun h i ↦ h i)

end Projection

section Separation

variable [CommRing 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [PosMulStrictMono 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup V] [Module 𝕜 V]
  (b : ∀ p, Basis (J p) 𝕜 E) {f : E →ₗ[𝕜] V} (hf : Function.Surjective f)
  (r : ∀ D : ↥(dualFacesOfNormal b (LinearMap.ker f)), DualFaceFiber b D.val)

/-- A point of the open projected chamber recovers the indexing face as the
smallest ambient chamber face through its pullback. -/
theorem dualFaceAt_eq_of_forall_pos_projectedBasis
    (hs : ∀ p q j, (∀ i, 0 ≤ (b p).repr (b q j) i) ∨ ∀ i, (b p).repr (b q j) i ≤ 0)
    (D : ↥(dualFacesOfNormal b (LinearMap.ker f))) {x : Dual 𝕜 V}
    (hx : ∀ i, 0 < x (projectedBasis b hf r D i)) :
    dualFaceAt b (x.comp f) = D.val := by
  have hm := (forall_nonneg_projectedBasis_iff b hf r D x).mp fun i ↦ (hx i).le
  rw [← (r D).property, mem_dualFace_iff] at hm
  refine (dualFaceAt_eq b hm.2 (fun q _ ↦ hs _ q)).trans (Eq.trans ?_ (r D).property)
  apply congrArg (b (r D).val.1).dualFace
  ext i
  refine ⟨fun hi ↦ ?_, hm.1 i⟩
  by_contra hn
  have h := hx ⟨i, by simpa using hn⟩
  rw [projectedBasis_apply] at h
  exact h.ne' hi

/-- The interiors of different projected chambers are disjoint. -/
theorem pairwise_disjoint_open_projectedBasis
    (hs : ∀ p q j, (∀ i, 0 ≤ (b p).repr (b q j) i) ∨ ∀ i, (b p).repr (b q j) i ≤ 0) :
    Pairwise fun D D' ↦ Disjoint {x : Dual 𝕜 V | ∀ i, 0 < x (projectedBasis b hf r D i)}
      {x : Dual 𝕜 V | ∀ j, 0 < x (projectedBasis b hf r D' j)} := by
  intro D D' h
  refine Set.disjoint_left.mpr fun {x} hx hx' ↦ h (Subtype.ext ?_)
  exact (dualFaceAt_eq_of_forall_pos_projectedBasis b hf r hs D (x := x) hx).symm.trans
    (dualFaceAt_eq_of_forall_pos_projectedBasis b hf r hs D' hx')

end Separation

section Cover

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup V] [Module 𝕜 V]
  (b : ∀ p, Basis (J p) 𝕜 E) {f : E →ₗ[𝕜] V}

/-- Each functional on the target pulls back to a point of a face with normal
space exactly `ker f`. Coverage is needed only along the image of the dual map. -/
theorem exists_mem_dualFacesOfNormal
    (hker : LinearMap.ker f ∈ dualFaceNormals b)
    (hs : ∀ p q j, b q j ∈ LinearMap.ker f →
      (∀ i, 0 ≤ (b p).repr (b q j) i) ∨ ∀ i, (b p).repr (b q j) i ≤ 0)
    (hcov : ∀ x : Dual 𝕜 V, ∃ p, ∀ i, 0 ≤ x (f (b p i))) (x : Dual 𝕜 V) :
    ∃ D ∈ dualFacesOfNormal b (LinearMap.ker f), x.comp f ∈ D := by
  classical
  let v := fun u : Σ p, J p ↦ f (b u.1 u.2)
  obtain ⟨y, hy⟩ := Module.exists_dual_forall_apply_ne_zero (K := 𝕜)
    (fun u : {u // v u ≠ 0} ↦ v u) (fun u ↦ u.property)
  obtain ⟨ε, -, hz⟩ := x.exists_forall_lexicographic_sign y v
  let z := x + ε • y
  obtain ⟨p, hp⟩ := hcov z
  let s := {i | f (b p i) = 0}
  have he : {i | (z.comp f) (b p i) = 0} = s := by
    ext i
    simp only [s, Set.mem_ofPred_eq, LinearMap.comp_apply]
    constructor
    · intro h
      by_contra hn
      exact hy ⟨_, hn⟩ ((hz ⟨p, i⟩).2.mp h).2
    · intro h
      rw [h, map_zero]
  have hn : span 𝕜 (b p '' s) = LinearMap.ker f := by
    refine le_antisymm (span_le.mpr (Set.image_subset_iff.mpr fun _ hi ↦ hi)) ?_
    rw [← he]
    exact le_span_of_mem_dualFaceNormals b (x := z.comp f) (hs p) hp hker
      ((mem_dualAnnihilator _).mpr fun w hw ↦ by
        rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hw, map_zero])
  let u : DualFaceFiber b ((b p).dualFace s) := ⟨⟨p, s.toFinsetᶜ⟩, by simp⟩
  refine ⟨(b p).dualFace s, (mem_dualFacesOfNormal b _).mpr ⟨⟨u⟩, ?_⟩, ?_⟩
  · rw [dualCoannihilator_span_dualFace, hn]
  exact (b p).mem_dualFace_iff.mpr ⟨fun i hi ↦ by
    simp only [s, Set.mem_ofPred_eq] at hi
    rw [LinearMap.comp_apply, hi, map_zero],
    fun i ↦ ((hz ⟨p, i⟩).1.mp (hp i)).1⟩

/-- For any choice of presentations the closed projected chambers cover the dual. -/
theorem exists_forall_nonneg_projectedBasis (hf : Function.Surjective f)
    (r : ∀ D : ↥(dualFacesOfNormal b (LinearMap.ker f)), DualFaceFiber b D.val)
    (hker : LinearMap.ker f ∈ dualFaceNormals b)
    (hs : ∀ p q j, b q j ∈ LinearMap.ker f →
      (∀ i, 0 ≤ (b p).repr (b q j) i) ∨ ∀ i, (b p).repr (b q j) i ≤ 0)
    (hcov : ∀ x : Dual 𝕜 V, ∃ p, ∀ i, 0 ≤ x (f (b p i))) (x : Dual 𝕜 V) :
    ∃ D, ∀ i, 0 ≤ x (projectedBasis b hf r D i) := by
  obtain ⟨D, hD, hx⟩ := exists_mem_dualFacesOfNormal b hker hs hcov x
  exact ⟨⟨D, hD⟩, (forall_nonneg_projectedBasis_iff b hf r _ x).mpr hx⟩

end Cover

end Module.Basis
