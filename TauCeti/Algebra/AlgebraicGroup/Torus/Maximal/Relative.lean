/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Center
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation

/-!
# Maximal tori subject to a condition on points

For a subset `S` of the rational points, consider the algebraic tori whose
rational points lie in `S`. Maximality is by inclusion of algebraic subgroups,
so it is minimality of the defining Hopf ideal. This differs from asking that
a maximal torus of the ambient group happen to have points in `S`.

Over the complex numbers one can take `S` to be the subgroup commuting with
the image of a real Weil parameter, as in Adams and Vogan, (6.12).
-/

public section

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)

open TauCeti.CommHopfAlgCat

/-- The quotient by `I` defines a torus maximal among the tori whose rational
points lie in `S`. Only rational points are tested, even over nonclosed fields. -/
def IsMaximalTorusIn (S : Set (WithConv (H →ₐ[k] k))) (I : HopfIdeal k H) : Prop :=
  Minimal (fun J : HopfIdeal k H ↦
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) ∧
      ↑(quotientPointsSubgroup H.obj J (CommAlgCat.of k k)) ⊆ S) I

variable {H} {S T : Set (WithConv (H →ₐ[k] k))} {I : HopfIdeal k H}

/-- Maximality is tested against all algebraic tori satisfying the same point condition. -/
theorem isMaximalTorusIn_iff :
    IsMaximalTorusIn H S I ↔
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) ∧
      ↑(quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) ⊆ S ∧
      ∀ J : HopfIdeal k H,
        torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) →
        ↑(quotientPointsSubgroup H.obj J (CommAlgCat.of k k)) ⊆ S → J ≤ I → I = J := by
  rw [IsMaximalTorusIn, minimal_iff]
  exact ⟨fun h ↦ ⟨h.1.1, h.1.2, fun _ hJ hS ↦ h.2 ⟨hJ, hS⟩⟩,
    fun h ↦ ⟨⟨h.1, h.2.1⟩, fun J hJ ↦ h.2.2 J hJ.1 hJ.2⟩⟩

theorem IsMaximalTorusIn.points_subset (h : IsMaximalTorusIn H S I) :
    ↑(quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) ⊆ S :=
  h.1.2

@[simp]
theorem isMaximalTorusIn_univ_iff :
    IsMaximalTorusIn H Set.univ I ↔ IsMaximalTorus k H.obj I := by
  rw [isMaximalTorus_iff]
  constructor
  · intro h
    exact ⟨h.1.1, fun J hJ hJI ↦ h.2 ⟨hJ, Set.subset_univ _⟩ hJI⟩
  · rintro ⟨hI, h⟩
    exact ⟨⟨hI, Set.subset_univ _⟩, fun _ hJ hJI ↦ h _ hJ.1 hJI⟩

/-- An ambient maximal torus is maximal under any point condition it satisfies. -/
theorem IsMaximalTorus.in_set (h : IsMaximalTorus k H.obj I)
    (hS : ↑(quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) ⊆ S) :
    IsMaximalTorusIn H S I := by
  rw [isMaximalTorus_iff] at h
  exact ⟨⟨h.1, hS⟩, fun _ hJ hJI ↦ h.2 _ hJ.1 hJI⟩

private theorem quotientPointsSubgroup_conjugate_subset_iff
    {R A : Type*} [CommRing R] [CommRing A] [HopfAlgebra R A]
    {I : HopfIdeal R A} {S T : Set (WithConv (A →ₐ[R] R))} (g : WithConv (A →ₐ[R] R))
    (hST : ∀ x : WithConv (A →ₐ[R] R), g * x * g⁻¹ ∈ T ↔ x ∈ S) :
    ↑(quotientPointsSubgroup (_root_.CommHopfAlgCat.of R A) (I.conjugate g)
        (CommAlgCat.of R R)) ⊆ T ↔
      ↑(quotientPointsSubgroup (_root_.CommHopfAlgCat.of R A) I (CommAlgCat.of R R)) ⊆ S := by
  constructor
  · intro h x hx
    exact (hST x).mp (h ((CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff I g x).mpr hx))
  · intro h y hy
    obtain ⟨x, rfl⟩ := (MulAut.conj g).surjective y
    exact (hST x).mpr (h ((CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff I g x).mp hy))

/-- Conjugation transports maximality together with the condition on points. -/
theorem IsMaximalTorusIn.conjugate (h : IsMaximalTorusIn H S I) (g : WithConv (H →ₐ[k] k))
    (hST : ∀ x : WithConv (H →ₐ[k] k), g * x * g⁻¹ ∈ T ↔ x ∈ S) :
    IsMaximalTorusIn H T (I.conjugate g) := by
  refine ⟨⟨(torusCommHopfAlgProperty k).prop_of_iso
    (I.quotientConjugationIso (I.conjugate g) g rfl).symm h.1.1,
    (quotientPointsSubgroup_conjugate_subset_iff g hST).mpr h.points_subset⟩, ?_⟩
  intro J hJ hJI
  rw [conjugate_le_iff_le_conjugate_inv]
  apply h.2
  · refine ⟨(torusCommHopfAlgProperty k).prop_of_iso
      (J.quotientConjugationIso (J.conjugate g⁻¹) g⁻¹ rfl).symm hJ.1, ?_⟩
    apply (quotientPointsSubgroup_conjugate_subset_iff g hST).mp
    rw [conjugate_conjugate_inv]
    exact hJ.2
  · simpa only [conjugate_inv_conjugate] using conjugate_mono g⁻¹ hJI

section Centralizer

variable {L : Type*}

/-- A torus centralizes a set in the larger group if and only if the set lies
in the centralizer of the image of the torus. For a Weil parameter the latter
condition expresses factorization through the corresponding Levi. -/
theorem isMaximalTorusIn_preimage_centralizer_iff [Mul L]
    (ι : WithConv (H →ₐ[k] k) → L) (s : Set L) :
    IsMaximalTorusIn H (ι ⁻¹' s.centralizer) I ↔
      Minimal (fun J : HopfIdeal k H ↦
        torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) ∧
        s ⊆ (ι '' ↑(quotientPointsSubgroup H.obj J (CommAlgCat.of k k))).centralizer) I := by
  unfold IsMaximalTorusIn
  have swap (T : Set (WithConv (H →ₐ[k] k))) :
      T ⊆ ι ⁻¹' s.centralizer ↔ s ⊆ (ι '' T).centralizer := by
    rw [← Set.image_subset_iff]
    have adj {A B : Set L} (h : A ⊆ B.centralizer) : B ⊆ A.centralizer :=
      Set.subset_centralizer_centralizer.trans (Set.centralizer_subset h)
    exact ⟨adj, adj⟩
  simp only [swap]

/-- Conjugating a subset of the ambient group by a dual point transports
a maximal torus of its centralizer by the same conjugation. -/
theorem IsMaximalTorusIn.conjugate_centralizer [Group L]
    {ι : WithConv (H →ₐ[k] k) →* L} {s : Set L}
    (h : IsMaximalTorusIn H (ι ⁻¹' s.centralizer) I) (g : WithConv (H →ₐ[k] k)) :
    IsMaximalTorusIn H (ι ⁻¹' (MulAut.conj (ι g) '' s).centralizer) (I.conjugate g) := by
  apply h.conjugate g
  intro x
  simp only [Set.mem_preimage, Set.mem_centralizer_iff, Set.forall_mem_image]
  refine forall_congr' fun y ↦ forall_congr' fun _ ↦ ?_
  rw [map_mul, map_mul, map_inv]
  simpa only [map_mul, MulAut.conj_apply] using
    ((MulAut.conj (ι g)).injective.eq_iff (a := y * ι x) (b := ι x * y))

end Centralizer

end TauCeti.HopfIdeal
