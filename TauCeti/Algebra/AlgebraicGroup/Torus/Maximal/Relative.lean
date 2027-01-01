/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Center
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
import TauCeti.Algebra.AlgebraicGroup.Torus.RationalPoints
import TauCeti.Algebra.Group.Center

/-!
# Maximal tori subject to a condition on points

For a subset `S` of the rational points, consider the algebraic tori whose
rational points lie in `S`. Maximality is by inclusion of algebraic subgroups,
so it is minimality of the defining Hopf ideal. This differs from asking that
a maximal torus of the ambient group happen to have points in `S`.

Over the complex numbers one can take `S` to be the subgroup commuting with
the image of a real Weil parameter, as in Adams and Vogan, (6.12).

## References

* J. Adams and D. A. Vogan, Jr., *Contragredient representations and characterizing the
  local Langlands correspondence*, arXiv:1201.0496, (6.12).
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

/-- The quotient defining a relatively maximal torus is a torus. -/
theorem IsMaximalTorusIn.torus (h : IsMaximalTorusIn H S I) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) :=
  h.1.1

/-- The rational points of a relatively maximal torus satisfy the given condition. -/
theorem IsMaximalTorusIn.points_subset (h : IsMaximalTorusIn H S I) :
    ↑(quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) ⊆ S :=
  h.1.2

/-- With no restriction on rational points, relative maximality is maximality among
all tori of the ambient group. -/
@[simp]
theorem isMaximalTorusIn_univ_iff :
    IsMaximalTorusIn H Set.univ I ↔ IsMaximalTorus k H.obj I := by
  rw [isMaximalTorus_iff]
  constructor
  · intro h
    exact ⟨h.torus, fun J hJ hJI ↦ h.2 ⟨hJ, Set.subset_univ _⟩ hJI⟩
  · rintro ⟨hI, h⟩
    exact ⟨⟨hI, Set.subset_univ _⟩, fun _ hJ hJI ↦ h _ hJ.1 hJI⟩

/-- A torus maximal under a point condition remains maximal under a stronger condition
if all its rational points satisfy that condition. -/
theorem IsMaximalTorusIn.mono (h : IsMaximalTorusIn H T I) (hST : S ⊆ T)
    (hS : ↑(quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) ⊆ S) :
    IsMaximalTorusIn H S I :=
  Minimal.mono h (fun _ hJ ↦ ⟨hJ.1, hJ.2.trans hST⟩) ⟨h.torus, hS⟩

/-- An ambient maximal torus is maximal under any point condition it satisfies. -/
theorem IsMaximalTorus.isMaximalTorusIn (h : IsMaximalTorus k H.obj I)
    (hS : ↑(quotientPointsSubgroup H.obj I (CommAlgCat.of k k)) ⊆ S) :
    IsMaximalTorusIn H S I :=
  (isMaximalTorusIn_univ_iff.mpr h).mono (Set.subset_univ _) hS

/-- Conjugation transports maximality together with the condition on points. -/
theorem IsMaximalTorusIn.conjugate (h : IsMaximalTorusIn H S I) (g : WithConv (H →ₐ[k] k))
    (hST : ∀ x : WithConv (H →ₐ[k] k), g * x * g⁻¹ ∈ T ↔ x ∈ S) :
    IsMaximalTorusIn H T (I.conjugate g) := by
  refine ⟨⟨(torusCommHopfAlgProperty k).prop_of_iso
    (I.quotientConjugationIso (I.conjugate g) g rfl).symm h.torus,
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

/-- Conjugation by `g` identifies maximal tori under a point condition with maximal tori under
the transported condition. -/
theorem isMaximalTorusIn_conjugate_iff (g : WithConv (H →ₐ[k] k))
    (hST : ∀ x : WithConv (H →ₐ[k] k), g * x * g⁻¹ ∈ T ↔ x ∈ S) :
    IsMaximalTorusIn H T (I.conjugate g) ↔ IsMaximalTorusIn H S I := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conjugate g hST⟩
  rw [← conjugate_inv_conjugate I g]
  apply h.conjugate g⁻¹
  intro x
  simpa only [inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using
    (hST (g⁻¹ * x * g)).symm

section Centralizer

variable {L : Type*}

/-- A torus is maximal among those whose points map into the centralizer of `s` if and only if
it is maximal among the tori for which `s` centralizes the image of the points. -/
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

variable [Group L] {ι : WithConv (H →ₐ[k] k) →* L} {s : Set L}

/-- The conjugate of `I` by `g` is maximal for the centralizer of the conjugate of `s` by `ι g`
if and only if `I` is maximal for the centralizer of `s`. -/
theorem isMaximalTorusIn_conjugate_centralizer_iff (g : WithConv (H →ₐ[k] k)) :
    IsMaximalTorusIn H (ι ⁻¹' (MulAut.conj (ι g) '' s).centralizer) (I.conjugate g) ↔
      IsMaximalTorusIn H (ι ⁻¹' s.centralizer) I := by
  apply isMaximalTorusIn_conjugate_iff
  intro x
  rw [Set.mem_preimage, Set.mem_preimage, Set.centralizer_image, map_mul, map_mul, map_inv,
    ← MulAut.conj_apply]
  exact (MulAut.conj (ι g)).injective.mem_set_image

/-- If `I` is a maximal torus among those whose points map into the centralizer of `s`,
its conjugate by `g` is maximal for the centralizer of the conjugate of `s` by `ι g`. -/
theorem IsMaximalTorusIn.conjugate_centralizer
    (h : IsMaximalTorusIn H (ι ⁻¹' s.centralizer) I) (g : WithConv (H →ₐ[k] k)) :
    IsMaximalTorusIn H (ι ⁻¹' (MulAut.conj (ι g) '' s).centralizer) (I.conjugate g) :=
  (isMaximalTorusIn_conjugate_centralizer_iff g).mpr h

/-- Over an infinite field, let `I` define a torus that is maximal among those whose rational points
centralize `s`. Then each element of `s` centralizes this torus as a closed subgroup scheme, because
its rational points are dense. -/
theorem IsMaximalTorusIn.subset_centralizerPoints [Infinite k] {s : Set (WithConv (H →ₐ[k] k))}
    (h : IsMaximalTorusIn H s.centralizer I) : s ⊆ I.centralizerPoints := fun g hg ↦ by
  rw [SetLike.mem_coe, mem_centralizerPoints_iff_centralizerHopfIdeal_le_ker,
    ← BialgHom.pointCentralizer_image_mapDomain _ (T := Set.univ) fun c hc ↦
      vanishingIdeal_top_eq_bot_iff.mp h.torus.vanishingIdeal_top_eq_bot c fun t ↦
        hc (WithConv.toConv t) (Set.mem_univ _)]
  refine (mem_quotientPointsSubgroup_iff_toIdeal_le_ker (.of k H) _ (CommAlgCat.of k k) g).mp ?_
  rw [quotientPointsSubgroup_pointCentralizer, Subgroup.mem_centralizer_iff]
  rintro _ ⟨t, _, rfl⟩
  refine (h.points_subset ?_ g hg).symm
  exact (mem_quotientPointsSubgroup_iff _ _ _ _).mpr
    ((mem_range_mapDomain_mkBialgHom_iff I).mp ⟨t, rfl⟩)

end Centralizer

end TauCeti.HopfIdeal
