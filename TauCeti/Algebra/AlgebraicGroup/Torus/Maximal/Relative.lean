/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Center
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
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

open CategoryTheory in
/-- The isomorphism `e : H ≃ₐc[k] K` induces a map from rational points of `K` to those of
`H`. The inverse image of `I` in `H` defines a torus maximal among those with rational points
in `T` if and only if `I` defines a torus in `K` maximal among those whose rational points
belong to the preimage of `T` under this map.
This is the relative analogue of `IsMaximalTorus.comapOfIso_iff`. -/
@[simp]
theorem _root_.BialgEquiv.isMaximalTorusIn_comapOfSurjective_iff
    {K : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k K} (e : H ≃ₐc[k] K) :
    IsMaximalTorusIn H T (I.comapOfSurjective e.toBialgHom e.surjective) ↔
      IsMaximalTorusIn K (e.toBialgHom.mapDomain ⁻¹' T) I := by
  let c := OrderEmbedding.ofMapLEIff
    (fun J : HopfIdeal k K ↦ J.comapOfSurjective e.toBialgHom e.surjective)
    (fun _ _ ↦ comapOfSurjective_le_comapOfSurjective_iff e.toBialgHom e.surjective)
  let P : Set (HopfIdeal k H) := {J | torusCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.quotient H J) ∧
      ↑(quotientPointsSubgroup H.obj J (CommAlgCat.of k k)) ⊆ T}
  have hsurj : P ⊆ Set.range c := fun J _ ↦
    ⟨_, comapOfSurjective_bialgEquiv_symm_apply J e⟩
  change Minimal (· ∈ P) (c I) ↔ _
  rw [c.minimal_apply_mem_iff hsurj, IsMaximalTorusIn]
  refine iff_of_eq (congrArg (fun p ↦ Minimal p I) (funext fun J ↦ propext ?_))
  change torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H
    (J.comapOfSurjective e.toBialgHom e.surjective)) ∧
    ↑(quotientPointsSubgroup H.obj (J.comapOfSurjective e.toBialgHom e.surjective)
      (CommAlgCat.of k k)) ⊆ T ↔ _
  refine and_congr ?_ ?_
  · let φ : H ≅ K := ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk e)
    have hφ : FiniteTypeCommHopfAlgCat.toBialgHom φ.hom = e.toBialgHom := by
      simp only [φ, FiniteTypeCommHopfAlgCat.toBialgHom, ObjectProperty.isoMk_hom,
        ObjectProperty.homMk_hom, _root_.CommHopfAlgCat.isoMk_hom, _root_.CommHopfAlgCat.hom_ofHom]
    have ψ := FiniteTypeCommHopfAlgCat.quotientIsoOfIso φ J
    simp only [hφ] at ψ
    exact (torusCommHopfAlgProperty k).prop_iff_of_iso ψ
  · have himage : quotientPointsSubgroup H.obj
        (J.comapOfSurjective e.toBialgHom e.surjective) (CommAlgCat.of k k) =
        (quotientPointsSubgroup K.obj J (CommAlgCat.of k k)).map e.toBialgHom.mapDomain :=
      BialgHom.quotientPointsSubgroup_comapOfSurjective_eq_map e.toBialgHom e.surjective J _
    rw [himage, Subgroup.coe_map, Set.image_subset_iff]

/-- The conjugate of `I` by `g` defines a torus maximal among those with rational points in
`T` if and only if `I` defines a torus maximal among those whose rational points are carried
into `T` by conjugation by `g`. -/
@[simp]
theorem isMaximalTorusIn_conjugate_iff (g : WithConv (H →ₐ[k] k)) :
    IsMaximalTorusIn H T (I.conjugate g) ↔ IsMaximalTorusIn H (MulAut.conj g ⁻¹' T) I := by
  rw [conjugate_eq_comapOfSurjective, BialgEquiv.isMaximalTorusIn_comapOfSurjective_iff]
  refine iff_of_eq (congrArg (fun U ↦ IsMaximalTorusIn H U I) ?_)
  ext x
  rw [Set.mem_preimage, Set.mem_preimage, HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self,
    MulAut.conj_apply]

/-- Transport relative maximality when the point condition after conjugation is given
by a membership test. In particular, this applies to conjugation by a member of a subgroup
when the condition is membership in that subgroup. -/
theorem IsMaximalTorusIn.conjugate (h : IsMaximalTorusIn H S I) (g : WithConv (H →ₐ[k] k))
    (hST : ∀ x : WithConv (H →ₐ[k] k), g * x * g⁻¹ ∈ T ↔ x ∈ S) :
    IsMaximalTorusIn H T (I.conjugate g) := by
  have he : MulAut.conj g ⁻¹' T = S := Set.ext fun x ↦ Set.mem_preimage.trans (hST x)
  rwa [isMaximalTorusIn_conjugate_iff, he]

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
  rw [isMaximalTorusIn_conjugate_iff]
  refine iff_of_eq (congrArg (fun U ↦ IsMaximalTorusIn H U I) ?_)
  ext x
  rw [Set.mem_preimage, MulAut.conj_apply, Set.mem_preimage, Set.mem_preimage,
    Set.centralizer_image, map_mul, map_mul, map_inv,
    ← MulAut.conj_apply]
  exact (MulAut.conj (ι g)).injective.mem_set_image

/-- If `I` is a maximal torus among those whose points map into the centralizer of `s`,
its conjugate by `g` is maximal for the centralizer of the conjugate of `s` by `ι g`. -/
theorem IsMaximalTorusIn.conjugate_centralizer
    (h : IsMaximalTorusIn H (ι ⁻¹' s.centralizer) I) (g : WithConv (H →ₐ[k] k)) :
    IsMaximalTorusIn H (ι ⁻¹' (MulAut.conj (ι g) '' s).centralizer) (I.conjugate g) :=
  (isMaximalTorusIn_conjugate_centralizer_iff g).mpr h

end Centralizer

end TauCeti.HopfIdeal
