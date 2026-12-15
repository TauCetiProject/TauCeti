/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Intersection
public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Isotropic witnesses to simultaneous intersection bounds

Over a parameter scheme mapping to a family of Grassmannians, a witness is
an isotropic subspace satisfying a dimension bound on its intersection with
each member of the family. For fixed codimension, the incidence conditions
cut out a closed subscheme of a relative Grassmannian. Proper projection
and a finite union give the closed locus of parameters with a nonzero
witness meeting each subspace in at least half the witness dimension. This adapts the
closed incidence argument in the proof of Lawrence and Venkatesh's Lemma 6.4, allowing
an arbitrary family of subspaces and imposing isotropy on the witness.

## References

* Brian Lawrence and Akshay Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), §6, Lemma 6.4 and its proof,
  pp. 33–34.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Scheme.IdealSheafData

namespace Module.Grassmannian

universe u

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {ι : Type*}
  {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) {l : ι → ℕ} (F : ∀ i, X ⟶ scheme R M (l i))
  (hF : ∀ i, F i ≫ toSpec R M (l i) = p) (ω : LinearMap.BilinForm R M) (k : ℕ) (s : ι → ℕ)

/-- The closed incidence subscheme for isotropic subspaces of codimension `k`
whose intersection with `F i` has codimension at most `s i` in the ambient space. -/
noncomputable def schemeIsotropicIntersectionLocus :
    (pullback (toSpec R M k) p).IdealSheafData :=
  (schemeIsotropicLocus k ω).comap (pullback.fst _ _) ⊔
    ⨆ i, (schemeIntersectionLocus R M k (l i) (s i)).comap
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ F i)
        (by rw [Category.assoc, hF, pullback.condition]))

variable {K : Type u} [Field K] [Algebra R K] (x : Spec (.of K) ⟶ X)
  (hx : x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R K)))
  (P : ∀ i, G(l i, K ⊗[R] M; K)) (hP : ∀ i, x ≫ F i = toSchemeHom (P i))

include hP in
/-- The incidence subscheme on field-valued points. -/
theorem schemeIsotropicIntersectionLocus_le_ker_lift_iff [FiniteDimensional K (K ⊗[R] M)]
    (N : G(k, K ⊗[R] M; K)) :
    schemeIsotropicIntersectionLocus p F hF ω k s ≤
      (pullback.lift (toSchemeHom N) x ((toSchemeHom_toSpec N).trans hx.symm)).ker ↔
      N.toSubmodule ≤ (ω.baseChange K).orthogonal N.toSubmodule ∧
        ∀ i, finrank K (K ⊗[R] M) ≤ s i + finrank K ↥(N.toSubmodule ⊓ (P i).toSubmodule) := by
  rw [schemeIsotropicIntersectionLocus, sup_le_iff, iSup_le_iff, ← le_map_iff_comap_le,
    map_ker, pullback.lift_fst, schemeIsotropicLocus_le_ker_toSchemeHom_iff]
  apply and_congr_right'
  refine forall_congr' fun i ↦ ?_
  rw [← le_map_iff_comap_le, map_ker, ← schemeIntersectionLocus_le_ker_lift_iff]
  apply iff_of_eq
  congr 2
  apply pullback.hom_ext <;> simp [hP]

variable [Module.Finite R M]

include hF in
/-- For a fixed codimension, the parameters with an isotropic witness to all
intersection bounds form a closed locus. At geometric points the witness can
be chosen over the very same algebraically closed field. -/
theorem exists_isClosed_isotropic_intersection :
    ∃ Z : Set X, IsClosed Z ∧
      ∀ {K : Type u} [Field K] [Algebra R K] [IsAlgClosed K] (x : Spec (.of K) ⟶ X),
        x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R K)) →
        ∀ P : ∀ i, G(l i, K ⊗[R] M; K), (∀ i, x ≫ F i = toSchemeHom (P i)) →
        (x (IsLocalRing.closedPoint K) ∈ Z ↔
          ∃ N : G(k, K ⊗[R] M; K), N.toSubmodule ≤ (ω.baseChange K).orthogonal N.toSubmodule ∧
            ∀ i, finrank K (K ⊗[R] M) ≤ s i + finrank K ↥(N.toSubmodule ⊓ (P i).toSubmodule)) := by
  let I := schemeIsotropicIntersectionLocus p F hF ω k s
  let π := I.subschemeι ≫ pullback.snd (toSpec R M k) p
  have : IsProper π := by unfold π; infer_instance
  refine ⟨Set.range π, π.isClosedMap.isClosed_range, ?_⟩
  intro K _ _ _ x hx P hP
  rw [← π.exists_comp_eq_iff_mem_range]
  constructor
  · rintro ⟨q, hq⟩
    let a := q ≫ I.subschemeι
    have ha : a ≫ pullback.snd _ _ = x := (Category.assoc _ _ _).trans hq
    have hb : (a ≫ pullback.fst _ _) ≫ toSpec R M k =
        Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ha, hx]
    obtain ⟨N, hN⟩ := exists_toSchemeHom_eq _ hb
    refine ⟨N, (schemeIsotropicIntersectionLocus_le_ker_lift_iff p F hF ω k s x hx P hP N).mp ?_⟩
    have he : pullback.lift (toSchemeHom N) x ((toSchemeHom_toSpec N).trans hx.symm) = a := by
      apply pullback.hom_ext <;> simp [hN, ha]
    rw [he]
    exact (ker_subschemeι I).ge.trans (Scheme.Hom.le_ker_comp _ _)
  · rintro ⟨N, hn⟩
    have h := (schemeIsotropicIntersectionLocus_le_ker_lift_iff p F hF ω k s x hx P hP N).mpr hn
    refine ⟨(pullback.lift (toSchemeHom N) x ((toSchemeHom_toSpec N).trans hx.symm)).toImage ≫
      inclusion h, ?_⟩
    simp [π, I]

include hF in
/-- **Closedness of the half-dimension incidence locus.** Over every geometric point
where the ambient space has dimension `n`, the closed set detects the existence of a nonzero
isotropic subspace meeting each given subspace in at least half its dimension.
For a vector space over a field, take `n` to be its dimension. The family
need not consist of Lagrangians and the form need not be alternating. -/
theorem exists_isClosed_isotropic_half_dimension (n : ℕ) :
    ∃ Z : Set X, IsClosed Z ∧ (n = 0 → Z = ∅) ∧
      ∀ {K : Type u} [Field K] [Algebra R K] [IsAlgClosed K], finrank K (K ⊗[R] M) = n →
      ∀ x : Spec (.of K) ⟶ X, x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R K)) →
      ∀ P : ∀ i, G(l i, K ⊗[R] M; K), (∀ i, x ≫ F i = toSchemeHom (P i)) →
      (x (IsLocalRing.closedPoint K) ∈ Z ↔
        ∃ W : Submodule K (K ⊗[R] M), W ≠ ⊥ ∧ W ≤ (ω.baseChange K).orthogonal W ∧
          ∀ i, finrank K W ≤ 2 * finrank K ↥(W ⊓ (P i).toSubmodule)) := by
  choose Z hc hZ using fun j : Fin n ↦
    exists_isClosed_isotropic_intersection p F hF ω j (fun _ ↦ (n + j.val) / 2)
  refine ⟨⋃ j, Z j, isClosed_iUnion_of_finite hc, ?_, ?_⟩
  · rintro rfl
    simp
  intro K _ _ _ hn x hx P hP
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨N, hiso, h⟩ := (hZ j x hx P hP).mp hj
    have hd := N.finrank_toSubmodule
    refine ⟨N.toSubmodule, fun he ↦ ?_, hiso, fun i ↦ ?_⟩
    · rw [he, finrank_bot] at hd
      omega
    · specialize h i
      omega
  · rintro ⟨W, hw, hiso, h⟩
    have hp := mt Submodule.finrank_eq_zero.mp hw
    have hd := W.finrank_quotient_add_finrank
    let j : Fin n := ⟨finrank K ((K ⊗[R] M) ⧸ W), by omega⟩
    let N : G(j.val, K ⊗[R] M; K) :=
      ⟨W, inferInstance, inferInstance, fun q ↦
        congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K) (M := (K ⊗[R] M) ⧸ W)) q⟩
    refine ⟨j, (hZ j x hx P hP).mpr ⟨N, hiso, fun i ↦ ?_⟩⟩
    dsimp only [N, j]
    specialize h i
    omega

end Module.Grassmannian
