/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Isometry
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.SpecialIsometry
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Algebra.Lie.Sl2.Generated
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.InvariantForm
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup.OrthogonalSum

/-!
# Special orthogonal conjugacy of zero-inclusive triples

The determinant on the orthogonal centralizer of a triple is surjective onto the two signs
exactly when the neutral endomorphism has a nonzero kernel. An odd-dimensional irreducible
summand gives the negative sign by negating that summand. If the neutral endomorphism is
invertible, composing the symmetric form with it gives a symplectic form preserved by the
centralizer. Thus every centralizing isometry has determinant one in the latter case.

The two determinant signs give all special orthogonal classes in the orthogonal orbit.
They give distinct classes exactly when the neutral endomorphism is invertible and the standard
module has positive dimension. Over an algebraically closed field, the dimensions of the standard
weight filtration determine the special orthogonal class whenever the neutral endomorphism
has a nonzero kernel.

## References

* D. Matvieievskyi, *On the affinization of a nilpotent orbit cover*, arXiv:2003.09356,
  Proposition 2.1.1 and the discussion that follows.
* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, proof of Lemma 10.9.
-/

public section

open LieAlgebra LieModule LinearMap LinearMap.BilinForm Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.IsSl2TripleOrZero

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
  {h e f h' e' f' : skewAdjointLieSubalgebra B}

private theorem exists_odd_nondegenerate_summand (t : IsSl2TripleOrZero h e f)
    (hs : B.IsSymm) (hB : B.Nondegenerate) (hk : ker (h : End K V) ≠ ⊥) :
    letI := LieRingModule.compLieHom V (t.toLieHom K)
    haveI := LieModule.compLieHom (R := K) V (t.toLieHom K)
    ∃ W : LieSubmodule K (SpecialLinear.sl (Fin 2) K) V,
      Odd (finrank K W) ∧ (B.restrict W.toSubmodule).Nondegenerate := by
  let := LieRingModule.compLieHom V (t.toLieHom K)
  have := LieModule.compLieHom (R := K) V (t.toLieHom K)
  have hinv : B.lieInvariant (SpecialLinear.sl (Fin 2) K) := fun A x y ↦ by
    simpa only [LieRingModule.compLieHom_apply] using
      B.lieInvariant_skewAdjointLieSubalgebra (t.toLieHom K A) x y
  obtain ⟨n, hn, hP⟩ := t.exists_even_primitive (K := K) (M := V) (by
    simpa only [LieSubalgebra.toEnd_eq, LieModule.toEnd_module_end, LieHom.id_apply] using hk)
  let := Submodule.nontrivial_iff_ne_bot.mpr hP
  have hnd := t.nondegenerate_primitiveForm B.lieInvariant_skewAdjointLieSubalgebra hB n
  have hsP := isSymm_primitiveForm_of_isSymm
    (h := h) (e := e) (f := f) B.lieInvariant_skewAdjointLieSubalgebra hs hn
  let := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  obtain ⟨⟨v, hv⟩, hvB⟩ := exists_bilinForm_self_ne_zero hnd.ne_zero (isSymm_iff.mp hsP)
  have hv₀ : v ≠ 0 := by
    intro hv₀
    exact hvB (by simp [primitiveForm_apply, hv₀])
  let P : (isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)).HasPrimitiveVectorWith
      v (n : K) :=
    ⟨hv₀, by simpa [LieRingModule.compLieHom_apply, End.mem_eigenspace_iff] using hv.2,
      by simpa [LieRingModule.compLieHom_apply, LinearMap.mem_ker] using hv.1⟩
  let W := LieSubmodule.lieSpan K (SpecialLinear.sl (Fin 2) K) ({v} : Set V)
  have hdim : finrank K W = n + 1 :=
    finrank_lieSpan_singleton (toLieSubalgebra_isSl2Triple_single_eq_top _) P
  have hvW : v ∈ W := LieSubmodule.subset_lieSpan (by simp)
  have hfW : ∀ w ∈ W, (toEnd K (skewAdjointLieSubalgebra B) V f) w ∈ W := by
    intro w hw
    have hw' := W.lie_mem (x := SpecialLinear.single 1 0 one_ne_zero 1) hw
    rw [LieRingModule.compLieHom_apply, t.toLieHom_single_one_zero K] at hw'
    exact hw'
  have hvfW (k : ℕ) : (toEnd K (skewAdjointLieSubalgebra B) V f ^ k) v ∈ W :=
    Module.End.pow_apply_mem_of_forall_mem k hfW v hvW
  have : LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) W := isIrreducible_lieSpan_singleton
    (toLieSubalgebra_isSl2Triple_single_eq_top _) P
  have hW : (B.restrict W.toSubmodule).Nondegenerate := by
    apply nondegenerate_of_lieInvariant_of_ne_zero (L := SpecialLinear.sl (Fin 2) K) (M := W)
    · intro A x y
      rw [BilinForm.restrict_apply, BilinForm.restrict_apply]
      rw [LinearMap.domRestrict_apply, LinearMap.domRestrict_apply, LieSubmodule.coe_bracket,
        LieSubmodule.coe_bracket]
      exact hinv A x y
    · intro hz
      apply hvB
      rw [primitiveForm_apply]
      have hzero := DFunLike.congr_fun (DFunLike.congr_fun hz ⟨v, hvW⟩) ⟨_, hvfW n⟩
      rw [BilinForm.restrict_apply, LinearMap.domRestrict_apply, BilinForm.zero_apply] at hzero
      exact hzero
  exact ⟨W, hdim.symm ▸ hn.add_odd odd_one, hW⟩

private theorem exists_isometryDet_eq_neg_one_conj_eq_of_ker_ne_bot (t : IsSl2TripleOrZero h e f)
    (hs : B.IsSymm) (hB : B.Nondegenerate) (hk : ker (h : End K V) ≠ ⊥) :
    ∃ g : B.isometryGroup, B.isometryDet g = -1 ∧
      ∀ X : skewAdjointLieSubalgebra B, X = h ∨ X = e ∨ X = f →
        (g : V ≃ₗ[K] V).conj (X : End K V) = X := by
  let := LieRingModule.compLieHom V (t.toLieHom K)
  have := LieModule.compLieHom (R := K) V (t.toLieHom K)
  have hinv : B.lieInvariant (SpecialLinear.sl (Fin 2) K) := fun A x y ↦ by
    simpa only [LieRingModule.compLieHom_apply] using
      B.lieInvariant_skewAdjointLieSubalgebra (t.toLieHom K A) x y
  obtain ⟨W, hodd, hW⟩ := exists_odd_nondegenerate_summand t hs hB hk
  let U := W.toSubmodule.orthogonalBilin B
  have hcomp : IsCompl W.toSubmodule U := by
    simpa only [U, BilinForm.orthogonal] using
      B.isCompl_orthogonal_of_restrict_nondegenerate hs.isRefl hW
  let J := W.toSubmodule.prodEquivOfIsCompl U hcomp
  have hJ (z : W × U) : J z = (z.1 : V) + (z.2 : V) :=
    W.toSubmodule.coe_prodEquivOfIsCompl' _ hcomp z
  let p : (B.domRestrict₁₂ W.toSubmodule W.toSubmodule).isometryGroup ×
      (B.domRestrict₁₂ U U).isometryGroup :=
    (⟨LinearEquiv.neg K, (B.domRestrict₁₂ _ _).neg_mem_isometryGroup⟩, 1)
  let g : B.isometryGroup := LinearMap.isometryGroupProdHom hs.isRefl hcomp p
  let r : V ≃ₗ[K] V := g
  have hr (x : W × U) : r (J x) = J (-x.1, x.2) := by
    rw [hJ, hJ, LieSubmodule.coe_neg]
    have hact := LinearMap.isometryGroupProdHom_apply_add hs.isRefl hcomp p x.1 x.2
    simp only [p, Subgroup.coe_one, LinearEquiv.neg_apply, Submodule.coe_neg] at hact
    exact hact
  refine ⟨g, ?_, fun X hX ↦ ?_⟩
  · let D := (LinearEquiv.neg K (M := W)).prodCongr (LinearEquiv.refl K U)
    rw [isometryDet_apply]
    have hr' : (g : V ≃ₗ[K] V) = (J.symm.trans D).trans J := by
      ext x
      obtain ⟨z, rfl⟩ := J.surjective x
      simpa [D] using hr z
    rw [hr', LinearEquiv.det_conj]
    simp only [D, LinearEquiv.det_prodCongr, LinearEquiv.det_refl, mul_one]
    rw [LinearEquiv.det_eq_pow_of_forall_eq_smul _ (-1) (by simp), hodd.neg_one_pow]
  · have hc (A : SpecialLinear.sl (Fin 2) K) (x : V) : r ⁅A, x⁆ = ⁅A, r x⁆ := by
      obtain ⟨a, rfl⟩ := J.surjective x
      have hU : ∀ y ∈ U, ⁅A, y⁆ ∈ U := by
        unfold U
        rw [← BilinForm.orthogonal, ← InvariantForm.orthogonal_toSubmodule B hinv W]
        exact fun _ hy ↦ (InvariantForm.orthogonal B hinv W).lie_mem hy
      have hj (z : W × U) : ⁅A, J z⁆ = J ((⁅A, z.1⁆ : W), ⟨⁅A, (z.2 : V)⁆, hU _ z.2.property⟩) := by
        simp only [hJ, lie_add, LieSubmodule.coe_bracket]
      rw [hj, hr, hr, hj, lie_neg]
    have hcomm (A : SpecialLinear.sl (Fin 2) K) :
        r.conj (t.toLieHom K A : End K V) = (t.toLieHom K A : End K V) := by
      ext x
      simpa [LinearEquiv.conj_apply_apply, LieRingModule.compLieHom_apply] using hc A (r.symm x)
    rcases hX with rfl | rfl | rfl
    · simpa using hcomm (SpecialLinear.singleSubSingle 0 1 1)
    · simpa using hcomm (SpecialLinear.single 0 1 zero_ne_one 1)
    · simpa using hcomm (SpecialLinear.single 1 0 one_ne_zero 1)

/-- The orthogonal centralizer of a triple contains an isometry of determinant minus one exactly
when the neutral endomorphism has nonzero kernel on the standard module. -/
theorem exists_isometryDet_eq_neg_one_conj_eq_iff (t : IsSl2TripleOrZero h e f)
    (hs : B.IsSymm) (hB : B.Nondegenerate) :
    (∃ g : B.isometryGroup, B.isometryDet g = -1 ∧
      (g : V ≃ₗ[K] V).conj (h : End K V) = h ∧
      (g : V ≃ₗ[K] V).conj (e : End K V) = e ∧ (g : V ≃ₗ[K] V).conj (f : End K V) = f) ↔
      ker (h : End K V) ≠ ⊥ := by
  refine ⟨fun ⟨g, hd, hh, _, _⟩ hk ↦ ?_, fun hk ↦ ?_⟩
  · have hdet := hs.isometryDet_eq_one_of_ker_eq_bot hB (A := (h : End K V)) (by
      rw [← mem_skewAdjointSubmodule, ← skewAdjointLieSubalgebra_toSubmodule,
        LieSubalgebra.mem_toSubmodule]
      exact h.property) hk g hh
    exact (notMem_specialIsometryWithin_iff two_ne_zero hB.1).mpr hd
      (mem_specialIsometryWithin_iff.mpr (by simpa only [← isometryDet_apply] using hdet))
  · obtain ⟨g, hd, hg⟩ := exists_isometryDet_eq_neg_one_conj_eq_of_ker_ne_bot t hs hB hk
    exact ⟨g, hd, hg h (Or.inl rfl), hg e (Or.inr (Or.inl rfl)), hg f (Or.inr (Or.inr rfl))⟩

/-- Two orthogonal conjugates of a triple are special orthogonally conjugate exactly when the
two conjugators have the same determinant or the neutral endomorphism has nonzero kernel. -/
theorem exists_specialIsometryWithin_conj_eq_iff (t : IsSl2TripleOrZero h e f)
    (hs : B.IsSymm) (hB : B.Nondegenerate) (a b : B.isometryGroup) :
    (∃ g ∈ B.specialIsometryWithin,
      (g : V ≃ₗ[K] V).conj ((a : V ≃ₗ[K] V).conj (h : End K V)) =
        (b : V ≃ₗ[K] V).conj (h : End K V) ∧
      (g : V ≃ₗ[K] V).conj ((a : V ≃ₗ[K] V).conj (e : End K V)) =
        (b : V ≃ₗ[K] V).conj (e : End K V) ∧
      (g : V ≃ₗ[K] V).conj ((a : V ≃ₗ[K] V).conj (f : End K V)) =
        (b : V ≃ₗ[K] V).conj (f : End K V)) ↔
      B.isometryDet a = B.isometryDet b ∨ ker (h : End K V) ≠ ⊥ := by
  have conj_mul (u v : B.isometryGroup) (X : End K V) :
      (↑(u * v) : V ≃ₗ[K] V).conj X =
        (u : V ≃ₗ[K] V).conj ((v : V ≃ₗ[K] V).conj X) := by
    rw [Subgroup.coe_mul, LinearEquiv.mul_eq_trans, ← LinearEquiv.conj_trans,
      LinearEquiv.trans_apply]
  constructor
  · rintro ⟨g, hg, hh, _, _⟩
    by_cases hk : ker (h : End K V) = ⊥
    · left
      let c := b⁻¹ * (g * a)
      have hc : (c : V ≃ₗ[K] V).conj (h : End K V) = h := by
        simp only [c, conj_mul, hh, Subgroup.coe_inv, ← LinearEquiv.symm_eq_inv,
          LinearEquiv.conj_symm_conj]
      have hdet := hs.isometryDet_eq_one_of_ker_eq_bot hB (A := (h : End K V)) (by
        rw [← mem_skewAdjointSubmodule, ← skewAdjointLieSubalgebra_toSubmodule,
          LieSubalgebra.mem_toSubmodule]
        exact h.property) hk c hc
      have hgdet : B.isometryDet g = 1 := by
        rw [isometryDet_apply]
        exact mem_specialIsometryWithin_iff.mp hg
      simp only [c, map_mul, map_inv, hgdet, one_mul, inv_mul_eq_one] at hdet
      exact hdet.symm
    · exact Or.inr hk
  · intro H
    suffices ∃ c : B.isometryGroup, B.isometryDet c = (B.isometryDet b)⁻¹ * B.isometryDet a ∧
        (c : V ≃ₗ[K] V).conj (h : End K V) = h ∧
        (c : V ≃ₗ[K] V).conj (e : End K V) = e ∧ (c : V ≃ₗ[K] V).conj (f : End K V) = f by
      obtain ⟨c, hd, hh, he, hf⟩ := this
      refine ⟨b * c * a⁻¹, mem_specialIsometryWithin_iff.mpr ?_, ?_⟩
      · simp [← isometryDet_apply, hd, mul_assoc]
      · have hc (X : End K V) (hx : (c : V ≃ₗ[K] V).conj X = X) :
            (↑(b * c * a⁻¹) : V ≃ₗ[K] V).conj ((a : V ≃ₗ[K] V).conj X) =
              (b : V ≃ₗ[K] V).conj X := by
          simp only [conj_mul, Subgroup.coe_inv, ← LinearEquiv.symm_eq_inv,
            LinearEquiv.conj_symm_conj, hx]
        exact ⟨hc _ hh, hc _ he, hc _ hf⟩
    rcases eq_or_ne (B.isometryDet a) (B.isometryDet b) with hab | hab
    · refine ⟨1, by simp [hab], ?_⟩
      simp only [Subgroup.coe_one, LinearEquiv.one_eq_refl, LinearEquiv.conj_refl, and_self]
    · obtain ⟨c, hc, hh, he, hf⟩ :=
        (t.exists_isometryDet_eq_neg_one_conj_eq_iff hs hB).2 (H.resolve_left hab)
      refine ⟨c, ?_, hh, he, hf⟩
      have hratio := (notMem_specialIsometryWithin_iff two_ne_zero hB.1 (g := b⁻¹ * a)).mp
        (by simpa only [mem_specialIsometryWithin_iff, ← isometryDet_apply, map_mul, map_inv,
          inv_mul_eq_one] using hab.symm)
      simpa only [map_mul, map_inv] using hc.trans hratio.symm

/-- The orthogonal orbit splits into two special orthogonal classes exactly when the neutral
endomorphism is injective and the standard module has positive dimension. Splitting is expressed
by the existence of an orthogonal conjugate outside the special orthogonal orbit. -/
theorem exists_not_exists_specialIsometryWithin_conj_eq_iff (t : IsSl2TripleOrZero h e f)
    (hs : B.IsSymm) (hB : B.Nondegenerate) :
    (∃ r : B.isometryGroup, ¬ ∃ g ∈ B.specialIsometryWithin,
      (g : V ≃ₗ[K] V).conj (h : End K V) = (r : V ≃ₗ[K] V).conj (h : End K V) ∧
      (g : V ≃ₗ[K] V).conj (e : End K V) = (r : V ≃ₗ[K] V).conj (e : End K V) ∧
      (g : V ≃ₗ[K] V).conj (f : End K V) = (r : V ≃ₗ[K] V).conj (f : End K V)) ↔
      ker (h : End K V) = ⊥ ∧ 0 < finrank K V := by
  classical
  have hcriterion (r : B.isometryGroup) := t.exists_specialIsometryWithin_conj_eq_iff hs hB 1 r
  simp only [Subgroup.coe_one, LinearEquiv.one_eq_refl, LinearEquiv.conj_refl, map_one]
    at hcriterion
  simp_rw [hcriterion, not_or, not_not]
  constructor
  · rintro ⟨r, hr, hk⟩
    refine ⟨hk, Module.finrank_pos_iff.mpr ?_⟩
    by_contra hV
    have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hV
    have hr₁ : r = 1 := Subtype.ext (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _)
    exact hr (by rw [hr₁, map_one])
  · rintro ⟨hk, hV⟩
    have : Nontrivial V := Module.finrank_pos_iff.mp hV
    obtain ⟨r, hr⟩ := hs.exists_isometryDet_eq_neg_one
    have hr' := (notMem_specialIsometryWithin_iff two_ne_zero hB.1).mpr hr
    refine ⟨r, ?_, hk⟩
    simpa only [mem_specialIsometryWithin_iff, ← isometryDet_apply, eq_comm] using hr'

variable [IsAlgClosed K]

/-- Over an algebraically closed field, if the neutral endomorphism has nonzero kernel, the
dimensions of the standard weight filtration determine the triple up to conjugacy by
determinant-one isometries. -/
theorem finrank_weightFiltration_eq_iff_exists_specialIsometryWithin
    (t : IsSl2TripleOrZero h e f) (t' : IsSl2TripleOrZero h' e' f')
    (hs : B.IsSymm) (hB : B.Nondegenerate) (hk : ker (h : End K V) ≠ ⊥) :
    (∀ i : ℤ, finrank K (weightFiltration K h V i) = finrank K (weightFiltration K h' V i)) ↔
      ∃ g ∈ B.specialIsometryWithin, (g : V ≃ₗ[K] V).conj (h : End K V) = h' ∧
        (g : V ≃ₗ[K] V).conj (e : End K V) = e' ∧ (g : V ≃ₗ[K] V).conj (f : End K V) = f' := by
  have hO := t.finrank_weightFiltration_eq_iff_exists_isometry hB (ε := 1)
    (fun x y ↦ by rw [one_mul, hs.eq]) t'
  refine ⟨fun hd ↦ ?_, fun ⟨g, _, hh, he, hf⟩ ↦ hO.mpr ⟨g, g.property, hh, he, hf⟩⟩
  obtain ⟨g, hg, hh, he, hf⟩ := hO.mp hd
  obtain ⟨u, hu, kuh, kue, kuf⟩ :=
    (t.exists_specialIsometryWithin_conj_eq_iff hs hB 1 ⟨g, hg⟩).mpr (Or.inr hk)
  simp only [Subgroup.coe_one, LinearEquiv.one_eq_refl, LinearEquiv.conj_refl] at kuh kue kuf
  exact ⟨u, hu, kuh.trans hh, kue.trans he, kuf.trans hf⟩

end TauCeti.IsSl2TripleOrZero
