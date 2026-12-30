/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Isometry
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.SpecialIsometry
import TauCeti.Algebra.Lie.Dual
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Algebra.Lie.Sl2.Generated
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.InvariantForm

/-!
# Special orthogonal conjugacy of zero-inclusive triples

The determinant on the orthogonal centralizer of a triple is surjective onto the two signs
exactly when the neutral endomorphism has a nonzero kernel. An odd-dimensional irreducible
summand gives the negative sign by negating that summand. If the neutral endomorphism is
invertible, composing the symmetric form with it gives a symplectic form preserved by the
centralizer. Thus every centralizing isometry has determinant one in the latter case.

The two determinant signs give all special orthogonal classes in the orthogonal orbit.
They give distinct classes exactly when the neutral endomorphism is invertible and the standard
module has positive dimension. The weight filtration on the standard module therefore suffices
for special orthogonal conjugacy whenever the neutral endomorphism has a nonzero kernel.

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

private theorem det_eq_one_of_ker_eq_bot (hs : B.IsSymm) (hB : B.Nondegenerate)
    (hk : ker (h : End K V) = ⊥) (g : B.isometryGroup)
    (hg : (g : V ≃ₗ[K] V).conj (h : End K V) = h) :
    B.isometryDet g = 1 := by
  let A : LinearMap.BilinForm K V := B.compl₁₂ (h : End K V) LinearMap.id
  have hA : A.IsAlt := fun x ↦ by
    have hx := skewAdjointLieSubalgebra.apply_left h x x
    rw [hs.eq x ((h : End K V) x), eq_neg_iff_add_eq_zero, ← two_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left two_ne_zero
  have hi := ker_eq_bot.mp hk
  have hj := LinearMap.surjective_of_injective hi
  have hAnd : A.Nondegenerate := ⟨fun x hx ↦ hi (by simpa using hB.1 _ hx), fun y hy ↦
    hB.2 y fun z ↦ by obtain ⟨x, rfl⟩ := hj z; exact hy x⟩
  have hc (x : V) : (g : V ≃ₗ[K] V) ((h : End K V) x) =
      (h : End K V) ((g : V ≃ₗ[K] V) x) := by
    simpa [LinearEquiv.conj_apply] using DFunLike.congr_fun hg ((g : V ≃ₗ[K] V) x)
  let u : A.isometryGroup := ⟨g, mem_isometryGroup_iff.mpr fun x y ↦ by
    simp only [A, compl₁₂_apply, id_apply, ← hc]
    exact mem_isometryGroup_iff.mp g.property _ _⟩
  simpa only [isometryDet_apply] using mem_specialIsometryWithin_iff.mp
    (show u ∈ A.specialIsometryWithin by rw [IsAlt.specialIsometryWithin_eq_top hA hAnd]; trivial)

variable [IsAlgClosed K]

private theorem exists_even_primitive (t : IsSl2TripleOrZero h e f)
    (hk : ker (h : End K V) ≠ ⊥) :
    ∃ n : ℕ, Even n ∧
      (ker (toEnd K _ V e) ⊓ (toEnd K _ V h).eigenspace (n : K) : Submodule K V) ≠ ⊥ := by
  let := LieRingModule.compLieHom V (t.toLieHom K)
  have := LieModule.compLieHom (R := K) V (t.toLieHom K)
  by_contra! H
  have hz := t.finrank_eigenspace_eq_finsum_isotypicMultiplicity (K := K) (M := V) 0
  have hm (k : ℕ) :
      isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K) V (Sl2Std K (2 * k)) = 0 := by
    rw [t.isotypicMultiplicity_eq_finrank_ker_toEnd_e_inf_eigenspace (M := V),
      H _ (even_two_mul k), finrank_bot]
  rw [Int.cast_zero, End.eigenspace_zero] at hz
  have hsum : (∑ᶠ k : ℕ, isotypicMultiplicity K (SpecialLinear.sl (Fin 2) K) V
      (Sl2Std K ((0 : ℤ).natAbs + 2 * k))) = 0 := by
    calc
      _ = ∑ᶠ _ : ℕ, (0 : ℕ) := finsum_congr fun k ↦ by
        rw [Int.natAbs_zero, zero_add]
        exact hm k
      _ = 0 := finsum_zero
  rw [hsum] at hz
  exact hk (Submodule.finrank_eq_zero.mp hz)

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
  obtain ⟨n, hn, hP⟩ := exists_even_primitive t hk
  have hnd := t.nondegenerate_primitiveForm B.lieInvariant_skewAdjointLieSubalgebra hB n
  have hsP := isSymm_primitiveForm_of_isSymm
    (h := h) (e := e) (f := f) B.lieInvariant_skewAdjointLieSubalgebra hs hn
  let := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  have hnz : B.primitiveForm h e f n ≠ 0 := by
    obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    intro hz
    exact hv₀ (congrArg Subtype.val (hnd.1 ⟨v, hv⟩ fun w ↦ by simp [hz]))
  obtain ⟨⟨v, hv⟩, hvB⟩ := exists_bilinForm_self_ne_zero hnz (isSymm_iff.mp hsP)
  have hv₀ : v ≠ 0 := by
    intro hv₀
    exact hvB (by simp [primitiveForm_apply, hv₀])
  let P : (isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)).HasPrimitiveVectorWith
      v (n : K) :=
    ⟨hv₀, by simpa [LieRingModule.compLieHom_apply, End.mem_eigenspace_iff] using hv.2,
      by simpa [LieRingModule.compLieHom_apply, LinearMap.mem_ker] using hv.1⟩
  let W := LieSubmodule.lieSpan K (SpecialLinear.sl (Fin 2) K) ({v} : Set V)
  obtain ⟨E⟩ := Sl2Std.nonempty_lieModuleEquiv_lieSpan_singleton P
  have hdim : finrank K W = n + 1 := E.toLinearEquiv.finrank_eq.trans Sl2Std.finrank_eq
  have hvW : v ∈ W := LieSubmodule.subset_lieSpan (by simp)
  have hfW : ∀ w ∈ W, (toEnd K (skewAdjointLieSubalgebra B) V f) w ∈ W := by
    intro w hw
    have hw' := W.lie_mem (x := SpecialLinear.single 1 0 one_ne_zero 1) hw
    rw [LieRingModule.compLieHom_apply, t.toLieHom_single_one_zero K] at hw'
    exact hw'
  have hvfW (k : ℕ) : (toEnd K (skewAdjointLieSubalgebra B) V f ^ k) v ∈ W := by
    induction k with
    | zero => simpa using hvW
    | succ k ih => simpa only [pow_succ', mul_apply_eq_comp] using hfW _ ih
  have : LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) W := isIrreducible_lieSpan_singleton
    (toLieSubalgebra_isSl2Triple_single_eq_top _) P
  have hW : (B.restrict W.toSubmodule).Nondegenerate := by
    apply nondegenerate_of_lieInvariant_of_ne_zero (L := SpecialLinear.sl (Fin 2) K) (M := W)
    · exact fun A x y ↦ hinv A x y
    · intro hz
      apply hvB
      rw [primitiveForm_apply]
      -- These two vectors of the primitive string also belong to its generated submodule.
      let x : W := ⟨v, hvW⟩
      let y : W := ⟨_, hvfW n⟩
      calc
        _ = B.restrict W.toSubmodule x y := rfl
        _ = 0 := by rw [hz, BilinForm.zero_apply]
  exact ⟨W, hdim.symm ▸ hn.add_odd odd_one, hW⟩

private theorem exists_negating_isometry (t : IsSl2TripleOrZero h e f)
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
  let U := InvariantForm.orthogonal B hinv W
  let J := W.toSubmodule.prodEquivOfIsCompl U.toSubmodule
    (B.isCompl_orthogonal_of_restrict_nondegenerate hs.isRefl hW)
  have hJ (z : W × U) : J z = (z.1 : V) + (z.2 : V) := rfl
  let D := (LinearEquiv.neg K (M := W)).prodCongr (LinearEquiv.refl K U)
  let r := J.symm.trans (D.trans J)
  have hr (x : W × U) : r (J x) = J (-x.1, x.2) := by simp [r, D]
  have horth (x : W) (y : U) : B x y = 0 :=
    (InvariantForm.mem_orthogonal B hinv W y).mp y.property x x.property
  let g : B.isometryGroup := ⟨r, mem_isometryGroup_iff.mpr fun x y ↦ by
    obtain ⟨a, rfl⟩ := J.surjective x
    obtain ⟨b, rfl⟩ := J.surjective y
    rw [hr, hr]
    simp only [hJ]
    simp [map_add, horth, hs.eq (a.2 : V) (b.1 : V)]⟩
  refine ⟨g, ?_, fun X hX ↦ ?_⟩
  · apply Units.ext
    rw [isometryDet_apply]
    calc
      _ = LinearMap.det ((D : W × U →ₗ[K] W × U)) := by
        rw [LinearEquiv.coe_det, ← LinearMap.det_conj _ J]
        rfl
      _ = -1 := by
        rw [show (D : W × U →ₗ[K] W × U) =
          ((-1 : K) • (LinearMap.id : End K W)).prodMap LinearMap.id from by ext <;> simp [D],
          det_prodMap, det_smul, det_id, det_id, mul_one, mul_one, hodd.neg_one_pow]
  · have hc (A : SpecialLinear.sl (Fin 2) K) (x : V) : r ⁅A, x⁆ = ⁅A, r x⁆ := by
      obtain ⟨a, rfl⟩ := J.surjective x
      have hj (z : W × U) : ⁅A, J z⁆ = J ((⁅A, z.1⁆ : W), (⁅A, z.2⁆ : U)) := by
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
  · have := det_eq_one_of_ker_eq_bot hs hB hk g hh
    have heq : (-1 : K) = 1 := congrArg Units.val (hd.symm.trans this)
    have htwo : (2 : K) = 0 := by linear_combination -heq
    exact two_ne_zero htwo
  · obtain ⟨g, hd, hg⟩ := exists_negating_isometry t hs hB hk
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
      (↑(u * v) : V ≃ₗ[K] V).conj X = (u : V ≃ₗ[K] V).conj ((v : V ≃ₗ[K] V).conj X) := rfl
  constructor
  · rintro ⟨g, hg, hh, _, _⟩
    by_cases hk : ker (h : End K V) = ⊥
    · left
      let c := b⁻¹ * (g * a)
      have hc : (c : V ≃ₗ[K] V).conj (h : End K V) = h := by
        rw [show c = b⁻¹ * (g * a) from rfl, conj_mul, conj_mul, hh]
        exact (b : V ≃ₗ[K] V).conj_symm_conj _
      have hdet := det_eq_one_of_ker_eq_bot hs hB hk c hc
      have hgdet : B.isometryDet g = 1 := by
        rw [isometryDet_apply]
        exact mem_specialIsometryWithin_iff.mp hg
      rw [show c = b⁻¹ * (g * a) from rfl, map_mul, map_mul, map_inv, hgdet, one_mul,
        inv_mul_eq_one] at hdet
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
          rw [conj_mul, conj_mul]
          have ha : (↑(a⁻¹) : V ≃ₗ[K] V).conj ((a : V ≃ₗ[K] V).conj X) = X :=
            (a : V ≃ₗ[K] V).conj_symm_conj _
          rw [ha, hx]
        exact ⟨hc _ hh, hc _ he, hc _ hf⟩
    rcases eq_or_ne (B.isometryDet a) (B.isometryDet b) with hab | hab
    · exact ⟨1, by simp [hab], rfl, rfl, rfl⟩
    · obtain ⟨c, hc, hh, he, hf⟩ :=
        (t.exists_isometryDet_eq_neg_one_conj_eq_iff hs hB).2 (H.resolve_left hab)
      refine ⟨c, ?_, hh, he, hf⟩
      rcases hB.1.isometryDet_eq_one_or_eq_neg_one a with ha | ha <;>
        rcases hB.1.isometryDet_eq_one_or_eq_neg_one b with hb | hb <;> simp [ha, hb, hc] at hab ⊢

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
  have hone (X : End K V) : (↑(1 : B.isometryGroup) : V ≃ₗ[K] V).conj X = X := rfl
  simp only [hone, map_one] at hcriterion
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
    refine ⟨r, ?_, hk⟩
    rw [hr]
    intro heq
    have heq' : (1 : K) = -1 := congrArg Units.val heq
    have htwo : (2 : K) = 0 := by linear_combination heq'
    exact two_ne_zero htwo

/-- When the neutral endomorphism has nonzero kernel, the standard weight filtration determines
the triple up to conjugacy by determinant-one isometries. -/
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
  exact ⟨u, hu, kuh.trans hh, kue.trans he, kuf.trans hf⟩

end TauCeti.IsSl2TripleOrZero
