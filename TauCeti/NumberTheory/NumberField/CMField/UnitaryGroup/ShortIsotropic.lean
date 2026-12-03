/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import Mathlib.Analysis.Normed.Ring.Int
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.LinearAlgebra.SesquilinearForm.Rank
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete

/-!
# Short isotropic subspaces of adelically framed Hermitian spaces

The Hermitian pairing of lattice vectors is integral at the finite places. At each infinite
place its norm is bounded by the product of their Euclidean lengths, even for indefinite
signs. Thus two sufficiently short lattice vectors are orthogonal. Applied to initial segments
of a short basis, this produces an isotropic subspace and a short spanning family of its
orthogonal complement, as needed to estimate unipotent radicals in the cusp.

The short-frame step is that of `New.Space.exists_cuspFrame` in
[`Lib/Adelic/AutomorphicForms/Cuspidality.lean` of lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/Cuspidality.lean
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The absolute value of a Hermitian pairing at any infinite place is at most the product of
both Euclidean lengths in the adelic frame. No definiteness assumption is required. -/
theorem norm_embedding_star_dotProduct_gram_mulVec_le (w : InfinitePlace E) (x y : ι → E) :
    ‖w.embedding (star x ⬝ᵥ (V.gram *ᵥ y))‖ ≤ V.vectorLength x * V.vectorLength y := by
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦
    star ((s i : ℤ) : ℂ) * V.archCoords x (i, w)
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ V.archCoords y (i, w)
  have hsign (i : ι) : ‖((s i : ℤ) : ℂ)‖ = 1 := by
    simpa [Complex.norm_intCast, Int.norm_eq_abs] using Int.norm_coe_units (s i)
  classical
  have hslice (z : ι → E) :
      Real.sqrt (∑ i, ‖V.archCoords z (i, w)‖ ^ 2) ≤ V.vectorLength z := by
    rw [V.vectorLength_def, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum_of_injOn (fun i ↦ (i, w))
      (fun _ _ _ _ e ↦ congrArg Prod.fst e) (Finset.subset_univ _) (fun _ _ ↦ le_rfl)
      (fun _ _ _ ↦ sq_nonneg _)
  have hu : ‖u‖ ≤ V.vectorLength x := by
    simpa only [EuclideanSpace.norm_eq, u, norm_mul, norm_star, hsign, one_mul] using hslice x
  have hv : ‖v‖ ≤ V.vectorLength y := by
    simpa only [EuclideanSpace.norm_eq, v] using hslice y
  rw [V.embedding_star_dotProduct_gram_mulVec]
  have hinner : inner ℂ u v =
      ∑ i, star (V.archCoords x (i, w)) * ((s i : ℤ) : ℂ) * V.archCoords y (i, w) := by
    simp only [PiLp.inner_apply, u, v, RCLike.inner_apply, starRingEnd_apply, star_mul, star_star]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← hinner]
  exact (norm_inner_le_norm u v).trans
    (mul_le_mul hu hv (norm_nonneg _) (V.vectorLength_nonneg _))

/-- Two lattice vectors whose lengths have product strictly less than one are orthogonal. -/
theorem star_dotProduct_gram_mulVec_eq_zero_of_vectorLength_mul_lt_one {x y : ι → E}
    (hx : x ∈ V.lattice) (hy : y ∈ V.lattice) (hxy : V.vectorLength x * V.vectorLength y < 1) :
    star x ⬝ᵥ (V.gram *ᵥ y) = 0 := by
  apply GlobalNumberFields.eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles
  · intro w
    have he := (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero (InfinitePlace.Completion.extensionEmbedding w))
    rw [← he, AdeleRing.algebraMap_fst_apply, InfinitePlace.Completion.extensionEmbedding_coe]
    exact (V.norm_embedding_star_dotProduct_gram_mulVec_le w x y).trans_lt hxy
  · rw [AdeleRing.algebraMap_snd_def, ← V.finiteForm_algebraMap]
    exact V.finiteForm_mem_integralAdeles 1 ((V.mem_finiteLattice_one_iff x).2 hx)
      ((V.mem_finiteLattice_one_iff y).2 hy)

/-- The second span is the orthogonal complement of the first if the two independent families of
lattice vectors have complementary sizes and all cross-products of lengths are less than one.
The families may share vectors. -/
theorem span_range_eq_orthogonalBilin_of_short {a c : Type*} [Fintype a] [Fintype c]
    {x : a → ι → E} {y : c → ι → E} (hx : LinearIndependent E x) (hy : LinearIndependent E y)
    (hcard : Fintype.card a + Fintype.card c = Fintype.card ι)
    (hxL : ∀ i, x i ∈ V.lattice) (hyL : ∀ j, y j ∈ V.lattice)
    (hlen : ∀ i j, V.vectorLength (x i) * V.vectorLength (y j) < 1) :
    Submodule.span E (Set.range y) =
      (Submodule.span E (Set.range x)).orthogonalBilin V.gramForm := by
  have hle : Submodule.span E (Set.range y) ≤
      (Submodule.span E (Set.range x)).orthogonalBilin V.gramForm := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    apply (Submodule.mem_orthogonalBilin_span (B := V.gramForm)).2
    rintro _ ⟨i, rfl⟩
    rw [V.gramForm_apply]
    exact V.star_dotProduct_gram_mulVec_eq_zero_of_vectorLength_mul_lt_one
      (hxL i) (hyL j) (hlen i j)
  apply Submodule.eq_of_le_of_finrank_le hle
  have hdim := (Submodule.span E (Set.range x)).finrank_add_finrank_orthogonalBilin
    V.nondegenerate_gramForm.1
  rw [finrank_span_eq_card hx, Module.finrank_fintype_fun_eq_card, ← hcard] at hdim
  rw [finrank_span_eq_card hy]
  omega

/-- The two short prefixes span a nonzero isotropic subspace and its orthogonal complement. -/
private theorem exists_short_isotropic_prefix {n : ℕ} (b : Module.Basis (Fin (n + 2)) E (ι → E))
    (hb : ∀ i, b i ∈ V.lattice) (hs : Monotone (V.vectorLength ∘ b))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2 < δ ^ (n + 3)) :
    ∃ i : Fin (n + 1), i ≤ i.rev ∧
      V.vectorLength (b i.castSucc) * V.vectorLength (b i.rev.castSucc) < δ ∧
      (Submodule.span E (b '' Set.Iic i.castSucc)).orthogonalBilin V.gramForm =
        Submodule.span E (b '' Set.Iic i.rev.castSucc) := by
  obtain ⟨i, hi, hshort⟩ := Fin.exists_mul_rev_lt_of_prod_sq_lt (a := V.vectorLength ∘ b)
    hs (V.vectorLength_nonneg _) hδ hsmall
  refine ⟨i, hi, hshort, ?_⟩
  let e (j : Fin (n + 1)) : Fin (j.val + 1) ↪ Fin (n + 2) := Fin.castLEEmb (by omega)
  have he (j : Fin (n + 1)) : Set.range (e j) = Set.Iic j.castSucc := by
    ext k
    constructor
    · rintro ⟨l, rfl⟩
      exact Nat.le_of_lt_succ l.isLt
    · intro hk
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, Fin.ext rfl⟩
  simp_rw [← he, ← Set.range_comp]
  have hcard : Fintype.card (Fin (i.val + 1)) + Fintype.card (Fin (i.rev.val + 1)) =
      Fintype.card ι := by
    have hn : Fintype.card ι = n + 2 := by simpa using Module.finrank_eq_card_basis b
    rw [Fintype.card_fin, Fintype.card_fin, hn, Fin.val_rev]
    omega
  refine (V.span_range_eq_orthogonalBilin_of_short
    (b.linearIndependent.comp _ (e i).injective) (b.linearIndependent.comp _ (e i.rev).injective)
    hcard (fun j ↦ hb _) (fun j ↦ hb _) fun j k ↦ ?_).symm
  exact (mul_le_mul (hs (Nat.le_of_lt_succ j.isLt)) (hs (Nat.le_of_lt_succ k.isLt))
    (V.vectorLength_nonneg _) (V.vectorLength_nonneg _)).trans_lt (hshort.trans_le hδ₁)

/-- If a rational lattice basis `b` of size `n + 2` is ordered by length `ℓ`, and
`(ℓ (b 0) * ∏ j, ℓ (b j)) ^ 2 < δ ^ (n + 3)` with `0 ≤ δ ≤ 1`, there is a
nonzero totally isotropic subspace `A`.
Both `A` and its orthogonal complement are spanned by lattice vectors, with length bounds
whose product is strictly less than `δ`. -/
theorem exists_short_isotropic_subspace {n : ℕ} (b : Module.Basis (Fin (n + 2)) E (ι → E))
    (hb : ∀ i, b i ∈ V.lattice) (hs : Monotone (V.vectorLength ∘ b))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2 < δ ^ (n + 3)) :
    ∃ (A : Submodule E (ι → E)) (r R : ℝ), A ≠ ⊥ ∧ A ≤ A.orthogonalBilin V.gramForm ∧
      r * R < δ ∧
      Submodule.span E {x ∈ A | x ∈ V.lattice ∧ V.vectorLength x ≤ r} = A ∧
      Submodule.span E {x ∈ A.orthogonalBilin V.gramForm | x ∈ V.lattice ∧ V.vectorLength x ≤ R} =
        A.orthogonalBilin V.gramForm := by
  obtain ⟨i, hi, hshort, hperp⟩ := V.exists_short_isotropic_prefix b hb hs hδ hδ₁ hsmall
  let A (j : Fin (n + 1)) := Submodule.span E (b '' Set.Iic j.castSucc)
  have hspan (j : Fin (n + 1)) :
      Submodule.span E
        {x ∈ A j | x ∈ V.lattice ∧ V.vectorLength x ≤ V.vectorLength (b j.castSucc)} = A j := by
    refine le_antisymm (Submodule.span_le.mpr fun _ h ↦ h.1) (Submodule.span_mono ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨Submodule.subset_span ⟨k, hk, rfl⟩, hb k, hs hk⟩
  refine ⟨A i, _, _, ?_, ?_, hshort, hspan i, ?_⟩
  · intro hn
    have hmem : b 0 ∈ A i := Submodule.subset_span ⟨0, Fin.zero_le _, rfl⟩
    rw [hn] at hmem
    exact b.ne_zero 0 (by simpa using hmem)
  · rw [hperp]
    exact Submodule.span_mono
      (Set.image_mono (Set.Iic_subset_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr hi)))
  · rw [hperp]
    exact hspan i.rev

end TauCeti.FramedHermitianSpace
