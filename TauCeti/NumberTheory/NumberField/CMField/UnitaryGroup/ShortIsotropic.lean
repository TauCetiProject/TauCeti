/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.LinearAlgebra.SesquilinearForm.Rank
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

/-!
# Short isotropic subspaces of adelically framed Hermitian spaces

The Hermitian pairing of lattice vectors is integral at the finite places. At each infinite
place its norm is bounded by the product of their Euclidean lengths, even for indefinite
signs. Thus two sufficiently short lattice vectors are orthogonal
(`star_dotProduct_gram_mulVec_eq_zero_of_vectorLength_mul_lt_one`). Applied to initial segments
of a short basis, this orthogonality criterion produces an isotropic subspace and a short spanning
family of its orthogonal complement, as needed to estimate unipotent radicals in the cusp.

Applied to a single vector, the criterion shows that a shortest nonzero lattice vector is
isotropic whenever the first minimum is below one
(`exists_isotropic_vectorLength_eq_firstMinimum`), so that the dimension is then at least two
(`two_le_card_of_firstMinimum_lt_one`). At a point `g` of height greater than one,
this gives an isotropic vector of length `(height g)⁻¹` in the moved lattice
(`exists_isotropic_vectorLength_eq_inv_height`).

The short-frame step is that of `New.Space.exists_cuspFrame` in
[`Lib/Adelic/AutomorphicForms/Cuspidality.lean` of lsernau/grh-lean][short-proof].

The short isotropic vector at a point of large height is `New.Space.exists_short_isotropic` in
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache-2.0,
descended from lsernau/grh-lean), where the bound is `2 / height g` for heights above `2`. Its
isotropy step, the orthogonality of two short lattice vectors, is
`New.Space.form_eq_zero_of_norm_mul_lt_one` in
`src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of the same repository, the counterpart of
`star_dotProduct_gram_mulVec_eq_zero_of_vectorLength_mul_lt_one`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/Cuspidality.lean
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- Two lattice vectors whose lengths have product strictly less than one are orthogonal. -/
theorem star_dotProduct_gram_mulVec_eq_zero_of_vectorLength_mul_lt_one {x y : ι → E}
    (hx : x ∈ V.lattice) (hy : y ∈ V.lattice) (hxy : V.vectorLength x * V.vectorLength y < 1) :
    star x ⬝ᵥ (V.gram *ᵥ y) = 0 := by
  apply GlobalNumberFields.eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles
  · intro w
    rw [AdeleRing.algebraMap_fst_apply, ← InfinitePlace.Completion.algebraMap_apply_eq_coe,
      InfinitePlace.Completion.norm_algebraMap]
    refine (V.infinitePlace_gram_le w x y).trans_lt (lt_of_le_of_lt ?_ hxy)
    exact mul_le_mul (V.norm_archCoordsAt_le_vectorLength w x)
      (V.norm_archCoordsAt_le_vectorLength w y) (norm_nonneg _) (V.vectorLength_nonneg _)
  · rw [AdeleRing.algebraMap_snd_def, ← V.finiteForm_algebraMap]
    exact V.finiteForm_mem_integralAdeles 1 ((V.mem_finiteLattice_one_iff x).2 hx)
      ((V.mem_finiteLattice_one_iff y).2 hy)

/-- If the first minimum of `V` is below one, the lattice of `V` contains a nonzero isotropic
vector whose length is exactly the first minimum. -/
theorem exists_isotropic_vectorLength_eq_firstMinimum (h : V.firstMinimum < 1) :
    ∃ x ∈ V.lattice, x ≠ 0 ∧ star x ⬝ᵥ (V.gram *ᵥ x) = 0 ∧
      V.vectorLength x = V.firstMinimum := by
  obtain ⟨x, hx, hx_ne, hlen⟩ := V.exists_vectorLength_eq_firstMinimum h
  refine ⟨x, hx, hx_ne, V.star_dotProduct_gram_mulVec_eq_zero_of_vectorLength_mul_lt_one hx hx ?_,
    hlen⟩
  simpa only [hlen, pow_two] using (sq_lt_one_iff₀ V.firstMinimum_pos.le).2 h

/-- If the first minimum of `V` is below one, the dimension of `V` is at least two: the lattice of
`V` contains a nonzero isotropic vector, and the form of `V` is nondegenerate. -/
theorem two_le_card_of_firstMinimum_lt_one (h : V.firstMinimum < 1) : 2 ≤ Fintype.card ι := by
  obtain ⟨x, -, hx, hiso, -⟩ := V.exists_isotropic_vectorLength_eq_firstMinimum h
  have hle : Submodule.span E {x} ≤ (Submodule.span E {x}).orthogonalBilin V.gramForm := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonalBilin_span]
    rintro _ rfl
    rwa [gramForm_apply]
  have hdim := (Submodule.span E {x}).finrank_add_finrank_orthogonalBilin V.nondegenerate_gramForm.1
  have hrank := Submodule.finrank_mono hle
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  rw [finrank_span_singleton hx] at hdim hrank
  omega

/-- If the height of `g` is greater than one, the lattice of `V` moved by `g` contains a nonzero
vector that is isotropic for the hermitian form of `V` and has length exactly `(height g)⁻¹`. -/
theorem exists_isotropic_vectorLength_eq_inv_height {g : adelicUnitaryGroup E s}
    (hg : 1 < V.height g) :
    ∃ x ∈ (MulOpposite.op g • V).lattice, x ≠ 0 ∧ star x ⬝ᵥ (V.gram *ᵥ x) = 0 ∧
      (MulOpposite.op g • V).vectorLength x = (V.height g)⁻¹ := by
  rw [V.inv_height, ← V.gram_smul (MulOpposite.op g)]
  exact (MulOpposite.op g • V).exists_isotropic_vectorLength_eq_firstMinimum
    (V.inv_height g ▸ inv_lt_one_of_one_lt₀ hg)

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
    (hs (Fin.castSucc_lt_last _).le) (V.vectorLength_nonneg _) hδ hsmall
  refine ⟨i, hi, hshort, ?_⟩
  let e (j : Fin (n + 1)) : Fin (j.val + 1) ↪ Fin (n + 2) := Fin.castLEEmb (by omega)
  have he (j : Fin (n + 1)) : Set.range (e j) = Set.Iic j.castSucc := by
    dsimp only [e]
    rw [Fin.coe_castLEEmb, Fin.range_castLE]
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, Fin.le_def, Fin.val_castSucc, Nat.lt_succ_iff]
  have he_le (j : Fin (n + 1)) (k : Fin (j.val + 1)) : e j k ≤ j.castSucc :=
    Set.mem_Iic.mp (he j ▸ Set.mem_range_self k)
  simp_rw [← he, ← Set.range_comp]
  have hcard : Fintype.card (Fin (i.val + 1)) + Fintype.card (Fin (i.rev.val + 1)) =
      Fintype.card ι := by
    have hn : Fintype.card ι = n + 2 := by simpa using Module.finrank_eq_card_basis b
    rw [Fintype.card_fin, Fintype.card_fin, hn]
    have := i.add_rev_cast
    omega
  refine (V.span_range_eq_orthogonalBilin_of_short
    (b.linearIndependent.comp _ (e i).injective) (b.linearIndependent.comp _ (e i.rev).injective)
    hcard (fun j ↦ hb _) (fun j ↦ hb _) fun j k ↦ ?_).symm
  exact (mul_le_mul (hs (he_le i j)) (hs (he_le i.rev k))
    (V.vectorLength_nonneg _) (V.vectorLength_nonneg _)).trans_lt (hshort.trans_le hδ₁)

/-- If a rational lattice basis `b` of size `n + 2` is ordered by length `ℓ`, and
`(ℓ (b 0) * ∏ j, ℓ (b j)) ^ 2 < δ ^ (n + 3)` with `0 ≤ δ ≤ 1`, there is a
nonzero totally isotropic subspace `A`.
Both `A` and its orthogonal complement are spanned by lattice vectors, with length bounds
`r ≤ R` whose product is strictly less than `δ`. -/
theorem exists_short_isotropic_subspace {n : ℕ} (b : Module.Basis (Fin (n + 2)) E (ι → E))
    (hb : ∀ i, b i ∈ V.lattice) (hs : Monotone (V.vectorLength ∘ b))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2 < δ ^ (n + 3)) :
    ∃ (A : Submodule E (ι → E)) (r R : ℝ), A ≠ ⊥ ∧ A ≤ A.orthogonalBilin V.gramForm ∧
      r ≤ R ∧ r * R < δ ∧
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
  refine ⟨A i, _, _, ?_, ?_, hs (Fin.castSucc_le_castSucc_iff.mpr hi), hshort, hspan i, ?_⟩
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
