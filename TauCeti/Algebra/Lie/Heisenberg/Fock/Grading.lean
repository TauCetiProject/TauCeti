/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Data.Finsupp.Weight.NatSucc
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Creation-weight pieces of the Heisenberg Fock space

For a basis b of the Heisenberg module H, the creation generator at index n
has weight n + 1. These weights differ from ordinary symmetric-algebra degree.
The canonical polynomial coordinates give an internal graded algebra on the
existing Fock carrier. Each weight piece is finite when the basis index type
is finite; neither nondegeneracy nor a bilinear form is required.
The public image formula and linear equivalence expose the transport to
weighted homogeneous polynomials without unfolding the weight-piece definition.

For H = R and its singleton basis, reindexing recovers the original natural-index
coordinates and the ranks 1, 1, 2, 3, 5 in weights zero through four. The exponent
fibre and dimension calculation adapt Fedor K. Popov's HeisenbergGrading and
HeisenbergStructure formalization, revision faedf8eb. The source VOA project
credits Fedor K. Popov and Leonardo Rastelli.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable {R H ι : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The creation-weight piece determined by a basis of the Heisenberg module. -/
def weightPiece (b : Module.Basis ι R H) (w : ℕ) :
    Submodule R (TauCeti.HeisenbergFockSpace R H) :=
  Submodule.comap
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).toLinearMap
    (MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, ι => p.1 + 1) w)

/-- Membership is weighted homogeneity in the creation-basis polynomial coordinates. -/
@[simp]
theorem mem_weightPiece (b : Module.Basis ι R H) {w : ℕ}
    {p : TauCeti.HeisenbergFockSpace R H} :
    p ∈ weightPiece b w ↔
      (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b) p).IsWeightedHomogeneous
        (fun q : Σ _ : ℕ, ι => q.1 + 1) w := by
  rw [weightPiece, Submodule.mem_comap, MvPolynomial.mem_weightedHomogeneousSubmodule]
  simp only [AlgEquiv.toLinearMap_apply]

/-- A creation-weight piece is the image of the corresponding weighted polynomial piece
under the inverse coordinate equivalence. -/
theorem weightPiece_eq_map (b : Module.Basis ι R H) :
    weightPiece b = fun w =>
      (MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, ι => p.1 + 1) w).map
        (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm.toLinearMap := by
  funext w
  rw [weightPiece, Submodule.comap_equiv_eq_map_symm]
  -- The inverse linear map is definitionally the underlying map of the inverse algebra equivalence.
  rfl

/-- Polynomial coordinates restrict to a linear equivalence on every creation-weight piece. -/
def weightPieceEquiv (b : Module.Basis ι R H) (w : ℕ) :
    weightPiece b w ≃ₗ[R]
      MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, ι => p.1 + 1) w :=
  (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).toLinearEquiv.ofSubmodule'
    (MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, ι => p.1 + 1) w)

/-- The restricted coordinate equivalence agrees with polynomial coordinates on Fock states. -/
@[simp]
theorem coe_weightPieceEquiv_apply (b : Module.Basis ι R H) (w : ℕ)
    (x : weightPiece b w) :
    (weightPieceEquiv b w x : MvPolynomial (Σ _ : ℕ, ι) R) =
      SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b) x := by
  unfold weightPieceEquiv
  -- The algebra and linear coordinate equivalences have the same underlying map.
  exact LinearEquiv.ofSubmodule'_apply _ _ _

/-- The inverse restricted coordinate equivalence agrees with the inverse polynomial map. -/
@[simp]
theorem coe_weightPieceEquiv_symm_apply (b : Module.Basis ι R H) (w : ℕ)
    (x : MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, ι => p.1 + 1) w) :
    ((weightPieceEquiv b w).symm x : TauCeti.HeisenbergFockSpace R H) =
      (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm x := by
  unfold weightPieceEquiv
  -- The inverse algebra and linear coordinate equivalences have the same underlying map.
  exact LinearEquiv.ofSubmodule'_symm_apply _ _ _

/-- Creation-weight pieces form an internal direct sum, for any basis index type. -/
theorem isInternal_weightPiece (b : Module.Basis ι R H) :
    DirectSum.IsInternal (weightPiece b) := by
  rw [weightPiece_eq_map]
  exact MvPolynomial.WeightedHomogeneousSubmodule.isInternal_map
    (fun p : Σ _ : ℕ, ι => p.1 + 1)
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm

/-- Every Fock state has a unique finite decomposition into creation-weight pieces. -/
instance (b : Module.Basis ι R H) : DirectSum.Decomposition (weightPiece b) :=
  (isInternal_weightPiece b).chooseDecomposition

/-- Multiplication of Fock states adds their creation weights. -/
instance (b : Module.Basis ι R H) : SetLike.GradedMonoid (weightPiece b) := by
  rw [weightPiece_eq_map]
  exact MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid_map
    (fun p : Σ _ : ℕ, ι => p.1 + 1)
    (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b)).symm

/-- The generator of the basis vector at creation index n has weight n + 1. -/
theorem ι_single_basis_mem_weightPiece (b : Module.Basis ι R H) (n : ℕ) (i : ι) :
    SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single n (b i)) ∈ weightPiece b (n + 1) := by
  rw [mem_weightPiece]
  have he :
      (SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ => b))
        (SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single n (b i))) = MvPolynomial.X ⟨n, i⟩ := by
    simpa only [Finsupp.coe_basis] using
      SymmetricAlgebra.equivMvPolynomial_ι_apply (Finsupp.basis fun _ : ℕ => b) ⟨n, i⟩
  rw [he]
  exact MvPolynomial.isWeightedHomogeneous_X (R := R) (fun p : Σ _ : ℕ, ι => p.1 + 1) ⟨n, i⟩

/-- With finitely many basis vectors, each creation-weight piece is finitely generated. -/
instance [Finite ι] (b : Module.Basis ι R H) (w : ℕ) :
    Module.Finite R (weightPiece b w) := by
  classical
  have hs : {p : Σ _ : ℕ, ι | p.1 + 1 ≤ w}.Finite :=
    (Set.finite_range fun q : Fin w × ι => (⟨q.1.val, q.2⟩ : Σ _ : ℕ, ι)).subset
      fun p hp => ⟨(⟨p.1, Nat.lt_of_succ_le hp⟩, p.2), by cases p; rfl⟩
  have : Module.Finite R
      (MvPolynomial.weightedHomogeneousSubmodule R (fun p : Σ _ : ℕ, ι => p.1 + 1) w) :=
    Module.Finite.of_fg (MvPolynomial.weightedHomogeneousSubmodule_fg_of_finite_le
      (fun p : Σ _ : ℕ, ι => p.1 + 1) (fun p => Nat.succ_ne_zero p.1) w hs)
  exact Module.Finite.of_surjective (weightPieceEquiv b w).symm.toLinearMap
    (weightPieceEquiv b w).symm.surjective

/-- The rank of a creation-weight piece counts finite exponent vectors of that weight. -/
theorem finrank_weightPiece [Nontrivial R] (b : Module.Basis ι R H) (w : ℕ) :
    Module.finrank R (weightPiece b w) =
      Nat.card ↥{d : (Σ _ : ℕ, ι) →₀ ℕ | Finsupp.weight (fun p => p.1 + 1) d = w} := by
  rw [(weightPieceEquiv b w).finrank_eq,
    MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport R
    {d : (Σ _ : ℕ, ι) →₀ ℕ | Finsupp.weight (fun p => p.1 + 1) d = w})

private theorem singleton_coordinates (p : TauCeti.HeisenbergFockSpace R R) :
    SymmetricAlgebra.equivMvPolynomial
      (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)) p =
    MvPolynomial.rename (Equiv.sigmaUnique ℕ fun _ => PUnit.{1})
      (SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basis fun _ : ℕ => Module.Basis.singleton PUnit.{1} R) p) := by
  have h := SymmetricAlgebra.equivMvPolynomial_map
    (Finsupp.basis fun _ : ℕ => Module.Basis.singleton PUnit.{1} R)
    (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R))
    (LinearMap.id : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R))
    (Equiv.sigmaUnique ℕ fun _ => PUnit.{1})
    (fun i => by simp [Finsupp.coe_basis, Finsupp.coe_basisSingleOne]) p
  simpa using h

/-- For the singleton basis, membership uses the original natural-index polynomial coordinates. -/
theorem mem_weightPiece_singleton {w : ℕ} {p : TauCeti.HeisenbergFockSpace R R} :
    p ∈ weightPiece (Module.Basis.singleton PUnit.{1} R) w ↔
      (SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)) p).IsWeightedHomogeneous
          Nat.succ w := by
  rw [mem_weightPiece, singleton_coordinates,
    MvPolynomial.isWeightedHomogeneous_rename_equiv_iff]
  simp only [Equiv.coe_sigmaUnique, Function.comp_def, Nat.succ_eq_add_one]

/-- The rank-one specialization counts natural-index exponent vectors of the creation weight. -/
theorem finrank_weightPiece_singleton [Nontrivial R] (w : ℕ) :
    Module.finrank R (weightPiece (Module.Basis.singleton PUnit.{1} R) w) =
      Nat.card ↥{d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w} := by
  rw [finrank_weightPiece]
  exact Nat.card_congr (Equiv.finsuppWeightEquiv
    (Equiv.sigmaUnique ℕ fun _ => PUnit.{1}) Nat.succ w)

/-- The singleton-basis Fock weight-0 piece has rank 1. -/
theorem finrank_weightPiece_singleton_zero [Nontrivial R] :
    Module.finrank R (weightPiece (Module.Basis.singleton PUnit.{1} R) 0) = 1 := by
  rw [finrank_weightPiece_singleton, Nat.card_congr (TauCeti.natSuccWeightEquiv 0),
    Nat.card_eq_fintype_card]
  decide

/-- The singleton-basis Fock weight-1 piece has rank 1. -/
theorem finrank_weightPiece_singleton_one [Nontrivial R] :
    Module.finrank R (weightPiece (Module.Basis.singleton PUnit.{1} R) 1) = 1 := by
  rw [finrank_weightPiece_singleton, Nat.card_congr (TauCeti.natSuccWeightEquiv 1),
    Nat.card_eq_fintype_card]
  decide

/-- The singleton-basis Fock weight-2 piece has rank 2. -/
theorem finrank_weightPiece_singleton_two [Nontrivial R] :
    Module.finrank R (weightPiece (Module.Basis.singleton PUnit.{1} R) 2) = 2 := by
  rw [finrank_weightPiece_singleton, Nat.card_congr (TauCeti.natSuccWeightEquiv 2),
    Nat.card_eq_fintype_card]
  decide

/-- The singleton-basis Fock weight-3 piece has rank 3. -/
theorem finrank_weightPiece_singleton_three [Nontrivial R] :
    Module.finrank R (weightPiece (Module.Basis.singleton PUnit.{1} R) 3) = 3 := by
  rw [finrank_weightPiece_singleton, Nat.card_congr (TauCeti.natSuccWeightEquiv 3),
    Nat.card_eq_fintype_card]
  decide

/-- The singleton-basis Fock weight-4 piece has rank 5. -/
theorem finrank_weightPiece_singleton_four [Nontrivial R] :
    Module.finrank R (weightPiece (Module.Basis.singleton PUnit.{1} R) 4) = 5 := by
  rw [finrank_weightPiece_singleton, Nat.card_congr (TauCeti.natSuccWeightEquiv 4),
    Nat.card_eq_fintype_card]
  decide

/-- Creation weight zero consists exactly of scalar multiples of the vacuum, for any basis. -/
theorem weightPiece_zero_eq_span (b : Module.Basis ι R H) :
    weightPiece b 0 = R ∙ (1 : TauCeti.HeisenbergFockSpace R H) := by
  let E := SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b)
  ext p
  constructor
  · intro hp
    have hp' := (mem_weightPiece b).mp hp
    have hE : E p = MvPolynomial.C ((E p).coeff 0) :=
      hp'.eq_C_coeff_zero (fun i ↦ Nat.succ_pos i.1)
    have hstate : p = algebraMap R (TauCeti.HeisenbergFockSpace R H) ((E p).coeff 0) := by
      apply E.injective
      exact hE.trans (E.commutes ((E p).coeff 0)).symm
    rw [hstate, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro hp
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (SetLike.one_mem_graded (weightPiece b)) hp

/-- Creation weight one consists exactly of scalar multiples of the first generator. -/
theorem weightPiece_singleton_one_eq_span :
    weightPiece (Module.Basis.singleton PUnit.{1} R) 1 =
      R ∙ SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1) := by
  let E := SymmetricAlgebra.equivMvPolynomial
    (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R))
  ext p
  constructor
  · intro hp
    have hp' := (mem_weightPiece_singleton (R := R)).mp hp
    have he := hp'.eq_monomial_of_unique_weight fun d hd ↦
      Finsupp.eq_single_zero_of_weight_succ_eq_one hd
    have hstate : p =
        (E p).coeff (Finsupp.single 0 1) •
          SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1) := by
      apply E.injective
      rw [map_smul]
      have hE := SymmetricAlgebra.equivMvPolynomial_ι_apply
        (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)) 0
      simp only [Finsupp.coe_basisSingleOne] at hE
      rw [hE]
      simpa only [← MvPolynomial.C_mul_X_pow_eq_monomial, pow_one,
        MvPolynomial.smul_eq_C_mul] using he
    rw [hstate]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro hp
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (by simpa only [Module.Basis.singleton_apply] using
        ι_single_basis_mem_weightPiece (Module.Basis.singleton PUnit.{1} R) 0 PUnit.unit) hp

/-- A creation generator associated to any state of H has its creation weight. -/
theorem ι_single_mem_weightPiece (b : Module.Basis ι R H) (j : ℕ) (h : H) :
    SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single j h) ∈ weightPiece b (j + 1) := by
  have hr : LinearMap.range (SymmetricAlgebra.ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle j) ≤
      weightPiece b (j + 1) := by
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, ⟨i, rfl⟩, rfl⟩
    change SymmetricAlgebra.ι R (ℕ →₀ H) (Finsupp.single j (b i)) ∈ weightPiece b (j + 1)
    exact ι_single_basis_mem_weightPiece b j i
  exact hr ⟨h, rfl⟩

private theorem weight_one_exponent {d : (Σ _ : ℕ, ι) →₀ ℕ}
    (hd : Finsupp.weight (fun i : Σ _ : ℕ, ι ↦ i.1 + 1) d = 1) :
    ∃ i : ι, d = Finsupp.single ⟨0, i⟩ 1 := by
  classical
  let w : (Σ _ : ℕ, ι) → ℕ := fun i ↦ i.1 + 1
  let : Finsupp.NonTorsionWeight ℕ w := Finsupp.nonTorsionWeight_of ℕ w (by simp [w])
  have hne : d ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  have hw : w i ≤ 1 := hd ▸ Finsupp.le_weight_of_ne_zero' w hi
  have h0 : i.1 = 0 := by dsimp [w] at hw; omega
  have hs := Finsupp.weight_sub_single_add (w := w) hi
  have hz : Finsupp.weight w (d - Finsupp.single i 1) = 0 := by
    change Finsupp.weight w d = 1 at hd
    rw [show Finsupp.weight w d = 1 from hd, show w i = 1 by simp [w, h0]] at hs
    omega
  have hsub := (Finsupp.weight_eq_zero_iff_eq_zero w).mp hz
  rcases i with ⟨n, i⟩
  dsimp at h0
  subst n
  refine ⟨i, ?_⟩
  have he := Finsupp.sub_add_single_one_cancel hi
  rw [hsub, zero_add] at he
  exact he.symm

/-- The full weight-one space consists exactly of the states h(-1)|0⟩, for arbitrary h. -/
theorem weightPiece_one_eq_range (b : Module.Basis ι R H) :
    weightPiece b 1 = LinearMap.range (SymmetricAlgebra.ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle 0) := by
  classical
  let E := SymmetricAlgebra.equivMvPolynomial (Finsupp.basis fun _ : ℕ ↦ b)
  let f : H →ₗ[R] HeisenbergFockSpace R H :=
    SymmetricAlgebra.ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle 0
  apply le_antisymm
  · intro p hp
    have hp' := (mem_weightPiece b).mp hp
    have hdecomp : p = ∑ d ∈ (E p).support, E.symm (MvPolynomial.monomial d ((E p).coeff d)) := by
      calc
        p = E.symm (E p) := (E.symm_apply_apply p).symm
        _ = _ := by conv_lhs => rw [(E p).as_sum]; rw [map_sum]
    rw [hdecomp]
    apply Submodule.sum_mem
    intro d hd
    obtain ⟨i, hi⟩ := weight_one_exponent (hp' (MvPolynomial.mem_support_iff.mp hd))
    rw [hi, ← MvPolynomial.C_mul_X_pow_eq_monomial, pow_one, map_mul]
    have hX := SymmetricAlgebra.equivMvPolynomial_symm_X (Finsupp.basis fun _ : ℕ ↦ b) ⟨0, i⟩
    simp only [Finsupp.coe_basis] at hX
    rw [hX]
    refine ⟨(E p).coeff d • b i, ?_⟩
    simp only [← hi]
    have hC : E.symm (MvPolynomial.C ((E p).coeff d)) =
        ((E p).coeff d) • (1 : HeisenbergFockSpace R H) := by
      rw [← mul_one (MvPolynomial.C ((E p).coeff d)),
        ← MvPolynomial.smul_eq_C_mul, map_smul, map_one]
    rw [hC, smul_mul_assoc, one_mul]
    exact map_smul f ((E p).coeff d) (b i)
  · rintro _ ⟨h, rfl⟩
    exact ι_single_mem_weightPiece b 0 h

end TauCeti.HeisenbergFockSpace
