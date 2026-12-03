/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Data.Fintype.Pi

/-!
# Weighted pieces of the rank-one Heisenberg Fock space

The creation generator with index i has weight i + 1. These weights differ from
ordinary symmetric-algebra degree. The canonical polynomial coordinates define
finite weight pieces on the existing Fock carrier, with dimensions 1, 1, 2, 3, 5
in weights zero through four.

The finite-exponent injection and dimension calculation adapt Fedor K. Popov's
HeisenbergGrading and HeisenbergStructure formalization, revision faedf8eb.
The source VOA project credits Fedor K. Popov and Leonardo Rastelli.
-/

public section
noncomputable section

namespace TauCeti.HeisenbergFockSpace

variable (R : Type*) [CommRing R]

/-- The weight-w piece of the rank-one Fock space, with creation index i of weight i + 1. -/
def rankOneWeightPiece (w : ℕ) : Submodule R (HeisenbergFockSpace R R) :=
  Submodule.comap
    (SymmetricAlgebra.equivMvPolynomial
      (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R))).toLinearMap
    (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ w)

/-- A state has weight w exactly when its canonical polynomial coordinates have that weight. -/
theorem mem_rankOneWeightPiece {w : ℕ} {p : HeisenbergFockSpace R R} :
    p ∈ rankOneWeightPiece R w ↔
      (SymmetricAlgebra.equivMvPolynomial
        (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)) p).IsWeightedHomogeneous
          Nat.succ w := (Iff.rfl)

/-- Every rank-one Fock state has a unique finite decomposition into weight pieces. -/
instance : DirectSum.Decomposition (rankOneWeightPiece R) := by
  let G := MvPolynomial.weightedHomogeneousSubmodule R Nat.succ
  letI := MvPolynomial.weightedDecomposition R Nat.succ
  have hG : DirectSum.IsInternal G := DirectSum.Decomposition.isInternal G
  let e := (Submodule.orderIsoMapComap
    (SymmetricAlgebra.equivMvPolynomial
      (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R))).toLinearEquiv).symm
  apply DirectSum.IsInternal.chooseDecomposition
  apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
  have hfamily : rankOneWeightPiece R = e ∘ G := by
    funext w
    apply Submodule.ext
    intro p
    rw [mem_rankOneWeightPiece]
    rfl
  constructor
  · rw [hfamily]
    exact (iSupIndep_map_orderIso_iff e).mpr hG.submodule_iSupIndep
  · rw [hfamily, Function.comp_def, ← e.map_iSup, hG.submodule_iSup_eq_top, e.map_top]

/-- Each rank-one Fock weight piece is finitely generated over its coefficient ring. -/
instance (w : ℕ) : Module.Finite R (rankOneWeightPiece R w) := by
  have : Finite ↥{d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w} := by
    classical
    refine Finite.of_injective (β := Fin w → Fin (w + 1))
      (fun d i ↦ ⟨d.val i.val, by
        have := Finsupp.le_weight Nat.succ (by simp) d.val (s := i.val)
        rw [d.property] at this
        omega⟩) ?_
    rintro ⟨d, hd⟩ ⟨e, he⟩ h
    refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
    by_cases hiw : i < w
    · have := congrFun h ⟨i, hiw⟩
      simpa using congrArg Fin.val this
    · have hdz : d i = 0 := by
        by_contra hne
        have := Finsupp.le_weight_of_ne_zero' Nat.succ hne
        rw [hd] at this
        omega
      have hez : e i = 0 := by
        by_contra hne
        have := Finsupp.le_weight_of_ne_zero' Nat.succ hne
        rw [he] at this
        omega
      rw [hdz, hez]
  let e := (SymmetricAlgebra.equivMvPolynomial
    (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R))).toLinearEquiv.ofSubmodule'
      (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ w)
  have : Module.Finite R (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ w) := by
    rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
    exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport R
      {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w})
  unfold rankOneWeightPiece
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

variable [Nontrivial R]

/-- The rank of a weight piece counts finite exponent vectors with that weighted sum. -/
theorem finrank_rankOneWeightPiece (w : ℕ) :
    Module.finrank R (rankOneWeightPiece R w) =
      Nat.card ↥{d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w} := by
  let e := (SymmetricAlgebra.equivMvPolynomial
    (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R))).toLinearEquiv.ofSubmodule'
      (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ w)
  unfold rankOneWeightPiece
  rw [e.finrank_eq, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport R
    {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w})

private abbrev weightVector (w : ℕ) :=
  {v : Fin w → Fin (w + 1) // ∑ i : Fin w, (i.val + 1) * (v i).val = w}

private def encodeExponents (w : ℕ) (v : Fin w → Fin (w + 1)) : ℕ →₀ ℕ :=
  Finsupp.embDomain Fin.valEmbedding (Finsupp.equivFunOnFinite.symm (fun i ↦ (v i).val))

private theorem weight_encode (w : ℕ) (v : Fin w → Fin (w + 1)) :
    Finsupp.weight Nat.succ (encodeExponents w v) =
      ∑ i : Fin w, (i.val + 1) * (v i).val := by
  classical
  rw [encodeExponents, Finsupp.weight_apply, Finsupp.sum_embDomain]
  rw [Finsupp.sum_fintype _ (fun a b ↦ b • (Fin.valEmbedding a).succ)
    (fun _ ↦ zero_smul _ _)]
  simp [mul_comm]

private def captureExponents (w : ℕ)
    (d : {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w}) : Fin w → Fin (w + 1) :=
  fun i ↦ ⟨d.val i.val, by
    have := Finsupp.le_weight Nat.succ (by simp) d.val (s := i.val)
    rw [d.property] at this
    omega⟩

private theorem encode_capture (w : ℕ) (d : {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w}) :
    encodeExponents w (captureExponents w d) = d.val := by
  ext i
  by_cases hi : i < w
  · simpa [encodeExponents, captureExponents] using
      Finsupp.embDomain_apply_self Fin.valEmbedding
        (Finsupp.equivFunOnFinite.symm (fun j ↦ (captureExponents w d j).val)) ⟨i, hi⟩
  · have hn : i ∉ Set.range (Fin.valEmbedding (n := w)) := by
      rintro ⟨j, hj⟩
      exact hi (hj ▸ j.isLt)
    rw [encodeExponents, Finsupp.embDomain_of_notMem_range _ _ _ hn]
    symm
    by_contra hne
    have := Finsupp.le_weight_of_ne_zero' Nat.succ hne
    rw [d.property] at this
    omega

private def weightVectorEquiv (w : ℕ) :
    {d : ℕ →₀ ℕ | Finsupp.weight Nat.succ d = w} ≃ weightVector w where
  toFun d := ⟨captureExponents w d, by
    rw [← weight_encode, encode_capture]
    exact d.property⟩
  invFun v := ⟨encodeExponents w v.val, (weight_encode w v.val).trans v.property⟩
  left_inv d := Subtype.ext (encode_capture w d)
  right_inv v := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    simpa [captureExponents, encodeExponents] using
      Finsupp.embDomain_apply_self Fin.valEmbedding
        (Finsupp.equivFunOnFinite.symm (fun j ↦ (v.val j).val)) i

/-- The rank-one Fock weight-0 piece has rank 1. -/
theorem finrank_rankOneWeightPiece_zero :
    Module.finrank R (rankOneWeightPiece R 0) = 1 := by
  rw [finrank_rankOneWeightPiece, Nat.card_congr (weightVectorEquiv 0),
    Nat.card_eq_fintype_card]
  decide

/-- The rank-one Fock weight-1 piece has rank 1. -/
theorem finrank_rankOneWeightPiece_one :
    Module.finrank R (rankOneWeightPiece R 1) = 1 := by
  rw [finrank_rankOneWeightPiece, Nat.card_congr (weightVectorEquiv 1),
    Nat.card_eq_fintype_card]
  decide

/-- The rank-one Fock weight-2 piece has rank 2. -/
theorem finrank_rankOneWeightPiece_two :
    Module.finrank R (rankOneWeightPiece R 2) = 2 := by
  rw [finrank_rankOneWeightPiece, Nat.card_congr (weightVectorEquiv 2),
    Nat.card_eq_fintype_card]
  decide

/-- The rank-one Fock weight-3 piece has rank 3. -/
theorem finrank_rankOneWeightPiece_three :
    Module.finrank R (rankOneWeightPiece R 3) = 3 := by
  rw [finrank_rankOneWeightPiece, Nat.card_congr (weightVectorEquiv 3),
    Nat.card_eq_fintype_card]
  decide

/-- The rank-one Fock weight-4 piece has rank 5. -/
theorem finrank_rankOneWeightPiece_four :
    Module.finrank R (rankOneWeightPiece R 4) = 5 := by
  rw [finrank_rankOneWeightPiece, Nat.card_congr (weightVectorEquiv 4),
    Nat.card_eq_fintype_card]
  decide

end TauCeti.HeisenbergFockSpace
