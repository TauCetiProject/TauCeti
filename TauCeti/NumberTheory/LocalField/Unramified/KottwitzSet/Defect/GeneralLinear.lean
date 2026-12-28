/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.Defect.Basic
public import TauCeti.RingTheory.Isocrystal.DecentBasis.LocalField
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Semilinear
import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Diagonalizable
import TauCeti.Algebra.Group.FreeAbelianCharacter
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semilinear
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation

/-!
# The defect of a `σ`-conjugacy class in `GL_n`

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` the Frobenius and `b ∈ GL_n(Breve E)`. By the theorem of Dieudonné and Manin, the
isocrystal `(Breve E)ⁿ` with the map `x ↦ b σ(x)` is a direct sum of simple isocrystals, the blocks.
A simple isocrystal of slope `s / r` in lowest terms has dimension `r`. This file proves that the
split rank of the `σ`-centralizer `J_b` is the number `m` of blocks, so that the defect of the class
of `b` is `n - m`.

One inequality holds for every affine group `G` and every faithful representation `V`
of `G`: the weight spaces of a split torus in `J_b` are stable under the Frobenius of the isocrystal
of `V`, so the rank of the torus is at most the number of blocks. For the other inequality, `b` is
`σ`-conjugate to a block diagonal matrix, which commutes with the block scalar matrices.

In terms of the Newton slopes `λ₁, …, λ_n` of `b` the defect is `∑ i, (1 - 1 / d i)`, where `d i` is
the denominator of `λ_i`. So the defect is `0` exactly when all slopes are integers. For example, in
`GL₂` the slopes `(1, 0)` give the defect `0`, although such a `b` is not basic, and the slopes
`(1/2, 1/2)` give the defect `1`.

## Main results

In the namespace `TauCeti.MaxUnramifiedCompletion`:

* `splitRank_sigmaCentralizer_le_card`: the split rank of `J_b` is at most the number of blocks in
  the isocrystal of a faithful representation.
* `splitRank_sigmaCentralizer_generalLinear`: for `GL_n` the split rank of `J_b` is the number of
  blocks.
* `KottwitzSet.defect_mk_generalLinear`: the defect is `n` minus the number of blocks.
* `KottwitzSet.defect_mk_generalLinear_eq_sum`, `KottwitzSet.defect_generalLinear_eq_sum`: the
  defect in terms of the Newton slopes.
* `KottwitzSet.defect_mk_generalLinear_eq_zero_iff`: the defect is `0` if and only if all slopes are
  integers.
* `KottwitzSet.defect_mk_generalLinear_of_den_eq`: the defect of a simple isocrystal is `n - 1`.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), Section 2.2.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
-/

public section

open Module ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

universe u

variable {E H : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]} (hπ : Irreducible π)

attribute [local instance] Comodule.baseChange in
include hπ in
/-- **Upper bound for the split rank of `J_b`.** Let `V` be a faithful representation of an affine
group `G` over `E`, and let `b ∈ G(Breve E)`. Then the split rank of `J_b` is at most the number of
blocks in the isocrystal `Breve E ⊗[E] V` attached to `b`. -/
theorem splitRank_sigmaCentralizer_le_card [CommRing H] [HopfAlgebra E H]
    {b : WithConv (H →ₐ[E] Breve E)} {V : Type u} [AddCommGroup V] [Module E V] [Comodule E H V]
    (hV : Comodule.IsFaithful (k := E) (H := H) (V := V)) {S : Multiset ℚ}
    (hS : LinearMap.HasBlockSlopes (L := Breve E) (V := Breve E ⊗[E] V)
      (Comodule.semilinearEndOfPoint V (frobenius E : Breve E →ₐ[E] Breve E) b)
      (algebraMap E (Breve E) π) S) :
    splitRank E (sigmaCentralizer b) ≤ S.card := by
  rw [splitRank_def]
  refine csSup_le' fun r ⟨φ, hφ⟩ ↦ ?_
  let _ : DecidableEq (Multiplicative (Fin r →₀ ℤ)) := Classical.decEq _
  have hrank :=
    CommHopfAlgCat.finrank_additive_le_ncard_weightSpace_monoidAlgebraBaseChange _ hV hφ
  rw [finrank_additive_multiplicative_finsupp, Fintype.card_fin] at hrank
  exact hrank.trans (ncard_ne_bot_le_card_of_hasBlockSlopes (V := Breve E ⊗[E] V) hπ hS
    (DiagonalizableGroup.isInternal_weightSpace (Breve E ⊗[E] V) _) fun _ _ ↦
      CommHopfAlgCat.semilinearEndOfPoint_mem_weightSpace_monoidAlgebraBaseChange _ φ)

section GeneralLinear

variable {n : ℕ} {b : WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] Breve E)}
  {S : Multiset ℚ}

/-- The split rank of `J_b` for `b ∈ GL_n(Breve E)` is at least the number of blocks. -/
private theorem card_le_splitRank_sigmaCentralizer {ϖ : Breve E}
    (hS : ((GeneralLinear.pointToGeneralLinear n b :
      Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
        (frobenius E : Breve E →+* Breve E)).HasBlockSlopes ϖ S) :
    S.card ≤ splitRank E (sigmaCentralizer b) := by
  classical
  let σ : Breve E →+* Breve E := (frobenius E : Breve E →+* Breve E)
  let σ' : Breve E →+* Breve E := ((frobenius E).symm : Breve E →+* Breve E)
  have : RingHomInvPair σ σ' := .of_ringEquiv (frobenius E).toRingEquiv
  have : RingHomInvPair σ' σ := .of_ringEquiv_symm (frobenius E).toRingEquiv
  let Φ := Matrix.GeneralLinearGroup.mulVecSemilinearEquiv σ
    (GeneralLinear.pointToGeneralLinear n b)
  have hΦ : Φ.toLinearMap.HasBlockSlopes ϖ S := by
    rwa [Matrix.GeneralLinearGroup.toLinearMap_mulVecSemilinearEquiv]
  obtain ⟨e, p, hp, he⟩ := hΦ.exists_basis_fin (finrank_fin_fun (Breve E))
  -- The point `b'` is `σ`-conjugate to `b`, and its matrix is block diagonal.
  let b' := (GeneralLinear.pointsMulEquiv (R := E) (A := Breve E) n).symm (Φ.toMatrixGLₛₗ e)
  have hb' : GeneralLinear.pointToGeneralLinear n b' = Φ.toMatrixGLₛₗ e := by
    rw [← GeneralLinear.pointsMulEquiv_apply, MulEquiv.apply_symm_apply]
  have hbb' : (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) = .mk _ b' := by
    apply (GeneralLinear.twistedConjClassesEquiv n (frobenius E : Breve E →ₐ[E] Breve E)).injective
    rw [GeneralLinear.twistedConjClassesEquiv_mk, GeneralLinear.twistedConjClassesEquiv_mk,
      GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointsMulEquiv_apply, hb']
    have h := LinearEquiv.mk_toMatrixGLₛₗ_eq_mk Φ (Pi.basisFun (Breve E) (Fin n)) e
    rwa [Matrix.GeneralLinearGroup.toMatrixGLₛₗ_mulVecSemilinearEquiv] at h
  have hf := GeneralLinear.twistedCentralizerHomOfCommute_surjective_of_blockDiagonal
    (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) (b := b') hp
    fun i j hij ↦ by
      rw [hb', LinearEquiv.coe_toMatrixGLₛₗ, Basis.toMatrix_apply]
      exact he i j hij
  have hrank := finrank_le_splitRank (k := E) (H := sigmaCentralizer b') hf
  rw [finrank_additive_multiplicative_finsupp, Multiset.card_coe] at hrank
  exact hrank.trans_eq (splitRank_sigmaCentralizer_eq_of_mk_eq_mk hbb').symm

/-- A family of Newton slopes of `b ∈ GL_n(Breve E)` has `n` members. -/
private theorem finite_and_natCard_eq_of_hasNewtonSlopes {ϖ : Breve E} {ι : Type*} {s : ι → ℚ}
    (hs : ((GeneralLinear.pointToGeneralLinear n b :
      Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
        (frobenius E : Breve E →+* Breve E)).HasNewtonSlopes ϖ s) :
    Finite ι ∧ Nat.card ι = n := by
  obtain ⟨e, -⟩ := LinearMap.hasNewtonSlopes_iff.1 hs
  exact ⟨Module.Finite.finite_basis e, by rw [← finrank_eq_nat_card_basis e, finrank_fin_fun]⟩

include hπ

/-- **The split rank of `J_b` for `GL_n`** is the number of blocks in the isocrystal of `b`. -/
theorem splitRank_sigmaCentralizer_generalLinear
    (hS : ((GeneralLinear.pointToGeneralLinear n b :
      Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
        (frobenius E : Breve E →+* Breve E)).HasBlockSlopes (algebraMap E (Breve E) π) S) :
    splitRank E (sigmaCentralizer b) = S.card := by
  refine le_antisymm ?_ (card_le_splitRank_sigmaCentralizer hS)
  let _ := GeneralLinear.standardComodule E n
  exact splitRank_sigmaCentralizer_le_card hπ (GeneralLinear.isFaithful_standardComodule E n)
    ((GeneralLinear.hasBlockSlopes_semilinearEndOfPoint_iff n
      (σ := (frobenius E : Breve E →ₐ[E] Breve E))).2 hS)

namespace KottwitzSet

/-- **The defect for `GL_n`** is `n` minus the number of blocks in the isocrystal of `b`. -/
theorem defect_mk_generalLinear
    (hS : ((GeneralLinear.pointToGeneralLinear n b :
      Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
        (frobenius E : Breve E →+* Breve E)).HasBlockSlopes (algebraMap E (Breve E) π) S) :
    defect (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) = n - S.card := by
  rw [defect_mk, splitRank_generalLinear, splitRank_sigmaCentralizer_generalLinear hπ hS]

/-- **The defect for `GL_n` in terms of Newton slopes**: if `b` has the Newton slopes `s i`, then
the defect is the sum of the numbers `1 - 1 / d i`, where `d i` is the denominator of `s i`. The
slopes may be indexed by any finite type, which then has `n` elements. -/
theorem defect_mk_generalLinear_eq_sum {ι : Type*} [Fintype ι] {s : ι → ℚ}
    (hs : ((GeneralLinear.pointToGeneralLinear n b :
      Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
        (frobenius E : Breve E →+* Breve E)).HasNewtonSlopes (algebraMap E (Breve E) π) s) :
    (defect (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) : ℚ) =
      ∑ i, (1 - ((s i).den : ℚ)⁻¹) := by
  have hinj : Function.Injective ((GeneralLinear.pointToGeneralLinear n b :
      Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear (frobenius E : Breve E →+* Breve E)) :=
    Matrix.mulVecSemilinear_injective (frobenius E : Breve E →+* Breve E).injective
      (Matrix.mulVec_injective_of_isUnit (GeneralLinear.pointToGeneralLinear n b).isUnit)
  obtain ⟨S, hS⟩ := (existsUnique_hasBlockSlopes hπ hinj).exists
  have hn : Fintype.card ι = n := by
    rw [← Nat.card_eq_fintype_card, (finite_and_natCard_eq_of_hasNewtonSlopes hs).2]
  rw [defect_mk_generalLinear hπ hS, Finset.sum_sub_distrib,
    hS.sum_inv_den_eq_card (frobenius_valuation_eq (E := E)) hπ.algebraMap_breve_ne_zero
      hπ.valuation_algebraMap_breve_lt_one.ne (AlgEquiv.commutes _ _) hs]
  simp [hn]

/-- The defect of a class in `B(GL_n)` in terms of its Newton vector `ν`: it is the sum of the
numbers `1 - 1 / d i`, where `d i` is the denominator of `ν i`. -/
theorem defect_generalLinear_eq_sum
    (c : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) :
    (defect c : ℚ) = ∑ i, (1 - (((newtonVectorEquiv hπ n
      (GeneralLinear.twistedConjClassesEquiv n (frobenius E : Breve E →ₐ[E] Breve E) c) :
        Fin n → ℚ) i).den : ℚ)⁻¹) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  refine defect_mk_generalLinear_eq_sum hπ ?_
  rw [GeneralLinear.twistedConjClassesEquiv_mk, GeneralLinear.pointsMulEquiv_apply]
  exact (newtonVectorEquiv_mk_eq_iff hπ).1 rfl

/-- The defect of the class of `b ∈ GL_n(Breve E)` is `0` if and only if all Newton slopes of `b`
are integers. -/
theorem defect_mk_generalLinear_eq_zero_iff {ι : Type*} {s : ι → ℚ}
    (hs : ((GeneralLinear.pointToGeneralLinear n b :
      Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
        (frobenius E : Breve E →+* Breve E)).HasNewtonSlopes (algebraMap E (Breve E) π) s) :
    defect (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) = 0 ↔
      ∀ i, (s i).den = 1 := by
  have := (finite_and_natCard_eq_of_hasNewtonSlopes hs).1
  have := Fintype.ofFinite ι
  rw [← Int.cast_eq_zero (α := ℚ), defect_mk_generalLinear_eq_sum hπ hs,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.2 (Nat.cast_inv_le_one _)]
  simp only [Finset.mem_univ, true_imp_iff, sub_eq_zero, eq_comm (a := (1 : ℚ)), inv_eq_one,
    Nat.cast_eq_one]

/-- If the isocrystal of `b ∈ GL_n(Breve E)` is simple, that is, if all Newton slopes of `b` have
the denominator `n`, then the defect is `n - 1`. For instance, it is `1` for the
slopes `(1/2, 1/2)`. -/
theorem defect_mk_generalLinear_of_den_eq {ι : Type*} {s : ι → ℚ} (hn : n ≠ 0)
    (hs : ((GeneralLinear.pointToGeneralLinear n b :
      Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
        (frobenius E : Breve E →+* Breve E)).HasNewtonSlopes (algebraMap E (Breve E) π) s)
    (hden : ∀ i, (s i).den = n) :
    defect (.mk _ b : KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E n)) = n - 1 := by
  obtain ⟨_, hcard⟩ := finite_and_natCard_eq_of_hasNewtonSlopes hs
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at hcard
  rw [← Int.cast_inj (α := ℚ), defect_mk_generalLinear_eq_sum hπ hs]
  simp [hden, hn, hcard]

end KottwitzSet

end GeneralLinear

end TauCeti.MaxUnramifiedCompletion
