/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.Defect.GeneralLinear
public import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.GeneralLinear
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.LocalField
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Semilinear
import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Rank
import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Borel
import TauCeti.Algebra.Category.FiniteIsocrystal.Classification.LocalField
import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.LocalField
import TauCeti.Algebra.Order.BigOperators.Majorization.TwoValued
import TauCeti.CategoryTheory.Linear.Conj
import TauCeti.NumberTheory.LocalField.Unramified.SigmaCentralizer.Reductive

/-!
# Quasi-split `σ`-centralizers for `GL_n`

Let `E` be a nonarchimedean local field of characteristic zero, `Breve E` the completion of its
maximal unramified extension, and `b ∈ GL_n(Breve E)`. We determine when the `σ`-centralizer `J_b`
(`TauCeti.MaxUnramifiedCompletion.sigmaCentralizer`) is quasi-split, that is, when it has a Borel
subgroup over `E` (`TauCeti.HopfIdeal.IsBorel`): this holds if and only if `b` has defect zero, if
and only if all Newton slopes of `b` are integers.

If a slope is not an integer, then a noncommutative division algebra occurs in `End D_b`, for the
isocrystal `D_b` of `b`, and the unit group `J_b` of `End D_b` has no Borel subgroup over `E`
(`TauCeti.UnitGroup.comp_comm_of_isBorel`). If the defect is zero, then the split rank of `J_b` is
`n`. This is also the largest split rank that `J_b` can have over an extension of `E`, so `J_b` has
a split maximal torus, and it has a Borel subgroup because it is reductive
(`TauCeti.SplitMaximalTorus.exists_isBorel`).

Now let `μ` be a minuscule cocharacter of `GL_n`: its coordinates take only two consecutive values
`m` and `m + 1`. If a class in `B(GL_n, {μ})` has integral slopes, then these slopes are a
permutation of the coordinates of `μ`, because they are majorized by `μ`. So exactly one class in
`B(GL_n, {μ})` has a quasi-split centralizer, namely the ordinary class, that of
`diag(π ^ μ₁, …, π ^ μₙ)` for a uniformizer `π` of `E`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.exists_isBorel_sigmaCentralizer_iff_defect_eq_zero`,
  `TauCeti.MaxUnramifiedCompletion.exists_isBorel_sigmaCentralizer_iff_den_eq_one`: `J_b` is
  quasi-split if and only if the defect of `b` is zero, if and only if the slopes are integers.
* `TauCeti.MaxUnramifiedCompletion.exists_isBorel_sigmaCentralizer_iff_mk_eq_mk_diagonal`: for `b`
  in `B(GL_n, {μ})` with `μ` minuscule, `J_b` is quasi-split if and only if `b` is ordinary.
* `TauCeti.MaxUnramifiedCompletion.setOf_mem_acceptableClasses_exists_isBorel_eq`: the ordinary
  class is the only class in `B(GL_n, {μ})` with a quasi-split centralizer.

## References

* A. Caraiani, P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Ann. of Math. 186 (2017), Lemma 5.5.8 and the footnote before it on p. 748.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §4.
-/

public section

open CategoryTheory Module ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CharZero E] {π : 𝒪[E]} {n : ℕ}
  {b : WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] Breve E)}

/-- **A Borel subgroup of `J_b` forces integral slopes**, for `b ∈ GL_n(Breve E)`. For a block slope
`q` of `b`, the group `J_b` involves the units of the division algebra `End D_q` of dimension
`q.den ^ 2` over its center `E`. If `J_b` has a Borel subgroup over `E`, this division algebra is
commutative, so `q` is an integer. -/
theorem den_eq_one_of_isBorel_sigmaCentralizer (hπ : Irreducible π) {S : Multiset ℚ}
    {I : HopfIdeal E (sigmaCentralizer b)} (hI : HopfIdeal.IsBorel E (sigmaCentralizer b) I)
    (hS : ((GeneralLinear.pointToGeneralLinear n b :
      Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
        (frobenius E : Breve E →+* Breve E)).HasBlockSlopes (algebraMap E (Breve E) π) S)
    {q : ℚ} (hq : q ∈ S) : q.den = 1 := by
  let D := FiniteIsocrystal.ofMatrix (frobenius E) (GeneralLinear.pointToGeneralLinear n b)
  obtain ⟨e⟩ := (FiniteIsocrystal.nonempty_iso_standardBlockSum_iff
    (hπ := hπ.algebraMap_breve_ne_zero) (D := D)).2 hS
  let C := CategoryTheory.End D
  have hDE : D.frobeniusMatrix (Pi.basisFun (Breve E) (Fin n)) =
      GeneralLinear.pointsMulEquiv n b := by
    rw [GeneralLinear.pointsMulEquiv_apply]
    exact FiniteIsocrystal.frobeniusMatrix_ofMatrix_basisFun _ _
  classical
  let g := sigmaCentralizerIsoUnitGroup (Pi.basisFun (Breve E) (Fin n)) hDE
    (AlgEquiv.refl : C ≃ₐ[E] CategoryTheory.End D)
  have hI' := hI.comapOfIso (H := .of E (UnitGroup.coordinateHopfAlgebra E C))
    (L := .of E (sigmaCentralizer b)) (ObjectProperty.isoMk _ g.symm)
  let B := fun q : S ↦ FiniteIsocrystal.standardBlock (frobenius E) hπ.algebraMap_breve_ne_zero
    (q : ℚ).num (q : ℚ).den
  have : ∀ q, NeZero (q : ℚ).den := fun q ↦ ⟨q.den_nz⟩
  have (q : S) : Simple (B q) := (simple_standardBlock_iff hπ).2 (q : ℚ).reduced
  have h := UnitGroup.comp_comm_of_isBorel hI' (FiniteIsocrystal.isBilimitBicone B)
    (e.conjAlgEquiv E) ⟨q, ⟨0, Multiset.count_pos.2 hq⟩⟩
  have hslope : (FiniteIsocrystal.standardBlock (frobenius E) hπ.algebraMap_breve_ne_zero
      q.num q.den).frobenius.HasBlockSlopes (algebraMap E (Breve E) π) {q} := by
    simpa only [Rat.num_div_den] using
      FiniteIsocrystal.hasBlockSlopes_standardBlock q.den_pos q.reduced
  have hfin := finrank_end_of_hasBlockSlopes hslope
  have hsimple := this ⟨q, ⟨0, Multiset.count_pos.2 hq⟩⟩
  have hcentral := isCentral_end (D := FiniteIsocrystal.standardBlock (frobenius E)
    hπ.algebraMap_breve_ne_zero q.num q.den)
  have hbot : (⊥ : Subalgebra E (CategoryTheory.End (FiniteIsocrystal.standardBlock (frobenius E)
      hπ.algebraMap_breve_ne_zero q.num q.den))) = ⊤ :=
    top_le_iff.1 (le_trans (fun x _ ↦ Subalgebra.mem_center_iff.2 fun y ↦
      End.ext (by rw [End.mul_asHom, End.mul_asHom]; exact h x.asHom y.asHom)) hcentral.out)
  rw [Subalgebra.bot_eq_top_iff_finrank_eq_one, hfin] at hbot
  exact (Nat.pow_eq_one.1 hbot).resolve_right two_ne_zero

/-- **`J_b` is quasi-split if and only if `b` has defect zero**, for `G = GL_n` over a local field
of characteristic zero. -/
theorem exists_isBorel_sigmaCentralizer_iff_defect_eq_zero :
    (∃ I : HopfIdeal E (sigmaCentralizer b), HopfIdeal.IsBorel E (sigmaCentralizer b) I) ↔
      KottwitzSet.defect (H := GeneralLinear.coordinateHopfAlgebra E n) (.mk _ b) = 0 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have hinj : Function.Injective ((GeneralLinear.pointToGeneralLinear n b :
      Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear (frobenius E : Breve E →+* Breve E)) :=
    Matrix.mulVecSemilinear_injective (frobenius E : Breve E →+* Breve E).injective
      (Matrix.mulVec_injective_of_isUnit (GeneralLinear.pointToGeneralLinear n b).isUnit)
  obtain ⟨S, hS⟩ := (existsUnique_hasBlockSlopes hπ hinj).exists
  refine ⟨fun ⟨I, hI⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hn := hS.finrank_eq
    rw [Multiset.map_congr rfl fun q hq ↦ den_eq_one_of_isBorel_sigmaCentralizer hπ hI hS hq,
      Multiset.map_const', Multiset.sum_replicate, finrank_fin_fun, smul_eq_mul, mul_one] at hn
    rw [KottwitzSet.defect_mk_generalLinear hπ hS, hn, sub_self]
  · rw [KottwitzSet.defect_mk, splitRank_generalLinear, sub_eq_zero, Nat.cast_inj] at h
    let _ := GeneralLinear.standardComodule E n
    have hT := CommHopfAlgCat.splitRank_baseChange_twistedCentralizer_le
      (σ := (frobenius E : Breve E →ₐ[E] Breve E)) (fun _ ↦ frobenius_eq_self_iff.1) b
      (GeneralLinear.isFaithful_standardComodule E n)
    rw [finrank_fin_fun] at hT
    obtain ⟨T⟩ := nonempty_splitMaximalTorus_of_splitRank_le (H := sigmaCentralizer b) h.le
      fun K _ _ _ ↦ hT K
    have hG : reductiveCommHopfAlgProperty E (.of E (GeneralLinear.coordinateHopfAlgebra E n)) :=
      (reductiveCommHopfAlgProperty E).prop_of_iso
        (ObjectProperty.isoMk _ (eqToIso (GeneralLinear.finiteTypeCoordinateHopfAlgebra_obj E n)))
        (GeneralLinear.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra E n)
    obtain ⟨I, hI, -⟩ := T.exists_isBorel (reductive_sigmaCentralizer b hG)
    exact ⟨I, hI⟩

/-- **`J_b` is quasi-split if and only if all Newton slopes of `b` are integers**, for `G = GL_n`
over a local field of characteristic zero. -/
theorem exists_isBorel_sigmaCentralizer_iff_den_eq_one (hπ : Irreducible π) {ι : Type*}
    {s : ι → ℚ}
    (hs : ((GeneralLinear.pointToGeneralLinear n b :
      Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
        (frobenius E : Breve E →+* Breve E)).HasNewtonSlopes (algebraMap E (Breve E) π) s) :
    (∃ I : HopfIdeal E (sigmaCentralizer b), HopfIdeal.IsBorel E (sigmaCentralizer b) I) ↔
      ∀ i, (s i).den = 1 :=
  exists_isBorel_sigmaCentralizer_iff_defect_eq_zero.trans
    (KottwitzSet.defect_mk_generalLinear_eq_zero_iff hπ hs)

/-- **A quasi-split centralizer selects the ordinary class in the minuscule case.** Let
`μ : Fin n → ℤ` take only the values `m` and `m + 1`, and let the class of `b ∈ GL_n(Breve E)` lie
in `B(GL_n, {μ})`. Then `J_b` has a Borel subgroup over `E` if and only if `b` is `σ`-conjugate to
`diag(π ^ μ₁, …, π ^ μₙ)`.

For a cocharacter `μ` with other values this fails: for `μ = (1, -1)`, the group `J_b` of the basic
class of `b = 1` is `GL₂`. -/
theorem exists_isBorel_sigmaCentralizer_iff_mk_eq_mk_diagonal
    (hπ : Irreducible π) {ϖ : (Breve E)ˣ} (hϖ : (ϖ : Breve E) = algebraMap E (Breve E) π)
    {μ : Fin n → ℤ} {m : ℤ} (hμ : ∀ i, μ i = m ∨ μ i = m + 1)
    (hb : .mk _ (GeneralLinear.pointToGeneralLinear n b) ∈
      GeneralLinear.acceptableClasses (frobenius E : Breve E →+* Breve E) ϖ μ) :
    (∃ I : HopfIdeal E (sigmaCentralizer b), HopfIdeal.IsBorel E (sigmaCentralizer b) I) ↔
      MonoidHom.TwistedConjClasses.mk
        (Matrix.GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
        (GeneralLinear.pointToGeneralLinear n b) =
      .mk _ (Matrix.GeneralLinearGroup.diagonal fun i ↦ ϖ ^ μ i) := by
  have hdiag := MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk_diagonal_zpow
    (frobenius E : Breve E →+* Breve E) ϖ μ
  constructor
  · intro h
    obtain ⟨s, hs, hsμ⟩ := GeneralLinear.mem_acceptableClasses.1 hb
    have hden := (exists_isBorel_sigmaCentralizer_iff_den_eq_one hπ
      (hϖ ▸ MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk.1 hs)).1 h
    obtain ⟨τ, hτ⟩ := hsμ.exists_perm_eq_comp (c := (m : ℚ)) (d := m + 1) (by simp)
      (fun i ↦ (hμ i).imp (congrArg Int.cast) fun h ↦ by simp [h]) fun i ↦ by
        rw [← Rat.intCast_num_of_den_eq_one (hden i)]
        exact_mod_cast le_or_gt (s i).num m
    refine hs.eq_of_hasNewtonSlopes ?_ (fun _ ↦ exists_minimalPeriod_frobenius_eq E) ?_
    · rw [hϖ]
      exact (frobenius E).commutes _
    · rw [hτ]
      exact (MonoidHom.TwistedConjClasses.hasNewtonSlopes_comp_equiv_iff τ).2 hdiag
  · intro h
    rw [← h] at hdiag
    exact (exists_isBorel_sigmaCentralizer_iff_den_eq_one hπ
      (hϖ ▸ MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk.1 hdiag)).2
      fun i ↦ Rat.den_intCast _

/-- **Exactly one class of `B(GL_n, {μ})` has a quasi-split centralizer in the minuscule case**: if
`μ : Fin n → ℤ` takes only the values `m` and `m + 1`, it is the class of
`diag(π ^ μ₁, …, π ^ μₙ)`. For `m = -1` and `μ = (-1, …, -1, 0, …, 0)`, this is the ordinary class
`diag(π⁻¹, …, π⁻¹, 1, …, 1)` of `B(GL_n, {μ})`. -/
theorem setOf_mem_acceptableClasses_exists_isBorel_eq
    (hπ : Irreducible π) {ϖ : (Breve E)ˣ} (hϖ : (ϖ : Breve E) = algebraMap E (Breve E) π)
    {μ : Fin n → ℤ} {m : ℤ} (hμ : ∀ i, μ i = m ∨ μ i = m + 1) :
    {c | c ∈ GeneralLinear.acceptableClasses (frobenius E : Breve E →+* Breve E) ϖ μ ∧
      ∃ (b : WithConv (GeneralLinear.coordinateHopfAlgebra E n →ₐ[E] Breve E))
        (I : HopfIdeal E (sigmaCentralizer b)),
        .mk _ (GeneralLinear.pointToGeneralLinear n b) = c ∧
          HopfIdeal.IsBorel E (sigmaCentralizer b) I} =
      {.mk _ (Matrix.GeneralLinearGroup.diagonal fun i ↦ ϖ ^ μ i)} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨GeneralLinear.mk_diagonal_zpow_mem_acceptableClasses _ ϖ μ, ?_⟩, ?_⟩
  · let g := Matrix.GeneralLinearGroup.diagonal fun i ↦ ϖ ^ μ i
    let b := (GeneralLinear.pointsMulEquiv (R := E) (A := Breve E) n).symm g
    have hb : GeneralLinear.pointToGeneralLinear n b = g := by
      rw [← GeneralLinear.pointsMulEquiv_apply, MulEquiv.apply_symm_apply]
    obtain ⟨I, hI⟩ := (exists_isBorel_sigmaCentralizer_iff_mk_eq_mk_diagonal (b := b) hπ hϖ hμ
      (hb ▸ GeneralLinear.mk_diagonal_zpow_mem_acceptableClasses _ ϖ μ)).2 (by rw [hb])
    exact ⟨b, I, by rw [hb], hI⟩
  · rintro _ ⟨hc, b, I, rfl, hI⟩
    exact (exists_isBorel_sigmaCentralizer_iff_mk_eq_mk_diagonal hπ hϖ hμ hc).1 ⟨I, hI⟩

end TauCeti.MaxUnramifiedCompletion
