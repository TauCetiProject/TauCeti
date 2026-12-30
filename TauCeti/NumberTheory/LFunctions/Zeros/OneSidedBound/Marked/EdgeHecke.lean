/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegralSourceForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.Existence
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.HeckeOperator
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.ScalingExponent
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.EdgeHecke
public import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Uniformizer
import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke.Edge.Coordinates
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeakApproximation.IntegralOn
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Localization
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.OneRow
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete

/-!
# The scaled Hecke operator at a marked prime as an edge Hecke operator

Fix admissible data `D`, a prime `p`, an embedding `ι : ℂ →+* F` into an ultrametric normed field
over `ℚ_[p]` with integral scalars `𝒪 = ι.integralScalarSubring`, a marked set `Λ`, and `l ∈ Λ`.
Because the spherical subgroup at `l` lies in `D.sourceLevel`
(`IsMarked.sphericalSubgroup_le_sourceLevel`), the scaled Hecke operator
`Y_l = p ^ A_l • T_{l, 𝔯(p)}` (`IsMarked.sourceScaledHeckeOperator`) acts on `D.sourceForms`.

Suppose `T` is a Frobenius cycle over the local ring `W = Localization.AtPrime l.asIdeal` and `𝒪`,
with prime `p`, letters `ZMod N` indexing via `t` the a-places that induce `l` or `l.conjPlace`,
letter maps agreeing with `Φ (t s)` at even letters and `conj ∘ Φ (t s)` at odd letters, and
scaling exponent `A_l = (x * D.b) * #{s | T.isEven s = true}`. Choosing class representatives of
`D.sourceLevel` integral at all places above `p`, we lift the split edge coordinates of
`T_{l, 𝔯(p)}` from the completion `l.adicCompletionIntegers E` to `W`, split the source weight
coordinates into Frobenius exponents at the places in `Q` and tableaux `H` outside `Q`, and show
that `Y_l` intertwines with `𝓔.edgeHeckeOperator T (x * D.b)` along a linear map `f` whose range
is `D.integralSourceForms p ι`
(`IsMarked.exists_edgeCoordinates_sourceScaledHeckeOperator_comp_eq`).
In particular `Y_l` preserves `D.integralSourceForms p ι`
(`IsMarked.sourceScaledHeckeOperator_mem_integralSourceForms`).

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.sourceScaledHeckeOperator`: the scaled Hecke
  operator `Y_l = p ^ A_l • T_{l, 𝔯(p)}` on `D.sourceForms`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.coe_sourceScaledHeckeOperator_apply`: value of
  `sourceScaledHeckeOperator` on a source form.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.commute_sourceScaledHeckeOperator`: the scaled
  Hecke operators at members of `Λ` commute on `D.sourceForms`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.exists_edgeCoordinates_sourceScaledHeckeOperator_comp_eq`:
  given a matching Frobenius cycle `T`, `Y_l` intertwines with an edge Hecke operator of `T` on a
  coordinate presentation of `D.integralSourceForms p ι`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.sourceScaledHeckeOperator_mem_integralSourceForms`:
  `Y_l` preserves `D.integralSourceForms p ι`.

## Provenance

Adapted from `New/UpperBound/Divisibility/HeckeEdges.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(`New.Columns.smul_transpose_map_eq_letterMatrix`,
`New.Columns.kroneckerPi_symPowMatrix_eq_letterRep`, `New.Columns.exists_weylIndex_equiv`,
`New.Columns.exists_schur_eq_map`, and the intertwining `h_lift` in
`New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`).
-/

public noncomputable section

open Finset HeckeRing.GLn IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Matrix
open MvPolynomial NumberField Representation TauCeti.DualWeylModule TauCeti.FrobeniusCycle
open TauCeti.GeneralLinear TauCeti.finiteAdelicUnitaryGroup
open scoped Kronecker NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

section LocalHelpers

/-- The local ring homomorphism `R_v → 𝒪_v` is a local homomorphism. -/
private theorem isLocalHom_localizationToCompletionIntegers {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) :
    IsLocalHom (v.localizationToCompletionIntegers (K := K)) := by
  refine ⟨fun x hx ↦ ?_⟩
  rw [isUnit_iff_dvd_one] at hx ⊢
  exact (v.localizationToCompletionIntegers_dvd_iff (K := K)).mp (by simpa using hx)

/-- The canonical map `R_v → 𝒪_v` induces a bijection on two-block parahoric cosets. -/
private theorem exists_gl_localization_residue_eq {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) {n : ℕ}
    (g' : GL (Fin n) (v.adicCompletionIntegers K)) :
    ∃ g : GL (Fin n) (Localization.AtPrime v.asIdeal),
      (GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := K)) g).val.map
        (residue _) = g'.val.map (residue _) := by
  let φ := v.localizationToCompletionIntegers (K := K)
  have : IsLocalHom φ := isLocalHom_localizationToCompletionIntegers v
  have hsurj : Function.Surjective ((residue (v.adicCompletionIntegers K)).comp φ) := fun y ↦ by
    obtain ⟨r, hr⟩ := v.residue_algebraMap_adicCompletionIntegers_surjective (K := K) y
    exact ⟨algebraMap R _ r, by simpa [φ] using hr⟩
  choose A hA using fun a c : Fin n ↦ hsurj (residue _ (g' a c))
  have hdet_u : IsUnit (Matrix.of A).det := by
    refine isUnit_of_map_unit φ _ ?_
    rw [RingHom.map_det, ← notMem_maximalIdeal, ← residue_eq_zero_iff, RingHom.map_det]
    simp only [RingHom.mapMatrix_apply]
    have hres : ((Matrix.of A).map φ).map (residue _) =
        (g' : Matrix (Fin n) (Fin n) _).map (residue _) := Matrix.ext hA
    rw [hres, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((Units.isUnit (GeneralLinearGroup.det g')).map (residue _)).ne_zero
  exact ⟨Matrix.nonsingInvUnit (Matrix.of A) hdet_u, Matrix.ext hA⟩

/-- The natural map `ParahoricCosets R_v n j → ParahoricCosets 𝒪_v n j` is a bijection. -/
private def parahoricCosetsEquivCompletion {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) (n j : ℕ) :
    ParahoricCosets (Localization.AtPrime v.asIdeal) n j ≃
      ParahoricCosets (v.adicCompletionIntegers K) n j := by
  let φ := v.localizationToCompletionIntegers (K := K)
  have : IsLocalHom φ := isLocalHom_localizationToCompletionIntegers v
  let f : GL (Fin n) (Localization.AtPrime v.asIdeal) →*
      GL (Fin n) (v.adicCompletionIntegers K) := GeneralLinearGroup.map φ
  have hmem (g : GL (Fin n) (Localization.AtPrime v.asIdeal)) :
      f g ∈ parahoricSubgroup (twoBlockLabel j) (maximalIdeal (v.adicCompletionIntegers K)) ↔
        g ∈ parahoricSubgroup (twoBlockLabel j)
          (maximalIdeal (Localization.AtPrime v.asIdeal)) := by
    simp only [mem_parahoricSubgroup, f, GeneralLinearGroup.val_map_apply, Matrix.map_apply,
      mem_maximalIdeal, mem_nonunits_iff, _root_.isUnit_map_iff]
  let toFun : ParahoricCosets (Localization.AtPrime v.asIdeal) n j →
      ParahoricCosets (v.adicCompletionIntegers K) n j :=
    fun q ↦ Quotient.liftOn' q (fun g ↦ (QuotientGroup.mk (f g) :
      ParahoricCosets (v.adicCompletionIntegers K) n j)) fun g h hgh ↦
      QuotientGroup.eq.mpr (by
        have h' : g⁻¹ * h ∈ parahoricSubgroup (twoBlockLabel j)
            (maximalIdeal (Localization.AtPrime v.asIdeal)) :=
          (QuotientGroup.leftRel_apply).mp hgh
        simpa only [map_mul, map_inv] using (hmem (g⁻¹ * h)).mpr h')
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
    change (QuotientGroup.mk (f g) : ParahoricCosets (v.adicCompletionIntegers K) n j) =
      QuotientGroup.mk (f h) at hab
    rw [QuotientGroup.eq] at hab ⊢
    exact (hmem (g⁻¹ * h)).mp (by simpa only [map_mul, map_inv] using hab)
  · intro b
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨g, hfg⟩ := exists_gl_localization_residue_eq v g'
    refine ⟨QuotientGroup.mk g, QuotientGroup.eq.mpr ((mem_parahoricSubgroup _ _).mpr ?_)⟩
    intro a c hac
    rw [← residue_eq_zero_iff]
    have hres_inv : (((f g)⁻¹ * g').val).map (residue _) = 1 := by
      rw [Units.val_mul, Matrix.map_mul, ← hfg, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have := congrFun (congrFun hres_inv a) c
    simpa only [Matrix.map_apply, Matrix.one_apply,
      show a ≠ c from fun h ↦ by subst h; exact hac.ne rfl, ↓reduceIte] using this

/-- If a matrix in `GL n K` has completion image lying in `GL n 𝒪_v`, it lifts to `GL n R_v`. -/
private theorem exists_gl_localization_of_map_eq {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) {n : ℕ}
    (M : GL (Fin n) K) (M' : GL (Fin n) (v.adicCompletionIntegers K))
    (hM : GeneralLinearGroup.map (algebraMap K (v.adicCompletion K)) M =
      GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) M') :
    ∃ L : GL (Fin n) (Localization.AtPrime v.asIdeal),
      GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) K) L = M ∧
      GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := K)) L = M' := by
  have hentry (A : Matrix (Fin n) (Fin n) K)
      (A' : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K))
      (hA : A.map (algebraMap K (v.adicCompletion K)) =
        A'.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))) :
      ∃ B : Matrix (Fin n) (Fin n) (Localization.AtPrime v.asIdeal),
        B.map (algebraMap (Localization.AtPrime v.asIdeal) K) = A := by
    have h (a c : Fin n) : IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) (A a c) :=
      (v.isInteger_adicCompletionIntegers_algebraMap_iff (A a c)).mp
        ⟨A' a c, (congrFun (congrFun hA a) c).symm⟩
    choose B hB using h
    exact ⟨Matrix.of B, Matrix.ext fun a c ↦ hB a c⟩
  obtain ⟨B, hB⟩ := hentry M.val M'.val (congrArg Units.val hM)
  obtain ⟨C, hC⟩ := hentry M⁻¹.val M'⁻¹.val (by
    simpa only [← GeneralLinearGroup.val_map_apply, map_inv] using congrArg (fun u ↦ (u⁻¹).val) hM)
  have hinj : Function.Injective (algebraMap (Localization.AtPrime v.asIdeal) K) :=
    FaithfulSMul.algebraMap_injective (Localization.AtPrime v.asIdeal) K
  have hBC : B * C = 1 := Matrix.ext fun a c ↦ hinj <| by
    have hmul : (B * C).map (algebraMap (Localization.AtPrime v.asIdeal) K) =
        (1 : Matrix (Fin n) (Fin n) K) := by
      rw [Matrix.map_mul, hB, hC, Units.mul_inv]
    simpa [Matrix.one_apply] using congrFun (congrFun hmul a) c
  have hCB : C * B = 1 := Matrix.ext fun a c ↦ hinj <| by
    have hmul : (C * B).map (algebraMap (Localization.AtPrime v.asIdeal) K) =
        (1 : Matrix (Fin n) (Fin n) K) := by
      rw [Matrix.map_mul, hC, hB, Units.inv_mul]
    simpa [Matrix.one_apply] using congrFun (congrFun hmul a) c
  let L : GL (Fin n) (Localization.AtPrime v.asIdeal) :=
    { val := B, inv := C, val_inv := hBC, inv_val := hCB }
  refine ⟨L, Units.ext (show (GeneralLinearGroup.map _ L).val = M.val from hB),
    Units.ext (show (GeneralLinearGroup.map _ L).val = M'.val from
      Matrix.ext fun a c ↦ Subtype.val_injective ?_)⟩
  have hcomp :=
    RingHom.congr_fun (v.algebraMap_comp_localizationToCompletionIntegers (K := K)) (B a c)
  have h1 := congrFun (congrFun
    (congrArg (fun u : GL (Fin n) (v.adicCompletion K) ↦ u.val) hM) a) c
  have h2 := congrFun (congrFun hB a) c
  simp only [RingHom.comp_apply] at hcomp; simp only [Matrix.map_apply] at h2
  exact hcomp.trans (by rw [h2]; exact h1)

/-- `blockLetterRep` of a diagonal family of depth powers is `diagonal (fun β ↦ p ^ depth r β)`. -/
private theorem blockLetterRep_diagonal_depth {W R : Type*} [CommRing W] [IsLocalRing W]
    [CommRing R] {N k : ℕ} (T : FrobeniusCycle W R N) (n r : ℕ) :
    letI := T.neZero
    blockLetterRep n (fun s : ZMod N ↦
        diagonal fun i : Fin k ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0)) =
      diagonal fun β : Exponent N k n ↦ (T.p : R) ^ T.depth r β.val := by
  have := T.neZero
  classical
  ext α β
  rw [blockLetterRep_apply]
  have hbd : blockDiagonal (fun s : ZMod N ↦
      diagonal fun i : Fin k ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0)) =
      diagonal fun x : Fin k × ZMod N ↦ (T.p : R) ^ (if T.IsDeep r x then 1 else 0) := by
    ext ⟨i, s⟩ ⟨j, t⟩
    by_cases hst : s = t
    · subst hst; simp [blockDiagonal_apply, diagonal_apply]
    · simp [blockDiagonal_apply, hst]
  rw [hbd, polynomialAction_diagonal, rescale_monomial, coeff_monomial, diagonal_apply]
  by_cases h : β = α
  · subst h
    simp only [↓reduceIte, mul_one, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rw [T.depth_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by split_ifs <;> rfl),
      ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun x _ ↦ by split_ifs <;> simp
  · have hne : α.val ≠ β.val := fun hv ↦ h (Subtype.ext hv.symm)
    rw [ite_eq_right (fun hc ↦ (hne hc).elim), ite_eq_right (fun hc ↦ (h hc.symm).elim)]

private theorem sum_mapDomain_prod_apply {N k : ℕ} [NeZero N]
    (m : ZMod N → (Fin k →₀ ℕ)) (i : Fin k) (s : ZMod N) :
    (∑ t : ZMod N, Finsupp.mapDomain (fun j : Fin k ↦ (j, t)) (m t)) (i, s) = m s i := by
  classical
  rw [← FunLike.evalAddMonoidHom_apply (Fin k × ZMod N →₀ ℕ), map_sum, Finset.sum_eq_single s]
  · exact Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ (Prod.mk.inj h).1) _ _
  · intro t _ hts
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ ↦ hts (Prod.mk.inj h).2
  · intro h; exact absurd (Finset.mem_univ s) h

private theorem prod_monomial_mapDomain {S : Type*} [CommRing S] {N k : ℕ} [NeZero N]
    (m : ZMod N → (Fin k →₀ ℕ)) (c : ZMod N → S) :
    (∏ s : ZMod N, monomial (Finsupp.mapDomain (fun i : Fin k ↦ (i, s)) (m s)) (c s)) =
      monomial (∑ s : ZMod N, Finsupp.mapDomain (fun i : Fin k ↦ (i, s)) (m s))
        (∏ s : ZMod N, c s) := by
  classical
  induction (Finset.univ : Finset (ZMod N)) using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert s t hst ih =>
    rw [Finset.prod_insert hst, Finset.sum_insert hst, Finset.prod_insert hst, ih,
      monomial_mul_monomial]

private theorem polynomialAction_blockDiagonal_rename {S : Type*} [CommRing S] {N k : ℕ}
    [NeZero N] (M : ZMod N → Matrix (Fin k) (Fin k) S) (s : ZMod N) (g : MvPolynomial (Fin k) S) :
    polynomialAction (blockDiagonal M) (MvPolynomial.rename (fun i : Fin k ↦ (i, s)) g) =
      MvPolynomial.rename (fun i : Fin k ↦ (i, s)) (polynomialAction (M s) g) := by
  have h : (polynomialAction (blockDiagonal M)).comp
        (MvPolynomial.rename (fun i : Fin k ↦ (i, s))) =
      (MvPolynomial.rename (fun i : Fin k ↦ (i, s))).comp (polynomialAction (M s)) :=
    MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, polynomialAction_blockDiagonal_X,
        polynomialAction_X, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, rename_C, rename_X]
  exact AlgHom.congr_fun h g

/-- `blockLetterRep n M` factors as the product over letters `s : ZMod N` of the one-letter
`polynomialAction` coefficients. -/
private theorem blockLetterRep_eq_prod_coeff {S : Type*} [CommRing S] {N k : ℕ} [NeZero N]
    (n : ℕ) (M : ZMod N → Matrix (Fin k) (Fin k) S) (α β : Exponent N k n) :
    blockLetterRep n M α β =
      ∏ s : ZMod N, (polynomialAction (M s)
        (monomial (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ β.val (i, s)) 1)).coeff
        (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ α.val (i, s)) := by
  classical
  rw [blockLetterRep_apply]
  have hmono : (monomial β.val (1 : S)) =
      ∏ s : ZMod N, MvPolynomial.rename (fun i : Fin k ↦ (i, s))
        (monomial (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ β.val (i, s)) 1) := by
    simp only [rename_monomial, prod_monomial_mapDomain, Finset.prod_const_one]
    exact congrArg (fun d ↦ monomial d (1 : S))
      (Finsupp.ext fun ⟨i, s⟩ ↦ by rw [sum_mapDomain_prod_apply]; simp)
  rw [hmono, map_prod]
  simp_rw [polynomialAction_blockDiagonal_rename]
  set f : ZMod N → MvPolynomial (Fin k) S := fun s ↦
    polynomialAction (M s)
      (monomial (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ β.val (i, s)) 1)
  have hexp : (∏ s : ZMod N, MvPolynomial.rename (fun i : Fin k ↦ (i, s)) (f s)) =
      ∑ m ∈ Fintype.piFinset (fun s ↦ (f s).support),
        monomial (∑ s : ZMod N, Finsupp.mapDomain (fun i : Fin k ↦ (i, s)) (m s))
          (∏ s : ZMod N, (f s).coeff (m s)) := by
    conv_lhs => arg 2; ext s; rw [(f s).as_sum, map_sum]
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [rename_monomial, prod_monomial_mapDomain]
  rw [hexp, coeff_sum]
  let m₀ : ZMod N → (Fin k →₀ ℕ) :=
    fun s ↦ Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ α.val (i, s)
  have hm₀_sum : (∑ s : ZMod N, Finsupp.mapDomain (fun i : Fin k ↦ (i, s)) (m₀ s)) = α.val :=
    Finsupp.ext fun ⟨i, s⟩ ↦ by rw [sum_mapDomain_prod_apply]; simp [m₀]
  have hsum_inj {m : ZMod N → (Fin k →₀ ℕ)}
      (heq : ∑ s : ZMod N, Finsupp.mapDomain (fun i : Fin k ↦ (i, s)) (m s) = α.val) : m = m₀ :=
    funext fun s ↦ Finsupp.ext fun i ↦ by
      have h := congrArg (fun d : Fin k × ZMod N →₀ ℕ ↦ d (i, s)) heq
      rw [sum_mapDomain_prod_apply] at h; simpa [m₀] using h
  by_cases hmem : m₀ ∈ Fintype.piFinset (fun s ↦ (f s).support)
  · rw [Finset.sum_eq_single m₀
      (fun m _ hm ↦ by rw [coeff_monomial, ite_eq_right fun heq ↦ (hm (hsum_inj heq.symm)).elim])
      (fun h ↦ absurd hmem h), coeff_monomial, ite_eq_left hm₀_sum.symm]
  · rw [Finset.sum_eq_zero fun m hm ↦ by
      rw [coeff_monomial, ite_eq_right fun (heq : α.val = _) ↦
        (hmem (hsum_inj heq.symm ▸ hm)).elim]]
    obtain ⟨s, hs⟩ : ∃ s, m₀ s ∉ (f s).support := by simpa [Fintype.mem_piFinset] using hmem
    exact (Finset.prod_eq_zero (Finset.mem_univ s) (notMem_support_iff.mp hs)).symm

end LocalHelpers

section SourceHeckeOperator

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} {D : AdmissibleData P vacuumBound x}
  {F : Type*} [NormedField F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
  {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

local notation "n₀" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n₀)

private theorem sourceForms_eq_weightSpace :
    D.sourceForms =
      Representation.weightSpace ((coind (X₀).finiteRationalEmbedding
        ((X₀).coefficientRep D.sourceWeightRep)).comp D.sourceLevel.subtype) 1 :=
  (X₀).algebraicModularFormsOfLevel_one_of_isOpen D.sourceWeightRep
    D.isUnitaryLevel_sourceLevel.isOpen

/-- The scaled Hecke operator `Y_l = p ^ A_l • T_{l, 𝔯(p)}` at a marked prime `l ∈ Λ`, acting on
`D.sourceForms`. -/
def IsMarked.sourceScaledHeckeOperator (h : D.IsMarked p ι Λ) (l : Λ) :
    Module.End ℂ D.sourceForms :=
  (LinearEquiv.ofEq D.sourceForms _ sourceForms_eq_weightSpace).symm.conj <|
    h.scaledHeckeOperator
      (coind (X₀).finiteRationalEmbedding ((X₀).coefficientRep D.sourceWeightRep))
      (fun _ hu ↦ h.sphericalSubgroup_le_sourceLevel hu)
      (fun _ _ ↦ D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
        (integralAdelicUnitaryGroup_le_integralOn _))
      (D.heckeScalingExponent p ι) l

/-- On a source form `φ`, `Y_l φ` is `p ^ A_l • T_{l, 𝔯(p)} φ`. -/
@[simp]
theorem IsMarked.coe_sourceScaledHeckeOperator_apply (h : D.IsMarked p ι Λ) (l : Λ)
    (φ : D.sourceForms) :
    (h.sourceScaledHeckeOperator l φ : coindV (X₀).finiteRationalEmbedding
        ((X₀).coefficientRep D.sourceWeightRep)) =
      (p : ℂ) ^ D.heckeScalingExponent p ι l •
        (coind (X₀).finiteRationalEmbedding
          ((X₀).coefficientRep D.sourceWeightRep)).splitHeckeOperator
          l.val (h.conjPlace_ne l.property) (D.ceilLogLifts p) φ := by
  dsimp only [sourceScaledHeckeOperator, LinearEquiv.conj_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
  exact h.coe_scaledHeckeOperator_apply _ _ _ l
    (LinearEquiv.ofEq D.sourceForms _ sourceForms_eq_weightSpace φ)

/-- The scaled Hecke operators at members of a marked set commute on `D.sourceForms`. -/
theorem IsMarked.commute_sourceScaledHeckeOperator (h : D.IsMarked p ι Λ) (l u : Λ) :
    Commute (h.sourceScaledHeckeOperator l) (h.sourceScaledHeckeOperator u) := by
  have hc := h.commute_scaledHeckeOperator
    (ρ := coind (X₀).finiteRationalEmbedding ((X₀).coefficientRep D.sourceWeightRep))
    (fun _ hu ↦ h.sphericalSubgroup_le_sourceLevel hu)
    (fun _ _ ↦ D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
      (integralAdelicUnitaryGroup_le_integralOn _))
    (D.heckeScalingExponent p ι) l u
  exact hc.map (LinearEquiv.ofEq D.sourceForms _ sourceForms_eq_weightSpace).symm.conjRingEquiv

end SourceHeckeOperator

section EdgeHecke

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} {D : AdmissibleData P vacuumBound x}
  {F : Type*} [NormedField F] [IsUltrametricDist F] {p : ℕ} [Fact p.Prime]
  [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
  {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}

local notation "E" => P.hostField (22 * D.e)
local notation "n₀" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n₀)
local notation "𝒪" => RingHom.integralScalarSubring ι
local notation "Q₀" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints X₀ : Set (finiteAdelicUnitaryGroup E (Fin n₀)))
  D.sourceLevel

omit [NormedAlgebra ℚ_[p] F] in
private theorem letterMatrix_eq_transpose_map_of_not_isEven {l : HeightOneSpectrum (𝓞 E)} {N r : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    {s : ZMod N} (hs : T.isEven s = false) (τ : InfinitePlace E)
    (hι : ∀ y : Localization.AtPrime l.asIdeal,
      (T.ι s y : ℂ) = ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)
        (algebraMap (Localization.AtPrime l.asIdeal) E y))
    (γ : unitaryGroupOf (X₀).gram) (hW gW : GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hhW : GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) hW =
      γ.val⁻¹ * (GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E)
        gW * minusculeDiag (Units.mk0 (p : E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r)) :
    ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
        (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)))ᵀ =
      (T.letterMatrix s hW *
        diagonal (fun i : Fin n₀ ↦ (T.p : 𝒪) ^ (if T.IsDeep r (i, s) then 1 else 0)) *
        T.letterMatrix s gW⁻¹).map (𝒪).subtype := by
  let W := Localization.AtPrime l.asIdeal
  let dE : GL (Fin n₀) E := minusculeDiag
    (Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r
  let dW : Fin n₀ → W := fun i ↦ (T.p : W) ^ (if T.IsDeep r (i, s) then 1 else 0)
  rw [show (diagonal fun i : Fin n₀ ↦ (T.p : 𝒪) ^ (if T.IsDeep r (i, s) then 1 else 0)) =
      diagonal (fun i ↦ T.ι s (dW i)) from by simp only [dW, map_pow, map_natCast],
    T.letterMatrix_mul_diagonal_mul_letterMatrix_of_not_isEven hs]
  have hdiagE : (diagonal dW).map (algebraMap W E) = (dE : Matrix (Fin n₀) (Fin n₀) E) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, diagonal_apply_eq, dE, minusculeDiag_def, dW, hTp,
        T.isDeep_iff, hs, Bool.false_eq_true, false_and, true_and, false_or, map_pow, map_natCast]
      by_cases hir : (i : ℕ) < r <;> simp [hir]
    · simp [dE, minusculeDiag_def, hij]
  have hγE : (γ.val : Matrix (Fin n₀) (Fin n₀) E) =
      ((gW : Matrix (Fin n₀) (Fin n₀) W) * diagonal dW *
        ((hW⁻¹ : GL (Fin n₀) W) : Matrix (Fin n₀) (Fin n₀) W)).map (algebraMap W E) := by
    have h1 : γ.val = GeneralLinearGroup.map (algebraMap W E) gW * dE *
        GeneralLinearGroup.map (algebraMap W E) hW⁻¹ := by
      have h' : γ.val * GeneralLinearGroup.map (algebraMap W E) hW =
          GeneralLinearGroup.map (algebraMap W E) gW * dE := by
        rw [hhW, mul_inv_cancel_left]
      rw [map_inv, ← h', mul_inv_cancel_right]
    rw [h1, Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, hdiagE]
    simp only [GeneralLinearGroup.val_map_apply]
  ext a c
  simp only [transpose_apply, Matrix.map_apply, Subring.coe_subtype, hι, inv_inv, hγE]
  rfl

omit [NormedAlgebra ℚ_[p] F] in
private theorem map_diagonal_depth_of_isEven {l : HeightOneSpectrum (𝓞 E)} {N r : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    {s : ZMod N} (hs : T.isEven s = true) :
    (diagonal fun i : Fin n₀ ↦
        (T.p : Localization.AtPrime l.asIdeal) ^ (if T.IsDeep r (i, s) then 1 else 0)).map
      (algebraMap (Localization.AtPrime l.asIdeal) E) =
      (p : E) • (((minusculeDiag (Units.mk0 (p : E)
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r)⁻¹ : GL (Fin n₀) E) :
        Matrix (Fin n₀) (Fin n₀) E) := by
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [minusculeDiag_inv]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq,
      minusculeDiag_def, hTp, T.isDeep_iff, hs, true_and,
      Bool.true_eq_false, false_and, or_false, map_pow, map_natCast]
    by_cases hir : (i : ℕ) < r
    · simp [hir, not_le.mpr hir, hp0]
    · simp [hir, not_lt.mp hir]
  · simp [diagonal_apply_ne _ hij, minusculeDiag_def]

omit [NormedAlgebra ℚ_[p] F] in
private theorem letterMatrix_eq_smul_transpose_map_of_isEven {l : HeightOneSpectrum (𝓞 E)} {N r : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    {s : ZMod N} (hs : T.isEven s = true) (τ : InfinitePlace E)
    (hι : ∀ y : Localization.AtPrime l.asIdeal,
      (T.ι s y : ℂ) = (P.hostCMType (22 * D.e)).embedding τ
        (algebraMap (Localization.AtPrime l.asIdeal) E y))
    (γ : unitaryGroupOf (X₀).gram) (hW gW : GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hhW : GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) hW =
      γ.val⁻¹ * (GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E)
        gW * minusculeDiag (Units.mk0 (p : E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r)) :
    (p : ℂ) • ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
        (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)))ᵀ =
      (T.letterMatrix s hW *
        diagonal (fun i : Fin n₀ ↦ (T.p : 𝒪) ^ (if T.IsDeep r (i, s) then 1 else 0)) *
        T.letterMatrix s gW⁻¹).map (𝒪).subtype := by
  let W := Localization.AtPrime l.asIdeal
  let Φ := P.hostCMType (22 * D.e)
  let dE : GL (Fin n₀) E := minusculeDiag
    (Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r
  let dW : Fin n₀ → W := fun i ↦ (T.p : W) ^ (if T.IsDeep r (i, s) then 1 else 0)
  rw [show (diagonal fun i : Fin n₀ ↦ (T.p : 𝒪) ^ (if T.IsDeep r (i, s) then 1 else 0)) =
      diagonal (fun i ↦ T.ι s (dW i)) from by simp only [dW, map_pow, map_natCast],
    T.letterMatrix_mul_diagonal_mul_letterMatrix_of_isEven hs]
  have hunitary : ((γ.val⁻¹ : GL (Fin n₀) E) : Matrix (Fin n₀) (Fin n₀) E) =
      (γ.val : Matrix (Fin n₀) (Fin n₀) E)ᴴ := by
    have hmem : (γ.val : Matrix (Fin n₀) (Fin n₀) E)ᴴ *
        (γ.val : Matrix (Fin n₀) (Fin n₀) E) = 1 := by
      simpa [FramedHermitianSpace.gram_standard, star_eq_conjTranspose] using
        mem_unitaryGroupOf_iff.mp γ.property
    have h := congrArg (fun M ↦ M * ((γ.val⁻¹ : GL (Fin n₀) E) : Matrix _ _ _)) hmem
    simpa [Matrix.mul_assoc] using h.symm
  have hγinv : (p : E) • ((γ.val⁻¹ : GL (Fin n₀) E) : Matrix (Fin n₀) (Fin n₀) E) =
      ((hW : Matrix (Fin n₀) (Fin n₀) W) * diagonal dW *
        ((gW⁻¹ : GL (Fin n₀) W) : Matrix (Fin n₀) (Fin n₀) W)).map (algebraMap W E) := by
    have h1 : γ.val⁻¹ = GeneralLinearGroup.map (algebraMap W E) hW * dE⁻¹ *
        GeneralLinearGroup.map (algebraMap W E) gW⁻¹ := by
      have h' : GeneralLinearGroup.map (algebraMap W E) hW *
          (dE⁻¹ * (GeneralLinearGroup.map (algebraMap W E) gW)⁻¹) = γ.val⁻¹ := by
        dsimp only [W, dE]; rw [hhW]; group
      simpa [dE, mul_assoc, map_inv] using h'.symm
    dsimp only [dW, W]
    rw [Matrix.map_mul, Matrix.map_mul, map_diagonal_depth_of_isEven T hTp hs, Matrix.mul_smul,
      Matrix.smul_mul, h1, Units.val_mul, Units.val_mul]
    simp only [GeneralLinearGroup.val_map_apply]
    rfl
  ext a c
  have hstar : ComplexEmbedding.conjugate (Φ.embedding τ)
      ((γ.val : Matrix (Fin n₀) (Fin n₀) E) c a) =
      Φ.embedding τ (((γ.val⁻¹ : GL (Fin n₀) E) : Matrix _ _ _) a c) := by
    rw [hunitary, conjTranspose_apply, ComplexEmbedding.conjugate_coe_eq,
      NumberField.IsCMField.complexEmbedding_star]; rfl
  simp only [Matrix.smul_apply, smul_eq_mul, transpose_apply, Matrix.map_apply,
    Subring.coe_subtype, hι]
  rw [hstar]
  have hp_eq := congrFun (congrFun hγinv a) c
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hp_eq
  rw [← map_natCast (Φ.embedding τ) p, ← map_mul, hp_eq]

omit [NormedAlgebra ℚ_[p] F] in
/-- Single-letter matrix identity for a unitary rational point `γ` factored at `l` as
`γ⁻¹ = h * diag(p 1_r, 1)⁻¹ * g⁻¹` over `W = Localization.AtPrime l.asIdeal`. -/
private theorem letterMatrix_eq_smul_transpose_map {l : HeightOneSpectrum (𝓞 E)} {N r : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    (s : ZMod N) (τ : InfinitePlace E)
    (hι : ∀ y : Localization.AtPrime l.asIdeal,
      (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding τ
        else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ))
          (algebraMap (Localization.AtPrime l.asIdeal) E y))
    (γ : unitaryGroupOf (X₀).gram) (hW gW : GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hhW : GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) hW =
      γ.val⁻¹ * (GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E)
        gW * minusculeDiag (Units.mk0 (p : E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r)) :
    ((if T.isEven s then (p : ℂ) else 1) •
        ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
          (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)))ᵀ) =
      (T.letterMatrix s hW *
        diagonal (fun i : Fin n₀ ↦ (T.p : 𝒪) ^ (if T.IsDeep r (i, s) then 1 else 0)) *
        T.letterMatrix s gW⁻¹).map (𝒪).subtype := by
  cases hs : T.isEven s
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    exact letterMatrix_eq_transpose_map_of_not_isEven T hTp hs τ
      (fun y ↦ by simpa only [hs, Bool.false_eq_true, ↓reduceIte] using hι y) γ hW gW hhW
  · simp only [↓reduceIte]
    exact letterMatrix_eq_smul_transpose_map_of_isEven T hTp hs τ
      (fun y ↦ by simpa only [hs, ↓reduceIte] using hι y) γ hW gW hhW

omit [IsUltrametricDist F] [NormedAlgebra ℚ_[p] F] in
private theorem schurRep_eq_one_of_not_mem_aPlaces {τ : InfinitePlace E}
    [DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    (hτ : P.hostPlaceEquiv (22 * D.e) τ ∉ D.aPlaces) (g : GL (Fin n₀) ℂ) :
    (schurRep (D.sourceWeightDiagram τ) 0 g).val = 1 := by
  have hdiag : D.sourceWeightDiagram τ = ⊥ := by
    rw [D.sourceWeightDiagram_def, ite_eq_right (by rwa [← D.mem_aPlaces]),
      YoungDiagram.rect_zero_right]
  have hcol : (D.sourceWeightDiagram τ).colLen 0 ≤ 1 := by rw [hdiag]; simp
  have hw0 (A : BoundedSSYT n₀ (D.sourceWeightDiagram τ)) : A.weight = 0 := by
    ext i
    have hsum := BoundedSSYT.sum_weight A
    rw [show (D.sourceWeightDiagram τ).card = 0 by rw [hdiag]; rfl,
      Finset.sum_eq_zero_iff] at hsum
    exact hsum i (Finset.mem_univ i)
  ext A B
  have hAB : A = B := BoundedSSYT.weight_injective_of_colLen_le_one hcol
    ((hw0 A).trans (hw0 B).symm)
  subst hAB
  simp only [coe_schurRep_apply, zpow_zero, Units.val_one, one_smul,
    schurMatrix_apply_eq_coeff_polynomialAction_of_colLen_le_one hcol, hw0 A,
    monomial_zero', map_one, coeff_one, ↓reduceIte, Matrix.one_apply_eq]

private theorem exists_offPlace_schur_single {l : HeightOneSpectrum (𝓞 E)}
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {Q : InfinitePlace E → Prop}
    (hQ : ∀ τ : InfinitePlace E, Q τ ↔ P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces ∧
      (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l.conjPlace))
    (γ : unitaryGroupOf (X₀).gram)
    (hγ_int : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal → v ≠ l → v ≠ l.conjPlace →
      proj E (Fin n₀) v ((X₀).finiteRationalEmbedding γ) ∈
        integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n₀))
    (τ : {τ : InfinitePlace E // ¬Q τ}) :
    ∃ m : GL (Fin n₀) 𝒪,
      (schurRep (D.sourceWeightDiagram τ.val) 0
          (GeneralLinearGroup.map
            (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ.val))
            γ.val)).val =
        (schurRep (D.sourceWeightDiagram τ.val) 0 (GeneralLinearGroup.map (𝒪).subtype m)).val := by
  classical
  let Φ := P.hostCMType (22 * D.e)
  by_cases hτ : P.hostPlaceEquiv (22 * D.e) τ.val ∈ D.aPlaces
  · let v : HeightOneSpectrum (𝓞 E) :=
      (ι.comp (ComplexEmbedding.conjugate (Φ.embedding τ.val))).padicPrime p
    have hv_eq : v = (P.hostPadicPrime (22 * D.e) p ι
        (P.hostPlaceEquiv (22 * D.e) τ.val)).conjPlace := by
      simp only [v, Φ, Parameters.embedding_hostCMType, Parameters.hostPadicPrime_def]
      exact RingHom.padicPrime_comp_star p ι _
    have hnot : ¬ (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ.val) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ.val) = l.conjPlace) :=
      fun hor ↦ τ.property ((hQ τ.val).mpr ⟨hτ, hor⟩)
    rw [not_or] at hnot
    have hvl : v ≠ l ∧ v ≠ l.conjPlace :=
      ⟨fun h1 ↦ hnot.2 (by rw [← conjPlace_conjPlace (P.hostPadicPrime _ _ _ _), ← hv_eq, h1]),
       fun h2 ↦ hnot.1 (by rw [← conjPlace_conjPlace (P.hostPadicPrime _ _ _ _), ← hv_eq, h2,
         conjPlace_conjPlace])⟩
    have hpv : (p : 𝓞 E) ∈ v.asIdeal := by
      rw [RingHom.mem_padicPrime_iff]; simp only [map_natCast]
      exact TauCeti.norm_natCast_p_lt_one
    obtain ⟨Mv, hMv⟩ := MonoidHom.mem_range.mp (hγ_int v hpv hvl.1 hvl.2)
    obtain ⟨Lv, hLv_E, -⟩ := exists_gl_localization_of_map_eq v γ.val Mv
      (by simpa [FramedHermitianSpace.proj_finiteRationalEmbedding] using hMv.symm)
    let ψv : Localization.AtPrime v.asIdeal →+* 𝒪 :=
      RingHom.localizationToIntegralScalars (ComplexEmbedding.conjugate (Φ.embedding τ.val)) ι p
    refine ⟨GeneralLinearGroup.map ψv Lv, ?_⟩
    congr 2
    have hhom : (ComplexEmbedding.conjugate (Φ.embedding τ.val)).comp
          (algebraMap (Localization.AtPrime v.asIdeal) E) = (𝒪).subtype.comp ψv :=
      IsLocalization.ringHom_ext v.asIdeal.primeCompl (RingHom.ext fun z ↦ by
        simp only [RingHom.comp_apply, Subring.coe_subtype, ψv,
          ← IsScalarTower.algebraMap_apply (𝓞 E) (Localization.AtPrime v.asIdeal) E]
        exact (RingHom.coe_localizationToIntegralScalars_algebraMap
          (ComplexEmbedding.conjugate (Φ.embedding τ.val)) ι p z).symm)
    refine GeneralLinearGroup.ext fun a c ↦ ?_
    rw [← hLv_E]
    simpa only [GeneralLinearGroup.val_map_apply, Matrix.map_apply, RingHom.comp_apply] using
      RingHom.congr_fun hhom (Lv.val a c)
  · exact ⟨1, by simp [schurRep_eq_one_of_not_mem_aPlaces hτ]⟩

/-- Outside `Q`, a rational point `γ` integral at every prime above `p` other than `l` and
`l.conjPlace` acts by an invertible matrix over `𝒪`. -/
private theorem exists_offPlace_schur_gl {l : HeightOneSpectrum (𝓞 E)}
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {Q : InfinitePlace E → Prop} [DecidablePred Q]
    (hQ : ∀ τ : InfinitePlace E, Q τ ↔ P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces ∧
      (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l.conjPlace))
    (γ : unitaryGroupOf (X₀).gram)
    (hγ_int : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal → v ≠ l → v ≠ l.conjPlace →
      proj E (Fin n₀) v ((X₀).finiteRationalEmbedding γ) ∈
        integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n₀)) :
    ∃ m : GL (∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n₀ (D.sourceWeightDiagram τ.val)) 𝒪,
      (prodSchurRep (N := fun _ ↦ n₀)
          (fun τ : {τ : InfinitePlace E // ¬Q τ} ↦ D.sourceWeightDiagram τ.val) 0
          (fun τ ↦ GeneralLinearGroup.map
            (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ.val))
            γ.val)).val =
        m.val.map (𝒪).subtype := by
  classical
  choose m hm using exists_offPlace_schur_single hQ γ hγ_int
  refine ⟨prodSchurRep (N := fun _ ↦ n₀)
    (fun τ : {τ : InfinitePlace E // ¬Q τ} ↦ D.sourceWeightDiagram τ.val) 0 m, ?_⟩
  rw [← GeneralLinearGroup.val_map_apply, ← prodSchurRep_map]
  simp only [coe_prodSchurRep_eq_kroneckerPi]
  congr 1; funext τ; exact hm τ

/-- Splitting the source-weight tableaux into Frobenius exponents at `Q` (indexed by `t : ZMod N ≃
Subtype Q`) and tableaux outside `Q`. -/
private def sourceWeightEquiv {N : ℕ} [NeZero N] {Q : InfinitePlace E → Prop} [DecidablePred Q]
    (t : ZMod N ≃ Subtype Q)
    (ha : ∀ s : ZMod N, P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces) :
    (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) ≃
      Exponent N n₀ (x * D.b) ×
        (∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n₀ (D.sourceWeightDiagram τ.val)) := by
  have hQ_diag (s : ZMod N) : D.sourceWeightDiagram (t s).val = YoungDiagram.rect 1 (x * D.b) := by
    rw [D.sourceWeightDiagram_def, ite_eq_left (D.mem_aPlaces.mp (ha s))]
  have hcol_rect : (YoungDiagram.rect 1 (x * D.b)).colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_rect]; split_ifs <;> omega
  let eRow : BoundedSSYT n₀ (YoungDiagram.rect 1 (x * D.b)) ≃
      {m : Fin n₀ →₀ ℕ // ∑ i : Fin n₀, m i = x * D.b} :=
    (BoundedSSYT.rowMultisetEquiv hcol_rect).trans
      ((Equiv.cast (congrArg (Sym (Fin n₀)) (by simp [YoungDiagram.card_rect]))).trans
        ((Sym.equivNatSumOfFintype (Fin n₀) (x * D.b)).trans
          { toFun := fun ⟨f, hf⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm f, by simpa using hf⟩
            invFun := fun ⟨m, hm⟩ ↦ ⟨m, by simpa using hm⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Finsupp.ext fun _ ↦ rfl) }))
  let eExp : (∀ s : ZMod N, BoundedSSYT n₀ (D.sourceWeightDiagram (t s).val)) ≃
      Exponent N n₀ (x * D.b) :=
    { toFun := fun A ↦ ⟨Finsupp.equivFunOnFinite.symm fun p : Fin n₀ × ZMod N ↦
          (eRow (Equiv.cast (congrArg (BoundedSSYT n₀) (hQ_diag p.2)) (A p.2))).val p.1,
        fun s ↦ by
          simpa using (eRow (Equiv.cast (congrArg (BoundedSSYT n₀) (hQ_diag s)) (A s))).property⟩
      invFun := fun α s ↦ (Equiv.cast (congrArg (BoundedSSYT n₀) (hQ_diag s))).symm
        (eRow.symm ⟨Finsupp.equivFunOnFinite.symm fun i ↦ α.val (i, s),
          by simpa using α.property s⟩)
      left_inv := fun A ↦ funext fun s ↦ by
        apply (Equiv.cast (congrArg (BoundedSSYT n₀) (hQ_diag s))).injective
        apply eRow.injective; apply Subtype.ext; ext i; simp
      right_inv := fun α ↦ Exponent.ext fun ⟨i, s⟩ ↦ by simp }
  exact (Equiv.piEquivPiSubtypeProd Q _).trans
    (((Equiv.piCongrLeft' (fun τ : Subtype Q ↦ BoundedSSYT n₀ (D.sourceWeightDiagram τ.val))
        t.symm).trans eExp).prodCongr (Equiv.refl _))

private theorem sourceWeightEquiv_fst_apply {N : ℕ} [NeZero N] {Q : InfinitePlace E → Prop}
    [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (ha : ∀ s : ZMod N, P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces)
    (A : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) (s : ZMod N) :
    (Finsupp.equivFunOnFinite.symm fun i : Fin n₀ ↦
        (sourceWeightEquiv t ha A).1.val (i, s)) = (A (t s).val).weight := by
  have hcol_rect : (YoungDiagram.rect 1 (x * D.b)).colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_rect]; split_ifs <;> omega
  have hcast : ∀ {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂) (X : BoundedSSYT n₀ μ₁),
      (Equiv.cast (congrArg (BoundedSSYT n₀) h) X).weight = X.weight := by
    rintro _ _ rfl _; rfl
  ext i
  have hw := congrArg (fun w : Fin n₀ →₀ ℕ ↦ w i)
    ((BoundedSSYT.weight_eq_toFinsupp hcol_rect
      (Equiv.cast (congrArg (BoundedSSYT n₀)
        (by rw [D.sourceWeightDiagram_def, ite_eq_left (D.mem_aPlaces.mp (ha s))]))
        (A (t s).val))).symm.trans
      (hcast (by rw [D.sourceWeightDiagram_def, ite_eq_left (D.mem_aPlaces.mp (ha s))])
        (A (t s).val)))
  rw [← hw]
  have hcast_sym : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : Sym (Fin n₀) m₁),
      (Sym.equivNatSumOfFintype (Fin n₀) m₂ (Equiv.cast (congrArg (Sym (Fin n₀)) h) u)).val i =
        Multiset.count i (u : Multiset (Fin n₀)) := by
    rintro _ _ rfl _; rfl
  have hpi : (Equiv.piCongrLeft' (fun τ : Subtype Q ↦ BoundedSSYT n₀ (D.sourceWeightDiagram τ.val))
      t.symm) (fun τ : Subtype Q ↦ A τ.val) s = A (t s).val := by
    rw [Equiv.piCongrLeft'_apply]; simp
  change (Sym.equivNatSumOfFintype (Fin n₀) (x * D.b)
      (Equiv.cast (congrArg (Sym (Fin n₀)) (by simp [YoungDiagram.card_rect]))
        (BoundedSSYT.rowMultisetEquiv hcol_rect
          (Equiv.cast (congrArg (BoundedSSYT n₀)
            (by rw [D.sourceWeightDiagram_def, Equiv.symm_symm,
              ite_eq_left (D.mem_aPlaces.mp (ha s))]))
            ((Equiv.piCongrLeft' (fun τ : Subtype Q ↦ BoundedSSYT n₀ (D.sourceWeightDiagram τ.val))
              t.symm) (fun τ : Subtype Q ↦ A τ.val) s))))).val i = _
  rw [hpi, hcast_sym (by simp [YoungDiagram.card_rect]), BoundedSSYT.rowMultisetEquiv_apply_coe,
    Multiset.toFinsupp_apply]

omit [IsUltrametricDist F] in
private theorem irreducible_natCast_adicCompletionIntegers (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) :
    Irreducible (p : l.adicCompletionIntegers E) := by
  have : l.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    obtain ⟨τ, -, rfl⟩ := h.exists_mem_aPlaces l hl
    rw [Parameters.hostPadicPrime_def]; infer_instance
  have hval : Valued.v ((p : l.adicCompletionIntegers E) : l.adicCompletion E) =
      WithZero.exp (-1) :=
    P.valued_natCast_hostField_eq_exp_neg_one_of_legendreSym_eq_neg_one
      h.isExceptional.legendreSym_eq_neg_one l
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  refine le_antisymm (fun y hy ↦ Ideal.mem_span_singleton.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (by
      rw [mem_maximalIdeal, mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one,
        hval]
      exact ne_of_lt (WithZero.exp_lt_exp.mpr (by norm_num : (-1 : ℤ) < 0))))
  have hvy : Valued.v (y : l.adicCompletion E) < 1 :=
    lt_of_le_of_ne y.property fun h1 ↦
      (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hy))
        (adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr h1)
  have hle : Valued.v (y : l.adicCompletion E) ≤
      Valued.v ((p : l.adicCompletionIntegers E) : l.adicCompletion E) := by
    rw [hval]
    cases hv : Valued.v (y : l.adicCompletion E) with
    | zero => simp
    | coe a =>
      rw [hv] at hvy
      have ha : Multiplicative.toAdd a < 0 :=
        Multiplicative.toAdd_lt.mpr (WithZero.coe_lt_coe.mp hvy)
      exact WithZero.coe_le_coe.mpr (Multiplicative.toAdd_le.mp (by rw [toAdd_ofAdd]; omega))
  exact (adicCompletionIntegers.integers E l).dvd_iff_le.mpr hle

omit [NormedAlgebra ℚ_[p] F] in
private theorem prod_Q_schurMatrix_eq_letterRep {l : HeightOneSpectrum (𝓞 E)} {N r : ℕ}
    [NeZero N] (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    {Q : InfinitePlace E → Prop} [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (ha : ∀ s : ZMod N, P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime l.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding (t s).val
        else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val))
          (algebraMap (Localization.AtPrime l.asIdeal) E y))
    (γ : unitaryGroupOf (X₀).gram) (hW gW : GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hhW : GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) hW =
      γ.val⁻¹ * (GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E)
        gW * minusculeDiag (Units.mk0 (p : E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r))
    (A B : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) :
    (∏ s : ZMod N,
      (if T.isEven s = true then (p : ℂ) else 1) ^ (x * D.b) *
        schurMatrix (D.sourceWeightDiagram (t s).val)
          ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
            (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val)))
          (A (t s).val) (B (t s).val)) =
      (((T.letterRep (x * D.b) hW *
          diagonal (fun β : Exponent N n₀ (x * D.b) ↦ (T.p : 𝒪) ^ T.depth r β.val) *
          T.letterRep (x * D.b) gW⁻¹)ᵀ
        (sourceWeightEquiv t ha A).1 (sourceWeightEquiv t ha B).1 : 𝒪) : ℂ) := by
  classical
  let Φ := P.hostCMType (22 * D.e)
  let J := sourceWeightEquiv t ha
  change (∏ s : ZMod N,
      (if T.isEven s = true then (p : ℂ) else 1) ^ (x * D.b) *
        schurMatrix (D.sourceWeightDiagram (t s).val)
          ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
            (ComplexEmbedding.conjugate (Φ.embedding (t s).val))) (A (t s).val) (B (t s).val)) = _
  have hfactor (s : ZMod N) :
      (if T.isEven s = true then (p : ℂ) else 1) ^ (x * D.b) *
        schurMatrix (D.sourceWeightDiagram (t s).val)
          ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
            (ComplexEmbedding.conjugate (Φ.embedding (t s).val))) (A (t s).val) (B (t s).val) =
      (polynomialAction ((if T.isEven s then (p : ℂ) else 1) •
          ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
            (ComplexEmbedding.conjugate (Φ.embedding (t s).val)))ᵀ)
        (monomial (Finsupp.equivFunOnFinite.symm fun i : Fin n₀ ↦ (J A).1.val (i, s)) 1)).coeff
        (Finsupp.equivFunOnFinite.symm fun i : Fin n₀ ↦ (J B).1.val (i, s)) := by
    have hdiag : D.sourceWeightDiagram (t s).val = YoungDiagram.rect 1 (x * D.b) := by
      rw [D.sourceWeightDiagram_def, ite_eq_left (D.mem_aPlaces.mp (ha s))]
    have hcol : (D.sourceWeightDiagram (t s).val).colLen 0 ≤ 1 := by
      rw [hdiag, YoungDiagram.colLen_rect]; split_ifs <;> omega
    have hcard : (D.sourceWeightDiagram (t s).val).card = x * D.b := by
      rw [hdiag]; simp [YoungDiagram.card_rect]
    have hsmul := congrFun (congrFun (schurMatrix_smul (D.sourceWeightDiagram (t s).val)
      (if T.isEven s = true then (p : ℂ) else 1)
      ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
        (ComplexEmbedding.conjugate (Φ.embedding (t s).val)))) (A (t s).val)) (B (t s).val)
    rw [Matrix.smul_apply, smul_eq_mul, hcard] at hsmul
    rw [← hsmul, schurMatrix_apply_eq_coeff_polynomialAction_of_colLen_le_one hcol,
      Matrix.transpose_smul, sourceWeightEquiv_fst_apply t ha A s,
      sourceWeightEquiv_fst_apply t ha B s]
  simp_rw [hfactor]
  rw [← blockLetterRep_eq_prod_coeff,
    show (fun s : ZMod N ↦ (if T.isEven s then (p : ℂ) else 1) •
      ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
        (ComplexEmbedding.conjugate (Φ.embedding (t s).val)))ᵀ) =
      fun s : ZMod N ↦ (T.letterMatrix s hW *
        diagonal (fun i : Fin n₀ ↦ (T.p : 𝒪) ^ (if T.IsDeep r (i, s) then 1 else 0)) *
        T.letterMatrix s gW⁻¹).map (𝒪).subtype from funext fun s ↦
        letterMatrix_eq_smul_transpose_map T hTp s (t s).val (hι s) γ hW gW hhW,
    ← blockLetterRep_map (𝒪).subtype, blockLetterRep_mul, blockLetterRep_mul,
    blockLetterRep_letterMatrix, blockLetterRep_letterMatrix, blockLetterRep_diagonal_depth]
  rfl

omit [NormedAlgebra ℚ_[p] F] in
private theorem edgeHeckeBlock_eq_prod_schurMatrix {l : HeightOneSpectrum (𝓞 E)} {N r : ℕ}
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    [NeZero N] (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    {Q : InfinitePlace E → Prop} [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (ha : ∀ s : ZMod N, P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime l.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding (t s).val
        else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val))
          (algebraMap (Localization.AtPrime l.asIdeal) E y))
    {A_exp : ℕ}
    (h_exp : A_exp = x * D.b * (Finset.univ.filter fun s : ZMod N ↦ T.isEven s = true).card)
    (γ : unitaryGroupOf (X₀).gram) (hW gW : GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hhW : GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) hW =
      γ.val⁻¹ * (GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E)
        gW * minusculeDiag (Units.mk0 (p : E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r))
    (μ : GL (∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n₀ (D.sourceWeightDiagram τ.val)) 𝒪)
    (hμ : (prodSchurRep (N := fun _ ↦ n₀)
        (fun τ : {τ : InfinitePlace E // ¬Q τ} ↦ D.sourceWeightDiagram τ.val) 0
        (fun τ ↦ GeneralLinearGroup.map
          (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ.val))
          γ.val)).val = μ.val.map (𝒪).subtype)
    (A B : ∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) :
    (p : ℂ) ^ A_exp *
      ((prodSchurRep (N := fun _ ↦ n₀) D.sourceWeightDiagram 0
        (fun τ ↦ GeneralLinearGroup.map
          (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ)) γ.val)).val A B) =
      ((((T.letterRep (x * D.b) hW *
          diagonal (fun β : Exponent N n₀ (x * D.b) ↦ (T.p : 𝒪) ^ T.depth r β.val) *
          T.letterRep (x * D.b) gW⁻¹)ᵀ ⊗ₖ μ.val)
        (sourceWeightEquiv t ha A) (sourceWeightEquiv t ha B) : 𝒪) : ℂ) := by
  classical
  let Φ := P.hostCMType (22 * D.e)
  let J := sourceWeightEquiv t ha
  rw [coe_prodSchurRep_apply]
  simp only [Pi.zero_apply, zpow_zero, Units.val_one, Finset.prod_const_one, one_smul,
    prodSchurMatrix_apply, GeneralLinearGroup.val_map_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype Q, ← t.prod_comp, h_exp, pow_mul',
    ← Finset.prod_const, Finset.prod_filter, ← Finset.prod_pow, ← mul_assoc,
    ← Finset.prod_mul_distrib, prod_Q_schurMatrix_eq_letterRep T hTp t ha hι γ hW gW hhW A B]
  have hnotQ_prod : (∏ τ : {τ : InfinitePlace E // ¬Q τ},
      schurMatrix (D.sourceWeightDiagram τ.val)
        ((γ.val : Matrix (Fin n₀) (Fin n₀) E).map
          (ComplexEmbedding.conjugate (Φ.embedding τ.val))) (A τ.val) (B τ.val)) =
      ((μ.val (J A).2 (J B).2 : 𝒪) : ℂ) := by
    have hJA2 (τ : {τ : InfinitePlace E // ¬Q τ}) : (J A).2 τ = A τ.val := rfl
    have hJB2 (τ : {τ : InfinitePlace E // ¬Q τ}) : (J B).2 τ = B τ.val := rfl
    have := congrFun (congrFun hμ (J A).2) (J B).2
    rw [coe_prodSchurRep_apply] at this
    simpa only [Pi.zero_apply, zpow_zero, Units.val_one, Finset.prod_const_one, one_smul,
      prodSchurMatrix_apply, GeneralLinearGroup.val_map_apply, Matrix.map_apply,
      Subring.coe_subtype, hJA2, hJB2] using this
  rw [hnotQ_prod, Matrix.kroneckerMap_apply, Subring.coe_mul]

omit [IsUltrametricDist F] [NormedAlgebra ℚ_[p] F] in
private theorem exists_edgeLift_localization {l : HeightOneSpectrum (𝓞 E)} (hl_ne : l.conjPlace ≠ l)
    {r : ℕ} (c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀))
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcl : ∀ q, c q ∈ integralOn E (Fin n₀) {l})
    (hJw : D.sourceLevel ≤ integralOn E (Fin n₀) {l}) (q : Q₀)
    (tHat : ParahoricCosets (l.adicCompletionIntegers E) n₀ r → GL (Fin n₀) (l.adicCompletion E))
    (b' : ParahoricCosets (l.adicCompletionIntegers E) n₀ r)
    (gW : GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (htHat : tHat b' = (proj E (Fin n₀) l (c q))⁻¹ *
      (GeneralLinearGroup.map (algebraMap _ _)
        (GeneralLinearGroup.map (l.localizationToCompletionIntegers (K := E)) gW) *
        minusculeDiag (Units.mk0 (p : l.adicCompletion E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r)) :
    ∃ L : GL (Fin n₀) (Localization.AtPrime l.asIdeal),
      GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) L =
        ((X₀).splitEdgeRationalPart D.sourceLevel c hc hl_ne q tHat b').val⁻¹ *
          (GeneralLinearGroup.map (algebraMap (Localization.AtPrime l.asIdeal) E) gW *
            minusculeDiag (Units.mk0 (p : E)
              (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ r) ∧
      GeneralLinearGroup.map (l.localizationToCompletionIntegers (K := E)) L =
        (X₀).splitEdgeOriginChange D.sourceLevel c hc hl_ne q tHat b' (hcl _) hJw := by
  refine exists_gl_localization_of_map_eq l _ _ ?_
  rw [(X₀).map_splitEdgeOriginChange D.sourceLevel c hc hl_ne q tHat b' (hcl _) hJw, htHat]
  simp only [mul_inv_cancel_left, map_mul, map_inv]
  congr 1
  · congr 1
    have hstd := FramedHermitianSpace.proj_finiteRationalEmbedding (X₀) l
      ((X₀).splitEdgeRationalPart D.sourceLevel c hc hl_ne q tHat b')
    rw [FramedHermitianSpace.frame_standard] at hstd
    simpa using hstd.symm
  · congr 1
    · rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp_apply]
      exact congrArg (fun f ↦ GeneralLinearGroup.map f gW)
        (l.algebraMap_comp_localizationToCompletionIntegers (K := E)).symm
    · rw [map_minusculeDiag]; congr 1; exact Units.ext (by simp)

omit [IsUltrametricDist F] [Fact p.Prime] [NormedAlgebra ℚ_[p] F] in
private theorem splitEdgeRationalPart_mem_integralGL_of_ne {l : HeightOneSpectrum (𝓞 E)}
    (hl_ne : l.conjPlace ≠ l) {r : ℕ} (c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀))
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcp : ∀ q, c q ∈ integralOn E (Fin n₀) {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal})
    (q : Q₀)
    (tHat : ParahoricCosets (l.adicCompletionIntegers E) n₀ r → GL (Fin n₀) (l.adicCompletion E))
    (b' : ParahoricCosets (l.adicCompletionIntegers E) n₀ r)
    {v : HeightOneSpectrum (𝓞 E)} (hpv : (p : 𝓞 E) ∈ v.asIdeal)
    (hvl : v ≠ l) (hvlc : v ≠ l.conjPlace) :
    proj E (Fin n₀) v ((X₀).finiteRationalEmbedding
      ((X₀).splitEdgeRationalPart D.sourceLevel c hc hl_ne q tHat b')) ∈
      integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n₀) := by
  have hpt := (X₀).rep_mul_ofSplitPlace_eq D.sourceLevel c hc hl_ne q tHat b'
  have hγ_eq : (X₀).finiteRationalEmbedding
      ((X₀).splitEdgeRationalPart D.sourceLevel c hc hl_ne q tHat b') =
      c q * ofSplitPlace E (Fin n₀) l hl_ne (tHat b') *
        ((X₀).splitEdgeLevelPart D.sourceLevel c hc hl_ne q tHat b' :
          finiteAdelicUnitaryGroup E (Fin n₀))⁻¹ *
        (c ((X₀).splitEdgeOrigin D.sourceLevel c hl_ne q tHat b'))⁻¹ := by
    rw [hpt]; group
  rw [hγ_eq, map_mul, map_mul, map_mul, proj_ofSplitPlace_of_ne hl_ne hvl hvlc,
    mul_one, map_inv, map_inv]
  exact mul_mem (mul_mem (mem_integralOn_iff.mp (hcp q) v hpv)
    (inv_mem (mem_integralOn_iff.mp
      (D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
        (integralAdelicUnitaryGroup_le_integralOn {v})
        ((X₀).splitEdgeLevelPart D.sourceLevel c hc hl_ne q tHat b').property) v rfl)))
    (inv_mem (mem_integralOn_iff.mp (hcp _) v hpv))

private theorem sourceScaledHeckeOperator_comp_eq_of_edgeBlock (h : D.IsMarked p ι Λ)
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) {N : ℕ}
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N)
    {H : Type*} [Fintype H] [DecidableEq H]
    (J : (∀ τ : InfinitePlace E, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) ≃
      Exponent N n₀ (x * D.b) × H)
    (c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀))
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcl : ∀ q, c q ∈ integralOn E (Fin n₀) {l})
    (gHat : ParahoricCosets (l.adicCompletionIntegers E) n₀ (D.ceilLogLifts p) →
      GL (Fin n₀) (l.adicCompletionIntegers E))
    (hgHat : ∀ b', (QuotientGroup.mk (gHat b') :
      ParahoricCosets (l.adicCompletionIntegers E) n₀ (D.ceilLogLifts p)) = b')
    (tHat : Q₀ → ParahoricCosets (l.adicCompletionIntegers E) n₀ (D.ceilLogLifts p) →
      GL (Fin n₀) (l.adicCompletion E))
    (htHat : ∀ q b', tHat q b' = (proj E (Fin n₀) l (c q))⁻¹ *
      (GeneralLinearGroup.map (algebraMap _ _) (gHat b') *
        minusculeDiag (Units.mk0 (p : l.adicCompletion E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ (D.ceilLogLifts p)))
    (𝓔 : EdgeCoordinates (Localization.AtPrime l.asIdeal) 𝒪 Q₀ H n₀ (D.ceilLogLifts p))
    (horig : ∀ q b, 𝓔.origin (q, b) = (X₀).splitEdgeOrigin D.sourceLevel c (h.conjPlace_ne hl) q
      (tHat q) (parahoricCosetsEquivCompletion (K := E) l n₀ (D.ceilLogLifts p) b))
    (hblock : ∀ q b A B, (p : ℂ) ^ D.heckeScalingExponent p ι l *
      ((prodSchurRep (N := fun _ ↦ n₀) D.sourceWeightDiagram 0
        (fun τ ↦ GeneralLinearGroup.map
          (ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding τ))
          ((X₀).splitEdgeRationalPart D.sourceLevel c hc (h.conjPlace_ne hl) q (tHat q)
            (parahoricCosetsEquivCompletion (K := E) l n₀ (D.ceilLogLifts p) b)).val)).val A B) =
      ((𝓔.edgeHeckeBlock T (x * D.b) (q, b) (J A) (J B) : 𝒪) : ℂ)) :
    let f : (Q₀ → Exponent N n₀ (x * D.b) × H → 𝒪) →ₗ[𝒪] D.sourceForms :=
      (D.sourceFormOfIntegralValues ι hc).comp
        ((LinearEquiv.funCongrLeft 𝒪 𝒪 J).toLinearMap.compLeft _)
    (h.sourceScaledHeckeOperator ⟨l, hl⟩).restrictScalars 𝒪 ∘ₗ f =
      f ∘ₗ 𝓔.edgeHeckeOperator T (x * D.b) := by
  classical
  intro f
  let r := D.ceilLogLifts p; let Φ := P.hostCMType (22 * D.e)
  let eP := parahoricCosetsEquivCompletion (K := E) l n₀ r
  let π : (l.adicCompletion E)ˣ := Units.mk0 (p : l.adicCompletion E)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have htHat' (q) : tHat q = fun b' ↦ (proj E (Fin n₀) l (c q))⁻¹ *
      (GeneralLinearGroup.map (algebraMap _ _) (gHat b') * minusculeDiag π n₀ r) :=
    funext (htHat q)
  refine LinearMap.ext fun F ↦
    (X₀).algebraicModularFormsOfLevel_ext D.sourceWeightRep c hc fun q ↦ ?_
  apply WeylCoord.ext; funext A
  let := T.finite_residueField
  let := Fintype.ofFinite (ParahoricCosets (Localization.AtPrime l.asIdeal) n₀ r)
  let := Fintype.ofEquiv _ eP
  have hval := congrArg (fun g : coindV _ _ ↦ (g.val (c q)).coords A)
    (h.coe_sourceScaledHeckeOperator_apply ⟨l, hl⟩ (f F))
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, WeylCoord.coords_smul, smul_eq_mul] at hval ⊢
  rw [hval, (X₀).splitHeckeOperator_apply_rep_eq_finsum_parahoric D.sourceWeightRep D.sourceLevel
    c hc (h.conjPlace_ne hl) (irreducible_natCast_adicCompletionIntegers h hl)
    (show algebraMap (l.adicCompletionIntegers E) (l.adicCompletion E) p = π by simp [π])
    gHat hgHat (hcl q) (h.sphericalSubgroup_le_sourceLevel hl) (f F).property,
    finsum_eq_sum_of_fintype, ← eP.sum_comp, ← htHat' q]
  have hsum := congrFun (map_sum (WeylCoord.toCoords (fun _ ↦ n₀) D.sourceWeightDiagram)
    (fun b : ParahoricCosets (Localization.AtPrime l.asIdeal) n₀ r ↦
      (X₀).coefficientRep D.sourceWeightRep
        ((X₀).splitEdgeRationalPart D.sourceLevel c hc (h.conjPlace_ne hl) q (tHat q) (eP b))
        ((f F).val.val (c ((X₀).splitEdgeOrigin D.sourceLevel c (h.conjPlace_ne hl) q (tHat q)
          (eP b))))) Finset.univ) A
  simp only [WeylCoord.toCoords_apply, Finset.sum_apply] at hsum
  have hRHS : ((f (𝓔.edgeHeckeOperator T (x * D.b) F)).val.val (c q)).coords A =
      ((𝓔.edgeHeckeOperator T (x * D.b) F q (J A) : 𝒪) : ℂ) :=
    Φ.coords_formOfIntegralValues_apply_rep D.sourceWeightDiagram 0 ι
      D.isUnitaryLevel_sourceLevel.isOpen hc (fun q' ↦ D.mackeySubgroup_sourceLevel_eq_bot (c q'))
      (fun q' A' ↦ 𝓔.edgeHeckeOperator T (x * D.b) F q' (J A')) q A
  rw [hsum, Finset.mul_sum, hRHS, EdgeCoordinates.edgeHeckeOperator_apply,
    finsum_eq_sum_of_fintype, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Φ.coords_coefficientRep_schurWeightRep_standard D.sourceWeightDiagram 0, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Matrix.mulVec, dotProduct, AddSubmonoidClass.coe_finsetSum,
    ← J.sum_comp]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hcoord : ((f F).val.val (c (𝓔.origin (q, b)))).coords B =
      ((F (𝓔.origin (q, b)) (J B) : 𝒪) : ℂ) :=
    Φ.coords_formOfIntegralValues_apply_rep D.sourceWeightDiagram 0 ι
      D.isUnitaryLevel_sourceLevel.isOpen hc (fun q' ↦ D.mackeySubgroup_sourceLevel_eq_bot (c q'))
      (fun q' A' ↦ F q' (J A')) (𝓔.origin (q, b)) B
  rw [← horig q b, hcoord, ← mul_assoc, Subring.coe_mul, hblock q b A B]

omit [IsUltrametricDist F] in
private theorem splitEdgeOrigin_prodMk_inverseTranspose_injective (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) (c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀))
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcl : ∀ q, c q ∈ integralOn E (Fin n₀) {l})
    (gW : ParahoricCosets (Localization.AtPrime l.asIdeal) n₀ (D.ceilLogLifts p) →
      GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hgW : ∀ b, (QuotientGroup.mk (gW b) :
      ParahoricCosets (Localization.AtPrime l.asIdeal) n₀ (D.ceilLogLifts p)) = b)
    (tHat : Q₀ → ParahoricCosets (l.adicCompletionIntegers E) n₀ (D.ceilLogLifts p) →
      GL (Fin n₀) (l.adicCompletion E))
    (htHat : ∀ q b', tHat q b' = (proj E (Fin n₀) l (c q))⁻¹ *
      (GeneralLinearGroup.map (algebraMap _ _)
        (GeneralLinearGroup.map (l.localizationToCompletionIntegers (K := E))
          (gW ((parahoricCosetsEquivCompletion (K := E) l n₀ (D.ceilLogLifts p)).symm b'))) *
        minusculeDiag (Units.mk0 (p : l.adicCompletion E)
          (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) n₀ (D.ceilLogLifts p)))
    (hW : Q₀ × ParahoricCosets (Localization.AtPrime l.asIdeal) n₀ (D.ceilLogLifts p) →
      GL (Fin n₀) (Localization.AtPrime l.asIdeal))
    (hhW_hat : ∀ e, GeneralLinearGroup.map (l.localizationToCompletionIntegers (K := E)) (hW e) =
      (X₀).splitEdgeOriginChange D.sourceLevel c hc (h.conjPlace_ne hl) e.1 (tHat e.1)
        (parahoricCosetsEquivCompletion (K := E) l n₀ (D.ceilLogLifts p) e.2)
        (hcl _) (D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
          (integralAdelicUnitaryGroup_le_integralOn _))) :
    Function.Injective fun e : Q₀ × ParahoricCosets (Localization.AtPrime l.asIdeal) n₀
        (D.ceilLogLifts p) ↦
      ((X₀).splitEdgeOrigin D.sourceLevel c (h.conjPlace_ne hl) e.1 (tHat e.1)
        (parahoricCosetsEquivCompletion (K := E) l n₀ (D.ceilLogLifts p) e.2),
       (QuotientGroup.mk (GeneralLinearGroup.inverseTranspose (hW e)) :
         ParahoricCosets (Localization.AtPrime l.asIdeal) n₀ (D.ceilLogLifts p))) := by
  rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ heq
  obtain ⟨horig, hchg⟩ := Prod.mk.inj heq
  let eP := parahoricCosetsEquivCompletion (K := E) l n₀ (D.ceilLogLifts p)
  have heP_mk (g : GL (Fin n₀) (Localization.AtPrime l.asIdeal)) :
      eP (QuotientGroup.mk g) =
        QuotientGroup.mk (GeneralLinearGroup.map (l.localizationToCompletionIntegers (K := E)) g) :=
    rfl
  have hchg' := congrArg eP hchg
  rw [heP_mk, heP_mk, GeneralLinearGroup.map_inverseTranspose,
    GeneralLinearGroup.map_inverseTranspose, hhW_hat, hhW_hat] at hchg'
  obtain ⟨rfl, hb'⟩ := (X₀).eq_and_mk_eq_mk_of_splitEdgeOrigin_eq D.sourceLevel c hc
    (h.conjPlace_ne hl) (D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
      (integralAdelicUnitaryGroup_le_integralOn _)) (h.sphericalSubgroup_le_sourceLevel hl)
    (irreducible_natCast_adicCompletionIntegers h hl)
    (show algebraMap (l.adicCompletionIntegers E) (l.adicCompletion E) p =
      Units.mk0 (p : l.adicCompletion E)
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) by simp)
    (t := tHat q₁) (t' := tHat q₂)
    (hcl q₁) (hcl q₂) (hcl _) (D.mackeySubgroup_sourceLevel_eq_bot (c q₁))
    (by rw [htHat, mul_inv_cancel_left]) (by rw [htHat, mul_inv_cancel_left]) horig hchg'
  have hgHat (b') : eP (QuotientGroup.mk (gW (eP.symm b'))) = b' := by
    rw [hgW, eP.apply_symm_apply]
  exact Prod.ext rfl (eP.injective (by rw [← hgHat (eP b₁), ← hgHat (eP b₂)]; exact hb'))

omit [IsUltrametricDist F] in
private theorem exists_sourceLevel_rep_integral_over_prime :
    ∃ c : Q₀ → finiteAdelicUnitaryGroup E (Fin n₀),
      (∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q) ∧
      (∀ q, c q ∈ integralOn E (Fin n₀) {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal}) ∧
      (∀ q, c q ∈ integralOn E (Fin n₀) (Set.range fun τ : InfinitePlace E ↦
        (ι.comp (ComplexEmbedding.conjugate
          ((P.hostCMType (22 * D.e)).embedding τ))).padicPrime p)) := by
  have hSp_fin : {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal}.Finite :=
    (TauCeti.NumberField.heightOneSpectrumPrimesOverFinset (K := E) p).finite_toSet.subset
      fun v hv ↦ TauCeti.NumberField.mem_heightOneSpectrumPrimesOverFinset_iff.mpr hv
  obtain ⟨c, hc, hcp⟩ := (X₀).exists_rep_mem_integralOn D.sourceLevel hSp_fin
  refine ⟨c, hc, hcp, fun q ↦ integralOn_antitone ?_ (hcp q)⟩
  rintro _ ⟨τ, rfl⟩
  exact (RingHom.mem_padicPrime_iff _ _).mpr (by
    simp only [map_natCast]; exact TauCeti.norm_natCast_p_lt_one)

/-- **The scaled Hecke operator at a marked prime as an edge Hecke operator.**
Let `Λ` be a marked set at `(p, ι)`, `l ∈ Λ`, and `T` a Frobenius cycle over
`W = Localization.AtPrime l.asIdeal` and `𝒪 = ι.integralScalarSubring` with prime `p`, whose
letters `ZMod N` index via `t` the infinite places `Q` that are a-places inducing `l` or
`l.conjPlace`, whose letter maps agree with `Φ (t s)` at even letters and `conj ∘ Φ (t s)` at odd
letters, and whose even-letter count satisfies `A_l = (x * D.b) * #{s | T.isEven s = true}`.
Then there exist edge coordinates `𝓔` over `W` and `𝒪` for the classes of `D.sourceLevel` with
auxiliary tableau index `H` outside `Q`, and an `𝒪`-linear presentation `f` of
`D.integralSourceForms p ι` intertwining `Y_l` with `𝓔.edgeHeckeOperator T (x * D.b)`. -/
theorem IsMarked.exists_edgeCoordinates_sourceScaledHeckeOperator_comp_eq (h : D.IsMarked p ι Λ)
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) {N : ℕ} [NeZero N]
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    {Q : InfinitePlace E → Prop} [DecidablePred Q]
    (hQ : ∀ τ : InfinitePlace E, Q τ ↔ P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces ∧
      (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l.conjPlace))
    (t : ZMod N ≃ Subtype Q)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime l.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding (t s).val
        else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val))
          (algebraMap (Localization.AtPrime l.asIdeal) E y))
    (h_exp : D.heckeScalingExponent p ι l =
      x * D.b * (Finset.univ.filter fun s : ZMod N ↦ T.isEven s = true).card) :
    let H := ∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n₀ (D.sourceWeightDiagram τ)
    ∃ (𝓔 : EdgeCoordinates (Localization.AtPrime l.asIdeal) 𝒪 Q₀ H n₀ (D.ceilLogLifts p))
      (f : (Q₀ → Exponent N n₀ (x * D.b) × H → 𝒪) →ₗ[𝒪] D.sourceForms),
      f.range = D.integralSourceForms p ι ∧
      (h.sourceScaledHeckeOperator ⟨l, hl⟩).restrictScalars 𝒪 ∘ₗ f =
        f ∘ₗ 𝓔.edgeHeckeOperator T (x * D.b) := by
  classical
  let H := ∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n₀ (D.sourceWeightDiagram τ)
  let r := D.ceilLogLifts p; let W := Localization.AtPrime l.asIdeal
  let φ := l.localizationToCompletionIntegers (K := E)
  let π : (l.adicCompletion E)ˣ := Units.mk0 (p : l.adicCompletion E)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨c, hc, hcp, hc_ind⟩ :=
    exists_sourceLevel_rep_integral_over_prime (D := D) (p := p) (ι := ι)
  have hcl (q) : c q ∈ integralOn E (Fin n₀) {l} :=
    integralOn_antitone (Set.singleton_subset_iff.mpr (h.natCast_mem_asIdeal hl)) (hcp q)
  have hJw : D.sourceLevel ≤ integralOn E (Fin n₀) {l} :=
    D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
      (integralAdelicUnitaryGroup_le_integralOn _)
  let eP := parahoricCosetsEquivCompletion (K := E) l n₀ r
  let gW : ParahoricCosets W n₀ r → GL (Fin n₀) W := Quotient.out
  let gHat (b') := GeneralLinearGroup.map φ (gW (eP.symm b'))
  have hgHat (b') : (QuotientGroup.mk (gHat b') :
      ParahoricCosets (l.adicCompletionIntegers E) n₀ r) = b' := by
    change eP (QuotientGroup.mk (gW (eP.symm b'))) = b'
    rw [QuotientGroup.out_eq', eP.apply_symm_apply]
  let tHat (q) (b') := (proj E (Fin n₀) l (c q))⁻¹ *
    (GeneralLinearGroup.map (algebraMap _ _) (gHat b') * minusculeDiag π n₀ r)
  choose hW hhW_E hhW_hat using fun e : Q₀ × ParahoricCosets W n₀ r ↦
    exists_edgeLift_localization (p := p) (h.conjPlace_ne hl) c hc hcl hJw e.1 (tHat e.1) (eP e.2)
      (gW e.2) (by simp only [tHat, gHat, eP.symm_apply_apply]; rfl)
  choose μ hμ using fun e : Q₀ × ParahoricCosets W n₀ r ↦
    exists_offPlace_schur_gl hQ
      ((X₀).splitEdgeRationalPart D.sourceLevel c hc (h.conjPlace_ne hl) e.1 (tHat e.1) (eP e.2))
      fun v hpv hvl hvlc ↦ splitEdgeRationalPart_mem_integralGL_of_ne (h.conjPlace_ne hl) c hc hcp
        e.1 (tHat e.1) (eP e.2) hpv hvl hvlc
  let 𝓔 : EdgeCoordinates W 𝒪 Q₀ H n₀ r :=
    { origin := fun e ↦ (X₀).splitEdgeOrigin D.sourceLevel c (h.conjPlace_ne hl) e.1 (tHat e.1)
        (eP e.2)
      originChange := hW, targetChange := fun b ↦ (gW b)⁻¹
      mk_targetChange_inv := fun b ↦ by rw [inv_inv, QuotientGroup.out_eq']
      extra := μ
      origin_prodMk_inverseTranspose_injective :=
        splitEdgeOrigin_prodMk_inverseTranspose_injective h hl c hc hcl gW QuotientGroup.out_eq'
          tHat (fun _ _ ↦ rfl) hW hhW_hat }
  have ha (s : ZMod N) : P.hostPlaceEquiv (22 * D.e) (t s).val ∈ D.aPlaces :=
    ((hQ (t s).val).mp (t s).property).1
  let J := sourceWeightEquiv t ha
  let f : (Q₀ → Exponent N n₀ (x * D.b) × H → 𝒪) →ₗ[𝒪] D.sourceForms :=
    (D.sourceFormOfIntegralValues ι hc).comp
      ((LinearEquiv.funCongrLeft 𝒪 𝒪 J).toLinearMap.compLeft _)
  refine ⟨𝓔, f, ?_, sourceScaledHeckeOperator_comp_eq_of_edgeBlock h hl T J c hc hcl gHat hgHat
    tHat (fun _ _ ↦ rfl) 𝓔 (fun _ _ ↦ rfl) fun q b A B ↦ by
      simpa only [EdgeCoordinates.edgeHeckeBlock_def, 𝓔] using
        edgeHeckeBlock_eq_prod_schurMatrix T hTp t ha hι h_exp _ (hW (q, b)) (gW b)
          (hhW_E (q, b)) (μ (q, b)) (hμ (q, b)) A B⟩
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr, Submodule.map_top]
  · exact D.range_sourceFormOfIntegralValues p ι hc hc_ind
  · intro G; exact ⟨fun q p ↦ G q (J.symm p), funext fun q ↦ funext fun A ↦ by simp⟩

/-- **Integrality of the scaled Hecke operator.** Under a matching Frobenius cycle `T` for a
marked prime `l ∈ Λ`, the scaled Hecke operator `Y_l` preserves `D.integralSourceForms p ι`. -/
theorem IsMarked.sourceScaledHeckeOperator_mem_integralSourceForms (h : D.IsMarked p ι Λ)
    [DecidableEq (InfinitePlace E)]
    [∀ τ : InfinitePlace E, DecidableEq (BoundedSSYT n₀ (D.sourceWeightDiagram τ))]
    {l : HeightOneSpectrum (𝓞 E)} (hl : l ∈ Λ) {N : ℕ} [NeZero N]
    (T : FrobeniusCycle (Localization.AtPrime l.asIdeal) 𝒪 N) (hTp : T.p = p)
    {Q : InfinitePlace E → Prop}
    (hQ : ∀ τ : InfinitePlace E, Q τ ↔ P.hostPlaceEquiv (22 * D.e) τ ∈ D.aPlaces ∧
      (P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l ∨
        P.hostPadicPrime (22 * D.e) p ι (P.hostPlaceEquiv (22 * D.e) τ) = l.conjPlace))
    (t : ZMod N ≃ Subtype Q)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime l.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then (P.hostCMType (22 * D.e)).embedding (t s).val
        else ComplexEmbedding.conjugate ((P.hostCMType (22 * D.e)).embedding (t s).val))
          (algebraMap (Localization.AtPrime l.asIdeal) E y))
    (h_exp : D.heckeScalingExponent p ι l =
      x * D.b * (Finset.univ.filter fun s : ZMod N ↦ T.isEven s = true).card)
    {φ : D.sourceForms} (hφ : φ ∈ D.integralSourceForms p ι) :
    h.sourceScaledHeckeOperator ⟨l, hl⟩ φ ∈ D.integralSourceForms p ι := by
  classical
  obtain ⟨𝓔, f, hrange, hlift⟩ :=
    h.exists_edgeCoordinates_sourceScaledHeckeOperator_comp_eq hl T hTp hQ t hι h_exp
  rw [← hrange] at hφ ⊢
  obtain ⟨F, rfl⟩ := hφ
  exact ⟨𝓔.edgeHeckeOperator T (x * D.b) F, (LinearMap.congr_fun hlift F).symm⟩

end EdgeHecke

end TauCeti.OneSidedBound.AdmissibleData
