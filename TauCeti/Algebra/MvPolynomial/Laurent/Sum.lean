/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import TauCeti.Algebra.MvPolynomial.Laurent.Partial
public import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Laurent polynomials in a disjoint union of variables

Regrouping a Laurent polynomial in `K ⊕ J` by its `K`-exponent gives a Laurent polynomial
in `K` whose coefficients are Laurent polynomials in `J`. When only some variables from
`J` are inverted, the same equivalence restricts to Laurent polynomials over the corresponding
partially Laurent coefficient ring. In particular, if every supported exponent is nonnegative
on `J`, the regrouped coefficients are ordinary polynomials.

For a geometric cluster chart, this treats the frozen variables as coefficients, and lets one
read bounds on their exponents as membership in the chart over the chosen coefficient ring.
`specializeCoeff` specializes the second block of variables into a group-ring Laurent ring
`LaurentRing (MonoidAlgebra R P) K`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, §2 and Proposition 3.6.
-/

public section

open AddMonoidAlgebra

namespace TauCeti.LaurentRing

variable {R : Type*} [CommSemiring R] {K J : Type*}

variable (R K J) in
/-- Regroup the variables from the right summand into the Laurent coefficient ring. This is the
Laurent counterpart of `MvPolynomial.sumAlgEquiv`. -/
noncomputable def sumAlgEquiv : LaurentRing R (K ⊕ J) ≃ₐ[R] LaurentRing (LaurentRing R J) K :=
  (AddMonoidAlgebra.domCongr R R Finsupp.sumFinsuppAddEquivProdFinsupp).trans (curryAlgEquiv R)

/-- A split exponent has the same coefficient before and after regrouping. -/
@[simp]
theorem coeff_coeff_sumAlgEquiv (p : LaurentRing R (K ⊕ J)) (a : K →₀ ℤ) (b : J →₀ ℤ) :
    ((sumAlgEquiv R K J p).coeff a).coeff b =
      p.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
  simp [sumAlgEquiv]

/-- Inverse regrouping reads each coefficient at the two parts of its exponent. -/
@[simp]
theorem coeff_sumAlgEquiv_symm (q : LaurentRing (LaurentRing R J) K) (m : K ⊕ J →₀ ℤ) :
    ((sumAlgEquiv R K J).symm q).coeff m =
      (q.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp m).1).coeff
        (Finsupp.sumFinsuppAddEquivProdFinsupp m).2 := by
  simpa only [AlgEquiv.apply_symm_apply, Prod.mk.eta, AddEquiv.symm_apply_apply] using
    (coeff_coeff_sumAlgEquiv ((sumAlgEquiv R K J).symm q)
      (Finsupp.sumFinsuppAddEquivProdFinsupp m).1
      (Finsupp.sumFinsuppAddEquivProdFinsupp m).2).symm

/-- Regrouping a monomial gives a monomial whose coefficient is itself a monomial. -/
@[simp]
theorem sumAlgEquiv_single (m : K ⊕ J →₀ ℤ) (r : R) :
    sumAlgEquiv R K J (single m r) =
      single (Finsupp.sumFinsuppAddEquivProdFinsupp m).1
        (single (Finsupp.sumFinsuppAddEquivProdFinsupp m).2 r) := by
  simp [sumAlgEquiv]

/-- A monomial whose exponent vanishes on every left variable regroups to a constant. -/
theorem sumAlgEquiv_single_of_forall_inl_eq_zero {m : K ⊕ J →₀ ℤ}
    (hm : ∀ k, m (Sum.inl k) = 0) (r : R) :
    sumAlgEquiv R K J (single m r) =
      algebraMap (LaurentRing R J) (LaurentRing (LaurentRing R J) K)
        (single (Finsupp.sumFinsuppAddEquivProdFinsupp m).2 r) := by
  have h : (Finsupp.sumFinsuppAddEquivProdFinsupp m).1 = 0 := by
    ext k
    rw [Finsupp.fst_sumFinsuppAddEquivProdFinsupp, hm, Finsupp.zero_apply]
  rw [sumAlgEquiv_single, h, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- The variables from the left summand remain variables after regrouping. -/
@[simp]
theorem sumAlgEquiv_X_inl (i : K) :
    sumAlgEquiv R K J (X (Sum.inl i)) = X i := by
  classical
  have h : Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.single (Sum.inl i) (1 : ℤ)) =
      (Finsupp.single i 1, (0 : J →₀ ℤ)) := by
    ext j <;> simp [Finsupp.single_apply]
  simp [X_def, h, ← AddMonoidAlgebra.one_def]

/-- The variables from the right summand become constants after regrouping. -/
@[simp]
theorem sumAlgEquiv_X_inr (j : J) :
    sumAlgEquiv R K J (X (Sum.inr j)) =
      algebraMap (LaurentRing R J) (LaurentRing (LaurentRing R J) K) (X j) := by
  classical
  have h : Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.single (Sum.inr j) (1 : ℤ)) =
      ((0 : K →₀ ℤ), Finsupp.single j 1) := by
    ext i <;> simp [Finsupp.single_apply]
  simp [X_def, h, AddMonoidAlgebra.coe_algebraMap]

/-- Regrouping commutes with arbitrary changes of the ground coefficients. -/
theorem sumAlgEquiv_mapRingHom {A : Type*} [CommSemiring A] (φ : R →+* A)
    (p : LaurentRing R (K ⊕ J)) :
    sumAlgEquiv A K J (mapRingHom (K ⊕ J →₀ ℤ) φ p) =
      mapRingHom (K →₀ ℤ) (mapRingHom (J →₀ ℤ) φ) (sumAlgEquiv R K J p) := by
  ext a b
  simp

/-- Regrouping commutes with renaming either block, even when variables are identified. -/
theorem sumAlgEquiv_rename {K' J' : Type*} (f : K → K') (g : J → J')
    (p : LaurentRing R (K ⊕ J)) :
    sumAlgEquiv R K' J' (rename (Sum.map f g) p) =
      rename f (mapAlgHom (K →₀ ℤ) (rename (R := R) g) (sumAlgEquiv R K J p)) := by
  have h : (sumAlgEquiv R K' J').toAlgHom.comp (rename (Sum.map f g)) =
      ((rename (R := LaurentRing R J') f).restrictScalars R).comp
        ((mapAlgHom (K →₀ ℤ) (rename (R := R) g)).comp (sumAlgEquiv R K J).toAlgHom) := by
    apply LaurentRing.algHom_ext
    intro i
    cases i <;> simp [X_def]
  exact DFunLike.congr_fun h p

/-- With every left variable inverted, the exponent condition on the right variables is
equivalent to membership of every regrouped coefficient in the partial Laurent ring. -/
theorem mem_partiallyLaurent_sum_iff {S : Set J} {p : LaurentRing R (K ⊕ J)} :
    p ∈ partiallyLaurent R (Set.range Sum.inl ∪ Sum.inr '' S) ↔
      ∀ a, (sumAlgEquiv R K J p).coeff a ∈ partiallyLaurent R S := by
  classical
  simp only [mem_partiallyLaurent_iff, Finsupp.mem_support_iff, coeff_coeff_sumAlgEquiv]
  constructor
  · intro h a b hb j hj
    simpa using h _ hb (Sum.inr j) (by simpa using hj)
  · intro h m hm i hi
    cases i with
    | inl i => exact (hi (Or.inl ⟨i, rfl⟩)).elim
    | inr j =>
      let ab := Finsupp.sumFinsuppAddEquivProdFinsupp m
      have hb : p.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (ab.1, ab.2)) ≠ 0 := by
        simpa [ab] using hm
      exact h ab.1 ab.2 hb j (fun hj ↦ hi (Or.inr ⟨j, hj, rfl⟩))

private theorem map_partiallyLaurent_sum (S : Set J) :
    (partiallyLaurent R (Set.range (Sum.inl : K → K ⊕ J) ∪ Sum.inr '' S)).map
        (sumAlgEquiv R K J).toAlgHom =
      (mapAlgHom (K →₀ ℤ) (partiallyLaurent R S).val).range := by
  ext p
  have hcoeff : p ∈ (mapAlgHom (K →₀ ℤ) (partiallyLaurent R S).val).range ↔
      ∀ a, p.coeff a ∈ partiallyLaurent R S := by
    -- The algebra map and its underlying ring map have the same carrier of their range.
    change p ∈ (mapRingHom (K →₀ ℤ) (partiallyLaurent R S).val.toRingHom).rangeS ↔ _
    rw [AddMonoidAlgebra.mem_rangeS_mapRingHom_iff]
    simp
  rw [hcoeff]
  have hpreimage := Set.mem_image_equiv (f := (sumAlgEquiv R K J).toEquiv) (x := p)
    (S := ↑(partiallyLaurent R (Set.range (Sum.inl : K → K ⊕ J) ∪ Sum.inr '' S)))
  exact hpreimage.trans (by simp [mem_partiallyLaurent_sum_iff])

variable (R K) in
/-- Regroup a partially Laurent ring with every left variable inverted as a Laurent ring over
the partially Laurent ring on the right variables. -/
noncomputable def partiallyLaurentSumAlgEquiv (S : Set J) :
    partiallyLaurent R (Set.range (Sum.inl : K → K ⊕ J) ∪ Sum.inr '' S) ≃ₐ[R]
      LaurentRing (partiallyLaurent R S) K :=
  ((sumAlgEquiv R K J).subalgebraMap _).trans <|
    (Subalgebra.equivOfEq _ _ (map_partiallyLaurent_sum S)).trans <|
      (AlgEquiv.ofInjective (mapAlgHom (K →₀ ℤ) (partiallyLaurent R S).val)
        (AddMonoidAlgebra.mapRingHom_injective Subtype.val_injective)).symm

/-- The regrouping of a partial Laurent polynomial inside the full Laurent ring agrees
with regrouping over the partial coefficient ring and then including its coefficients. -/
@[simp]
theorem mapAlgHom_partiallyLaurentSumAlgEquiv {S : Set J}
    (p : partiallyLaurent R (Set.range (Sum.inl : K → K ⊕ J) ∪ Sum.inr '' S)) :
    mapAlgHom (K →₀ ℤ) (partiallyLaurent R S).val (partiallyLaurentSumAlgEquiv R K S p) =
      sumAlgEquiv R K J (p : LaurentRing R (K ⊕ J)) := by
  simp only [partiallyLaurentSumAlgEquiv, AlgEquiv.trans_apply]
  rw [← AlgEquiv.ofInjective_apply _
    (AddMonoidAlgebra.mapRingHom_injective Subtype.val_injective), AlgEquiv.apply_symm_apply]
  simp only [Subalgebra.equivOfEq_apply, AlgEquiv.subalgebraMap_apply_coe]

/-- Inverse regrouping over partial Laurent coefficients agrees with inverse regrouping in the
full Laurent ring after including the coefficients. -/
@[simp]
theorem coe_partiallyLaurentSumAlgEquiv_symm {S : Set J}
    (q : LaurentRing (partiallyLaurent R S) K) :
    ((partiallyLaurentSumAlgEquiv R K S).symm q : LaurentRing R (K ⊕ J)) =
      (sumAlgEquiv R K J).symm (mapAlgHom (K →₀ ℤ) (partiallyLaurent R S).val q) := by
  apply (sumAlgEquiv R K J).injective
  rw [AlgEquiv.apply_symm_apply, ← mapAlgHom_partiallyLaurentSumAlgEquiv,
    AlgEquiv.apply_symm_apply]

/-- Inverse regrouping sends an outer Laurent variable to the corresponding left variable. -/
@[simp high]
theorem partiallyLaurentSumAlgEquiv_symm_X {S : Set J} (i : K) :
    ((partiallyLaurentSumAlgEquiv R K S).symm (X i) : LaurentRing R (K ⊕ J)) =
      X (Sum.inl i) := by
  rw [coe_partiallyLaurentSumAlgEquiv_symm]
  apply (sumAlgEquiv R K J).symm_apply_eq.mpr
  rw [sumAlgEquiv_X_inl]
  simp only [X_def, mapAlgHom_single, map_one]

/-- Inverse regrouping sends a coefficient variable to the corresponding right variable. -/
@[simp↓]
theorem partiallyLaurentSumAlgEquiv_symm_algebraMap_X {S : Set J} (j : J) :
    ((partiallyLaurentSumAlgEquiv R K S).symm
      (algebraMap (partiallyLaurent R S) _ ⟨X j, X_mem_partiallyLaurent j⟩) :
        LaurentRing R (K ⊕ J)) = X (Sum.inr j) := by
  rw [coe_partiallyLaurentSumAlgEquiv_symm]
  apply (sumAlgEquiv R K J).symm_apply_eq.mpr
  rw [sumAlgEquiv_X_inr]
  exact RingHom.congr_fun (mapRingHom_comp_algebraMap
    (M := K →₀ ℤ) (partiallyLaurent R S).val.toRingHom) ⟨X j, X_mem_partiallyLaurent j⟩

/-- The coefficient of a regrouped partial Laurent polynomial is read at the corresponding
exponent of the original polynomial. -/
@[simp]
theorem coeff_coeff_partiallyLaurentSumAlgEquiv {S : Set J}
    (p : partiallyLaurent R (Set.range (Sum.inl : K → K ⊕ J) ∪ Sum.inr '' S))
    (a : K →₀ ℤ) (b : J →₀ ℤ) :
    (((partiallyLaurentSumAlgEquiv R K S p).coeff a : LaurentRing R J)).coeff b =
      (p : LaurentRing R (K ⊕ J)).coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
  have h := congrArg (fun q : LaurentRing (LaurentRing R J) K ↦ (q.coeff a).coeff b)
    (mapAlgHom_partiallyLaurentSumAlgEquiv p)
  simpa only [coeff_mapAlgHom, Subalgebra.val_apply, coeff_coeff_sumAlgEquiv] using h

/-- Restricting the inverted left variables commutes with regrouping the variables. -/
theorem mem_partiallyLaurent_partiallyLaurentSumAlgEquiv_symm_iff {S : Set K} {T : Set J}
    {p : LaurentRing (partiallyLaurent R T) K} :
    ((partiallyLaurentSumAlgEquiv R K T).symm p : LaurentRing R (K ⊕ J)) ∈
        partiallyLaurent R (Sum.inl '' S ∪ Sum.inr '' T) ↔
      p ∈ partiallyLaurent (partiallyLaurent R T) S := by
  classical
  let q := (partiallyLaurentSumAlgEquiv R K T).symm p
  have hcoeff (a : K →₀ ℤ) (b : J →₀ ℤ) :
      (q : LaurentRing R (K ⊕ J)).coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) =
        (p.coeff a : LaurentRing R J).coeff b := by
    simpa only [q, AlgEquiv.apply_symm_apply] using
      (coeff_coeff_partiallyLaurentSumAlgEquiv q a b).symm
  simp only [mem_partiallyLaurent_iff, Finsupp.mem_support_iff]
  constructor
  · intro h a ha i hi
    have ha0 : (p.coeff a : LaurentRing R J).coeff ≠ 0 :=
      fun hc ↦ ha (Subtype.ext (AddMonoidAlgebra.coeff_injective hc))
    obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr ha0
    have hn := h _ (by rw [hcoeff]; exact Finsupp.mem_support_iff.mp hb) (Sum.inl i) (by simpa)
    simpa using hn
  · intro h m hm j hj
    obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppAddEquivProdFinsupp.symm.surjective m
    rw [hcoeff] at hm
    cases j with
    | inl i =>
      have ha : p.coeff a ≠ 0 := by
        intro he
        exact hm (by simp [he])
      simpa using h a ha i (by simpa using hj)
    | inr i =>
      simpa using (mem_partiallyLaurent_iff.mp (p.coeff a).property)
        b (Finsupp.mem_support_iff.mpr hm) i (by simpa using hj)

/-- Enlarging the set of inverted right variables acts on the regrouped Laurent ring by
inclusion on its coefficients. -/
theorem partiallyLaurentSumAlgEquiv_inclusion {S T : Set J} (hST : S ⊆ T)
    (p : partiallyLaurent R (Set.range (Sum.inl : K → K ⊕ J) ∪ Sum.inr '' S)) :
    partiallyLaurentSumAlgEquiv R K T
        (Subalgebra.inclusion (partiallyLaurent_mono
          (Set.union_subset_union_right _ (Set.image_mono hST))) p) =
      mapAlgHom (K →₀ ℤ) (Subalgebra.inclusion (partiallyLaurent_mono hST))
        (partiallyLaurentSumAlgEquiv R K S p) := by
  ext a b
  simp

/-- Ground coefficient change on a mixed chart acts by coefficient change on every
regrouped coefficient. -/
theorem partiallyLaurentSumAlgEquiv_partialCoeffMap {A : Type*} [CommSemiring A] (φ : R →+* A)
    {S : Set J} (p : partiallyLaurent R (Set.range (Sum.inl : K → K ⊕ J) ∪ Sum.inr '' S)) :
    partiallyLaurentSumAlgEquiv A K S (partialCoeffMap φ p) =
      mapRingHom (K →₀ ℤ) (partialCoeffMap φ) (partiallyLaurentSumAlgEquiv R K S p) := by
  ext a b
  simp

variable (R K J) in
/-- If the right variables are all polynomial, regrouping gives Laurent polynomials with
ordinary multivariable polynomial coefficients. -/
noncomputable def polynomialLaurentSumAlgEquiv :
    partiallyLaurent R (Set.range (Sum.inl : K → K ⊕ J)) ≃ₐ[R]
      LaurentRing (MvPolynomial J R) K :=
  (Subalgebra.equivOfEq _ _ (by simp)).trans <|
    (partiallyLaurentSumAlgEquiv R K (∅ : Set J)).trans <|
      mapAlgEquiv R (K →₀ ℤ) partiallyLaurentEmptyEquiv.symm

private theorem polynomialLaurentSumAlgEquiv_apply
    (p : partiallyLaurent R (Set.range (Sum.inl : K → K ⊕ J))) :
    polynomialLaurentSumAlgEquiv R K J p =
      mapAlgHom (K →₀ ℤ) partiallyLaurentEmptyEquiv.symm.toAlgHom
        (partiallyLaurentSumAlgEquiv R K (∅ : Set J) (Subalgebra.equivOfEq _ _ (by simp) p)) := by
  simp only [polynomialLaurentSumAlgEquiv, AlgEquiv.trans_apply, mapAlgEquiv_apply,
    RingHom.toFun_eq_coe, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- Reading the polynomial coefficients as Laurent polynomials commutes with regrouping. -/
@[simp]
theorem mapAlgHom_polynomialLaurentSumAlgEquiv
    (p : partiallyLaurent R (Set.range (Sum.inl : K → K ⊕ J))) :
    mapAlgHom (K →₀ ℤ) MvPolynomial.toLaurent (polynomialLaurentSumAlgEquiv R K J p) =
      sumAlgEquiv R K J (p : LaurentRing R (K ⊕ J)) := by
  have h : MvPolynomial.toLaurent.comp partiallyLaurentEmptyEquiv.symm.toAlgHom =
      (partiallyLaurent R (∅ : Set J)).val := by
    exact AlgHom.ext toLaurent_partiallyLaurentEmptyEquiv_symm
  rw [polynomialLaurentSumAlgEquiv_apply, ← AlgHom.comp_apply, ← mapRangeAlgHom_comp, h,
    mapAlgHom_partiallyLaurentSumAlgEquiv]
  simp only [Subalgebra.equivOfEq_apply]

/-- Evaluating the left variables at units commutes with reading polynomial coefficients as
Laurent polynomials. -/
@[simp]
theorem toLaurent_aeval (x : K → (MvPolynomial J R)ˣ) (q : LaurentRing (MvPolynomial J R) K) :
    MvPolynomial.toLaurent (aeval x q) =
      aeval (fun k ↦ Units.map
          ((MvPolynomial.toLaurent : MvPolynomial J R →ₐ[R] LaurentRing R J) :
            MvPolynomial J R →* LaurentRing R J) (x k))
        (mapAlgHom (K →₀ ℤ) MvPolynomial.toLaurent q) := by
  induction q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single a p => simp [mapAlgHom_single, aeval_single, Finsupp.prod, ← map_zpow]

/-- Evaluating the regrouped left variables at units `x` evaluates a Laurent polynomial in
`K ⊕ J` at `x` on `K` and at the variables on `J`. -/
@[simp]
theorem aeval_sumAlgEquiv (x : K → (LaurentRing R J)ˣ) (p : LaurentRing R (K ⊕ J)) :
    aeval x (sumAlgEquiv R K J p) = aeval (Sum.elim x unitX) p := by
  have h : ((aeval (R := LaurentRing R J) x).restrictScalars R).comp (sumAlgEquiv R K J).toAlgHom =
      aeval (Sum.elim x unitX) := by
    apply algHom_ext
    rintro (i | j)
    · simp
    · simp [sumAlgEquiv_X_inr]
  exact AlgHom.congr_fun h p

/-- The coefficient at a nonnegative right exponent is the corresponding coefficient of
the original polynomial, with the right exponent read in integers. -/
@[simp]
theorem coeff_coeff_polynomialLaurentSumAlgEquiv
    (p : partiallyLaurent R (Set.range (Sum.inl : K → K ⊕ J)))
    (a : K →₀ ℤ) (b : J →₀ ℕ) :
    ((polynomialLaurentSumAlgEquiv R K J p).coeff a).coeff b =
      (p : LaurentRing R (K ⊕ J)).coeff
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b.mapRange Nat.cast Nat.cast_zero)) := by
  have h := congrArg (fun q : LaurentRing (LaurentRing R J) K ↦
    (q.coeff a).coeff (b.mapRange Nat.cast Nat.cast_zero))
    (mapAlgHom_polynomialLaurentSumAlgEquiv p)
  simpa only [coeff_mapAlgHom, MvPolynomial.coeff_toLaurent, coeff_coeff_sumAlgEquiv] using h

/-- Regrouping an ordinary polynomial through the mixed Laurent ring agrees with polynomial
regrouping followed by the inclusion into the Laurent ring of the left variables. -/
@[simp]
theorem polynomialLaurentSumAlgEquiv_toPartiallyLaurent (p : MvPolynomial (K ⊕ J) R) :
    polynomialLaurentSumAlgEquiv R K J (toPartiallyLaurent p) =
      MvPolynomial.toLaurent (MvPolynomial.sumAlgEquiv R K J p) := by
  have h :
      (polynomialLaurentSumAlgEquiv R K J).toAlgHom.comp toPartiallyLaurent =
        (MvPolynomial.toLaurent.restrictScalars R).comp
          (MvPolynomial.sumAlgEquiv R K J).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    have hinj : Function.Injective
        (mapAlgHom (K →₀ ℤ) (MvPolynomial.toLaurent (R := R) (K := J))) :=
      AddMonoidAlgebra.mapRingHom_injective MvPolynomial.toLaurent_injective
    apply hinj
    cases i with
    | inl i => simp [X_def, ← AddMonoidAlgebra.one_def]
    | inr j => simp
  exact DFunLike.congr_fun h p

/-- Inverse regrouping of an ordinary polynomial included in the mixed Laurent ring recovers
the original polynomial in the partially Laurent subalgebra. -/
@[simp]
theorem polynomialLaurentSumAlgEquiv_symm_toLaurent_sumAlgEquiv (p : MvPolynomial (K ⊕ J) R) :
    (polynomialLaurentSumAlgEquiv R K J).symm
        (MvPolynomial.toLaurent (MvPolynomial.sumAlgEquiv R K J p)) =
      toPartiallyLaurent p := by
  rw [AlgEquiv.symm_apply_eq, polynomialLaurentSumAlgEquiv_toPartiallyLaurent]

section SpecializeCoeff

/-- Specialize the second block of variables of a Laurent polynomial `R[x_i^{±1}, u_j^{±1}]`
into `R[P][x_i^{±1}]` by mapping `Sum.inl i` to `unitX i` and `Sum.inr j` to
`MonoidAlgebra.of R P (y j)`. -/
noncomputable def specializeCoeff {P : Type*} [CommGroup P] (y : J → P) :
    LaurentRing R (K ⊕ J) →ₐ[R] LaurentRing (MonoidAlgebra R P) K :=
  aeval (R := R) (Sum.elim unitX fun j ↦
    Units.map (algebraMap (MonoidAlgebra R P) (LaurentRing (MonoidAlgebra R P) K)).toMonoidHom
      ((MonoidAlgebra.of R P).toHomUnits (y j)))

/-- `specializeCoeff` fixes the first-block Laurent variables `Sum.inl i`. -/
@[simp]
theorem specializeCoeff_X_inl {P : Type*} [CommGroup P] (y : J → P) (i : K) :
    specializeCoeff (R := R) (K := K) y (X (Sum.inl i)) = X i := by
  simp [specializeCoeff]

/-- `specializeCoeff` sends each second-block variable `Sum.inr j` to the group-ring element
`MonoidAlgebra.of R P (y j)`. -/
@[simp]
theorem specializeCoeff_X_inr {P : Type*} [CommGroup P] (y : J → P) (j : J) :
    specializeCoeff (R := R) (K := K) y (X (Sum.inr j)) =
      algebraMap (MonoidAlgebra R P) (LaurentRing (MonoidAlgebra R P) K)
        (MonoidAlgebra.of R P (y j)) := by
  simp [specializeCoeff]

/-- Coefficientwise group-ring maps commute with `specializeCoeff`. -/
@[simp]
theorem mapRingHom_specializeCoeff {P Q : Type*} [CommGroup P] [CommGroup Q]
    (φ : P →* Q) (y : J → P) (p : LaurentRing R (K ⊕ J)) :
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (MonoidAlgebra.mapDomainRingHom R φ)
        (specializeCoeff (R := R) (K := K) y p) =
      specializeCoeff (R := R) (K := K) (φ ∘ y) p := by
  let F : LaurentRing (MonoidAlgebra R P) K →ₐ[R] LaurentRing (MonoidAlgebra R Q) K :=
    AddMonoidAlgebra.mapAlgHom (K →₀ ℤ) (MonoidAlgebra.mapDomainAlgHom R R φ)
  have hF (x) : F x =
      AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (MonoidAlgebra.mapDomainRingHom R φ) x :=
    DFunLike.congr_fun (AddMonoidAlgebra.toRingHom_mapAlgHom (K →₀ ℤ)
      (MonoidAlgebra.mapDomainAlgHom R R φ)) x
  have hcomp : F.comp (specializeCoeff (R := R) (K := K) y) =
      specializeCoeff (R := R) (K := K) (φ ∘ y) := by
    apply LaurentRing.algHom_ext
    rintro (i | j)
    · rw [AlgHom.comp_apply, specializeCoeff_X_inl, specializeCoeff_X_inl]
      simp [F, X_def]
    · rw [AlgHom.comp_apply, specializeCoeff_X_inr, specializeCoeff_X_inr, Function.comp_apply,
        hF, ← RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_comp_algebraMap, RingHom.comp_apply]
      simp [MonoidAlgebra.of_apply]
  simpa only [AlgHom.comp_apply, hF] using AlgHom.congr_fun hcomp p

end SpecializeCoeff

end TauCeti.LaurentRing
