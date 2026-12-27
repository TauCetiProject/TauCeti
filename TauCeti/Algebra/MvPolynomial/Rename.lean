/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Data.Finsupp.Fin
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Variables
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.Filter

/-!
# Renaming variables, and discarding the ones outside the range

Renaming the variables of a multivariable polynomial along an equivalence `e : σ ≃ τ` is a
ring equivalence. Mathlib's `RingHomInvPair.of_ringEquiv` and
`RingHomInvPair.of_ringEquiv_symm` are deliberately not instances, so this file registers them
for `MvPolynomial.renameEquiv`. This lets semilinear equivalences over variable renaming be used
and inverted without requiring downstream local instances.

Injective variable renaming reindexes the native coefficient vector along the induced embedding
of exponent vectors.

Along an injective renaming `f : σ → τ`, Mathlib's `MvPolynomial.killCompl` sets the variables
outside the range of `f` to zero. When exactly one variable `X a` is discarded, the polynomials
it kills are exactly the multiples of `X a`, and the monomial remainder modulo `X a` agrees with
discarding `X a` and renaming back.

## Main definitions

* `TauCeti.renameRingHomInvPair`: variable renaming and its inverse form a `RingHomInvPair`.
* `TauCeti.renameRingHomInvPairSymm`: the same inverse pair in the reverse direction.

## Main results

* `IsRegular.rename_equiv`: equivalence renaming preserves regular polynomials.
* `MvPolynomial.coeff_rename_eq_embDomain`: injective renaming embeds the coefficient vector
  along the induced map of exponents.
* `MvPolynomial.rename_swap_monomial_of_eq`: transposing two variables with equal exponents fixes
  a monomial.
* `MvPolynomial.isSumSq_rename_iff`: along an injective renaming, a polynomial is a sum of squares
  exactly when its renaming is.
* `MvPolynomial.killCompl_X`: `killCompl` sends the variable `X (f i)` back to `X i`.
* `MvPolynomial.killCompl_X_of_notMem_range`: a variable outside the range of an injective
  renaming is killed by `killCompl`.
* `MvPolynomial.aeval_snoc_X_zero_eq_killCompl`: setting the last of `n + 1` variables to zero is
  `killCompl` along `Fin.castSucc`.
* `MvPolynomial.killCompl_castSucc_rename_rev`: discarding the last variable after reversing the
  order of the variables `Fin (n + 1)` is discarding the first variable and then reversing.
* `MvPolynomial.killCompl_castLE_eq_of_aeval_snoc_zero`: a family compatible under setting the
  last variable to zero is compatible under discarding all but the first `d` variables.
* `MvPolynomial.eq_of_aeval_snoc_zero_of_eq`: two such families that agree in one alphabet, and
  whose agreement propagates to larger alphabets, are equal.
* `MvPolynomial.killCompl_expand`, `MvPolynomial.aeval_snoc_zero_expand`: for `n ≠ 0`, discarding
  variables, in particular setting the last variable to zero, commutes with the substitution
  `x_i ↦ x_iⁿ` of `MvPolynomial.expand n`.
* `MvPolynomial.aeval_snoc_zero_map`: setting the last variable to zero commutes with changing
  coefficients.
* `MvPolynomial.killCompl_eq_zero_iff_X_dvd`: when the range of the renaming is the complement of
  a single variable `X a`, discarding that variable kills exactly the multiples of `X a`.
* `MvPolynomial.modMonomial_single_one_eq_rename_killCompl`: when the range of the renaming is the
  complement of a single variable `X a`, the remainder modulo `X a` is `rename f (p.killCompl hf)`.
* `MvPolynomial.killCompl_monomial_of_apply_zero`: discarding coordinate `0` from a monomial whose
  `0`-th exponent is zero drops coordinate `0`.
* `MvPolynomial.linearCombination_rename_eq_of_comp`: relates `Finsupp.linearCombination` on the
  support of `rename τ P` to that on the support of `P` when `b ∘ τ = a`.
* `MvPolynomial.apply_eval₂_intCastRingHom_of_comp_eq`: a ring homomorphism moving the points
  along a map of indices carries the value of an integral polynomial to that of its renaming.
* `MvPolynomial.second_mem_of_coeff_prod_rename_ne_zero`: a product of polynomials renamed into
  disjoint variable blocks `(·, s)` for `s ∈ S` is supported on exponents whose second coordinates
  lie in `S`.
* `MvPolynomial.coeff_prod_rename_mapDomain`: extracting the coefficient of a sum of disjoint
  block-exponents from such a product factors as the product of the individual coefficients.
* `Polynomial.map_eval_map_rename`: for a polynomial family with coefficients in `MvPolynomial`,
  specializing after renaming the parameters along `f` is specializing at the composite point.
-/

public section

/-- Renaming variables by an equivalence preserves regular polynomials. -/
theorem IsRegular.rename_equiv {σ τ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} (hp : IsRegular p) (e : σ ≃ τ) :
    IsRegular (MvPolynomial.rename e p) := by
  suffices h : IsLeftRegular (MvPolynomial.rename e p) from
    ⟨h, h.right_of_commute (Commute.all _)⟩
  intro a b hab
  apply MvPolynomial.rename_injective e.symm e.symm.injective
  apply hp.left
  simpa only [map_mul, MvPolynomial.rename_rename, Equiv.symm_comp_self,
    MvPolynomial.rename_id_apply] using congrArg (MvPolynomial.rename e.symm) hab

namespace MvPolynomial

variable {R σ τ : Type*} [CommSemiring R]

/-- A monomial whose exponents of `xᵢ` and `xⱼ` agree is fixed by their transposition. -/
@[simp]
theorem rename_swap_monomial_of_eq [DecidableEq σ] {i j : σ} (d : σ →₀ ℕ) (r : R)
    (hd : d i = d j) : rename (Equiv.swap i j) (monomial d r) = monomial d r := by
  rw [rename_monomial]
  apply congrArg (fun e : σ →₀ ℕ ↦ monomial e r)
  ext l
  simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
  exact Equiv.apply_swap_eq_self (v := ⇑d) hd l

/-- Injective variable renaming reindexes the native coefficient vector by the induced
embedding of exponent vectors. -/
theorem coeff_rename_eq_embDomain (p : MvPolynomial σ R) {f : σ → τ}
    (hf : Function.Injective f) :
    AddMonoidAlgebra.coeff (rename f p) =
      (AddMonoidAlgebra.coeff p).embDomain
        ⟨Finsupp.mapDomain f, Finsupp.mapDomain_injective hf⟩ := by
  classical
  let e : (σ →₀ ℕ) ↪ (τ →₀ ℕ) :=
    ⟨Finsupp.mapDomain f, Finsupp.mapDomain_injective hf⟩
  ext d
  by_cases hd : ∃ a, e a = d
  · obtain ⟨a, rfl⟩ := hd
    rw [Finsupp.embDomain_apply_self]
    -- Since `MvPolynomial` abbreviates `AddMonoidAlgebra`, `.coeff` is its native coefficient
    -- evaluation, and `e a` reduces to `a.mapDomain f`. Expose this form to apply
    -- `coeff_rename_embDomain`.
    change (rename f p).coeff (a.mapDomain f) = p.coeff a
    simpa only [Finsupp.embDomain_eq_mapDomain, Function.Embedding.coeFn_mk] using
      coeff_rename_embDomain ⟨f, hf⟩ p a
  · rw [Finsupp.embDomain_of_notMem_range e _ d hd]
    exact coeff_rename_eq_zero f p d (fun a ha ↦ (hd ⟨a, ha⟩).elim)

/-- Discarding variable `0` from a monomial whose `0`-th exponent vanishes drops coordinate `0` from
its exponent vector. -/
theorem killCompl_monomial_of_apply_zero {n : ℕ} {α : Fin (n + 1) →₀ ℕ} (hα : α 0 = 0) {c : R} :
    (monomial α c).killCompl (Fin.succ_injective n) = monomial α.tail c := by
  conv_lhs => rw [← Finsupp.cons_zero_tail hα, ← Finsupp.mapDomain_finSucc,
    killCompl_monomial_mapDomain]

variable {σ τ R : Type*} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f) {a : τ}

/-- Along an injective renaming of the variables, a polynomial is a sum of squares exactly when its
renaming is. -/
@[simp]
theorem isSumSq_rename_iff (hf : Function.Injective f) {p : MvPolynomial σ R} :
    IsSumSq (rename f p) ↔ IsSumSq p :=
  -- `killCompl hf` is a left inverse of the renaming, and ring homomorphisms map sums of squares
  -- to sums of squares.
  ⟨fun h ↦ by simpa using h.map (killCompl hf), fun h ↦ h.map (rename f)⟩

/-- `killCompl` sends the image of a variable under an injective renaming back to that variable. -/
@[simp]
theorem killCompl_X (i : σ) : killCompl (R := R) hf (X (f i)) = X i := by
  rw [← rename_X f i, killCompl_rename_app]

/-- A variable outside the range of an injective renaming is killed by `killCompl`. -/
@[simp]
theorem killCompl_X_of_notMem_range (ha : a ∉ Set.range f) :
    killCompl (R := R) hf (X a) = 0 := by
  rw [X]
  exact killCompl_monomial_eq_zero_of_notMem_range hf (s := Finsupp.single a 1) 1
    (a := a) (by simp) ha

/-- **Setting the last variable to zero is discarding it**: evaluating the variables of
`Fin (n + 1)` at `X 0, …, X (n - 1), 0` is `MvPolynomial.killCompl` along `Fin.castSucc`, so its
coefficients are read off by `MvPolynomial.coeff_killCompl`. -/
theorem aeval_snoc_X_zero_eq_killCompl (n : ℕ) :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0) =
      killCompl (R := R) (Fin.castSucc_injective n) := by
  refine algHom_ext fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    rw [aeval_X, Fin.snoc_last, killCompl_X_of_notMem_range]
    rintro ⟨j, hj⟩
    exact Fin.castSucc_ne_last j hj
  | cast j =>
    rw [aeval_X, Fin.snoc_castSucc, killCompl_X]

/-- **Discarding the last variable after reversing the variables**: for `p` in the variables
`Fin (n + 1)`, discarding the last variable of `rename Fin.rev p` gives the reversal of `p` with
its first variable discarded. -/
theorem killCompl_castSucc_rename_rev (n : ℕ) (p : MvPolynomial (Fin (n + 1)) R) :
    killCompl (Fin.castSucc_injective n) (rename Fin.rev p) =
      rename Fin.rev (killCompl (Fin.succ_injective n) p) := by
  have h : (killCompl (R := R) (Fin.castSucc_injective n)).comp (rename Fin.rev) =
      (rename Fin.rev).comp (killCompl (Fin.succ_injective n)) :=
    algHom_ext fun i => by
      induction i using Fin.cases with
      | zero =>
        rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, Fin.rev_zero,
          killCompl_X_of_notMem_range _ fun ⟨j, hj⟩ => Fin.castSucc_ne_last j hj,
          killCompl_X_of_notMem_range _ fun ⟨j, hj⟩ => Fin.succ_ne_zero j hj, map_zero]
      | succ j =>
        rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, Fin.rev_succ, killCompl_X,
          killCompl_X, rename_X]
  exact AlgHom.congr_fun h p

/-- **Compatible families along the inclusions of alphabets**: if a family of polynomials `p d` in
the alphabets `Fin d` is compatible under setting the last variable to zero, then discarding all
but the first `d` of `e ≥ d` variables turns `p e` into `p d`. -/
theorem killCompl_castLE_eq_of_aeval_snoc_zero {p : ∀ d : ℕ, MvPolynomial (Fin d) R}
    (hp : ∀ d, aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (p (d + 1)) = p d)
    {d e : ℕ} (h : d ≤ e) : killCompl (Fin.castLE_injective h) (p e) = p d := by
  induction e, h using Nat.le_induction with
  | base =>
    ext s
    rw [coeff_killCompl, Fin.castLE_rfl, Finsupp.mapDomain_id]
  | succ e hde ih =>
    rw [← ih, ← hp e, aeval_snoc_X_zero_eq_killCompl]
    have hcomp : Fin.castSucc ∘ Fin.castLE hde = Fin.castLE (hde.trans e.le_succ) :=
      funext fun i => Fin.ext (by simp)
    ext s
    rw [coeff_killCompl, coeff_killCompl, coeff_killCompl, ← Finsupp.mapDomain_comp, hcomp]

/-- **Compatible families agreeing in one alphabet agree everywhere**, as soon as agreement
propagates upwards: if two families of polynomials in the alphabets `Fin e` are compatible under
setting the last variable to zero and agree in `d` variables, and agreement in `e ≥ d` variables
implies agreement in `e + 1` variables, then the two families are equal. Below `d` this is
`MvPolynomial.killCompl_castLE_eq_of_aeval_snoc_zero`. -/
theorem eq_of_aeval_snoc_zero_of_eq {p q : ∀ e : ℕ, MvPolynomial (Fin e) R}
    (hp : ∀ e, aeval (Fin.snoc (X : Fin e → MvPolynomial (Fin e) R) 0) (p (e + 1)) = p e)
    (hq : ∀ e, aeval (Fin.snoc (X : Fin e → MvPolynomial (Fin e) R) 0) (q (e + 1)) = q e)
    {d : ℕ} (hstep : ∀ e, d ≤ e → p e = q e → p (e + 1) = q (e + 1)) (h : p d = q d) :
    p = q := by
  funext e
  rcases le_total e d with hed | hde
  · rw [← killCompl_castLE_eq_of_aeval_snoc_zero hp hed,
      ← killCompl_castLE_eq_of_aeval_snoc_zero hq hed, h]
  · induction e, hde using Nat.le_induction with
    | base => exact h
    | succ e hde ih => exact hstep e hde ih

/-- **Discarding variables commutes with `MvPolynomial.expand n`** for `n ≠ 0`: the variables
outside the range of an injective renaming are set to zero, and `0 ^ n = 0`. -/
theorem killCompl_expand (n : ℕ) [NeZero n] (p : MvPolynomial τ R) :
    killCompl hf (expand n p) = expand n (killCompl hf p) := by
  have h : (killCompl hf).comp (expand n) = (expand n).comp (killCompl (R := R) hf) :=
    algHom_ext fun i => by
      by_cases hi : i ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hi
        rw [AlgHom.comp_apply, AlgHom.comp_apply, expand_X, map_pow, killCompl_X, expand_X]
      · simp [killCompl_X_of_notMem_range hf hi, NeZero.ne n]
  exact AlgHom.congr_fun h p

/-- **Setting the last variable to zero commutes with `MvPolynomial.expand n`** for `n ≠ 0`, the
case of `MvPolynomial.killCompl_expand` along `Fin.castSucc`. -/
theorem aeval_snoc_zero_expand (n : ℕ) [NeZero n] {d : ℕ} (p : MvPolynomial (Fin (d + 1)) R) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (expand n p) =
      expand n (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p) := by
  rw [aeval_snoc_X_zero_eq_killCompl, killCompl_expand]

/-- **Setting the last variable to zero commutes with changing coefficients**, the case of
`MvPolynomial.killCompl_map` along `Fin.castSucc`. -/
theorem aeval_snoc_zero_map {S : Type*} [CommSemiring S] (φ : R →+* S) {d : ℕ}
    (p : MvPolynomial (Fin (d + 1)) R) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) S) 0) (p.map φ) =
      (aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p).map φ := by
  rw [aeval_snoc_X_zero_eq_killCompl, aeval_snoc_X_zero_eq_killCompl, killCompl_map]

/-- When the range of an injective renaming is the complement of a single variable `X a`,
discarding the variables outside the range kills exactly the multiples of `X a`. -/
theorem killCompl_eq_zero_iff_X_dvd (ha : Set.range f = {a}ᶜ) (p : MvPolynomial τ R) :
    killCompl hf p = 0 ↔ X a ∣ p := by
  have hna : a ∉ Set.range f := by simp [ha]
  constructor
  · intro h
    rw [X_dvd_iff_modMonomial_eq_zero]
    refine MvPolynomial.ext _ _ fun m => ?_
    rcases Nat.eq_zero_or_pos (m a) with hm | hm
    · -- A monomial avoiding `a` is renamed from a monomial in the source variables.
      have hsub : ↑m.support ⊆ Set.range f := by
        intro x hx
        rw [ha]
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rintro rfl
        exact (Finsupp.mem_support_iff.mp hx) hm
      have hmd : Finsupp.mapDomain f (Finsupp.comapDomain f m hf.injOn) = m :=
        m.mapDomain_comapDomain f hf hsub
      rw [coeff_modMonomial_of_not_le _ (by rw [Finsupp.single_le_iff]; omega), ← hmd,
        ← coeff_killCompl hf, h]
      simp
    · rw [coeff_modMonomial_of_le _ (by rw [Finsupp.single_le_iff]; omega)]
      simp
  · rintro ⟨q, rfl⟩
    rw [map_mul, killCompl_X_of_notMem_range hf hna, zero_mul]

/-- When the range of an injective renaming `f : σ → τ` is the complement of a single variable
`a`, the monomial remainder of `p` modulo `X a` equals `rename f (p.killCompl hf)`. -/
theorem modMonomial_single_one_eq_rename_killCompl (ha : Set.range f = {a}ᶜ)
    (p : MvPolynomial τ R) : p.modMonomial (Finsupp.single a 1) = rename f (p.killCompl hf) := by
  ext γ; by_cases hγ : γ a = 0
  · rw [coeff_modMonomial_of_not_le _ (by simp [Finsupp.single_le_iff, hγ])]
    have hmap := γ.mapDomain_comapDomain f hf fun j hj ↦ by
      rw [ha]; rintro rfl; exact (Finsupp.mem_support_iff.mp hj) hγ
    conv_rhs => rw [← hmap, coeff_rename_mapDomain _ hf, coeff_killCompl, hmap]
  · rw [coeff_modMonomial_of_le _ (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hγ))]
    exact (coeff_rename_eq_zero f _ γ fun u hu ↦
      False.elim (hγ (hu ▸ Finsupp.mapDomain_of_notMem_range u a (by simp [ha])))).symm

/-- For any monomial `w` in the support of `rename τ P`, if `b ∘ τ = a`, then `w` has the same
`b`-linear combination as some monomial `u` in the support of `P` under `a`. -/
theorem linearCombination_rename_eq_of_comp {α β R M : Type*}
    [CommSemiring R] [AddCommMonoid M]
    {τ : α → β} {a : α → M} {b : β → M} (hcomp : b ∘ τ = a)
    {P : MvPolynomial α R} {w : β →₀ ℕ} (hw : w ∈ (rename τ P).support) :
    ∃ u ∈ P.support, Finsupp.linearCombination ℕ b w = Finsupp.linearCombination ℕ a u := by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 hw)
  exact ⟨u, mem_support_iff.2 hu, by rw [Finsupp.linearCombination_mapDomain, hcomp]⟩

/-- A ring homomorphism `φ` that moves a family of points along a map of indices,
`φ ∘ x = y ∘ π`, carries the value at `x` of an integral polynomial `Ψ` to the value at `y` of `Ψ`
renamed along `π`. -/
theorem apply_eval₂_intCastRingHom_of_comp_eq {ι κ L L' : Type*} [CommRing L] [CommRing L']
    (Ψ : MvPolynomial ι ℤ) (φ : L →+* L') {x : ι → L} {y : κ → L'} {π : ι → κ}
    (h : ⇑φ ∘ x = y ∘ π) :
    φ (eval₂ (Int.castRingHom L) x Ψ) = eval₂ (Int.castRingHom L') y (rename π Ψ) := by
  rw [hom_eval₂, eval₂_rename, ← h, RingHom.ext_int (φ.comp _) (Int.castRingHom L')]
  rfl

/-- A product of polynomials renamed into disjoint variable blocks `(·, s)` for `s ∈ S` is
supported on exponents whose second coordinates lie in `S`. -/
theorem second_mem_of_coeff_prod_rename_ne_zero {ι κ R : Type*} [CommSemiring R]
    (S : Finset κ) (p : κ → MvPolynomial ι R) {v : ι × κ →₀ ℕ}
    (hv : (∏ s ∈ S, rename (fun b : ι ↦ (b, s)) (p s)).coeff v ≠ 0)
    {x : ι × κ} (hx : x ∈ v.support) : x.2 ∈ S := by
  classical
  have hvar : x ∈ (∏ s ∈ S, rename (fun b : ι ↦ (b, s)) (p s)).vars :=
    support_subset_vars_of_mem_support (mem_support_iff.mpr hv) hx
  obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp (vars_prod (s := S) _ hvar)
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hxs)
  exact hs

/-- Extracting the coefficient of a sum of disjoint block-exponents from a product of polynomials
renamed into disjoint variable blocks `(·, s)` factors as the product of the individual
coefficients. -/
theorem coeff_prod_rename_mapDomain {ι κ R : Type*} [CommSemiring R]
    (S : Finset κ) (p : κ → MvPolynomial ι R) (d : κ → (ι →₀ ℕ)) :
    (∏ s ∈ S, rename (fun b : ι ↦ (b, s)) (p s)).coeff
        (∑ s ∈ S, (d s).mapDomain (fun b : ι ↦ (b, s))) =
      ∏ s ∈ S, (p s).coeff (d s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs, Finset.prod_insert hs, ← ih]
    set p₁ : MvPolynomial (ι × κ) R := rename (fun b : ι ↦ (b, s)) (p s)
    set p₂ : MvPolynomial (ι × κ) R := ∏ t ∈ S, rename (fun b : ι ↦ (b, t)) (p t)
    set u₁ : ι × κ →₀ ℕ := (d s).mapDomain (fun b : ι ↦ (b, s))
    set u₂ : ι × κ →₀ ℕ := ∑ t ∈ S, (d t).mapDomain (fun b : ι ↦ (b, t))
    have hdisj : Disjoint {x : ι × κ | x.2 = s} {x : ι × κ | x.2 ∈ S} :=
      Set.disjoint_left.mpr fun x (hxs : x.2 = s) (hxS : x.2 ∈ S) ↦ hs (hxs ▸ hxS)
    have hu₁ : ↑u₁.support ⊆ {x : ι × κ | x.2 = s} := fun x hx ↦ by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
      rfl
    have hu₂ : ↑u₂.support ⊆ {x : ι × κ | x.2 ∈ S} := fun x hx ↦ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff, _root_.sum_apply] at hx
      obtain ⟨t, ht, hxt⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hxt))
      exact ht
    have huniq : UniqueAdd p₁.support p₂.support u₁ u₂ := fun v₁ v₂ hv₁ hv₂ hsum ↦ by
      have h1 : ↑v₁.support ⊆ {x : ι × κ | x.2 = s} := fun x hx ↦
        Finset.mem_singleton.mp (second_mem_of_coeff_prod_rename_ne_zero {s} p
          (by simpa [p₁] using mem_support_iff.mp hv₁) hx)
      have h2 : ↑v₂.support ⊆ {x : ι × κ | x.2 ∈ S} := fun x hx ↦
        second_mem_of_coeff_prod_rename_ne_zero S p (mem_support_iff.mp hv₂) hx
      exact Prod.mk.inj (Finsupp.injOn_add_of_disjoint hdisj ⟨h1, h2⟩ ⟨hu₁, hu₂⟩ hsum)
    rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd huniq,
      coeff_rename_mapDomain _ (Prod.mk_left_injective s)]

end MvPolynomial

namespace Polynomial

/-- Renaming the parameters of a polynomial family `P : (MvPolynomial σ R)[X]` along `f` and then
specializing them at `y` is specializing `P` at `y ∘ f`. -/
theorem map_eval_map_rename {σ τ R : Type*} [CommSemiring R] (f : σ → τ)
    (P : (MvPolynomial σ R)[X]) (y : τ → R) :
    (P.map (MvPolynomial.rename (R := R) f).toRingHom).map (MvPolynomial.eval y) =
      P.map (MvPolynomial.eval (y ∘ f)) := by
  rw [Polynomial.map_map]
  congr 1
  ext <;> simp

end Polynomial

namespace TauCeti

variable {σ τ : Type*} (R : Type*) [CommSemiring R]

/-- A polynomial variable-renaming ring equivalence and its inverse form a
`RingHomInvPair`. -/
noncomputable instance renameRingHomInvPair (e : σ ≃ τ) :
    RingHomInvPair
      ((MvPolynomial.renameEquiv R e).toRingEquiv :
        MvPolynomial σ R →+* MvPolynomial τ R)
      ((MvPolynomial.renameEquiv R e).toRingEquiv.symm :
        MvPolynomial τ R →+* MvPolynomial σ R) :=
  RingHomInvPair.of_ringEquiv (MvPolynomial.renameEquiv R e).toRingEquiv

/-- The inverse polynomial variable-renaming ring equivalence and the forward equivalence form a
`RingHomInvPair`. -/
noncomputable instance renameRingHomInvPairSymm (e : σ ≃ τ) :
    RingHomInvPair
      ((MvPolynomial.renameEquiv R e).toRingEquiv.symm :
        MvPolynomial τ R →+* MvPolynomial σ R)
      ((MvPolynomial.renameEquiv R e).toRingEquiv :
        MvPolynomial σ R →+* MvPolynomial τ R) :=
  RingHomInvPair.of_ringEquiv_symm (MvPolynomial.renameEquiv R e).toRingEquiv

end TauCeti
