/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.MapDomain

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
* `MvPolynomial.killCompl_X_of_notMem_range`: a variable outside the range of an injective
  renaming is killed by `killCompl`.
* `MvPolynomial.aeval_snoc_X_zero_eq_killCompl`: setting the last of `n + 1` variables to zero is
  `killCompl` along `Fin.castSucc`.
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
* `MvPolynomial.coeff_prod_rename`: the `m`-th coefficient of a finite product of polynomials
  in disjoint variable blocks `Σ τ : Φ, σ τ` is the product of the factor coefficients at the
  corresponding slices of `m`.
* `MvPolynomial.exists_int_dual_coeffs_prod_rename`: finite integer dual functionals on monomial
  coefficients of factorwise polynomial families multiply to dual functionals for their disjoint
  renamed products.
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
    rw [aeval_X, Fin.snoc_castSucc, ← rename_X Fin.castSucc j, killCompl_rename_app]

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

/-- The `m`-th coefficient of a finite product of polynomials in disjoint variable blocks indexed
by `Φ` is the product of the factor coefficients at the slices of `m`. -/
theorem coeff_prod_rename {R Φ : Type*} [CommSemiring R] [Fintype Φ] {σ : Φ → Type*}
    (p : ∀ τ, MvPolynomial (σ τ) R) (m : (Σ τ, σ τ) →₀ ℕ) :
    (∏ τ : Φ, rename (Sigma.mk τ) (p τ)).coeff m =
      ∏ τ : Φ, (p τ).coeff (Finsupp.sigmaFinsuppEquivPiFinsupp m τ) := by
  classical
  have hprod : ∏ τ : Φ, rename (Sigma.mk τ) (p τ) =
      ∑ d ∈ Fintype.piFinset fun τ ↦ (p τ).support,
        monomial (Finsupp.sigmaFinsuppEquivPiFinsupp.symm d) (∏ τ : Φ, (p τ).coeff (d τ)) := by
    calc ∏ τ : Φ, rename (Sigma.mk τ) (p τ)
        = ∏ τ : Φ, ∑ d ∈ (p τ).support,
            monomial (Finsupp.mapDomain (Sigma.mk τ) d) ((p τ).coeff d) := by
          refine Finset.prod_congr rfl fun τ _ ↦ ?_
          conv_lhs => rw [(p τ).as_sum]
          rw [map_sum]
          exact Finset.sum_congr rfl fun d _ ↦ rename_monomial _ _ _
      _ = ∑ d ∈ Fintype.piFinset fun τ ↦ (p τ).support,
            ∏ τ : Φ, monomial (Finsupp.mapDomain (Sigma.mk τ) (d τ)) ((p τ).coeff (d τ)) :=
          Finset.prod_univ_sum _ _
      _ = _ := Finset.sum_congr rfl fun d _ ↦ by
          rw [← monomial_sum_prod, ← Finsupp.sigmaFinsuppEquivPiFinsupp_symm_eq_sum_mapDomain]
  rw [hprod, coeff_sum]
  simp_rw [coeff_monomial, Equiv.symm_apply_eq]
  by_cases hm : Finsupp.sigmaFinsuppEquivPiFinsupp m ∈ Fintype.piFinset fun τ ↦ (p τ).support
  · rw [Finset.sum_eq_single (Finsupp.sigmaFinsuppEquivPiFinsupp m)]
    · simp
    · intro d _ hd; simp [hd]
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero fun d hd ↦ by simp [ne_of_mem_of_not_mem hd hm]]
    rw [Fintype.mem_piFinset, not_forall] at hm
    obtain ⟨τ, hτ⟩ := hm
    exact (Finset.prod_eq_zero (Finset.mem_univ τ) (notMem_support_iff.mp hτ)).symm

/-- If each factor family `f τ : ι τ → MvPolynomial (σ τ) ℤ` admits finite integer dual functionals
on monomial coefficients, then the product family `U ↦ ∏ τ, rename (Sigma.mk τ) (f τ (U τ))` also
admits finite integer dual functionals on monomial coefficients. -/
theorem exists_int_dual_coeffs_prod_rename {Φ : Type*} [Fintype Φ] {ι σ : Φ → Type*}
    (f : ∀ τ, ι τ → MvPolynomial (σ τ) ℤ) [∀ τ, DecidableEq (ι τ)] [DecidableEq (∀ τ, ι τ)]
    (hf : ∀ τ : Φ, ∃ (Sτ : Finset (σ τ →₀ ℕ)) (cτ : ι τ → (σ τ →₀ ℕ) → ℤ),
      ∀ t u : ι τ, ∑ m ∈ Sτ, cτ t m * (f τ u).coeff m = if t = u then 1 else 0) :
    ∃ (S : Finset ((Σ τ : Φ, σ τ) →₀ ℕ)) (c : (∀ τ, ι τ) → ((Σ τ : Φ, σ τ) →₀ ℕ) → ℤ),
      ∀ T U : ∀ τ, ι τ,
        ∑ m ∈ S, c T m * (∏ τ : Φ, rename (Sigma.mk τ) (f τ (U τ))).coeff m =
          if T = U then 1 else 0 := by
  classical
  choose Sτ cτ hcτ using hf
  refine ⟨(Fintype.piFinset Sτ).image Finsupp.sigmaFinsuppEquivPiFinsupp.symm,
    fun T m ↦ ∏ τ : Φ, cτ τ (T τ) (Finsupp.sigmaFinsuppEquivPiFinsupp m τ), fun T U ↦ ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Finsupp.sigmaFinsuppEquivPiFinsupp.symm.injective h)]
  have hterm (d : ∀ τ : Φ, σ τ →₀ ℕ) :
      (∏ τ : Φ, cτ τ (T τ) (Finsupp.sigmaFinsuppEquivPiFinsupp
          (Finsupp.sigmaFinsuppEquivPiFinsupp.symm d) τ)) *
        (∏ τ : Φ, rename (Sigma.mk τ) (f τ (U τ))).coeff
          (Finsupp.sigmaFinsuppEquivPiFinsupp.symm d) =
      ∏ τ : Φ, cτ τ (T τ) (d τ) * (f τ (U τ)).coeff (d τ) := by
    rw [coeff_prod_rename, Equiv.apply_symm_apply, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Finset.prod_univ_sum Sτ (fun τ m ↦ cτ τ (T τ) m * (f τ (U τ)).coeff m)]
  simp_rw [hcτ, Finset.prod_boole]
  by_cases hTU : T = U
  · subst hTU; simp
  · have hne : ¬ ∀ τ : Φ, T τ = U τ := fun h ↦ hTU (funext h)
    simp [hTU, hne]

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
