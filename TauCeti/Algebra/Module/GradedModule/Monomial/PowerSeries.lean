/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Module.GradedModule.Monomial.Finsupp
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Monomial gradings of products of power series modules

For an index type `σ` and a degree `deg x k` of each chain `U ^ k x`, the free `R[U]`-module
`σ →₀ R[U]` is graded over `R` by `TauCeti.monomialGrading`, in which `U ^ k x` has degree
`deg x k`. Its completion `σ → R⟦U⟧`, the product over `σ` of copies of `R⟦U⟧`, is the carrier
of completed Floer-type complexes over `𝔽₂⟦U⟧`. It is not the direct sum of the spans of the
chains `U ^ k x` of each degree, since a completed chain may have infinitely many nonzero terms
`U ^ k x`, of infinitely many degrees. Instead it is their direct **product**.

The degree-`a` piece `TauCeti.completedMonomialGradedPiece R deg a` consists of the completed
chains all of whose terms `U ^ k x` have degree `deg x k = a`. The degree-`a` component
`TauCeti.completedMonomialComponent R deg a c` of a completed chain `c` keeps the terms of `c` of
degree `a` and drops the others. A completed chain is determined by its components
(`TauCeti.ext_completedMonomialComponent`), and any family of homogeneous completed chains, one in
each degree, is the family of components of a single completed chain. Together these give the
decomposition `σ → R⟦U⟧ ≃ Π a, completedMonomialGradedPiece R deg a`
(`TauCeti.completedMonomialEquivPi`).

The completed differentials of Floer-type complexes are given by polynomial coefficients
`coef x y ∈ R[U]` which, for each `y`, vanish for all but finitely many `x`:
`(f c) y = ∑ᶠ x, coef x y * c x`. When each term `U ^ j` of `coef x y` raises the degree by `d`,
in that `U ^ k x ↦ U ^ (k + j) y` has `deg y (k + j) = deg x k + d`, such a map commutes with taking
components, shifting the degree by `d`
(`TauCeti.completedMonomialComponent_add_apply_eq_apply_completedMonomialComponent`, which also
covers maps from the completed chains on `σ` to those on another set of generators, such as the
completed triangle maps of Heegaard triples), and so it is homogeneous of degree `d`
(`TauCeti.isHomogeneous_completedMonomialGradedPiece`). This is the completed counterpart of
`TauCeti.isHomogeneous_monomialGradedPiece`.

When only finitely many chains `U ^ k x` have degree `a`, a completed chain of degree `a` has only
finitely many nonzero terms, so it is a polynomial chain read in the completion
(`TauCeti.exists_mem_monomialGradedPiece_coe_eq`); reading coefficients as power series is then an
equivalence between the polynomial and the completed chains of degree `a`
(`TauCeti.monomialGradedPieceEquivCompleted`). The degree-`a` component of a polynomial
chain for the monomial grading is its completed degree-`a` component
(`TauCeti.coe_decompose_monomialGrading`). These compare the homology of a completed complex with
that of its polynomial version degree by degree.

## Main definitions

* `TauCeti.completedMonomialGradedPiece`: the completed chains all of whose terms have a given
  degree.
* `TauCeti.completedMonomialComponent`: the homogeneous component of a given degree.
* `TauCeti.completedMonomialEquivPi`: the completed chains are the product of their pieces.
* `TauCeti.monomialGradedPieceEquivCompleted`: the polynomial and completed chains of a degree with
  finitely many monomials agree.

## Main results

* `TauCeti.mem_completedMonomialGradedPiece_iff`: a completed chain has degree `a` exactly when
  each of its terms `U ^ k x` has degree `a`.
* `TauCeti.ext_completedMonomialComponent`: a completed chain is determined by its components.
* `TauCeti.coe_polynomial_finsupp_injective`: a polynomial chain is determined by its image in
  the completion.
* `TauCeti.coe_mem_completedMonomialGradedPiece_iff`: a polynomial chain has the same degree in
  the completion.
* `TauCeti.exists_mem_monomialGradedPiece_coe_eq`: a completed chain of a degree with finitely
  many monomials is polynomial.
* `TauCeti.coe_decompose_monomialGrading`: components commute with the coefficient change.
* `TauCeti.X_smul_mem_completedMonomialGradedPiece`: `U` has degree `-d` when it lowers the degree
  of every chain `U ^ k x` by `d`, and `TauCeti.completedMonomialComponent_sub_X_smul`: it then
  moves the degree-`a` component to the degree-`(a - d)` component.
* `TauCeti.completedMonomialComponent_add_apply_eq_apply_completedMonomialComponent`,
  `TauCeti.isHomogeneous_completedMonomialGradedPiece`: a map given by locally finite polynomial
  coefficients that raise the degree by `d` commutes with components and is homogeneous of
  degree `d`.

## References

* I. Zemke, *The equivalence of lattice and Heegaard Floer homology*,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962), §2.3 (completed complexes over
  `𝔽⟦U⟧` as direct products over their generators).
-/

public section

open PowerSeries

namespace TauCeti

variable (R : Type*) [Semiring R] {σ ι : Type*} (deg : σ → ℕ → ι)

/-- The degree-`a` piece of the completed chains `σ → R⟦U⟧`, for a degree `deg x k` of each chain
`U ^ k x`: the completed chains all of whose terms `U ^ k x` with nonzero coefficient have
`deg x k = a`. -/
def completedMonomialGradedPiece (a : ι) : Submodule R (σ → R⟦X⟧) where
  carrier := {c | ∀ x k, coeff k (c x) ≠ 0 → deg x k = a}
  add_mem' {c d} hc hd x k h := by
    rw [Pi.add_apply, map_add] at h
    by_cases hck : coeff k (c x) = 0
    · rw [hck, zero_add] at h
      exact hd x k h
    · exact hc x k hck
  zero_mem' x k h := by simp at h
  smul_mem' r c hc x k h := by
    rw [Pi.smul_apply, coeff_smul, smul_eq_mul] at h
    exact hc x k (right_ne_zero_of_mul h)

variable {R deg}

/-- A completed chain has degree `a` exactly when each of its terms `U ^ k x` has
`deg x k = a`. -/
@[simp]
theorem mem_completedMonomialGradedPiece_iff {a : ι} {c : σ → R⟦X⟧} :
    c ∈ completedMonomialGradedPiece R deg a ↔ ∀ x k, coeff k (c x) ≠ 0 → deg x k = a :=
  Iff.rfl

/-- A polynomial chain has degree `a` in the completion exactly when it has degree `a` for the
monomial grading of `σ →₀ R[U]`. -/
theorem coe_mem_completedMonomialGradedPiece_iff {S : Type*} [CommSemiring S] {a : ι}
    {c : σ →₀ Polynomial S} :
    (fun x => (c x : S⟦X⟧)) ∈ completedMonomialGradedPiece S deg a ↔
      c ∈ monomialGradedPiece S deg a := by
  simp [Polynomial.coeff_coe]

/-- **Completed chains of a degree with finitely many monomials are polynomial.** If only finitely
many chains `U ^ k x` have degree `a`, every completed chain of degree `a` is a polynomial chain of
degree `a`, read in the completion. -/
theorem exists_mem_monomialGradedPiece_coe_eq {S : Type*} [CommSemiring S] {a : ι}
    (hfin : {xk : σ × ℕ | deg xk.1 xk.2 = a}.Finite) {c : σ → S⟦X⟧}
    (hc : c ∈ completedMonomialGradedPiece S deg a) :
    ∃ p ∈ monomialGradedPiece S deg a, (fun x => (p x : S⟦X⟧)) = c := by
  -- Every term of `c` has exponent below `N`, so truncating at `N` keeps all of `c`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ xk ∈ hfin.toFinset, xk.2 < N :=
    ⟨hfin.toFinset.sup Prod.snd + 1, fun xk hxk => Nat.lt_succ_of_le (Finset.le_sup hxk)⟩
  have htrunc (x : σ) : (trunc N (c x) : S⟦X⟧) = c x := by
    ext k
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hk
    · rfl
    · by_contra hne
      exact hk (hN (x, k) (hfin.mem_toFinset.mpr (hc x k (Ne.symm hne))))
  -- Only the generators occurring in a term of degree `a` carry a nonzero truncation.
  have hsupp : (Function.support fun x => trunc N (c x)).Finite := by
    refine (hfin.image Prod.fst).subset fun x hx => ?_
    obtain ⟨k, hk⟩ : ∃ k, coeff k (c x) ≠ 0 := by
      by_contra! h
      exact hx (by simp only [show c x = 0 from PowerSeries.ext h, map_zero])
    exact ⟨(x, k), hc x k hk, rfl⟩
  have hcoe : (fun x => ((Finsupp.ofSupportFinite _ hsupp x : Polynomial S) : S⟦X⟧)) = c :=
    funext fun x => by rw [Finsupp.ofSupportFinite_coe, htrunc]
  exact ⟨_, by rw [← coe_mem_completedMonomialGradedPiece_iff, hcoe]; exact hc, hcoe⟩

/-- Reading the coefficients of a polynomial chain as power series is injective: a polynomial chain
is determined by its image in the completed chains. -/
theorem coe_polynomial_finsupp_injective {S : Type*} [CommSemiring S] :
    Function.Injective fun (p : σ →₀ Polynomial S) (x : σ) => (p x : S⟦X⟧) :=
  fun _ _ h => Finsupp.ext fun x => Polynomial.coe_injective _ (congr_fun h x)

/-- The zero polynomial chain is the zero completed chain. -/
theorem coe_polynomial_finsupp_zero {S : Type*} [CommSemiring S] :
    (fun x => ((0 : σ →₀ Polynomial S) x : S⟦X⟧)) = 0 :=
  funext fun _ => by simp

/-- **The coefficient change identifies the pieces of a degree with finitely many monomials.** If
only finitely many chains `U ^ k x` have degree `a`, reading the coefficients of a polynomial chain
as power series is an `S`-linear equivalence from the polynomial chains of degree `a` onto the
completed chains of degree `a`. -/
noncomputable def monomialGradedPieceEquivCompleted {S : Type*} [CommSemiring S] {a : ι}
    (hfin : {xk : σ × ℕ | deg xk.1 xk.2 = a}.Finite) :
    monomialGradedPiece S deg a ≃ₗ[S] completedMonomialGradedPiece S deg a :=
  LinearEquiv.ofBijective
    ({ toFun c := ⟨fun x => ((c : σ →₀ Polynomial S) x : S⟦X⟧),
          coe_mem_completedMonomialGradedPiece_iff.mpr c.property⟩
       map_add' c d := Subtype.ext <| funext fun x => by simp
       map_smul' r c := Subtype.ext <| funext fun x => by
         simp } :
      monomialGradedPiece S deg a →ₗ[S] completedMonomialGradedPiece S deg a)
    ⟨fun _ _ hcd => Subtype.ext <| coe_polynomial_finsupp_injective (congrArg Subtype.val hcd),
      fun c => by
        obtain ⟨p, hp, hpc⟩ := exists_mem_monomialGradedPiece_coe_eq hfin c.property
        exact ⟨⟨p, hp⟩, Subtype.ext hpc⟩⟩

/-- The equivalence of the pieces reads the coefficients of a polynomial chain as power series. -/
@[simp]
theorem coe_monomialGradedPieceEquivCompleted_apply {S : Type*} [CommSemiring S] {a : ι}
    (hfin : {xk : σ × ℕ | deg xk.1 xk.2 = a}.Finite) (c : monomialGradedPiece S deg a) :
    (monomialGradedPieceEquivCompleted hfin c : σ → S⟦X⟧) =
      fun x => ((c : σ →₀ Polynomial S) x : S⟦X⟧) :=
  (rfl)

/-- **`U` has degree `-d`** on completed chains when multiplying a chain `U ^ k x` by `U` lowers
its degree by `d`. -/
theorem X_smul_mem_completedMonomialGradedPiece [AddGroup ι] {d : ι}
    (hdeg : ∀ x k, deg x (k + 1) = deg x k - d) {a : ι} {c : σ → R⟦X⟧}
    (hc : c ∈ completedMonomialGradedPiece R deg a) :
    (X : R⟦X⟧) • c ∈ completedMonomialGradedPiece R deg (a - d) := by
  rw [mem_completedMonomialGradedPiece_iff] at hc ⊢
  rintro x (_ | k) hk
  · simp at hk
  · rw [Pi.smul_apply, smul_eq_mul, coeff_succ_X_mul] at hk
    rw [hdeg, hc x k hk]

/-! ### Homogeneous components -/

variable (R deg) [DecidableEq ι]

/-- The degree-`a` component of a completed chain: it keeps the terms `U ^ k x` of degree
`deg x k = a` and drops the others. -/
noncomputable def completedMonomialComponent (a : ι) : (σ → R⟦X⟧) →ₗ[R] σ → R⟦X⟧ where
  toFun c x := mk fun k => if deg x k = a then coeff k (c x) else 0
  map_add' c d := by
    funext x
    ext k
    simp only [coeff_mk, Pi.add_apply, map_add]
    split_ifs <;> simp
  map_smul' r c := by
    funext x
    ext k
    simp only [coeff_mk, Pi.smul_apply, coeff_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

variable {R deg}

/-- The coefficients of the degree-`a` component are those of the chain on the terms of degree
`a`, and zero on the others. -/
@[simp]
theorem coeff_completedMonomialComponent_apply (a : ι) (c : σ → R⟦X⟧) (x : σ) (k : ℕ) :
    coeff k (completedMonomialComponent R deg a c x) =
      if deg x k = a then coeff k (c x) else 0 := by
  simp only [completedMonomialComponent, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

/-- The degree-`a` component of a completed chain has degree `a`. -/
theorem completedMonomialComponent_mem (a : ι) (c : σ → R⟦X⟧) :
    completedMonomialComponent R deg a c ∈ completedMonomialGradedPiece R deg a := by
  intro x k hk
  rw [coeff_completedMonomialComponent_apply] at hk
  by_contra h
  simp [h] at hk

/-- A completed chain of degree `a` is its own degree-`a` component. -/
theorem completedMonomialComponent_of_mem {a : ι} {c : σ → R⟦X⟧}
    (hc : c ∈ completedMonomialGradedPiece R deg a) : completedMonomialComponent R deg a c = c := by
  funext x
  ext k
  rw [coeff_completedMonomialComponent_apply]
  split_ifs with h
  · rfl
  · by_contra hk
    exact h (hc x k (Ne.symm hk))

/-- A completed chain of degree `b` has zero component in every degree `a ≠ b`. -/
theorem completedMonomialComponent_of_mem_of_ne {a b : ι} {c : σ → R⟦X⟧}
    (hc : c ∈ completedMonomialGradedPiece R deg b) (hab : b ≠ a) :
    completedMonomialComponent R deg a c = 0 := by
  funext x
  ext k
  rw [coeff_completedMonomialComponent_apply]
  split_ifs with h
  · by_contra hk
    exact hab ((hc x k hk).symm.trans h)
  · rfl

/-- A completed chain is its own degree-`a` component exactly when it has degree `a`. -/
theorem completedMonomialComponent_eq_self_iff {a : ι} {c : σ → R⟦X⟧} :
    completedMonomialComponent R deg a c = c ↔ c ∈ completedMonomialGradedPiece R deg a :=
  ⟨fun h => h ▸ completedMonomialComponent_mem a c, completedMonomialComponent_of_mem⟩

/-- **`U` shifts the components** when multiplying a chain `U ^ k x` by `U` lowers its degree by
`d`: the degree-`(a - d)` component of `U • c` is `U` times the degree-`a` component of `c`. -/
theorem completedMonomialComponent_sub_X_smul [AddGroup ι] {d : ι}
    (hdeg : ∀ x k, deg x (k + 1) = deg x k - d) (a : ι) (c : σ → R⟦X⟧) :
    completedMonomialComponent R deg (a - d) ((X : R⟦X⟧) • c) =
      (X : R⟦X⟧) • completedMonomialComponent R deg a c := by
  funext x
  ext (_ | k)
  · simp
  · simp [coeff_completedMonomialComponent_apply, coeff_succ_X_mul, hdeg]

/-- **Components commute with the coefficient change.** The degree-`a` component of a polynomial
chain for the monomial grading, read in the completion, is the degree-`a` component of the
completed chain. -/
theorem coe_decompose_monomialGrading {S : Type*} [CommSemiring S] (c : σ →₀ Polynomial S) (a : ι) :
    (fun x =>
        ((DirectSum.decompose (monomialGrading S deg).piece c a : σ →₀ Polynomial S) x : S⟦X⟧)) =
      completedMonomialComponent S deg a fun x => (c x : S⟦X⟧) := by
  funext x
  ext k
  rw [Polynomial.coeff_coe, coeff_decompose_monomialGrading, coeff_completedMonomialComponent_apply,
    Polynomial.coeff_coe]

/-- **A completed chain is determined by its homogeneous components.** -/
theorem ext_completedMonomialComponent {c d : σ → R⟦X⟧}
    (h : ∀ a, completedMonomialComponent R deg a c = completedMonomialComponent R deg a d) :
    c = d := by
  funext x
  ext k
  simpa using congr_arg (fun e => coeff k (e x)) (h (deg x k))

/-- The completed chain whose degree-`a` component is `f a`, for every `a`: its coefficient of
`U ^ k x` is that of `f (deg x k)`. -/
private noncomputable def completedMonomialSum (f : ∀ a, completedMonomialGradedPiece R deg a) :
    σ → R⟦X⟧ :=
  fun x => mk fun k => coeff k ((f (deg x k) : σ → R⟦X⟧) x)

private theorem completedMonomialComponent_completedMonomialSum
    (f : ∀ a, completedMonomialGradedPiece R deg a) (a : ι) :
    completedMonomialComponent R deg a (completedMonomialSum f) = f a := by
  funext x
  ext k
  rw [coeff_completedMonomialComponent_apply, completedMonomialSum, coeff_mk]
  split_ifs with h
  · rw [h]
  · by_contra hk
    exact h ((f a).property x k (Ne.symm hk))

variable (R deg) in
/-- **The completed chains are the direct product of their pieces.** A completed chain
corresponds to the family of its homogeneous components, and every family of homogeneous
completed chains, one of each degree, is the family of components of one completed chain. -/
noncomputable def completedMonomialEquivPi :
    (σ → R⟦X⟧) ≃ₗ[R] ∀ a, completedMonomialGradedPiece R deg a where
  toFun c a := ⟨completedMonomialComponent R deg a c, completedMonomialComponent_mem a c⟩
  map_add' c d := by
    funext a
    exact Subtype.ext (map_add _ c d)
  map_smul' r c := by
    funext a
    exact Subtype.ext (map_smul _ r c)
  invFun := completedMonomialSum
  left_inv c := ext_completedMonomialComponent fun a =>
    completedMonomialComponent_completedMonomialSum _ a
  right_inv f := funext fun a => Subtype.ext (completedMonomialComponent_completedMonomialSum f a)

/-- The degree-`a` entry of the product decomposition is the degree-`a` component. -/
@[simp]
theorem coe_completedMonomialEquivPi_apply (c : σ → R⟦X⟧) (a : ι) :
    (completedMonomialEquivPi R deg c a : σ → R⟦X⟧) = completedMonomialComponent R deg a c :=
  (rfl)

/-- The completed chain with given homogeneous components has, as coefficient of `U ^ k x`, the
coefficient of `U ^ k x` in its component of degree `deg x k`. -/
@[simp]
theorem coeff_completedMonomialEquivPi_symm_apply (f : ∀ a, completedMonomialGradedPiece R deg a)
    (x : σ) (k : ℕ) :
    coeff k ((completedMonomialEquivPi R deg).symm f x) = coeff k ((f (deg x k) : σ → R⟦X⟧) x) := by
  simp only [completedMonomialEquivPi, LinearEquiv.coe_symm_mk', completedMonomialSum, coeff_mk]

/-- Every family of homogeneous completed chains, one of each degree, is the family of components
of a single completed chain. -/
theorem exists_forall_completedMonomialComponent_eq
    (f : ∀ a, completedMonomialGradedPiece R deg a) :
    ∃ c : σ → R⟦X⟧, ∀ a, completedMonomialComponent R deg a c = f a :=
  ⟨completedMonomialSum f, completedMonomialComponent_completedMonomialSum f⟩

/-! ### Maps given by locally finite polynomial coefficients -/

omit [DecidableEq ι] in
/-- A map given by locally finite coefficients is, at each generator `y`, a finite sum over the
generators `x` with `coef x y ≠ 0`. -/
private theorem apply_eq_sum_toFinset {τ : Type*} (f : (σ → R⟦X⟧) → τ → R⟦X⟧)
    (coef : σ → τ → Polynomial R) (hfin : ∀ y, {x | coef x y ≠ 0}.Finite)
    (hf : ∀ c y, f c y = ∑ᶠ x, (coef x y : R⟦X⟧) * c x) (c : σ → R⟦X⟧) (y : τ) :
    f c y = ∑ x ∈ (hfin y).toFinset, (coef x y : R⟦X⟧) * c x := by
  rw [hf]
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  exact fun h0 => hx (by simp [h0])

/-- **A map given by locally finite coefficients `coef x y` commutes with components**, shifting
the degree by `d`, when every term `U ^ j` of `coef x y` sends `U ^ k x` to `U ^ (k + j) y` of
degree `deg x k + d`. The map is `(f c) y = ∑ᶠ x, coef x y * c x`, where for each `y` only
finitely many `coef x y` are nonzero; it may go from the completed chains on `σ`, graded by `deg`,
to those on another set `τ` of generators, graded by `deg'`. -/
theorem completedMonomialComponent_add_apply_eq_apply_completedMonomialComponent [Add ι]
    [IsRightCancelAdd ι] {τ : Type*} {deg' : τ → ℕ → ι} {d : ι} (f : (σ → R⟦X⟧) → τ → R⟦X⟧)
    (coef : σ → τ → Polynomial R) (hfin : ∀ y, {x | coef x y ≠ 0}.Finite)
    (hf : ∀ c y, f c y = ∑ᶠ x, (coef x y : R⟦X⟧) * c x)
    (hcoef : ∀ x y k j, (coef x y).coeff j ≠ 0 → deg' y (k + j) = deg x k + d)
    (a : ι) (c : σ → R⟦X⟧) :
    completedMonomialComponent R deg' (a + d) (f c) = f (completedMonomialComponent R deg a c) := by
  funext y
  ext n
  -- A nonzero term `U ^ j` of `coef x y` sends `U ^ k x` to `U ^ n y` of degree `deg x k + d`, so
  -- `U ^ n y` has degree `a + d` exactly when `U ^ k x` has degree `a`.
  have hterm : ∀ x, ∀ jk ∈ Finset.antidiagonal n, (coef x y).coeff jk.1 ≠ 0 →
      (deg' y n = a + d ↔ deg x jk.2 = a) := by
    intro x jk hjk hj
    rw [Finset.mem_antidiagonal] at hjk
    rw [← hjk, add_comm, hcoef x y jk.2 jk.1 hj, add_left_inj]
  -- Hence each term of the right side is the matching term of the left side when `U ^ n y` has
  -- degree `a + d`, and vanishes otherwise.
  have hterm' : ∀ x, ∀ jk ∈ Finset.antidiagonal n,
      coeff jk.1 (coef x y : R⟦X⟧) * coeff jk.2 (completedMonomialComponent R deg a c x) =
        if deg' y n = a + d then coeff jk.1 (coef x y : R⟦X⟧) * coeff jk.2 (c x) else 0 := by
    intro x jk hjk
    rw [Polynomial.coeff_coe, coeff_completedMonomialComponent_apply]
    by_cases hj : (coef x y).coeff jk.1 = 0
    · simp [hj]
    · simp only [hterm x jk hjk hj]
      split_ifs <;> simp
  -- Both sides are finite sums over the generators `x` with `coef x y ≠ 0`.
  rw [coeff_completedMonomialComponent_apply, apply_eq_sum_toFinset f coef hfin hf c,
    apply_eq_sum_toFinset f coef hfin hf (completedMonomialComponent R deg a c), map_sum, map_sum]
  simp_rw [coeff_mul]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl (hterm' x)]
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- **A map given by locally finite coefficients is homogeneous of degree `d`** when every term
`U ^ j` of `coef x y` sends `U ^ k x` to `U ^ (k + j) y` of degree `deg x k + d`, from the
completed chains on `σ` graded by `deg` to those on another set `τ` of generators graded by `deg'`.
This is the completed counterpart of `TauCeti.isHomogeneous_monomialGradedPiece`. -/
theorem isHomogeneous_completedMonomialGradedPiece [Add ι] {τ : Type*} {deg' : τ → ℕ → ι}
    {d : ι} {S : Type*} [Semiring S] [Module S (σ → R⟦X⟧)] [Module S (τ → R⟦X⟧)]
    (f : (σ → R⟦X⟧) →ₗ[S] τ → R⟦X⟧)
    (coef : σ → τ → Polynomial R) (hfin : ∀ y, {x | coef x y ≠ 0}.Finite)
    (hf : ∀ c y, f c y = ∑ᶠ x, (coef x y : R⟦X⟧) * c x)
    (hcoef : ∀ x y k j, (coef x y).coeff j ≠ 0 → deg' y (k + j) = deg x k + d) :
    LinearMap.IsHomogeneous f (completedMonomialGradedPiece R deg)
      (completedMonomialGradedPiece R deg') d := by
  rw [LinearMap.isHomogeneous_def]
  intro a c hc y n hn
  -- A nonzero coefficient of `U ^ n y` in `f c` comes from a nonzero term `U ^ j` of some
  -- `coef x y` applied to a term `U ^ k x` of `c` with `n = j + k`.
  rw [apply_eq_sum_toFinset f coef hfin hf, map_sum] at hn
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [coeff_mul] at hx
  obtain ⟨jk, hjk, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [Polynomial.coeff_coe] at h
  rw [← Finset.mem_antidiagonal.1 hjk, add_comm, hcoef x y jk.2 jk.1 (left_ne_zero_of_mul h),
    hc x jk.2 (right_ne_zero_of_mul h)]

end TauCeti
