/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Cyclic vectors for finite-dimensional difference modules

For a finite-dimensional difference module `(M, Φ)` of rank `n` over `(K, σ)`, a vector `v ∈ M`
is *cyclic* (`TauCeti.FrobeniusModuleCat.IsCyclicVector`) if its Krylov orbit
`(v, Φ(v), ..., Φⁿ⁻¹(v))` is linearly independent over `K` and spans `M`
(`TauCeti.FrobeniusModuleCat.isCyclicVector_iff_span_eq_top`), and hence forms a basis
`TauCeti.FrobeniusModuleCat.cyclicBasis`.

When the fixed field `{t : K | σ t = t}` is infinite and `σ ^ k ≠ 1` for `0 < k < n`, every
`n`-dimensional difference module admits a cyclic vector
(`TauCeti.FrobeniusModuleCat.exists_cyclicVector`), proved by Artin's linear independence of
automorphisms applied to the linear term of the determinant pencil
`det (t • B(a) + A)`. In particular, a cyclic vector exists whenever `σ` has infinite order and
either fixes an infinite subfield (`TauCeti.FrobeniusModuleCat.exists_cyclicVector_of_algEquiv`)
or `K` has characteristic zero (`TauCeti.FrobeniusModuleCat.exists_cyclicVector_of_charZero`).
Conversely, `TauCeti.FrobeniusModuleCat.not_exists_cyclicVector_refl_finTwo` shows that the
identity automorphism on a two-dimensional module need not admit a cyclic vector.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), Lemma 2.1.1.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. École Norm. Sup. 36
  (2003), §1.1.2.
-/

public section

noncomputable section

open Matrix Module

universe u

namespace TauCeti.FrobeniusModuleCat

section Definition

variable {K : Type u} [Field K] {σ : K →+* K}

-- Exposed so that downstream modules can access the linear independence and spanning witnesses
-- for the Krylov iterates directly.
/-- A vector `v` in a difference module `(M, Φ)` is *cyclic* if its first `n = finrank K M`
iterates `v, Φ(v), ..., Φⁿ⁻¹(v)` form a `K`-basis of `M`, i.e., are linearly independent over
`K` and span `M`. In particular, admitting a cyclic vector forces `M` to be finite-dimensional
(`TauCeti.FrobeniusModuleCat.IsCyclicVector.finite`). -/
@[expose]
def IsCyclicVector (M : FrobeniusModuleCat σ) (v : M.carrier) : Prop :=
  LinearIndependent K (fun i : Fin (finrank K M.carrier) ↦ M.frobenius^[i.val] v) ∧
    Submodule.span K (Set.range fun i : Fin (finrank K M.carrier) ↦ M.frobenius^[i.val] v) = ⊤

/-- The Krylov basis `(v, Φ(v), ..., Φⁿ⁻¹(v))` associated with a cyclic vector `v`. -/
def cyclicBasis (M : FrobeniusModuleCat σ) {v : M.carrier} (hv : IsCyclicVector M v) :
    Basis (Fin (finrank K M.carrier)) K M.carrier :=
  Basis.mk hv.1 hv.2.ge

/-- Any difference module admitting a cyclic vector is finite-dimensional over `K`. -/
theorem IsCyclicVector.finite {M : FrobeniusModuleCat σ} {v : M.carrier}
    (hv : IsCyclicVector M v) : Module.Finite K M.carrier :=
  Module.Finite.of_basis (cyclicBasis M hv)

/-- The `i`-th vector of `cyclicBasis M hv` is `M.frobenius^[i.val] v`. -/
@[simp]
theorem cyclicBasis_apply (M : FrobeniusModuleCat σ)
    {v : M.carrier} (hv : IsCyclicVector M v) (i : Fin (finrank K M.carrier)) :
    cyclicBasis M hv i = M.frobenius^[i.val] v :=
  Basis.mk_apply hv.1 hv.2.ge i

/-- In a finite-dimensional difference module, a vector is cyclic iff its first `finrank K M`
iterates are linearly independent over `K`. -/
theorem isCyclicVector_iff_linearIndependent (M : FrobeniusModuleCat σ)
    [Module.Finite K M.carrier] (v : M.carrier) :
    IsCyclicVector M v ↔
      LinearIndependent K fun i : Fin (finrank K M.carrier) ↦ M.frobenius^[i.val] v :=
  ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, hv.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)⟩⟩

/-- A vector is cyclic iff its first `finrank K M` iterates span `M`. -/
theorem isCyclicVector_iff_span_eq_top (M : FrobeniusModuleCat σ) (v : M.carrier) :
    IsCyclicVector M v ↔
      Submodule.span K (Set.range fun i : Fin (finrank K M.carrier) ↦
        M.frobenius^[i.val] v) = ⊤ := by
  refine ⟨fun hv ↦ hv.2, fun hspan ↦ ⟨?_, hspan⟩⟩
  have : Module.Finite K M.carrier := ⟨hspan ▸ Submodule.fg_span (Set.finite_range _)⟩
  refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
  change Fintype.card (Fin (finrank K M.carrier)) =
    finrank K (Submodule.span K (Set.range fun i : Fin (finrank K M.carrier) ↦
      M.frobenius^[i.val] v))
  rw [hspan, finrank_top, Fintype.card_fin]

end Definition

section Helpers

private theorem frobenius_iterate_add {K : Type u} [Field K] {σ : K →+* K}
    (M : FrobeniusModuleCat σ) (k : ℕ) (x y : M.carrier) :
    M.frobenius^[k] (x + y) = M.frobenius^[k] x + M.frobenius^[k] y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem frobenius_iterate_smul {K : Type u} [Field K] {σ : K →+* K}
    (M : FrobeniusModuleCat σ) (k : ℕ) (a : K) (x : M.carrier) :
    M.frobenius^[k] (a • x) = (σ ^ k) a • M.frobenius^[k] x := by
  induction k generalizing a x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smulₛₗ, pow_succ']
    rfl

private theorem ringEquiv_coe_pow {K : Type*} [Ring K] (σ : K ≃+* K) (k : ℕ) (x : K) :
    ((σ : K →+* K) ^ k) x = (σ ^ k) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change ((σ : K →+* K) ^ k) (σ x) = (σ ^ k) (σ x)
    exact ih (σ x)

private theorem ringEquiv_pow_fix {K : Type*} [Field K] (σ : K ≃+* K) {t : K}
    (ht : σ t = t) (k : ℕ) : ((σ : K →+* K) ^ k) t = t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    change ((σ : K →+* K) ^ k) (σ t) = t
    rw [ht, ih]

/-- In any minimal linear dependence `Φʳ(v) = ∑_{j < r} dⱼ Φʲ(v)` over an invertible shift `σ`,
the coefficient `d₀` of `v` is nonzero. -/
theorem frobenius_iterate_repr_zero_ne_zero {K : Type u} [Field K] {σ : K ≃+* K}
    (M : FrobeniusModuleCat (σ : K →+* K)) {r : ℕ} (hr : 0 < r) (v : M.carrier)
    (hv : LinearIndependent K fun i : Fin r ↦ M.frobenius^[i.val] v)
    (d : Fin r → K) (hdep : M.frobenius^[r] v = ∑ j : Fin r, d j • M.frobenius^[j.val] v) :
    d ⟨0, hr⟩ ≠ 0 := by
  intro hzero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hz : d 0 = 0 := hzero
  have hpush : M.frobenius (M.frobenius^[m] v) =
      M.frobenius (∑ k : Fin m, σ.symm (d k.succ) • M.frobenius^[k.val] v) := by
    rw [← Function.iterate_succ_apply' M.frobenius m v, hdep, Fin.sum_univ_succ, hz, zero_smul,
      zero_add, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smulₛₗ, RingHom.coe_coe, σ.apply_symm_apply, Fin.val_succ,
      Function.iterate_succ_apply' M.frobenius k.val v]
  have hpull := M.frobenius_bijective.1 hpush
  let c : Fin (m + 1) → K := Fin.lastCases (-1) fun k : Fin m ↦ σ.symm (d k.succ)
  have hcomb : ∑ j : Fin (m + 1), c j • M.frobenius^[j.val] v = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [c, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last,
      ← hpull, neg_one_smul, add_neg_cancel]
  have hc_last := (Fintype.linearIndependent_iff.mp hv c hcomb) (Fin.last m)
  simp [c] at hc_last

private theorem det_krylovBase_updateCol_last {K : Type*} [Field K] {r : ℕ}
    (A : Matrix (Fin (r + 1)) (Fin (r + 1)) K)
    (hcol : ∀ (i : Fin (r + 1)) (k : Fin r), A i k.castSucc = if i = k.castSucc then 1 else 0)
    (y : Fin (r + 1) → K) :
    (A.updateCol (Fin.last r) y).det = y (Fin.last r) := by
  rw [Matrix.det_apply, Finset.sum_eq_single 1]
  · simp only [map_one, Equiv.Perm.coe_one, id_eq, one_smul, Fin.prod_univ_castSucc,
      Matrix.updateCol_self]
    rw [Finset.prod_eq_one (fun k _ ↦ by simp [hcol]), one_mul]
  · intro π _ hπ
    by_contra hnz
    have hfix : ∀ k : Fin r, π k.castSucc = k.castSucc := by
      intro k
      by_contra hk
      apply hnz
      refine smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k.castSucc) ?_)
      simp [hcol, hk]
    have hlast : π (Fin.last r) = Fin.last r := by
      by_contra hne
      obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hne
      exact (Fin.castSucc_lt_last k).ne (π.injective (hk.symm.trans (hfix k).symm)).symm
    exact hπ (Equiv.ext (Fin.lastCases hlast hfix))
  · simp

private theorem perm_eq_swap_of_krylov_nz {K : Type*} [Field K] {r : ℕ}
    (A : Matrix (Fin (r + 1)) (Fin (r + 1)) K)
    (hcol : ∀ (i : Fin (r + 1)) (k : Fin r), A i k.castSucc = if i = k.castSucc then 1 else 0)
    (hlast_diag : A (Fin.last r) (Fin.last r) = 0)
    (j : Fin r) (y : (Fin (r + 1)) → K) (π : Equiv.Perm (Fin (r + 1)))
    (hnz : Equiv.Perm.sign π • ∏ i : Fin (r + 1), (A.updateCol j.castSucc y) (π i) i ≠ 0) :
    π = Equiv.swap j.castSucc (Fin.last r) := by
  have hfix : ∀ k : Fin r, k ≠ j → π k.castSucc = k.castSucc := fun k hk ↦ by
    by_contra hne
    apply hnz
    refine smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k.castSucc) ?_)
    simp [Matrix.updateCol_ne (Fin.castSucc_inj.ne.mpr hk), hcol, hne]
  have hπlast_ne : π (Fin.last r) ≠ Fin.last r := fun hlast ↦ by
    apply hnz
    refine smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (Fin.last r)) ?_)
    simp [Matrix.updateCol_ne (Fin.castSucc_lt_last j).ne.symm, hlast, hlast_diag]
  have hπlast : π (Fin.last r) = j.castSucc := by
    obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hπlast_ne
    by_cases hkj : k = j
    · exact hkj ▸ hk.symm
    · exact False.elim ((Fin.castSucc_lt_last k).ne
        (π.injective (hk.symm.trans (hfix k hkj).symm)).symm)
  have hπj : π j.castSucc = Fin.last r := by
    by_contra hjlast
    obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hjlast
    by_cases hkj : k = j
    · subst k
      exact (Fin.castSucc_lt_last j).ne (π.injective (hπlast.trans hk)).symm
    · exact hkj (Fin.castSucc_inj.mp (π.injective ((hfix k hkj).trans hk)))
  exact Equiv.ext (Fin.lastCases (by simp [hπlast]) (fun k ↦ by
    by_cases hkj : k = j
    · simp [hkj, hπj]
    · simp [hfix k hkj, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hkj)
        (Fin.castSucc_lt_last k).ne]))

private theorem det_krylovBase_updateCol_ne_last {K : Type*} [Field K] {r : ℕ}
    (A : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (d : Fin r → K)
    (hcol : ∀ (i : Fin (r + 1)) (k : Fin r), A i k.castSucc = if i = k.castSucc then 1 else 0)
    (hlast_diag : A (Fin.last r) (Fin.last r) = 0)
    (hlast_cast : ∀ k : Fin r, A k.castSucc (Fin.last r) = d k)
    (j : Fin r) (y : Fin (r + 1) → K) :
    (A.updateCol j.castSucc y).det = -(y (Fin.last r) * d j) := by
  let τ : Equiv.Perm (Fin (r + 1)) := Equiv.swap j.castSucc (Fin.last r)
  rw [Matrix.det_apply, Finset.sum_eq_single τ]
  · have hsign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (Fin.castSucc_lt_last j).ne
    have hprod_cast : ∏ k : Fin r, (A.updateCol j.castSucc y) (τ k.castSucc) k.castSucc =
        y (Fin.last r) := by
      rw [Finset.prod_eq_single j]
      · simp [τ, Equiv.swap_apply_left]
      · intro k _ hk
        have hkne : τ k.castSucc = k.castSucc :=
          Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hk) (Fin.castSucc_lt_last k).ne
        simp [Matrix.updateCol_ne (Fin.castSucc_inj.ne.mpr hk), hkne, hcol]
      · simp
    rw [hsign, Units.neg_smul, one_smul, Fin.prod_univ_castSucc, hprod_cast,
      Matrix.updateCol_ne (Fin.castSucc_lt_last j).ne.symm]
    simp [τ, Equiv.swap_apply_right, hlast_cast j]
  · intro π _ hπ
    by_contra hnz
    exact hπ (perm_eq_swap_of_krylov_nz A hcol hlast_diag j y π hnz)
  · simp

private theorem linearIndependent_snoc {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {r : ℕ} {f : Fin r → V} {w : V} (hv : LinearIndependent K f)
    (hw : w ∉ Submodule.span K (Set.range f)) :
    LinearIndependent K (Fin.snoc f w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hc_last : c (Fin.last r) = 0 := by
    by_contra hnz
    apply hw
    have hmul : c (Fin.last r) • w = ∑ i : Fin r, (-c i.castSucc) • f i := by
      rw [eq_neg_of_add_eq_zero_right hc, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ (neg_smul (c i.castSucc) (f i)).symm
    have hw_eq : w = (c (Fin.last r))⁻¹ • ∑ i : Fin r, (-c i.castSucc) • f i := by
      rw [← hmul, inv_smul_smul₀ hnz]
    rw [hw_eq]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [hc_last, zero_smul, add_zero] at hc
  have hc_cast := Fintype.linearIndependent_iff.mp hv (fun i ↦ c i.castSucc) hc
  exact Fin.lastCases hc_last hc_cast

private theorem linearIndependent_ringEquiv_pow {K : Type u} [Field K] (σ : K ≃+* K) {r : ℕ}
    (hord : ∀ k : ℕ, 0 < k → k ≤ r → σ ^ k ≠ 1) :
    LinearIndependent K fun j : Fin (r + 1) ↦ ⇑(((σ : K →+* K) ^ j.val).toMonoidHom) := by
  have hstep {a b : Fin (r + 1)} (hlt : a.val < b.val)
      (hab : ((σ : K →+* K) ^ a.val).toMonoidHom = ((σ : K →+* K) ^ b.val).toMonoidHom) :
      False := by
    apply hord (b.val - a.val) (Nat.sub_pos_of_lt hlt) (by omega)
    ext x
    apply (σ ^ a.val).injective
    have heq : ((σ : K →+* K) ^ a.val) x = ((σ : K →+* K) ^ b.val) x :=
      DFunLike.congr_fun hab x
    rw [ringEquiv_coe_pow, ringEquiv_coe_pow] at heq
    change (σ ^ a.val) ((σ ^ (b.val - a.val)) x) = (σ ^ a.val) x
    have hmul : (σ ^ a.val) ((σ ^ (b.val - a.val)) x) = (σ ^ (a.val + (b.val - a.val))) x := by
      rw [pow_add]; rfl
    rw [hmul, Nat.add_sub_cancel' hlt.le, heq]
  refine (linearIndependent_monoidHom K K).comp _ fun i j hij ↦ ?_
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact False.elim (hstep hlt hij)
  · exact Fin.ext heq
  · exact False.elim (hstep hgt hij.symm)

private theorem krylov_linear_term_ne_zero {K : Type u} [Field K] {σ : K ≃+* K}
    (M : FrobeniusModuleCat (σ : K →+* K)) {r : ℕ} (hr : 0 < r)
    (w : M.carrier) (ψ : M.carrier →ₗ[K] (Fin (r + 1) → K))
    (d : Fin r → K) (A : Matrix (Fin (r + 1)) (Fin (r + 1)) K)
    (hcol : ∀ (i : Fin (r + 1)) (k : Fin r), A i k.castSucc = if i = k.castSucc then 1 else 0)
    (hlast_diag : A (Fin.last r) (Fin.last r) = 0)
    (hlast_cast : ∀ k : Fin r, A k.castSucc (Fin.last r) = d k)
    (hd0 : d ⟨0, hr⟩ ≠ 0) (hψw : ψ w (Fin.last r) = 1)
    (hord : ∀ k : ℕ, 0 < k → k ≤ r → σ ^ k ≠ 1) :
    ∃ a : K, (Matrix.det ((Polynomial.X : Polynomial K) •
      (Matrix.of fun i (j : Fin (r + 1)) ↦ ψ (M.frobenius^[j.val] (a • w)) i).map Polynomial.C +
        A.map Polynomial.C)).coeff 1 ≠ 0 := by
  let g : Fin (r + 1) → K := Fin.lastCases (ψ (M.frobenius^[r] w) (Fin.last r))
    fun j : Fin r ↦ -(ψ (M.frobenius^[j.val] w) (Fin.last r) * d j)
  have hlin : ∑ j : Fin (r + 1), g j • (fun x : K ↦ ((σ : K →+* K) ^ j.val) x) ≠ 0 := fun h0 ↦ by
    have hg0 := (Fintype.linearIndependent_iff.mp
      (linearIndependent_ringEquiv_pow σ hord) g h0) ⟨0, Nat.succ_pos r⟩
    have h0eq : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) = (⟨0, hr⟩ : Fin r).castSucc := rfl
    rw [h0eq] at hg0
    dsimp only [g] at hg0
    rw [Fin.lastCases_castSucc] at hg0
    simp only [Function.iterate_zero, id_eq, hψw, one_mul, neg_eq_zero] at hg0
    exact hd0 hg0
  have heval : ∃ a : K, ∑ j : Fin (r + 1), g j * ((σ : K →+* K) ^ j.val) a ≠ 0 := by
    by_contra! hall
    exact hlin (funext fun a ↦ by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall a)
  obtain ⟨a, ha⟩ := heval
  refine ⟨a, ?_⟩
  rw [Polynomial.coeff_det_X_add_C_one, Fin.sum_univ_castSucc, det_krylovBase_updateCol_last A hcol]
  have hsum : ∑ j : Fin r, (A.updateCol j.castSucc fun i ↦
      ψ (M.frobenius^[j.val] (a • w)) i).det + ψ (M.frobenius^[r] (a • w)) (Fin.last r) =
      ∑ j : Fin (r + 1), g j * ((σ : K →+* K) ^ j.val) a := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [det_krylovBase_updateCol_ne_last A d hcol hlast_diag hlast_cast j,
        frobenius_iterate_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      simp only [g, Fin.lastCases_castSucc, Fin.val_castSucc]; ring
    · rw [Fin.val_last, frobenius_iterate_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      simp only [g, Fin.lastCases_last]; ring
  simpa only [Matrix.of_apply, Fin.val_last] using hsum ▸ ha

private theorem exists_krylov_proj {K : Type u} [Field K] {σ : K →+* K}
    (M : FrobeniusModuleCat σ) {r : ℕ} (hrn : r < finrank K M.carrier)
    (v : M.carrier) (hv : LinearIndependent K fun i : Fin r ↦ M.frobenius^[i.val] v) :
    ∃ (w : M.carrier) (ψ : M.carrier →ₗ[K] (Fin (r + 1) → K)),
      (∀ k : Fin r, ψ (M.frobenius^[k.val] v) = Pi.single k.castSucc 1) ∧
      ψ w = Pi.single (Fin.last r) 1 := by
  have hw_ex : ∃ w : M.carrier,
      w ∉ Submodule.span K (Set.range fun i : Fin r ↦ M.frobenius^[i.val] v) := by
    by_contra! hall
    have htop : Submodule.span K (Set.range fun i : Fin r ↦ M.frobenius^[i.val] v) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ hall x
    have hcard := finrank_span_eq_card hv
    rw [htop, finrank_top, Fintype.card_fin] at hcard
    omega
  obtain ⟨w, hw⟩ := hw_ex
  let base : Fin (r + 1) → M.carrier := Fin.snoc (fun i : Fin r ↦ M.frobenius^[i.val] v) w
  have hbase : LinearIndependent K base := linearIndependent_snoc hv hw
  let s := Basis.span hbase
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend s.equivFun.toLinearMap
  have hψ_base (j : Fin (r + 1)) : ψ (base j) = Pi.single j 1 := by
    have hsub : base j = (Submodule.span K (Set.range base)).subtype (s j) := by
      simp [s]
    rw [hsub, ← LinearMap.comp_apply, hψ]
    ext k
    exact (s.equivFun_self j k).trans (by simp [Pi.single_apply, eq_comm])
  exact ⟨w, ψ, fun k ↦ by simpa [base] using hψ_base k.castSucc,
    by simpa [base] using hψ_base (Fin.last r)⟩

private theorem exists_krylov_linearIndependent_succ {K : Type u} [Field K] {σ : K ≃+* K}
    (M : FrobeniusModuleCat (σ : K →+* K)) {r : ℕ} (hr : 0 < r) (hrn : r < finrank K M.carrier)
    (v : M.carrier) (hv : LinearIndependent K fun i : Fin r ↦ M.frobenius^[i.val] v)
    (hmem : M.frobenius^[r] v ∈ Submodule.span K (Set.range fun i : Fin r ↦ M.frobenius^[i.val] v))
    (hinf : {t : K | σ t = t}.Infinite)
    (hord : ∀ k : ℕ, 0 < k → k ≤ r → σ ^ k ≠ 1) :
    ∃ v' : M.carrier, LinearIndependent K fun i : Fin (r + 1) ↦ M.frobenius^[i.val] v' := by
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  have hd' : M.frobenius^[r] v = ∑ j : Fin r, d j • M.frobenius^[j.val] v := hd.symm
  have hd0 := frobenius_iterate_repr_zero_ne_zero M hr v hv d hd'
  obtain ⟨w, ψ, hψv, hψw⟩ := exists_krylov_proj M hrn v hv
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) K := Matrix.of fun i j ↦ ψ (M.frobenius^[j.val] v) i
  have hcol (i : Fin (r + 1)) (k : Fin r) : A i k.castSucc = if i = k.castSucc then 1 else 0 := by
    simp [A, hψv k, Pi.single_apply]
  have hlast_eq (i : Fin (r + 1)) :
      A i (Fin.last r) = ∑ k : Fin r, d k * (if i = k.castSucc then 1 else 0) := by
    simp [A, hd', map_sum, hψv, Pi.single_apply]
  have hlast_diag : A (Fin.last r) (Fin.last r) = 0 := by
    simp [hlast_eq, (Fin.castSucc_lt_last _).ne.symm]
  have hlast_cast (k : Fin r) : A k.castSucc (Fin.last r) = d k := by
    rw [hlast_eq, Finset.sum_eq_single k] <;> simp (config := { contextual := true })
  obtain ⟨a, ha⟩ := krylov_linear_term_ne_zero M hr w ψ d A hcol hlast_diag hlast_cast hd0
    ((congrFun hψw (Fin.last r)).trans (Pi.single_eq_same _ _)) hord
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
    Matrix.of fun i (j : Fin (r + 1)) ↦ ψ (M.frobenius^[j.val] (a • w)) i
  let p : Polynomial K := Matrix.det ((Polynomial.X : Polynomial K) • B.map Polynomial.C +
    A.map Polynomial.C)
  have hp0 : p ≠ 0 := fun hp ↦ by
    change p.coeff 1 ≠ 0 at ha; rw [hp, Polynomial.coeff_zero] at ha; exact ha rfl
  obtain ⟨t, ht_fix, ht_eval⟩ := hinf.exists_notMem_finite (Polynomial.finite_setOfPred_isRoot hp0)
  have hdet : (t • B + A).det ≠ 0 := by
    simpa [p, Polynomial.IsRoot.def, Polynomial.eval_det_X_add_C] using ht_eval
  have hcol_eq : (t • B + A).col =
      fun j : Fin (r + 1) ↦ ψ (M.frobenius^[j.val] (v + (t * a) • w)) := by
    ext j i
    have htfix : ((σ : K →+* K) ^ j.val) t = t := ringEquiv_pow_fix σ ht_fix j.val
    simp only [Matrix.col_apply, Matrix.add_apply, Matrix.smul_apply, B, A, Matrix.of_apply,
      smul_eq_mul, frobenius_iterate_add, frobenius_iterate_smul, map_mul, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, htfix]
    ring
  exact ⟨v + (t * a) • w, (hcol_eq ▸ linearIndependent_cols_of_det_ne_zero hdet).of_comp ψ⟩

end Helpers

section Existence

private theorem exists_cyclic_rank_one {K : Type u} [Field K] {σ : K ≃+* K}
    (M : FrobeniusModuleCat (σ : K →+* K)) (hn : finrank K M.carrier ≠ 0) :
    ∃ v₀ : M.carrier, LinearIndependent K fun _ : Fin 1 ↦ M.frobenius^[0] v₀ := by
  have hv0 : ∃ v₀ : M.carrier, v₀ ≠ 0 := by
    by_contra! hall
    have : Subsingleton M.carrier := ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
    exact hn finrank_zero_of_subsingleton
  obtain ⟨v₀, hv₀⟩ := hv0
  exact ⟨v₀, linearIndependent_unique_iff.mpr hv₀⟩

/-- **Cyclic vector theorem.** A finite-dimensional difference module of rank `n = finrank K M`
over an automorphism `σ : K ≃+* K` admits a cyclic vector whenever the fixed field `{t | σ t = t}`
is infinite and `σ ^ k ≠ 1` for all `0 < k < n`. -/
theorem exists_cyclicVector {K : Type u} [Field K] {σ : K ≃+* K}
    (M : FrobeniusModuleCat (σ : K →+* K)) [Module.Finite K M.carrier]
    (hinf : {t : K | σ t = t}.Infinite)
    (hord : ∀ k : ℕ, 0 < k → k < finrank K M.carrier → σ ^ k ≠ 1) :
    ∃ v : M.carrier, IsCyclicVector M v := by
  classical
  by_cases h0 : finrank K M.carrier = 0
  · exact ⟨0, (isCyclicVector_iff_linearIndependent M 0).mpr
      (by rw [h0]; exact linearIndependent_empty_type)⟩
  let S : Finset ℕ := (Finset.range (finrank K M.carrier + 1)).filter
    fun r ↦ ∃ v : M.carrier, LinearIndependent K fun i : Fin r ↦ M.frobenius^[i.val] v
  have h1mem : 1 ∈ S := (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by simpa using exists_cyclic_rank_one M h0⟩)
  obtain ⟨r, hr_mem, hr_max⟩ := S.exists_max_image id ⟨1, h1mem⟩
  have hr_pos : 0 < r := Nat.lt_of_lt_of_le Nat.one_pos (hr_max 1 h1mem)
  rcases Finset.mem_filter.mp hr_mem with ⟨hr_le, v, hv⟩
  by_cases hrn : r = finrank K M.carrier
  · exact ⟨v, (isCyclicVector_iff_linearIndependent M v).mpr (by rw [← hrn]; exact hv)⟩
  exfalso
  have hr_lt : r < finrank K M.carrier :=
    lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_le)) hrn
  have hnot : ¬ (r + 1 ∈ S) := fun h ↦ Nat.not_succ_le_self r (hr_max (r + 1) h)
  have hmem : M.frobenius^[r] v ∈
      Submodule.span K (Set.range fun i : Fin r ↦ M.frobenius^[i.val] v) := by
    by_contra hnotmem
    have hsnoc : (fun i : Fin (r + 1) ↦ M.frobenius^[i.val] v) =
        Fin.snoc (fun i : Fin r ↦ M.frobenius^[i.val] v) (M.frobenius^[r] v) :=
      funext (Fin.lastCases (by simp) (by simp))
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), v,
      hsnoc ▸ linearIndependent_snoc hv hnotmem⟩)
  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    exists_krylov_linearIndependent_succ M hr_pos hr_lt v hv hmem hinf
      fun k hk0 hkr ↦ hord k hk0 (lt_of_le_of_lt hkr hr_lt)⟩)

/-- Over an infinite subfield `k`, every finite-dimensional difference module for a `k`-algebra
automorphism `σ` of infinite order admits a cyclic vector. -/
theorem exists_cyclicVector_of_algEquiv {k : Type*} {K : Type u} [Field k] [Infinite k]
    [Field K] [Algebra k K] {σ : K ≃ₐ[k] K}
    (M : FrobeniusModuleCat (σ.toRingEquiv : K →+* K)) [Module.Finite K M.carrier]
    (hσ : ¬ IsOfFinOrder σ) :
    ∃ v : M.carrier, IsCyclicVector M v := by
  refine exists_cyclicVector M ?_ ?_
  · refine (Set.infinite_range_of_injective (algebraMap k K).injective).mono ?_
    rintro _ ⟨c, rfl⟩
    exact σ.commutes c
  · intro m hm0 _ hpow
    apply hσ
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨m, hm0, AlgEquiv.ext fun x ↦ ?_⟩
    have hx := RingEquiv.congr_fun hpow x
    change ((σ ^ m : K ≃ₐ[k] K) x) = x
    simpa [AlgEquiv.coe_pow] using hx

/-- Over a field of characteristic zero, every finite-dimensional difference module for an
automorphism `σ` of infinite order admits a cyclic vector. -/
theorem exists_cyclicVector_of_charZero {K : Type u} [Field K] [CharZero K] {σ : K ≃+* K}
    (M : FrobeniusModuleCat (σ : K →+* K)) [Module.Finite K M.carrier]
    (hσ : ¬ IsOfFinOrder σ) :
    ∃ v : M.carrier, IsCyclicVector M v := by
  refine exists_cyclicVector M ?_ ?_
  · refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
    rintro _ ⟨n, rfl⟩
    exact map_natCast σ n
  · intro k hk0 _ hpow
    exact hσ (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk0, hpow⟩)

/-- The identity shift `σ = id` on a two-dimensional trivial difference module admits no cyclic
vector, showing that the finite-order hypothesis in `exists_cyclicVector` is sharp. -/
theorem not_exists_cyclicVector_refl_finTwo {K : Type u} [Field K] :
    ¬ ∃ v, IsCyclicVector (MatrixDifferenceSystem.toFrobeniusModule
      (σ := ((RingEquiv.refl K : K ≃+* K) : K →+* K)) ⟨2, 1⟩) v := by
  rintro ⟨v, hv⟩
  let M := MatrixDifferenceSystem.toFrobeniusModule
    (σ := ((RingEquiv.refl K : K ≃+* K) : K →+* K)) ⟨2, 1⟩
  have hfro (x : M.carrier) : M.frobenius x = x := by
    have hsys : M.systemMatrix (Pi.basisFun K (Fin 2)) = 1 :=
      MatrixDifferenceSystem.systemMatrix_toFrobeniusModule ⟨2, 1⟩
    have hrepr := M.repr_frobenius (Pi.basisFun K (Fin 2)) x
    rw [hsys, inv_one, Units.val_one, Matrix.one_mulVec] at hrepr
    simpa [RingEquiv.refl] using hrepr
  have hfin : finrank K M.carrier = 2 := Module.finrank_fin_fun K
  have heq : M.frobenius^[(⟨0, by omega⟩ : Fin (finrank K M.carrier)).val] v =
      M.frobenius^[(⟨1, by omega⟩ : Fin (finrank K M.carrier)).val] v := by
    change M.frobenius^[0] v = M.frobenius^[1] v
    rw [Function.iterate_zero, id_eq, Function.iterate_one, hfro]
  have hinj := hv.1.injective heq
  simpa using congrArg Fin.val hinj

end Existence

end TauCeti.FrobeniusModuleCat
