/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Kernel
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo

/-!
# Noncentral subgroups of `SL₂(F)` normalized by an arithmetic subgroup

Let `A` be a domain with finite quotients and a unit `u` of infinite order, for example a ring of
`S`-integers of a number field with infinitely many units, and let `F` be its fraction field. A
noncentral subgroup `X` of `SL₂(F)` that is normalized by a finite-index subgroup `H` of `SL₂(A)`
contains Serre's relative elementary subgroup `Eˢ(A, I)` for some nonzero ideal `I`.

The proof is Serre's. Since `X` is not central and is normalized by enough lower transvections, it
contains a matrix `g = (a, b; c, d)` with `c ≠ 0`, which moves `∞` to `r = a / c`. Some power
`v = uⁿ` gives an element `γ = e₀₁(r) diag(v, v⁻¹) e₀₁(-r)` of `H`, which fixes both `∞` and `r`.
Then `y = g⁻¹ γ g γ⁻¹ ∈ X` fixes `∞`, with upper left entry `v⁻²`, and its commutator with `e₀₁(t)`
is `e₀₁((v⁻⁴ - 1) t)`. So `X` contains the upper transvections of a nonzero level. Applying this to
the finitely many conjugates of `X` by representatives of `SL₂(A)` modulo the normal core of `H`
gives a level whose `SL₂(A)`-conjugates all lie in `X`.

The hypotheses on `X` and on the units of `A` are both needed. The center of `SL₂(F)` contains no
transvection with nonzero parameter. Over `A = ℤ`, whose units have finite order, the matrices
`e₀₁(2)` and `e₁₀(2)` freely generate a finite-index subgroup of `SL₂(ℤ)`; its derived subgroup is
noncentral and normalized by it, but contains no `e₀₁(t)` with `t ≠ 0`.

The consequence used for the congruence subgroup problem is that conjugation by a matrix of
`SL₂(F)` is continuous for the topology defined by the subgroups `Eˢ(A, I)`.

## Main results

* `Subgroup.exists_map_serreElementarySubgroup_le`: a noncentral subgroup of `SL₂(F)` normalized by
  a finite-index subgroup of `SL₂(A)` contains `Eˢ(A, I)` for some nonzero ideal `I`.
* `Ideal.exists_forall_map_eq_conj_map_serreElementarySubgroup`: for `k ∈ SL₂(F)` and `I ≠ 0` there
  is `J ≠ 0` with `k Eˢ(A, J) k⁻¹ ⊆ Eˢ(A, I)`.

## References

* J.-P. Serre, *Le problème des groupes de congruence pour SL2*, Ann. of Math. (2) 92 (1970),
  489–527, Proposition 2, pp. 492–493.
-/

public section

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup

variable {A F : Type*} [CommRing A] [Field F] [Algebra A F]

namespace Subgroup

/-- A noncentral subgroup of `SL₂(F)` normalized by two lower transvections with distinct nonzero
parameters contains a matrix with nonzero lower left entry. -/
private theorem exists_mem_apply_one_zero_ne_zero {X : Subgroup (SpecialLinearGroup (Fin 2) F)}
    (hX : ¬ X ≤ center (SpecialLinearGroup (Fin 2) F)) {t₁ t₂ : F} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0)
    (h₁₂ : t₁ ≠ t₂)
    (hn₁ : transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t₁ ∈ normalizer (X : Set _))
    (hn₂ : transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t₂ ∈ normalizer (X : Set _)) :
    ∃ g ∈ X, g 1 0 ≠ 0 := by
  by_contra! h
  refine hX fun g hg ↦ ?_
  have hg₀ : g 1 0 = 0 := h g hg
  -- the lower left entry of the conjugate of `(a, b; 0, d)` by `e₁₀(t)` is `t (a - d - t b)`
  have key {t : F} (ht : t ≠ 0)
      (hn : transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t ∈ normalizer (X : Set _)) :
      g 0 0 - g 1 1 = t * g 0 1 := by
    have h0 := h _ ((mem_normalizer_iff.1 hn g).1 hg)
    simp [transvection_inv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      hg₀] at h0
    refine mul_left_cancel₀ ht ?_
    linear_combination h0
  have hb : g 0 1 = 0 := by
    have : (t₁ - t₂) * g 0 1 = 0 := by linear_combination key h₂ hn₂ - key h₁ hn₁
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h₁₂)
  have had : g 0 0 = g 1 1 := by
    have := key h₁ hn₁
    rwa [hb, mul_zero, sub_eq_zero] at this
  have hdet := g.fin_two_mul_sub_mul_eq_one
  refine SpecialLinearGroup.mem_center_iff.2 ⟨g 0 0, ?_, ?_⟩
  · simpa [hb, had, sq] using hdet
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hg₀, had]

/-- If `X` contains an upper triangular matrix `y = (a, b; 0, d)` and is normalized by `e₀₁(t)`,
then it contains the commutator `e₀₁((a² - 1) t)` of the two. -/
private theorem transvection_sq_sub_one_mul_mem {X : Subgroup (SpecialLinearGroup (Fin 2) F)}
    {y : SpecialLinearGroup (Fin 2) F} (hyX : y ∈ X) (hy : y 1 0 = 0) {t : F}
    (ht : transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t ∈ normalizer (X : Set _)) :
    transvection (zero_ne_one : (0 : Fin 2) ≠ 1) ((y 0 0 ^ 2 - 1) * t) ∈ X := by
  have h := mul_mem hyX ((mem_normalizer_iff.1 ht _).1 (inv_mem hyX))
  rwa [← mul_assoc, ← mul_assoc, mul_transvection_zero_one_mul_inv _ hy, transvection_inv,
    ← transvection_add, ← sub_eq_add_neg, ← sub_one_mul] at h

variable [IsFractionRing A F] [Ring.HasFiniteQuotients A]

/-- For `r ∈ F` and a unit `u` of `A`, some nonzero power of the conjugate of `diag(u, u⁻¹)` by
the translation `e₀₁(r)` lies in a given subgroup of finite index of `SL₂(A)`. -/
private theorem exists_map_eq_conj_diag2nUnit (H : Subgroup (SpecialLinearGroup (Fin 2) A))
    [H.FiniteIndex] (u : Aˣ) (r : F) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ γ ∈ H, SpecialLinearGroup.map (algebraMap A F) γ =
      transvection (zero_ne_one : (0 : Fin 2) ≠ 1) r *
        diag2nUnit zero_ne_one (Units.map (algebraMap A F : A →* F) (u ^ n)) *
          (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) r)⁻¹ := by
  have := (IsFractionRing.injective A F).isDomain
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective A r
  have hs₀ : s ≠ 0 := nonZeroDivisors.ne_zero hs
  -- some power `v = u ^ k` is congruent to `1` modulo the denominator `s` of `r`
  have : Finite (A ⧸ Ideal.span {s}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simpa [Ideal.span_singleton_eq_bot] using hs₀)
  obtain ⟨k, hk, hvk⟩ := isOfFinOrder_iff_pow_eq_one.1
    (isOfFinOrder_of_finite (Units.map (Ideal.Quotient.mk (Ideal.span {s})).toMonoidHom u))
  rw [← map_pow] at hvk
  obtain ⟨w, hw⟩ : s ∣ ((u ^ k)⁻¹ : Aˣ) - (u ^ k : Aˣ) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have hinv := congrArg Units.val (congrArg (·⁻¹) hvk)
    have hv := congrArg Units.val hvk
    rw [← map_inv] at hinv
    simpa using hinv.trans hv.symm
  set v := u ^ k
  -- hence the conjugate of `diag(v, v⁻¹)` by `e₀₁(r)` is integral
  obtain ⟨γ, hγ₀⟩ : ∃ γ : SpecialLinearGroup (Fin 2) A,
      (γ : Matrix (Fin 2) (Fin 2) A) = !![(v : A), p * w; 0, ((v⁻¹ : Aˣ) : A)] :=
    ⟨⟨_, by simp⟩, rfl⟩
  have hγ : SpecialLinearGroup.map (algebraMap A F) γ =
      transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap A F p / algebraMap A F s) *
        diag2nUnit zero_ne_one (Units.map (algebraMap A F : A →* F) v) *
          (transvection (zero_ne_one : (0 : Fin 2) ≠ 1)
            (algebraMap A F p / algebraMap A F s))⁻¹ := by
    have hs' : algebraMap A F s ≠ 0 := by simpa using hs₀
    have hw' : (algebraMap A F v)⁻¹ - algebraMap A F v = algebraMap A F s * algebraMap A F w := by
      simpa using congrArg (algebraMap A F) hw
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hγ₀, transvection_inv, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
    linear_combination (-(algebraMap A F p / algebraMap A F s)) * hw' -
      algebraMap A F p * algebraMap A F w * inv_mul_cancel₀ hs'
  obtain ⟨m, hm, -, hmem⟩ := H.exists_pow_mem_of_index_ne_zero FiniteIndex.index_ne_zero γ
  refine ⟨k * m, mul_ne_zero hk.ne' hm.ne', γ ^ m, hmem, ?_⟩
  have hdiag : diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1)
      (Units.map (algebraMap A F : A →* F) (u ^ (k * m))) =
        diag2nUnit zero_ne_one (Units.map (algebraMap A F : A →* F) v) ^ m := by
    rw [pow_mul, map_pow]
    exact map_pow (MonoidHom.mk' (diag2nUnit zero_ne_one) (diag2nUnit_mul zero_ne_one)) _ m
  rw [map_pow, hγ, hdiag, conj_pow]

/-- Let `X` be a noncentral subgroup of `SL₂(F)` normalized by a finite-index subgroup `H` of
`SL₂(A)` that contains the transvections of some nonzero level `J`. If `A` has a unit of infinite
order, then `X` contains the upper transvections of some nonzero level. -/
private theorem exists_forall_map_transvection_mem {X : Subgroup (SpecialLinearGroup (Fin 2) F)}
    (hX : ¬ X ≤ center (SpecialLinearGroup (Fin 2) F))
    (H : Subgroup (SpecialLinearGroup (Fin 2) A)) [H.FiniteIndex]
    (hH : H.map (SpecialLinearGroup.map (algebraMap A F)) ≤ normalizer (X : Set _))
    {J : Ideal A} (hJ : J ≠ ⊥) (hJH : J.serreElementarySubgroup ≤ H)
    {u : Aˣ} (hu : ¬ IsOfFinOrder u) :
    ∃ I : Ideal A, I ≠ ⊥ ∧ ∀ t ∈ I, SpecialLinearGroup.map (algebraMap A F)
      (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t) ∈ X := by
  have hinj := IsFractionRing.injective A F
  have := hinj.isDomain
  have hnorm {h : SpecialLinearGroup (Fin 2) A} (hh : h ∈ H) :
      SpecialLinearGroup.map (algebraMap A F) h ∈ normalizer (X : Set _) :=
    hH (mem_map_of_mem _ hh)
  -- a matrix `g = (a, b; c, d)` of `X` with `c ≠ 0`
  obtain ⟨t, htJ, ht₀⟩ := J.ne_bot_iff.1 hJ
  have hu₁ : (u : A) ≠ 1 := fun h ↦ hu (Units.val_eq_one.1 h ▸ IsOfFinOrder.one)
  obtain ⟨g, hgX, hc⟩ := exists_mem_apply_one_zero_ne_zero hX (t₁ := algebraMap A F t)
    (t₂ := algebraMap A F (u * t)) (by simpa using ht₀) (by simpa using ht₀)
    (fun h ↦ hu₁ (mul_right_cancel₀ ht₀ (by simpa using (hinj h).symm)))
    (by simpa using hnorm (hJH (Ideal.transvection_one_zero_mem_serreElementarySubgroup htJ)))
    (by simpa using hnorm (hJH (Ideal.transvection_one_zero_mem_serreElementarySubgroup
      (J.mul_mem_left u htJ))))
  -- `γ ∈ H` fixes `∞` and `r = a / c = g ∞`, with multiplier `v = u ^ n` at `∞`
  obtain ⟨n, hn, γ, hγH, hγ⟩ := exists_map_eq_conj_diag2nUnit H u (g 0 0 / g 1 0)
  set v : Aˣ := u ^ n with hv
  -- hence `y = g⁻¹ (γ g γ⁻¹) ∈ X` is upper triangular with upper left entry `v⁻²`
  set y := g⁻¹ * (SpecialLinearGroup.map (algebraMap A F) γ * g *
    (SpecialLinearGroup.map (algebraMap A F) γ)⁻¹) with hy
  have hyX : y ∈ X := mul_mem (inv_mem hgX) ((mem_normalizer_iff.1 (hnorm hγH) g).1 hgX)
  have hv₀ : algebraMap A F v ≠ 0 := (v.isUnit.map _).ne_zero
  have hdet := g.fin_two_mul_sub_mul_eq_one
  have hy₁₀ : y 1 0 = 0 := by
    rw [hy, hγ]
    simp [transvection_inv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.adjugate_fin_two]
    field_simp
    ring
  have hy₀₀ : y 0 0 = algebraMap A F ((v⁻¹ : Aˣ) ^ 2 : A) := by
    rw [hy, hγ]
    simp [transvection_inv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.adjugate_fin_two]
    field_simp
    linear_combination hdet
  -- the commutator of `y` with `e₀₁(t)` is `e₀₁((v⁻⁴ - 1) t)`
  refine ⟨Ideal.span {((v⁻¹ : Aˣ) : A) ^ 4 - 1} * J, mul_ne_zero ?_ hJ, fun x hx ↦ ?_⟩
  · rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot, sub_eq_zero]
    intro h
    refine hu (isOfFinOrder_iff_pow_eq_one.2 ⟨n * 4, by omega, ?_⟩)
    have : v⁻¹ ^ 4 = 1 := Units.ext (by simpa using h)
    rwa [inv_pow, inv_eq_one, hv, ← pow_mul] at this
  · obtain ⟨t, ht, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
    have ht' := transvection_sq_sub_one_mul_mem hyX hy₁₀ (t := algebraMap A F t)
      (by simpa using hnorm (hJH (Ideal.transvection_zero_one_mem_serreElementarySubgroup ht)))
    rw [hy₀₀] at ht'
    rw [map_transvection]
    convert ht' using 2
    simp only [map_mul, map_sub, map_pow, map_one]
    ring

/-- **Noncentral subgroups normalized by an arithmetic subgroup** (Serre). Let `A` be a domain
with finite quotients and a unit of infinite order, and let `F` be its fraction field. Every
noncentral subgroup of `SL₂(F)` normalized by a finite-index subgroup of `SL₂(A)` contains
`Eˢ(A, I)` for some nonzero ideal `I`. -/
theorem exists_map_serreElementarySubgroup_le {X : Subgroup (SpecialLinearGroup (Fin 2) F)}
    (hX : ¬ X ≤ center (SpecialLinearGroup (Fin 2) F))
    (H : Subgroup (SpecialLinearGroup (Fin 2) A)) [H.FiniteIndex]
    (hH : H.map (SpecialLinearGroup.map (algebraMap A F)) ≤ normalizer (X : Set _))
    {u : Aˣ} (hu : ¬ IsOfFinOrder u) :
    ∃ I : Ideal A, I ≠ ⊥ ∧
      I.serreElementarySubgroup.map (SpecialLinearGroup.map (algebraMap A F)) ≤ X := by
  have := (IsFractionRing.injective A F).isDomain
  obtain ⟨J, hJ, hJH⟩ := H.exists_serreElementarySubgroup_le_of_not_isOfFinOrder hu
  set φ := SpecialLinearGroup.map (n := Fin 2) (algebraMap A F)
  -- the normal core `N` of `H` also normalizes the conjugates of `X` by `SL₂(A)`
  set N := H.normalCore
  have hN {h : SpecialLinearGroup (Fin 2) A} (hh : h ∈ N) {x} (hx : x ∈ X) :
      φ h * x * (φ h)⁻¹ ∈ X :=
    (mem_normalizer_iff.1 (hH (mem_map_of_mem φ (H.normalCore_le hh))) x).1 hx
  have key (γ : SpecialLinearGroup (Fin 2) A) : ∃ I : Ideal A, I ≠ ⊥ ∧ ∀ t ∈ I,
      φ (γ * transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t * γ⁻¹) ∈ X := by
    set Xγ := X.comap (MulAut.conj (φ γ)).toMonoidHom with hXγ
    have hcenter : ¬ Xγ ≤ center (SpecialLinearGroup (Fin 2) F) := fun h ↦ hX fun x hx ↦ by
      have hc := h (x := (φ γ)⁻¹ * x * φ γ) (by simpa [hXγ, mul_assoc] using hx)
      simpa [mul_assoc] using
        (inferInstance : (center (SpecialLinearGroup (Fin 2) F)).Normal).conj_mem _ hc (φ γ)
    have hnorm : N.map φ ≤ normalizer (Xγ : Set _) := by
      rw [le_normalizer_iff]
      rintro _ ⟨h, hh, rfl⟩ x hx
      have := hN (H.normalCore_normal.conj_mem h hh γ) (mem_comap.1 hx)
      simpa [hXγ, mul_assoc] using this
    obtain ⟨I, hI, h⟩ := exists_forall_map_transvection_mem hcenter N hnorm hJ
      (normal_le_normalCore.2 hJH) hu
    exact ⟨I, hI, fun t ht ↦ by
      rw [map_mul, map_mul, map_inv]
      exact mem_comap.1 (h t ht)⟩
  -- intersect the levels obtained for representatives of the finitely many classes modulo `N`
  choose I hI hIX using key
  cases nonempty_fintype (SpecialLinearGroup (Fin 2) A ⧸ N)
  refine ⟨∏ q : SpecialLinearGroup (Fin 2) A ⧸ N, I q.out,
    Finset.prod_ne_zero_iff.2 fun q _ ↦ hI _, ?_⟩
  rw [map_le_iff_le_comap]
  refine le_trans (Ideal.serreElementarySubgroup_le_iff.2 fun t ht γ ↦ ?_)
    (X.comap φ).normalCore_le
  set γ₀ := (γ : SpecialLinearGroup (Fin 2) A ⧸ N).out
  have ht₀ : t ∈ I γ₀ :=
    (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ (γ : _ ⧸ N)))) ht
  have hmem : γ * γ₀⁻¹ ∈ N := H.normalCore_normal.mem_comm
    (QuotientGroup.eq.1 (QuotientGroup.out_eq' (γ : _ ⧸ N)))
  simpa [mul_assoc] using hN hmem (hIX γ₀ t ht₀)

end Subgroup

namespace Ideal

variable [IsFractionRing A F] [Ring.HasFiniteQuotients A]

/-- **Conjugation of Serre's relative elementary subgroups by rational matrices.** Let `A` be a
domain with finite quotients and a unit of infinite order, and let `F` be its fraction field. For
`k ∈ SL₂(F)` and a nonzero ideal `I` there is a nonzero ideal `J` with
`k Eˢ(A, J) k⁻¹ ⊆ Eˢ(A, I)`. -/
theorem exists_forall_map_eq_conj_map_serreElementarySubgroup {u : Aˣ} (hu : ¬ IsOfFinOrder u)
    (k : SpecialLinearGroup (Fin 2) F) {I : Ideal A} (hI : I ≠ ⊥) :
    ∃ J : Ideal A, J ≠ ⊥ ∧ ∀ x ∈ J.serreElementarySubgroup, ∃ y ∈ I.serreElementarySubgroup,
      SpecialLinearGroup.map (algebraMap A F) y =
        k * SpecialLinearGroup.map (algebraMap A F) x * k⁻¹ := by
  have := (IsFractionRing.injective A F).isDomain
  set φ := SpecialLinearGroup.map (n := Fin 2) (algebraMap A F)
  -- a principal congruence subgroup `Γ(L)` with `k Γ(L) k⁻¹ ⊆ SL₂(A)` normalizes
  -- `k⁻¹ Eˢ(A, I) k`
  obtain ⟨L, hL, hLk⟩ := exists_forall_map_eq_conj_map k (top_ne_bot : (⊤ : Ideal A) ≠ ⊥)
  have := Ring.HasFiniteQuotients.finiteQuotient hL
  set X := (I.serreElementarySubgroup.map φ).comap (MulAut.conj k).toMonoidHom with hX
  have hcenter : ¬ X ≤ Subgroup.center (SpecialLinearGroup (Fin 2) F) := by
    intro hc
    obtain ⟨t, htI, ht₀⟩ := I.ne_bot_iff.1 hI
    have hmem := hc (x := k⁻¹ * φ (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t) * k) (by
      simpa only [hX, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_assoc,
        mul_inv_cancel_left, mul_inv_cancel, mul_one] using
        Subgroup.mem_map_of_mem φ (transvection_zero_one_mem_serreElementarySubgroup htI))
    have hmem' := (inferInstance :
      (Subgroup.center (SpecialLinearGroup (Fin 2) F)).Normal).conj_mem _ hmem k
    obtain ⟨r, -, hr⟩ := SpecialLinearGroup.mem_center_iff.1 hmem'
    have h01 := congrFun (congrFun hr 0) 1
    simp only [φ, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one, map_transvection] at h01
    exact ht₀ (by simpa using h01.symm)
  have hnorm : (SpecialLinearGroup.map (Ideal.Quotient.mk L)).ker.map φ ≤
      Subgroup.normalizer (X : Set _) := by
    rw [Subgroup.le_normalizer_iff]
    rintro _ ⟨g, hg, rfl⟩ x ⟨z, hz, hzx⟩
    obtain ⟨y, -, hy⟩ := hLk g hg
    refine ⟨y * z * y⁻¹, I.normal_serreElementarySubgroup.conj_mem z hz y, ?_⟩
    rw [map_mul, map_mul, map_inv, hzx, hy]
    simp [φ, mul_assoc]
  obtain ⟨J, hJ, h⟩ := Subgroup.exists_map_serreElementarySubgroup_le hcenter _ hnorm hu
  exact ⟨J, hJ, fun x hx ↦ Subgroup.mem_comap.1 (h (Subgroup.mem_map_of_mem φ hx))⟩

end Ideal
