/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Relative
public import TauCeti.LinearAlgebra.Unimodular
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Suslin's normality theorem

Let `R` be a commutative ring, `I` an ideal of `R` and `n` a finite index type with at least three
elements. **Suslin's lemma** says that for a unimodular column `v` and a row `w` with `w v = 0`,
the matrix `1 + v w` is elementary; if the entries of `w` lie in `I`, it is even relatively
elementary, that is in `Eₙ(R, I)`. Since a conjugate `g eᵢⱼ(x) g⁻¹` of an elementary matrix is
`1 + (g eᵢ)(x eⱼᵀ g⁻¹)`, where the `i`-th column `g eᵢ` of `g` is unimodular, this gives
**Suslin's normality theorem**: the elementary subgroup `Eₙ(R)` and the relative elementary
subgroups `Eₙ(R, I)` are normal in `GLₙ(R)`. The argument needs a third index besides the two
indices of a summand below, and the theorem is stated only for `3 ≤ n`.

The proof has two steps.

* If `w v = 0`, the entries of `w` lie in `I` and some coordinate `w k` vanishes, then
  `1 + v w ∈ Eₙ(R, I)` over any ring, without unimodularity
  (`TauCeti.mem_relativeElementarySubgroupGL_of_coe_eq_one_add_vecMulVec_of_apply_eq_zero`).
  Write `v = v' + v k eₖ` with `v' k = 0`. The elementary matrix `t = 1 + v' eₖᵀ` sends `eₖ` to
  `v' + eₖ` and fixes the row `w`, so `t (1 + eₖ w) t⁻¹ = 1 + (v' + eₖ) w`; and
  `1 + v w = (1 + (v' + eₖ) w) (1 + (v k - 1) eₖ w)`. Both `1 + eₖ w` and `1 + (v k - 1) eₖ w`
  only change the row `k`, so they are products of elementary matrices with parameter in `I`.
* If `u v = 1`, then `w = ∑ᵢ ∑ⱼ wᵢ uⱼ (vⱼ eᵢ - vᵢ eⱼ)`, because `w v = 0`. Each summand `z` has
  `z v = 0`, entries in `I`, and a zero coordinate at any index other than `i` and `j`. As
  `z v = 0` for every summand, `1 + v w` is the product of the matrices `1 + v z`.

## Main results

* `TauCeti.mem_relativeElementarySubgroupGL_of_coe_eq_one_add_vecMulVec`: Suslin's lemma for
  `Eₙ(R, I)`, and `TauCeti.mem_elementarySubgroup_of_coe_eq_one_add_vecMulVec` for `Eₙ(R)`.
* `TauCeti.normal_relativeElementarySubgroupGL`: `Eₙ(R, I)` is normal in `GLₙ(R)` for `n ≥ 3`.
* `TauCeti.normal_elementarySubgroup`: `Eₙ(R)` is normal in `GLₙ(R)` for `n ≥ 3`.

## References

* A. A. Suslin, *On the structure of the special linear group over polynomial rings*, Izv. Akad.
  Nauk SSSR Ser. Mat. 41 (1977), 235–252; English transl. Math. USSR Izv. 11 (1977), 221–238,
  §1, Lemma 1.3 and Corollaries 1.4 and 1.5.
* T. Y. Lam, *Serre's Problem on Projective Modules*, Springer Monographs in Mathematics (2006),
  Chapter I, §5.
-/

public section

open Matrix

namespace TauCeti

variable {n : Type*} [DecidableEq n] [Fintype n]

section Ring

variable {R : Type*} [Ring R] {I : TwoSidedIdeal R}

/-- If `1 + a w` and `1 + b w` are relatively elementary and `w b = 0`, then so is
`1 + (a + b) w`, their product. -/
private theorem exists_mem_coe_eq_one_add_vecMulVec_add_left {a b w : n → R} (h : w ⬝ᵥ b = 0)
    (ha : ∃ g ∈ relativeElementarySubgroupGL n I, (g : Matrix n n R) = 1 + vecMulVec a w)
    (hb : ∃ g ∈ relativeElementarySubgroupGL n I, (g : Matrix n n R) = 1 + vecMulVec b w) :
    ∃ g ∈ relativeElementarySubgroupGL n I, (g : Matrix n n R) = 1 + vecMulVec (a + b) w := by
  obtain ⟨g, hg, e⟩ := ha
  obtain ⟨g', hg', e'⟩ := hb
  refine ⟨g * g', mul_mem hg hg', ?_⟩
  rw [Units.val_mul, e, e']
  simp only [add_mul, mul_add, one_mul, mul_one, vecMulVec_mul_vecMulVec, h, zero_smul,
    vecMulVec_zero, add_zero, add_vecMulVec]
  abel

/-- If `1 + v w₁` and `1 + v w₂` are relatively elementary and `w₁ v = 0`, then so is
`1 + v (w₁ + w₂)`, their product. -/
private theorem exists_mem_coe_eq_one_add_vecMulVec_add_right {v w₁ w₂ : n → R}
    (h : w₁ ⬝ᵥ v = 0)
    (h₁ : ∃ g ∈ relativeElementarySubgroupGL n I, (g : Matrix n n R) = 1 + vecMulVec v w₁)
    (h₂ : ∃ g ∈ relativeElementarySubgroupGL n I, (g : Matrix n n R) = 1 + vecMulVec v w₂) :
    ∃ g ∈ relativeElementarySubgroupGL n I, (g : Matrix n n R) = 1 + vecMulVec v (w₁ + w₂) := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  refine ⟨g₁ * g₂, mul_mem hg₁ hg₂, ?_⟩
  rw [Units.val_mul, e₁, e₂]
  simp only [add_mul, mul_add, one_mul, mul_one, vecMulVec_mul_vecMulVec, h, zero_smul,
    vecMulVec_zero, add_zero, vecMulVec_add]
  abel

/-- If `w aᵢ = 0` and `1 + aᵢ w` is relatively elementary for every `i ∈ s`, then so is
`1 + (∑ᵢ aᵢ) w`, their product. -/
private theorem exists_mem_coe_eq_one_add_vecMulVec_sum_left {ι : Type*} (s : Finset ι)
    {a : ι → n → R} {w : n → R} (h : ∀ i ∈ s, w ⬝ᵥ a i = 0)
    (ha : ∀ i ∈ s,
      ∃ g ∈ relativeElementarySubgroupGL n I, (g : Matrix n n R) = 1 + vecMulVec (a i) w) :
    ∃ g ∈ relativeElementarySubgroupGL n I,
      (g : Matrix n n R) = 1 + vecMulVec (∑ i ∈ s, a i) w :=
  (Finset.sum_induction (s := s) a (fun b ↦ w ⬝ᵥ b = 0 ∧
      ∃ g ∈ relativeElementarySubgroupGL n I, (g : Matrix n n R) = 1 + vecMulVec b w)
    (fun _ _ hb hc ↦ ⟨by rw [dotProduct_add, hb.1, hc.1, add_zero],
      exists_mem_coe_eq_one_add_vecMulVec_add_left hc.1 hb.2 hc.2⟩)
    ⟨dotProduct_zero _, 1, one_mem _, by simp⟩ fun i hi ↦ ⟨h i hi, ha i hi⟩).2

/-- If `wᵢ v = 0` and `1 + v wᵢ` is relatively elementary for every `i ∈ s`, then so is
`1 + v (∑ᵢ wᵢ)`, their product. -/
private theorem exists_mem_coe_eq_one_add_vecMulVec_sum_right {ι : Type*} (s : Finset ι)
    {v : n → R} {w : ι → n → R} (h : ∀ i ∈ s, w i ⬝ᵥ v = 0)
    (hw : ∀ i ∈ s,
      ∃ g ∈ relativeElementarySubgroupGL n I, (g : Matrix n n R) = 1 + vecMulVec v (w i)) :
    ∃ g ∈ relativeElementarySubgroupGL n I,
      (g : Matrix n n R) = 1 + vecMulVec v (∑ i ∈ s, w i) :=
  (Finset.sum_induction (s := s) w (fun b ↦ b ⬝ᵥ v = 0 ∧
      ∃ g ∈ relativeElementarySubgroupGL n I, (g : Matrix n n R) = 1 + vecMulVec v b)
    (fun _ _ hb hc ↦ ⟨by rw [add_dotProduct, hb.1, hc.1, add_zero],
      exists_mem_coe_eq_one_add_vecMulVec_add_right hb.1 hb.2 hc.2⟩)
    ⟨zero_dotProduct _, 1, one_mem _, by simp⟩ fun i hi ↦ ⟨h i hi, hw i hi⟩).2

/-- **Column operations.** If `u m = 0` and `c ∈ I`, then `1 + u (c eₘᵀ)`, which adds the
combination of the columns with coefficients `u l * c` to the column `m`, is relatively elementary:
it is the product of the elementary matrices `e_{l m}(u l * c)`. -/
private theorem exists_mem_coe_eq_one_add_vecMulVec_single_right {u : n → R} {m : n}
    (hu : u m = 0) {c : R} (hc : c ∈ I) :
    ∃ g ∈ relativeElementarySubgroupGL n I,
      (g : Matrix n n R) = 1 + vecMulVec u (Pi.single m c) := by
  rw [← Finset.univ_sum_single u]
  refine exists_mem_coe_eq_one_add_vecMulVec_sum_left _ (fun l _ ↦ ?_) fun l _ ↦ ?_ <;>
    rcases eq_or_ne l m with rfl | hlm
  · simp [hu]
  · simp [hlm.symm]
  · exact ⟨1, one_mem _, by simp [hu]⟩
  · exact ⟨transvectionUnit hlm (u l * c),
      transvectionUnit_mem_relativeElementarySubgroupGL hlm (I.mul_mem_left _ _ hc),
      by rw [coe_transvectionUnit_eq_one_add_single, vecMulVec_single_single]⟩

/-- **Row operations.** If `w k = 0` and the entries of `w` lie in `I`, then `1 + (a eₖ) w`, which
adds the combination of the rows with coefficients `a * w l` to the row `k`, is relatively
elementary: it is the product of the elementary matrices `e_{k l}(a * w l)`. -/
private theorem exists_mem_coe_eq_one_add_single_vecMulVec {w : n → R} {k : n} (hk : w k = 0)
    (hw : ∀ j, w j ∈ I) (a : R) :
    ∃ g ∈ relativeElementarySubgroupGL n I,
      (g : Matrix n n R) = 1 + vecMulVec (Pi.single k a) w := by
  rw [← Finset.univ_sum_single w]
  refine exists_mem_coe_eq_one_add_vecMulVec_sum_right _ (fun l _ ↦ ?_) fun l _ ↦ ?_ <;>
    rcases eq_or_ne k l with rfl | hkl
  · simp [hk]
  · simp [hkl]
  · exact ⟨1, one_mem _, by simp [hk]⟩
  · exact ⟨transvectionUnit hkl (a * w l),
      transvectionUnit_mem_relativeElementarySubgroupGL hkl (I.mul_mem_left _ _ (hw l)),
      by rw [coe_transvectionUnit_eq_one_add_single, vecMulVec_single_single]⟩

/-- If `w v = 0`, the entries of `w` lie in `I` and some coordinate `w k` is zero, then
`1 + v w` is relatively elementary, over any ring. -/
private theorem exists_mem_coe_eq_one_add_vecMulVec_of_apply_eq_zero {v w : n → R}
    (hwv : w ⬝ᵥ v = 0) (hw : ∀ j, w j ∈ I) {k : n} (hk : w k = 0) :
    ∃ g ∈ relativeElementarySubgroupGL n I, (g : Matrix n n R) = 1 + vecMulVec v w := by
  -- Split `v = v' + v k eₖ` with `v' k = 0`, and write `v = (v' + eₖ) + (v k - 1) eₖ`.
  set v' := Function.update v k 0 with hv'
  have hvk : v' k = 0 := by simp [hv']
  have hwv' : w ⬝ᵥ v' = 0 := by
    have hv : v = v' + Pi.single k (v k) := by
      ext j
      rcases eq_or_ne j k with rfl | hj
      · simp [hv']
      · simp [hv', hj]
    rwa [hv, dotProduct_add, dotProduct_single, hk, zero_mul, add_zero] at hwv
  have hv : v = (v' + Pi.single k 1) + Pi.single k (v k - 1) := by
    ext j
    rcases eq_or_ne j k with rfl | hj
    · simp [hv']
    · simp [hv', hj]
  rw [hv]
  refine exists_mem_coe_eq_one_add_vecMulVec_add_left (by simp [hk])
    ?_ (exists_mem_coe_eq_one_add_single_vecMulVec hk hw _)
  -- `t = 1 + v' eₖᵀ` sends `eₖ` to `v' + eₖ` and fixes `w`, so it conjugates `1 + eₖ w` to
  -- `1 + (v' + eₖ) w`.
  obtain ⟨t, ht, et⟩ :=
    exists_mem_coe_eq_one_add_vecMulVec_single_right hvk (c := 1) (TwoSidedIdeal.mem_top R)
  rw [relativeElementarySubgroupGL_top] at ht
  obtain ⟨b, hb, eb⟩ := exists_mem_coe_eq_one_add_single_vecMulVec hk hw (1 : R)
  have et' : ((t⁻¹ : GL n R) : Matrix n n R) = 1 - vecMulVec v' (Pi.single k 1) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    simp [et, add_mul, mul_sub, vecMulVec_mul_vecMulVec, hvk]
  refine ⟨t * b * t⁻¹, conj_mem_relativeElementarySubgroupGL ht hb, ?_⟩
  have h₁ : (1 + vecMulVec v' (Pi.single k 1)) *ᵥ Pi.single k 1 = v' + Pi.single k (1 : R) := by
    rw [add_mulVec, one_mulVec, vecMulVec_mulVec, single_dotProduct, Pi.single_eq_same, one_mul,
      MulOpposite.op_one, one_smul, add_comm]
  have h₂ : w ᵥ* (1 - vecMulVec v' (Pi.single k 1)) = w := by
    rw [vecMul_sub, vecMul_one, vecMul_vecMulVec, hwv', zero_smul, sub_zero]
  rw [Units.val_mul, Units.val_mul, eb, GeneralLinearGroup.coe_mul_one_add_vecMulVec_mul_inv, et,
    et', h₁, h₂]

/-- If `w v = 0`, the entries of `w` lie in `I` and some coordinate `w k` is zero, then an
invertible matrix equal to `1 + v w` lies in `Eₙ(R, I)`, over any ring. No unimodularity of `v` is
needed. -/
theorem mem_relativeElementarySubgroupGL_of_coe_eq_one_add_vecMulVec_of_apply_eq_zero
    {v w : n → R} (hwv : w ⬝ᵥ v = 0) (hw : ∀ j, w j ∈ I) {k : n} (hk : w k = 0) {g : GL n R}
    (hg : (g : Matrix n n R) = 1 + vecMulVec v w) : g ∈ relativeElementarySubgroupGL n I := by
  obtain ⟨g', hg', e⟩ := exists_mem_coe_eq_one_add_vecMulVec_of_apply_eq_zero hwv hw hk
  rwa [Units.ext (hg.trans e.symm)]

end Ring

section CommRing

variable {R : Type*} [CommRing R] {I : TwoSidedIdeal R}

/-- **Suslin's lemma**, relative form. Let `v` be a unimodular column and `w` a row with entries in
`I` such that `w v = 0`. In size at least three, an invertible matrix equal to `1 + v w` lies in the
relative elementary subgroup `Eₙ(R, I)`. -/
theorem mem_relativeElementarySubgroupGL_of_coe_eq_one_add_vecMulVec (hn : 3 ≤ Fintype.card n)
    {v w : n → R} (hv : Module.IsUnimodular R v) (hwv : w ⬝ᵥ v = 0) (hw : ∀ j, w j ∈ I)
    {g : GL n R} (hg : (g : Matrix n n R) = 1 + vecMulVec v w) :
    g ∈ relativeElementarySubgroupGL n I := by
  -- A row `u` with `u v = 1`.
  obtain ⟨u, hu⟩ := TauCeti.Module.isUnimodular_pi_iff.1 hv
  replace hu : u ⬝ᵥ v = 1 := (dotProduct_comm u v).trans hu
  -- `w = ∑ᵢ ∑ⱼ wᵢ uⱼ (vⱼ eᵢ - vᵢ eⱼ)`.
  set z : n × n → n → R := fun p ↦
    Pi.single p.1 (w p.1 * u p.2 * v p.2) - Pi.single p.2 (w p.1 * u p.2 * v p.1) with hz
  have hsum : ∑ p, z p = w := by
    ext l
    simp only [hz, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Fintype.sum_prod_type,
      Pi.single_apply]
    rw [Finset.sum_comm (f := fun x y ↦ if l = x then w x * u y * v y else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [show ∑ x, w l * u x * v x = w l * (u ⬝ᵥ v) by
        simp only [dotProduct, Finset.mul_sum, mul_assoc],
      show ∑ x, w x * u l * v x = u l * (w ⬝ᵥ v) by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring, hu, hwv]
    ring
  -- Each summand `z` has `z v = 0`, entries in `I` and a zero coordinate.
  have hzv (p : n × n) : z p ⬝ᵥ v = 0 := by
    simp only [hz, sub_dotProduct, single_dotProduct]
    ring
  have hzE (p : n × n) :
      ∃ g ∈ relativeElementarySubgroupGL n I, (g : Matrix n n R) = 1 + vecMulVec v (z p) := by
    obtain ⟨k, hki, hkj⟩ := Cardinal.exists_ne_ne_of_three_le (by simpa using hn) p.1 p.2
    refine exists_mem_coe_eq_one_add_vecMulVec_of_apply_eq_zero (hzv p) (fun l ↦ ?_)
      (k := k) (by simp [hz, hki, hkj])
    simp only [hz, Pi.sub_apply, Pi.single_apply]
    refine I.sub_mem ?_ ?_ <;> split_ifs <;>
      first
      | exact I.zero_mem
      | exact I.mul_mem_right _ _ (I.mul_mem_right _ _ (hw p.1))
  obtain ⟨g', hg', e⟩ := exists_mem_coe_eq_one_add_vecMulVec_sum_right Finset.univ
    (fun p _ ↦ hzv p) fun p _ ↦ hzE p
  rw [hsum] at e
  rwa [Units.ext (hg.trans e.symm)]

/-- **Suslin's lemma.** Let `v` be a unimodular column and `w` a row with `w v = 0`. In size at
least three, an invertible matrix equal to `1 + v w` is elementary. -/
theorem mem_elementarySubgroup_of_coe_eq_one_add_vecMulVec (hn : 3 ≤ Fintype.card n)
    {v w : n → R} (hv : Module.IsUnimodular R v) (hwv : w ⬝ᵥ v = 0) {g : GL n R}
    (hg : (g : Matrix n n R) = 1 + vecMulVec v w) : g ∈ elementarySubgroup n R := by
  rw [← relativeElementarySubgroupGL_top]
  exact mem_relativeElementarySubgroupGL_of_coe_eq_one_add_vecMulVec hn hv hwv
    (fun _ ↦ TwoSidedIdeal.mem_top R) hg

/-- In size at least three, every conjugate `h eᵢⱼ(x) h⁻¹` with `h ∈ GLₙ(R)` and `x ∈ I` lies in
`Eₙ(R, I)`: it is `1 + (h eᵢ) (x eⱼᵀ h⁻¹)`, where the column `h eᵢ` is unimodular and annihilated by
the row `x eⱼᵀ h⁻¹`. -/
private theorem mul_transvectionUnit_mul_inv_mem_relativeElementarySubgroupGL_of_three_le
    (hn : 3 ≤ Fintype.card n) (h : GL n R) {i j : n} (hij : i ≠ j) {x : R} (hx : x ∈ I) :
    h * transvectionUnit hij x * h⁻¹ ∈ relativeElementarySubgroupGL n I := by
  refine mem_relativeElementarySubgroupGL_of_coe_eq_one_add_vecMulVec hn
    (v := (h : Matrix n n R) *ᵥ Pi.single i 1)
    (w := Pi.single j x ᵥ* ((h⁻¹ : GL n R) : Matrix n n R))
    (h.isUnimodular_mulVec_iff.2 (IsUnit.isUnimodular_pi (i := i) (by simp))) ?_ (fun l ↦ ?_) ?_
  · rw [← dotProduct_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec, single_dotProduct,
      Pi.single_eq_of_ne hij.symm, mul_zero]
  · rw [vecMul, single_dotProduct]
    exact I.mul_mem_right _ _ hx
  · have e : single i j x = vecMulVec (Pi.single i 1) (Pi.single j x) := by
      rw [vecMulVec_single_single, one_mul]
    rw [Units.val_mul, Units.val_mul, coe_transvectionUnit_eq_one_add_single, e,
      GeneralLinearGroup.coe_mul_one_add_vecMulVec_mul_inv]

/-- **Suslin's normality theorem**, relative form. In size at least three, the relative elementary
subgroup `Eₙ(R, I)` is normal in `GLₙ(R)`. -/
theorem normal_relativeElementarySubgroupGL (hn : 3 ≤ Fintype.card n) :
    (relativeElementarySubgroupGL n I).Normal where
  conj_mem g hg h := by
    have hle : relativeElementarySubgroupGL n I ≤
        (relativeElementarySubgroupGL n I).comap (MulAut.conj h).toMonoidHom :=
      relativeElementarySubgroupGL_le_iff.2 fun e _ i j hij x hx ↦ by
        simpa [mul_assoc] using
          mul_transvectionUnit_mul_inv_mem_relativeElementarySubgroupGL_of_three_le hn (h * e)
            hij hx
    exact hle hg

/-- **Suslin's normality theorem.** In size at least three, the elementary subgroup `Eₙ(R)` is
normal in `GLₙ(R)`. -/
theorem normal_elementarySubgroup (hn : 3 ≤ Fintype.card n) : (elementarySubgroup n R).Normal := by
  rw [← relativeElementarySubgroupGL_top]
  exact normal_relativeElementarySubgroupGL hn

end CommRing

end TauCeti
