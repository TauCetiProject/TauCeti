/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import TauCeti.Algebra.Divisibility.PowCancel

/-!
# Global sections of twisting sheaves from a regular pair of homogeneous elements

Let `A` be a graded ring and `f`, `g` homogeneous elements of positive degrees forming a regular
sequence: `f` is a nonzerodivisor of `A`, and `g` is a nonzerodivisor modulo `f`, that is
`f ∣ g a` implies `f ∣ a`. Then the global sections of the twisting sheaves of `Proj A` are read off
from `A`:

* for `j : ℕ`, the map `A_j → Γ(Proj A, 𝒪(j))`, `r ↦ r / 1`, is bijective
  (`AlgebraicGeometry.Proj.bijective_toTwistingSheaf_top_of_regular_pair`);
* for `n < 0`, `𝒪(n)` has no nonzero global section
  (`AlgebraicGeometry.Proj.twistingSheaf_top_eq_zero_of_regular_pair`).

For a projective plane curve, such as a projective Weierstrass cubic with the coordinates `Z` and
`Y`, these are the sections of `𝒪(j)` on the curve. For projective space over any ring, with its
basis of coordinates, the same statements are
`TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top` and
`TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg`.

A global section is `r / fᵏ` on `D₊(f)` and `r' / gˡ` on `D₊(g)`
(`AlgebraicGeometry.Proj.twistingSheaf.exists_eq_const_basicOpen`). The two fractions agree on
`D₊(fg)`, so `(fg)ᴺ (gˡ r - fᵏ r') = 0`; as `f` is a nonzerodivisor, `fᵏ` divides `gᴺ⁺ˡ r`, hence
`r` (`MonoidHom.pow_dvd_of_map_dvd_pow_mul`). Writing `r = fᵏ q`, the section is `q / 1` on
`D₊(f)`, and then everywhere: near any point it is a fraction `r'' / h`, which agrees with `q / 1`
on `D₊(fh)`, and `f` is a nonzerodivisor. Comparing homogeneous components, `q` is a form of
degree `n`, or `0` if `n < 0`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition II.5.13, whose proof
  for projective space is the chart computation adapted here.
-/

public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Proj

universe u

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜] {n : ℤ} {U : (Proj 𝒜).Opens}

/-- Two fractions `r / t` and `r' / t'` describing a section of `𝒪(n)` on `D₊(a)` and on `D₊(b)`,
for homogeneous `a` and `b` with `ab` of positive degree, satisfy
`(ab)ᴺ (t' r - t r') = 0` for some `N`: both are the section on `D₊(ab)`. -/
private theorem exists_pow_mul_sub_eq_zero_of_eq_const {s : Γ(twistingSheaf 𝒜 n, U)} {a b : A}
    {da db : ℕ} (ha : a ∈ 𝒜 da) (hb : b ∈ 𝒜 db) (hab : 0 < da + db) {i j i' j' : ℕ}
    (h : (j : ℤ) = i + n) (h' : (j' : ℤ) = i' + n) {r t r' t' : A} (hr : r ∈ 𝒜 j) (ht : t ∈ 𝒜 i)
    (hr' : r' ∈ 𝒜 j') (ht' : t' ∈ 𝒜 i') (hUa : basicOpen 𝒜 a ≤ basicOpen 𝒜 t)
    (hUb : basicOpen 𝒜 b ≤ basicOpen 𝒜 t') (ia : basicOpen 𝒜 a ⟶ U) (ib : basicOpen 𝒜 b ⟶ U)
    (Ha : (twistingSheaf 𝒜 n).presheaf.map ia.op s = twistingSheaf.const h r t hr ht _ hUa)
    (Hb : (twistingSheaf 𝒜 n).presheaf.map ib.op s = twistingSheaf.const h' r' t' hr' ht' _ hUb) :
    ∃ N, (a * b) ^ N * (t' * r - t * r') = 0 := by
  have hle := (basicOpen_mul 𝒜 a b).le
  -- both fractions are the values of `s` at the points of `D₊(ab)`
  have e : twistingSheaf.const h r t hr ht (basicOpen 𝒜 (a * b))
      ((hle.trans inf_le_left).trans hUa) =
      twistingSheaf.const h' r' t' hr' ht' (basicOpen 𝒜 (a * b))
        ((hle.trans inf_le_right).trans hUb) :=
    twistingSheaf.ext fun y ↦ (congr(($Ha).val ⟨y.val, (hle y.property).1⟩)).symm.trans
      congr(($Hb).val ⟨y.val, (hle y.property).2⟩)
  exact (twistingSheaf.const_eq_const_iff (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hab
    (SetLike.mul_mem_graded ha hb)) ..).mp e

variable {f g : A} {d e : ℕ}

/-- **Every global section of `𝒪(n)` is a function `q / 1`** on `Proj A`, for a nonzerodivisor `f`
and an element `g` that is a nonzerodivisor modulo `f`, homogeneous of positive degrees: for some
`k`, the element `fᵏ q` is a form of degree `k * d + n`. -/
private theorem exists_forall_val_eq_mk (hf : f ∈ 𝒜 d) (hd : 0 < d) (hg : g ∈ 𝒜 e)
    (he : 0 < e) (hreg : f ∈ nonZeroDivisors A) (hfg : ∀ a, f ∣ g * a → f ∣ a)
    (s : Γ(twistingSheaf 𝒜 n, ⊤)) :
    ∃ (k j : ℕ) (_ : (j : ℤ) = (k * d : ℕ) + n) (q : A),
      f ^ k * q ∈ 𝒜 j ∧ ∀ y : (⊤ : (Proj 𝒜).Opens), s.val y = Localization.mk q 1 := by
  have hfl : IsLeftRegular f := (isRegular_iff_mem_nonZeroDivisors.mpr hreg).left
  -- the section is `r / fᵏ` on `D₊(f)` and `r' / gˡ` on `D₊(g)`
  obtain ⟨k, j, h, r, hr, H⟩ := twistingSheaf.exists_eq_const_basicOpen hf hd
    ((twistingSheaf 𝒜 n).presheaf.map (homOfLE le_top).op s)
  obtain ⟨l, j', h', r', hr', H'⟩ := twistingSheaf.exists_eq_const_basicOpen hg he
    ((twistingSheaf 𝒜 n).presheaf.map (homOfLE le_top).op s)
  -- the two fractions agree on `D₊(fg)`; cancelling `fᴺ`, `gᴺ (gˡ r - fᵏ r') = 0`
  obtain ⟨N, hN⟩ := exists_pow_mul_sub_eq_zero_of_eq_const hf hg (by omega) h h' hr _ hr' _ _ _
    _ _ H H'
  have hN' : g ^ N * (g ^ l * r - f ^ k * r') = 0 :=
    (hfl.pow N).mul_left_eq_zero_iff.mp (by rw [← mul_assoc, ← mul_pow]; exact hN)
  -- so `fᵏ` divides `gᴺ⁺ˡ r`, hence `r`
  obtain ⟨q, rfl⟩ : f ^ k ∣ r := by
    refine (MonoidHom.id A).pow_dvd_of_map_dvd_pow_mul (E := g) hfl
      (fun h ↦ TauCeti.dvd_of_dvd_pow_mul hfg h) (k := N + l) ?_
    exact ⟨g ^ N * r', by simp only [MonoidHom.id_apply]; linear_combination hN'⟩
  refine ⟨k, j, h, q, hr, fun y ↦ ?_⟩
  -- near `y`, the section is a fraction `r'' / t`, which is `q / 1` on `D₊(ft)`
  obtain ⟨i'', j'', h'', r'', t, hr'', ht, it, hi'', hyt, Ht⟩ :=
    twistingSheaf.locally_const_basicOpen s y.val y.property
  obtain ⟨M, hM⟩ := exists_pow_mul_sub_eq_zero_of_eq_const hf ht (by omega) h h'' hr _ hr'' _ _
    le_rfl _ _ H Ht
  -- cancelling `fᴹ⁺ᵏ`, `tᴹ (t q - r'') = 0`
  have hq : t ^ M * (t * q - r'') = 0 :=
    (hfl.pow (M + k)).mul_left_eq_zero_iff.mp (by linear_combination hM)
  have e := twistingSheaf.res_apply it s ⟨y.val, hyt⟩
  rw [Ht] at e
  refine e.symm.trans ((twistingSheaf.const_apply ..).trans
    (Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
      ⟨⟨t ^ M, fun htM ↦ hyt (y.val.isPrime.mem_of_pow_mem M htM)⟩, ?_⟩)))
  simp only [OneMemClass.coe_one, one_mul]
  linear_combination -hq

/-- **The global sections of `𝒪(j)` are the forms of degree `j`** on `Proj A`, if `A` has a
regular sequence `f, g` of homogeneous elements of positive degrees: `f` is a nonzerodivisor and
`g` is a nonzerodivisor modulo `f`. The map `r ↦ r / 1` from the homogeneous elements of degree
`j` to `Γ(Proj A, 𝒪(j))` is then bijective. -/
theorem bijective_toTwistingSheaf_top_of_regular_pair (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (hg : g ∈ 𝒜 e) (he : 0 < e) (hreg : f ∈ nonZeroDivisors A)
    (hfg : ∀ a, f ∣ g * a → f ∣ a) (j : ℕ) :
    Function.Bijective (toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤) := by
  have hfl : IsLeftRegular f := (isRegular_iff_mem_nonZeroDivisors.mpr hreg).left
  have hpow (k : ℕ) : f ^ k ∈ 𝒜 (k * d) := by
    simpa [mul_comm] using SetLike.pow_mem_graded k hf
  refine ⟨(injective_iff_map_eq_zero _).mpr fun r hr ↦ ?_, fun s ↦ ?_⟩
  · -- on `D₊(f)`, the fraction `r / 1` vanishes only if a power of `f` kills `r`
    have e := congrArg ((twistingSheaf 𝒜 j).presheaf.map
      (homOfLE (le_top (a := basicOpen 𝒜 f))).op) hr
    rw [res_toTwistingSheaf, map_zero, toTwistingSheaf_eq_const,
      twistingSheaf.const_eq_zero_iff (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hf)] at e
    obtain ⟨N, hN⟩ := e
    exact Subtype.ext ((hfl.pow N).mul_left_eq_zero_iff.mp hN)
  · obtain ⟨k, j', hj', q, hq, hs⟩ := exists_forall_val_eq_mk hf hd hg he hreg hfg s
    -- comparing components of degree `k * d + j`, the element `q` is a form of degree `j`
    have hqj : q = DirectSum.decompose 𝒜 q j := by
      refine (hfl.pow k) ?_
      beta_reduce
      rw [← DirectSum.decompose_of_mem_same 𝒜 hq,
        DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 (hpow k) (by omega),
        show j' - k * d = j by omega]
    refine ⟨⟨q, hqj ▸ (DirectSum.decompose 𝒜 q j).property⟩, twistingSheaf.ext fun y ↦ ?_⟩
    exact (toTwistingSheaf_apply_apply ..).trans (hs y).symm

/-- **Twisting sheaves of negative degree have no global sections** on `Proj A`, if `A` has a
regular sequence `f, g` of homogeneous elements of positive degrees: `f` is a nonzerodivisor and
`g` is a nonzerodivisor modulo `f`. -/
theorem twistingSheaf_top_eq_zero_of_regular_pair (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (hg : g ∈ 𝒜 e) (he : 0 < e) (hreg : f ∈ nonZeroDivisors A)
    (hfg : ∀ a, f ∣ g * a → f ∣ a) (hn : n < 0) (s : Γ(twistingSheaf 𝒜 n, ⊤)) : s = 0 := by
  have hfl : IsLeftRegular f := (isRegular_iff_mem_nonZeroDivisors.mpr hreg).left
  obtain ⟨k, j, hj, q, hq, hs⟩ := exists_forall_val_eq_mk hf hd hg he hreg hfg s
  -- `fᵏ q` is a form of degree `j < k * d`, so it vanishes
  have hpow : f ^ k ∈ 𝒜 (k * d) := by
    simpa [mul_comm] using SetLike.pow_mem_graded k hf
  have hq0 : f ^ k * q = 0 := by
    rw [← DirectSum.decompose_of_mem_same 𝒜 hq,
      DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 hpow (by omega)]
  refine twistingSheaf.ext fun y ↦ ?_
  rw [hs, (hfl.pow k).mul_left_eq_zero_iff.mp hq0, Localization.mk_zero]
  rfl

end AlgebraicGeometry.Proj
