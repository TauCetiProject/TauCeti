/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Modular
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Analysis.Complex.UpperHalfPlane.Rho

import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Translation

/-!
# Orbits of the modular group on the upper half-plane

Every `SL(2, ℤ)`-orbit of `ℍ` has a representative in the standard fundamental domain, and
translation by one preserves orbits. On the *open* domain the representative is moreover unique,
so the orbit map is injective there. These are the orbit-space inputs of the valence formula: the
first says a sum over orbits can be read off representatives, the last says doing so counts each
orbit once.

On the closed domain `𝒟` the representative is not unique: `z ↦ z + 1` identifies the two
vertical edges and `z ↦ -1/z` folds the unit arc onto itself, fixing `i` and swapping `ρ` with
`ρ + 1`. Mathlib's classification `ModularGroup.cases_of_mem_fd_smul_mem_fd` pins these
identifications down, and here it yields the closed-domain complements: the elliptic orbits of
`i` and `ρ` meet `𝒟` exactly at `i` and at `{ρ, ρ + 1}`, and every orbit meets the part of `𝒟`
left of the identifications — `𝒟` without the right vertical edge and the part of the unit arc
right of `i` — exactly once.

## Main declarations

* `TauCeti.ModularGroup.exists_rep_mem_fd`: every orbit meets `𝒟`.
* `TauCeti.ModularGroup.orbit_mk_int_vadd`: integer translation preserves the orbit.
* `TauCeti.ModularGroup.vadd_mem_fd_of_re_eq`: translation by `r` carries the points of `𝒟` on
  the line `re = -r / 2` into `𝒟`.
* `TauCeti.ModularGroup.orbit_mk_injOn_fdo`: the orbit map is injective on `𝒟ᵒ`.
* `TauCeti.ModularGroup.orbit_mk_eq_I_iff`: a point of `𝒟` lies in the orbit of `i` exactly
  when it is `i`.
* `TauCeti.ModularGroup.orbit_mk_eq_ρ_iff`: a point of `𝒟` lies in the orbit of `ρ` exactly
  when it is `ρ` or `ρ + 1`.
* `TauCeti.ModularGroup.orbit_mk_I_ne_orbit_mk_ρ`: the two elliptic orbits are distinct.
* `TauCeti.ModularGroup.twoI_mem_fdo`: the point `UpperHalfPlane.twoI = 2 i` lies in `𝒟ᵒ`.
* `TauCeti.ModularGroup.orbit_mk_injOn_fd_left`: the orbit map is injective on `𝒟` minus the
  right vertical edge and the part of the unit arc right of `i`.
* `TauCeti.ModularGroup.exists_smul_mem_fd_left`: every orbit meets that part of `𝒟`.
* `ModularGroup.im_smul_eq_or_le_inv`: the imaginary part of an `SL(2, ℤ)`-translate of `z` is
  either `Im z` or at most `(Im z)⁻¹`.
* `ModularGroup.im_smul_I`: the imaginary part of the translate of `i` by `(a, b; c, d)` is
  `1 / (c ^ 2 + d ^ 2)`.
* `Matrix.SpecialLinearGroup.normSq_smul_I` expresses the squared modulus of the image of
  `i` as the ratio of the squared row lengths after mapping the entries to ℝ.
* `TauCeti.ModularGroup.im_smul_vadd_I_le_one`: every `PSL(2, ℤ)`-translate of a point `x + i`
  has height at most `1`.

## References

* [AINTLIB `LeanModularForms`](https://github.com/CBirkbeck/AINTLIB) — the elliptic-orbit and
  closed-domain classification development (`ForMathlib/Orbits.lean`), commit
  `2baa76f742bdb4fb8ee323fabba41203bd390e08`, Apache-2.0. Mathlib's classification
  `ModularGroup.cases_of_mem_fd_smul_mem_fd` replaces its denominator analysis here.
-/

public section

open UpperHalfPlane

open ModularGroup (smul_eq_smul_of_eq_or_eq_neg)

open scoped MatrixGroups Modular

namespace TauCeti

namespace ModularGroup

/-- Every `SL(2, ℤ)`-orbit of `ℍ` has a representative in the standard fundamental
domain. -/
lemma exists_rep_mem_fd (q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) :
    ∃ p : ℍ, Quotient.mk'' p = q ∧ p ∈ 𝒟 := by
  induction q using Quotient.inductionOn with
  | h z =>
    obtain ⟨g, hg⟩ := _root_.ModularGroup.exists_smul_mem_fd z
    exact ⟨g • z, Quotient.sound' ⟨g, rfl⟩, hg⟩

/-- Translation by any integer preserves the `SL(2, ℤ)`-orbit. -/
@[simp]
lemma orbit_mk_int_vadd (n : ℤ) (z : ℍ) :
    (Quotient.mk'' ((n : ℝ) +ᵥ z) : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) =
      Quotient.mk'' z :=
  Quotient.sound' ⟨_root_.ModularGroup.T ^ n, UpperHalfPlane.modular_T_zpow_smul z n⟩

/-- Translation by `r` carries a point of `𝒟` on the line `re = -r / 2` into `𝒟`. -/
lemma vadd_mem_fd_of_re_eq {r : ℝ} {p : ℍ} (hp : p ∈ 𝒟) (hre : p.re = -r / 2) : r +ᵥ p ∈ 𝒟 := by
  -- the translate keeps the modulus, and its real part is the mirror image `-p.re` of `p`'s
  have hmirror : (r +ᵥ p).re = -p.re := by
    rw [vadd_re, hre]
    ring
  refine ⟨normSq_coe_vadd_of_re_eq hre ▸ hp.1, ?_⟩
  rw [hmirror, abs_neg]
  exact hp.2

/-- Distinct points of the **open** fundamental domain lie in distinct `SL(2, ℤ)`-orbits: the
orbit map is injective there. This is the Second Fundamental Domain Lemma
(`ModularGroup.eq_smul_self_of_mem_fdo_mem_fdo`) restated as injectivity, which is the form the
orbit-indexed valence formula needs. It fails on the closed domain `𝒟`, whose boundary is
identified with itself by `T` and `S`. -/
lemma orbit_mk_injOn_fdo :
    Set.InjOn (fun p : ℍ ↦ (Quotient.mk'' p : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ)) 𝒟ᵒ := by
  intro p hp q hq hpq
  obtain ⟨g, hg⟩ := Quotient.exact' hpq
  have hg' : g • q = p := hg
  have hgq : g • q ∈ 𝒟ᵒ := by rw [hg']; exact hp
  exact hg'.symm.trans (_root_.ModularGroup.eq_smul_self_of_mem_fdo_mem_fdo hq hgq).symm

/-! ### The boundary identifications of the closed fundamental domain

The values of the corner points and of the finitely many group elements that can move a point of
`𝒟` inside `𝒟` (classified by `ModularGroup.cases_of_mem_fd_smul_mem_fd`). -/

private lemma re_vadd_ρ : ((1 : ℝ) +ᵥ ρ : ℍ).re = 1 / 2 := by
  norm_num

private lemma S_smul_I : _root_.ModularGroup.S • (UpperHalfPlane.I : ℍ) = UpperHalfPlane.I :=
  _root_.ModularGroup.stabilizer_I.mpr (by simp)

private lemma ST_smul_ρ : (_root_.ModularGroup.S * _root_.ModularGroup.T) • (ρ : ℍ) = ρ :=
  _root_.ModularGroup.stabilizer_ρ.mpr (by simp)

private lemma T_inv_S_smul_ρ : (_root_.ModularGroup.T⁻¹ * _root_.ModularGroup.S) • (ρ : ℍ) = ρ :=
  _root_.ModularGroup.stabilizer_ρ.mpr (by simp)

private lemma S_smul_ρ : _root_.ModularGroup.S • (ρ : ℍ) = (1 : ℝ) +ᵥ ρ := by
  have h := T_inv_S_smul_ρ
  rw [mul_smul, inv_smul_eq_iff, modular_T_smul] at h
  exact h

private lemma S_smul_vadd_ρ : _root_.ModularGroup.S • ((1 : ℝ) +ᵥ ρ : ℍ) = ρ := by
  rw [← modular_T_smul, ← mul_smul]
  exact ST_smul_ρ

private lemma TST_smul_ρ :
    (_root_.ModularGroup.T * _root_.ModularGroup.S * _root_.ModularGroup.T) • (ρ : ℍ) =
      (1 : ℝ) +ᵥ ρ := by
  rw [mul_smul, modular_T_smul, mul_smul, S_smul_vadd_ρ, modular_T_smul]

/-- The inversion `S` scales the norm of every point by its reciprocal.

Not `@[simp]`: the simpNF linter rewrites the stated LHS `‖↑(ModularGroup.S • p)‖` through the
unconditional simp lemma `ModularGroup.sl_moeb` to `‖↑((ModularGroup.S : GL (Fin 2) ℝ) • p)‖`
(the `GL (Fin 2) ℝ`-lifted action), which is not how any call site in this development states
the `S`-action, so tagging would make the lemma unusable via plain `rw`. -/
lemma norm_coe_S_smul (p : ℍ) :
    ‖((_root_.ModularGroup.S • p : ℍ) : ℂ)‖ = ‖(p : ℂ)‖⁻¹ := by
  rw [modular_S_smul, coe_mk, norm_inv, norm_neg]

/-- The unit-circle specialization of `norm_coe_S_smul`: on the unit circle, `S` keeps the
norm at `1`. -/
lemma norm_coe_S_smul_of_norm_eq_one {p : ℍ} (hp : ‖(p : ℂ)‖ = 1) :
    ‖((_root_.ModularGroup.S • p : ℍ) : ℂ)‖ = 1 := by
  rw [norm_coe_S_smul, hp, inv_one]

/-- The unit-circle specialization of `ModularGroup.re_S_smul`: on the unit circle, `S` negates
the real part. -/
lemma re_S_smul_of_norm_eq_one {p : ℍ} (hp : ‖(p : ℂ)‖ = 1) :
    (_root_.ModularGroup.S • p).re = -p.re := by
  rw [_root_.ModularGroup.re_S_smul, Complex.normSq_eq_norm_sq, hp, one_pow, div_one]

/-- On the unit circle a point with the fundamental domain's real-part bound is carried into
the closed fundamental domain by the inversion: the norm stays at `1`, and the real-part
bound is symmetric under the sign flip. -/
lemma S_smul_mem_fd_of_norm_eq_one {p : ℍ} (hre : |p.re| ≤ 1 / 2) (hnorm : ‖(p : ℂ)‖ = 1) :
    _root_.ModularGroup.S • p ∈ 𝒟 := by
  refine ⟨?_, ?_⟩
  · rw [Complex.normSq_eq_norm_sq, norm_coe_S_smul_of_norm_eq_one hnorm]
    norm_num
  · rw [re_S_smul_of_norm_eq_one hnorm, abs_neg]
    exact hre

/-- A point of the closed fundamental domain lying in the `SL(2, ℤ)`-orbit of `i` is `i`
itself: the boundary identifications of `𝒟` fix `i`. -/
@[simp]
lemma orbit_mk_eq_I_iff {p : ℍ} (hp : p ∈ 𝒟) :
    (Quotient.mk'' p : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' UpperHalfPlane.I ↔
      p = UpperHalfPlane.I := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g • (UpperHalfPlane.I : ℍ) = p := Quotient.exact' h
  rcases _root_.ModularGroup.cases_of_mem_fd_smul_mem_fd _root_.ModularGroup.I_mem_fd hp with
    hg | ⟨-, hre⟩ | ⟨-, hre⟩ | ⟨hg, -⟩ | ⟨-, hI⟩ | ⟨-, hI⟩ | ⟨-, hI⟩ | ⟨-, hI⟩ | ⟨-, hI⟩ | ⟨-, hI⟩
  · exact (smul_eq_smul_of_eq_or_eq_neg hg).trans (one_smul _ _)
  · norm_num at hre
  · norm_num at hre
  · exact (smul_eq_smul_of_eq_or_eq_neg hg).trans S_smul_I
  · exact absurd hI I_ne_vadd_ρ
  · exact absurd hI I_ne_vadd_ρ
  · exact absurd hI I_ne_vadd_ρ
  · exact absurd hI I_ne_ρ
  · exact absurd hI I_ne_ρ
  · exact absurd hI I_ne_ρ

/-- A point of the closed fundamental domain lying in the `SL(2, ℤ)`-orbit of `ρ` is `ρ` or
its translate `ρ + 1`: the two corners the boundary identifications of `𝒟` exchange. -/
@[simp]
lemma orbit_mk_eq_ρ_iff {p : ℍ} (hp : p ∈ 𝒟) :
    (Quotient.mk'' p : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) = Quotient.mk'' ρ ↔
      p = ρ ∨ p = (1 : ℝ) +ᵥ ρ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (· ▸ rfl) (· ▸ by simpa using orbit_mk_int_vadd 1 ρ)⟩
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g • (ρ : ℍ) = p := Quotient.exact' h
  rcases _root_.ModularGroup.cases_of_mem_fd_smul_mem_fd _root_.ModularGroup.ρ_mem_fd hp with
    hg | ⟨hg, -⟩ | ⟨-, hre⟩ | ⟨hg, -⟩ | ⟨-, hρ⟩ | ⟨-, hρ⟩ | ⟨-, hρ⟩ | ⟨hg, -⟩ | ⟨hg, -⟩ | ⟨hg, -⟩
  · exact .inl <| (smul_eq_smul_of_eq_or_eq_neg hg).trans (one_smul _ _)
  · exact .inr <| (smul_eq_smul_of_eq_or_eq_neg hg).trans (modular_T_smul _)
  · norm_num at hre
  · exact .inr <| (smul_eq_smul_of_eq_or_eq_neg hg).trans S_smul_ρ
  · exact absurd hρ ρ_ne_vadd_ρ
  · exact absurd hρ ρ_ne_vadd_ρ
  · exact absurd hρ ρ_ne_vadd_ρ
  · exact .inl <| (smul_eq_smul_of_eq_or_eq_neg hg).trans ST_smul_ρ
  · exact .inr <| (smul_eq_smul_of_eq_or_eq_neg hg).trans TST_smul_ρ
  · exact .inl <| (smul_eq_smul_of_eq_or_eq_neg hg).trans T_inv_S_smul_ρ

/-- **The two elliptic orbits are distinct.** -/
theorem orbit_mk_I_ne_orbit_mk_ρ :
    (Quotient.mk'' UpperHalfPlane.I : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ) ≠ Quotient.mk'' ρ :=
  fun h ↦ I_ne_ρ ((orbit_mk_eq_I_iff _root_.ModularGroup.ρ_mem_fd).mp h.symm).symm

/-- The orbit map is injective on the part of `𝒟` left of the boundary identifications: the
points with `re < 1/2` which, if on the unit circle, have `re ≤ 0`. This drops the right
vertical edge, which `T` identifies with the left one, and the arc right of `i`, which `S` folds
onto the arc left of `i` while fixing `i`. -/
lemma orbit_mk_injOn_fd_left :
    Set.InjOn (fun p : ℍ ↦ (Quotient.mk'' p : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ))
      {p : ℍ | p ∈ 𝒟 ∧ p.re < 1 / 2 ∧ (‖(p : ℂ)‖ = 1 → p.re ≤ 0)} := by
  rintro p₁ ⟨hp₁fd, hp₁re, hp₁arc⟩ p₂ ⟨hp₂fd, hp₂re, hp₂arc⟩ h
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g • p₂ = p₁ := Quotient.exact' h
  rcases _root_.ModularGroup.cases_of_mem_fd_smul_mem_fd hp₂fd hp₁fd with
    hg | ⟨hg, hre⟩ | ⟨-, hre⟩ | ⟨hg, hnorm⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hg, rfl⟩ |
    ⟨hg, rfl⟩ | ⟨hg, rfl⟩
  · exact (smul_eq_smul_of_eq_or_eq_neg hg).trans (one_smul _ _)
  · rw [smul_eq_smul_of_eq_or_eq_neg hg, _root_.ModularGroup.re_T_smul, hre] at hp₁re
    norm_num at hp₁re
  · exact absurd hre hp₂re.ne
  · rw [smul_eq_smul_of_eq_or_eq_neg hg] at hp₁arc ⊢
    have h1 := hp₁arc (norm_coe_S_smul_of_norm_eq_one hnorm)
    rw [re_S_smul_of_norm_eq_one hnorm, neg_nonpos] at h1
    rw [eq_I_of_re_eq_zero hnorm ((hp₂arc hnorm).antisymm h1), S_smul_I]
  · exact absurd re_vadd_ρ hp₂re.ne
  · exact absurd re_vadd_ρ hp₂re.ne
  · exact absurd re_vadd_ρ hp₂re.ne
  · exact (smul_eq_smul_of_eq_or_eq_neg hg).trans ST_smul_ρ
  · exact absurd (by rw [smul_eq_smul_of_eq_or_eq_neg hg, TST_smul_ρ, re_vadd_ρ]) hp₁re.ne
  · exact (smul_eq_smul_of_eq_or_eq_neg hg).trans T_inv_S_smul_ρ

/-- Every `SL(2, ℤ)`-orbit of `ℍ` meets the part of `𝒟` left of the boundary identifications: the
points with `re < 1/2` which, if on the unit circle, have `re ≤ 0`. -/
lemma exists_smul_mem_fd_left (z : ℍ) :
    ∃ g : SL(2, ℤ), g • z ∈ 𝒟 ∧ (g • z).re < 1 / 2 ∧ (‖(↑(g • z) : ℂ)‖ = 1 → (g • z).re ≤ 0) := by
  -- move into `𝒟`, then off the arc right of `i` by `S` or off the right vertical edge by `T⁻¹`
  obtain ⟨g, hg⟩ := _root_.ModularGroup.exists_smul_mem_fd z
  by_cases harc : ‖(↑(g • z) : ℂ)‖ = 1 ∧ 0 < (g • z).re
  · refine ⟨_root_.ModularGroup.S * g, ?_⟩
    rw [mul_smul, re_S_smul_of_norm_eq_one harc.1]
    exact ⟨S_smul_mem_fd_of_norm_eq_one hg.2 harc.1, by linarith, fun _ ↦ by linarith⟩
  rcases (le_abs_self _).trans hg.2 |>.lt_or_eq with hlt | heq
  · exact ⟨g, hg, hlt, fun h ↦ not_lt.mp fun h' ↦ harc ⟨h, h'⟩⟩
  · refine ⟨_root_.ModularGroup.T ^ (-1 : ℤ) * g, ?_⟩
    rw [mul_smul, modular_T_zpow_smul, vadd_re, heq]
    exact ⟨vadd_mem_fd_of_re_eq hg (heq.trans (by norm_num)), by norm_num, fun _ ↦ by norm_num⟩

/-- `2 i` lies in the open fundamental domain, so only `±1` in `SL(2, ℤ)` fix it. -/
theorem twoI_mem_fdo : twoI ∈ 𝒟ᵒ := by
  refine ⟨?_, ?_⟩ <;> norm_num [Complex.normSq_apply, UpperHalfPlane.re]

end ModularGroup

end TauCeti

namespace ModularGroup

/-- The imaginary part of a translate of `z` by `SL(2, ℤ)` is either that of `z` or at most its
inverse: `Im (g • z) = Im z / |c z + d|²`, where `c = 0` forces `d² = 1` and `c ≠ 0` gives
`|c z + d|² ≥ c² (Im z)² ≥ (Im z)²`. -/
theorem im_smul_eq_or_le_inv (g : SL(2, ℤ)) (z : ℍ) :
    (g • z).im = z.im ∨ (g • z).im ≤ z.im⁻¹ := by
  have hz := z.im_pos
  have hden : 0 < Complex.normSq (denom g z) := Complex.normSq_pos.mpr (denom_ne_zero _ z)
  rw [im_smul_eq_div_normSq]
  by_cases hc : g 1 0 = 0
  · -- `c = 0` forces `a d = 1`, so `denom g z = d = ± 1`
    left
    have hdet := g.det_coe
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨-, h⟩ | ⟨-, h⟩ <;>
      simp [denom_apply, hc, h]
  · -- `c ≠ 0` gives `(Im z)² ≤ c² (Im z)² ≤ |denom g z|²`
    right
    have hc1 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ g 1 0 ^ 2 := by
        have := sq_pos_of_ne_zero hc
        omega
      exact_mod_cast this
    have hcz : ((g 1 0 : ℝ) * z.im) ^ 2 ≤ Complex.normSq (denom g z) := by
      simpa using z.c_mul_im_sq_le_normSq_denom g
    rw [div_le_iff₀ hden, inv_mul_eq_div, le_div_iff₀ hz]
    nlinarith

/-- The squared norm of the automorphy factor `c i + d` of `g = (a, b; c, d)` in `SL(2, ℤ)` at `i`
is `c ^ 2 + d ^ 2`. -/
theorem normSq_denom_I (g : SL(2, ℤ)) :
    Complex.normSq (denom g UpperHalfPlane.I) = ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℝ) := by
  rw [denom_apply, UpperHalfPlane.coe_I, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im]
  push_cast
  ring

/-- The imaginary part of the translate of `i` by `g = (a, b; c, d)` in `SL(2, ℤ)` is
`1 / (c ^ 2 + d ^ 2)`. -/
theorem im_smul_I (g : SL(2, ℤ)) :
    (g • UpperHalfPlane.I).im = 1 / ((g 1 0 ^ 2 + g 1 1 ^ 2 : ℤ) : ℝ) := by
  rw [im_smul_eq_div_normSq, normSq_denom_I, UpperHalfPlane.I_im]

end ModularGroup

namespace Matrix.SpecialLinearGroup

/-- The squared modulus of the image of i is the ratio of the squared row lengths
after mapping the entries to ℝ. -/
theorem normSq_smul_I {R : Type*} [CommRing R] [Algebra R ℝ] (g : SL(2, R)) :
    Complex.normSq ↑(g • UpperHalfPlane.I) =
      (algebraMap R ℝ (g 0 0) ^ 2 + algebraMap R ℝ (g 0 1) ^ 2) /
        (algebraMap R ℝ (g 1 0) ^ 2 + algebraMap R ℝ (g 1 1) ^ 2) := by
  rw [coe_specialLinearGroup_apply, coe_I, Complex.normSq_div]
  simp only [add_comm (_ * Complex.I) _, Complex.normSq_add_mul_I]
  rw [add_comm, add_comm (algebraMap R ℝ (g 1 1) ^ 2)]

end Matrix.SpecialLinearGroup

namespace TauCeti.ModularGroup

/-- Every translate of a point `x + i` by `PSL(2, ℤ)` has height at most `1`. -/
theorem im_smul_vadd_I_le_one (g : PSL(2, ℤ)) (x : ℝ) : (g • (x +ᵥ UpperHalfPlane.I)).im ≤ 1 := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  rw [pslMk_smul]
  rcases _root_.ModularGroup.im_smul_eq_or_le_inv γ (x +ᵥ UpperHalfPlane.I) with h | h
  · rw [h]
    simp
  · simpa using h

end TauCeti.ModularGroup

end
