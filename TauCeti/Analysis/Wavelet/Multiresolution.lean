/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.Topology.Algebra.InfiniteSum.Group

/-!
# Orthonormal multiresolution analyses and the refinement mask

A multiresolution analysis of `L²(ℝ)` is a nested sequence of closed subspaces `V j`, `j ∈ ℤ`, with
dense union and trivial intersection, such that `f ∈ V j` if and only if `f (2 ·) ∈ V (j + 1)`,
together with a scaling function `φ` whose integer translates form an orthonormal basis of `V 0`.
Every function of `V 1` then has the form `f (2 ·)` for a function `f` of `V 0`, and since
`V 0 ≤ V 1`, `φ` itself lies in `V 1`; expanding it in the orthonormal basis `φ_{1,n}` of `V 1`
gives the *refinement equation* `φ = ∑ₙ hₙ φ(2 · − n)`, whose coefficients `hₙ` are the
*refinement mask*. The mask is the starting point of the construction of the wavelet of `φ`.

We write `g_{j,k}` for the atom `2^{j/2} g(2^j · − k)` (`TauCeti.waveletAtom`), so that the atoms
`φ_{j,k}` have the norm of `φ` and the refinement equation reads `φ = ∑ₙ (hₙ / √2) φ_{1,n}`. With
this normalization the mask of the Haar scaling function, the indicator of `[0, 1)`, is
`h₀ = h₁ = 1`.

## Main definitions

* `TauCeti.L2R`: the Hilbert space `L²(ℝ)`.
* `TauCeti.waveletAtom j k`: the linear isometric equivalence `g ↦ 2^{j/2} g(2^j · − k)` of
  `L²(ℝ)`, translation by `k` followed by the normalized dilation by `2^{−j}`.
* `TauCeti.IsOrthonormalMRA V φ`: `V` is an orthonormal multiresolution analysis of `L²(ℝ)` with
  scaling function `φ`.
* `TauCeti.refinementMask φ`: the coefficients `hₙ = √2 ⟪φ_{1,n}, φ⟫`.

## Main results

* `TauCeti.coeFn_waveletAtom`: the atom is almost everywhere `2^{j/2} g(2^j · − k)`.
* `TauCeti.setLIntegral_eNorm_waveletAtom_sq`: the energy of the atom on the preimage of a set `s`
  under `x ↦ 2^j x − k` is the energy of `g` on `s`.
* `TauCeti.waveletAtom_eq_translateLp`: `g_{j,k}` is the translate of `g_{j,0}` by `2^{−j} k`.
* `TauCeti.waveletAtom_waveletAtom`: atoms of atoms of level at least `0` are atoms.
* `HasSum.smul_waveletAtom`: a two-scale relation passes to all levels.
* `TauCeti.ae_waveletAtom_eq_zero_of_notMem_Icc`: the support of an atom.
* `TauCeti.orthonormal_waveletAtom` and
  `TauCeti.IsOrthonormalMRA.topologicalClosure_span_waveletAtom`: at every level `j : ℤ` the atoms
  `φ_{j,n}` are orthonormal with closed span `V j`.
* `TauCeti.IsOrthonormalMRA.hasSum_refinementMask`: the refinement equation
  `φ = ∑ₙ (hₙ / √2) φ_{1,n}`.
* `Orthonormal.eq_refinementMask_of_hasSum` and `Orthonormal.hasSum_mask_mul_mask`: if the
  integer translates of `φ` are orthonormal, the coefficients of a refinement equation of `φ` are
  unique and satisfy the orthogonality relations `∑ₙ hₙ h_{n+2k} = 2 δ_{k,0}`.
* `TauCeti.exists_refinementMask`: the scaling function of an orthonormal multiresolution analysis
  satisfies a refinement equation whose mask has these orthogonality relations.
* `TauCeti.refinementMask_eq_zero_of_lt_abs` and `TauCeti.exists_finite_refinementMask`: a scaling
  function vanishing outside `[-R, R]` has `hₙ = 0` for `|n| > 3R`, so its mask is finite.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, Def. 2.2.1 and §2.6 ((2.6.5)–(2.6.7), Lemma 2.6.1).
* R. A. DeVore, *Nonlinear approximation*, Acta Numerica 7 (1998), 51–150, §7.2.
-/

public section

open MeasureTheory Measure Set
open scoped InnerProductSpace RealInnerProductSpace

namespace TauCeti

/-- The Hilbert space `L²(ℝ)` of real square-integrable functions on the real line. -/
abbrev L2R : Type := Lp ℝ 2 (volume : Measure ℝ)

/-- The **wavelet atom** map `g ↦ g_{j,k} = 2^{j/2} g(2^j · − k)` of `L²(ℝ)`
(`TauCeti.coeFn_waveletAtom`): the translation `g ↦ g (· − k)` followed by the normalized
dilation by `2^{−j}`. It is a linear isometric equivalence, so the atoms of `g` have the norm of
`g`. -/
noncomputable def waveletAtom (j k : ℤ) : L2R ≃ₗᵢ[ℝ] L2R :=
  (translateLp volume 2 (-(k : ℝ))).trans
    (dilateLp volume ℝ 2 ((2 : ℝ) ^ (-j)) (zpow_pos two_pos _))

/-- The atom `g_{j,k}` is the normalized dilation by `2^{−j}` of the translate `g (· − k)`. -/
theorem waveletAtom_apply (j k : ℤ) (g : L2R) :
    waveletAtom j k g =
      dilateLp volume ℝ 2 ((2 : ℝ) ^ (-j)) (zpow_pos two_pos _)
        (translateLp volume 2 (-(k : ℝ)) g) :=
  (rfl)

/-- The atom `g_{j,k}` of a class with representative `u` is almost everywhere
`2^{j/2} u(2^j · − k)`. -/
theorem coeFn_waveletAtom_of_ae_eq (j k : ℤ) {g : L2R} {u : ℝ → ℝ} (hg : g =ᵐ[volume] u) :
    waveletAtom j k g =ᵐ[volume] fun x ↦ (2 : ℝ) ^ ((j : ℝ) / 2) * u (2 ^ j * x - k) := by
  have htr : translateLp volume 2 (-(k : ℝ)) g =ᵐ[volume] fun y ↦ u (y - k) := by
    filter_upwards [coeFn_translateLp (mu := volume) (-(k : ℝ)) g,
      (measurePreserving_add_right volume (-(k : ℝ))).quasiMeasurePreserving.ae_eq_comp hg]
      with y h₁ h₂
    simp only [Function.comp_apply] at h₁ h₂
    rw [h₁, h₂, sub_eq_add_neg]
  have hc : ((2 : ℝ) ^ (-j)) ^ (-((Module.finrank ℝ ℝ : ℝ) / (2 : ENNReal).toReal)) =
      2 ^ ((j : ℝ) / 2) := by
    rw [Module.finrank_self, ENNReal.toReal_ofNat, ← Real.rpow_intCast,
      ← Real.rpow_mul two_pos.le]
    congr 1
    push_cast
    ring
  filter_upwards [coeFn_dilateLp_of_ae_eq (𝕜 := ℝ) (zpow_pos two_pos (-j)) htr] with x hx
  have hx' : ((2 : ℝ) ^ (-j))⁻¹ • x = 2 ^ j * x := by rw [zpow_neg, inv_inv, smul_eq_mul]
  rw [waveletAtom_apply, hx, hc, hx', smul_eq_mul]

/-- The atom `g_{j,k}` is almost everywhere `2^{j/2} g(2^j · − k)`. -/
theorem coeFn_waveletAtom (j k : ℤ) (g : L2R) :
    waveletAtom j k g =ᵐ[volume] fun x ↦ (2 : ℝ) ^ ((j : ℝ) / 2) * g (2 ^ j * x - k) :=
  coeFn_waveletAtom_of_ae_eq j k (Filter.EventuallyEq.refl _ _)

/-- The energy of the atom `f_{j,k}` on the preimage of `s` under `x ↦ 2^j x - k` is the energy of
`f` on `s`. The set `s` need not be measurable. -/
theorem setLIntegral_eNorm_waveletAtom_sq (j k : ℤ) (f : L2R) (s : Set ℝ) :
    ∫⁻ x in (fun x ↦ (2 : ℝ) ^ j * x - k) ⁻¹' s, ‖waveletAtom j k f x‖ₑ ^ 2 =
      ∫⁻ x in s, ‖f x‖ₑ ^ 2 := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have h := setLIntegral_comp_add_smul volume (fun x ↦ ‖f x‖ₑ ^ 2) (-(k : ℝ)) h2.ne' s
  simp only [smul_eq_mul, neg_add_eq_sub, Module.finrank_self, pow_one] at h
  have hsq : ‖(2 : ℝ) ^ ((j : ℝ) / 2)‖ₑ ^ 2 = ENNReal.ofReal (2 ^ j) := by
    rw [Real.eNorm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity),
      Real.rpow_div_two_sq two_pos.le, Real.rpow_intCast]
  calc _ = ∫⁻ x in (fun x ↦ (2 : ℝ) ^ j * x - k) ⁻¹' s,
        ENNReal.ofReal (2 ^ j) * ‖f (2 ^ j * x - k)‖ₑ ^ 2 := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [coeFn_waveletAtom j k f] with x hx
        rw [hx, eNorm_mul, mul_pow, hsq]
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by finiteness), h, ← mul_assoc,
          ← ENNReal.ofReal_mul h2.le, abs_of_pos (by positivity), mul_inv_cancel₀ h2.ne',
          ENNReal.ofReal_one, one_mul]

/-- A finite combination of atoms of level `j` is almost everywhere
`2^{j/2} ∑ᵢ cᵢ g(2^j · − kᵢ)`. -/
theorem coeFn_sum_smul_waveletAtom {ι : Type*} (s : Finset ι) (c : ι → ℝ) (j : ℤ) (k : ι → ℤ)
    (g : L2R) :
    (∑ i ∈ s, c i • waveletAtom j (k i) g : L2R) =ᵐ[volume]
      fun x ↦ (2 : ℝ) ^ ((j : ℝ) / 2) * ∑ i ∈ s, c i * g (2 ^ j * x - k i) := by
  have h : ∀ᵐ x : ℝ, ∀ i ∈ s, (c i • waveletAtom j (k i) g : L2R) x =
      c i * ((2 : ℝ) ^ ((j : ℝ) / 2) * g (2 ^ j * x - k i)) := by
    refine (ae_ball_iff s.countable_toSet).2 fun i _ ↦ ?_
    filter_upwards [Lp.coeFn_smul (c i) (waveletAtom j (k i) g), coeFn_waveletAtom j (k i) g]
      with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum s fun i ↦ c i • waveletAtom j (k i) g, h] with x h₁ h₂
  rw [h₁, Finset.sum_apply, Finset.sum_congr rfl h₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

/-- If `g` vanishes almost everywhere outside `[A, B]`, then the atom `g_{j,k}` vanishes almost
everywhere outside `[2^{−j} (A + k), 2^{−j} (B + k)]`. -/
theorem ae_waveletAtom_eq_zero_of_notMem_Icc {g : L2R} {A B : ℝ}
    (hg : ∀ᵐ y : ℝ, y ∉ Icc A B → g y = 0) (j k : ℤ) :
    ∀ᵐ x : ℝ, x ∉ Icc ((A + k) / 2 ^ j) ((B + k) / 2 ^ j) → waveletAtom j k g x = 0 := by
  have hu : g =ᵐ[volume] (Icc A B).indicator g := by
    filter_upwards [hg] with y hy
    by_cases h : y ∈ Icc A B
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hy h]
  filter_upwards [coeFn_waveletAtom_of_ae_eq j k hu] with x hx hxn
  have h2 : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  rw [hx, indicator_of_notMem, mul_zero]
  refine fun hmem ↦ hxn ?_
  rw [mem_Icc, div_le_iff₀' h2, le_div_iff₀' h2]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- The atom of level `0` and shift `0` is the function itself. -/
@[simp]
theorem waveletAtom_zero_zero (g : L2R) : waveletAtom 0 0 g = g := by
  simp [waveletAtom_apply]

/-- Rescaling an atom: `(g_{j',k})_{j,0} = g_{j+j',k}`. -/
@[simp]
theorem waveletAtom_shift_zero_waveletAtom (j j' k : ℤ) (g : L2R) :
    waveletAtom j 0 (waveletAtom j' k g) = waveletAtom (j + j') k g := by
  have h : (2 : ℝ) ^ (-(j + j')) = 2 ^ (-j) * 2 ^ (-j') := by
    rw [neg_add, zpow_add₀ two_ne_zero]
  rw [waveletAtom_apply, waveletAtom_apply, waveletAtom_apply, Int.cast_zero, neg_zero,
    translateLp_zero, ← LinearIsometryEquiv.trans_apply, ← dilateLp_mul]
  congr 2
  exact h.symm

/-- The atom of level `0` and shift `k` is the translation `g ↦ g (· − k)`. -/
theorem waveletAtom_zero_left (k : ℤ) : waveletAtom 0 k = translateLp volume 2 (-(k : ℝ)) := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  rw [waveletAtom_apply]
  simp only [neg_zero, zpow_zero, dilateLp_one]

/-- The atom `g_{j,k}` is the translate of `g_{j,0}` by `2^{-j} k`. -/
theorem waveletAtom_eq_translateLp (j k : ℤ) (g : L2R) :
    waveletAtom j k g = translateLp volume 2 (-(k * (2 : ℝ) ^ (-j))) (waveletAtom j 0 g) := by
  rw [waveletAtom_apply, waveletAtom_apply, translateLp_dilateLp]
  congr 1
  have : (2 : ℝ) ^ (-j) ≠ 0 := by positivity
  rw [Int.cast_zero, neg_zero, translateLp_zero, smul_eq_mul]
  congr 1
  field_simp

/-- Translating an atom of level `j ≥ 0` by an integer: `(g_{j,n})_{0,k} = g_{j,n+2^j k}`. -/
theorem waveletAtom_level_zero_waveletAtom (j : ℕ) (k n : ℤ) (g : L2R) :
    waveletAtom 0 k (waveletAtom j n g) = waveletAtom j (n + 2 ^ j * k) g := by
  rw [waveletAtom_zero_left, waveletAtom_apply, waveletAtom_apply, translateLp_dilateLp,
    ← LinearIsometryEquiv.trans_apply (translateLp volume 2 (-(n : ℝ))), ← translateLp_add]
  congr 3
  rw [smul_eq_mul, zpow_neg, inv_inv, zpow_natCast]
  push_cast
  ring

/-- Translating an atom of level `1` by an integer: `(g_{1,n})_{0,k} = g_{1,n+2k}`. -/
@[simp]
theorem waveletAtom_zero_waveletAtom_one (k n : ℤ) (g : L2R) :
    waveletAtom 0 k (waveletAtom 1 n g) = waveletAtom 1 (n + 2 * k) g := by
  simpa using waveletAtom_level_zero_waveletAtom 1 k n g

/-- Atoms of an atom of level `j ≥ 0`: `(g_{j,n})_{i,k} = g_{i+j,n+2^j k}`. -/
theorem waveletAtom_waveletAtom (i k n : ℤ) (j : ℕ) (g : L2R) :
    waveletAtom i k (waveletAtom j n g) = waveletAtom (i + j) (n + 2 ^ j * k) g := by
  have h := waveletAtom_shift_zero_waveletAtom i 0 k (waveletAtom j n g)
  rw [add_zero] at h
  rw [← h, waveletAtom_level_zero_waveletAtom, waveletAtom_shift_zero_waveletAtom]

/-- Atoms of a translate: `(g_{0,n})_{i,k} = g_{i,n+k}`. -/
@[simp]
theorem waveletAtom_waveletAtom_zero (i k n : ℤ) (g : L2R) :
    waveletAtom i k (waveletAtom 0 n g) = waveletAtom i (n + k) g := by
  simpa using waveletAtom_waveletAtom i k n 0 g

/-- The inverse of the dilation by `2^{−j}` is the dilation by `2^j`. -/
@[simp]
theorem waveletAtom_zero_right_symm (j : ℤ) : (waveletAtom j 0).symm = waveletAtom (-j) 0 :=
  LinearIsometryEquiv.ext fun g ↦ (LinearIsometryEquiv.symm_apply_eq _).2 <| by simp

/-- The inverse of the translation by `k` is the translation by `−k`. -/
@[simp]
theorem waveletAtom_zero_left_symm (k : ℤ) : (waveletAtom 0 k).symm = waveletAtom 0 (-k) :=
  LinearIsometryEquiv.ext fun g ↦ (LinearIsometryEquiv.symm_apply_eq _).2 <| by simp

/-- If `g = ∑ₙ cₙ f_{1,n}`, then `g_{j,k} = ∑ₙ cₙ f_{j+1,n+2k}` for every level `j` and shift `k`:
a two-scale relation passes to all levels. -/
theorem _root_.HasSum.smul_waveletAtom {c : ℤ → ℝ} {f g : L2R}
    (h : HasSum (fun n : ℤ ↦ c n • waveletAtom 1 n f) g) (j k : ℤ) :
    HasSum (fun n : ℤ ↦ c n • waveletAtom (j + 1) (n + 2 * k) f) (waveletAtom j k g) := by
  refine (h.mapL (waveletAtom j k : L2R →L[ℝ] L2R)).congr_fun fun n ↦ ?_
  have := waveletAtom_waveletAtom j k n 1 f
  simp only [Nat.cast_one, pow_one] at this
  simp [this]

/-- If the integer translates `g (· − k)` of `g` are orthonormal, then so are the atoms `g_{j,k}`,
`k ∈ ℤ`, of every level `j`. -/
theorem orthonormal_waveletAtom {g : L2R} (hg : Orthonormal ℝ fun k : ℤ ↦ waveletAtom 0 k g)
    (j : ℤ) : Orthonormal ℝ fun k : ℤ ↦ waveletAtom j k g := by
  convert hg.comp_linearIsometryEquiv (waveletAtom j 0) using 2 with k
  rw [Function.comp_apply, waveletAtom_shift_zero_waveletAtom, add_zero]

/-- An **orthonormal multiresolution analysis** of `L²(ℝ)` with scaling function `φ`: a nested
sequence of closed subspaces `V j`, `j ∈ ℤ`, with dense union and trivial intersection, such that
`f ∈ V j` if and only if `f(2 ·)` (normalized, `TauCeti.waveletAtom 1 0 f`) lies in `V (j + 1)`,
and such that the integer translates `φ (· − k)` of `φ` are an orthonormal family with closed span
`V 0`. -/
structure IsOrthonormalMRA (V : ℤ → Submodule ℝ L2R) (φ : L2R) : Prop where
  /-- The spaces are nested. -/
  le_succ : ∀ j, V j ≤ V (j + 1)
  /-- Each space is closed. -/
  isClosed : ∀ j, IsClosed (V j : Set L2R)
  /-- The union of the spaces is dense. -/
  dense : (⨆ j, V j).topologicalClosure = ⊤
  /-- The intersection of the spaces is trivial. -/
  iInf_eq_bot : ⨅ j, V j = ⊥
  /-- `f ∈ V j` if and only if `f (2 ·) ∈ V (j + 1)`. -/
  scale : ∀ j (f : L2R), f ∈ V j ↔ waveletAtom 1 0 f ∈ V (j + 1)
  /-- The integer translates of the scaling function are orthonormal. -/
  orthonormal : Orthonormal ℝ fun k : ℤ ↦ waveletAtom 0 k φ
  /-- The integer translates of the scaling function span a dense subspace of `V 0`. -/
  span_eq : (Submodule.span ℝ (range fun k : ℤ ↦ waveletAtom 0 k φ)).topologicalClosure = V 0

namespace IsOrthonormalMRA

variable {V : ℤ → Submodule ℝ L2R} {φ : L2R}

/-- The scaling function lies in `V 0`. -/
theorem mem_zero (hV : IsOrthonormalMRA V φ) : φ ∈ V 0 := by
  rw [← hV.span_eq]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, ?_⟩)
  exact waveletAtom_zero_zero φ

/-- The `j`-fold scaling relation, for every `j : ℤ`: `f(2^j ·) ∈ V (i + j)` if and only if
`f ∈ V i`. -/
theorem waveletAtom_mem_iff (hV : IsOrthonormalMRA V φ) (i j : ℤ) (f : L2R) :
    waveletAtom j 0 f ∈ V (i + j) ↔ f ∈ V i := by
  induction j with
  | zero => rw [add_zero, waveletAtom_zero_zero]
  | succ n ih =>
    rw [← ih, hV.scale (i + n), waveletAtom_shift_zero_waveletAtom, add_assoc, add_comm 1 (n : ℤ)]
  | pred n ih =>
    rw [← ih, hV.scale (i + (-n - 1)), waveletAtom_shift_zero_waveletAtom, add_assoc,
      sub_add_cancel, add_sub_cancel]

/-- The space `V (i + j)` is the image of `V i` under `f ↦ f(2^j ·)`. -/
theorem map_waveletAtom (hV : IsOrthonormalMRA V φ) (i j : ℤ) :
    (V i).map (waveletAtom j 0).toLinearEquiv.toLinearMap = V (i + j) := by
  ext g
  refine ⟨?_, fun hg ↦ ⟨(waveletAtom j 0).symm g, ?_, by simp⟩⟩
  · rintro ⟨f, hf, rfl⟩
    exact (hV.waveletAtom_mem_iff i j f).2 hf
  · rw [SetLike.mem_coe, ← hV.waveletAtom_mem_iff i j, LinearIsometryEquiv.apply_symm_apply]
    exact hg

/-- The atoms `φ_{j,n}`, `n ∈ ℤ`, of level `j` span a dense subspace of `V j`. -/
theorem topologicalClosure_span_waveletAtom (hV : IsOrthonormalMRA V φ) (j : ℤ) :
    (Submodule.span ℝ (range fun n : ℤ ↦ waveletAtom j n φ)).topologicalClosure = V j := by
  have hrange : (range fun n : ℤ ↦ waveletAtom j n φ) =
      (waveletAtom j 0).toLinearEquiv.toLinearMap '' range fun k : ℤ ↦ waveletAtom 0 k φ := by
    rw [← range_comp]
    congr 1
    ext n
    simp
  have hmap := hV.map_waveletAtom 0 j
  rw [zero_add] at hmap
  rw [← hmap, ← hV.span_eq, hrange, Submodule.span_image]
  refine SetLike.coe_injective ?_
  simp only [Submodule.topologicalClosure_coe, Submodule.map_coe]
  simpa using ((waveletAtom j 0).toHomeomorph.image_closure _).symm

/-- The spaces of a multiresolution analysis increase with the level. -/
protected theorem monotone (hV : IsOrthonormalMRA V φ) : Monotone V :=
  monotone_int_of_le_succ hV.le_succ

/-- The atoms `φ_{j,k}` of the scaling function lie in `V j`. -/
theorem waveletAtom_mem (hV : IsOrthonormalMRA V φ) (j k : ℤ) : waveletAtom j k φ ∈ V j :=
  hV.topologicalClosure_span_waveletAtom j ▸
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

/-- A function orthogonal to all `V j` of level at least `j₀` vanishes. -/
theorem eq_zero_of_forall_mem_orthogonal (hV : IsOrthonormalMRA V φ) {f : L2R} (j₀ : ℤ)
    (hf : ∀ j ≥ j₀, f ∈ (V j)ᗮ) : f = 0 := by
  have h1 : f ∈ (⨆ j, V j)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    exact fun j ↦
      Submodule.orthogonal_le (hV.monotone (le_max_left j j₀)) (hf _ (le_max_right _ _))
  rwa [← Submodule.orthogonal_closure, hV.dense, Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot] at h1

end IsOrthonormalMRA

/-- The **refinement mask** of `φ`: the coefficients `hₙ = √2 ⟪φ_{1,n}, φ⟫`. For the scaling
function of an orthonormal multiresolution analysis they are the coefficients of the refinement
equation `φ = ∑ₙ (hₙ / √2) φ_{1,n}` (`TauCeti.IsOrthonormalMRA.hasSum_refinementMask`). -/
noncomputable def refinementMask (φ : L2R) (n : ℤ) : ℝ :=
  √2 * ⟪waveletAtom 1 n φ, φ⟫

/-- The refinement mask is `hₙ = √2 ⟪φ_{1,n}, φ⟫`. -/
theorem refinementMask_def (φ : L2R) (n : ℤ) :
    refinementMask φ n = √2 * ⟪waveletAtom 1 n φ, φ⟫ :=
  (rfl)

/-- The coefficient of `φ_{1,n}` in the refinement equation is `hₙ / √2 = ⟪φ_{1,n}, φ⟫`. -/
theorem refinementMask_div_sqrt_two (φ : L2R) (n : ℤ) :
    refinementMask φ n / √2 = ⟪waveletAtom 1 n φ, φ⟫ := by
  rw [refinementMask_def, mul_div_cancel_left₀ _ (by positivity)]

/-- The coefficients of a refinement equation are unique: if the integer translates of `φ` are
orthonormal, they are the refinement mask. -/
theorem _root_.Orthonormal.eq_refinementMask_of_hasSum {φ : L2R}
    (ho : Orthonormal ℝ fun k : ℤ ↦ waveletAtom 0 k φ) {h : ℤ → ℝ}
    (hh : HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ) : h = refinementMask φ := by
  ext n
  have h₂ : (√2 : ℝ) ≠ 0 := by positivity
  rw [← div_left_inj₀ h₂, refinementMask_div_sqrt_two]
  exact ((orthonormal_waveletAtom ho 1).inner_eq_of_hasSum hh n).symm

/-- **Orthogonality relations of a mask.** If the integer translates of `φ` are orthonormal and
`φ = ∑ₙ hₙ φ(2 · − n)`, then `∑ₙ hₙ h_{n+2k} = 2 δ_{k,0}`. -/
theorem _root_.Orthonormal.hasSum_mask_mul_mask {φ : L2R}
    (ho : Orthonormal ℝ fun k : ℤ ↦ waveletAtom 0 k φ) {h : ℤ → ℝ}
    (hφ : HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ) (k : ℤ) :
    HasSum (fun n : ℤ ↦ h n * h (n + 2 * k)) (if k = 0 then 2 else 0) := by
  -- translating the refinement equation by `-k` shifts its coefficients by `2k`
  have h2 : HasSum (fun n : ℤ ↦ (h (n + 2 * k) / √2) • waveletAtom 1 n φ)
      (waveletAtom 0 (-k) φ) :=
    ((hasSum_add_right_iff_hasSum_sub (fun m n ↦ (h m / √2) • waveletAtom 1 n φ) (2 * -k)).1
      (hφ.smul_waveletAtom 0 (-k))).congr_fun fun n ↦ by simp
  have h3 := ((orthonormal_waveletAtom ho 1).hasSum_conj_mul_of_hasSum hφ h2).mul_left 2
  have h4 := orthonormal_iff_ite.1 ho 0 (-k)
  simp only [waveletAtom_zero_zero, zero_eq_neg] at h4
  rw [h4] at h3
  convert h3.congr_fun fun n ↦ ?_ using 1
  · split_ifs <;> simp
  · rw [conj_trivial, div_mul_div_comm, Real.mul_self_sqrt two_pos.le]
    ring

namespace IsOrthonormalMRA

variable {V : ℤ → Submodule ℝ L2R} {φ : L2R}

/-- **The refinement equation** `φ = ∑ₙ (hₙ / √2) φ_{1,n}`, that is `φ = ∑ₙ hₙ φ(2 · − n)`, for
the scaling function of an orthonormal multiresolution analysis. -/
theorem hasSum_refinementMask (hV : IsOrthonormalMRA V φ) :
    HasSum (fun n : ℤ ↦ (refinementMask φ n / √2) • waveletAtom 1 n φ) φ := by
  simp_rw [refinementMask_div_sqrt_two]
  refine (orthonormal_waveletAtom hV.orthonormal 1).hasSum_inner_smul_of_mem_topologicalClosure ?_
  rw [hV.topologicalClosure_span_waveletAtom 1]
  exact hV.le_succ 0 hV.mem_zero

/-- **Orthogonality relations of the refinement mask**: `∑ₙ hₙ h_{n+2k} = 2 δ_{k,0}`. They express
the orthonormality of the translates `φ (· − k)` through the refinement equation. -/
theorem hasSum_refinementMask_mul_refinementMask (hV : IsOrthonormalMRA V φ) (k : ℤ) :
    HasSum (fun n : ℤ ↦ refinementMask φ n * refinementMask φ (n + 2 * k))
      (if k = 0 then 2 else 0) :=
  hV.orthonormal.hasSum_mask_mul_mask hV.hasSum_refinementMask k

end IsOrthonormalMRA

/-- **The refinement mask** of the scaling function of an orthonormal multiresolution analysis:
`φ = ∑ₙ hₙ φ(2 · − n)` in `L²(ℝ)`, written `φ = ∑ₙ (hₙ / √2) φ_{1,n}`, with
`∑ₙ hₙ h_{n+2k} = 2 δ_{k,0}`. -/
theorem exists_refinementMask {V : ℤ → Submodule ℝ L2R} {φ : L2R} (hV : IsOrthonormalMRA V φ) :
    ∃ h : ℤ → ℝ, HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ ∧
      ∀ k : ℤ, HasSum (fun n : ℤ ↦ h n * h (n + 2 * k)) (if k = 0 then 2 else 0) :=
  ⟨refinementMask φ, hV.hasSum_refinementMask, hV.hasSum_refinementMask_mul_refinementMask⟩

/-- A function vanishing almost everywhere outside `[-R, R]` has refinement mask `hₙ = 0` for
`|n| > 3R`: the atom `φ_{1,n}` then vanishes almost everywhere on `[-R, R]`. -/
theorem refinementMask_eq_zero_of_lt_abs {φ : L2R} {R : ℝ}
    (hR : ∀ᵐ y : ℝ, R < |y| → φ y = 0) {n : ℤ} (hn : 3 * R < |(n : ℝ)|) :
    refinementMask φ n = 0 := by
  set u : ℝ → ℝ := {y | |y| ≤ R}.indicator φ with hu
  have hφu : φ =ᵐ[volume] u := by
    filter_upwards [hR] with y hy
    simp only [hu, indicator_apply, mem_ofPred_eq]
    split_ifs with h
    · rfl
    · exact hy (not_le.1 h)
  have hzero (x : ℝ) : u (2 * x - n) * u x = 0 := by
    simp only [hu, indicator_apply, mem_ofPred_eq]
    split_ifs with h₁ h₂ h₂
    · have h₃ : |(n : ℝ)| ≤ |2 * x - n| + |2 * x| := by
        calc |(n : ℝ)| = |(2 * x - n) - 2 * x| := by rw [sub_sub_cancel_left, abs_neg]
          _ ≤ |2 * x - n| + |2 * x| := abs_sub _ _
      rw [abs_mul, abs_two] at h₃
      exact absurd hn (by linarith)
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  rw [refinementMask_def, L2.inner_def, integral_eq_zero_of_ae, mul_zero]
  filter_upwards [coeFn_waveletAtom_of_ae_eq 1 n hφu, hφu] with x h₁ h₂
  simp only [Pi.zero_apply, h₁, h₂, RCLike.inner_apply, conj_trivial, Int.cast_one, zpow_one]
  rw [mul_comm, mul_assoc, hzero, mul_zero]

/-- A function vanishing almost everywhere outside a bounded interval has a finite refinement
mask. -/
theorem finite_setOf_refinementMask_ne_zero {φ : L2R} {R : ℝ}
    (hR : ∀ᵐ y : ℝ, R < |y| → φ y = 0) :
    {n : ℤ | refinementMask φ n ≠ 0}.Finite := by
  refine (finite_Icc (-⌈3 * R⌉) ⌈3 * R⌉).subset fun n hn ↦ ?_
  have h : |(n : ℝ)| ≤ 3 * R := not_lt.1 fun h ↦ hn (refinementMask_eq_zero_of_lt_abs hR h)
  have h' : |(n : ℝ)| ≤ (⌈3 * R⌉ : ℝ) := h.trans (Int.le_ceil _)
  rw [← Int.cast_abs, Int.cast_le, abs_le] at h'
  exact h'

/-- **A compactly supported scaling function has a finite refinement mask**: if `φ` vanishes
almost everywhere outside `[-R, R]`, the mask of `TauCeti.exists_refinementMask` has finitely many
nonzero entries. -/
theorem exists_finite_refinementMask {V : ℤ → Submodule ℝ L2R} {φ : L2R}
    (hV : IsOrthonormalMRA V φ) {R : ℝ} (hR : ∀ᵐ y : ℝ, R < |y| → φ y = 0) :
    ∃ h : ℤ → ℝ, {n | h n ≠ 0}.Finite ∧
      HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ ∧
      ∀ k : ℤ, HasSum (fun n : ℤ ↦ h n * h (n + 2 * k)) (if k = 0 then 2 else 0) :=
  ⟨refinementMask φ, finite_setOf_refinementMask_ne_zero hR, hV.hasSum_refinementMask,
    hV.hasSum_refinementMask_mul_refinementMask⟩

end TauCeti
