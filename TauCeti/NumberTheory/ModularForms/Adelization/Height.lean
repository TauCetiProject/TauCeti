/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.NumberTheory.Height.Adelic.GeneralLinear
public import TauCeti.NumberTheory.ModularForms.Adelization.Group
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import Mathlib.NumberTheory.NumberField.ProductFormula
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# The height on `GL₂(𝔸)` over `ℚ`

The height on `GL₂(𝔸)` is the dual-augmented height `Matrix.GeneralLinearGroup.dualAugmentedHeight`:
the product over the places of `ℚ` of the local norms of the entries of a matrix and of its inverse.
Here `𝔸` is `AdeleRing ℤ ℚ`, as in `TauCeti.AdelicGL2`, while the dual-augmented height is defined
over `AdeleRing (𝓞 ℚ) ℚ`; the two are compared along `NumberField.adeleExtension`.

This file compares the height with the imaginary part on the upper half-plane. Write
`x = γ g u` with `γ ∈ GL₂(ℚ)`, `g ∈ GL₂⁺(ℝ)` and `u ∈ GL₂(Ô)`. Then `Im (g • i) ≤ H(x)²`, whatever
the decomposition. In the other direction the height of the section `z ↦ toSL2R z` satisfies
`H² = O(Im z)` on vertical strips.

## Main definitions

* `TauCeti.AdelicGL2.height`: the height on `GL₂(𝔸)`.

## Main results

* `TauCeti.AdelicGL2.one_le_height`, `TauCeti.AdelicGL2.height_inv`,
  `TauCeti.AdelicGL2.height_mul_le`: the basic properties of the height.
* `TauCeti.AdelicGL2.height_mul_ofFinite`: the height is right invariant under `GL₂(Ô)`.
* `TauCeti.AdelicGL2.height_ofReal`: the height of a real matrix.
* `TauCeti.AdelicGL2.im_smul_I_le_height_sq`: the bound `Im (g • i) ≤ H(γ g u)²`.
* `TauCeti.AdelicGL2.height_ofReal_toSL2R_sq_le`: the bound on vertical strips.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §13, p. 70, which
  uses the height of an adelic matrix over `ℚ`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix Matrix.SpecialLinearGroup
  Matrix.GeneralLinearGroup NumberField TauCeti.GlobalNumberFields
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

namespace AdelicGL2

/-- The **height** on `GL₂(𝔸)` over `ℚ`: the dual-augmented height, read along the comparison of
`AdeleRing ℤ ℚ` with `AdeleRing (𝓞 ℚ) ℚ`. -/
def height (x : GL (Fin 2) (AdeleRing ℤ ℚ)) : ℝ :=
  dualAugmentedHeight (GeneralLinearGroup.map (adeleExtension ℤ ℚ (𝓞 ℚ) ℚ) x)

/-- The height is the dual-augmented height of the image over `AdeleRing (𝓞 ℚ) ℚ`. -/
theorem height_def (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    height x = dualAugmentedHeight (GeneralLinearGroup.map (adeleExtension ℤ ℚ (𝓞 ℚ) ℚ) x) :=
  (rfl)

theorem one_le_height (x : GL (Fin 2) (AdeleRing ℤ ℚ)) : 1 ≤ height x :=
  one_le_dualAugmentedHeight _

theorem height_pos (x : GL (Fin 2) (AdeleRing ℤ ℚ)) : 0 < height x :=
  dualAugmentedHeight_pos _

/-- The height is invariant under inversion. -/
@[simp]
theorem height_inv (x : GL (Fin 2) (AdeleRing ℤ ℚ)) : height x⁻¹ = height x := by
  rw [height_def, map_inv, dualAugmentedHeight_inv, height_def]

/-- The height is submultiplicative. -/
theorem height_mul_le (x y : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    height (x * y) ≤ height x * height y := by
  rw [height_def, map_mul]
  exact dualAugmentedHeight_mul_le _ _

/-! ### The local factors -/

/-- The component at a finite place `v` of `𝓞 ℚ` of a finite adele over `ℤ`. -/
private def finiteComponent (v : HeightOneSpectrum (𝓞 ℚ)) :
    FiniteAdeleRing ℤ ℚ →+* v.adicCompletion ℚ :=
  (RestrictedProduct.evalRingHom _ v).comp (finiteAdeleExtension ℤ ℚ (𝓞 ℚ) ℚ)

private theorem finiteComponent_apply (v : HeightOneSpectrum (𝓞 ℚ)) (a : FiniteAdeleRing ℤ ℚ) :
    finiteComponent v a = finiteAdeleExtension ℤ ℚ (𝓞 ℚ) ℚ a v :=
  rfl

private theorem finiteComponent_algebraMap (v : HeightOneSpectrum (𝓞 ℚ)) (c : ℚ) :
    finiteComponent v (algebraMap ℚ (FiniteAdeleRing ℤ ℚ) c) =
      algebraMap ℚ (v.adicCompletion ℚ) c :=
  RingHom.congr_fun (Subsingleton.elim ((finiteComponent v).comp
    (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))) (algebraMap ℚ (v.adicCompletion ℚ))) c

private theorem map_finiteComponent_map_algebraMap (v : HeightOneSpectrum (𝓞 ℚ))
    (γ : GL (Fin 2) ℚ) :
    GeneralLinearGroup.map (finiteComponent v)
        (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ) =
      GeneralLinearGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) γ :=
  GeneralLinearGroup.ext fun i j ↦ by
    rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply,
      finiteComponent_algebraMap]

/-- The entries of an adele at the infinite place have the norm of the real component. -/
private theorem norm_adeleExtension_fst (a : AdeleRing ℤ ℚ) (w : InfinitePlace ℚ) :
    ‖(adeleExtension ℤ ℚ (𝓞 ℚ) ℚ a).1 w‖ = ‖AdeleRing.ratRealComponent a‖ := by
  have h (w' : InfinitePlace ℚ) : ‖a.1 w'‖ = ‖a.1 Rat.infinitePlace‖ := by
    obtain rfl : w' = Rat.infinitePlace := Subsingleton.elim _ _
    rfl
  rw [adeleExtension_fst, infiniteAdeleExtension_apply,
    (AbsoluteValue.Completion.isometry_map _ _).norm_map_of_map_zero (map_zero _),
    AdeleRing.ratRealComponent_apply,
    (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      Rat.isReal_infinitePlace).norm_map_of_map_zero (map_zero _)]
  exact h _

private theorem entriesAndInv_glEquiv_fst (x : GL (Fin 2) (AdeleRing ℤ ℚ))
    (s : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) :
    (glEquiv x).1.entriesAndInv s = AdeleRing.ratRealComponent (x.entriesAndInv s) := by
  obtain p | p := s
  · rw [entriesAndInv_inl, entriesAndInv_inl, glEquiv_fst_apply]
  · rw [entriesAndInv_inr, entriesAndInv_inr, ← Prod.fst_inv, ← map_inv, glEquiv_fst_apply]

private theorem entriesAndInv_glEquiv_snd (x : GL (Fin 2) (AdeleRing ℤ ℚ))
    (s : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) :
    (glEquiv x).2.entriesAndInv s = (x.entriesAndInv s).2 := by
  obtain p | p := s
  · rw [entriesAndInv_inl, entriesAndInv_inl, glEquiv_snd_apply]
  · rw [entriesAndInv_inr, entriesAndInv_inr, ← Prod.snd_inv, ← map_inv, glEquiv_snd_apply]

private theorem mult_infinitePlace : Rat.infinitePlace.mult = 1 :=
  InfinitePlace.mult_isReal ⟨_, Rat.isReal_infinitePlace⟩

/-- The height is the local height of the real component times the product of the local heights of
the finite components. -/
private theorem height_eq (x : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    height x = euclideanLocalHeight (glEquiv x).1.entriesAndInv *
      ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
        supLocalHeight
          (GeneralLinearGroup.map (finiteComponent v) (glEquiv x).2).entriesAndInv := by
  rw [height_def, dualAugmentedHeight_def, adelicTupleHeight_def]
  congr 1
  · rw [Fintype.prod_subsingleton _ Rat.infinitePlace, mult_infinitePlace, pow_one,
      euclideanLocalHeight_def, euclideanLocalHeight_def]
    simp only [entriesAndInv_map, Function.comp_apply, norm_adeleExtension_fst,
      entriesAndInv_glEquiv_fst]
  · refine finprod_congr fun v ↦ congrArg supLocalHeight (funext fun s ↦ ?_)
    rw [entriesAndInv_map, entriesAndInv_map, Function.comp_apply, Function.comp_apply,
      entriesAndInv_glEquiv_snd, adeleExtension_snd, finiteComponent_apply]

private theorem hasFiniteMulSupport_supLocalHeight_map
    (b : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      supLocalHeight (GeneralLinearGroup.map (finiteComponent v) b).entriesAndInv := by
  have h : (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      supLocalHeight (GeneralLinearGroup.map (finiteComponent v) b).entriesAndInv) =
        fun v ↦ supLocalHeight fun s ↦
          finiteAdeleExtension ℤ ℚ (𝓞 ℚ) ℚ (b.entriesAndInv s) v :=
    funext fun v ↦ congrArg supLocalHeight (funext fun s ↦ by
      rw [entriesAndInv_map, Function.comp_apply, finiteComponent_apply])
  rw [h]
  exact hasFiniteMulSupport_supLocalHeight _

/-- The local heights of an integral matrix at the finite places are `1`. -/
private theorem supLocalHeight_map_of_mem_range_integralGL {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
    (hu : u ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range) (v : HeightOneSpectrum (𝓞 ℚ)) :
    supLocalHeight (GeneralLinearGroup.map (finiteComponent v) u).entriesAndInv = 1 := by
  have h {a : FiniteAdeleRing ℤ ℚ} (ha : a ∈ integralAdeles ℤ ℚ) :
      finiteComponent v a ∈ v.adicCompletionIntegers ℚ :=
    mem_integralAdeles.1 (finiteAdeleExtension_mem_integralAdeles_iff (B := 𝓞 ℚ) (L := ℚ).2 ha) v
  obtain ⟨h1, h2⟩ := mem_range_integralGL_iff.1 hu
  refine supLocalHeight_eq_one_iff_mem_adicCompletionIntegers.2 ?_
  rintro (p | p)
  · rw [entriesAndInv_map, Function.comp_apply, entriesAndInv_inl]
    exact h (h1 _ _)
  · rw [entriesAndInv_map, Function.comp_apply, entriesAndInv_inr]
    exact h (h2 _ _)

/-- **The height is right invariant under `GL₂(Ô)`.** -/
theorem height_mul_ofFinite (x : GL (Fin 2) (AdeleRing ℤ ℚ))
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hu : u ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range) :
    height (x * ofFinite u) = height x := by
  have hle (b : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) {w : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
      (hw : w ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range) (v : HeightOneSpectrum (𝓞 ℚ)) :
      supLocalHeight (GeneralLinearGroup.map (finiteComponent v) (b * w)).entriesAndInv ≤
        supLocalHeight (GeneralLinearGroup.map (finiteComponent v) b).entriesAndInv := by
    rw [map_mul]
    exact (supLocalHeight_entriesAndInv_mul_le _ _).trans_eq
      (by rw [supLocalHeight_map_of_mem_range_integralGL hw, mul_one])
  rw [height_eq, height_eq, map_mul, glEquiv_ofFinite, Prod.fst_mul, Prod.snd_mul, mul_one]
  refine congrArg _ (finprod_congr fun v ↦ (hle _ hu v).antisymm ?_)
  simpa only [mul_inv_cancel_right] using hle ((glEquiv x).2 * u) (inv_mem hu) v

/-- **The height of a real matrix** is the local height of its entries and those of its inverse. -/
theorem height_ofReal (g : GL (Fin 2) ℝ) :
    height (ofReal g) = euclideanLocalHeight g.entriesAndInv := by
  rw [height_eq, glEquiv_ofReal]
  simp only [map_one, supLocalHeight_entriesAndInv_one, finprod_one, mul_one]

/-! ### The imaginary part is bounded by the height -/

/-- If `b_v` bounds the `v`-adic absolute value of `c ∈ ℚ^×` for every finite place `v`, then
`1 ≤ |c| ∏ b_v`, by the product formula. -/
private theorem one_le_abs_mul_finprod {c : ℚ} (hc : c ≠ 0) {b : HeightOneSpectrum (𝓞 ℚ) → ℝ}
    (hb : Function.HasFiniteMulSupport b)
    (h : ∀ v, ‖algebraMap ℚ (v.adicCompletion ℚ) c‖ ≤ b v) : 1 ≤ |(c : ℝ)| * ∏ᶠ v, b v := by
  have hv (v : HeightOneSpectrum (𝓞 ℚ)) :
      FinitePlace.equivHeightOneSpectrum.symm v c = ‖algebraMap ℚ (v.adicCompletion ℚ) c‖ := by
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply,
      Subsingleton.elim (algebraMap ℚ (v.adicCompletion ℚ)) (FinitePlace.embedding v)]
  have hinf : Rat.infinitePlace c = |(c : ℝ)| := by simp
  have hprod := prod_abs_eq_one (K := ℚ) hc
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace, mult_infinitePlace, pow_one, hinf,
    ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at hprod
  rw [← hprod]
  refine mul_le_mul_of_nonneg_left (finprod_le_finprod₀ ?_ (fun v ↦ apply_nonneg _ c) hb
    fun v ↦ (hv v).trans_le (h v)) (abs_nonneg _)
  exact (FinitePlace.hasFiniteMulSupport hc).comp_of_injective
    FinitePlace.equivHeightOneSpectrum.symm.injective

/-- A nonzero entry of `γ` or `γ⁻¹`, for `γ ∈ GL₂(ℚ)`, is at least the inverse of the product of the
local heights of `γ` at the finite places. -/
private theorem one_le_abs_entriesAndInv_mul_finprod {γ : GL (Fin 2) ℚ}
    {s : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)} (hs : γ.entriesAndInv s ≠ 0) :
    1 ≤ |((γ.entriesAndInv s : ℚ) : ℝ)| * ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ), supLocalHeight
      (GeneralLinearGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) γ).entriesAndInv := by
  have hγ := hasFiniteMulSupport_supLocalHeight_map
    (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ)
  simp only [map_finiteComponent_map_algebraMap] at hγ
  refine one_le_abs_mul_finprod hs hγ fun v ↦ ?_
  simpa only [entriesAndInv_map, Function.comp_apply] using norm_apply_le_supLocalHeight
    (GeneralLinearGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) γ).entriesAndInv s

private theorem sq_add_sq_le_euclideanLocalHeight_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) {s t : ι}
    (hst : s ≠ t) : x s ^ 2 + x t ^ 2 ≤ euclideanLocalHeight x ^ 2 := by
  classical
  refine le_trans ?_ (sum_norm_sq_le_euclideanLocalHeight_sq x)
  have h := Finset.sum_le_univ_sum_of_nonneg (s := {s, t}) (f := fun i ↦ ‖x i‖ ^ 2)
    fun i ↦ sq_nonneg _
  rw [Finset.sum_pair hst] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

private theorem one_le_sq_add_sq_mul_sq {e a b m n E P : ℝ} (he : e = a * m + b * n)
    (hmn : m ^ 2 + n ^ 2 ≤ E ^ 2) (h : 1 ≤ |e| * P) : 1 ≤ (a ^ 2 + b ^ 2) * (E * P) ^ 2 := by
  have h2 : e ^ 2 ≤ (a ^ 2 + b ^ 2) * E ^ 2 := by
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmn (by positivity))
    nlinarith [sq_nonneg (a * n - b * m)]
  calc 1 ≤ (|e| * P) ^ 2 := one_le_pow₀ h
    _ = e ^ 2 * P ^ 2 := by rw [mul_pow, sq_abs]
    _ ≤ (a ^ 2 + b ^ 2) * E ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = (a ^ 2 + b ^ 2) * (E * P) ^ 2 := by ring

/-- If the squared lengths of the lower row of `g` and of the left column of `g⁻¹` are at least
`1/B`, then `Im (g • i) ≤ B`: the product of the two lengths is `1 / Im (g • i)`. -/
private theorem im_smul_I_le {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) {B : ℝ} (hB : 0 ≤ B)
    (hrow : 1 ≤ (g 1 0 ^ 2 + g 1 1 ^ 2) * B)
    (hcol : 1 ≤ ((g⁻¹ : GL (Fin 2) ℝ) 0 0 ^ 2 + (g⁻¹ : GL (Fin 2) ℝ) 1 0 ^ 2) * B) :
    (g • UpperHalfPlane.I).im ≤ B := by
  set p := (g⁻¹ : GL (Fin 2) ℝ) 0 0
  set q := (g⁻¹ : GL (Fin 2) ℝ) 1 0
  set D := g.det.val with hD
  have hdet : D = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
    rw [hD, GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hmul (i : Fin 2) : g i 0 * p + g i 1 * q = (1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i 0) (Units.mul_inv g)
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h0 : g 0 0 * p + g 0 1 * q = 1 := by simpa using hmul 0
  have h1 : g 1 0 * p + g 1 1 * q = 0 := by simpa using hmul 1
  have hp : D * p = g 1 1 := by rw [hdet]; linear_combination g 1 1 * h0 - g 0 1 * h1
  have hq : D * q = -g 1 0 := by rw [hdet]; linear_combination -g 1 0 * h0 + g 0 0 * h1
  have hS : g 1 0 ^ 2 + g 1 1 ^ 2 = D ^ 2 * (p ^ 2 + q ^ 2) := by
    linear_combination -(D * p + g 1 1) * hp - (D * q - g 1 0) * hq
  have him : (g • UpperHalfPlane.I).im = D / (g 1 0 ^ 2 + g 1 1 ^ 2) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, ← hD, abs_of_pos hg, UpperHalfPlane.I_im, mul_one]
    congr 1
    simp only [UpperHalfPlane.denom, UpperHalfPlane.coe_I, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hSpos : 0 < g 1 0 ^ 2 + g 1 1 ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h ↦ ?_
    rw [← h, zero_mul] at hrow
    exact absurd hrow (by norm_num)
  rw [him, div_le_iff₀ hSpos]
  refine (sq_le_sq₀ hg.le (by positivity)).1 ?_
  calc D ^ 2 ≤ D ^ 2 * ((g 1 0 ^ 2 + g 1 1 ^ 2) * B * ((p ^ 2 + q ^ 2) * B)) :=
        le_mul_of_one_le_right (sq_nonneg D) (one_le_mul_of_one_le_of_one_le hrow hcol)
    _ = B ^ 2 * (g 1 0 ^ 2 + g 1 1 ^ 2) * (D ^ 2 * (p ^ 2 + q ^ 2)) := by ring
    _ = (B * (g 1 0 ^ 2 + g 1 1 ^ 2)) ^ 2 := by rw [← hS]; ring

/-- **The imaginary part is bounded by the height**: for `γ ∈ GL₂(ℚ)`, `g ∈ GL₂⁺(ℝ)` and
`u ∈ GL₂(Ô)`, `Im (g • i) ≤ H(γ g u)²`. The bound does not depend on the decomposition: by the
product formula, a nonzero entry of `γ` or of `γ⁻¹` is not small if the finite part of the height is
bounded. -/
theorem im_smul_I_le_height_sq (γ : GL (Fin 2) ℚ) {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    {u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hu : u ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range) :
    (g • UpperHalfPlane.I).im ≤ height (ofRat γ * ofReal g * ofFinite u) ^ 2 := by
  rw [height_mul_ofFinite _ hu]
  set M : GL (Fin 2) ℝ := GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * g with hM
  set P := ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ), supLocalHeight
    (GeneralLinearGroup.map (algebraMap ℚ (v.adicCompletion ℚ)) γ).entriesAndInv
  have hH : height (ofRat γ * ofReal g) = euclideanLocalHeight M.entriesAndInv * P := by
    rw [height_eq, map_mul, glEquiv_ofRat, glEquiv_ofReal, Prod.mk_mul_mk, mul_one]
    simp only [map_finiteComponent_map_algebraMap, P, hM]
  have hentry {s : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)} (hs : γ.entriesAndInv s ≠ 0) :
      1 ≤ |((γ.entriesAndInv s : ℚ) : ℝ)| * P := one_le_abs_entriesAndInv_mul_finprod hs
  have hγmul (i : Fin 2) : (γ⁻¹ : GL (Fin 2) ℚ) i 0 * γ 0 i + (γ⁻¹ : GL (Fin 2) ℚ) i 1 * γ 1 i =
      1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ ↦ A i i) (Units.inv_mul γ)
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] using h
  rw [hH]
  refine im_smul_I_le hg (sq_nonneg _) ?_ ?_
  · -- The lower row of `γ⁻¹ = g M⁻¹` has a nonzero entry.
    obtain ⟨j, hj⟩ : ∃ j, (γ⁻¹ : GL (Fin 2) ℚ) 1 j ≠ 0 := by
      by_contra! h
      simpa [h] using hγmul 1
    have hinv : (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ)⁻¹ = g * M⁻¹ := by
      rw [hM, _root_.mul_inv_rev, mul_inv_cancel_left]
    refine one_le_sq_add_sq_mul_sq (e := (((γ⁻¹ : GL (Fin 2) ℚ) 1 j : ℚ) : ℝ))
      (m := (M⁻¹ : GL (Fin 2) ℝ) 0 j) (n := (M⁻¹ : GL (Fin 2) ℝ) 1 j) ?_ ?_
      (by simpa only [entriesAndInv_inr] using
        hentry (s := .inr (1, j)) (by rwa [entriesAndInv_inr]))
    · have h := congrArg (fun A : GL (Fin 2) ℝ ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) 1 j) hinv
      simpa only [← map_inv, GeneralLinearGroup.map_apply, eq_ratCast, Units.val_mul,
        Matrix.mul_apply, Fin.sum_univ_two] using h
    · simpa only [entriesAndInv_inr] using sq_add_sq_le_euclideanLocalHeight_sq M.entriesAndInv
        (s := .inr (0, j)) (t := .inr (1, j)) (by simp)
  · -- The left column of `γ = M g⁻¹` has a nonzero entry.
    obtain ⟨i, hi⟩ : ∃ i, γ i 0 ≠ 0 := by
      by_contra! h
      simpa [h] using hγmul 0
    have hmul : GeneralLinearGroup.map (algebraMap ℚ ℝ) γ = M * g⁻¹ := by
      rw [hM, mul_inv_cancel_right]
    refine one_le_sq_add_sq_mul_sq (e := ((γ i 0 : ℚ) : ℝ)) (m := M i 0) (n := M i 1) ?_ ?_
      (by simpa only [entriesAndInv_inl] using
        hentry (s := .inl (i, 0)) (by rwa [entriesAndInv_inl]))
    · have h := congrArg (fun A : GL (Fin 2) ℝ ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) i 0) hmul
      simp only [GeneralLinearGroup.map_apply, eq_ratCast, Units.val_mul, Matrix.mul_apply,
        Fin.sum_univ_two] at h
      rw [h]
      ring
    · simpa only [entriesAndInv_inl] using sq_add_sq_le_euclideanLocalHeight_sq M.entriesAndInv
        (s := .inl (i, 0)) (t := .inl (i, 1)) (by simp)

/-! ### The height on vertical strips -/

/-- On the part `Im z ≥ 1` of the strip `|Re z| ≤ B`, the square of the height of the section
`z ↦ toSL2R z` is at most `2 (B² + 2) Im z`. -/
theorem height_ofReal_toSL2R_sq_le {B : ℝ} {z : ℍ} (hB : |z.re| ≤ B) (hz : 1 ≤ z.im) :
    height (ofReal (mapGL ℝ z.toSL2R)) ^ 2 ≤ 2 * (B ^ 2 + 2) * z.im := by
  have hr2 : √z.im ^ 2 = z.im := Real.sq_sqrt z.im_pos.le
  have hsum : ∑ s, ‖(mapGL ℝ z.toSL2R : GL (Fin 2) ℝ).entriesAndInv s‖ ^ 2 =
      2 * (z.im + (z.re ^ 2 + 1) / z.im) := by
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, ← map_inv,
      mapGL_coe_matrix, UpperHalfPlane.coe_toSL2R, Matrix.adjugate_fin_two, div_pow, hr2]
    ring
  have hre : z.re ^ 2 ≤ B ^ 2 := sq_le_sq.mpr (hB.trans (le_abs_self B))
  have hdiv : (z.re ^ 2 + 1) / z.im ≤ (B ^ 2 + 1) * z.im := by
    rw [div_le_iff₀ z.im_pos]
    have h1 : 1 ≤ z.im * z.im := one_le_mul_of_one_le_of_one_le hz hz
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ B ^ 2 + 1)]
  rw [height_ofReal, euclideanLocalHeight_entriesAndInv, Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hsum]
  linarith

end AdelicGL2

end TauCeti
