/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.StandardForm.Elementary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner.Conjugation
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.RingTheory.StableRange.Commutative

/-!
# The last interchange in rank two

Let `A` be a commutative ring whose nonzero primes are maximal, such as a Dedekind domain, `I` an
ideal of `A` and `κ : GL₂(A, I) → C` a homomorphism satisfying the hypotheses of
`Ideal.StandardForm.value_eq_value`. Write `f = Ideal.standardFormValue I κ` for the value function
on `GL₃(A)`, which sends a matrix with a standard form `L(a, y) e₂₀(t) R(b, p)` to `κ a * κ b`, and
`w` for the signed transposition `e₁₂(1) e₂₁(-1) e₁₂(1)` of the last two coordinates. This file
proves that conjugation by `w` preserves `f`, if every matrix of `GL₃(A, I)` has a standard form and
`κ` is invariant under conjugation by `diag(1, -1)`. The last condition is necessary, since `w²` is
the diagonal matrix `diag(1, -1, -1)`.

The general theorem `TauCeti.HasStableRangeLE.transvectionWeylElement_mem_conjStabilizer` proves
this for matrices of size `n + 2` over a ring of stable range at most `n` for which every vector of
`Um(A, I)` of length `n` is the first column of a matrix of `GL_n(A, I)`. In size three, where
`n = 1`, it asks for stable range one, which a Dedekind domain need not have, and Bass, Milnor and
Serre give a separate argument for Dedekind domains. The proof here is by an explicit standard form.
Since `f` multiplies by `κ b` when a matrix is multiplied on the right by `R(b, p)`, whether
`f (w g w⁻¹) = f g` depends only on the first column of `g`.

* If `g₀₀` and `g₁₀` are coprime, `g` has the first column of `L(a, 0) e₂₀(t)` for some
  `a = [[x, b], [c, d]]` in `SL₂(A, I)`, and
  `w L(a, 0) e₂₀(t) w⁻¹ = L(a', y') e₂₀(-c) R(b', p')`, where `a'` is a product of elementary
  matrices at level `I` and their conjugates, and `b' = e₁₀(-c) a`. So `κ a' = 1` and `κ b' = κ a`.
* If `g₁₀ ≠ 0`, left multiplication by some `e₀₂(r)` with `r ∈ I` makes `g₀₀` and `g₁₀` coprime, and
  neither this multiplication nor its conjugate by `w` changes the values.
* If `g₁₀ = 0`, then `g` has the first column of `w L(a, 0) w⁻¹` for some `a` in `SL₂(A, I)`, and
  `w²` is diagonal.

## Main results

* `Ideal.nonempty_standardForm_fin_three`: over a noetherian ring of Krull dimension at most one,
  every matrix of `GL₃(A, I)` has a standard form.
* `Ideal.transvectionWeylElement_mem_conjStabilizer_fin_three`: conjugation by the signed
  transposition of the last two coordinates preserves the value function.
* `Ideal.elementarySubgroup_le_conjStabilizer_fin_three`: so does conjugation by every elementary
  matrix, if moreover `κ` takes values in a group and has a transpose-stable kernel.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §10, pp. 118–119.
-/

public section

open Matrix Function TauCeti

namespace Ideal

variable {A : Type*} [CommRing A] {I : Ideal A}

/-- **Existence of standard forms in rank three, in dimension one**: over a commutative noetherian
ring of Krull dimension at most one, such as a Dedekind domain, every matrix of `GL₃(A, I)` has a
standard form at level `I`, since the ring has stable range at most two. -/
theorem nonempty_standardForm_fin_three [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    {g : GL (Fin 3) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker) :
    Nonempty (I.StandardForm g) :=
  (hasStableRangeLE_of_ringKrullDim_le A 1
    (Ring.krullDimLE_iff.mp inferInstance)).nonempty_standardForm_fin_three hg

/-- The matrix identity behind the interchange: for `a = [[x, b], [c, d]]` of determinant `1`, the
conjugate of `L(a, 0) e₂₀(t)` by the signed transposition of the last two coordinates is
`L(a', y') e₂₀(-c) R(b', p')`, where `a'` and `b'` have first rows `(x, x - 1)` and `(x, b)`. -/
private theorem conj_leftCornerGL_mul {x b c d t : A} (h : x * d - b * c = 1)
    {a a' b' : GL (Fin 2) A} (ha : (a : Matrix (Fin 2) (Fin 2) A) = !![x, b; c, d])
    (ha' : (a' : Matrix (Fin 2) (Fin 2) A) =
      !![x, x - 1; 1 + (t - 1) * x * d, 1 + (t - 1) * d * (x - 1)])
    (hb' : (b' : Matrix (Fin 2) (Fin 2) A) = !![x, b; -c * (x - 1), d - c * b]) :
    transvectionWeylElement (A := A) (by decide : (1 : Fin 3) ≠ 2) *
        (leftCornerGL a 0 * transvectionUnit (by decide : (2 : Fin 3) ≠ 0) t) *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹ =
      leftCornerGL a' ![0, b * (t - 1)] * transvectionUnit (by decide : (2 : Fin 3) ≠ 0) (-c) *
        rightCornerGL b' ![1 - x, -b] := by
  ext i j
  rw [coe_transvectionWeylElement_mul_mul_inv_apply, coe_mul_transvectionUnit_apply,
    Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [coe_mul_transvectionUnit_apply, coe_leftCornerGL_fin_two, coe_rightCornerGL_fin_two,
    ha, ha', hb']
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]
  all_goals grind

section Interchange

variable {C : Type*} [MulOneClass C]
  {κ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* C}
  (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
    I.OrientedRel 0 t ((x : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)
      ((x' : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) → κ x = κ x')
  (hconj : ∀ e ∈ elementarySubgroup (Fin 2) A,
    ∀ x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin 2) A) = e * x * e⁻¹ → κ x' = κ x)
  (hneg : ∀ x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
    (x' : GL (Fin 2) A) = GeneralLinearGroup.diagonal (Pi.mulSingle (1 : Fin 2) (-1 : Aˣ)) * x *
      (GeneralLinearGroup.diagonal (Pi.mulSingle (1 : Fin 2) (-1 : Aˣ)))⁻¹ → κ x' = κ x)
  (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker,
    Nonempty (I.StandardForm g))

include hrel hconj in
/-- The value at `L(a, 0) e₂₀(t)` is `κ a`. -/
private theorem standardFormValue_leftCornerGL_mul_transvectionUnit
    (a : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) {t : A} (ht : t ∈ I) :
    I.standardFormValue κ
      (leftCornerGL (a : GL (Fin 2) A) 0 * transvectionUnit (by decide : (2 : Fin 3) ≠ 0) t) =
      κ a := by
  rw [standardFormValue_eq_value _ hrel hconj
    ⟨a, 0, t, 1, 0, fun _ ↦ I.zero_mem, ht, fun _ ↦ I.zero_mem, by simp⟩,
    StandardForm.value_def, map_one, mul_one]

include hrel hconj in
/-- The interchange at the matrices `L(a, 0) e₂₀(t)` with `a ∈ SL₂(A, I)`: the conjugate also has
value `κ a`. In the standard form of `conj_leftCornerGL_mul`, the corner `b'` is `e₁₀(-c) a`, and
the corner `a'` is `e₁₀(t d) (e₁₀(-d) e₀₁(x - 1) e₁₀(d)) e₁₀(1 - d)`, which `κ` kills. -/
private theorem standardFormValue_conj_leftCornerGL_mul
    (a : (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) {t : A} (ht : t ∈ I) :
    I.standardFormValue κ
      (transvectionWeylElement (A := A) (by decide : (1 : Fin 3) ≠ 2) *
        (leftCornerGL (SpecialLinearGroup.kerMapToGL _ a : GL (Fin 2) A) 0 *
          transvectionUnit (by decide : (2 : Fin 3) ≠ 0) t) *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) =
      κ (SpecialLinearGroup.kerMapToGL _ a) := by
  have h00 := SpecialLinearGroup.apply_self_sub_one_mem_of_mem_ker_map_quotientMk a.property 0
  have h11 := SpecialLinearGroup.apply_self_sub_one_mem_of_mem_ker_map_quotientMk a.property 1
  have h01 := SpecialLinearGroup.apply_mem_of_mem_ker_map_quotientMk a.property zero_ne_one
  have h10 := SpecialLinearGroup.apply_mem_of_mem_ker_map_quotientMk a.property one_ne_zero
  have hdet := (a : SpecialLinearGroup (Fin 2) A).det_coe
  rw [det_fin_two] at hdet
  have ha : ((SpecialLinearGroup.kerMapToGL _ a : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      !![(a : SpecialLinearGroup (Fin 2) A) 0 0, (a : SpecialLinearGroup (Fin 2) A) 0 1;
        (a : SpecialLinearGroup (Fin 2) A) 1 0, (a : SpecialLinearGroup (Fin 2) A) 1 1] := by
    rw [SpecialLinearGroup.coe_kerMapToGL, SpecialLinearGroup.coe_GL_coe_matrix]
    exact eta_fin_two _
  set x := (a : SpecialLinearGroup (Fin 2) A) 0 0
  set b := (a : SpecialLinearGroup (Fin 2) A) 0 1
  set c := (a : SpecialLinearGroup (Fin 2) A) 1 0
  set d := (a : SpecialLinearGroup (Fin 2) A) 1 1
  have hc := transvectionUnit_mem_ker_map_quotientMk (one_ne_zero : (1 : Fin 2) ≠ 0) (I.neg_mem h10)
  have htd := transvectionUnit_mem_ker_map_quotientMk (one_ne_zero : (1 : Fin 2) ≠ 0)
    (I.mul_mem_right d ht)
  have hd := transvectionUnit_mem_ker_map_quotientMk (one_ne_zero : (1 : Fin 2) ≠ 0)
    (neg_sub d 1 ▸ I.neg_mem h11)
  have hx := transvectionUnit_mem_ker_map_quotientMk (zero_ne_one : (0 : Fin 2) ≠ 1) h00
  have hx' := (MonoidHom.normal_ker _).conj_mem _ hx (transvectionUnit one_ne_zero (-d))
  have ha' : (((⟨_, htd⟩ * ⟨_, hx'⟩ * ⟨_, hd⟩ : (GeneralLinearGroup.map (n := Fin 2)
      (Ideal.Quotient.mk I)).ker) : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      !![x, x - 1; 1 + (t - 1) * x * d, 1 + (t - 1) * d * (x - 1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, coe_transvectionUnit_eq_one_add_single, Matrix.single_apply] <;> ring
  have hb' : (((⟨_, hc⟩ * SpecialLinearGroup.kerMapToGL _ a : (GeneralLinearGroup.map (n := Fin 2)
      (Ideal.Quotient.mk I)).ker) : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      !![x, b; -c * (x - 1), d - c * b] := by
    rw [Subgroup.coe_mul, Units.val_mul, ha]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, coe_transvectionUnit_eq_one_add_single, Matrix.single_apply] <;> ring
  rw [conj_leftCornerGL_mul hdet ha ha' hb',
    standardFormValue_eq_value _ hrel hconj
      ⟨_, ![0, b * (t - 1)], -c, _, ![1 - x, -b], fun i ↦ ?_, I.neg_mem h10, fun j ↦ ?_, rfl⟩,
    StandardForm.value_def, map_mul, map_mul, map_mul,
    map_eq_one_of_coe_eq_transvectionUnit hrel hconj _ ⟨_, htd⟩ rfl,
    map_eq_one_of_coe_eq_transvectionUnit hrel hconj _ ⟨_, hd⟩ rfl,
    map_eq_one_of_coe_eq_transvectionUnit hrel hconj _ ⟨_, hc⟩ rfl,
    hconj _ (transvectionUnit_mem_elementarySubgroup _ _) ⟨_, hx⟩ ⟨_, hx'⟩ rfl,
    map_eq_one_of_coe_eq_transvectionUnit hrel hconj _ ⟨_, hx⟩ rfl, one_mul, one_mul, one_mul,
    one_mul]
  · fin_cases i <;> simp [I.mul_mem_right _ h01]
  · fin_cases j
    · simpa using I.neg_mem h00
    · simpa using h01

include hrel hconj hex in
/-- Whether conjugation by the signed transposition preserves the value at `g` depends only on the
first column of `g`: matrices with the same first column differ by a right corner matrix. -/
private theorem standardFormValue_conj_of_apply_zero_eq {g h : GL (Fin 3) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (hh : h ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (hgh : ∀ i, h i 0 = g i 0)
    (hw : I.standardFormValue κ
      (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) * h *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) =
      I.standardFormValue κ h) :
    I.standardFormValue κ
      (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) * g *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) =
      I.standardFormValue κ g := by
  obtain ⟨b, hb, p, hp, rfl⟩ := exists_eq_mul_rightCornerGL_of_apply_zero_eq I hh hg hgh
  set w' : GL (Fin 2) A := transvectionWeylElement (by decide : (0 : Fin 2) ≠ 1)
  have hwR : transvectionWeylElement (A := A) (by decide : (1 : Fin 3) ≠ 2) =
      rightCornerGL w' 0 :=
    transvectionWeylElement_succ_eq_rightCornerGL (by decide : (0 : Fin 2) ≠ 1)
  have hb' := (MonoidHom.normal_ker _).conj_mem _ hb w'
  have hR : rightCornerGL w' 0 * rightCornerGL b p * (rightCornerGL w' 0)⁻¹ =
      rightCornerGL (w' * b * w'⁻¹) (p ᵥ* ((w'⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)) := by
    simp
  rw [hwR] at hw ⊢
  rw [← conj_mul, hR,
    standardFormValue_mul_rightCornerGL _ hrel hconj
      ⟨_, hb'⟩ (Matrix.vecMul_apply_mem_right _ hp)
      (hex _ ((MonoidHom.normal_ker _).conj_mem _ hh _)),
    standardFormValue_mul_rightCornerGL _ hrel hconj
      ⟨b, hb⟩ hp (hex _ hh), hw,
    hconj w' (transvectionWeylElement_mem_elementarySubgroup _)
      ⟨b, hb⟩ ⟨_, hb'⟩ rfl]

include hrel hconj hex in
/-- The interchange at a matrix whose first two entries in the first column are coprime. -/
private theorem standardFormValue_conj_of_isCoprime {g : GL (Fin 3) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (h : IsCoprime (g 0 0) (g 1 0)) :
    I.standardFormValue κ
      (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) * g *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) =
      I.standardFormValue κ g := by
  have hmem := (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 hg
  have h00 : g 0 0 - 1 ∈ I := by simpa using hmem 0 0
  have h10 : g 1 0 ∈ I := by simpa using hmem 1 0
  have h20 : g 2 0 ∈ I := by simpa using hmem 2 0
  obtain ⟨a, ha, ha₀, ha₁⟩ := h.exists_mem_ker_specialLinearGroup_col h00 h10
  refine standardFormValue_conj_of_apply_zero_eq hrel hconj hex hg
    (h := leftCornerGL (SpecialLinearGroup.kerMapToGL _ ⟨a, ha⟩ : GL (Fin 2) A) 0 *
      transvectionUnit (by decide : (2 : Fin 3) ≠ 0) (g 2 0))
    ((leftCornerGL_mul_transvectionUnit_mem_ker_map_quotientMk_iff I _ _ _ _).2
      ⟨Subtype.property _, fun _ ↦ I.zero_mem, h20⟩) (fun i ↦ ?_) ?_
  · rw [coe_mul_transvectionUnit_apply]
    fin_cases i <;> simp [coe_leftCornerGL_fin_two, ha₀, ha₁]
  · rw [standardFormValue_conj_leftCornerGL_mul hrel hconj _ h20,
      standardFormValue_leftCornerGL_mul_transvectionUnit hrel hconj _ h20]

include hrel hconj hneg hex in
/-- The interchange at a matrix whose middle entry in the first column vanishes. -/
private theorem standardFormValue_conj_of_apply_one_zero {g : GL (Fin 3) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker)
    (h : IsCoprime (g 0 0) (g 2 0)) (h1 : g 1 0 = 0) :
    I.standardFormValue κ
      (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) * g *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) =
      I.standardFormValue κ g := by
  have hmem := (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 hg
  have h00 : g 0 0 - 1 ∈ I := by simpa using hmem 0 0
  have h20 : g 2 0 ∈ I := by simpa using hmem 2 0
  obtain ⟨γ, hγ, hγ₀, hγ₁⟩ := h.neg_right.exists_mem_ker_specialLinearGroup_col h00 (I.neg_mem h20)
  set a := SpecialLinearGroup.kerMapToGL (Ideal.Quotient.mk I) ⟨γ, hγ⟩ with ha
  have hL : leftCornerGL (a : GL (Fin 2) A) 0 ∈
      (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker :=
    (leftCornerGL_mem_ker_map_quotientMk_iff I _ _).2 ⟨a.property, fun _ ↦ I.zero_mem⟩
  set w : GL (Fin 3) A := transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) with hw
  have hfL : I.standardFormValue κ (w * leftCornerGL (a : GL (Fin 2) A) 0 * w⁻¹) =
      κ a := by
    have h := standardFormValue_conj_leftCornerGL_mul hrel hconj ⟨γ, hγ⟩ I.zero_mem
    rwa [transvectionUnit_zero, mul_one] at h
  refine standardFormValue_conj_of_apply_zero_eq hrel hconj hex hg
    (h := w * leftCornerGL (a : GL (Fin 2) A) 0 * w⁻¹)
    ((MonoidHom.normal_ker _).conj_mem _ hL _) (fun i ↦ ?_) ?_
  · rw [hw, coe_transvectionWeylElement_mul_mul_inv_apply]
    fin_cases i <;> simp [coe_leftCornerGL_fin_two, ha, hγ₀, hγ₁, h1, Equiv.swap_apply_def]
  · -- `w²` is `diag(1, -1, -1)`, which conjugates `L(a, 0)` to `L(δ a δ⁻¹, 0)` for `δ = diag(1, -1)`
    have hδ := (MonoidHom.normal_ker _).conj_mem _ a.property
      (GeneralLinearGroup.diagonal (Pi.mulSingle (1 : Fin 2) (-1 : Aˣ)))
    have hww : (w * w) * leftCornerGL (a : GL (Fin 2) A) 0 * (w * w)⁻¹ =
        leftCornerGL (GeneralLinearGroup.diagonal (Pi.mulSingle (1 : Fin 2) (-1 : Aˣ)) *
          (a : GL (Fin 2) A) *
          (GeneralLinearGroup.diagonal (Pi.mulSingle (1 : Fin 2) (-1 : Aˣ)))⁻¹) 0 := by
      have hu : (Pi.mulSingle 1 (-1) * Pi.mulSingle 2 (-1) : Fin 3 → Aˣ) ∘ Fin.castSucc =
          Pi.mulSingle 1 (-1) := by
        ext i
        fin_cases i <;> simp
      rw [hw, transvectionWeylElement_mul_self, diagGL_mul_leftCornerGL_mul_inv, hu,
        leftCornerGL_inj]
      exact ⟨rfl, by ext; simp⟩
    rw [← hw, show w * (w * leftCornerGL (a : GL (Fin 2) A) 0 * w⁻¹) * w⁻¹ =
      (w * w) * leftCornerGL (a : GL (Fin 2) A) 0 * (w * w)⁻¹ by group, hfL, hww,
      standardFormValue_leftCornerGL κ hrel hconj ⟨_, hδ⟩ (y := 0) fun _ ↦ I.zero_mem]
    exact hneg a _ rfl

include hrel hconj hex in
/-- For `r ∈ I`, left multiplication by `e₀₂(r)` changes neither the value at `g` nor the value at
the conjugate of `g` by the signed transposition, which carries `e₀₂(r)` to `e₀₁(r)`. -/
private theorem standardFormValue_transvectionUnit_mul {g : GL (Fin 3) A}
    (hg : g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker) {r : A}
    (hr : r ∈ I) :
    I.standardFormValue κ
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) *
          (transvectionUnit (by decide : (0 : Fin 3) ≠ 2) r * g) *
          (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) =
      I.standardFormValue κ
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) * g *
          (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹) ∧
    I.standardFormValue κ (transvectionUnit (by decide : (0 : Fin 3) ≠ 2) r * g) =
      I.standardFormValue κ g := by
  have hE : transvectionUnit (by decide : (0 : Fin 3) ≠ 2) r =
      leftCornerGL ((1 : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker) :
        GL (Fin 2) A) (Pi.single 0 r) :=
    transvectionUnit_castSucc_last_eq_leftCornerGL 0 r
  have hwE : transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2) *
      transvectionUnit (by decide : (0 : Fin 3) ≠ 2) r *
        (transvectionWeylElement (by decide : (1 : Fin 3) ≠ 2))⁻¹ =
      leftCornerGL (transvectionUnit (by decide : (0 : Fin 2) ≠ 1) r) 0 := by
    rw [transvectionWeylElement_inv, transvectionWeylElement_mul_transvectionUnit_mul_inv_right
      _ _ (by decide : (0 : Fin 3) ≠ 1), leftCornerGL_zero, stabilizeGL_transvectionUnit]
  constructor
  · rw [← conj_mul, hwE, standardFormValue_leftCornerGL_mul _ hrel
        hconj ⟨_, transvectionUnit_mem_ker_map_quotientMk _ hr⟩ (y' := 0)
        (fun _ ↦ I.zero_mem) (hex _ ((MonoidHom.normal_ker _).conj_mem _ hg _)),
      map_eq_one_of_coe_eq_transvectionUnit hrel hconj _ _ rfl, one_mul]
  · rw [hE, standardFormValue_leftCornerGL_mul _ hrel hconj 1
      (fun i ↦ by fin_cases i <;> simp [hr]) (hex _ hg), map_one, one_mul]

include hrel hconj hneg hex in
/-- **The last interchange in rank two** (Bass–Milnor–Serre, §10): over a ring whose nonzero primes
are maximal, if every matrix of `GL₃(A, I)` has a standard form and `κ` is invariant under
conjugation by `diag(1, -1)`, conjugation by the signed transposition `e₁₂(1) e₂₁(-1) e₁₂(1)` of the
last two coordinates preserves the values of the value function on `GL (Fin 3) A`. -/
theorem transvectionWeylElement_mem_conjStabilizer_fin_three [Ring.DimensionLEOne A] :
    transvectionWeylElement (A := A) (by decide : (1 : Fin 3) ≠ 2) ∈
      conjStabilizer (I.standardFormValue κ) := by
  refine mem_conjStabilizer_standardFormValue_iff.2 fun g hg ↦ ?_
  have h00 : g 0 0 - 1 ∈ I := by
    simpa using (GeneralLinearGroup.mem_ker_map_quotientMk_iff I).1 hg 0 0
  have hsum : (g⁻¹ : GL (Fin 3) A) 0 0 * g 0 0 + (g⁻¹ : GL (Fin 3) A) 0 1 * g 1 0 +
      (g⁻¹ : GL (Fin 3) A) 0 2 * g 2 0 = 1 := by
    rw [← Fin.sum_univ_three (fun i ↦ (g⁻¹ : GL (Fin 3) A) 0 i * g i 0), ← Matrix.mul_apply,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]
  set u := (g⁻¹ : GL (Fin 3) A) 0 0
  set v := (g⁻¹ : GL (Fin 3) A) 0 1
  set z := (g⁻¹ : GL (Fin 3) A) 0 2
  rcases eq_or_ne (g 1 0) 0 with h1 | h1
  · exact standardFormValue_conj_of_apply_one_zero hrel hconj hneg hex hg
      ⟨u, z, by simpa [h1] using hsum⟩ h1
  -- Left multiplication by `e₀₂(r)`, for some `r ∈ I`, reduces to the coprime case.
  obtain ⟨r, hr, hcop⟩ := exists_mem_isCoprime_add_mul h00 hsum h1
  obtain ⟨h₁, h₂⟩ := standardFormValue_transvectionUnit_mul hrel hconj hex hg hr
  rw [← h₁, ← h₂]
  refine standardFormValue_conj_of_isCoprime hrel hconj hex
    (mul_mem (transvectionUnit_mem_ker_map_quotientMk _ hr) hg) ?_
  rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simpa [coe_transvectionUnit_eq_one_add_single, Matrix.single_apply] using hcop

end Interchange

/-- **The elementary subgroup preserves the values in rank three**: over a ring whose nonzero primes
are maximal, if every matrix of `GL₃(A, I)` has a standard form and `κ` takes values in a group, is
invariant under conjugation by `diag(1, -1)` and has a transpose-stable kernel, conjugation by every
elementary matrix of `GL (Fin 3) A` preserves the values of the value function. -/
theorem elementarySubgroup_le_conjStabilizer_fin_three [Ring.DimensionLEOne A]
    {C : Type*} [Group C]
    {κ : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker →* C}
    (hrel : ∀ t ∈ I, ∀ x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      I.OrientedRel 0 t ((x : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A)
        ((x' : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) → κ x = κ x')
    (hconj : ∀ e ∈ elementarySubgroup (Fin 2) A,
      ∀ x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
        (x' : GL (Fin 2) A) = e * x * e⁻¹ → κ x' = κ x)
    (hneg : ∀ x x' : (GeneralLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
      (x' : GL (Fin 2) A) = GeneralLinearGroup.diagonal (Pi.mulSingle (1 : Fin 2) (-1 : Aˣ)) * x *
        (GeneralLinearGroup.diagonal (Pi.mulSingle (1 : Fin 2) (-1 : Aˣ)))⁻¹ → κ x' = κ x)
    (htr : ∀ x, κ x = 1 →
      κ (GeneralLinearGroup.transposeMulEquivKerMap (Fin 2) (Ideal.Quotient.mk I) x).unop = 1)
    (hex : ∀ g ∈ (GeneralLinearGroup.map (n := Fin 3) (Ideal.Quotient.mk I)).ker,
      Nonempty (I.StandardForm g)) :
    elementarySubgroup (Fin 3) A ≤ conjStabilizer (I.standardFormValue κ) := by
  refine (transvectionWeylElement_mem_conjStabilizer_iff hrel hconj (fun x x' hx' ↦ ?_) htr
    (by decide) (by decide : (1 : Fin 3) ≠ Fin.last 2)).1
      (transvectionWeylElement_mem_conjStabilizer_fin_three hrel hconj hneg hex)
  -- The rotation permutation matrix is the product of a diagonal matrix and a signed Weyl word.
  set w : GL (Fin 2) A := transvectionWeylElement (by decide : (0 : Fin 2) ≠ 1) with hw
  have hP : permutationGL (finRotate 2) =
      (GeneralLinearGroup.diagonal (Pi.mulSingle (1 : Fin 2) (-1 : Aˣ)))⁻¹ * w := by
    rw [hw, transvectionWeylElement_eq_diagGL_mul_permutationGL, inv_mul_cancel_left]
    exact congrArg _ (by decide)
  rw [hP] at hx'
  rw [← hconj w (transvectionWeylElement_mem_elementarySubgroup _) x
      ⟨w * x * w⁻¹, (MonoidHom.normal_ker _).conj_mem _ x.property w⟩ rfl,
    hneg x' ⟨w * x * w⁻¹, _⟩ (by rw [hx']; group)]

end Ideal
