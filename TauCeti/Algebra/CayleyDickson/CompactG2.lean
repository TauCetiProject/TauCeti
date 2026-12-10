/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CayleyDickson.Derivation.Finrank
public import TauCeti.Algebra.Lie.InvariantForm.Positive
import TauCeti.LinearAlgebra.BilinearForm.SkewAdjoint
import Mathlib.Tactic.LinearCombination

/-!
# The derivation algebra of the division octonions is the compact form of G₂

The derivation algebra of the Cayley–Dickson double of the quaternions over an ordered field K
(with `Invertible 2` and `Invertible 3`) has dimension exactly 14 and negative-definite Killing
form:

```
finrank K (derivationLieAlgebra K (CayleyDickson ℍ[K])) = 14  ∧
∀ D ≠ 0, killingForm K _ D D < 0
```

The first conjunct comes from `finrank_derivationLieAlgebra`. For the second, the negative of the
trace form of the fundamental (8-dimensional) representation is a symmetric positive-definite
invariant bilinear form on the derivation algebra. Since derivations are skew for the norm form
(from `trace_derivation_apply_mul_star_eq_neg`), the trace of `D²` is nonpositive and vanishes only
when `D = 0` (by `trace_mul_self_nonpos_of_posDef` and `trace_mul_self_eq_zero_iff_of_posDef`).
The Positive.lean API then gives `killingForm < 0` on noncentral elements, and the centre is
trivial.

## Main results

* `TauCeti.CayleyDickson.killingForm_self_neg_of_ne_zero`: the Killing form is strictly negative
  on nonzero derivations.
* `TauCeti.CayleyDickson.compact_g2_derivation`: the combined statement.

## References

* R. D. Schafer, *An Introduction to Nonassociative Algebras*, Dover (1995), Ch. III.
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer (2012), §12.
-/

public section

open scoped Quaternion
open Module LieAlgebra

namespace TauCeti

namespace CayleyDickson

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Invertible (2 : K)] [Invertible (3 : K)]

/-! ### The norm bilinear form on CayleyDickson ℍ[K] -/

/-- The norm bilinear form `N(x, y) = trace(x * star y)` on the Cayley–Dickson double of the
quaternions. -/
private noncomputable def normBilinForm : LinearMap.BilinForm K (CayleyDickson ℍ[K]) :=
  LinearMap.mk₂ K
    (fun x y => trace (x * star y))
    (fun x₁ x₂ y => by simp [add_mul, map_add])
    (fun r x y => by simp [smul_mul_assoc])
    (fun x y₁ y₂ => by simp [mul_add, star_add, map_add])
    (fun r x y => by simp [mul_smul_comm, star_smul])

omit [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)] [Invertible (3 : K)] in
private theorem normBilinForm_apply (x y : CayleyDickson ℍ[K]) :
    normBilinForm x y = trace (x * star y) := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)] [Invertible (3 : K)] in
/-- The norm bilinear form is symmetric. -/
private theorem normBilinForm_isSymm : (normBilinForm (K := K)).IsSymm :=
  ⟨fun (x y : CayleyDickson ℍ[K]) => by
    rw [normBilinForm_apply, normBilinForm_apply]
    exact trace_mul_star_comm (R := K) (x := x) (y := y)⟩

omit [Invertible (2 : K)] [Invertible (3 : K)] in
/-- The norm bilinear form is positive-definite. -/
private theorem normBilinForm_posDef :
    (normBilinForm (K := K)).toQuadraticMap.PosDef := by
  intro x hx; change 0 < trace (x * star x)
  rw [trace_mul_star_self]; exact mul_pos two_pos (normSq_pos.mpr hx)

omit [Invertible (2 : K)] [Invertible (3 : K)] in
/-- A derivation of `CayleyDickson ℍ[K]` is skew-adjoint for the norm bilinear form. -/
private theorem derivation_mem_skewAdjoint
    (D : derivationLieAlgebra K (CayleyDickson ℍ[K])) :
    (D : Module.End K (CayleyDickson ℍ[K])) ∈
      (normBilinForm (K := K)).skewAdjointSubmodule := by
  intro x y
  -- goal: (-normBilinForm) (D x) y = normBilinForm x (D y)
  -- i.e. -trace(D x * star y) = trace(x * star(D y))
  simp only [normBilinForm_apply, LinearMap.neg_apply]
  linarith [trace_derivation_apply_mul_star_eq_neg D x y]

-- Make normBilinForm opaque to avoid heartbeat issues in downstream proofs
attribute [irreducible] normBilinForm

/-! ### Trace of D² is strictly negative for nonzero D -/

omit [Invertible (2 : K)] [Invertible (3 : K)] in
/-- The trace of `D²` is nonpositive for any derivation, because derivations are skew-adjoint
for the positive-definite norm form. -/
private theorem trace_sq_nonpos
    (D : derivationLieAlgebra K (CayleyDickson ℍ[K])) :
    LinearMap.trace K _ ((D : Module.End K (CayleyDickson ℍ[K])) *
      (D : Module.End K (CayleyDickson ℍ[K]))) ≤ 0 :=
  LinearMap.BilinForm.trace_mul_self_nonpos_of_posDef
    normBilinForm normBilinForm_isSymm normBilinForm_posDef
    _ (derivation_mem_skewAdjoint D)

omit [Invertible (2 : K)] [Invertible (3 : K)] in
/-- The trace of `D²` is zero iff `D = 0` as an endomorphism. -/
private theorem trace_sq_eq_zero_iff
    (D : derivationLieAlgebra K (CayleyDickson ℍ[K])) :
    LinearMap.trace K _ ((D : Module.End K (CayleyDickson ℍ[K])) *
      (D : Module.End K (CayleyDickson ℍ[K]))) = 0 ↔
      (D : Module.End K (CayleyDickson ℍ[K])) = 0 :=
  LinearMap.BilinForm.trace_mul_self_eq_zero_iff_of_posDef
    normBilinForm normBilinForm_isSymm normBilinForm_posDef
    _ (derivation_mem_skewAdjoint D)

omit [Invertible (2 : K)] [Invertible (3 : K)] in
/-- The trace of `D²` is strictly negative for a nonzero derivation. -/
private theorem trace_sq_neg
    (D : derivationLieAlgebra K (CayleyDickson ℍ[K])) (hD : D ≠ 0) :
    LinearMap.trace K _ ((D : Module.End K (CayleyDickson ℍ[K])) *
      (D : Module.End K (CayleyDickson ℍ[K]))) < 0 :=
  lt_of_le_of_ne (trace_sq_nonpos D) (fun h =>
    hD (Subtype.ext ((trace_sq_eq_zero_iff D).mp h)))

/-! ### Imaginary basis (redefined from Finrank.lean where they are private) -/

section CenterProof

variable {R : Type*} [CommRing R]

private def e₁ : CayleyDickson ℍ[R] := ⟨⟨0, 1, 0, 0⟩, 0⟩
private def e₂ : CayleyDickson ℍ[R] := ⟨⟨0, 0, 1, 0⟩, 0⟩
private def e₃ : CayleyDickson ℍ[R] := ⟨⟨0, 0, 0, 1⟩, 0⟩
private def e₄ : CayleyDickson ℍ[R] := ⟨0, ⟨1, 0, 0, 0⟩⟩
private def e₅ : CayleyDickson ℍ[R] := ⟨0, ⟨0, 1, 0, 0⟩⟩
private def e₆ : CayleyDickson ℍ[R] := ⟨0, ⟨0, 0, 1, 0⟩⟩
private def e₇ : CayleyDickson ℍ[R] := ⟨0, ⟨0, 0, 0, 1⟩⟩

/-- Simplify CayleyDickson expressions to quaternion component arithmetic. -/
local macro "basis_simp" : tactic =>
  `(tactic| (simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇,
      mul_fst, mul_snd, add_fst, add_snd, sub_fst, sub_snd, neg_fst, neg_snd,
      smul_fst, smul_snd, zero_fst, zero_snd, one_fst, one_snd,
      star_fst, star_snd,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
      Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul]; try ring))

/-- Prove CayleyDickson equalities by reducing to 8 quaternion components. -/
local macro "cd_ext" : tactic =>
  `(tactic| exact CayleyDickson.ext
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp)))

/-! ### Multiplication table (subset needed for center proof) -/

private theorem e₁_mul_e₂ : (e₁ : CayleyDickson ℍ[R]) * e₂ = e₃ := by cd_ext
private theorem e₁_mul_e₄ : (e₁ : CayleyDickson ℍ[R]) * e₄ = e₅ := by cd_ext
private theorem e₂_mul_e₄ : (e₂ : CayleyDickson ℍ[R]) * e₄ = e₆ := by cd_ext
private theorem e₃_mul_e₄ : (e₃ : CayleyDickson ℍ[R]) * e₄ = e₇ := by cd_ext
private theorem e₃_mul_e₂ : (e₃ : CayleyDickson ℍ[R]) * e₂ = -e₁ := by cd_ext

/-! ### Basis decomposition and imaginaryForm -/

private theorem eq_sum_smul_basis (x : CayleyDickson ℍ[R]) :
    x = x.fst.re • (1 : CayleyDickson ℍ[R]) + x.fst.imI • e₁ + x.fst.imJ • e₂ +
        x.fst.imK • e₃ + x.snd.re • e₄ + x.snd.imI • e₅ + x.snd.imJ • e₆ +
        x.snd.imK • e₇ :=
  CayleyDickson.ext
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))
    (QuaternionAlgebra.ext (by basis_simp) (by basis_simp) (by basis_simp) (by basis_simp))

private theorem imaginaryForm_e₁ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₁ = x.fst.imI := by
  simp only [imaginaryForm_apply, e₁]; basis_simp
private theorem imaginaryForm_e₂ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₂ = x.fst.imJ := by
  simp only [imaginaryForm_apply, e₂]; basis_simp
private theorem imaginaryForm_e₃ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₃ = x.fst.imK := by
  simp only [imaginaryForm_apply, e₃]; basis_simp
private theorem imaginaryForm_e₄ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₄ = x.snd.re := by
  simp only [imaginaryForm_apply, e₄]; basis_simp
private theorem imaginaryForm_e₅ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₅ = x.snd.imI := by
  simp only [imaginaryForm_apply, e₅]; basis_simp
private theorem imaginaryForm_e₆ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₆ = x.snd.imJ := by
  simp only [imaginaryForm_apply, e₆]; basis_simp
private theorem imaginaryForm_e₇ (x : CayleyDickson ℍ[R]) :
    imaginaryForm x e₇ = x.snd.imK := by
  simp only [imaginaryForm_apply, e₇]; basis_simp

private theorem eq_zero_of_imaginary_of_imaginaryForm_eq_zero [Invertible (2 : R)]
    {x : CayleyDickson ℍ[R]} (hm : x ∈ imaginary R)
    (h₁ : imaginaryForm x e₁ = 0) (h₂ : imaginaryForm x e₂ = 0)
    (h₃ : imaginaryForm x e₃ = 0) (h₄ : imaginaryForm x e₄ = 0)
    (h₅ : imaginaryForm x e₅ = 0) (h₆ : imaginaryForm x e₆ = 0)
    (h₇ : imaginaryForm x e₇ = 0) : x = 0 := by
  rw [imaginaryForm_e₁] at h₁; rw [imaginaryForm_e₂] at h₂; rw [imaginaryForm_e₃] at h₃
  rw [imaginaryForm_e₄] at h₄; rw [imaginaryForm_e₅] at h₅; rw [imaginaryForm_e₆] at h₆
  rw [imaginaryForm_e₇] at h₇
  exact CayleyDickson.ext
    (QuaternionAlgebra.ext (mem_imaginary_iff_re.mp hm) h₁ h₂ h₃)
    (QuaternionAlgebra.ext h₄ h₅ h₆ h₇)

/-! ### Derivation kills all basis elements if it kills generators -/

private theorem derivation_eq_zero_of_apply_e₁_e₂_e₄
    (D : derivationLieAlgebra R (CayleyDickson ℍ[R]))
    (h₁ : D.val e₁ = 0) (h₂ : D.val e₂ = 0) (h₄ : D.val e₄ = 0) :
    D = 0 := by
  have h₃ : D.val e₃ = 0 := by
    have := derivationLieAlgebra.leibniz D e₁ e₂
    rwa [e₁_mul_e₂, h₁, h₂, zero_mul, mul_zero, add_zero] at this
  have h₅ : D.val e₅ = 0 := by
    have := derivationLieAlgebra.leibniz D e₁ e₄
    rwa [e₁_mul_e₄, h₁, h₄, zero_mul, mul_zero, add_zero] at this
  have h₆ : D.val e₆ = 0 := by
    have := derivationLieAlgebra.leibniz D e₂ e₄
    rwa [e₂_mul_e₄, h₂, h₄, zero_mul, mul_zero, add_zero] at this
  have h₇ : D.val e₇ = 0 := by
    have := derivationLieAlgebra.leibniz D e₃ e₄
    rwa [e₃_mul_e₄, h₃, h₄, zero_mul, mul_zero, add_zero] at this
  refine derivationLieAlgebra.ext fun x => ?_
  change D.val x = 0
  conv_lhs => rw [eq_sum_smul_basis x]
  simp only [map_add, _root_.map_smul, derivationLieAlgebra.apply_one_eq_zero,
    h₁, h₂, h₃, h₄, h₅, h₆, h₇, smul_zero, add_zero]

/-! ### Schafer endomorphism evaluations -/

/-- Evaluate schaferEnd by unfolding and reducing to quaternion components. -/
local macro "schafer_cd_ext" : tactic =>
  `(tactic| (simp only [schaferEnd_apply, associator_apply]; cd_ext))

-- D₁₂ = schaferEnd(e₁, e₂)
private theorem schaferEnd_12_e₁ : schaferEnd (R := R) e₁ e₂ e₁ = (4 : R) • e₂ := by
  schafer_cd_ext
private theorem schaferEnd_12_e₂ : schaferEnd (R := R) e₁ e₂ e₂ = -(4 : R) • e₁ := by
  schafer_cd_ext
private theorem schaferEnd_12_e₃ : schaferEnd (R := R) e₁ e₂ e₃ = 0 := by
  schafer_cd_ext
private theorem schaferEnd_12_e₄ : schaferEnd (R := R) e₁ e₂ e₄ = -(2 : R) • e₇ := by
  schafer_cd_ext
private theorem schaferEnd_12_e₅ : schaferEnd (R := R) e₁ e₂ e₅ = (2 : R) • e₆ := by
  schafer_cd_ext
private theorem schaferEnd_12_e₆ : schaferEnd (R := R) e₁ e₂ e₆ = -(2 : R) • e₅ := by
  schafer_cd_ext
private theorem schaferEnd_12_e₇ : schaferEnd (R := R) e₁ e₂ e₇ = (2 : R) • e₄ := by
  schafer_cd_ext

-- D₁₃ = schaferEnd(e₁, e₃)
private theorem schaferEnd_13_e₁ : schaferEnd (R := R) e₁ e₃ e₁ = (4 : R) • e₃ := by
  schafer_cd_ext
private theorem schaferEnd_13_e₂ : schaferEnd (R := R) e₁ e₃ e₂ = 0 := by
  schafer_cd_ext
private theorem schaferEnd_13_e₃ : schaferEnd (R := R) e₁ e₃ e₃ = -(4 : R) • e₁ := by
  schafer_cd_ext
private theorem schaferEnd_13_e₄ : schaferEnd (R := R) e₁ e₃ e₄ = (2 : R) • e₆ := by
  schafer_cd_ext
private theorem schaferEnd_13_e₅ : schaferEnd (R := R) e₁ e₃ e₅ = (2 : R) • e₇ := by
  schafer_cd_ext
private theorem schaferEnd_13_e₆ : schaferEnd (R := R) e₁ e₃ e₆ = -(2 : R) • e₄ := by
  schafer_cd_ext
private theorem schaferEnd_13_e₇ : schaferEnd (R := R) e₁ e₃ e₇ = -(2 : R) • e₅ := by
  schafer_cd_ext

-- D₁₄ = schaferEnd(e₁, e₄) — only one evaluation needed
private theorem schaferEnd_14_e₁ : schaferEnd (R := R) e₁ e₄ e₁ = (4 : R) • e₄ := by
  schafer_cd_ext

/-! ### Composition evaluations D₁₃ ∘ D₁₂ and D₁₂ ∘ D₁₃ -/

-- D₁₃(D₁₂(eₖ)) for k = 1..7
private theorem comp_13_12_e₁ : schaferEnd (R := R) e₁ e₃ (schaferEnd e₁ e₂ e₁) = 0 := by
  rw [schaferEnd_12_e₁, map_smul, schaferEnd_13_e₂, smul_zero]
private theorem comp_13_12_e₂ :
    schaferEnd (R := R) e₁ e₃ (schaferEnd e₁ e₂ e₂) = -(16 : R) • e₃ := by
  rw [schaferEnd_12_e₂, _root_.map_smul, schaferEnd_13_e₁, smul_smul]; norm_num
private theorem comp_13_12_e₃ : schaferEnd (R := R) e₁ e₃ (schaferEnd e₁ e₂ e₃) = 0 := by
  rw [schaferEnd_12_e₃, map_zero]
private theorem comp_13_12_e₄ :
    schaferEnd (R := R) e₁ e₃ (schaferEnd e₁ e₂ e₄) = (4 : R) • e₅ := by
  rw [schaferEnd_12_e₄, _root_.map_smul, schaferEnd_13_e₇, smul_smul]; norm_num
private theorem comp_13_12_e₅ :
    schaferEnd (R := R) e₁ e₃ (schaferEnd e₁ e₂ e₅) = -(4 : R) • e₄ := by
  rw [schaferEnd_12_e₅, _root_.map_smul, schaferEnd_13_e₆, smul_smul]; norm_num
private theorem comp_13_12_e₆ :
    schaferEnd (R := R) e₁ e₃ (schaferEnd e₁ e₂ e₆) = -(4 : R) • e₇ := by
  rw [schaferEnd_12_e₆, _root_.map_smul, schaferEnd_13_e₅, smul_smul]; norm_num
private theorem comp_13_12_e₇ :
    schaferEnd (R := R) e₁ e₃ (schaferEnd e₁ e₂ e₇) = (4 : R) • e₆ := by
  rw [schaferEnd_12_e₇, _root_.map_smul, schaferEnd_13_e₄, smul_smul]; norm_num

-- D₁₂(D₁₃(eₖ)) — only need e₁ and e₃
private theorem comp_12_13_e₁ : schaferEnd (R := R) e₁ e₂ (schaferEnd e₁ e₃ e₁) = 0 := by
  rw [schaferEnd_13_e₁, map_smul, schaferEnd_12_e₃, smul_zero]
private theorem comp_12_13_e₃ :
    schaferEnd (R := R) e₁ e₂ (schaferEnd e₁ e₃ e₃) = -(16 : R) • e₂ := by
  rw [schaferEnd_13_e₃, _root_.map_smul, schaferEnd_12_e₁, smul_smul]; norm_num

end CenterProof

/-! ### Centre of the derivation algebra is trivial -/

omit [Invertible (3 : K)] in
/-- The centre of the derivation algebra of `CayleyDickson ℍ[K]` is trivial.

**Proof strategy.** For `D` in the centre, `D` commutes with Schafer derivations
`D₁₂ = schaferEnd e₁ e₂`, `D₁₃ = schaferEnd e₁ e₃`, `D₁₄ = schaferEnd e₁ e₄`.
Writing `p = D(e₁)` (imaginary):

1. `[D, D₁₂](e₁) = 0` → `4 · D(e₂) = D₁₂(p)`.
2. `[D, D₁₃](e₂) = 0` → `D₁₃(D(e₂)) = 0` → `D₁₃(D₁₂(p)) = 0`.
   This forces `p ∈ span{e₁, e₃}`.
3. `[D, D₁₂](e₃) = 0` → `D₁₂(D(e₃)) = 0` and `[D, D₁₃](e₁) = 0` → `D₁₂(D₁₃(p)) = 0`.
   This forces `p ∈ span{e₁}`.
4. The Leibniz rule at `(e₁, e₂)` gives `p = 0`.
5. `derivation_eq_zero_of_apply_e₁_e₂_e₄` closes.
-/
theorem center_derivationLieAlgebra_eq_bot :
    center K (derivationLieAlgebra K (CayleyDickson ℍ[K])) = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  rw [LieSubmodule.mem_bot]
  -- D commutes with every derivation: ⁅E, D⁆ = 0 means D(E(x)) = E(D(x))
  have hcomm : ∀ (E : derivationLieAlgebra K (CayleyDickson ℍ[K])) (x : CayleyDickson ℍ[K]),
      D.val (E.val x) = E.val (D.val x) := by
    intro E x
    have hlie : ⁅E, D⁆ = (0 : derivationLieAlgebra K _) := hD E
    have h := congr_arg (fun f => (f : Module.End K _) x)
      (congr_arg Subtype.val hlie)
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply,
      _root_.mul_apply_eq_comp, sub_eq_zero,
      ZeroMemClass.coe_zero, LinearMap.zero_apply] at h
    exact h.symm
  -- p = D(e₁) is imaginary
  set p := D.val e₁ with hp_def
  have hp_im : p ∈ imaginary K := derivation_apply_mem_imaginary D e₁
  -- [D, D₁₂] = 0 at e₁: 4•D(e₂) = schaferEnd(e₁,e₂)(p)
  have hDe₂ : (4 : K) • D.val e₂ = schaferEnd e₁ e₂ p := by
    have := hcomm (schaferDerivation e₁ e₂) e₁
    rw [coe_schaferDerivation, schaferEnd_12_e₁, _root_.map_smul] at this; exact this
  -- [D, D₁₃] = 0 at e₂: schaferEnd(e₁,e₃)(D(e₂)) = 0
  have h13_De₂ : schaferEnd e₁ e₃ (D.val e₂) = 0 := by
    have := hcomm (schaferDerivation e₁ e₃) e₂
    rw [coe_schaferDerivation, schaferEnd_13_e₂, map_zero] at this
    exact this.symm
  -- Combining: D₁₃(D₁₂(p)) = 0
  have hcomp₁ : schaferEnd e₁ e₃ (schaferEnd e₁ e₂ p) = 0 := by
    have : schaferEnd e₁ e₃ ((4 : K) • D.val e₂) = 0 := by
      rw [map_smul]; exact smul_eq_zero_of_right _ h13_De₂
    rwa [hDe₂] at this
  -- [D, D₁₃] = 0 at e₁: 4•D(e₃) = schaferEnd(e₁,e₃)(p)
  have hDe₃ : (4 : K) • D.val e₃ = schaferEnd e₁ e₃ p := by
    have := hcomm (schaferDerivation e₁ e₃) e₁
    rw [coe_schaferDerivation, schaferEnd_13_e₁, _root_.map_smul] at this; exact this
  -- [D, D₁₂] = 0 at e₃: schaferEnd(e₁,e₂)(D(e₃)) = 0
  have h12_De₃ : schaferEnd e₁ e₂ (D.val e₃) = 0 := by
    have := hcomm (schaferDerivation e₁ e₂) e₃
    rw [coe_schaferDerivation, schaferEnd_12_e₃, map_zero] at this
    exact this.symm
  -- D₁₂(D₁₃(p)) = 0
  have hcomp₂ : schaferEnd e₁ e₂ (schaferEnd e₁ e₃ p) = 0 := by
    have : schaferEnd e₁ e₂ ((4 : K) • D.val e₃) = 0 := by
      rw [map_smul]; exact smul_eq_zero_of_right _ h12_De₃
    rwa [hDe₃] at this
  -- Extract coordinates from hcomp₁ : D₁₃(D₁₂(p)) = 0.
  -- For each coordinate, extract a component, expand p, simp with comp lemmas + basis.
  -- Shared rewrite prefix for expanding p in the imaginary basis:
  -- ha₂: fst.imK (e₃ component) → -16*p.fst.imJ = 0
  have ha₂ : p.fst.imJ = 0 := by
    have h := hcomp₁
    rw [show p = p.fst.re • (1 : CayleyDickson ℍ[K]) + p.fst.imI • e₁ + p.fst.imJ • e₂ +
        p.fst.imK • e₃ + p.snd.re • e₄ + p.snd.imI • e₅ + p.snd.imJ • e₆ +
        p.snd.imK • e₇ from eq_sum_smul_basis p,
      mem_imaginary_iff_re.mp hp_im, zero_smul, zero_add] at h
    simp only [map_add, _root_.map_smul, comp_13_12_e₁, comp_13_12_e₂, comp_13_12_e₃,
      comp_13_12_e₄, comp_13_12_e₅, comp_13_12_e₆, comp_13_12_e₇, smul_zero] at h
    have := congr_arg (fun x => x.fst.imK) h
    simp only [add_fst, smul_fst, zero_fst,
      Quaternion.imK_add, Quaternion.imK_smul, Quaternion.imK_zero,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      e₃, e₄, e₅, e₆, e₇] at this
    linarith
  have ha₅ : p.snd.imI = 0 := by
    have h := hcomp₁
    rw [show p = p.fst.re • (1 : CayleyDickson ℍ[K]) + p.fst.imI • e₁ + p.fst.imJ • e₂ +
        p.fst.imK • e₃ + p.snd.re • e₄ + p.snd.imI • e₅ + p.snd.imJ • e₆ +
        p.snd.imK • e₇ from eq_sum_smul_basis p,
      mem_imaginary_iff_re.mp hp_im, zero_smul, zero_add] at h
    simp only [map_add, _root_.map_smul, comp_13_12_e₁, comp_13_12_e₂, comp_13_12_e₃,
      comp_13_12_e₄, comp_13_12_e₅, comp_13_12_e₆, comp_13_12_e₇, smul_zero] at h
    have := congr_arg (fun x => x.snd.re) h
    simp only [add_snd, smul_snd, zero_snd,
      Quaternion.re_add, Quaternion.re_smul, Quaternion.re_zero,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      e₃, e₄, e₅, e₆, e₇] at this
    linarith
  have ha₄ : p.snd.re = 0 := by
    have h := hcomp₁
    rw [show p = p.fst.re • (1 : CayleyDickson ℍ[K]) + p.fst.imI • e₁ + p.fst.imJ • e₂ +
        p.fst.imK • e₃ + p.snd.re • e₄ + p.snd.imI • e₅ + p.snd.imJ • e₆ +
        p.snd.imK • e₇ from eq_sum_smul_basis p,
      mem_imaginary_iff_re.mp hp_im, zero_smul, zero_add] at h
    simp only [map_add, _root_.map_smul, comp_13_12_e₁, comp_13_12_e₂, comp_13_12_e₃,
      comp_13_12_e₄, comp_13_12_e₅, comp_13_12_e₆, comp_13_12_e₇, smul_zero] at h
    have := congr_arg (fun x => x.snd.imI) h
    simp only [add_snd, smul_snd, zero_snd,
      Quaternion.imI_add, Quaternion.imI_smul, Quaternion.imI_zero,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      e₃, e₄, e₅, e₆, e₇] at this
    linarith
  have ha₇ : p.snd.imK = 0 := by
    have h := hcomp₁
    rw [show p = p.fst.re • (1 : CayleyDickson ℍ[K]) + p.fst.imI • e₁ + p.fst.imJ • e₂ +
        p.fst.imK • e₃ + p.snd.re • e₄ + p.snd.imI • e₅ + p.snd.imJ • e₆ +
        p.snd.imK • e₇ from eq_sum_smul_basis p,
      mem_imaginary_iff_re.mp hp_im, zero_smul, zero_add] at h
    simp only [map_add, _root_.map_smul, comp_13_12_e₁, comp_13_12_e₂, comp_13_12_e₃,
      comp_13_12_e₄, comp_13_12_e₅, comp_13_12_e₆, comp_13_12_e₇, smul_zero] at h
    have := congr_arg (fun x => x.snd.imJ) h
    simp only [add_snd, smul_snd, zero_snd,
      Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_zero,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      e₃, e₄, e₅, e₆, e₇] at this
    linarith
  have ha₆ : p.snd.imJ = 0 := by
    have h := hcomp₁
    rw [show p = p.fst.re • (1 : CayleyDickson ℍ[K]) + p.fst.imI • e₁ + p.fst.imJ • e₂ +
        p.fst.imK • e₃ + p.snd.re • e₄ + p.snd.imI • e₅ + p.snd.imJ • e₆ +
        p.snd.imK • e₇ from eq_sum_smul_basis p,
      mem_imaginary_iff_re.mp hp_im, zero_smul, zero_add] at h
    simp only [map_add, _root_.map_smul, comp_13_12_e₁, comp_13_12_e₂, comp_13_12_e₃,
      comp_13_12_e₄, comp_13_12_e₅, comp_13_12_e₆, comp_13_12_e₇, smul_zero] at h
    have := congr_arg (fun x => x.snd.imK) h
    simp only [add_snd, smul_snd, zero_snd,
      Quaternion.imK_add, Quaternion.imK_smul, Quaternion.imK_zero,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      e₃, e₄, e₅, e₆, e₇] at this
    linarith
  have ha₃ : p.fst.imK = 0 := by
    have h := hcomp₂
    rw [show p = p.fst.re • (1 : CayleyDickson ℍ[K]) + p.fst.imI • e₁ + p.fst.imJ • e₂ +
        p.fst.imK • e₃ + p.snd.re • e₄ + p.snd.imI • e₅ + p.snd.imJ • e₆ +
        p.snd.imK • e₇ from eq_sum_smul_basis p,
      mem_imaginary_iff_re.mp hp_im, ha₂, ha₄, ha₅, ha₆, ha₇,
      zero_smul, zero_add, zero_smul, add_zero, zero_smul, add_zero,
      zero_smul, add_zero, zero_smul, add_zero] at h
    simp only [map_add, _root_.map_smul, comp_12_13_e₁, comp_12_13_e₃, smul_zero] at h
    have := congr_arg (fun x => x.fst.imJ) h
    simp only [add_fst, smul_fst, zero_fst,
      Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_zero,
      smul_eq_mul, mul_one, zero_add,
      e₁, e₂, e₃] at this
    linarith
  -- Now p = a₁•e₁. Leibniz(e₁,e₂) forces a₁ = 0.
  have ha₁ : p.fst.imI = 0 := by
    have hp_eq : p = p.fst.imI • e₁ := by
      have h := eq_sum_smul_basis p
      rw [mem_imaginary_iff_re.mp hp_im, ha₂, ha₃, ha₄, ha₅, ha₆, ha₇] at h
      simpa only [zero_smul, add_zero, zero_add] using h
    set a₁ := p.fst.imI
    have hleib := derivationLieAlgebra.leibniz D e₁ e₂
    rw [e₁_mul_e₂] at hleib
    have hDe₂_eq : D.val e₂ = a₁ • e₂ := by
      have h := hDe₂; rw [hp_eq, map_smul, schaferEnd_12_e₁, smul_comm] at h
      exact (isUnit_iff_ne_zero.mpr (by positivity : (4 : K) ≠ 0)).smul_left_cancel.mp h
    have hDe₃_eq : D.val e₃ = a₁ • e₃ := by
      have h := hDe₃; rw [hp_eq, map_smul, schaferEnd_13_e₁, smul_comm] at h
      exact (isUnit_iff_ne_zero.mpr (by positivity : (4 : K) ≠ 0)).smul_left_cancel.mp h
    rw [hDe₂_eq, hDe₃_eq, hp_def.symm.trans hp_eq, smul_mul_assoc, mul_smul_comm,
      e₁_mul_e₂] at hleib
    have := congr_arg (fun x => x.fst.imK) hleib
    simp only [e₃, smul_fst, add_fst, Quaternion.imK_smul, Quaternion.imK_add,
      smul_eq_mul, mul_one] at this
    linarith
  -- p = 0 since all imaginary coordinates vanish
  have hp_zero : p = 0 := by
    rw [eq_sum_smul_basis p, mem_imaginary_iff_re.mp hp_im,
      ha₁, ha₂, ha₃, ha₄, ha₅, ha₆, ha₇]
    simp only [zero_smul, add_zero]
  have hDe₁ : D.val e₁ = 0 := by rw [← hp_def]; exact hp_zero
  have hDe₂_zero : D.val e₂ = 0 := by
    have h := hDe₂; rw [hp_zero, map_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (by positivity : (4 : K) ≠ 0)
  have hDe₄ : D.val e₄ = 0 := by
    have := hcomm (schaferDerivation e₁ e₄) e₁
    rw [coe_schaferDerivation, schaferEnd_14_e₁, _root_.map_smul] at this
    rw [show D.val e₁ = 0 from by rw [← hp_def]; exact hp_zero, map_zero] at this
    exact (smul_eq_zero.mp this).resolve_left (by positivity : (4 : K) ≠ 0)
  exact derivation_eq_zero_of_apply_e₁_e₂_e₄ D hDe₁ hDe₂_zero hDe₄

/-! ### Main theorems -/

/-- The Killing form of the derivation algebra of `CayleyDickson ℍ[K]` is strictly negative on
nonzero elements. Uses the Positive.lean API: the negative trace form of the fundamental
representation is a positive-definite invariant form, and the centre is trivial, so
`killingForm_self_neg_of_posDef_of_notMem_center` applies. -/
theorem killingForm_self_neg_of_ne_zero
    (D : derivationLieAlgebra K (CayleyDickson ℍ[K])) (hD : D ≠ 0) :
    killingForm K (derivationLieAlgebra K (CayleyDickson ℍ[K])) D D < 0 := by
  -- Finite-dimensional
  have : FiniteDimensional K (derivationLieAlgebra K (CayleyDickson ℍ[K])) :=
    Module.finite_of_finrank_eq_succ (n := 13) (by rw [finrank_derivationLieAlgebra])
  -- Centre is trivial
  have hcenter := center_derivationLieAlgebra_eq_bot (K := K)
  have hD_not_center :
      D ∉ center K (derivationLieAlgebra K (CayleyDickson ℍ[K])) := by
    rw [hcenter]; exact fun h => hD ((LieSubmodule.mem_bot _).mp h)
  -- The negative trace form of the fundamental representation
  let B : LinearMap.BilinForm K (derivationLieAlgebra K (CayleyDickson ℍ[K])) :=
    -(LieModule.traceForm K _ (CayleyDickson ℍ[K]))
  -- Symmetry
  have hsymm : B.IsSymm :=
    ⟨fun x y => by
      show B x y = B y x
      exact congr_arg Neg.neg ((LieModule.traceForm_isSymm K _ (CayleyDickson ℍ[K])).eq x y)⟩
  -- Positive definiteness (from trace_sq_neg)
  have hpos : B.toQuadraticMap.PosDef := by
    intro x hx
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, B, LinearMap.neg_apply, neg_pos]
    rw [LieModule.traceForm_apply_apply, ← Module.End.mul_eq_comp]
    exact trace_sq_neg x hx
  -- Lie invariance
  have hinv : B.lieInvariant (derivationLieAlgebra K (CayleyDickson ℍ[K])) := by
    intro x y z
    simp only [B, LinearMap.neg_apply, neg_inj]
    exact LieModule.traceForm_lieInvariant K _ (CayleyDickson ℍ[K]) x y z
  exact LinearMap.BilinForm.killingForm_self_neg_of_posDef_of_notMem_center
    B hsymm hpos hinv D hD_not_center

/-- **Compact G₂**: the derivation algebra of the Cayley–Dickson double of the quaternions over
an ordered field has dimension 14 and strictly negative-definite Killing form. -/
theorem compact_g2_derivation :
    finrank K (derivationLieAlgebra K (CayleyDickson ℍ[K])) = 14 ∧
    ∀ D : derivationLieAlgebra K (CayleyDickson ℍ[K]),
      D ≠ 0 → killingForm K _ D D < 0 :=
  ⟨finrank_derivationLieAlgebra K, killingForm_self_neg_of_ne_zero⟩

end CayleyDickson

end TauCeti
