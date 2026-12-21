/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar
public import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Algebra.Star.SelfAdjoint
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.FiniteProduct

/-!
# Haar measure under `X ↦ g X aᴴ`

Let `R` be a locally compact second countable commutative topological ring with a continuous
involution, and write `|a|_p` for the factor by which `a ∈ GL_p(R)` scales the additive Haar
measure of the column vectors `R^p` (`MeasureTheory.distribHaarChar`). For `g ∈ GL_m(R)` and
`a ∈ GL_p(R)`,

* the map `X ↦ g X aᴴ` scales the additive Haar measure of the `m × p` matrices over `R` by
  `|g|_m ^ |p| |a|_p ^ |m|`;
* if `2` is invertible in `R` and `R` has a unit `j` with `star j = -j`, the map `h ↦ a h aᴴ` scales
  the additive Haar measure of the hermitian `p × p` matrices over `R` by `|a|_p ^ |p|`.

These are the two factors of the module of a Levi element acting by conjugation on the unipotent
radical of a parabolic subgroup of a unitary group.

## Main results

* `MeasureTheory.Measure.map_mul_mul_conjTranspose_addHaar`: the scaling of Haar measure on
  rectangular matrices.
* `MeasureTheory.Measure.map_conj_selfAdjoint_addHaar`: the scaling of Haar measure on hermitian
  matrices.

## Attribution

Adapted from `New.volume_map_mul_mul_adele` in `src/Lib/Adelic/Adeles/IdeleModulus.lean` and
`New.Exchange.map_conjugate_selfAdjoint` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There `R` is the adele ring of a CM field and `p` is a point;
here `R` is any ring as above, `p` is any finite type, and the rectangular case is read off the rows
and the columns instead of a Kronecker product.
-/

public section

open Matrix MeasureTheory Measure
open scoped NNReal

namespace MeasureTheory.Measure

variable {R : Type*} [CommRing R] [StarRing R]
  {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

/-- `GL_m(R) × GL_p(R)` acts on the `m × p` matrices by `(g, a) • X = g X aᴴ`. -/
private abbrev rectAction : DistribMulAction (GL m R × GL p R) (Matrix m p R) where
  smul x X := (x.1 : Matrix m m R) * X * (x.2 : Matrix p p R)ᴴ
  one_smul X := by simp [HSMul.hSMul]
  mul_smul x y X := by simp [HSMul.hSMul, Matrix.mul_assoc]
  smul_zero x := by simp [HSMul.hSMul]
  smul_add x X Y := by simp [HSMul.hSMul, Matrix.mul_add, Matrix.add_mul]

attribute [local instance] rectAction

private theorem rect_smul_def (x : GL m R × GL p R) (X : Matrix m p R) :
    x • X = (x.1 : Matrix m m R) * X * (x.2 : Matrix p p R)ᴴ := rfl

/-- `GL_p(R)` acts on the hermitian `p × p` matrices by `a • h = a h aᴴ`. -/
private abbrev hermAction : DistribMulAction (GL p R) (selfAdjoint (Matrix p p R)) where
  smul a h := ⟨(a : Matrix p p R) * h * (a : Matrix p p R)ᴴ, h.property.conjugate _⟩
  one_smul h := Subtype.ext (by simp [HSMul.hSMul])
  mul_smul a b h := Subtype.ext (by simp [HSMul.hSMul, Matrix.mul_assoc])
  smul_zero a := Subtype.ext (by simp [HSMul.hSMul])
  smul_add a h h' := Subtype.ext (by simp [HSMul.hSMul, Matrix.mul_add, Matrix.add_mul])

attribute [local instance] hermAction

private theorem coe_herm_smul (a : GL p R) (h : selfAdjoint (Matrix p p R)) :
    ((a • h : selfAdjoint (Matrix p p R)) : Matrix p p R) =
      (a : Matrix p p R) * h * (a : Matrix p p R)ᴴ := rfl

variable [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]

omit [ContinuousStar R] in
private theorem continuousConstSMul_rect :
    ContinuousConstSMul (GL m R × GL p R) (Matrix m p R) :=
  ⟨fun x ↦ by simp only [rect_smul_def]; fun_prop⟩

attribute [local instance] continuousConstSMul_rect

variable [LocallyCompactSpace R] [SecondCountableTopology R]

/-- `g` acts on the columns of a matrix, and `a` on the rows of its conjugate transpose. -/
private theorem distribHaarChar_rect (g : GL m R) (a : GL p R) :
    distribHaarChar (Matrix m p R) (g, a) =
      distribHaarChar (m → R) g ^ Fintype.card p * distribHaarChar (p → R) a ^ Fintype.card m := by
  have h_mul : ((g, a) : GL m R × GL p R) = (g, 1) * (1, a) := by simp
  let e : Matrix m p R ≃ₜ+ (p → m → R) :=
    { toFun X i := X.col i
      invFun v := Matrix.of fun i k ↦ v k i
      map_add' _ _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e' : Matrix m p R ≃ₜ+ (m → p → R) :=
    { toFun X i := Xᴴ.col i
      invFun v := (Matrix.of fun i k ↦ v k i)ᴴ
      left_inv X := by ext; simp
      right_inv v := by ext; simp
      map_add' _ _ := by ext; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  -- The entries of the two homeomorphisms, by their definitions.
  have he (X : Matrix m p R) (i : p) (k : m) : e X i k = X k i := rfl
  have he' (X : Matrix m p R) (i : m) (k : p) : e' X i k = star (X i k) := rfl
  have h₁ : distribHaarChar (Matrix m p R) ((g, 1) : GL m R × GL p R) =
      distribHaarChar (p → m → R) g :=
    e.distribHaarChar_eq _ _ fun X ↦ by
      ext i k
      simp [he, rect_smul_def, Units.smul_def, Matrix.mul_apply, mulVec, dotProduct]
  have h₂ : distribHaarChar (Matrix m p R) ((1, a) : GL m R × GL p R) =
      distribHaarChar (m → p → R) a :=
    e'.distribHaarChar_eq _ _ fun X ↦ by
      ext i k
      simp [he', rect_smul_def, Units.smul_def, Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  rw [h_mul, map_mul, h₁, h₂, distribHaarChar_pi, distribHaarChar_pi]
  simp

omit [ContinuousStar R] [LocallyCompactSpace R] [SecondCountableTopology R] in
private theorem continuousConstSMul_herm :
    ContinuousConstSMul (GL p R) (selfAdjoint (Matrix p p R)) :=
  ⟨fun a ↦ continuous_induced_rng.2 (by
    simp only [Function.comp_def, coe_herm_smul]; fun_prop)⟩

attribute [local instance] continuousConstSMul_herm

variable [T2Space R]

/-- A matrix is `h + j h'` for unique hermitian `h`, `h'`, and `X ↦ a X aᴴ` acts on both. -/
private theorem distribHaarChar_herm [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)
    (a : GL p R) :
    distribHaarChar (selfAdjoint (Matrix p p R)) a =
      distribHaarChar (p → R) a ^ Fintype.card p := by
  have hj' : star ((j⁻¹ : Rˣ) : R) = -((j⁻¹ : Rˣ) : R) := by
    rw [← Units.coe_star, star_inv, show star j = -j from Units.ext hj, inv_neg, Units.val_neg]
  have h2 : star (⅟2 : R) = ⅟2 := by
    rw [star_invOf]; simp
  let e : selfAdjoint (Matrix p p R) × selfAdjoint (Matrix p p R) ≃ₜ+ Matrix p p R :=
    { toFun x := (x.1 : Matrix p p R) + (j : R) • (x.2 : Matrix p p R)
      invFun X := (⟨(⅟2 : R) • (X + Xᴴ), by
          simp [selfAdjoint.mem_iff, star_eq_conjTranspose, h2, add_comm]⟩,
        ⟨(⅟2 * ((j⁻¹ : Rˣ) : R)) • (X - Xᴴ), by
          simp [selfAdjoint.mem_iff, star_eq_conjTranspose, h2, hj', mul_comm, ← smul_neg]⟩)
      left_inv x := by
        have h₁ : (x.1 : Matrix p p R)ᴴ = x.1 := x.1.property
        have h₂ : (x.2 : Matrix p p R)ᴴ = x.2 := x.2.property
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp only [conjTranspose_add, conjTranspose_smul, h₁, h₂, hj, neg_smul]
          rw [show (x.1 : Matrix p p R) + (j : R) • (x.2 : Matrix p p R) +
            (x.1 + -((j : R) • (x.2 : Matrix p p R))) = (2 : R) • (x.1 : Matrix p p R) by
              rw [two_smul]; abel, smul_smul, invOf_mul_self, one_smul]
        · simp only [conjTranspose_add, conjTranspose_smul, h₁, h₂, hj, neg_smul]
          rw [show (x.1 : Matrix p p R) + (j : R) • (x.2 : Matrix p p R) -
            (x.1 + -((j : R) • (x.2 : Matrix p p R))) = (2 * j : R) • (x.2 : Matrix p p R) by
              rw [mul_smul, two_smul]; abel, smul_smul,
            show ⅟2 * ((j⁻¹ : Rˣ) : R) * (2 * j) = (⅟2 * 2) * (((j⁻¹ : Rˣ) : R) * j) by ring,
            invOf_mul_self, Units.inv_mul, one_mul, one_smul]
      right_inv X := by
        simp only [smul_smul]
        rw [show (j : R) * (⅟2 * ((j⁻¹ : Rˣ) : R)) = ⅟2 * (((j : Rˣ) : R) * ((j⁻¹ : Rˣ) : R)) by
          ring, Units.mul_inv, mul_one, ← smul_add,
          show X + Xᴴ + (X - Xᴴ) = (2 : R) • X by rw [two_smul]; abel, smul_smul, invOf_mul_self,
          one_smul]
      map_add' x y := by
        simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, smul_add]; abel
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  -- `e` by its definition.
  have he (x) : e x = (x.1 : Matrix p p R) + (j : R) • (x.2 : Matrix p p R) := rfl
  have h := e.distribHaarChar_eq a ((a, a) : GL p R × GL p R) fun x ↦ by
    simp [he, rect_smul_def, coe_herm_smul]
  rw [distribHaarChar_prod, distribHaarChar_rect, ← sq, ← sq] at h
  exact (pow_left_inj₀ zero_le zero_le two_ne_zero).1 h

variable [MeasurableSpace R] [BorelSpace R]

/-- **The Haar measure of rectangular matrices under `X ↦ g X aᴴ`.** Pushing an additive Haar
measure on the `m × p` matrices over `R` forward along `X ↦ g X aᴴ`, for `g ∈ GL_m(R)` and
`a ∈ GL_p(R)`, divides it by `|g| ^ |p| |a| ^ |m|`, where `|g|` and `|a|` are the factors by which
`g` and `a` scale Haar measure on column vectors. -/
theorem map_mul_mul_conjTranspose_addHaar (μ : Measure (Matrix m p R)) [μ.IsAddHaarMeasure]
    (g : GL m R) (a : GL p R) :
    μ.map (fun X ↦ (g : Matrix m m R) * X * (a : Matrix p p R)ᴴ) =
      (distribHaarChar (m → R) g ^ Fintype.card p *
        distribHaarChar (p → R) a ^ Fintype.card m)⁻¹ • μ := by
  rw [← distribHaarChar_rect]
  exact map_smul_eq_inv_distribHaarChar_smul μ ((g, a) : GL m R × GL p R)

/-- **The Haar measure of hermitian matrices under `h ↦ a h aᴴ`.** Let `2` be invertible in `R` and
let `j` be a unit of `R` with `star j = -j`. Pushing an additive Haar measure on the hermitian
`p × p` matrices over `R` forward along `h ↦ a h aᴴ`, for `a ∈ GL_p(R)`, divides it by `|a| ^ |p|`,
where `|a|` is the factor by which `a` scales Haar measure on column vectors. -/
theorem map_conj_selfAdjoint_addHaar [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)
    (μ : Measure (selfAdjoint (Matrix p p R))) [μ.IsAddHaarMeasure] (a : GL p R) :
    μ.map (fun h : selfAdjoint (Matrix p p R) ↦ (⟨(a : Matrix p p R) * h * (a : Matrix p p R)ᴴ,
        h.property.conjugate (a : Matrix p p R)⟩ : selfAdjoint (Matrix p p R))) =
      (distribHaarChar (p → R) a ^ Fintype.card p)⁻¹ • μ := by
  rw [← distribHaarChar_herm hj]
  exact map_smul_eq_inv_distribHaarChar_smul μ a

end MeasureTheory.Measure
