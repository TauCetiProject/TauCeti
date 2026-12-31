/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Hermitian.Translation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Isometry
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.Pow
import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The unitary group acting on the Hermitian function field

Let `K` have exponential characteristic `p`, let `q = p ^ n > 1`, and let `x, y` be Hermitian
coordinates on `F / K`: `F = K(x, y)` with `x` transcendental and `y ^ q + y = x ^ (q + 1)`. In
homogeneous coordinates `x = X / Z`, `y = Y / Z` the curve is

`X ^ (q + 1) - Y ^ q Z - Z ^ q Y = 0`,

the isotropic cone of the Hermitian form `h(v, w) = σ(v₀) w₀ - σ(v₁) w₂ - σ(v₂) w₁` with
`σ(t) = t ^ q`, whose Gram matrix is `TauCeti.hermitianGramMatrix K`. Its isometry group
`TauCeti.hermitianUnitaryGroup K p n` consists of the invertible `3 × 3` matrices `g` over `K`
with `(g ^ σ)ᵀ H g = H`. Over `K ⊇ 𝔽_{q²}` this is the general unitary group `GU₃(q)` of the
form.

An isometry `g` maps the curve to itself: if `v = (x, y, 1)`, then `g v = (u, w, 1)` up to the
nonzero factor `(g v)₂`, where `(u, w)` is again a solution of `w ^ q + w = u ^ (q + 1)` with `u`
transcendental. So `x ↦ u`, `y ↦ w` defines a `K`-endomorphism of `F`
(`TauCeti.IsHermitianCoordinates.liftAlgHom`), the pullback of functions along the projective
transformation `g`. Pulling back along `g k` is pulling back along `g` and then along `k`, so
the inverse pullbacks form a group homomorphism

`TauCeti.IsHermitianCoordinates.unitaryAutHom : hermitianUnitaryGroup K p n →* (F ≃ₐ[K] F)`,

with `(unitaryAutHom g).symm x = (g v)₀ / (g v)₂` and
`(unitaryAutHom g).symm y = (g v)₁ / (g v)₂`. Its kernel consists of the scalar matrices
(`TauCeti.IsHermitianCoordinates.unitaryAutHom_eq_one_iff`). Thus its image is the quotient of
this `K`-valued isometry group by its scalar matrices; when `K` contains `𝔽_{q²}`, it is a copy
of the projective unitary group `PGU₃(q)`. For `q ≥ 3`, over the algebraic closure of `𝔽_q`,
that image is the whole automorphism group of the Hermitian function field, of order
`q³ (q³ + 1) (q² - 1)`
(Stichtenoth, Section 6.4; Leopoldt); this file constructs the homomorphism and computes its
kernel, but does not prove surjectivity. The image contains the translations of
`TauCeti.FieldTheory.FunctionField.Hermitian.Translation`
(`TauCeti.IsHermitianCoordinates.hermitianTranslations_le_range_unitaryAutHom`): the
translation `x ↦ x + a`, `y ↦ y + a ^ q x + b` is the transformation of the unitary matrix
`!![1, 0, a; a ^ q, 1, b; 0, 0, 1]`.

The proofs use that `x, y, 1` are linearly independent over `K`
(`TauCeti.IsHermitianCoordinates.linearIndependent`), because `x` is transcendental and `y` has
degree `q > 1` over `K(x)`, and that `K` is the full constant field of `F`
(`TauCeti.IsHermitianCoordinates.isIntegrallyClosedIn`). The first makes `(g v)₂` nonzero; the
second makes `u` transcendental, since a constant `u = c` would give the relation
`(g v)₀ = c (g v)₂`. For the kernel, an automorphism fixing `x` and `y` has `g v = d v` with
`d = (g v)₂`; multiplication by `d` preserves the `K`-span of `x, y, 1`, so `d` is integral over
`K` and hence a constant `c`, and independence gives `g = c · 1`.

## Main definitions

* `TauCeti.hermitianGramMatrix K`: the Gram matrix `!![1, 0, 0; 0, 0, -1; 0, -1, 0]`.
* `TauCeti.hermitianUnitaryGroup K p n`: the isometry group of the Hermitian form of the curve,
  for the twist `t ↦ t ^ p ^ n`.
* `TauCeti.unitaryTranslation`: the unitary matrix `!![1, 0, a; a ^ q, 1, b; 0, 0, 1]`.
* `TauCeti.IsHermitianCoordinates.unitaryAutHom`: its action on `F` by `K`-automorphisms.

## Main results

* `TauCeti.IsHermitianCoordinates.linearIndependent`: `x, y, 1` are linearly independent over `K`.
* `TauCeti.hermitianForm_map_mulVec`: the unitary group preserves the homogeneous Hermitian
  polynomial of degree `q + 1`.
* `TauCeti.IsHermitianCoordinates.unitaryAutHom_symm_apply_x` and
  `TauCeti.IsHermitianCoordinates.unitaryAutHom_symm_apply_y`: the inverse of the action of `g` is
  the substitution `(x, y) ↦ ((g v)₀ / (g v)₂, (g v)₁ / (g v)₂)`.
* `TauCeti.IsHermitianCoordinates.unitaryAutHom_eq_one_iff`: the kernel is the scalar matrices.
* `TauCeti.IsHermitianCoordinates.unitaryAutHom_symm_unitaryTranslation` and
  `TauCeti.IsHermitianCoordinates.hermitianTranslations_le_range_unitaryAutHom`: the translations
  are induced by the unitary matrices `TauCeti.unitaryTranslation`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.4 and Example 6.3.6.
* H.-W. Leopoldt, *Über die Automorphismengruppe des Fermatkörpers*, J. Number Theory 56 (1996),
  256–282.
-/

public section

open Matrix
open scoped IntermediateField

namespace TauCeti

/-! ### The unitary group of the Hermitian form -/

/-- The Gram matrix `!![1, 0, 0; 0, 0, -1; 0, -1, 0]` of the Hermitian form
`h(v, w) = σ(v₀) w₀ - σ(v₁) w₂ - σ(v₂) w₁` whose isotropic cone is the Hermitian curve
`X ^ (q + 1) = Y ^ q Z + Z ^ q Y`. -/
def hermitianGramMatrix (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, 0, -1; 0, -1, 0]

/-- **The unitary group of the Hermitian curve**: the invertible matrices `g` with
`(g ^ σ)ᵀ H g = H`, where `H = TauCeti.hermitianGramMatrix K` and `σ(t) = t ^ p ^ n`. Over a field
containing `𝔽_{q²}`, `q = p ^ n > 1`, it is the general unitary group `GU₃(q)` of the form. -/
def hermitianUnitaryGroup (K : Type*) [CommRing K] (p n : ℕ) [ExpChar K p] :
    Subgroup (GL (Fin 3) K) :=
  (hermitianGramMatrix K).isometryGroup (iterateFrobenius K p n)

variable {K : Type*} [CommRing K] {p n : ℕ} [ExpChar K p]

/-- Membership in the unitary group of the Hermitian curve is the equation `(g ^ σ)ᵀ H g = H`. -/
theorem mem_hermitianUnitaryGroup_iff {g : GL (Fin 3) K} :
    g ∈ hermitianUnitaryGroup K p n ↔
      ((g : Matrix (Fin 3) (Fin 3) K).map (iterateFrobenius K p n))ᵀ * hermitianGramMatrix K *
        g = hermitianGramMatrix K :=
  mem_isometryGroup_iff

/-- The value `h(z, z)` of the Hermitian form is the homogeneous polynomial of degree `q + 1`
`z₀ ^ (q + 1) - z₁ ^ q z₂ - z₂ ^ q z₁`. -/
private theorem iterateFrobenius_comp_dotProduct_mulVec {S : Type*} [CommRing S] [ExpChar S p]
    (z : Fin 3 → S) :
    (iterateFrobenius S p n ∘ z) ⬝ᵥ (hermitianGramMatrix S *ᵥ z) =
      z 0 ^ (p ^ n + 1) - z 1 ^ p ^ n * z 2 - z 2 ^ p ^ n * z 1 := by
  simp only [hermitianGramMatrix, dotProduct, mulVec, Fin.sum_univ_three, Function.comp_apply,
    iterateFrobenius_def, cons_val, cons_val_zero, cons_val_one, of_apply]
  ring

/-- **The unitary group preserves the homogeneous Hermitian polynomial of degree `q + 1`**,
over every commutative `K`-algebra `A`:
for `g ∈ hermitianUnitaryGroup K p n` and `z : Fin 3 → A`, the vector `w = g z` has
`w₀ ^ (q + 1) - w₁ ^ q w₂ - w₂ ^ q w₁ = z₀ ^ (q + 1) - z₁ ^ q z₂ - z₂ ^ q z₁`. -/
theorem hermitianForm_map_mulVec {A : Type*} [CommRing A] [Algebra K A] [ExpChar A p]
    {g : GL (Fin 3) K} (hg : g ∈ hermitianUnitaryGroup K p n) (z : Fin 3 → A) :
    ((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K A) *ᵥ z) 0 ^ (p ^ n + 1) -
        ((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K A) *ᵥ z) 1 ^ p ^ n *
          ((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K A) *ᵥ z) 2 -
        ((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K A) *ᵥ z) 2 ^ p ^ n *
          ((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K A) *ᵥ z) 1 =
      z 0 ^ (p ^ n + 1) - z 1 ^ p ^ n * z 2 - z 2 ^ p ^ n * z 1 := by
  have hA := map_mem_isometryGroup (algebraMap K A) (τ := iterateFrobenius A p n)
    (fun t ↦ by simp [iterateFrobenius_def]) hg
  have hcoe : (GeneralLinearGroup.map (algebraMap K A) g : Matrix (Fin 3) (Fin 3) A) =
      (g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K A) := by
    ext i j
    exact GeneralLinearGroup.map_apply _ i j g
  have hH : (hermitianGramMatrix K).map (algebraMap K A) = hermitianGramMatrix A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hermitianGramMatrix]
  rw [mem_isometryGroup_iff, hcoe, hH] at hA
  rw [← iterateFrobenius_comp_dotProduct_mulVec, ← iterateFrobenius_comp_dotProduct_mulVec,
    comp_mulVec_dotProduct_mulVec_mulVec hA]

section Field

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p]

/-- **The unitary matrix of a translation**: for `a ^ (q ^ 2) = a` and `b ^ q + b = a ^ (q + 1)`,
`q = p ^ n`, the matrix `!![1, 0, a; a ^ q, 1, b; 0, 0, 1]` of determinant one lies in the unitary
group of the Hermitian curve. It induces the translation `x ↦ x + a`, `y ↦ y + a ^ q x + b`
(`TauCeti.IsHermitianCoordinates.unitaryAutHom_symm_unitaryTranslation`). -/
noncomputable def unitaryTranslation {a b : K} (ha : a ^ (p ^ n) ^ 2 = a)
    (hb : b ^ p ^ n + b = a ^ (p ^ n + 1)) : hermitianUnitaryGroup K p n :=
  ⟨GeneralLinearGroup.mkOfDetNeZero !![1, 0, a; a ^ p ^ n, 1, b; 0, 0, 1]
    (by simp [det_fin_three]), by
    have hq : p ^ n ≠ 0 := (expChar_pow_pos K p n).ne'
    have ha' : (a ^ p ^ n) ^ p ^ n = a := pow_pow_eq_self_of_pow_sq_eq_self ha
    rw [mem_hermitianUnitaryGroup_iff, GeneralLinearGroup.val_mkOfDetNeZero]
    have hmap : ((!![1, 0, a; a ^ p ^ n, 1, b; 0, 0, 1] : Matrix (Fin 3) (Fin 3) K).map
        (iterateFrobenius K p n))ᵀ = !![1, a, 0; 0, 1, 0; a ^ p ^ n, b ^ p ^ n, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [iterateFrobenius_def, ha', zero_pow hq]
    rw [hmap]
    have hab : a ^ p ^ n * a + (-b + -b ^ p ^ n) = 0 := by linear_combination -hb
    simpa [hermitianGramMatrix] using hab⟩

/-- The matrix of `TauCeti.unitaryTranslation ha hb` is `!![1, 0, a; a ^ q, 1, b; 0, 0, 1]`. -/
@[simp]
theorem coe_unitaryTranslation {a b : K} (ha : a ^ (p ^ n) ^ 2 = a)
    (hb : b ^ p ^ n + b = a ^ (p ^ n + 1)) :
    (((unitaryTranslation ha hb : hermitianUnitaryGroup K p n) : GL (Fin 3) K) :
      Matrix (Fin 3) (Fin 3) K) = !![1, 0, a; a ^ p ^ n, 1, b; 0, 0, 1] :=
  GeneralLinearGroup.val_mkOfDetNeZero _ _

end Field

namespace IsHermitianCoordinates

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-! ### Linear independence of `x, y, 1` -/

/-- **`x, y, 1` are linearly independent over `K`**: `x` is transcendental and `y` has degree
`q > 1` over `K(x)`. -/
theorem linearIndependent {q : ℕ} {x y : F} (h : IsHermitianCoordinates K q x y) (hq : 1 < q) :
    LinearIndependent K ![x, y, 1] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one,
    Nat.reduceAdd, tail_cons, head_cons, Algebra.smul_def, mul_one] at hc
  -- The coefficient of `y` vanishes: otherwise `y ∈ K(x)`, of degree `1` rather than `q`.
  have h1 : c 1 = 0 := by
    by_contra h1
    have h1' : algebraMap K F (c 1) ≠ 0 := (map_ne_zero _).mpr h1
    have hy : y ∈ K⟮x⟯ := by
      have : y = -(algebraMap K F (c 1))⁻¹ * (algebraMap K F (c 0) * x + algebraMap K F (c 2)) := by
        field_simp
        linear_combination hc
      rw [this]
      exact mul_mem (neg_mem (inv_mem (IntermediateField.algebraMap_mem _ _)))
        (add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.mem_adjoin_simple_self K x)) (IntermediateField.algebraMap_mem _ _))
    have hdeg : (minpoly K⟮x⟯ y).natDegree = q := by
      rw [← IntermediateField.adjoin.finrank h.isIntegral_adjoin_x, h.adjoin_adjoin_eq_top,
        IntermediateField.finrank_top', h.finrank_adjoin_x hq]
    have hdeg' := (minpoly.natDegree_eq_one_iff (A := K⟮x⟯) (x := y)).mpr ⟨⟨y, hy⟩, rfl⟩
    omega
  -- Then `c₀ x + c₂ = 0` forces `c₀ = c₂ = 0`, since `x` is transcendental.
  rw [h1, map_zero, zero_mul, add_zero] at hc
  have h0 : c 0 = 0 := by
    by_contra h0
    have h0' : algebraMap K F (c 0) ≠ 0 := (map_ne_zero _).mpr h0
    refine h.transcendental_x ?_
    have : x = algebraMap K F (-(c 0)⁻¹ * c 2) := by
      rw [map_mul, map_neg, map_inv₀]
      field_simp
      linear_combination hc
    rw [this]
    exact isAlgebraic_algebraMap _
  have h2 : c 2 = 0 := by
    simpa [h0] using hc
  intro i
  fin_cases i <;> assumption

/-! ### Projective transformations of the Hermitian curve -/

section Action

variable {p n : ℕ} [ExpChar K p] {x y : F} (h : IsHermitianCoordinates K (p ^ n) x y)
  (hq : 1 < p ^ n)
include h hq

omit [ExpChar K p] in
/-- The last coordinate of `g (x, y, 1)` is nonzero for every invertible `g`, since `x, y, 1` are
linearly independent. -/
private theorem mulVec_two_ne_zero (g : GL (Fin 3) K) :
    ((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 2 ≠ 0 :=
  (GeneralLinearGroup.linearIndependent_map_mulVec g (h.linearIndependent hq)).ne_zero 2

omit [ExpChar K p] in
/-- The first affine coordinate `(g v)₀ / (g v)₂` of the image of `v = (x, y, 1)` is
transcendental: a constant value `c` would give the relation `(g v)₀ = c (g v)₂`, and `K` is the
full constant field of `F`. -/
private theorem transcendental_mulVec_div (g : GL (Fin 3) K) :
    Transcendental K (((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 0 /
      ((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 2) := by
  have hli := GeneralLinearGroup.linearIndependent_map_mulVec g (h.linearIndependent hq)
  set w := (g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]
  have h2 : w 2 ≠ 0 := hli.ne_zero 2
  have := h.isIntegrallyClosedIn hq
  intro halg
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp halg.isIntegral
  rw [Fintype.linearIndependent_iff] at hli
  have hrel := hli ![1, 0, -c]
    (by simp [Fin.sum_univ_three, Algebra.smul_def, hc, div_mul_cancel₀ _ h2]) 0
  exact one_ne_zero hrel

/-- **A unitary matrix maps the curve to itself**: the affine coordinates of `g (x, y, 1)` are again
a solution of the Hermitian equation. -/
private theorem pow_add_self_mulVec_div {g : GL (Fin 3) K} (hg : g ∈ hermitianUnitaryGroup K p n) :
    (((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 1 /
        ((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 2) ^ p ^ n +
      ((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 1 /
        ((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 2 =
      (((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 0 /
        ((g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 2) ^ (p ^ n + 1) := by
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap K F).injective p
  have h2 := h.mulVec_two_ne_zero hq g
  have hform := hermitianForm_map_mulVec hg ![x, y, 1]
  set w := (g : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]
  simp only [cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
    tail_cons, head_cons, one_pow, mul_one, one_mul, ← h.equation, sub_sub, sub_self] at hform
  rw [div_pow, div_pow, div_add_div _ _ (pow_ne_zero _ h2) h2,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero _ h2) h2) (pow_ne_zero _ h2)]
  linear_combination (-w 2 ^ (p ^ n + 1)) * hform

/-- The `K`-endomorphism of `F` pulling functions back along the projective transformation `g`:
`x ↦ (g v)₀ / (g v)₂`, `y ↦ (g v)₁ / (g v)₂` for `v = (x, y, 1)`. -/
private noncomputable def projectiveAlgHom (g : hermitianUnitaryGroup K p n) : F →ₐ[K] F :=
  h.liftAlgHom hq (h.transcendental_mulVec_div hq g) (h.pow_add_self_mulVec_div hq g.property)

private theorem projectiveAlgHom_apply (g : hermitianUnitaryGroup K p n) (i : Fin 3) :
    h.projectiveAlgHom hq g (![x, y, 1] i) =
      (((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) i /
        (((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 2 := by
  fin_cases i
  · exact h.liftAlgHom_apply_x hq _ _
  · exact h.liftAlgHom_apply_y hq _ _
  · simp [div_self (h.mulVec_two_ne_zero hq g)]

omit h hq in
/-- A `K`-algebra endomorphism of `F` commutes with matrices over `K`. -/
private theorem algHom_mulVec (φ : F →ₐ[K] F) (M : Matrix (Fin 3) (Fin 3) K) (z : Fin 3 → F)
    (i : Fin 3) : φ ((M.map (algebraMap K F) *ᵥ z) i) = (M.map (algebraMap K F) *ᵥ (φ ∘ z)) i := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- Pulling back along `g` and then along `k` is pulling back along `g k`. -/
private theorem projectiveAlgHom_mul (g k : hermitianUnitaryGroup K p n) :
    (h.projectiveAlgHom hq k).comp (h.projectiveAlgHom hq g) = h.projectiveAlgHom hq (g * k) := by
  have hk : h.projectiveAlgHom hq k ∘ ![x, y, 1] =
      ((((k : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 2)⁻¹ •
        (((k : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) :=
    funext fun j ↦ by
      rw [Function.comp_apply, projectiveAlgHom_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have key (i : Fin 3) : h.projectiveAlgHom hq k (h.projectiveAlgHom hq g (![x, y, 1] i)) =
      h.projectiveAlgHom hq (g * k) (![x, y, 1] i) := by
    rw [projectiveAlgHom_apply, projectiveAlgHom_apply, map_div₀, algHom_mulVec, algHom_mulVec, hk,
      mulVec_smul, mulVec_mulVec, ← Matrix.map_mul, Subgroup.coe_mul, Units.val_mul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ (inv_ne_zero (h.mulVec_two_ne_zero hq k))]
  exact h.algHom_ext (key 0) (key 1)

private theorem projectiveAlgHom_one : h.projectiveAlgHom hq 1 = AlgHom.id K F :=
  h.algHom_ext (by simpa using h.projectiveAlgHom_apply hq 1 0)
    (by simpa using h.projectiveAlgHom_apply hq 1 1)

/-- **The action of the unitary group on the Hermitian function field**: `g` acts by the
`K`-automorphism whose inverse pulls functions back along the projective transformation `g`
(`TauCeti.IsHermitianCoordinates.unitaryAutHom_symm_apply_x`,
`TauCeti.IsHermitianCoordinates.unitaryAutHom_symm_apply_y`). -/
noncomputable def unitaryAutHom : hermitianUnitaryGroup K p n →* (F ≃ₐ[K] F) where
  toFun g := AlgEquiv.ofAlgHom (h.projectiveAlgHom hq g⁻¹) (h.projectiveAlgHom hq g)
    (by rw [projectiveAlgHom_mul, mul_inv_cancel, projectiveAlgHom_one])
    (by rw [projectiveAlgHom_mul, inv_mul_cancel, projectiveAlgHom_one])
  map_one' := AlgEquiv.ext fun z ↦ by
    simp [inv_one, projectiveAlgHom_one]
  map_mul' g k := AlgEquiv.ext fun z ↦ by
    simp [_root_.mul_inv_rev, ← projectiveAlgHom_mul]

/-- The inverse of the action of `g` pulls `x` back along `g`: it sends `x` to `(g v)₀ / (g v)₂`,
where `v = (x, y, 1)`. -/
@[simp]
theorem unitaryAutHom_symm_apply_x (g : hermitianUnitaryGroup K p n) :
    (h.unitaryAutHom hq g).symm x =
      (((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 0 /
        (((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 2 :=
  h.projectiveAlgHom_apply hq g 0

/-- The inverse of the action of `g` pulls `y` back along `g`: it sends `y` to `(g v)₁ / (g v)₂`,
where `v = (x, y, 1)`. -/
@[simp]
theorem unitaryAutHom_symm_apply_y (g : hermitianUnitaryGroup K p n) :
    (h.unitaryAutHom hq g).symm y =
      (((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 1 /
        (((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).map (algebraMap K F) *ᵥ ![x, y, 1]) 2 :=
  h.projectiveAlgHom_apply hq g 1

/-- **The kernel of the action**: the pullback along `g` is the identity exactly when `g` is a
scalar matrix. If it is, then `g v = d v` for `v = (x, y, 1)` and `d = (g v)₂`; multiplication by
`d` preserves the `K`-span of `x, y, 1`, so `d` is integral over `K`, hence a constant `c`, and
the linear independence of `x, y, 1` gives `g = c · 1`. -/
private theorem projectiveAlgHom_eq_id_iff (g : hermitianUnitaryGroup K p n) :
    h.projectiveAlgHom hq g = AlgHom.id K F ↔
      ∃ c : K, ((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = scalar (Fin 3) c := by
  have h2 := h.mulVec_two_ne_zero hq g
  set M := ((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)
  set w := M.map (algebraMap K F) *ᵥ ![x, y, 1] with hw
  have hrow (i : Fin 3) : w i = ∑ j, M i j • ![x, y, 1] j := by
    simp [hw, mulVec, dotProduct, Algebra.smul_def]
  constructor
  · intro hφ
    have hwv (i : Fin 3) : w i = w 2 * ![x, y, 1] i := by
      have := h.projectiveAlgHom_apply hq g i
      rw [hφ, AlgHom.id_apply] at this
      rw [this, mul_div_cancel₀ _ h2]
    -- `d = (g v)₂` is integral: multiplication by `d` preserves the span of `x, y, 1`.
    have hd : IsIntegral K (w 2) := by
      refine isIntegral_of_smul_mem_submodule (Submodule.span K (Set.range ![x, y, 1]))
        ((Submodule.ne_bot_iff _).mpr ⟨1, Submodule.subset_span ⟨2, rfl⟩, one_ne_zero⟩)
        (Submodule.fg_span (Set.finite_range _)) (w 2) fun m hm ↦ ?_
      induction hm using Submodule.span_induction with
      | mem m hm =>
        obtain ⟨i, rfl⟩ := hm
        rw [smul_eq_mul, ← hwv, hrow]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      | zero => simp
      | add m m' _ _ hm hm' => exact (smul_add (w 2) m m').symm ▸ add_mem hm hm'
      | smul a m _ hm => exact (smul_comm (w 2) a m).symm ▸ Submodule.smul_mem _ a hm
    have := h.isIntegrallyClosedIn hq
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hd
    refine ⟨c, ?_⟩
    -- Compare the coefficients of `x, y, 1` in `(g v)ᵢ = c vᵢ`, row by row.
    ext i j
    have hrel := Fintype.linearIndependent_iff.mp (h.linearIndependent hq)
      (fun j ↦ M i j - scalar (Fin 3) c i j) (by
        rw [Finset.sum_congr rfl fun j _ ↦ sub_smul (M i j) _ _, Finset.sum_sub_distrib, ← hrow,
          hwv i, ← hc]
        fin_cases i <;> simp [Fin.sum_univ_three, Algebra.smul_def]) j
    exact sub_eq_zero.mp hrel
  · rintro ⟨c, hc⟩
    have hwv (i : Fin 3) : w i = algebraMap K F c * ![x, y, 1] i := by
      rw [hrow, hc]
      fin_cases i <;> simp [Fin.sum_univ_three, Algebra.smul_def]
    have hc0 : algebraMap K F c ≠ 0 := by simpa [hwv 2] using h2
    have key (i : Fin 3) : h.projectiveAlgHom hq g (![x, y, 1] i) = ![x, y, 1] i := by
      rw [h.projectiveAlgHom_apply, ← hw, hwv i, hwv 2, mul_div_mul_left _ _ hc0]
      simp
    exact h.algHom_ext (key 0) (key 1)

/-- **The kernel of the action of the unitary group consists of the scalar matrices**. Thus the
image of `TauCeti.IsHermitianCoordinates.unitaryAutHom` is the quotient of the `K`-valued isometry
group by its scalar matrices; when `K` contains `𝔽_{q²}`, it is a copy of `PGU₃(q)`. -/
theorem unitaryAutHom_eq_one_iff (g : hermitianUnitaryGroup K p n) :
    h.unitaryAutHom hq g = 1 ↔
      ∃ c : K, ((g : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = scalar (Fin 3) c := by
  have hsymm (z : F) : (h.unitaryAutHom hq g).symm z = h.projectiveAlgHom hq g z := rfl
  rw [← h.projectiveAlgHom_eq_id_iff hq g]
  constructor
  · intro h1
    ext z
    rw [← hsymm, h1, AlgHom.id_apply]
    rfl
  · intro h1
    ext z
    have := hsymm (h.unitaryAutHom hq g z)
    rw [AlgEquiv.symm_apply_apply, h1, AlgHom.id_apply] at this
    exact this.symm

/-- **The translations are unitary transformations**: the inverse of the action of the unitary
matrix `!![1, 0, a; a ^ q, 1, b; 0, 0, 1]` is the translation `x ↦ x + a`,
`y ↦ y + a ^ q x + b`. -/
theorem unitaryAutHom_symm_unitaryTranslation {a b : K} (ha : a ^ (p ^ n) ^ 2 = a)
    (hb : b ^ p ^ n + b = a ^ (p ^ n + 1)) :
    (h.unitaryAutHom hq (unitaryTranslation ha hb)).symm = h.translation hq ha hb := by
  refine IntermediateField.algEquiv_ext_of_adjoin_eq_top h.adjoin_eq_top ?_
  rintro z (rfl | rfl)
  · rw [unitaryAutHom_symm_apply_x, translation_apply_x]
    simp [mulVec, dotProduct, Fin.sum_univ_three]
  · rw [unitaryAutHom_symm_apply_y, translation_apply_y]
    simp [mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- The translation group of the Hermitian function field lies in the image of the unitary
group. -/
theorem hermitianTranslations_le_range_unitaryAutHom :
    hermitianTranslations K p n x y ≤ (h.unitaryAutHom hq).range := by
  intro σ hσ
  obtain ⟨a, b, ha, hb, rfl⟩ := h.exists_translation_eq hq hσ
  exact ⟨(unitaryTranslation ha hb)⁻¹, by
    rw [map_inv]
    exact h.unitaryAutHom_symm_unitaryTranslation hq ha hb⟩

end Action

end IsHermitianCoordinates

end TauCeti
