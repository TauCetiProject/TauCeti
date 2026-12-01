/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Geometric.ParabolicLongest
public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Coxeter.Reye.ModTwo

/-!
# The longest elements of the E₈ and E₇ parabolic subgroups of T246

The T246 Coxeter group `W` (`TauCeti.reyeDiagram`) is the reflection group of the Reye lattice `R`
of a general nodal Enriques surface, with simple reflections `s₀, …, s₉` in roots `β₀, …, β₉`. Its
diagram is the chain `1 - 2 - ⋯ - 9` with the extra edge `0 - 4`. Three of its standard parabolic
subgroups are finite Weyl groups:

* the nodes `{0, 2, 3, …, 8}` span a diagram of type E₈;
* the nodes `{0, 1, …, 6}` and `{0, 2, 3, …, 7}` span diagrams of type E₇.

Cossec and Dolgachev describe the two congruence kernels of the action of `W` on `R / 2R` through
the longest elements `B`, `K` and `K'` of these three parabolic subgroups: the kernel `W(2)` is the
normal closure of `B` and `K`, and the elements acting trivially on the symplectic quotient of
`R / 2R` form the normal closure of `B`, `K` and `G = K' s₉`. This file constructs `B`, `K` and
`K'`, proves that they are the elements of maximal length of their parabolic subgroups, and computes
their actions on `R` and on `R / 2R`.

Each of E₇ and E₈ has Coxeter number `h` with only odd exponents, so the `h / 2`-th power of a
Coxeter element acts as `-1` on the span of the simple roots, as does the longest element. Hence

`B = (s₀ s₂ s₃ s₄ s₅ s₆ s₇ s₈)¹⁵`, `K = (s₀ s₁ s₂ s₃ s₄ s₅ s₆)⁹`, `K' = (s₀ s₂ s₃ s₄ s₅ s₆ s₇)⁹`

(`TauCeti.reyeLongestE8`, `TauCeti.reyeLongestE7`, `TauCeti.reyeLongestE7'`). On the integral
reflection representation, in the coordinates of the roots `βᵢ`, each of them negates the roots
of its node set; this is a finite computation, checked by the kernel. By the geometric sign
criterion every node of the set is then a right descent, so each element has maximal length in its
parabolic subgroup (`CoxeterSystem.forall_length_le_iff_forall_isRightDescent`), and it is the
only such element (`CoxeterSystem.eq_of_forall_length_le`).

On `R / 2R = F₂¹⁰` (`TauCeti.ReyeReduction`), `B` and `K` act trivially, so the normal closure of
`B` and `K` lies in the kernel of `TauCeti.reyeReductionAction`. The element `G = K' s₉` acts by the
shear `x ↦ x + x₈ u`, where `u = e₀ + e₅ + e₇ + e₉` lies in the radical of the polar form;
so `G` acts trivially on the quotient by that radical but not on `R / 2R`.

## Main definitions

* `TauCeti.reyeLongestE8`, `TauCeti.reyeLongestE7`, `TauCeti.reyeLongestE7'`: the longest
  elements `B`, `K`, `K'` of the parabolic subgroups on `{0, 2, …, 8}`, `{0, 1, …, 6}` and
  `{0, 2, …, 7}`.

## Main results

* `TauCeti.eq_reyeLongestE8_iff`, `TauCeti.eq_reyeLongestE7_iff`, `TauCeti.eq_reyeLongestE7'_iff`:
  each is the unique element of maximal length of its parabolic subgroup.
* `TauCeti.reflectionRepresentation_reyeLongestE8_single` and its E₇ analogues: each negates the
  roots of its node set.
* `TauCeti.reyeReductionAction_reyeLongestE8`, `TauCeti.reyeReductionAction_reyeLongestE7`:
  `B` and `K` act trivially on `R / 2R`, and
  `TauCeti.normalClosure_reyeLongest_le_ker_reyeReductionAction`: so does their normal closure.
* `TauCeti.reyeReductionAction_reyeLongestE7'_mul_simple_apply`: `G = K' s₉` acts on `R / 2R` by
  the shear `x ↦ x + x₈ u`, and `TauCeti.reyeReductionAction_reyeLongestE7'_mul_simple_ne_one`:
  it does not act trivially.

## References

* F. Cossec, I. Dolgachev, *On automorphisms of nodal Enriques surfaces*, Bull. Amer. Math. Soc.
  12 (1985), 247–249, §2 and Proposition 1.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Springer (2002), Chapter V, §6.2
  (powers of Coxeter elements) and Plates V and VI (types E₇ and E₈).
-/

public section

namespace TauCeti

open CoxeterSystem

/-! ### The three longest elements -/

/-- The longest element `B` of the standard parabolic subgroup of type E₈ on the nodes
`{0, 2, 3, …, 8}`, the fifteenth power of the Coxeter element `s₀ s₂ s₃ s₄ s₅ s₆ s₇ s₈`. It is
characterized by `TauCeti.eq_reyeLongestE8_iff`. -/
def reyeLongestE8 : reyeDiagram.Group :=
  reyeDiagram.toCoxeterSystem.wordProd [0, 2, 3, 4, 5, 6, 7, 8] ^ 15

/-- The longest element `K` of the standard parabolic subgroup of type E₇ on the nodes
`{0, 1, …, 6}`, the ninth power of the Coxeter element `s₀ s₁ s₂ s₃ s₄ s₅ s₆`. It is
characterized by `TauCeti.eq_reyeLongestE7_iff`. -/
def reyeLongestE7 : reyeDiagram.Group :=
  reyeDiagram.toCoxeterSystem.wordProd [0, 1, 2, 3, 4, 5, 6] ^ 9

/-- The longest element `K'` of the standard parabolic subgroup of type E₇ on the nodes
`{0, 2, 3, …, 7}`, the ninth power of the Coxeter element `s₀ s₂ s₃ s₄ s₅ s₆ s₇`. It is
characterized by `TauCeti.eq_reyeLongestE7'_iff`. -/
def reyeLongestE7' : reyeDiagram.Group :=
  reyeDiagram.toCoxeterSystem.wordProd [0, 2, 3, 4, 5, 6, 7] ^ 9

/-! ### Computing the integral action on words -/

/-- The integral Gram matrix of T246, written out so that the kernel can evaluate it: `2` on the
diagonal, `-1` on the edges `reyeEdges` and `0` elsewhere. -/
private def reyeGram (i j : Fin 10) : ℤ :=
  if i = j then 2 else if (i, j) ∈ reyeEdges ∨ (j, i) ∈ reyeEdges then -1 else 0

private theorem integralGramMatrix_reyeDiagram (i j : Fin 10) :
    reyeDiagram.integralGramMatrix i j = reyeGram i j := by
  rw [CoxeterMatrix.integralGramMatrix_apply, reyeDiagram_apply, reyeGram]
  split_ifs <;> rfl

/-- The `i`-th simple reflection of the integral reflection representation of T246, on the
coordinate functions: `y ↦ y - (∑ⱼ yⱼ Aᵢⱼ) eᵢ` for the integral Gram matrix `A`. -/
private def intReflection (i : Fin 10) (y : Fin 10 → ℤ) : Fin 10 → ℤ :=
  y - ((List.finRange 10).map fun j ↦ y j * reyeGram i j).sum • Pi.single i 1

private theorem coe_reflectionRepresentation_simple (i : Fin 10) (x : Fin 10 →₀ ℤ) :
    ⇑(reyeDiagram.toCoxeterSystem.reflectionRepresentation (algebraMap ℤ ℝ).injective_int
      algebraMap_integralGramMatrix_reyeDiagram (reyeDiagram.toCoxeterSystem.simple i) x) =
      intReflection i x := by
  rw [reflectionRepresentation_simple_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp), intReflection, ← Fin.sum_univ_def, Finsupp.coe_sub,
    Finsupp.coe_smul, Finsupp.single_eq_pi_single]
  simp only [smul_eq_mul, integralGramMatrix_reyeDiagram]

/-- On a power of a word, the integral action is the iterate of the composite of the reflections
`intReflection` along the word. -/
private theorem coe_reflectionRepresentation_wordProd_pow (ω : List (Fin 10)) (n : ℕ)
    (x : Fin 10 →₀ ℤ) :
    ⇑(reyeDiagram.toCoxeterSystem.reflectionRepresentation (algebraMap ℤ ℝ).injective_int
      algebraMap_integralGramMatrix_reyeDiagram (reyeDiagram.toCoxeterSystem.wordProd ω ^ n) x) =
      (fun y ↦ ω.foldr intReflection y)^[n] x := by
  have hω (x : Fin 10 →₀ ℤ) : ⇑(reyeDiagram.toCoxeterSystem.reflectionRepresentation
      (algebraMap ℤ ℝ).injective_int algebraMap_integralGramMatrix_reyeDiagram
      (reyeDiagram.toCoxeterSystem.wordProd ω) x) = ω.foldr intReflection x := by
    induction ω with
    | nil => simp
    | cons i ω ih =>
      rw [wordProd_cons, map_mul, mul_apply_eq_comp, coe_reflectionRepresentation_simple, ih,
        List.foldr_cons]
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, map_mul, mul_apply_eq_comp, ih, hω, Function.iterate_succ_apply]

/-- An element of `W` negating the root `βⱼ` has `j` as a right descent. -/
private theorem isRightDescent_of_reflectionRepresentation_single {w : reyeDiagram.Group}
    {j : Fin 10} (h : reyeDiagram.toCoxeterSystem.reflectionRepresentation
      (algebraMap ℤ ℝ).injective_int algebraMap_integralGramMatrix_reyeDiagram w
      (Finsupp.single j 1) = -Finsupp.single j 1) :
    reyeDiagram.toCoxeterSystem.IsRightDescent w j := by
  rw [← reyeDiagram.toCoxeterSystem.reflectionRepresentation_single_neg_iff
    (algebraMap ℤ ℝ).injective_int algebraMap_integralGramMatrix_reyeDiagram Int.cast_strictMono, h]
  exact neg_neg_iff_pos.2 (lt_of_le_of_ne (Finsupp.single_nonneg.2 zero_le_one)
    (Finsupp.single_ne_zero.2 one_ne_zero).symm)

/-- An element of the parabolic subgroup on `J` negating every root `βⱼ`, `j ∈ J`, is its unique
element of maximal length. -/
private theorem eq_iff_of_reflectionRepresentation_single {J : Set (Fin 10)}
    {w₀ : reyeDiagram.Group} (hw₀ : w₀ ∈ reyeDiagram.toCoxeterSystem.parabolic J)
    (h : ∀ j ∈ J, reyeDiagram.toCoxeterSystem.reflectionRepresentation
      (algebraMap ℤ ℝ).injective_int algebraMap_integralGramMatrix_reyeDiagram w₀
      (Finsupp.single j 1) = -Finsupp.single j 1) {w : reyeDiagram.Group} :
    w = w₀ ↔ w ∈ reyeDiagram.toCoxeterSystem.parabolic J ∧
      ∀ v ∈ reyeDiagram.toCoxeterSystem.parabolic J,
        reyeDiagram.toCoxeterSystem.length v ≤ reyeDiagram.toCoxeterSystem.length w := by
  have hmax (v) (hv : v ∈ reyeDiagram.toCoxeterSystem.parabolic J) :=
    length_le_of_forall_isRightDescent _
      (fun j hj ↦ isRightDescent_of_reflectionRepresentation_single (h j hj)) hv
  refine ⟨?_, fun ⟨hw, h'⟩ ↦ eq_of_forall_length_le _ hw₀ hmax hw h'⟩
  rintro rfl
  exact ⟨hw₀, hmax⟩

/-- On a basis vector, the action of `W` on `R / 2R` is the reduction of the integral action. -/
private theorem reyeReductionAction_apply_single (w : reyeDiagram.Group) (k : Fin 10) :
    (reyeReductionAction w : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) (Pi.single k 1) =
      fun l ↦ ((reyeDiagram.toCoxeterSystem.reflectionRepresentation
        (algebraMap ℤ ℝ).injective_int algebraMap_integralGramMatrix_reyeDiagram w
        (Finsupp.single k 1) l : ℤ) : ZMod 2) := by
  rw [← reyeReductionAction_apply_intCast, Finsupp.single_eq_pi_single]
  congr 1
  funext l
  rcases eq_or_ne l k with rfl | hl <;> simp [*]

/-- Two isometries of `reyeQuadratic` agreeing on the basis vectors are equal. -/
private theorem orthogonalGroup_ext_single
    {g g' : TauCeti.QuadraticMap.orthogonalGroup reyeQuadratic}
    (h : ∀ k, (g : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) (Pi.single k 1) =
      (g' : ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) (Pi.single k 1)) : g = g' :=
  Subtype.ext <| LinearEquiv.toLinearMap_injective <|
    (Pi.basisFun (ZMod 2) (Fin 10)).ext fun k ↦ by simpa using h k

/-! ### The longest element of type E₈ -/

/-- The kernel computation that `B` negates `βⱼ` for `j ∈ {0, 2, 3, …, 8}`. -/
private theorem reyeLongestE8_aux :
    ∀ j ∈ ([0, 2, 3, 4, 5, 6, 7, 8] : List (Fin 10)),
      (fun y ↦ [0, 2, 3, 4, 5, 6, 7, 8].foldr intReflection y)^[15] (Pi.single j 1) =
        -Pi.single j 1 := by
  decide +kernel

/-- The kernel computation that `B` fixes every basis vector of `R / 2R`. -/
private theorem reyeLongestE8_mod_two_aux :
    ∀ k : Fin 10, (fun l ↦ (((fun y ↦ [0, 2, 3, 4, 5, 6, 7, 8].foldr intReflection y)^[15]
      (Pi.single k 1) l : ℤ) : ZMod 2)) = Pi.single k 1 := by
  decide +kernel

/-- `B` lies in the standard parabolic subgroup on `{0, 2, 3, …, 8}`. -/
theorem reyeLongestE8_mem_parabolic :
    reyeLongestE8 ∈ reyeDiagram.toCoxeterSystem.parabolic {0, 2, 3, 4, 5, 6, 7, 8} :=
  pow_mem (wordProd_mem_parabolic _ (by simp)) _

/-- `B` acts as `-1` on the roots `βⱼ` of its node set `{0, 2, 3, …, 8}`. -/
theorem reflectionRepresentation_reyeLongestE8_single {j : Fin 10}
    (hj : j ∈ ({0, 2, 3, 4, 5, 6, 7, 8} : Set (Fin 10))) :
    reyeDiagram.toCoxeterSystem.reflectionRepresentation (algebraMap ℤ ℝ).injective_int
      algebraMap_integralGramMatrix_reyeDiagram reyeLongestE8 (Finsupp.single j 1) =
      -Finsupp.single j 1 := by
  refine DFunLike.coe_injective ?_
  rw [reyeLongestE8, coe_reflectionRepresentation_wordProd_pow, Finsupp.coe_neg,
    Finsupp.single_eq_pi_single]
  exact reyeLongestE8_aux j (by simpa using hj)

/-- **`B` is the unique element of maximal length** of the parabolic subgroup of type E₈ on
`{0, 2, 3, …, 8}`. -/
theorem eq_reyeLongestE8_iff {w : reyeDiagram.Group} :
    w = reyeLongestE8 ↔ w ∈ reyeDiagram.toCoxeterSystem.parabolic {0, 2, 3, 4, 5, 6, 7, 8} ∧
      ∀ v ∈ reyeDiagram.toCoxeterSystem.parabolic {0, 2, 3, 4, 5, 6, 7, 8},
        reyeDiagram.toCoxeterSystem.length v ≤ reyeDiagram.toCoxeterSystem.length w :=
  eq_iff_of_reflectionRepresentation_single reyeLongestE8_mem_parabolic fun _ ↦
    reflectionRepresentation_reyeLongestE8_single

/-- `B` has maximal length in the parabolic subgroup on `{0, 2, 3, …, 8}`. -/
theorem length_le_length_reyeLongestE8 {v : reyeDiagram.Group}
    (hv : v ∈ reyeDiagram.toCoxeterSystem.parabolic {0, 2, 3, 4, 5, 6, 7, 8}) :
    reyeDiagram.toCoxeterSystem.length v ≤ reyeDiagram.toCoxeterSystem.length reyeLongestE8 :=
  (eq_reyeLongestE8_iff.1 rfl).2 v hv

/-- **`B` acts trivially on `R / 2R`.** -/
@[simp]
theorem reyeReductionAction_reyeLongestE8 : reyeReductionAction reyeLongestE8 = 1 :=
  orthogonalGroup_ext_single fun k ↦ by
    rw [reyeReductionAction_apply_single, reyeLongestE8,
      coe_reflectionRepresentation_wordProd_pow, Finsupp.single_eq_pi_single]
    exact reyeLongestE8_mod_two_aux k

/-! ### The longest element of type E₇ on `{0, 1, …, 6}` -/

/-- The kernel computation that `K` negates `βⱼ` for `j ∈ {0, 1, …, 6}`. -/
private theorem reyeLongestE7_aux :
    ∀ j ∈ ([0, 1, 2, 3, 4, 5, 6] : List (Fin 10)),
      (fun y ↦ [0, 1, 2, 3, 4, 5, 6].foldr intReflection y)^[9] (Pi.single j 1) =
        -Pi.single j 1 := by
  decide +kernel

/-- The kernel computation that `K` fixes every basis vector of `R / 2R`. -/
private theorem reyeLongestE7_mod_two_aux :
    ∀ k : Fin 10, (fun l ↦ (((fun y ↦ [0, 1, 2, 3, 4, 5, 6].foldr intReflection y)^[9]
      (Pi.single k 1) l : ℤ) : ZMod 2)) = Pi.single k 1 := by
  decide +kernel

/-- `K` lies in the standard parabolic subgroup on `{0, 1, …, 6}`. -/
theorem reyeLongestE7_mem_parabolic :
    reyeLongestE7 ∈ reyeDiagram.toCoxeterSystem.parabolic {0, 1, 2, 3, 4, 5, 6} :=
  pow_mem (wordProd_mem_parabolic _ (by simp)) _

/-- `K` acts as `-1` on the roots `βⱼ` of its node set `{0, 1, …, 6}`. -/
theorem reflectionRepresentation_reyeLongestE7_single {j : Fin 10}
    (hj : j ∈ ({0, 1, 2, 3, 4, 5, 6} : Set (Fin 10))) :
    reyeDiagram.toCoxeterSystem.reflectionRepresentation (algebraMap ℤ ℝ).injective_int
      algebraMap_integralGramMatrix_reyeDiagram reyeLongestE7 (Finsupp.single j 1) =
      -Finsupp.single j 1 := by
  refine DFunLike.coe_injective ?_
  rw [reyeLongestE7, coe_reflectionRepresentation_wordProd_pow, Finsupp.coe_neg,
    Finsupp.single_eq_pi_single]
  exact reyeLongestE7_aux j (by simpa using hj)

/-- **`K` is the unique element of maximal length** of the parabolic subgroup of type E₇ on
`{0, 1, …, 6}`. -/
theorem eq_reyeLongestE7_iff {w : reyeDiagram.Group} :
    w = reyeLongestE7 ↔ w ∈ reyeDiagram.toCoxeterSystem.parabolic {0, 1, 2, 3, 4, 5, 6} ∧
      ∀ v ∈ reyeDiagram.toCoxeterSystem.parabolic {0, 1, 2, 3, 4, 5, 6},
        reyeDiagram.toCoxeterSystem.length v ≤ reyeDiagram.toCoxeterSystem.length w :=
  eq_iff_of_reflectionRepresentation_single reyeLongestE7_mem_parabolic fun _ ↦
    reflectionRepresentation_reyeLongestE7_single

/-- `K` has maximal length in the parabolic subgroup on `{0, 1, …, 6}`. -/
theorem length_le_length_reyeLongestE7 {v : reyeDiagram.Group}
    (hv : v ∈ reyeDiagram.toCoxeterSystem.parabolic {0, 1, 2, 3, 4, 5, 6}) :
    reyeDiagram.toCoxeterSystem.length v ≤ reyeDiagram.toCoxeterSystem.length reyeLongestE7 :=
  (eq_reyeLongestE7_iff.1 rfl).2 v hv

/-- **`K` acts trivially on `R / 2R`.** -/
@[simp]
theorem reyeReductionAction_reyeLongestE7 : reyeReductionAction reyeLongestE7 = 1 :=
  orthogonalGroup_ext_single fun k ↦ by
    rw [reyeReductionAction_apply_single, reyeLongestE7,
      coe_reflectionRepresentation_wordProd_pow, Finsupp.single_eq_pi_single]
    exact reyeLongestE7_mod_two_aux k

/-- **The normal closure of `B` and `K` acts trivially on `R / 2R`.** -/
theorem normalClosure_reyeLongest_le_ker_reyeReductionAction :
    Subgroup.normalClosure {reyeLongestE8, reyeLongestE7} ≤ reyeReductionAction.ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ (rfl | rfl)
  exacts [reyeReductionAction_reyeLongestE8, reyeReductionAction_reyeLongestE7]

/-! ### The longest element of type E₇ on `{0, 2, 3, …, 7}` -/

/-- The kernel computation that `K'` negates `βⱼ` for `j ∈ {0, 2, 3, …, 7}`. -/
private theorem reyeLongestE7'_aux :
    ∀ j ∈ ([0, 2, 3, 4, 5, 6, 7] : List (Fin 10)),
      (fun y ↦ [0, 2, 3, 4, 5, 6, 7].foldr intReflection y)^[9] (Pi.single j 1) =
        -Pi.single j 1 := by
  decide +kernel

/-- The kernel computation that `K' s₉` sends the basis vector `eₖ` of `R / 2R` to
`eₖ + (eₖ)₈ u`. -/
private theorem reyeLongestE7'_mul_simple_mod_two_aux :
    ∀ k : Fin 10, (fun l ↦ (((fun y ↦ [0, 2, 3, 4, 5, 6, 7].foldr intReflection y)^[9]
      (intReflection 9 (Pi.single k 1)) l : ℤ) : ZMod 2)) =
      Pi.single k 1 + (Pi.single k 1 : ReyeReduction) 8 • reyeRadicalU := by
  decide +kernel

/-- `K'` lies in the standard parabolic subgroup on `{0, 2, 3, …, 7}`. -/
theorem reyeLongestE7'_mem_parabolic :
    reyeLongestE7' ∈ reyeDiagram.toCoxeterSystem.parabolic {0, 2, 3, 4, 5, 6, 7} :=
  pow_mem (wordProd_mem_parabolic _ (by simp)) _

/-- `K'` acts as `-1` on the roots `βⱼ` of its node set `{0, 2, 3, …, 7}`. -/
theorem reflectionRepresentation_reyeLongestE7'_single {j : Fin 10}
    (hj : j ∈ ({0, 2, 3, 4, 5, 6, 7} : Set (Fin 10))) :
    reyeDiagram.toCoxeterSystem.reflectionRepresentation (algebraMap ℤ ℝ).injective_int
      algebraMap_integralGramMatrix_reyeDiagram reyeLongestE7' (Finsupp.single j 1) =
      -Finsupp.single j 1 := by
  refine DFunLike.coe_injective ?_
  rw [reyeLongestE7', coe_reflectionRepresentation_wordProd_pow, Finsupp.coe_neg,
    Finsupp.single_eq_pi_single]
  exact reyeLongestE7'_aux j (by simpa using hj)

/-- **`K'` is the unique element of maximal length** of the parabolic subgroup of type E₇ on
`{0, 2, 3, …, 7}`. -/
theorem eq_reyeLongestE7'_iff {w : reyeDiagram.Group} :
    w = reyeLongestE7' ↔ w ∈ reyeDiagram.toCoxeterSystem.parabolic {0, 2, 3, 4, 5, 6, 7} ∧
      ∀ v ∈ reyeDiagram.toCoxeterSystem.parabolic {0, 2, 3, 4, 5, 6, 7},
        reyeDiagram.toCoxeterSystem.length v ≤ reyeDiagram.toCoxeterSystem.length w :=
  eq_iff_of_reflectionRepresentation_single reyeLongestE7'_mem_parabolic fun _ ↦
    reflectionRepresentation_reyeLongestE7'_single

/-- `K'` has maximal length in the parabolic subgroup on `{0, 2, 3, …, 7}`. -/
theorem length_le_length_reyeLongestE7' {v : reyeDiagram.Group}
    (hv : v ∈ reyeDiagram.toCoxeterSystem.parabolic {0, 2, 3, 4, 5, 6, 7}) :
    reyeDiagram.toCoxeterSystem.length v ≤ reyeDiagram.toCoxeterSystem.length reyeLongestE7' :=
  (eq_reyeLongestE7'_iff.1 rfl).2 v hv

/-- **`G = K' s₉` acts on `R / 2R` by the shear `x ↦ x + x₈ u`**, where
`u = e₀ + e₅ + e₇ + e₉` lies in the radical of the polar form of `reyeQuadratic`. -/
theorem reyeReductionAction_reyeLongestE7'_mul_simple_apply (x : ReyeReduction) :
    (reyeReductionAction (reyeLongestE7' * reyeDiagram.simple 9) :
      ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) x = x + x 8 • reyeRadicalU := by
  have h (k : Fin 10) : (reyeReductionAction (reyeLongestE7' * reyeDiagram.simple 9) :
      ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) (Pi.single k 1) =
      Pi.single k 1 + (Pi.single k 1 : ReyeReduction) 8 • reyeRadicalU := by
    rw [reyeReductionAction_apply_single, ← CoxeterMatrix.toCoxeterSystem_simple, map_mul,
      mul_apply_eq_comp, reyeLongestE7', coe_reflectionRepresentation_wordProd_pow,
      coe_reflectionRepresentation_simple, Finsupp.single_eq_pi_single]
    exact reyeLongestE7'_mul_simple_mod_two_aux k
  have hG : ((reyeReductionAction (reyeLongestE7' * reyeDiagram.simple 9) :
      ReyeReduction ≃ₗ[ZMod 2] ReyeReduction) : ReyeReduction →ₗ[ZMod 2] ReyeReduction) =
      LinearMap.id + (LinearMap.proj 8).smulRight reyeRadicalU :=
    (Pi.basisFun (ZMod 2) (Fin 10)).ext fun k ↦ by simpa using h k
  simpa using LinearMap.congr_fun hG x

/-- `G = K' s₉` does not act trivially on `R / 2R`: it sends `e₈` to `e₈ + u`. -/
theorem reyeReductionAction_reyeLongestE7'_mul_simple_ne_one :
    reyeReductionAction (reyeLongestE7' * reyeDiagram.simple 9) ≠ 1 := by
  intro h
  have h8 := reyeReductionAction_reyeLongestE7'_mul_simple_apply (Pi.single 8 1)
  rw [h] at h8
  have := congr_fun h8 0
  simp [reyeRadicalU] at this

end TauCeti
