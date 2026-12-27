/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Determinant ratios for factored Gram operators

A Gram operator `f† ∘ f` can factor as a scalar times an ordered product of endomorphisms,
even when `f` does not factor through those endomorphisms. Its squared norm determinant is
then a scalar power times the product of the absolute determinants of the factors. When
comparing two such maps, a scale common to the corresponding individual determinants cancels.
The ordered product matters at the operator level; the determinants themselves commute.
For lift chains, a twist-dependent factor shared by all single-lift Gram operators can be
absorbed into the corresponding endomorphisms before taking ratios.

The squared norm determinant also admits a `𝕜`-valued form,
`LinearMap.normDet_sq_eq_pow_mul_det_of_inner_map_map_eq`: when the Gram operator is `c • S`,
the determinant `det (f† ∘ f)`, equal to `f.normDet ^ 2`, is `c ^ dim` times the `𝕜`-valued
determinant of `S`, keeping its phase rather than passing to its norm.

The comparison is the determinant step of
`New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq`, and the `𝕜`-valued form
is `New.normDet_sq_eq_pow_mul_det`, both in `New/Determinant/Chain/NormOfChain.lean` of
lsernau/grh-lean (`72fead1`).
-/

public section

namespace LinearMap

variable {𝕜 U V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [FiniteDimensional 𝕜 U]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- If the Gram operator is a scalar times an ordered product, the squared norm determinant
is the corresponding scalar power times the product of the absolute determinants. -/
theorem normDet_sq_eq_norm_pow_mul_prod_of_inner_map_map_eq
    (f : U →ₗ[𝕜] V) {c : 𝕜} {A : List (Module.End 𝕜 U)}
    (h : ∀ x y, inner 𝕜 (f x) (f y) = c * inner 𝕜 x (A.prod y)) :
    f.normDet ^ 2 = ‖c‖ ^ Module.finrank 𝕜 U * (A.map fun a ↦ ‖a.det‖).prod := by
  -- The range is finite dimensional even when the ambient codomain is not.
  have hgram : f.rangeRestrict.adjoint ∘ₗ f.rangeRestrict = c • A.prod := by
    ext y
    refine ext_inner_left 𝕜 fun x ↦ ?_
    simpa [f.rangeRestrict.adjoint_inner_right, inner_smul_right] using h x y
  have hdet := f.rangeRestrict.normDet_sq
  rw [hgram, LinearMap.det_smul, map_list_prod] at hdet
  simpa only [rangeRestrict, normDet_codRestrict, RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg f.normDet), norm_mul, norm_pow, List.norm_prod_map]
    using congrArg norm hdet

/-- If the Gram pairing of `f` is given by `c • B`, its squared norm determinant is the
norm of `B.det` times the dimension power of `‖c‖`. -/
theorem normDet_sq_eq_norm_pow_mul_norm_det_of_inner_map_map_eq
    (f : U →ₗ[𝕜] V) {c : 𝕜} {B : Module.End 𝕜 U}
    (h : ∀ x y, inner 𝕜 (f x) (f y) = c * inner 𝕜 x (B y)) :
    f.normDet ^ 2 = ‖c‖ ^ Module.finrank 𝕜 U * ‖B.det‖ := by
  simpa only [List.map_cons, List.map_nil, List.prod_singleton] using
    f.normDet_sq_eq_norm_pow_mul_prod_of_inner_map_map_eq (A := [B])
      (by simpa only [List.prod_singleton] using h)

/-- If the Gram pairing of `f` is given by `c • S`, its squared norm determinant, cast to `𝕜`,
is `c` raised to the dimension of `U` times the `𝕜`-valued determinant of `S`. This refines
`LinearMap.normDet_sq_eq_norm_pow_mul_norm_det_of_inner_map_map_eq`: it keeps the determinant of
`S` rather than its norm, so the phase of `S.det` is determined. -/
theorem normDet_sq_eq_pow_mul_det_of_inner_map_map_eq
    (f : U →ₗ[𝕜] V) {c : 𝕜} {S : Module.End 𝕜 U}
    (h : ∀ x y, inner 𝕜 (f x) (f y) = c * inner 𝕜 x (S y)) :
    (↑(f.normDet ^ 2) : 𝕜) = c ^ Module.finrank 𝕜 U * S.det := by
  have hgram : f.rangeRestrict.adjoint ∘ₗ f.rangeRestrict = c • S := by
    ext y
    refine ext_inner_left 𝕜 fun x ↦ ?_
    simpa [f.rangeRestrict.adjoint_inner_right, inner_smul_right] using h x y
  have hdet := f.rangeRestrict.normDet_sq
  rw [hgram, LinearMap.det_smul] at hdet
  simpa only [rangeRestrict, normDet_codRestrict] using hdet

/-- Compare the Gram determinants of two maps whose Gram operators factor along the same
list of indices. The numbers `Z j` and `Z' j` are the absolute factor determinants rescaled
by the same nonzero scale `a j`. These individual scales cancel from the quotient, leaving
the product of the individual determinant ratios times the ratio of the overall scalar
powers. In a lift chain, `Z j` and `Z' j` are the single-lift Gram determinants, which can be
computed on spaces other than the chain's source.
No injectivity is needed for this identity with totalized division. -/
theorem normDet_sq_div_eq_pow_mul_prod
    (f : U →ₗ[𝕜] V) (g : U →ₗ[𝕜] W) {ι : Type*} (steps : List ι)
    {A B : ι → Module.End 𝕜 U} {c c' : 𝕜} {a Z Z' : ι → ℝ}
    (hf : ∀ x y, inner 𝕜 (f x) (f y) = c * inner 𝕜 x ((steps.map A).prod y))
    (hg : ∀ x y, inner 𝕜 (g x) (g y) = c' * inner 𝕜 x ((steps.map B).prod y))
    (ha : ∀ j ∈ steps, a j ≠ 0)
    (hZ : ∀ j ∈ steps, Z j = a j * ‖(A j).det‖)
    (hZ' : ∀ j ∈ steps, Z' j = a j * ‖(B j).det‖) :
    f.normDet ^ 2 / g.normDet ^ 2 =
      ‖c / c'‖ ^ Module.finrank 𝕜 U * (steps.map fun j ↦ Z j / Z' j).prod := by
  have hdiv : (steps.map fun j ↦ ‖(A j).det‖ / ‖(B j).det‖).prod =
      (steps.map fun j ↦ ‖(A j).det‖).prod / (steps.map fun j ↦ ‖(B j).det‖).prod := by
    simpa using Multiset.prod_map_div (m := (steps : Multiset ι))
      (f := fun j ↦ ‖(A j).det‖) (g := fun j ↦ ‖(B j).det‖)
  have hprod : (steps.map fun j ↦ ‖(A j).det‖ / ‖(B j).det‖).prod =
      (steps.map fun j ↦ Z j / Z' j).prod := by
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [hZ j hj, hZ' j hj, mul_div_mul_left _ _ (ha j hj)]
  rw [f.normDet_sq_eq_norm_pow_mul_prod_of_inner_map_map_eq hf,
    g.normDet_sq_eq_norm_pow_mul_prod_of_inner_map_map_eq hg, ← div_mul_div_comm,
    ← div_pow, ← norm_div]
  simp only [List.map_map, Function.comp_def, ← hdiv, hprod]

section SingleLifts

open Module

variable {m : ℕ} {S X : Fin m → Type*}
  [∀ j, NormedAddCommGroup (S j)] [∀ j, InnerProductSpace 𝕜 (S j)]
  [∀ j, FiniteDimensional 𝕜 (S j)]
  [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace 𝕜 (X j)]
  (f : U →ₗ[𝕜] V) (g : ∀ j, S j →ₗ[𝕜] X j)
  {A : Fin m → Module.End 𝕜 U} {B : ∀ j, Module.End 𝕜 (S j)}
  {a : Fin m → 𝕜} {c q : 𝕜}
  (hdim : ∀ j, finrank 𝕜 (S j) = finrank 𝕜 U)
  (hdet : ∀ j, ‖(B j).det‖ = ‖(A j).det‖)
  (hf : ∀ x y, inner 𝕜 (f x) (f y) =
    (c * q ^ m) * inner 𝕜 x (((List.finRange m).map A).prod y))
  (hg : ∀ j x y, inner 𝕜 (g j x) (g j y) = (a j * q) * inner 𝕜 x (B j y))

include hdim hdet hf hg

/-- Compare the squared norm determinant of a chain with those of its single lifts. Assume
that the chain Gram operator is `c * q ^ m` times the ordered product and each single-lift
Gram operator is `a j * q` times its corresponding factor on a source of the same dimension.
The paired factors have determinants of equal norm. The common `q` powers cancel in the
cross-multiplied identity, which holds even when some maps or scalars vanish. -/
theorem normDet_sq_mul_prod_norm_pow_eq_of_inner_map_map_eq :
    f.normDet ^ 2 * (∏ j, ‖a j‖ ^ finrank 𝕜 U) =
      ‖c‖ ^ finrank 𝕜 U * ∏ j, (g j).normDet ^ 2 := by
  have hsingle (j : Fin m) : (g j).normDet ^ 2 =
      ‖a j‖ ^ finrank 𝕜 U * (‖q‖ ^ finrank 𝕜 U * ‖(A j).det‖) := by
    rw [(g j).normDet_sq_eq_norm_pow_mul_norm_det_of_inner_map_map_eq (hg j), hdim j, hdet j,
      norm_mul, mul_pow, mul_assoc]
  have hprod : (∏ j, (g j).normDet ^ 2) =
      (∏ j, ‖a j‖ ^ finrank 𝕜 U) *
        ((‖q‖ ^ finrank 𝕜 U) ^ m * ∏ j, ‖(A j).det‖) := by
    simp only [hsingle, Finset.prod_mul_distrib, Fin.prod_const]
  rw [hprod, f.normDet_sq_eq_norm_pow_mul_prod_of_inner_map_map_eq hf]
  simp only [norm_mul, norm_pow, mul_pow, List.map_map, Function.comp_def, ← Fin.prod_univ_def,
    pow_right_comm ‖q‖ m (finrank 𝕜 U)]
  ring

omit [FiniteDimensional 𝕜 U] in
/-- Under the factored Gram identities, an injective chain with nonzero lift scales has
strictly positive single-lift Gram determinants. No nonvanishing hypothesis on `q` is needed. -/
theorem normDet_apply_sq_pos_of_injective_of_inner_map_map_eq
    (ha : ∀ j, a j ≠ 0) (hinj : Function.Injective f) (j : Fin m) : 0 < (g j).normDet ^ 2 := by
  by_cases hU : finrank 𝕜 U = 0
  · have : Subsingleton (S j) := finrank_zero_iff.mp ((hdim j).trans hU)
    simpa only [(g j).normDet_of_subsingleton, one_pow] using (zero_lt_one : (0 : ℝ) < 1)
  have : FiniteDimensional 𝕜 U := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hU)
  have hchain : f.normDet ≠ 0 := fun h ↦
    normDet_eq_zero_iff_ker_ne_bot.mp h (ker_eq_bot.mpr hinj)
  have hscale : (∏ k, ‖a k‖ ^ finrank 𝕜 U) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (ha k))
  have hprod := mul_ne_zero (pow_ne_zero 2 hchain) hscale
  rw [f.normDet_sq_mul_prod_norm_pow_eq_of_inner_map_map_eq g hdim hdet hf hg] at hprod
  exact lt_of_le_of_ne (sq_nonneg _) (Finset.prod_ne_zero_iff.mp
    (right_ne_zero_of_mul hprod) j (Finset.mem_univ j)).symm

end SingleLifts

end LinearMap

namespace TauCeti

variable {𝕜 U : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [FiniteDimensional 𝕜 U]

open Module in
/-- Compare two members of a family of chains whose Gram operators are `c i * q i ^ m` times
ordered products. Suppose the corresponding single-lift Gram operators have scalar `a j * q i`
and the paired factors have determinants of equal norm on sources of equal dimension. The
common twist factor `q i` is absorbed into the factors, and the nonzero scales `a j` cancel.
There is no injectivity hypothesis: the quotient uses totalized division. -/
theorem normDet_sq_div_eq_pow_mul_prod_of_inner_map_map_eq
    {I : Type*} {m : ℕ} {S : Fin m → Type*} {Y : I → Type*} {X : I → Fin m → Type*}
    [∀ j, NormedAddCommGroup (S j)] [∀ j, InnerProductSpace 𝕜 (S j)]
    [∀ j, FiniteDimensional 𝕜 (S j)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace 𝕜 (Y i)]
    [∀ i j, NormedAddCommGroup (X i j)] [∀ i j, InnerProductSpace 𝕜 (X i j)]
    (f : ∀ i, U →ₗ[𝕜] Y i) (g : ∀ i j, S j →ₗ[𝕜] X i j)
    {A : I → Fin m → Module.End 𝕜 U} {B : I → ∀ j, Module.End 𝕜 (S j)}
    {a : Fin m → 𝕜} {c q : I → 𝕜}
    (hdim : ∀ j, finrank 𝕜 (S j) = finrank 𝕜 U)
    (hdet : ∀ i j, ‖(B i j).det‖ = ‖(A i j).det‖)
    (hf : ∀ i x y, inner 𝕜 (f i x) (f i y) =
      (c i * q i ^ m) * inner 𝕜 x (((List.finRange m).map (A i)).prod y))
    (hg : ∀ i j x y, inner 𝕜 (g i j x) (g i j y) = (a j * q i) * inner 𝕜 x (B i j y))
    (ha : ∀ j, a j ≠ 0) (i i₀ : I) :
    (f i).normDet ^ 2 / (f i₀).normDet ^ 2 =
      ‖c i / c i₀‖ ^ finrank 𝕜 U * ∏ j, ((g i j).normDet ^ 2 / (g i₀ j).normDet ^ 2) := by
  have hchain (t : I) (x y : U) : inner 𝕜 (f t x) (f t y) =
      c t * inner 𝕜 x (((List.finRange m).map (fun j ↦ q t • A t j)).prod y) := by
    have hprod := List.smul_prod ((List.finRange m).map (A t)) (q t)
    simp only [List.length_map, List.length_finRange, List.map_map, Function.comp_def] at hprod
    rw [← hprod, LinearMap.smul_apply, inner_smul_right, ← mul_assoc, hf t x y]
  have hlift (t : I) (j : Fin m) : (g t j).normDet ^ 2 =
      ‖a j‖ ^ finrank 𝕜 U * ‖(q t • A t j).det‖ := by
    rw [(g t j).normDet_sq_eq_norm_pow_mul_norm_det_of_inner_map_map_eq (hg t j),
      LinearMap.det_smul, hdim j, hdet t j]
    simp only [norm_mul, norm_pow, mul_pow, mul_assoc]
  rw [Fin.prod_univ_def]
  exact (f i).normDet_sq_div_eq_pow_mul_prod (f i₀) (List.finRange m)
    (hchain i) (hchain i₀) (fun j _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (ha j)))
    (fun j _ ↦ hlift i j) (fun j _ ↦ hlift i₀ j)

end TauCeti
