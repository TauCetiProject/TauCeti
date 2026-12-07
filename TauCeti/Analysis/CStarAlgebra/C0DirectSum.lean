/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.BoundedProduct
public import TauCeti.Analysis.Normed.Lp.C0Ideal
public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Algebra.Star.Basic

/-!
# The `c₀` direct sum of C⋆-algebras

For a family of C⋆-algebras `A i`, the `c₀` direct sum `lp.c0Sum A` is the closed star
subalgebra of the bounded product `lp A ∞` of the families whose coordinate norms tend to `0`
along the cofinite filter: the closed `c₀` ideal `lp.c0Ideal A` as a star subalgebra
(`TwoSidedIdeal.toNonUnitalStarSubalgebra`), so it is a C⋆-algebra and an ideal of the bounded
product. For a finite index type it is the whole bounded
product, which is then the finite direct sum.

## Main declarations

* `lp.c0Sum`: the `c₀` direct sum as a closed star subalgebra of `lp A ∞`.
* `lp.c0SumSingle`: the isometric inclusion of the factor `A i`, with `lp.norm_c0SumSingle`;
  distinct factors are orthogonal (`lp.c0SumSingle_mul_c0SumSingle_of_ne`).
* `lp.hasSum_c0SumSingle`: every element of the `c₀` direct sum is the sum of its coordinates,
  so the finitely supported families are dense.
* `lp.c0Sum_ext_of_continuous` and `lp.c0Sum_nonUnitalStarAlgHom_ext`: continuous additive maps,
  in particular star homomorphisms, out of the `c₀` direct sum agree once they agree on every
  factor.
* `lp.liftToC0Sum`: a family of star homomorphisms `B → A i` from a star algebra `B`, vanishing at
  infinity pointwise, gives a star homomorphism `B → lp.c0Sum A`; `lp.eq_liftToC0Sum_iff`
  characterizes it by its coordinates.
* `lp.c0SumEval`: the coordinate projections of the `c₀` direct sum, as star homomorphisms;
  elements are determined by their coordinates (`lp.c0Sum_ext`).
* `lp.c0SumTrunc`: the truncation to a finite set of coordinates, the sum of those coordinates
  placed in their factors (`lp.c0SumTrunc_apply`); the truncations converge pointwise to the
  identity (`lp.tendsto_c0SumTrunc`).
* `lp.c0Sum_eq_top`: for finitely many factors the `c₀` direct sum is the bounded product.

## References

* B. Blackadar, *Operator Algebras*, II.8.1.2.
-/

public section

open Filter Topology
open scoped ENNReal CStarAlgebra

noncomputable section

namespace lp

variable {ι : Type*} (A : ι → Type*) [∀ i, NonUnitalCStarAlgebra (A i)]

/-- The `c₀` direct sum of a family of C⋆-algebras: the families in the bounded product
`lp A ∞` whose coordinate norms tend to `0` along the cofinite filter, as a star subalgebra. It is
the closed ideal `lp.c0Ideal A` viewed as a star subalgebra. -/
def c0Sum : NonUnitalStarSubalgebra ℂ (lp A ∞) :=
  (c0Ideal A).toNonUnitalStarSubalgebra

/-- The carrier of the `c₀` direct sum is the `c₀` ideal of the bounded product. -/
@[simp]
theorem coe_c0Sum : (c0Sum A : Set (lp A ∞)) = c0Ideal A :=
  (c0Ideal A).coe_toNonUnitalStarSubalgebra

/-- The `c₀` direct sum is closed in the bounded product, hence a C⋆-algebra. -/
instance isClosed_c0Sum : IsClosed (c0Sum A : Set (lp A ∞)) :=
  (c0Ideal A).isClosed_toNonUnitalStarSubalgebra

variable {A}

/-- A bounded family lies in the `c₀` direct sum when its coordinate norms tend to `0`. -/
@[simp]
theorem mem_c0Sum {a : lp A ∞} : a ∈ c0Sum A ↔ Tendsto (fun i ↦ ‖a i‖) cofinite (𝓝 0) :=
  (c0Ideal A).mem_toNonUnitalStarSubalgebra.trans mem_c0Ideal

variable (A) in
/-- For finitely many factors, the `c₀` direct sum is the whole bounded product. -/
@[simp]
theorem c0Sum_eq_top [Finite ι] : c0Sum A = ⊤ :=
  eq_top_iff.2 fun a _ ↦ mem_c0Sum.2 <| by simp [cofinite_eq_bot]

/-- The `c₀` direct sum absorbs multiplication on the left by the bounded product. -/
theorem mul_mem_c0Sum_left (a : lp A ∞) {b : lp A ∞} (hb : b ∈ c0Sum A) : a * b ∈ c0Sum A :=
  (c0Ideal A).mul_mem_toNonUnitalStarSubalgebra a b hb

/-- The `c₀` direct sum absorbs multiplication on the right by the bounded product. -/
theorem mul_mem_c0Sum_right {a : lp A ∞} (ha : a ∈ c0Sum A) (b : lp A ∞) : a * b ∈ c0Sum A :=
  StarMemClass.mul_mem_right_of_mul_mem_left mul_mem_c0Sum_left b ha

section Lift

variable {B : Type*} [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]

/-- A family of star homomorphisms `φ i : B → A i` with `‖φ i b‖ → 0` along the cofinite filter
for every `b` gives a star homomorphism into the `c₀` direct sum: `lp.piNonUnitalStarAlgHom φ`
with its range restricted to `lp.c0Sum A`. The family is bounded at each `b` because it tends to
`0`, so `B` needs no norm. -/
def liftToC0Sum (φ : ∀ i, B →⋆ₙₐ[ℂ] A i)
    (hφ : ∀ b, Tendsto (fun i ↦ ‖φ i b‖) cofinite (𝓝 0)) : B →⋆ₙₐ[ℂ] c0Sum A :=
  (piNonUnitalStarAlgHom φ fun b ↦ memℓp_infty (hφ b).bddAbove_range_of_cofinite).codRestrict
    (c0Sum A) fun b ↦ mem_c0Sum.2 (by simpa using hφ b)

/-- The `i`-th coordinate of `lp.liftToC0Sum φ hφ b` is `φ i b`. -/
@[simp]
theorem liftToC0Sum_apply_apply (φ : ∀ i, B →⋆ₙₐ[ℂ] A i)
    (hφ : ∀ b, Tendsto (fun i ↦ ‖φ i b‖) cofinite (𝓝 0)) (b : B) (i : ι) :
    (liftToC0Sum φ hφ b : lp A ∞) i = φ i b := by
  simp [liftToC0Sum]

/-- A star homomorphism into the `c₀` direct sum is `lp.liftToC0Sum φ hφ` exactly when its
coordinates are the members of the family `φ`. -/
theorem eq_liftToC0Sum_iff {φ : ∀ i, B →⋆ₙₐ[ℂ] A i}
    {hφ : ∀ b, Tendsto (fun i ↦ ‖φ i b‖) cofinite (𝓝 0)} {ψ : B →⋆ₙₐ[ℂ] c0Sum A} :
    ψ = liftToC0Sum φ hφ ↔ ∀ i b, (ψ b : lp A ∞) i = φ i b := by
  refine ⟨by rintro rfl; simp, fun h ↦ ?_⟩
  exact NonUnitalStarAlgHom.ext fun b ↦ Subtype.ext <| lp.ext <| funext fun i ↦ by simp [h]

/-- Precomposing `lp.liftToC0Sum` with a star homomorphism `g` lifts the precomposed family. -/
theorem liftToC0Sum_comp {C : Type*} [NonUnitalNonAssocSemiring C] [Module ℂ C]
    [Star C] (φ : ∀ i, B →⋆ₙₐ[ℂ] A i) (hφ : ∀ b, Tendsto (fun i ↦ ‖φ i b‖) cofinite (𝓝 0))
    (g : C →⋆ₙₐ[ℂ] B) :
    (liftToC0Sum φ hφ).comp g = liftToC0Sum (fun i ↦ (φ i).comp g) fun c ↦ hφ (g c) :=
  eq_liftToC0Sum_iff.2 fun i c ↦ by simp

end Lift

section LiftCStar

variable {B : Type*} [NonUnitalCStarAlgebra B]

/-- Over a C⋆-algebra, `lp.liftToC0Sum` is `lp.liftNonUnitalStarAlgHom` with its range in the
`c₀` direct sum. -/
theorem coe_liftToC0Sum_apply (φ : ∀ i, B →⋆ₙₐ[ℂ] A i)
    (hφ : ∀ b, Tendsto (fun i ↦ ‖φ i b‖) cofinite (𝓝 0)) (b : B) :
    (liftToC0Sum φ hφ b : lp A ∞) = liftNonUnitalStarAlgHom φ b :=
  lp.ext <| funext fun i ↦ by simp

/-- Over a C⋆-algebra, composing `lp.liftToC0Sum` with the inclusion of the `c₀` direct sum gives
`lp.liftNonUnitalStarAlgHom`. -/
@[simp]
theorem subtype_comp_liftToC0Sum (φ : ∀ i, B →⋆ₙₐ[ℂ] A i)
    (hφ : ∀ b, Tendsto (fun i ↦ ‖φ i b‖) cofinite (𝓝 0)) :
    (NonUnitalStarSubalgebraClass.subtype (c0Sum A)).comp (liftToC0Sum φ hφ) =
      liftNonUnitalStarAlgHom φ := by
  rw [liftToC0Sum, NonUnitalStarAlgHom.subtype_comp_codRestrict]
  ext
  simp

end LiftCStar

section Single

variable [DecidableEq ι]

/-- A family supported at a single index lies in the `c₀` direct sum. -/
theorem single_mem_c0Sum (i : ι) (a : A i) : lp.single ∞ i a ∈ c0Sum A := by
  refine mem_c0Sum.2 <| tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_cofinite_ne i] with j hj
  simp [Pi.single_eq_of_ne hj]

variable (A) in
/-- The inclusion of the factor `A i` into the `c₀` direct sum, as a star homomorphism. -/
def c0SumSingle (i : ι) : A i →⋆ₙₐ[ℂ] c0Sum A where
  toFun a := ⟨lp.single ∞ i a, single_mem_c0Sum i a⟩
  map_smul' c a := Subtype.ext <| lp.single_smul ∞ i c a
  map_zero' := Subtype.ext <| lp.single_zero ∞ i
  map_add' a b := Subtype.ext <| lp.single_add ∞ i a b
  map_mul' a b := Subtype.ext <| single_mul i a b
  map_star' a := Subtype.ext <| single_star ∞ i a

/-- The inclusion of `A i` sends `a` to the family `lp.single ∞ i a`. -/
@[simp]
theorem coe_c0SumSingle_apply (i : ι) (a : A i) :
    (c0SumSingle A i a : lp A ∞) = lp.single ∞ i a :=
  (rfl)

/-- The inclusion of a factor into the `c₀` direct sum is isometric. -/
theorem norm_c0SumSingle (i : ι) (a : A i) : ‖c0SumSingle A i a‖ = ‖a‖ := by
  rw [AddSubgroupClass.coe_norm, coe_c0SumSingle_apply, lp.norm_single ENNReal.zero_lt_top]

variable (A) in
/-- The inclusion of a factor into the `c₀` direct sum is an isometry. -/
theorem isometry_c0SumSingle (i : ι) : Isometry (c0SumSingle A i) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_c0SumSingle i)

variable (A) in
/-- The inclusion of a factor into the `c₀` direct sum is injective. -/
theorem c0SumSingle_injective (i : ι) : Function.Injective (c0SumSingle A i) :=
  (isometry_c0SumSingle A i).injective

/-- Distinct factors of the `c₀` direct sum are orthogonal. -/
@[simp]
theorem c0SumSingle_mul_c0SumSingle_of_ne {i j : ι} (hij : i ≠ j) (a : A i) (b : A j) :
    c0SumSingle A i a * c0SumSingle A j b = 0 := by
  refine Subtype.ext <| lp.ext <| funext fun k ↦ ?_
  obtain rfl | hk := eq_or_ne k i
  · simp [Pi.single_eq_of_ne hij]
  · simp [Pi.single_eq_of_ne hk]

/-- An element of the `c₀` direct sum is the sum of its coordinates, placed in their factors.
In particular the finitely supported families are dense. -/
theorem hasSum_c0SumSingle (a : c0Sum A) :
    HasSum (fun i ↦ c0SumSingle A i ((a : lp A ∞) i)) a :=
  (Topology.IsInducing.subtypeVal.hasSum_iff (g := AddSubmonoidClass.subtype (c0Sum A)) _ a).1 <|
    by simpa [Function.comp_def] using hasSum_single_of_tendsto_cofinite (mem_c0Sum.1 a.property)

/-- Continuous additive maps out of the `c₀` direct sum into a Hausdorff space agree when they
agree on every factor, since the finitely supported families are dense. -/
theorem c0Sum_ext_of_continuous {F B : Type*} [AddCommMonoid B] [TopologicalSpace B] [T2Space B]
    [FunLike F (c0Sum A) B] [AddMonoidHomClass F (c0Sum A) B] {φ ψ : F} (hφ : Continuous φ)
    (hψ : Continuous ψ) (h : ∀ i a, φ (c0SumSingle A i a) = ψ (c0SumSingle A i a)) : φ = ψ := by
  refine DFunLike.ext _ _ fun a ↦ ?_
  have hψa := (hasSum_c0SumSingle a).map ψ hψ
  simp only [Function.comp_def, ← h] at hψa
  exact ((hasSum_c0SumSingle a).map φ hφ).unique hψa

/-- Star homomorphisms out of the `c₀` direct sum into a C⋆-algebra agree when they agree on every
factor. -/
@[ext]
theorem c0Sum_nonUnitalStarAlgHom_ext {B : Type*} [NonUnitalCStarAlgebra B]
    {φ ψ : c0Sum A →⋆ₙₐ[ℂ] B}
    (h : ∀ i, φ.comp (c0SumSingle A i) = ψ.comp (c0SumSingle A i)) : φ = ψ :=
  c0Sum_ext_of_continuous (map_continuous φ) (map_continuous ψ) fun i a ↦ congr($(h i) a)

end Single

section Eval

variable (A) in
/-- The coordinate projection of the `c₀` direct sum onto its factor `A i`. -/
def c0SumEval (i : ι) : c0Sum A →⋆ₙₐ[ℂ] A i :=
  (evalNonUnitalStarAlgHom A i).comp (NonUnitalStarSubalgebraClass.subtype (c0Sum A))

@[simp] theorem c0SumEval_apply (i : ι) (a : c0Sum A) : c0SumEval A i a = (a : lp A ∞) i := by
  simp [c0SumEval]

/-- Elements of the `c₀` direct sum agree when all their coordinates agree. -/
theorem c0Sum_ext {a b : c0Sum A} (h : ∀ i, c0SumEval A i a = c0SumEval A i b) : a = b :=
  Subtype.ext <| lp.ext <| funext fun i ↦ by simpa using h i

/-- The `i`-th coordinate projection of `lp.liftToC0Sum φ hφ b` is `φ i b`. -/
theorem c0SumEval_liftToC0Sum {B : Type*} [NonUnitalNonAssocSemiring B] [Module ℂ B] [Star B]
    (φ : ∀ i, B →⋆ₙₐ[ℂ] A i) (hφ : ∀ b, Tendsto (fun i ↦ ‖φ i b‖) cofinite (𝓝 0)) (i : ι)
    (b : B) : c0SumEval A i (liftToC0Sum φ hφ b) = φ i b := by
  simp

/-- The `i`-th coordinate projection after `lp.liftToC0Sum φ hφ` is `φ i`. -/
@[simp] theorem c0SumEval_comp_liftToC0Sum {B : Type*} [NonUnitalNonAssocSemiring B] [Module ℂ B]
    [Star B] (φ : ∀ i, B →⋆ₙₐ[ℂ] A i) (hφ : ∀ b, Tendsto (fun i ↦ ‖φ i b‖) cofinite (𝓝 0))
    (i : ι) : (c0SumEval A i).comp (liftToC0Sum φ hφ) = φ i := by
  ext; simp

variable [DecidableEq ι]

theorem c0SumEval_c0SumSingle (i : ι) (a : A i) :
    c0SumEval A i (c0SumSingle A i a) = a := by
  simp

theorem c0SumEval_c0SumSingle_of_ne {i j : ι} (h : i ≠ j) (a : A i) :
    c0SumEval A j (c0SumSingle A i a) = 0 := by
  simp [Pi.single_eq_of_ne h.symm]

/-- The coordinate projection onto `A i` is a left inverse of the inclusion of `A i`. -/
@[simp] theorem c0SumEval_comp_c0SumSingle (i : ι) :
    (c0SumEval A i).comp (c0SumSingle A i) = .id ℂ (A i) := by
  ext; simp

/-- The coordinate projection onto `A j` vanishes on the factor `A i` for `i ≠ j`. -/
@[simp] theorem c0SumEval_comp_c0SumSingle_of_ne {i j : ι} (h : i ≠ j) :
    (c0SumEval A j).comp (c0SumSingle A i) = 0 := by
  ext; simp [c0SumEval_c0SumSingle_of_ne h]

end Eval

section Trunc

variable [DecidableEq ι]

variable (A) in
/-- The truncation `a ↦ (i ↦ if i ∈ s then aᵢ else 0)` of the `c₀` direct sum to the coordinates
in a finite set `s`. -/
def c0SumTrunc (s : Finset ι) : c0Sum A →⋆ₙₐ[ℂ] c0Sum A :=
  liftToC0Sum (fun i ↦ if i ∈ s then c0SumEval A i else 0) fun b ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [s.finite_toSet.eventually_cofinite_notMem] with i hi
    simp [Finset.mem_coe.not.1 hi]

@[simp] theorem c0SumTrunc_apply_apply (s : Finset ι) (a : c0Sum A) (i : ι) :
    (c0SumTrunc A s a : lp A ∞) i = if i ∈ s then (a : lp A ∞) i else 0 := by
  by_cases hi : i ∈ s <;> simp [c0SumTrunc, hi]

@[simp] theorem c0SumTrunc_empty : c0SumTrunc A (∅ : Finset ι) = 0 :=
  NonUnitalStarAlgHom.ext fun a ↦ c0Sum_ext fun i ↦ by
    rw [c0SumEval_apply, c0SumTrunc_apply_apply]
    simp

/-- Truncating to `insert j s` adds the coordinate `j` to the truncation to `s`. -/
theorem c0SumTrunc_insert_apply {j : ι} {s : Finset ι} (hj : j ∉ s) (a : c0Sum A) :
    c0SumTrunc A (insert j s) a = c0SumSingle A j (c0SumEval A j a) + c0SumTrunc A s a := by
  refine c0Sum_ext fun k ↦ ?_
  by_cases hk : k = j
  · subst hk
    simp [hj]
  · simp [hk]

/-- The truncation to `s` is orthogonal to the factor `A j` for `j ∉ s`. -/
theorem c0SumSingle_mul_c0SumTrunc {j : ι} {s : Finset ι} (hj : j ∉ s) (a : A j)
    (b : c0Sum A) : c0SumSingle A j a * c0SumTrunc A s b = 0 := by
  refine c0Sum_ext fun k ↦ ?_
  by_cases hk : k = j
  · subst hk
    simp [lp.infty_coeFn_mul, hj]
  · simp [lp.infty_coeFn_mul, Pi.single_eq_of_ne hk]

/-- The truncation to `s` is the sum of the coordinates in `s`, placed in their factors. -/
theorem c0SumTrunc_apply (s : Finset ι) (a : c0Sum A) :
    c0SumTrunc A s a = ∑ i ∈ s, c0SumSingle A i (c0SumEval A i a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [c0SumTrunc_insert_apply hj, Finset.sum_insert hj, ih]

/-- The truncations converge pointwise to the identity. -/
theorem tendsto_c0SumTrunc (a : c0Sum A) :
    Tendsto (fun s : Finset ι ↦ c0SumTrunc A s a) atTop (𝓝 a) := by
  have h := hasSum_c0SumSingle a
  rw [HasSum, SummationFilter.unconditional_filter] at h
  simpa [c0SumTrunc_apply] using h

end Trunc

end lp
