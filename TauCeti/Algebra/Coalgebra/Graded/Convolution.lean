/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.RingTheory.GradedAlgebra.TwistByDegree
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Convolution on a graded coalgebra

Let `C` be a coalgebra over `R`, graded by submodules `𝒞 i` for `i` in an additive monoid, whose
comultiplication preserves degree: `Δ c` has total degree `n` in `C ⊗[R] C` when `c` has
degree `n`. The value of a convolution product `(f * g) c = ∑ f c₁ * g c₂` at an element `c` of
degree `n` then only involves the products `f x * g y` for homogeneous `x` and `y` whose degrees add
up to `n` (`LinearMap.convMul_apply_congr_of_mem`).

It follows that the counit vanishes in every nonzero degree
(`Coalgebra.counit_eq_zero_of_mem_of_ne_zero`), and that degrees add under convolution: if `f k`
vanishes outside degree `d k`, the convolution product of `f k₀, …, f kₘ` vanishes outside degree
`d k₀ + ⋯ + d kₘ` (`LinearMap.list_prod_map_convMul_apply_eq_zero`).

If `C` is moreover a graded bialgebra that is **connected**, meaning that every element of degree
`0` is a scalar, an algebra map composed with the projection to degree `0` is the identity of the
convolution product (`AlgHom.toConv_comp_proj_zero`). For gradings by `ℕ` this composite is the
twist of the algebra map by `0` (`AlgHom.toConv_twistByDegree_zero`).

For gradings by `ℤ`, `Coalgebra.isHomogeneous_counit_of_isHomogeneous_comul` is the statement on the
counit for a comultiplication of any degree. Here the degrees only need to form a right-cancellative
additive monoid, so that gradings by `ℕ` are covered.
-/

public section

open DirectSum TauCeti WithConv

open scoped TensorProduct

variable {R C S ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [Semiring S] [Algebra R S] [DecidableEq ι] [AddMonoid ι] {𝒞 : ι → Submodule R C}
  [Decomposition 𝒞]

/-- **Convolution products only see complementary degrees.** If the comultiplication preserves
degree, two convolution products `f * g` and `f' * g'` agree at an element of degree `n` as soon as
`f x * g y = f' x * g' y` for all homogeneous `x` and `y` whose degrees add up to `n`. -/
theorem LinearMap.convMul_apply_congr_of_mem [CoalgebraStruct R C]
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) 𝒞
      ((InternalGrading.ofDecomposition 𝒞).tensorProduct
        (InternalGrading.ofDecomposition 𝒞)).piece 0)
    {f g f' g' : WithConv (C →ₗ[R] S)} {n : ι} {c : C} (hc : c ∈ 𝒞 n)
    (h : ∀ i j, i + j = n → ∀ x ∈ 𝒞 i, ∀ y ∈ 𝒞 j, f x * g y = f' x * g' y) :
    (f * g) c = (f' * g') c := by
  have hmem := hΔ.map_mem hc
  rw [add_zero] at hmem
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply]
  refine LinearMap.mem_eqLocus.mp (InternalGrading.tensorProduct_piece_le_of_add_eq _ _
    (C := LinearMap.eqLocus (LinearMap.mul' R S ∘ₗ TensorProduct.map f.ofConv g.ofConv)
      (LinearMap.mul' R S ∘ₗ TensorProduct.map f'.ofConv g'.ofConv)) (fun i j hij x hx y hy => ?_)
    hmem)
  rw [InternalGrading.ofDecomposition_piece] at hx hy
  simpa [LinearMap.mem_eqLocus] using h i j hij x hx y hy

section Coalgebra

variable [IsRightCancelAdd ι] [Coalgebra R C]
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) 𝒞
    ((InternalGrading.ofDecomposition 𝒞).tensorProduct
      (InternalGrading.ofDecomposition 𝒞)).piece 0)

include hΔ

/-- **The counit vanishes in nonzero degrees** on a graded coalgebra whose comultiplication
preserves degree. -/
theorem Coalgebra.counit_eq_zero_of_mem_of_ne_zero {n : ι} (hn : n ≠ 0) {c : C} (hc : c ∈ 𝒞 n) :
    Coalgebra.counit (R := R) c = 0 := by
  -- Let `π i` be the projection to degree `i`. In total degree `n`, the first leg has degree `0`
  -- exactly when the second has degree `n`, so `(ε ∘ π 0) * ε` and `ε * (ε ∘ π n)` agree at `c`.
  let π (i : ι) : C →ₗ[R] C :=
    (𝒞 i).subtype ∘ₗ component R ι (fun j => 𝒞 j) i ∘ₗ (decomposeLinearEquiv 𝒞).toLinearMap
  have hπ (i : ι) (x : C) : π i x = decompose 𝒞 x i := by
    simp [π, decomposeLinearEquiv_apply, ← apply_eq_component]
  have h := LinearMap.convMul_apply_congr_of_mem (S := R) hΔ
    (f := toConv (Coalgebra.counit ∘ₗ π 0)) (g := 1) (f' := 1)
    (g' := toConv (Coalgebra.counit ∘ₗ π n)) hc fun i j hij x hx y hy => by
      by_cases hi : i = 0
      · obtain rfl : j = n := by rw [← hij, hi, zero_add]
        subst hi
        simp [hπ, decompose_of_mem_same 𝒞 hx, decompose_of_mem_same 𝒞 hy]
      · have hj : j ≠ n := fun hj => hi (add_right_cancel (hij.trans (by rw [hj, zero_add])))
        simp [hπ, decompose_of_mem_ne 𝒞 hx hi, decompose_of_mem_ne 𝒞 hy hj]
  simpa [hπ, decompose_of_mem_ne 𝒞 hc hn, decompose_of_mem_same 𝒞 hc, eq_comm] using h

/-- **Degrees add under convolution.** On a graded coalgebra whose comultiplication preserves
degree, let `f k`, for `k` in a list `l`, be linear maps such that `f k` vanishes outside degree
`d k`. Their convolution product, in the order of `l`, vanishes outside degree
`∑ k ∈ l, d k`. -/
theorem LinearMap.list_prod_map_convMul_apply_eq_zero {κ : Type*}
    {f : κ → WithConv (C →ₗ[R] S)} {d : κ → ι} {l : List κ}
    (hf : ∀ k ∈ l, ∀ m ≠ d k, ∀ x ∈ 𝒞 m, f k x = 0) {n : ι} (hn : n ≠ (l.map d).sum) {c : C}
    (hc : c ∈ 𝒞 n) : (l.map f).prod c = 0 := by
  induction l generalizing n c with
  | nil => simp [Coalgebra.counit_eq_zero_of_mem_of_ne_zero hΔ hn hc]
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons]
    refine (LinearMap.convMul_apply_congr_of_mem hΔ (f' := 0) (g' := 0) hc
      fun i j hij x hx y hy => ?_).trans (by simp)
    by_cases hi : i = d k
    · have hj : j ≠ (l.map d).sum := fun hj => hn (by rw [← hij, hi, hj, List.map_cons,
        List.sum_cons])
      simp [ih (fun k hk => hf k (List.mem_cons_of_mem _ hk)) hj hy]
    · simp [hf k List.mem_cons_self i hi x hx]

end Coalgebra

/-! ### Connected graded bialgebras -/

section Connected

variable {B : Type*} [Semiring B] [Bialgebra R B]

/-- **An algebra map restricted to degree `0` is the identity of the convolution product** on a
connected graded bialgebra: if the comultiplication preserves degree and every element of degree `0`
is a scalar, an algebra map composed with the projection to degree `0` is the counit followed by the
structure map of the target. -/
theorem AlgHom.toConv_comp_proj_zero [IsRightCancelAdd ι] {𝒜 : ι → Submodule R B} [GradedAlgebra 𝒜]
    (φ : B →ₐ[R] S)
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := B)) 𝒜
      ((InternalGrading.ofDecomposition 𝒜).tensorProduct
        (InternalGrading.ofDecomposition 𝒜)).piece 0)
    (h₀ : Function.Surjective (algebraMap R (𝒜 0))) :
    toConv (φ.toLinearMap ∘ₗ GradedAlgebra.proj 𝒜 0) = 1 := by
  ext b
  rw [LinearMap.convOne_apply, ofConv_toConv, LinearMap.comp_apply]
  induction b using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous n b =>
    rcases eq_or_ne n 0 with rfl | hn
    · obtain ⟨r, rfl⟩ := h₀ b
      rw [GradedAlgebra.proj_of_mem_same (SetLike.coe_mem _), SetLike.GradeZero.coe_algebraMap]
      simp
    · rw [GradedAlgebra.proj_of_mem_ne b.property hn, map_zero,
        Coalgebra.counit_eq_zero_of_mem_of_ne_zero hΔ hn b.property, map_zero]
  | add b c hb hc => rw [map_add, map_add, map_add, map_add, hb, hc]

/-- **The twist of an algebra map by `0` is the identity of the convolution product** on a connected
graded bialgebra: if the comultiplication preserves degree and every element of degree `0` is a
scalar, it is the counit followed by the structure map of the target. -/
theorem AlgHom.toConv_twistByDegree_zero {A : Type*} [CommSemiring A] [Algebra R A]
    {𝒜 : ℕ → Submodule R B} [GradedAlgebra 𝒜] (φ : B →ₐ[R] A)
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := B)) 𝒜
      ((InternalGrading.ofDecomposition 𝒜).tensorProduct
        (InternalGrading.ofDecomposition 𝒜)).piece 0)
    (h₀ : Function.Surjective (algebraMap R (𝒜 0))) :
    toConv (φ.twistByDegree 𝒜 0) = 1 := by
  ext b
  simpa [GradedAlgebra.proj_apply] using congrArg (fun f => f b) (φ.toConv_comp_proj_zero hΔ h₀)

end Connected
