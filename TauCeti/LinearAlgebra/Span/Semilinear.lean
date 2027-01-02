/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Semilinear maps and spans over smaller rings

Let `f` be a map between modules over `K` and `L` which is semilinear along `σ : K → L`, and let `K`
and `L` be algebras over `A` and `B`. If `σ` maps the image of `A` in `K` into the image of `B` in
`L`, then `f` maps the `A`-span of a set `s` into every `B`-submodule that contains the image of `s`
(`LinearMap.map_mem_of_mem_span`). No ring homomorphism `A → B` is needed.

For example, a map which is semilinear along an involution `v ↦ v⁻¹` preserves the span of a set
over `ℤ[v, v⁻¹]` if it maps the set into this span.

For two maps `f` and `f'` which are semilinear along the same `σ`, the pair `(f x, f' x)` lies in
the span of the pairs `(f y, f' y)` for `y ∈ s` if `x` lies in the span of `s`
(`LinearMap.prodMk_mem_span_image_of_mem_span`).

Let `φ : M → B` be a map into a semiring which is semilinear along `f : S → B`. The values of `φ`
commute with those of `f` as soon as they do on a family spanning `M`
(`LinearMap.commute_of_span_range_eq_top`). They square to zero as soon as, on a family spanning
`M`, they commute with the values of `f`, square to zero and pairwise anticommute
(`LinearMap.mul_self_eq_zero_of_span_range_eq_top`).
-/

public section

/-- Let `f` be semilinear along `σ : K → L`, where `σ` maps the image of `A` in `K` into the image
of `B` in `L`. If `f` maps the set `s` into the `B`-submodule `p`, then it maps the `A`-span of `s`
into `p`. For a ring homomorphism `f` this is `Submodule.map_mem_span_of_forall_exists` of Tau
Ceti. -/
theorem LinearMap.map_mem_of_mem_span {A B K L M N : Type*} [CommSemiring A] [CommSemiring B]
    [Semiring K] [Semiring L] [Algebra A K] [Algebra B L] [AddCommMonoid M] [Module K M]
    [Module A M] [IsScalarTower A K M] [AddCommMonoid N] [Module L N] [Module B N]
    [IsScalarTower B L N] {σ : K →+* L} (f : M →ₛₗ[σ] N)
    (hσ : ∀ a : A, ∃ b : B, algebraMap B L b = σ (algebraMap A K a)) {s : Set M}
    {p : Submodule B N} (hs : ∀ x ∈ s, f x ∈ p) {x : M} (hx : x ∈ Submodule.span A s) :
    f x ∈ p := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := hσ a
    rw [← algebraMap_smul K a x, map_smulₛₗ, ← hb, algebraMap_smul]
    exact p.smul_mem b hx

/-- If `x` lies in the span of a set `s`, its images under two semilinear maps along the same ring
homomorphism form a pair in the span of the pairs of images of the elements of `s`. -/
theorem LinearMap.prodMk_mem_span_image_of_mem_span {R R₂ M N N' : Type*} [Semiring R] [Semiring R₂]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R₂ N] [AddCommMonoid N'] [Module R₂ N']
    {σ : R →+* R₂} (f : M →ₛₗ[σ] N) (f' : M →ₛₗ[σ] N') {s : Set M} {x : M}
    (hx : x ∈ Submodule.span R s) :
    (f x, f' x) ∈ Submodule.span R₂ ((fun y ↦ (f y, f' y)) '' s) :=
  Submodule.image_span_subset_span
    { toFun y := (f y, f' y)
      map_add' y z := by simp
      map_smul' c y := by simp : M →ₛₗ[σ] N × N' } s ⟨x, hx, rfl⟩

section Ring

variable {S M B ι : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M] {v : ι → M}

/-- The values of a semilinear map `φ : M →ₛₗ[f] B` into a semiring commute with the values of `f`
as soon as they do on a family spanning `M`. -/
theorem LinearMap.commute_of_span_range_eq_top [Semiring B] {f : S →+* B} (φ : M →ₛₗ[f] B)
    (hv : Submodule.span S (Set.range v) = ⊤) (h : ∀ s i, Commute (f s) (φ (v i))) (s : S) (m : M) :
    Commute (f s) (φ m) := by
  induction (hv ▸ Submodule.mem_top : m ∈ Submodule.span S (Set.range v)) using
    Submodule.span_induction with
  | mem m hm =>
    obtain ⟨i, rfl⟩ := hm
    exact h s i
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact hx.add_right hy
  | smul t x _ hx =>
    rw [map_smulₛₗ, smul_eq_mul]
    exact ((Commute.all s t).map f).mul_right hx

/-- The values of a semilinear map `φ : M →ₛₗ[f] B` into a semiring square to zero as soon as
those on a family spanning `M` commute with the values of `f`, square to zero and pairwise
anticommute. -/
theorem LinearMap.mul_self_eq_zero_of_span_range_eq_top [Semiring B] {f : S →+* B}
    (φ : M →ₛₗ[f] B) (hv : Submodule.span S (Set.range v) = ⊤)
    (hcomm : ∀ s i, Commute (f s) (φ (v i))) (hsq : ∀ i, φ (v i) * φ (v i) = 0)
    (hanti : ∀ i j, i ≠ j → φ (v i) * φ (v j) + φ (v j) * φ (v i) = 0) (m : M) :
    φ m * φ m = 0 := by
  have hmem (m : M) : m ∈ Submodule.span S (Set.range v) := hv ▸ Submodule.mem_top
  have hmul (s : S) (x y : M) : φ x * φ (s • y) = f s * (φ x * φ y) := by
    rw [map_smulₛₗ, smul_eq_mul, ← mul_assoc, ← (φ.commute_of_span_range_eq_top hv hcomm s x).eq,
      mul_assoc]
  have hmul' (s : S) (x y : M) : φ (s • x) * φ y = f s * (φ x * φ y) := by
    rw [map_smulₛₗ, smul_eq_mul, mul_assoc]
  have hanti' (m n : M) : φ m * φ n + φ n * φ m = 0 := by
    induction hmem m, hmem n using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      obtain rfl | hij := eq_or_ne i j
      · rw [hsq, add_zero]
      · exact hanti i j hij
    | zero_left | zero_right => simp
    | add_left x y z _ _ _ hx hy | add_right z x y _ _ _ hx hy =>
      rw [map_add, mul_add, add_mul, add_add_add_comm, hx, hy, add_zero]
    | smul_left s x y _ _ h | smul_right s x y _ _ h => rw [hmul, hmul', ← mul_add, h, mul_zero]
  induction hmem m using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨i, rfl⟩ := hm
    exact hsq i
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul, mul_add, mul_add, hx, hy, zero_add, add_zero, hanti']
  | smul s x _ hx => rw [hmul, hmul', hx, mul_zero, mul_zero]

end Ring
