/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Scalar extension of images and powers of submodules

For submodules of modules over a commutative algebra, `Submodule.tensorProductMap` compares
their tensor product over the base ring with the ambient tensor product over the algebra.
Its range is the bilinear image, using Mathlib's `TensorProduct.mapOfCompatibleSMul`,
`TensorProduct.mapIncl`, and `TensorProduct.map₂_eq_range_lift_comp_mapIncl`.

Extension of scalars commutes with taking images of submodules under linear maps, and preserves
powers of submodules of an algebra. The latter applies, in particular, to the homogeneous pieces of
tensor and exterior algebras, defined as powers of their generators.

For submodules `p` and `q`, every element of `(p ⊔ q) ⊗[R] M` is the sum of images of elements of
`p ⊗[R] M` and `q ⊗[R] M` under the maps induced by the inclusions
(`Submodule.exists_eq_rTensor_inclusion_add`). If a directed family of submodules exhausts `N`,
every element of `M ⊗[R] N` comes from one of them
(`Submodule.exists_mem_range_lTensor_subtype_of_directed`). Equivalences of the factors that
preserve the underlying vectors do not change the inclusion of `p ⊗[R] q`
(`TensorProduct.mapIncl_congr`). For
an ideal `I` and a submodule `J`, the image of `M ⊗[R] (I • J)` in `M ⊗[R] J` is contained in
`I • (M ⊗[R] J)` (`LinearMap.range_lTensor_inclusion_smul_le`), and likewise on the right
(`LinearMap.range_rTensor_inclusion_smul_le`).

Multiplication of tensor products of submodules is compatible with multiplication in each
factor (`Submodule.map₂_tmul_mul_le`). If a scalar extension is finitely generated, some finitely
generated submodule of the original module already spans that scalar extension
(`Submodule.exists_fg_baseChange_eq_top`). A linear map of scalar factors carries one scalar
extension of a submodule into another (`Submodule.map_mem_baseChange`), and for an algebra map
`f : A →ₐ[R] B` the `B`-span of the image of `span A s` under `f ⊗ id` equals the `B`-span of the
image of `s` (`Submodule.span_rTensor_image_span`). In particular, if a family `X` spans `M` over
`R`, then the tensors `1 ⊗ X i` span `A ⊗[R] M` over `A` (`TauCeti.span_one_tmul_eq_top`).
-/

public section

open scoped TensorProduct Pointwise

namespace Submodule

section TensorProductMap

variable {R K V W : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
  [AddCommMonoid V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommMonoid W] [Module K W] [Module R W] [IsScalarTower R K W]

/-- The canonical `R`-linear map from the tensor product of two submodules to the tensor
product of their ambient modules over a commutative `R`-algebra `K`, with scalars restricted
to `R` in the codomain. -/
def tensorProductMap (L : Submodule R V) (M : Submodule R W) :
    L ⊗[R] M →ₗ[R] V ⊗[K] W :=
  (TensorProduct.mapOfCompatibleSMul K R R V W).comp (TensorProduct.mapIncl L M)

/-- The tensor map sends a pure submodule tensor to the corresponding ambient tensor. -/
@[simp]
theorem tensorProductMap_tmul (L : Submodule R V) (M : Submodule R W) (x : L) (y : M) :
    L.tensorProductMap M (x ⊗ₜ[R] y) = (x : V) ⊗ₜ[K] (y : W) := by
  simp [tensorProductMap, TensorProduct.mapIncl]

/-- The tensor map has as image the bilinear image of the two submodules. -/
@[simp]
theorem range_tensorProductMap (L : Submodule R V) (M : Submodule R W) :
    LinearMap.range (L.tensorProductMap (K := K) M) =
      map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M := by
  have h : TensorProduct.mapOfCompatibleSMul K R R V W =
      TensorProduct.lift ((TensorProduct.mk K V W).restrictScalars₁₂ R R) := by
    ext x y
    simp
  rw [tensorProductMap, h]
  exact (TensorProduct.map₂_eq_range_lift_comp_mapIncl _ L M).symm

end TensorProductMap

section Congruence

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Two endomorphisms agreeing on two submodules have the same twisted co-Leibniz term on
tensors of elements of those submodules, where an auxiliary twist `τ` acts on the left tensor
factor before `b` is applied to the right tensor factor. -/
theorem rTensor_add_lTensor_rTensor_congr
    {b₁ b₂ τ : A →ₗ[R] A}
    (P Q : Submodule R A) (hP : ∀ z ∈ P, b₁ z = b₂ z)
    (hQ : ∀ z ∈ Q, b₁ z = b₂ z) (w : P ⊗[R] Q) :
    LinearMap.rTensor A b₁ (TensorProduct.mapIncl P Q w) +
        LinearMap.lTensor A b₁
          (LinearMap.rTensor A τ (TensorProduct.mapIncl P Q w)) =
      LinearMap.rTensor A b₂ (TensorProduct.mapIncl P Q w) +
        LinearMap.lTensor A b₂
          (LinearMap.rTensor A τ (TensorProduct.mapIncl P Q w)) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
      simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, coe_subtype,
        LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      rw [hP _ u.property, hQ _ v.property]
  | add u v hu hv =>
      simp only [map_add]
      rw [add_add_add_comm, hu, hv, ← add_add_add_comm]

end Congruence

section Map

variable {R A M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Extension of scalars commutes with taking the image of a submodule under a linear map. -/
@[simp]
theorem baseChange_map (f : M →ₗ[R] N) (p : Submodule R M) :
    (p.map f).baseChange A = (p.baseChange A).map (f.baseChange A) := by
  rw [baseChange_eq_span, baseChange_eq_span, map_span, map_coe, map_coe, map_coe,
    Set.image_image, Set.image_image]
  simp

/-- Extension of scalars commutes with taking the range of a linear map. -/
@[simp]
theorem _root_.LinearMap.baseChange_range (f : M →ₗ[R] N) :
    (LinearMap.range f).baseChange A = LinearMap.range (f.baseChange A) := by
  rw [← map_top, baseChange_map, baseChange_top, map_top]

end Map

section ScalarMap

variable {R M A B : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- A linear map of scalar factors carries the scalar extension of a submodule along `A` into its
scalar extension along `B`. In particular, a scalar extension along `A` is stable under every
linear endomorphism of `A`. -/
theorem map_mem_baseChange (p : Submodule R M) (f : A →ₗ[R] B) {x : A ⊗[R] M}
    (hx : x ∈ p.baseChange A) : TensorProduct.map f LinearMap.id x ∈ p.baseChange B := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨TensorProduct.map f LinearMap.id y, ?_⟩
  induction y using TensorProduct.inductionOn with
  | tmul a m => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- For an `R`-algebra map `f : A →ₐ[R] B`, the `B`-span of the image of `span A s` under `f ⊗ id`
equals the `B`-span of the image of `s`. -/
theorem span_rTensor_image_span (f : A →ₐ[R] B) (s : Set (A ⊗[R] M)) :
    span B (f.toLinearMap.rTensor M '' (span A s : Set (A ⊗[R] M))) =
      span B (f.toLinearMap.rTensor M '' s) := by
  let φ : A ⊗[R] M →ₛₗ[f.toRingHom] B ⊗[R] M :=
    { toFun := f.toLinearMap.rTensor M
      map_add' := map_add _
      map_smul' a x := by
        induction x using TensorProduct.inductionOn with
        | tmul a' m => simp [TensorProduct.smul_tmul', map_mul]
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }
  exact le_antisymm (span_le.mpr (image_span_subset_span φ s))
    (span_mono (Set.image_mono subset_span))

end ScalarMap

section Finiteness

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- If a scalar extension is finitely generated, a finitely generated submodule of the original
module already spans it. No flatness or faithfulness of the scalar extension is required. -/
theorem exists_fg_baseChange_eq_top [Module.Finite A (A ⊗[R] M)] :
    ∃ P : Submodule R M, P.FG ∧ P.baseChange A = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := A ⊗[R] M)
  obtain ⟨P, hP, hPs⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    (s : Set (A ⊗[R] M)) s.finite_toSet
  refine ⟨P, Module.Finite.iff_fg.mp hP, top_unique ?_⟩
  rw [← hs, span_le]
  intro x hx
  obtain ⟨y, hy⟩ := hPs hx
  rw [baseChange, SetLike.mem_coe, LinearMap.mem_range]
  refine ⟨y, ?_⟩
  rw [LinearMap.baseChange_eq_lTensor]
  exact hy

end Finiteness

section Inclusion

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The images of `p ⊗[R] M` and `q ⊗[R] M` span `(p ⊔ q) ⊗[R] M`. -/
theorem exists_eq_rTensor_inclusion_add (p q : Submodule R N) (t : ↥(p ⊔ q) ⊗[R] M) :
    ∃ a b, t = (inclusion le_sup_left).rTensor M a + (inclusion le_sup_right).rTensor M b := by
  induction t with
  | tmul x m =>
    obtain ⟨y, hy, z, hz, hyz⟩ := mem_sup.mp x.property
    refine ⟨⟨y, hy⟩ ⊗ₜ m, ⟨z, hz⟩ ⊗ₜ m, ?_⟩
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, ← TensorProduct.add_tmul]
    exact congrArg (· ⊗ₜ m) (Subtype.ext hyz.symm)
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨a₁, b₁, rfl⟩ := h₁
    obtain ⟨a₂, b₂, rfl⟩ := h₂
    exact ⟨a₁ + a₂, b₁ + b₂, by rw [map_add, map_add, add_add_add_comm]⟩

/-- If a directed family of submodules `F i` exhausts `N`, then every element of `M ⊗[R] N` lies in
the image of `M ⊗[R] F i` for some `i`. -/
theorem exists_mem_range_lTensor_subtype_of_directed {ι : Type*} [Nonempty ι]
    {F : ι → Submodule R N} (hF : Directed (· ≤ ·) F) (htop : ⨆ i, F i = ⊤) (t : M ⊗[R] N) :
    ∃ i, t ∈ LinearMap.range ((F i).subtype.lTensor M) := by
  induction t with
  | tmul m a =>
    obtain ⟨i, ha⟩ := (mem_iSup_of_directed F hF).mp (htop ▸ mem_top : a ∈ ⨆ i, F i)
    exact ⟨i, m ⊗ₜ ⟨a, ha⟩, rfl⟩
  | add x y hx hy =>
    obtain ⟨i, hx⟩ := hx
    obtain ⟨j, hy⟩ := hy
    obtain ⟨l, hil, hjl⟩ := hF i j
    have hle {i : ι} (hi : F i ≤ F l) : LinearMap.range ((F i).subtype.lTensor M) ≤
        LinearMap.range ((F l).subtype.lTensor M) := by
      rw [LinearMap.lTensor_def, LinearMap.lTensor_def]
      exact TensorProduct.range_map_mono le_rfl (by simpa using hi)
    exact ⟨l, add_mem (hle hil hx) (hle hjl hy)⟩

/-- The image of `M ⊗[R] (I • J)` in `M ⊗[R] J` is contained in `I • (M ⊗[R] J)`. -/
theorem _root_.LinearMap.range_lTensor_inclusion_smul_le (I : Ideal R) (J : Submodule R N) :
    LinearMap.range ((inclusion (smul_le_right : I • J ≤ J)).lTensor M) ≤
      (I • ⊤ : Submodule R (M ⊗[R] J)) := by
  rintro _ ⟨u, rfl⟩
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | tmul m y =>
    -- In `J`, the element `y` of `I • J` lies in `I • ⊤`, since `I • J` is the image of `I • ⊤`.
    have hy : (y : N) ∈ (I • ⊤ : Submodule R J).map J.subtype := by
      rw [map_smul'', map_top, range_subtype]
      exact y.property
    obtain ⟨z, hz, hzy⟩ := hy
    have hz' : inclusion smul_le_right y = z := Subtype.ext hzy.symm
    rw [LinearMap.lTensor_tmul, hz']
    have := mem_map_of_mem (f := TensorProduct.mk R M J m) hz
    rw [map_smul''] at this
    exact smul_mono le_rfl le_top this

/-- The image of `(I • J) ⊗[R] M` in `J ⊗[R] M` is contained in `I • (J ⊗[R] M)`. -/
theorem _root_.LinearMap.range_rTensor_inclusion_smul_le (I : Ideal R) (J : Submodule R N) :
    LinearMap.range ((inclusion (smul_le_right : I • J ≤ J)).rTensor M) ≤
      (I • ⊤ : Submodule R (J ⊗[R] M)) := by
  rintro _ ⟨u, rfl⟩
  -- Transport the left-hand statement along the symmetry of the tensor product.
  rw [← (TensorProduct.comm R M _).apply_symm_apply u, LinearMap.rTensor_comm]
  exact smul_top_le_comap_smul_top I (TensorProduct.comm R M J).toLinearMap
    (LinearMap.range_lTensor_inclusion_smul_le I J ⟨_, rfl⟩)

/-- Linear equivalences `p ≃ p'` and `q ≃ q'` of submodules that preserve the underlying vectors,
such as the transports `LinearEquiv.ofEq` along equalities of submodules, do not change the
inclusion of `p ⊗ q` into `M ⊗ N`. -/
theorem _root_.TensorProduct.mapIncl_congr {p p' : Submodule R M} {q q' : Submodule R N}
    (e₁ : p ≃ₗ[R] p') (e₂ : q ≃ₗ[R] q') (h₁ : ∀ v, (e₁ v : M) = v) (h₂ : ∀ w, (e₂ w : N) = w)
    (x : p ⊗[R] q) :
    TensorProduct.mapIncl p' q' (TensorProduct.congr e₁ e₂ x) = TensorProduct.mapIncl p q x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [h₁, h₂]
  | add x y hx hy => simp only [map_add, hx, hy]

end Inclusion

section Multiplication

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B]

/-- Products of tensor products of submodules lie in the tensor product of their products. -/
theorem map₂_tmul_mul_le (P S : Submodule R A) (Q T : Submodule R B) :
    map₂ (TensorProduct.mk R A B) P Q * map₂ (TensorProduct.mk R A B) S T ≤
      map₂ (TensorProduct.mk R A B) (P * S) (Q * T) := by
  apply mul_le.mpr
  intro x hx y hy
  rw [← TensorProduct.range_mapIncl] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  induction a with
  | tmul p q =>
    induction b with
    | tmul s t =>
      simpa using apply_mem_map₂ (TensorProduct.mk R A B)
        (mul_mem_mul p.property s.property) (mul_mem_mul q.property t.property)
    | add b c hb hc => simpa [mul_add] using Submodule.add_mem _ hb hc
  | add a c ha hc => simpa [add_mul] using Submodule.add_mem _ ha hc

end Multiplication

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
variable [Algebra R A] [Algebra R B]

/-- Extension of scalars preserves powers of submodules of an algebra. -/
@[simp]
theorem baseChange_pow (p : Submodule R B) (n : ℕ) :
    (p ^ n).baseChange A = p.baseChange A ^ n := by
  conv_lhs => rw [← p.span_eq, span_pow, baseChange_span]
  rw [baseChange_eq_span, map_coe, span_pow]
  exact congrArg (span A) (Set.image_pow
    (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) (p : Set B) n)

end Submodule

namespace TauCeti

/-- **A spanning family stays spanning after extension of scalars**: if `X` spans the
`R`-module `M`, then the tensors `1 ⊗ X i` span `A ⊗[R] M` over `A`. -/
theorem span_one_tmul_eq_top {R A M ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] {X : ι → M} (hX : Submodule.span R (Set.range X) = ⊤) :
    Submodule.span A (Set.range fun i ↦ (1 : A) ⊗ₜ[R] X i) = ⊤ := by
  have h := congrArg (Submodule.baseChange A) hX
  rwa [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] at h

end TauCeti
