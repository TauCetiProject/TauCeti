/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# Base-changed bases: spans of parts of them, and coordinates adapted to a submodule

Let `A` be an `R`-algebra and `e` a basis of an `R`-module `M`, indexed by `ι`. The vectors of the
basis `e.baseChange A` of `A ⊗[R] M` are the `1 ⊗ e i`. For a set `s` of indices, the `A`-span of
the span of the `e i` with `i ∈ s` is the span of the `1 ⊗ e i` with `i ∈ s`. So a linear map that
sends one such span into another does so after base change, and a formula for its value at a basis
vector, up to an element of such a span, passes to `A ⊗[R] M`. No flatness is assumed.

The elements of a base change of `M` that come from `M` are those whose coordinates come from `R`.

Now let `U` be a submodule of `M`, and write `M_A = A ⊗[R] M`.
For a basis `e` of `M` adapted to `U`, this file computes the coordinates in the base-changed
bases `e.baseChange A` of the scalar extensions `U_A → M_A` and `M_A → (M ⧸ U)_A` of the inclusion
and of the projection. When the vectors of a basis of `U` are the `κ`-vectors of a basis `e` of `M`
indexed by `ι ⊕ κ`, the image of `u ∈ U_A` has coordinates `(0, u)`; when the `κ`-vectors of `e`
lie in `U` and the images of its `ι`-vectors form a basis of `M ⧸ U`, the image of `y ∈ M_A` in
`(M ⧸ U)_A` has the `ι`-coordinates of `y`.

## Main results

* `Module.Basis.baseChange_span_image`: the `A`-span of the span of a part of a basis.
* `Module.Basis.span_baseChange_image_le_comap`: base change of a linear map that sends the span of
  a part of a basis into the span of a part of another basis.
* `Module.Basis.baseChange_apply_sub_mem_span_image`: base change of a formula for the value of a
  linear map at a basis vector, up to an element of the span of a part of a basis.
* `IsBaseChange.mem_range_iff_forall_basis_repr`: the elements of a base change that come from the
  original module, in coordinates.
* `Module.Basis.baseChange_equivFun_baseChange_subtype`: the coordinates of the image of `u ∈ U_A`
  for a basis of `U` whose vectors are vectors of `e`.
* `Module.Basis.baseChange_equivFun_baseChange_subtype_inl`,
  `Module.Basis.baseChange_equivFun_baseChange_subtype_inr`: the same when the basis of `U` is the
  `ι`-part or the `κ`-part of a basis indexed by `ι ⊕ κ`.
* `Module.Basis.baseChange_equivFun_baseChange_mkQ`: the coordinates of the image of `y ∈ M_A` in
  `(M ⧸ U)_A`.
-/

public section

open Module TensorProduct

/-- Let `N` be the base change to `A` of a module `M` over `R`. An element of `N` comes from `M`
exactly when its coordinates, for a basis of `M`, come from `R`. -/
theorem IsBaseChange.mem_range_iff_forall_basis_repr {R A M N ι : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Module A N] [IsScalarTower R A N] {f : M →ₗ[R] N} (hf : IsBaseChange A f) (e : Basis ι R M)
    {x : N} :
    x ∈ LinearMap.range f ↔ ∀ i, (hf.basis e).repr x i ∈ (algebraMap R A).rangeS := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨m, rfl⟩ i
    exact ⟨_, (hf.basis_repr_comp_apply e m i).symm⟩
  · have he : hf.basis e = (e.baseChange A).map hf.equiv := by
      ext i
      simp [hf.basis_apply, hf.equiv_tmul]
    obtain ⟨m, hm⟩ := e.exists_one_tmul_eq_of_baseChange_repr_mem_range (hf.equiv.symm x)
      fun i ↦ by simpa [he] using h i
    exact ⟨m, by rw [← one_smul A (f m), ← hf.equiv_tmul, hm, LinearEquiv.apply_symm_apply]⟩

namespace Module.Basis

section Span

variable {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] (e : Basis ι R M) (A : Type*) [Semiring A] [Algebra R A]

/-- The `A`-span of the span of the `e i` with `i ∈ s` is the span of the `1 ⊗ e i` with
`i ∈ s`. -/
theorem baseChange_span_image (s : Set ι) :
    (Submodule.span R (e '' s)).baseChange A = Submodule.span A (e.baseChange A '' s) := by
  rw [Submodule.baseChange_span, Set.image_image]
  simp only [baseChange_apply, TensorProduct.mk_apply]

/-- If `x` is a combination of the `e i` with `i ∈ s`, then `a ⊗ x` is a combination of the
`1 ⊗ e i` with `i ∈ s`. -/
theorem tmul_mem_span_baseChange_image {s : Set ι} {x : M} (hx : x ∈ Submodule.span R (e '' s))
    (a : A) : a ⊗ₜ[R] x ∈ Submodule.span A (e.baseChange A '' s) :=
  e.baseChange_span_image A s ▸ Submodule.tmul_mem_baseChange_of_mem a hx

variable {e} in
/-- If `F` maps the span of the `e i` with `i ∈ s` into that of the `e' j` with `j ∈ t`, then its
base change maps the span of the `1 ⊗ e i` with `i ∈ s` into that of the `1 ⊗ e' j` with
`j ∈ t`. -/
theorem span_baseChange_image_le_comap {e' : Basis κ R N} {F : M →ₗ[R] N} {s : Set ι} {t : Set κ}
    (h : Submodule.span R (e '' s) ≤ (Submodule.span R (e' '' t)).comap F) :
    Submodule.span A (e.baseChange A '' s) ≤
      (Submodule.span A (e'.baseChange A '' t)).comap (F.baseChange A) := by
  rw [← baseChange_span_image, ← baseChange_span_image]
  exact fun _ hx ↦ Submodule.mem_comap.2 <|
    Submodule.baseChange_apply_mem_baseChange (f := F) (fun _ hw ↦ h hw) hx

end Span

/-- Let `F (e i)` be `r • e' j` up to a combination of the `e' j'` with `j' ∈ s`, where `o` is
`some j`, or let `F (e i)` be such a combination, where `o` is `none`. Then the same holds for the
base changes of `F`, `e` and `e'`, with the image of `r` in `A` as coefficient. -/
theorem baseChange_apply_sub_mem_span_image {R M N ι κ : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] {e : Basis ι R M} {e' : Basis κ R N}
    (A : Type*) [Ring A] [Algebra R A] {F : M →ₗ[R] N} {r : R} {i : ι} {o : Option κ} {s : Set κ}
    (hF : F (e i) - r • o.elim 0 e' ∈ Submodule.span R (e' '' s)) :
    F.baseChange A (e.baseChange A i) - algebraMap R A r • o.elim 0 (e'.baseChange A) ∈
      Submodule.span A (e'.baseChange A '' s) := by
  have ho : o.elim 0 (e'.baseChange A) = 1 ⊗ₜ[R] o.elim 0 e' := by
    cases o with
    | none => exact (tmul_zero N (1 : A)).symm
    | some j => exact e'.baseChange_apply A j
  rw [ho, baseChange_apply, LinearMap.baseChange_tmul, algebraMap_smul, ← tmul_smul, ← tmul_sub]
  exact e'.tmul_mem_span_baseChange_image A hF 1

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  {ι κ η : Type*} {U : Submodule R M}

/-- The coordinates in `e.baseChange A` of the image in `M_A` of `u ∈ U_A`, for a basis `eU` of
`U` whose vectors are those of `e` along `σ`. -/
theorem baseChange_equivFun_baseChange_subtype [Finite η] [Fintype κ] [DecidableEq η]
    (e : Basis η R M) (eU : Basis κ R U) {σ : κ → η} (he : ∀ k, (eU k : M) = e (σ k))
    (u : A ⊗[R] U) (j : η) :
    (e.baseChange A).equivFun (U.subtype.baseChange A u) j =
      ∑ k, if σ k = j then (eU.baseChange A).equivFun u k else 0 := by
  conv_lhs => rw [← (eU.baseChange A).sum_equivFun u]
  have h (k : κ) : U.subtype.baseChange A (eU.baseChange A k) = e.baseChange A (σ k) := by
    rw [baseChange_apply, baseChange_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply, he]
  simp only [map_sum, map_smul, h, equivFun_self, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- If the vectors of a basis `eU` of `U` are the `κ`-vectors of a basis `e` of `M`, the image of
`u ∈ U_A` in `M_A` has coordinates `(0, u)` in `e.baseChange A`. -/
theorem baseChange_equivFun_baseChange_subtype_inr [Finite ι] [Finite κ] (e : Basis (ι ⊕ κ) R M)
    (eU : Basis κ R U) (he : ∀ k, (eU k : M) = e (.inr k)) (u : A ⊗[R] U) :
    (e.baseChange A).equivFun (U.subtype.baseChange A u) =
      Sum.elim (0 : ι → A) ((eU.baseChange A).equivFun u) := by
  classical
  cases nonempty_fintype κ
  funext j
  rcases j with i | k <;> simp [baseChange_equivFun_baseChange_subtype e eU he]

/-- If the vectors of a basis `eU` of `U` are the `ι`-vectors of a basis `e` of `M`, the image of
`u ∈ U_A` in `M_A` has coordinates `(u, 0)` in `e.baseChange A`. -/
theorem baseChange_equivFun_baseChange_subtype_inl [Finite ι] [Finite κ] (e : Basis (ι ⊕ κ) R M)
    (eU : Basis ι R U) (he : ∀ i, (eU i : M) = e (.inl i)) (u : A ⊗[R] U) :
    (e.baseChange A).equivFun (U.subtype.baseChange A u) =
      Sum.elim ((eU.baseChange A).equivFun u) (0 : κ → A) := by
  classical
  cases nonempty_fintype ι
  funext j
  rcases j with i | k <;> simp [baseChange_equivFun_baseChange_subtype e eU he]

/-- If the `κ`-vectors of a basis `e` of `M` lie in `U` and the images of its `ι`-vectors form a
basis `q` of `M ⧸ U`, the image of `y ∈ M_A` in `(M ⧸ U)_A` has the `ι`-coordinates of `y` in
`e.baseChange A` as its coordinates in `q.baseChange A`. -/
theorem baseChange_equivFun_baseChange_mkQ [Finite ι] [Finite κ] (e : Basis (ι ⊕ κ) R M)
    (q : Basis ι R (M ⧸ U)) (hq : ∀ i, q i = U.mkQ (e (.inl i))) (hU : ∀ k, e (.inr k) ∈ U)
    (y : A ⊗[R] M) :
    (q.baseChange A).equivFun (U.mkQ.baseChange A y) =
      fun i ↦ (e.baseChange A).equivFun y (.inl i) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  conv_lhs => rw [← (e.baseChange A).sum_equivFun y]
  have h (j : ι ⊕ κ) : U.mkQ.baseChange A (e.baseChange A j) = Sum.elim (q.baseChange A) 0 j := by
    rcases j with i | k
    · rw [baseChange_apply, LinearMap.baseChange_tmul, ← hq, Sum.elim_inl, baseChange_apply]
    · rw [baseChange_apply, LinearMap.baseChange_tmul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero U).2 (hU k), TensorProduct.tmul_zero, Sum.elim_inr,
        Pi.zero_apply]
  funext i
  simp only [map_sum, map_smul, h]
  rw [Fintype.sum_sum_type]
  simp [Finsupp.single_apply]

end Module.Basis
