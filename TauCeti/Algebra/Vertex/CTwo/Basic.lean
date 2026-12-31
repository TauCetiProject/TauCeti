/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Module.Hom
public import TauCeti.Algebra.Vertex.Hom
import TauCeti.Algebra.Vertex.Module.Identities
import TauCeti.Algebra.Vertex.SkewSymmetry

/-!
# The subspace `C₂` of a vertex algebra and of its weak modules

For a weak module `M` of a formal vertex algebra `V`, the subspace `C₂(M)` is the span of all
`u₍₋₂₎ x` with `u ∈ V` and `x ∈ M`; for `M = V` this is Zhu's subspace `C₂(V)`. All states `u` are
used, with no grading and no condition on weights. The vertex algebra `V` is `C₂`-cofinite when
`V / C₂(V)` is finitely generated.

Let `M` be a `ℚ`-module. Since `(T u)₍₋ₙ₎ = n u₍₋ₙ₋₁₎`, every `u₍ₙ₎ x` with `n ≤ -2` lies in
`C₂(M)`. The Borcherds identities then show that the modes `u₍ₙ₎` with `n ≤ 0` preserve `C₂(M)`,
and that `u₍ₙ₎ x ∈ C₂(M)` for `u ∈ C₂(V)` and `n ≤ 0`. Hence, if `V` is a `ℚ`-module, the products
`u₍₋₁₎ v` and `u₍₀₎ v` descend to `V / C₂(V)`. Positive modes need not preserve `C₂(M)`.

Modulo `C₂(V)`, skew symmetry reduces to `a₍ₙ₎ b ≡ (-1)ⁿ⁺¹ b₍ₙ₎ a`, and the iterate formula to
`(a₍₋₁₎ b)₍₋₁₎ c ≡ a₍₋₁₎ (b₍₋₁₎ c)`. These are the congruences behind the Poisson algebra structure
of `V / C₂(V)`.

## Main definitions

* `TauCeti.FormalVertexAxioms.WeakModule.cTwoSpan`: the subspace `C₂(M)` of a weak module.
* `TauCeti.FormalVertexAxioms.cTwoSpan`: the subspace `C₂(V)` of a formal vertex algebra.

## Main results

* `TauCeti.FormalVertexAxioms.WeakModule.ncoeff_field_apply_mem_cTwoSpan`: `u₍ₙ₎ x ∈ C₂(M)` for
  `n ≤ -2`.
* `TauCeti.FormalVertexAxioms.WeakModule.ncoeff_field_apply_mem_cTwoSpan_left` and
  `TauCeti.FormalVertexAxioms.WeakModule.ncoeff_field_apply_mem_cTwoSpan_right`: for `n ≤ 0`,
  `u₍ₙ₎ x ∈ C₂(M)` as soon as `x ∈ C₂(M)` or `u ∈ C₂(V)`.
* `TauCeti.FormalVertexAxioms.ncoeff_field_apply_sub_negOnePow_smul_mem_cTwoSpan`: skew symmetry
  modulo `C₂(V)`.
* `TauCeti.FormalVertexAxioms.ncoeff_neg_one_field_apply_assoc_mem_cTwoSpan`: associativity of the
  `(-1)`-product modulo `C₂(V)`.
* `TauCeti.FormalVertexAxioms.Hom.map_cTwoSpan_le` and
  `TauCeti.FormalVertexAxioms.WeakModule.Hom.map_cTwoSpan_le`: morphisms of vertex algebras and of
  weak modules preserve `C₂`.

## References

* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9
  (1996), 237–302, §4.4.
* H. Li, *Abelianizing vertex algebras*, Comm. Math. Phys. 259 (2005), 391–411.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset

namespace TauCeti.FormalVertexAxioms

variable {R V W M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup M] [Module R M]

/-! ### Weak modules -/

namespace WeakModule

variable {A : FormalVertexAxioms R V} (B : A.WeakModule M)

/-- The subspace `C₂(M)` of a weak module `M`: the span of all `u₍₋₂₎ x` for states `u ∈ V` and
vectors `x ∈ M`. -/
def cTwoSpan : Submodule R M :=
  Submodule.span R (Set.range fun p : V × M ↦ ((B.field p.1)[[-2]]) p.2)

/-- `C₂(M)` is the span of all `u₍₋₂₎ x`. -/
theorem cTwoSpan_def :
    B.cTwoSpan = Submodule.span R (Set.range fun p : V × M ↦ ((B.field p.1)[[-2]]) p.2) := (rfl)

/-- The generators `u₍₋₂₎ x` lie in `C₂(M)`. -/
@[simp]
theorem ncoeff_neg_two_field_apply_mem_cTwoSpan (u : V) (x : M) :
    ((B.field u)[[-2]]) x ∈ B.cTwoSpan :=
  Submodule.subset_span ⟨(u, x), rfl⟩

/-- `C₂(M)` is the smallest submodule containing every `u₍₋₂₎ x`. -/
theorem cTwoSpan_le_iff {p : Submodule R M} :
    B.cTwoSpan ≤ p ↔ ∀ u x, ((B.field u)[[-2]]) x ∈ p := by
  rw [cTwoSpan, Submodule.span_le, Set.range_subset_iff, Prod.forall]
  rfl

variable [Module ℚ M]

/-- Over a `ℚ`-module, every `u₍ₙ₎ x` with `n ≤ -2` lies in `C₂(M)`. -/
theorem ncoeff_field_apply_mem_cTwoSpan (u : V) (x : M) {n : ℤ} (hn : n ≤ -2) :
    ((B.field u)[[n]]) x ∈ B.cTwoSpan := by
  induction n, hn using Int.leInductionDown generalizing u x with
  | base => exact B.ncoeff_neg_two_field_apply_mem_cTwoSpan u x
  | pred n hn ih =>
    -- `(T u)₍ₙ₎ = -n u₍ₙ₋₁₎` and `-n` is invertible.
    have hn' : ((-n : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : -n ≠ 0)
    have h := ih (A.translation u) (((-n : ℤ) : ℚ)⁻¹ • x)
    rwa [B.ncoeff_field_translation, LinearMap.smul_apply, map_rat_smul,
      ← Int.cast_smul_eq_zsmul ℚ, smul_inv_smul₀ hn'] at h

/-- `C₂(M)` is stable under every mode `u₍ₙ₎` with `n ≤ 0`. -/
theorem ncoeff_field_apply_mem_cTwoSpan_left (u : V) {x : M} (hx : x ∈ B.cTwoSpan) {n : ℤ}
    (hn : n ≤ 0) : ((B.field u)[[n]]) x ∈ B.cTwoSpan := by
  suffices h : B.cTwoSpan ≤ B.cTwoSpan.comap ((B.field u)[[n]]) from h hx
  refine B.cTwoSpan_le_iff.2 fun v y ↦ ?_
  -- `u₍ₙ₎ v₍₋₂₎ y = v₍₋₂₎ u₍ₙ₎ y + ∑ᵢ (n choose i) (u₍ᵢ₎ v)₍ₙ₋₂₋ᵢ₎ y`.
  rw [Submodule.mem_comap,
    sub_eq_iff_eq_add.1 (B.ncoeff_field_comp_apply_sub_eq_finsum u v y n (-2))]
  exact add_mem (finsum_induction (· ∈ B.cTwoSpan) (zero_mem _) (fun _ _ ↦ add_mem) fun i ↦
    zsmul_mem (B.ncoeff_field_apply_mem_cTwoSpan _ _ (by omega)) _)
    (B.ncoeff_neg_two_field_apply_mem_cTwoSpan _ _)

end WeakModule

/-! ### Vertex algebras -/

variable (A : FormalVertexAxioms R V)

/-- Zhu's subspace `C₂(V)` of a formal vertex algebra: the span of all `a₍₋₂₎ b`. -/
def cTwoSpan : Submodule R V :=
  Submodule.span R (Set.range fun p : V × V ↦ ((A.field p.1)[[-2]]) p.2)

/-- `C₂(V)` is the span of all `a₍₋₂₎ b`. -/
theorem cTwoSpan_def :
    A.cTwoSpan = Submodule.span R (Set.range fun p : V × V ↦ ((A.field p.1)[[-2]]) p.2) := (rfl)

/-- `C₂` of the adjoint module is `C₂(V)`. -/
@[simp]
theorem cTwoSpan_adjointWeakModule [HasUniqueDiv V] :
    A.adjointWeakModule.cTwoSpan = A.cTwoSpan := by
  simp [cTwoSpan, WeakModule.cTwoSpan]

/-- The generators `a₍₋₂₎ b` lie in `C₂(V)`. -/
@[simp]
theorem ncoeff_neg_two_field_apply_mem_cTwoSpan (a b : V) :
    ((A.field a)[[-2]]) b ∈ A.cTwoSpan :=
  Submodule.subset_span ⟨(a, b), rfl⟩

/-- `C₂(V)` is the smallest submodule containing every `a₍₋₂₎ b`. -/
theorem cTwoSpan_le_iff {p : Submodule R V} :
    A.cTwoSpan ≤ p ↔ ∀ a b, ((A.field a)[[-2]]) b ∈ p := by
  rw [cTwoSpan, Submodule.span_le, Set.range_subset_iff, Prod.forall]
  rfl

/-- `C₂(V)` contains the translates `T a = a₍₋₂₎|0⟩`. -/
@[simp]
theorem translation_apply_mem_cTwoSpan (a : V) : A.translation a ∈ A.cTwoSpan := by
  rw [A.translation_apply]
  exact A.ncoeff_neg_two_field_apply_mem_cTwoSpan a A.vacuum

/-- For a weak module `M`, `u₍ₙ₎ x ∈ C₂(M)` if `u ∈ C₂(V)` and `n ≤ 0`. -/
theorem WeakModule.ncoeff_field_apply_mem_cTwoSpan_right [Module ℚ M] {A : FormalVertexAxioms R V}
    (B : A.WeakModule M) {u : V} (hu : u ∈ A.cTwoSpan) (x : M) {n : ℤ} (hn : n ≤ 0) :
    ((B.field u)[[n]]) x ∈ B.cTwoSpan := by
  suffices h : A.cTwoSpan ≤ B.cTwoSpan.comap
      (LinearMap.applyₗ x ∘ₗ LinearMap.proj n ∘ₗ VertexOperator.ncoeff ∘ₗ B.field) from h hu
  refine A.cTwoSpan_le_iff.2 fun a b ↦ ?_
  -- Both modes `a₍₋₂₋ᵢ₎` and `b₍ₙ₋₂₋ᵢ₎` in the iterate formula have index at most `-2`.
  simp only [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.applyₗ_apply_apply]
  rw [B.ncoeff_field_ncoeff_apply_apply_eq_finsum]
  exact finsum_induction (· ∈ B.cTwoSpan) (zero_mem _) (fun _ _ ↦ add_mem) fun i ↦
    zsmul_mem (sub_mem (B.ncoeff_field_apply_mem_cTwoSpan _ _ (by omega))
      (zsmul_mem (B.ncoeff_field_apply_mem_cTwoSpan _ _ (by omega)) _)) _

section Rat

variable [Module ℚ V]

/-- Over a `ℚ`-module, every `a₍ₙ₎ b` with `n ≤ -2` lies in `C₂(V)`. -/
theorem ncoeff_field_apply_mem_cTwoSpan (a b : V) {n : ℤ} (hn : n ≤ -2) :
    ((A.field a)[[n]]) b ∈ A.cTwoSpan := by
  have : HasUniqueDiv V := .of_module_rat V
  simpa using A.adjointWeakModule.ncoeff_field_apply_mem_cTwoSpan a b hn

/-- `C₂(V)` is stable under every mode `a₍ₙ₎` with `n ≤ 0`. -/
theorem ncoeff_field_apply_mem_cTwoSpan_left (a : V) {b : V} (hb : b ∈ A.cTwoSpan) {n : ℤ}
    (hn : n ≤ 0) : ((A.field a)[[n]]) b ∈ A.cTwoSpan := by
  have : HasUniqueDiv V := .of_module_rat V
  simpa using A.adjointWeakModule.ncoeff_field_apply_mem_cTwoSpan_left a (by simpa using hb) hn

/-- If `a ∈ C₂(V)` and `n ≤ 0`, then `a₍ₙ₎ b ∈ C₂(V)`. -/
theorem ncoeff_field_apply_mem_cTwoSpan_right {a : V} (ha : a ∈ A.cTwoSpan) (b : V) {n : ℤ}
    (hn : n ≤ 0) : ((A.field a)[[n]]) b ∈ A.cTwoSpan := by
  have : HasUniqueDiv V := .of_module_rat V
  simpa using A.adjointWeakModule.ncoeff_field_apply_mem_cTwoSpan_right ha b hn

/-- **Skew symmetry modulo `C₂(V)`**: `a₍ₙ₎ b ≡ (-1)ⁿ⁺¹ b₍ₙ₎ a` for every `n : ℤ`. -/
theorem ncoeff_field_apply_sub_negOnePow_smul_mem_cTwoSpan (a b : V) (n : ℤ) :
    ((A.field a)[[n]]) b - (n + 1).negOnePow • ((A.field b)[[n]]) a ∈ A.cTwoSpan := by
  have : HasUniqueDiv V := .of_module_rat V
  obtain ⟨P, hP⟩ := (A.field b).exists_forall_ncoeff_apply_eq_zero a
  rw [A.ncoeff_field_apply_eq_sum_ncoeff_field_apply_vacuum a b n ((P - n).toNat + 1)
    fun k hk ↦ hP k (by omega), sum_range_succ']
  simp only [Nat.cast_zero, add_zero, neg_zero, zero_sub, ncoeff_neg_one_field_apply_vacuum,
    add_sub_cancel_right, Units.smul_def]
  exact sum_mem fun s _ ↦
    zsmul_mem (A.ncoeff_field_apply_mem_cTwoSpan _ _ (by push_cast; omega)) _

/-- The `(-1)`-product is commutative modulo `C₂(V)`. -/
theorem ncoeff_neg_one_field_apply_comm_mem_cTwoSpan (a b : V) :
    ((A.field a)[[-1]]) b - ((A.field b)[[-1]]) a ∈ A.cTwoSpan := by
  simpa using A.ncoeff_field_apply_sub_negOnePow_smul_mem_cTwoSpan a b (-1)

/-- The zero product is alternating modulo `C₂(V)`: `a₍₀₎ a ∈ C₂(V)`. -/
theorem ncoeff_zero_field_apply_self_mem_cTwoSpan (a : V) :
    ((A.field a)[[0]]) a ∈ A.cTwoSpan := by
  -- Write `a = b + b`: skew symmetry puts `b₍₀₎ b + b₍₀₎ b` in `C₂(V)`.
  obtain ⟨b, rfl⟩ : ∃ b, a = b + b := ⟨(2 : ℚ)⁻¹ • a, by rw [← add_smul]; norm_num⟩
  have h : ((A.field b)[[0]]) b + ((A.field b)[[0]]) b ∈ A.cTwoSpan := by
    simpa using A.ncoeff_field_apply_sub_negOnePow_smul_mem_cTwoSpan b b 0
  simpa using add_mem h h

/-- The `(-1)`-product is associative modulo `C₂(V)`. -/
theorem ncoeff_neg_one_field_apply_assoc_mem_cTwoSpan (a b c : V) :
    ((A.field (((A.field a)[[-1]]) b))[[-1]]) c -
      ((A.field a)[[-1]]) (((A.field b)[[-1]]) c) ∈ A.cTwoSpan := by
  have : HasUniqueDiv V := .of_module_rat V
  obtain ⟨P, hP⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero c
  obtain ⟨Q, hQ⟩ := (A.field b).exists_forall_ncoeff_apply_eq_zero c
  rw [A.ncoeff_field_ncoeff_apply_apply_eq_sum a b c (-1) (-1) (K := P + Q + 1 + 1)
    (fun j hj ↦ hP j (by omega)) (fun j hj ↦ hQ _ (by omega)), sum_range_succ', add_sub_assoc]
  -- Only the summand `a₍₋₁₎ (b₍₋₁₎ c)` has a mode of index greater than `-2` on the outside.
  refine add_mem (sum_mem fun j _ ↦ zsmul_mem (zsmul_mem (sub_mem
    (A.ncoeff_field_apply_mem_cTwoSpan _ _ (by push_cast; omega)) ?_) _) _) ?_
  · rw [Units.smul_def]
    exact zsmul_mem (A.ncoeff_field_apply_mem_cTwoSpan _ _ (by push_cast; omega)) _
  · simp

end Rat

/-! ### Morphisms -/

namespace Hom

variable {A} {B : FormalVertexAxioms R W}

/-- A morphism of vertex algebras maps `C₂(V)` into `C₂(W)`. -/
theorem map_cTwoSpan_le (f : A.Hom B) : A.cTwoSpan.map (f : V →ₗ[R] W) ≤ B.cTwoSpan :=
  Submodule.map_le_iff_le_comap.2 <| A.cTwoSpan_le_iff.2 fun a b ↦ by simp

/-- A surjective morphism of vertex algebras maps `C₂(V)` onto `C₂(W)`. -/
theorem map_cTwoSpan_of_surjective (f : A.Hom B) (hf : Function.Surjective f) :
    A.cTwoSpan.map (f : V →ₗ[R] W) = B.cTwoSpan := by
  refine f.map_cTwoSpan_le.antisymm (B.cTwoSpan_le_iff.2 fun a b ↦ ?_)
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨b, rfl⟩ := hf b
  exact ⟨_, A.ncoeff_neg_two_field_apply_mem_cTwoSpan a b, by simp⟩

end Hom

namespace WeakModule.Hom

variable {A} {N : Type*} [AddCommGroup N] [Module R N] {B : A.WeakModule M} {C : A.WeakModule N}

/-- A morphism of weak modules maps `C₂(M)` into `C₂(N)`. -/
theorem map_cTwoSpan_le (f : Hom B C) : B.cTwoSpan.map (f : M →ₗ[R] N) ≤ C.cTwoSpan :=
  Submodule.map_le_iff_le_comap.2 <| B.cTwoSpan_le_iff.2 fun u x ↦ by simp

/-- A surjective morphism of weak modules maps `C₂(M)` onto `C₂(N)`. -/
theorem map_cTwoSpan_of_surjective (f : Hom B C) (hf : Function.Surjective f) :
    B.cTwoSpan.map (f : M →ₗ[R] N) = C.cTwoSpan := by
  refine f.map_cTwoSpan_le.antisymm (C.cTwoSpan_le_iff.2 fun u x ↦ ?_)
  obtain ⟨x, rfl⟩ := hf x
  exact ⟨_, B.ncoeff_neg_two_field_apply_mem_cTwoSpan u x, by simp⟩

end WeakModule.Hom

end TauCeti.FormalVertexAxioms
