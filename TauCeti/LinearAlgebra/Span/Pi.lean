/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Opposite
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Spanning by lifts of coordinate vectors

In a module with an injective evaluation map to a finite product, it suffices to lift
one-coordinate families to turn coordinatewise span membership into global span membership.

For a singleton index type, a family of vectors spans the product exactly when its coordinates span
the factor (`Submodule.span_range_eq_top_iff_of_unique`).

For an index type with at most one element, the functions with values in a cyclic module form a
cyclic module (`Module.IsPrincipal.pi_of_subsingleton`).

For a finite type `ι`, a ring homomorphism `f : A → B` carries vectors that span `A ^ ι` to vectors
that span `B ^ ι` (`Submodule.span_range_comp_eq_top`).

For a finite type `ι`, the vectors with one nonzero coordinate, taken from a family spanning a
submodule `Wᵢ` of that factor, span the product of the `Wᵢ` (`Submodule.span_range_single_eq_pi`).

If a family in a right module is a combination of rows `b t : ι → A`, then it is a combination of
any finite family of rows whose left span contains the `b t`
(`TauCeti.exists_forall_eq_sum_op_smul_of_mem_span`).
-/

public section

open Submodule

/-- Suppose `E` embeds a module into a finite product and every one-coordinate family
with value in `S i` at coordinate `i` lifts to an element of `T`. Then an element whose
coordinates belong to the spans of the corresponding `S i` belongs to the span of `T`. -/
theorem LinearMap.mem_span_of_forall_apply_mem_span {R M ι : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [DecidableEq ι] [Finite ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (E : M →ₗ[R] (i : ι) → V i) (hE : Function.Injective E)
    {T : Set M} {S : (i : ι) → Set (V i)}
    (hlift : ∀ i v, v ∈ S i → Pi.single i v ∈ E '' T)
    {x : M} (hx : ∀ i, E x i ∈ span R (S i)) : x ∈ span R T := by
  have hle : Submodule.pi Set.univ (fun i ↦ span R (S i)) ≤ (span R T).map E := by
    rw [← iSup_map_single, iSup_le_iff, map_span]
    intro i
    rw [map_span, span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact subset_span (hlift i v hv)
  rw [← comap_map_eq_of_injective hE (span R T)]
  exact hle (mem_pi.mpr fun i _ ↦ hx i)

/-- Functions on an index type with at most one element, valued in a cyclic module, form a cyclic
module. -/
instance Module.IsPrincipal.pi_of_subsingleton {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Module.IsPrincipal R M] [Subsingleton ι] : Module.IsPrincipal R (ι → M) := by
  refine .of_surjective (LinearMap.pi fun _ ↦ LinearMap.id : M →ₗ[R] ι → M) fun v ↦ ?_
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  · exact ⟨v i, funext fun j ↦ by simp [Subsingleton.elim j i]⟩

/-- For a singleton index type `ι`, a family of vectors `v k : ι → M` spans `ι → M` exactly when
the family of their coordinates spans `M`. -/
theorem Submodule.span_range_eq_top_iff_of_unique {R M ι κ : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Unique ι] {v : κ → ι → M} :
    span R (Set.range v) = ⊤ ↔ span R (Set.range fun k ↦ v k default) = ⊤ := by
  rw [← Submodule.map_eq_top_iff (e := LinearEquiv.funUnique ι R M), map_span, ← Set.range_comp]
  simp [Function.comp_def]

/-- If vectors `v k` span `ι → A`, for a finite type `ι`, then their images under a ring
homomorphism `f : A → B` span `ι → B`. -/
theorem Submodule.span_range_comp_eq_top {A B F ι κ : Type*} [Semiring A] [Semiring B]
    [FunLike F A B] [RingHomClass F A B] [Finite ι] (f : F) {v : κ → ι → A}
    (hv : span A (Set.range v) = ⊤) : span B (Set.range fun k ↦ f ∘ v k) = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  let F := (f : A →+* B).toSemilinearMap.compLeftSemilinear ι
  have hF : (fun k ↦ f ∘ v k) = F ∘ v := by ext; simp [F]
  rw [hF, ← span_range_eq_span_range_comp_of_span_eq_top (S := B) hv F, ← top_le_iff,
    ← (Pi.basisFun B ι).span_eq, span_le]
  -- the image of `F` contains the standard basis
  rintro _ ⟨i, rfl⟩
  refine subset_span ⟨Pi.single i 1, ?_⟩
  ext j
  simp [F, Pi.single_apply]

/-- For a finite type `ι` and families `g i` of vectors in the factors `V i`, the vectors with one
nonzero coordinate, equal to a member of `g i` in the factor `i`, span the product of the spans of
the `g i`. -/
theorem Submodule.span_range_single_eq_pi {R ι G : Type*} {V : ι → Type*} [Semiring R]
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] [Finite ι] [DecidableEq ι]
    (g : ∀ i, G → V i) :
    span R (Set.range fun p : G × ι ↦ Pi.single p.2 (g p.2 p.1)) =
      Submodule.pi Set.univ fun i ↦ span R (Set.range (g i)) := by
  rw [← iSup_map_single]
  simp only [map_span, ← Set.range_comp, ← span_iUnion]
  congr 1
  exact Set.ext fun _ ↦ ⟨fun ⟨p, hp⟩ ↦ Set.mem_iUnion.mpr ⟨p.2, p.1, hp⟩,
    fun h ↦ let ⟨i, a, ha⟩ := Set.mem_iUnion.mp h; ⟨(a, i), ha⟩⟩

open MulOpposite in
/-- Let `x j = ∑ t, y t · b t j` in a right module `N`, where every row `b t` lies in the left span
of finitely many rows `k s`. Then `x j = ∑ s, z s · k s j` for some `z s ∈ N`. -/
theorem TauCeti.exists_forall_eq_sum_op_smul_of_mem_span {A N ι κ τ : Type*} [Semiring A]
    [AddCommMonoid N] [Module Aᵐᵒᵖ N] [Fintype κ] [Fintype τ] {k : κ → ι → A} {b : τ → ι → A}
    {x : ι → N} {y : τ → N} (hx : ∀ j, x j = ∑ t, op (b t j) • y t)
    (hb : ∀ t, b t ∈ Submodule.span A (Set.range k)) :
    ∃ z : κ → N, ∀ j, x j = ∑ s, op (k s j) • z s := by
  choose d hd using fun t ↦ (Submodule.mem_span_range_iff_exists_fun A).mp (hb t)
  refine ⟨fun s ↦ ∑ t, op (d t s) • y t, fun j ↦ ?_⟩
  have hbd (t : τ) : b t j = ∑ s, d t s * k s j := by simp [← hd t]
  simp only [hx, hbd, Finset.op_sum, op_mul, Finset.sum_smul, mul_smul, Finset.smul_sum]
  exact Finset.sum_comm
