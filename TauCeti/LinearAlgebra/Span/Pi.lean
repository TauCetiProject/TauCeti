/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Spanning by lifts of coordinate vectors

In a module with an injective evaluation map to a finite product, it suffices to lift
one-coordinate families to turn coordinatewise span membership into global span membership.

For a singleton index type, a family of vectors spans the product exactly when its coordinates span
the factor (`Submodule.span_range_eq_top_iff_of_unique`).

A ring homomorphism `f : A → B` carries vectors that span `A ^ ι` to vectors that span `B ^ ι`
(`Submodule.span_range_ringHom_comp_eq_top`).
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

/-- For a singleton index type `ι`, a family of vectors `v k : ι → M` spans `ι → M` exactly when
the family of their coordinates spans `M`. -/
theorem Submodule.span_range_eq_top_iff_of_unique {R M ι κ : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Unique ι] {v : κ → ι → M} :
    span R (Set.range v) = ⊤ ↔ span R (Set.range fun k ↦ v k default) = ⊤ := by
  rw [← Submodule.map_eq_top_iff (e := LinearEquiv.funUnique ι R M), map_span, ← Set.range_comp]
  simp [Function.comp_def]

/-- If vectors `v k` span `ι → A`, for a finite type `ι`, then their images under a ring
homomorphism `f : A → B` span `ι → B`. -/
theorem Submodule.span_range_ringHom_comp_eq_top {A B F ι κ : Type*} [Semiring A] [Semiring B]
    [FunLike F A B] [RingHomClass F A B] [Finite ι] (f : F) {v : κ → ι → A}
    (hv : span A (Set.range v) = ⊤) : span B (Set.range fun k ↦ f ∘ v k) = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  let F := (f : A →+* B).toSemilinearMap.compLeftSemilinear ι
  have hFv (w : ι → A) : F w = f ∘ w := by ext; simp [F]
  have hF : ⊤ ≤ (span B (Set.range fun k ↦ f ∘ v k)).comap F := by
    rw [← hv, span_le]
    rintro _ ⟨k, rfl⟩
    exact subset_span ⟨k, (hFv _).symm⟩
  -- the span contains the standard basis
  rw [← top_le_iff, ← (Pi.basisFun B ι).span_eq, span_le]
  rintro _ ⟨i, rfl⟩
  have hi : F (Pi.single i 1) = Pi.basisFun B ι i := by
    ext j
    simp [F, Pi.single_apply]
  exact hi ▸ hF (mem_top (x := Pi.single i 1))
