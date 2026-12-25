/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Analysis.CStarAlgebra.Hom
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star
import TauCeti.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.Normed.Operator.ContinuousRightInverse

/-!
# Exactness of `C₀(X, -)` on C⋆-algebras

For a topological space `X`, postcomposition with star homomorphisms makes `C₀(X, A)` a functor of
the C⋆-algebra `A`. This file proves that it is exact: it preserves exact sequences `A → B → C`
(`ZeroAtInftyContinuousMap.exact_compLeftNonUnitalStarAlgHom`), and in particular surjections
(`ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_surjective`). So an extension
`0 → J → A → Q → 0` of C⋆-algebras gives an extension `0 → C₀(X, J) → C₀(X, A) → C₀(X, Q) → 0`; for
`X = (0, 1]` and `X = (0, 1)` these are the extensions of cones and of suspensions.

No condition on `X` is needed: a function `f` is lifted through a homomorphism to `s ∘ f`, where `s`
is a continuous right inverse of the homomorphism on its range, given by the Bartle–Graves theorem
`ContinuousLinearMap.exists_continuous_rightInverse`.

## References

* R. G. Bartle and L. M. Graves, *Mappings between function spaces*, Transactions of the American
  Mathematical Society 72 (1952), 400–413.
-/

public section

open scoped CStarAlgebra ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable (X : Type*) [TopologicalSpace X] {A B C : Type*} [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] {φ : A →⋆ₙₐ[ℂ] B} {ψ : B →⋆ₙₐ[ℂ] C}

/-- **Exactness of `C₀(X, -)`.** If a sequence `A → B → C` of star homomorphisms of C⋆-algebras is
exact at `B`, then `C₀(X, A) → C₀(X, B) → C₀(X, C)` is exact at `C₀(X, B)`. -/
theorem exact_compLeftNonUnitalStarAlgHom (h : Function.Exact φ ψ) :
    Function.Exact (compLeftNonUnitalStarAlgHom X φ (map_continuous φ))
      (compLeftNonUnitalStarAlgHom X ψ (map_continuous ψ)) := fun f ↦ by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · -- `φ` is a surjection onto the Banach space `ker ψ`, where it has a continuous right inverse.
    let S : B →L[ℝ] C := ψ.toContinuousLinearMap.restrictScalars ℝ
    let T : A →L[ℝ] S.ker := (φ.toContinuousLinearMap.restrictScalars ℝ).codRestrict S.ker
      fun a ↦ by simpa [S] using h.apply_apply_eq_zero a
    have hT (a : A) : (T a : B) = φ a := by simp [T]
    obtain ⟨s, hs, hs0, hsT⟩ := T.exists_continuous_rightInverse fun y ↦
      ((h y).1 (by simpa [S] using y.property)).imp fun a ha ↦ Subtype.ext ((hT a).trans ha)
    have hfS (x : X) : f x ∈ S.ker := by simpa [S] using DFunLike.congr_fun hf x
    let g : C(X, S.ker) := ⟨fun x ↦ ⟨f x, hfS x⟩, (map_continuous f).subtype_mk _⟩
    have hg : Filter.Tendsto g (Filter.cocompact X) (nhds 0) :=
      tendsto_subtype_rng.2 (zero_at_infty f)
    refine ⟨⟨⟨fun x ↦ s (g x), hs.comp g.continuous⟩, ?_⟩, ext fun x ↦ ?_⟩
    · simpa [hs0, Function.comp_def] using (hs.tendsto 0).comp hg
    · simpa [hT, g] using congrArg Subtype.val (hsT (g x))
  · rintro ⟨g, rfl⟩
    ext x
    simpa using h.apply_apply_eq_zero (g x)

/-- **Lifting functions vanishing at infinity.** For a surjective star homomorphism `φ : A → B` of
C⋆-algebras, every function in `C₀(X, B)` is `φ ∘ f` for some `f` in `C₀(X, A)`. -/
theorem compLeftNonUnitalStarAlgHom_surjective (hφ : Function.Surjective φ) :
    Function.Surjective (compLeftNonUnitalStarAlgHom X φ (map_continuous φ)) := fun f ↦
  (exact_compLeftNonUnitalStarAlgHom X (ψ := (0 : B →⋆ₙₐ[ℂ] B))
    (fun y ↦ ⟨fun _ ↦ hφ y, fun _ ↦ rfl⟩) f).1 (by ext; simp)

end ZeroAtInftyContinuousMap
