/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.InfimalConvolution

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.Conjugate.Sum.Basic
import TauCeti.Analysis.Convex.FenchelRockafellar.Intrinsic
import TauCeti.Analysis.Convex.Subdifferential.Basic

/-!
# The conjugate of a sum under the relative-interior qualification

Let `f` and `g` be extended-real functions with convex real epigraphs on a finite-dimensional
space. If the relative interiors `intrinsicInterior ℝ` of their effective domains `{x | f x ≠ ⊤}`
and `{x | g x ≠ ⊤}` meet, then the Fenchel conjugate of `f + g` is the infimal convolution
`f⋆ □ g⋆` of the conjugates, and at every `u` the infimum `⨅ v, f⋆ v + g⋆ (u - v)` is attained,
trivially so where its value is `⊤`. Neither function needs to be continuous anywhere, nor lower
semicontinuous, and there is no hypothesis on the value `⊥`.

More generally, let `A` be a continuous linear map into a finite-dimensional space and let some
point of the relative interior of the domain of `f` be mapped by `A` into the relative interior of
the domain of `g`. Then the conjugate of `f + g ∘ A` at every `u` is `f⋆ (u - v ∘ A) + g⋆ v` for
some `v`. This is Fenchel–Rockafellar duality for `f - u` and `g`, which has the same
relative-interior qualification since `f - u` and `f` have the same domain.

## Main results

* `TauCeti.exists_fenchelConjugate_topDualPairing_flip_add_comp_eq_of_intrinsicInterior` and
  `TauCeti.exists_fenchelConjugate_add_comp_eq_of_intrinsicInterior`: the conjugate of `f + g ∘ A`,
  for the evaluation pairing and for the inner product.
* `TauCeti.fenchelConjugate_topDualPairing_flip_add_of_intrinsicInterior` and
  `TauCeti.fenchelConjugate_add_of_intrinsicInterior`: **the conjugate of a sum** is the infimal
  convolution of the conjugates, with attainment, for the evaluation pairing and for the inner
  product.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms II*,
  Grundlehren 306, Springer, 1993, Chapter X, Theorem 2.3.2, p. 62.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Theorem 16.4.
-/

public section

namespace TauCeti

open Set

section Comp

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The conjugate of `f + g ∘ A` under the relative-interior qualification**, for the evaluation
pairing. Let `f : E → EReal` and `g : F → EReal` have convex real epigraphs, with `F` a
finite-dimensional real normed space, and let `A : E →L[ℝ] F`. If some `x₀` in the relative
interior of the effective domain of `f` has `A x₀` in the relative interior of the effective domain
of `g`, then for every `u` some `v` satisfies `(f + g ∘ A)⋆ u = f⋆ (u - v ∘ A) + g⋆ v`. -/
theorem exists_fenchelConjugate_topDualPairing_flip_add_comp_eq_of_intrinsicInterior
    {f : E → EReal} {g : F → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2}) (A : E →L[ℝ] F)
    (hri : ∃ x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A x₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤})
    (u : StrongDual ℝ E) :
    ∃ v : StrongDual ℝ F, fenchelConjugate (topDualPairing ℝ E).flip (f + g ∘ A) u =
      fenchelConjugate (topDualPairing ℝ E).flip f (u - v.comp A) +
        fenchelConjugate (topDualPairing ℝ F).flip g v := by
  -- Apply duality to the tilted function `f - u`, which has the domain of `f`.
  obtain ⟨v, hv⟩ :=
    exists_iInf_add_eq_neg_fenchelConjugate_topDualPairing_flip_sub_of_intrinsicInterior
      (f := fun x ↦ f x + ((topDualPairing ℝ E).flip x (-u) : EReal))
      (by simpa using (convex_epigraph_add_affine_iff (topDualPairing ℝ E).flip (-u) 0).2 hf) hg A
      (by simpa only [ne_eq, EReal.add_coe_eq_top_iff] using hri)
  obtain ⟨x₀, hx₀, hAx₀⟩ := hri
  exact ⟨v, fenchelConjugate_add_comp_eq_of_iInf_add_eq ⟨x₀, intrinsicInterior_subset hx₀⟩
    ⟨A x₀, intrinsicInterior_subset hAx₀⟩ hv⟩

end Comp

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The conjugate of a sum under the relative-interior qualification**, for the evaluation
pairing. Let `f g : E → EReal` have convex real epigraphs on a finite-dimensional real normed
space. If the relative interiors of their effective domains meet, then the conjugate of `f + g` is
the infimal convolution of the conjugates of `f` and `g`, and the infimum defining the latter is
attained at every `u`. -/
theorem fenchelConjugate_topDualPairing_flip_add_of_intrinsicInterior {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hri : (intrinsicInterior ℝ {x | f x ≠ ⊤} ∩ intrinsicInterior ℝ {x | g x ≠ ⊤}).Nonempty) :
    fenchelConjugate (topDualPairing ℝ E).flip (f + g) =
        infConv (fenchelConjugate (topDualPairing ℝ E).flip f)
          (fenchelConjugate (topDualPairing ℝ E).flip g) ∧
      ∀ u, ∃ v, fenchelConjugate (topDualPairing ℝ E).flip (f + g) u =
        fenchelConjugate (topDualPairing ℝ E).flip f v +
          fenchelConjugate (topDualPairing ℝ E).flip g (u - v) := by
  obtain ⟨x₀, hf₀, hg₀⟩ := hri
  have hex (u : StrongDual ℝ E) :
      ∃ v, fenchelConjugate (topDualPairing ℝ E).flip (f + g) u =
        fenchelConjugate (topDualPairing ℝ E).flip f v +
          fenchelConjugate (topDualPairing ℝ E).flip g (u - v) := by
    obtain ⟨v, hv⟩ := exists_fenchelConjugate_topDualPairing_flip_add_comp_eq_of_intrinsicInterior
      hf hg (ContinuousLinearMap.id ℝ E) ⟨x₀, hf₀, hg₀⟩ u
    refine ⟨u - v, ?_⟩
    simpa only [ContinuousLinearMap.coe_id', Function.comp_id, ContinuousLinearMap.comp_id,
      sub_sub_cancel] using hv
  exact ⟨fenchelConjugate_add_eq_infConv_of_forall_exists _ ⟨x₀, intrinsicInterior_subset hf₀⟩
    ⟨x₀, intrinsicInterior_subset hg₀⟩ hex, hex⟩

end Normed

section InnerProductComp

open ContinuousLinearMap InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The conjugate of `f + g ∘ A` under the relative-interior qualification.** Let
`f : E → EReal` and `g : F → EReal` have convex real epigraphs, with `E` a real Hilbert space and
`F` a finite-dimensional real inner product space, and let `A : E →L[ℝ] F`. If some `x₀` in the
relative interior of the effective domain of `f` has `A x₀` in the relative interior of the
effective domain of `g`, then for every `u` some `v` satisfies
`(f + g ∘ A)⋆ u = f⋆ (u - A† v) + g⋆ v`. -/
theorem exists_fenchelConjugate_add_comp_eq_of_intrinsicInterior {f : E → EReal} {g : F → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F)
    (hri : ∃ x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A x₀ ∈ intrinsicInterior ℝ {y | g y ≠ ⊤})
    (u : E) :
    ∃ v : F, fenchelConjugate (innerₗ E) (f + g ∘ A) u =
      fenchelConjugate (innerₗ E) f (u - adjoint A v) + fenchelConjugate (innerₗ F) g v := by
  obtain ⟨φ, hφ⟩ := exists_fenchelConjugate_topDualPairing_flip_add_comp_eq_of_intrinsicInterior
    hf hg A hri (innerSL ℝ u)
  obtain ⟨v, rfl⟩ : ∃ v, innerSL ℝ v = φ := ⟨(toDual ℝ F).symm φ, by ext; simp⟩
  refine ⟨v, ?_⟩
  rw [← fenchelConjugate_topDualPairing_flip_innerSL, hφ,
    ← fenchelConjugate_topDualPairing_flip_innerSL, ← fenchelConjugate_topDualPairing_flip_innerSL,
    map_sub, ← innerSL_apply_comp]

end InnerProductComp

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The conjugate of a sum under the relative-interior qualification.** Let `f g : E → EReal`
have convex real epigraphs on a finite-dimensional real inner product space. If the relative
interiors of their effective domains meet, then the conjugate of `f + g` for the inner product is
the infimal convolution of the conjugates of `f` and `g`, and the infimum defining the latter is
attained at every `u`. -/
theorem fenchelConjugate_add_of_intrinsicInterior {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hri : (intrinsicInterior ℝ {x | f x ≠ ⊤} ∩ intrinsicInterior ℝ {x | g x ≠ ⊤}).Nonempty) :
    fenchelConjugate (innerₗ E) (f + g) =
        infConv (fenchelConjugate (innerₗ E) f) (fenchelConjugate (innerₗ E) g) ∧
      ∀ u, ∃ v, fenchelConjugate (innerₗ E) (f + g) u =
        fenchelConjugate (innerₗ E) f v + fenchelConjugate (innerₗ E) g (u - v) := by
  obtain ⟨x₀, hf₀, hg₀⟩ := hri
  have hex (u : E) : ∃ v, fenchelConjugate (innerₗ E) (f + g) u =
      fenchelConjugate (innerₗ E) f v + fenchelConjugate (innerₗ E) g (u - v) := by
    obtain ⟨v, hv⟩ := exists_fenchelConjugate_add_comp_eq_of_intrinsicInterior hf hg
      (ContinuousLinearMap.id ℝ E) ⟨x₀, hf₀, hg₀⟩ u
    refine ⟨u - v, ?_⟩
    simpa using hv
  exact ⟨fenchelConjugate_add_eq_infConv_of_forall_exists _ ⟨x₀, intrinsicInterior_subset hf₀⟩
    ⟨x₀, intrinsicInterior_subset hg₀⟩ hex, hex⟩

end InnerProduct

end TauCeti
