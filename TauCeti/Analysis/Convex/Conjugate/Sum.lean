/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.FenchelRockafellar
public import TauCeti.Analysis.Convex.InfimalConvolution

import TauCeti.Analysis.Convex.Conjugate.InnerProduct
import TauCeti.Analysis.Convex.FenchelRockafellar.Intrinsic
import TauCeti.Analysis.InnerProductSpace.Adjoint.Functional

/-!
# The conjugate of a sum

For extended-real functions `f` and `g`, the Fenchel conjugate of `f + g` lies below the infimal
convolution `f⋆ □ g⋆` of the conjugates as soon as neither `f` nor `g` is identically `⊤`; this
needs no convexity and holds for every pairing. If `f` and `g` are convex and `g` is finite and
continuous at a point where `f` is not `⊤`, the two are equal, and at every `u` the infimum
`⨅ v, f⋆ v + g⋆ (u - v)` is attained, trivially so where its value is `⊤`. More generally, for a
continuous linear map `A`, the conjugate of `f + g ∘ A` at every `u` equals
`f⋆ (u - v ∘ A) + g⋆ v` for some `v`.

The same conclusions hold under the relative-interior qualification, when the target of `A` is
finite-dimensional: for `f + g ∘ A`, when some `x₀` in the relative interior `intrinsicInterior ℝ`
of the effective domain of `f` has `A x₀` in the relative interior of the effective domain of `g`;
and for `f + g` on a finite-dimensional normed space, when the relative interiors of the two
effective domains meet. Both are also stated on inner product spaces, with conjugates for the inner
product; there `v ∘ A` becomes the adjoint `A† v`.

The equality is Fenchel–Rockafellar duality for `f - u` and `g`: the primal value is
`-(f + g ∘ A)⋆ u`, and the dual objective at `v` is `-(f⋆ (u - v ∘ A) + g⋆ v)`.

## Main results

* `TauCeti.fenchelConjugate_add_le_add`, `TauCeti.fenchelConjugate_add_le_infConv`: the conjugate
  of a sum is at most the infimal convolution of the conjugates, for every pairing.
* `TauCeti.fenchelConjugate_add_eq_infConv_of_forall_exists`: the two are equal when every value of
  the conjugate of the sum is of the form `f⋆ v + g⋆ (u - v)`.
* `TauCeti.exists_fenchelConjugate_add_comp_eq_of_continuousAt`: the conjugate of `f + g ∘ A`
  under a continuity qualification.
* `TauCeti.fenchelConjugate_add_of_continuousAt`: **the conjugate of a sum** under a continuity
  qualification is the infimal convolution of the conjugates, with attainment.
* `Convex.exists_fenchelConjugate_add_comp_eq_of_intrinsicInterior` and
  `Convex.exists_fenchelConjugate_innerₗ_add_comp_eq_of_intrinsicInterior`: the conjugate of
  `f + g ∘ A` under the relative-interior qualification, for the evaluation pairings and for the
  inner products.
* `Convex.fenchelConjugate_topDualPairing_flip_add_of_intrinsicInterior` and
  `Convex.fenchelConjugate_add_of_intrinsicInterior`: **the conjugate of a sum** under the
  relative-interior qualification, on a finite-dimensional normed space for the evaluation pairing
  and on a finite-dimensional inner product space for the inner product.

## References

* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms II*,
  Springer, 1993, Chapter X, Theorem 2.3.2, p. 62.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Proposition 15.2, p. 247.
-/

public section

namespace TauCeti

open Topology

/-! ### The inequality, for every pairing -/

section Pairing

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The conjugate of `f + g` at `y + z` is at most `f⋆ y + g⋆ z`, provided neither `f` nor `g` is
identically `⊤`. -/
theorem fenchelConjugate_add_le_add [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {f g : E → EReal} (hf : ∃ x, f x ≠ ⊤) (hg : ∃ x, g x ≠ ⊤) (y z : F) :
    fenchelConjugate B (f + g) (y + z) ≤ fenchelConjugate B f y + fenchelConjugate B g z := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have hfy : fenchelConjugate B f y ≠ ⊥ := fenchelConjugate_ne_bot B ha y
  have hgz : fenchelConjugate B g z ≠ ⊥ := fenchelConjugate_ne_bot B hb z
  -- If one of the functions takes the value `⊥`, the right-hand side is `⊤`.
  by_cases hfb : ∃ x, f x = ⊥
  · obtain ⟨x, hx⟩ := hfb
    simp [fenchelConjugate_eq_top_of_eq_bot B hx, EReal.top_add_of_ne_bot hgz]
  by_cases hgb : ∃ x, g x = ⊥
  · obtain ⟨x, hx⟩ := hgb
    simp [fenchelConjugate_eq_top_of_eq_bot B hx, EReal.add_top_of_ne_bot hfy]
  push Not at hfb hgb
  refine fenchelConjugate_le B fun x => ?_
  rw [map_add, EReal.coe_add, Pi.add_apply,
    EReal.add_sub_add_comm (.inl (hfb x)) (.inr (hgb x))]
  exact add_le_add (sub_le_fenchelConjugate B f x y) (sub_le_fenchelConjugate B g x z)

/-- The conjugate of a sum is at most the infimal convolution of the conjugates, provided neither
function is identically `⊤`. -/
theorem fenchelConjugate_add_le_infConv [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {f g : E → EReal} (hf : ∃ x, f x ≠ ⊤) (hg : ∃ x, g x ≠ ⊤) :
    fenchelConjugate B (f + g) ≤ infConv (fenchelConjugate B f) (fenchelConjugate B g) :=
  fun u => le_infConv_iff.2 fun v => by
    simpa using fenchelConjugate_add_le_add B hf hg v (u - v)

/-- If at every `u` the conjugate of the sum is `f⋆ v + g⋆ (u - v)` for some `v`, then the conjugate
of the sum is the infimal convolution of the conjugates. -/
theorem fenchelConjugate_add_eq_infConv_of_forall_exists [AddCommGroup F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f g : E → EReal}
    (h : ∀ u, ∃ v, fenchelConjugate B (f + g) u =
      fenchelConjugate B f v + fenchelConjugate B g (u - v)) :
    fenchelConjugate B (f + g) = infConv (fenchelConjugate B f) (fenchelConjugate B g) := by
  refine le_antisymm (fun u => ?_) fun u => ?_
  · obtain ⟨v, hv⟩ := h u
    -- If `f` or `g` is identically `⊤`, its conjugate is `⊥`, and so is the value `hv`.
    by_cases hf : ∃ x, f x ≠ ⊤
    · by_cases hg : ∃ x, g x ≠ ⊤
      · exact fenchelConjugate_add_le_infConv B hf hg u
      · push Not at hg
        simp [hv, (fenchelConjugate_eq_bot_iff B).2 hg]
    · push Not at hf
      simp [hv, (fenchelConjugate_eq_bot_iff B).2 hf]
  · obtain ⟨v, hv⟩ := h u
    exact hv ▸ infConv_le_add_sub _ _ u v

end Pairing

/-! ### Equality from a dual solution -/

section DualSolution

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- If neither `f` nor `g` is identically `⊤`, the conjugate of `f + g ∘ A` at `u` is
`f⋆ (u - v ∘ A) + g⋆ v` when the Fenchel–Rockafellar problem for the tilted function `f - u` and
`g` has its primal value equal to the dual objective at `v`: the primal value is
`-(f + g ∘ A)⋆ u`, and the dual objective at `v` is `-(f⋆ (u - v ∘ A) + g⋆ v)`. -/
private lemma fenchelConjugate_add_comp_eq_of_iInf_eq {f : E → EReal} {g : F → EReal}
    {A : E →L[ℝ] F} {u : StrongDual ℝ E} {v : StrongDual ℝ F} {x₀ : E} {z₀ : F}
    (hfx₀ : f x₀ ≠ ⊤) (hgz₀ : g z₀ ≠ ⊤)
    (hv : (⨅ x, f x + ((topDualPairing ℝ E).flip x (-u) : EReal) + g (A x)) =
      -fenchelConjugate (topDualPairing ℝ E).flip
          (fun x ↦ f x + ((topDualPairing ℝ E).flip x (-u) : EReal)) (-(v.comp A)) -
        fenchelConjugate (topDualPairing ℝ F).flip g v) :
    fenchelConjugate (topDualPairing ℝ E).flip (f + g ∘ A) u =
      fenchelConjugate (topDualPairing ℝ E).flip f (u - v.comp A) +
        fenchelConjugate (topDualPairing ℝ F).flip g v := by
  set B := (topDualPairing ℝ E).flip
  -- The primal value is `-(f + g ∘ A)⋆ u`.
  have hprimal : fenchelConjugate B (f + g ∘ A) u = -⨅ x, f x + (B x (-u) : EReal) + g (A x) := by
    rw [← zero_sub (⨅ x, _), EReal.sub_iInf, fenchelConjugate_apply]
    refine iSup_congr fun x => ?_
    simp only [Pi.add_apply, Function.comp_apply, map_neg, EReal.coe_neg, zero_sub]
    rw [add_right_comm, ← sub_eq_add_neg, EReal.neg_sub_coe]
  have hf' := fenchelConjugate_ne_bot B hfx₀ (u - v.comp A)
  have hg' := fenchelConjugate_ne_bot (topDualPairing ℝ F).flip hgz₀ v
  rw [hprimal, hv, fenchelConjugate_add_linear]
  simp only [sub_neg_eq_add, neg_add_eq_sub]
  rw [← EReal.neg_add (.inl hf') (.inr hg'), neg_neg]

end DualSolution

/-! ### Equality under a continuity qualification -/

section ContinuityQualification

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- **The conjugate of `f + g ∘ A` under a continuity qualification.** Let `f : E → EReal` and
`g : F → EReal` have convex real epigraphs, and `A : E →L[ℝ] F`. If `f x₀ ≠ ⊤`, `g (A x₀) ≠ ⊤`
and `g` is continuous at `A x₀`, then for every `u` some `v` satisfies
`(f + g ∘ A)⋆ u = f⋆ (u - v ∘ A) + g⋆ v`. -/
theorem exists_fenchelConjugate_add_comp_eq_of_continuousAt [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {f : E → EReal} {g : F → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F) {x₀ : E} (hfx₀ : f x₀ ≠ ⊤) (hgx₀ : g (A x₀) ≠ ⊤)
    (hc : ContinuousAt g (A x₀)) (u : StrongDual ℝ E) :
    ∃ v : StrongDual ℝ F, fenchelConjugate (topDualPairing ℝ E).flip (f + g ∘ A) u =
      fenchelConjugate (topDualPairing ℝ E).flip f (u - v.comp A) +
        fenchelConjugate (topDualPairing ℝ F).flip g v := by
  -- Apply duality to the tilted function `f - u`.
  obtain ⟨v, hv⟩ := exists_iInf_add_eq_neg_fenchelConjugate_sub_of_continuousAt
    (f := fun x => f x + ((topDualPairing ℝ E).flip x (-u) : EReal))
    (by simpa using (convex_epigraph_add_affine_iff (topDualPairing ℝ E).flip (-u) 0).2 hf) hg A
    (EReal.add_ne_top hfx₀ (EReal.coe_ne_top _)) hgx₀ hc
  exact ⟨v, fenchelConjugate_add_comp_eq_of_iInf_eq hfx₀ hgx₀ hv⟩

/-- **The conjugate of a sum under a continuity qualification.** Let `f g : E → EReal` have convex
real epigraphs on a real topological vector space. If `f x₀ ≠ ⊤`, `g x₀ ≠ ⊤` and `g` is continuous
at `x₀`, then the conjugate of `f + g` is the infimal convolution of the conjugates of `f` and
`g`, and the infimum defining the latter is attained at every `u`. -/
theorem fenchelConjugate_add_of_continuousAt [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f g : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) {x₀ : E} (hfx₀ : f x₀ ≠ ⊤) (hgx₀ : g x₀ ≠ ⊤)
    (hc : ContinuousAt g x₀) :
    fenchelConjugate (topDualPairing ℝ E).flip (f + g) =
        infConv (fenchelConjugate (topDualPairing ℝ E).flip f)
          (fenchelConjugate (topDualPairing ℝ E).flip g) ∧
      ∀ u, ∃ v, fenchelConjugate (topDualPairing ℝ E).flip (f + g) u =
        fenchelConjugate (topDualPairing ℝ E).flip f v +
          fenchelConjugate (topDualPairing ℝ E).flip g (u - v) := by
  have hex (u : StrongDual ℝ E) :
      ∃ v, fenchelConjugate (topDualPairing ℝ E).flip (f + g) u =
        fenchelConjugate (topDualPairing ℝ E).flip f v +
          fenchelConjugate (topDualPairing ℝ E).flip g (u - v) := by
    obtain ⟨v, hv⟩ := exists_fenchelConjugate_add_comp_eq_of_continuousAt hf hg
      (ContinuousLinearMap.id ℝ E) hfx₀ hgx₀ hc u
    refine ⟨u - v, ?_⟩
    simpa only [ContinuousLinearMap.coe_id', Function.comp_id, ContinuousLinearMap.comp_id,
      sub_sub_cancel] using hv
  exact ⟨fenchelConjugate_add_eq_infConv_of_forall_exists _ hex, hex⟩

end ContinuityQualification

/-! ### Equality under the relative-interior qualification -/

section IntrinsicInterior

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The conjugate of `f + g ∘ A` under the relative-interior qualification.** Let `E` be a real
topological vector space and `F` a finite-dimensional real normed space, let `f : E → EReal` and
`g : F → EReal` have convex real epigraphs, and let `A : E →L[ℝ] F`. If `x₀` lies in the
relative interior of the effective domain of `f` and `A x₀` in the relative interior of the
effective domain of `g`, then for every `u` some `v` satisfies
`(f + g ∘ A)⋆ u = f⋆ (u - v ∘ A) + g⋆ v`. -/
theorem _root_.Convex.exists_fenchelConjugate_add_comp_eq_of_intrinsicInterior {f : E → EReal}
    {g : F → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2}) (A : E →L[ℝ] F) {x₀ : E}
    (hfx₀ : x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤})
    (hgx₀ : A x₀ ∈ intrinsicInterior ℝ {z | g z ≠ ⊤}) (u : StrongDual ℝ E) :
    ∃ v : StrongDual ℝ F, fenchelConjugate (topDualPairing ℝ E).flip (f + g ∘ A) u =
      fenchelConjugate (topDualPairing ℝ E).flip f (u - v.comp A) +
        fenchelConjugate (topDualPairing ℝ F).flip g v := by
  -- The tilted function `f - u` has the same effective domain as `f`.
  have hdom : {x | f x + ((topDualPairing ℝ E).flip x (-u) : EReal) ≠ ⊤} = {x | f x ≠ ⊤} :=
    Set.ext fun _ ↦ EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
  obtain ⟨v, hv⟩ := Convex.exists_iInf_add_eq_neg_fenchelConjugate_sub_of_intrinsicInterior
    (f := fun x => f x + ((topDualPairing ℝ E).flip x (-u) : EReal))
    (by simpa using (convex_epigraph_add_affine_iff (topDualPairing ℝ E).flip (-u) 0).2 hf) hg A
    (hdom ▸ hfx₀) hgx₀
  exact ⟨v, fenchelConjugate_add_comp_eq_of_iInf_eq (intrinsicInterior_subset hfx₀)
    (intrinsicInterior_subset hgx₀) hv⟩

/-- **The conjugate of a sum under the relative-interior qualification**, for the evaluation
pairing. Let `f g : F → EReal` have convex real epigraphs on a finite-dimensional real normed space.
If the relative interiors of their effective domains share a point `x₀`, then the conjugate of
`f + g` is the infimal convolution of the conjugates of `f` and `g`, and the infimum defining the
latter is attained at every `u`. -/
theorem _root_.Convex.fenchelConjugate_topDualPairing_flip_add_of_intrinsicInterior
    {f g : F → EReal}
    (hf : Convex ℝ {p : F × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    {x₀ : F} (hfx₀ : x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤})
    (hgx₀ : x₀ ∈ intrinsicInterior ℝ {x | g x ≠ ⊤}) :
    fenchelConjugate (topDualPairing ℝ F).flip (f + g) =
        infConv (fenchelConjugate (topDualPairing ℝ F).flip f)
          (fenchelConjugate (topDualPairing ℝ F).flip g) ∧
      ∀ u, ∃ v, fenchelConjugate (topDualPairing ℝ F).flip (f + g) u =
        fenchelConjugate (topDualPairing ℝ F).flip f v +
          fenchelConjugate (topDualPairing ℝ F).flip g (u - v) := by
  have hex (u : StrongDual ℝ F) :
      ∃ v, fenchelConjugate (topDualPairing ℝ F).flip (f + g) u =
        fenchelConjugate (topDualPairing ℝ F).flip f v +
          fenchelConjugate (topDualPairing ℝ F).flip g (u - v) := by
    obtain ⟨v, hv⟩ := hf.exists_fenchelConjugate_add_comp_eq_of_intrinsicInterior hg
      (ContinuousLinearMap.id ℝ F) hfx₀ hgx₀ u
    refine ⟨u - v, ?_⟩
    simpa only [ContinuousLinearMap.coe_id', Function.comp_id, ContinuousLinearMap.comp_id,
      sub_sub_cancel] using hv
  exact ⟨fenchelConjugate_add_eq_infConv_of_forall_exists _ hex, hex⟩

end IntrinsicInterior

section InnerProductComp

open ContinuousLinearMap InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The conjugate of `f + g ∘ A` under the relative-interior qualification**, for the inner
products. Let `E` be a real Hilbert space and `F` a finite-dimensional real inner product space, let
`f : E → EReal` and `g : F → EReal` have convex real epigraphs, and let `A : E →L[ℝ] F`. If `x₀`
lies in the relative interior of the effective domain of `f` and `A x₀` in the relative interior of
the effective domain of `g`, then for every `u` some `v` satisfies
`(f + g ∘ A)⋆ u = f⋆ (u - A† v) + g⋆ v`, with `A†` the adjoint of `A`. -/
theorem _root_.Convex.exists_fenchelConjugate_innerₗ_add_comp_eq_of_intrinsicInterior
    {f : E → EReal} {g : F → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : F × ℝ | g p.1 ≤ p.2})
    (A : E →L[ℝ] F) {x₀ : E} (hfx₀ : x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤})
    (hgx₀ : A x₀ ∈ intrinsicInterior ℝ {z | g z ≠ ⊤}) (u : E) :
    ∃ v : F, fenchelConjugate (innerₗ E) (f + g ∘ A) u =
      fenchelConjugate (innerₗ E) f (u - adjoint A v) + fenchelConjugate (innerₗ F) g v := by
  have h := hf.exists_fenchelConjugate_add_comp_eq_of_intrinsicInterior hg A hfx₀ hgx₀
    (toDual ℝ E u)
  -- Every functional on `F` is `⟪v, ·⟫` for some `v`.
  rw [(toDual ℝ F).surjective.exists] at h
  simpa only [toDual_comp_eq_toDual_adjoint, ← map_sub,
    fenchelConjugate_topDualPairing_flip_toDual] using h

end InnerProductComp

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The conjugate of a sum under the relative-interior qualification.** Let `f g : E → EReal`
have convex real epigraphs on a finite-dimensional real inner product space. If the relative
interiors of their effective domains share a point `x₀`, then the conjugate of `f + g` for the
inner product is the infimal convolution of the conjugates of `f` and `g`, and the infimum
defining the latter is attained at every `u`. -/
theorem _root_.Convex.fenchelConjugate_add_of_intrinsicInterior {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    {x₀ : E} (hfx₀ : x₀ ∈ intrinsicInterior ℝ {x | f x ≠ ⊤})
    (hgx₀ : x₀ ∈ intrinsicInterior ℝ {x | g x ≠ ⊤}) :
    fenchelConjugate (innerₗ E) (f + g) =
        infConv (fenchelConjugate (innerₗ E) f) (fenchelConjugate (innerₗ E) g) ∧
      ∀ u, ∃ v, fenchelConjugate (innerₗ E) (f + g) u =
        fenchelConjugate (innerₗ E) f v + fenchelConjugate (innerₗ E) g (u - v) := by
  have hex (u : E) : ∃ v, fenchelConjugate (innerₗ E) (f + g) u =
      fenchelConjugate (innerₗ E) f v + fenchelConjugate (innerₗ E) g (u - v) := by
    obtain ⟨v, hv⟩ := hf.exists_fenchelConjugate_innerₗ_add_comp_eq_of_intrinsicInterior hg
      (ContinuousLinearMap.id ℝ E) hfx₀ hgx₀ u
    exact ⟨u - v, by simpa using hv⟩
  exact ⟨fenchelConjugate_add_eq_infConv_of_forall_exists _ hex, hex⟩

end InnerProduct

end TauCeti
