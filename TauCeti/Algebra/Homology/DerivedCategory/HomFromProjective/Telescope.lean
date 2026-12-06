/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Category.ModuleCat.SmulSequence
public import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Basic
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Morphisms from a sequential colimit of copies of the ring

Let `a` be a sequence of elements of a commutative ring `A`, and let `L` be the colimit of the
sequence `A →a₀ A →a₁ A → ⋯` whose `k`-th transition is multiplication by `aₖ`. When `a` is cofinal
in a multiplicative set `S`, this colimit is the localization `S⁻¹A`
(`LinearMap.localizationSequentialCoconeIsColimit`). For an object `M` of `D(A)`, with no
boundedness assumption, `RHom_A(L, M) = 0` if and only if the telescope map
`(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)` of `a` is bijective on every cohomology module `Hⁿ(M)`
(`TauCeti.forall_singleFunctor_hom_eq_zero_iff_bijective_seqTelescope`). For the constant sequence
`a = f`, with `L = A[1/f]`, this is the cohomological criterion for derived `f`-completeness
(Stacks, Tag 091T).

## Main results

* `ModuleCat.bijective_telescopeDiff_comp_iff`: precomposition with the telescope difference map
  of `A →a₀ A →a₁ ⋯` is bijective on maps to `N` iff the telescope map of `a` is bijective on `N`.
* `TauCeti.forall_singleFunctor_hom_eq_zero_iff_bijective_seqTelescope`: the cohomological
  criterion for the vanishing of `RHom_A(L, M)`.

## Implementation notes

The telescope sequence `0 → ⨁ₖ A → ⨁ₖ A → L → 0` (`ModuleCat.shortExact_telescopeShortComplex`)
is a resolution of `L` by free modules of length one, so the criterion of
`CategoryTheory.ShortComplex.ShortExact.forall_singleFunctor_hom_eq_zero_iff` applies. Maps out of
`⨁ₖ A` are sequences in the target, through the images of the basis vectors, and under this
identification precomposition with the first map of the telescope sequence is the telescope map
of `a`.

## References

* [Stacks Project, Section 15.93, Tag 091N](https://stacks.math.columbia.edu/tag/091N),
  Lemma 15.93.1 (Tag 091P) and Proposition 15.93.5 (Tag 091T).
* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix B, proof of
  Lemma B.2, for the case of the localization of `ℤ[q]` at all `q ^ m - 1`.
-/

public section

open CategoryTheory Limits DerivedCategory DirectSum

universe w u

namespace ModuleCat

variable {A : Type u} [CommRing A] (a : ℕ → A)

/-- Precomposition with the telescope difference map of the sequence `A →a₀ A →a₁ ⋯` is a
bijection on maps from `⨁ₖ A` to `N` if and only if the telescope map
`(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)` of `a` is bijective on `N`. -/
theorem bijective_telescopeDiff_comp_iff (N : ModuleCat.{u} A) :
    Function.Bijective (fun g : of A (⨁ n, ((of A A).smulSequence a).obj n) ⟶ N ↦
      ofHom (telescopeDiff ((of A A).smulSequence a)) ≫ g) ↔
      Function.Bijective (TauCeti.seqTelescope N a) := by
  let F := (of A A).smulSequence a
  -- A map out of `⨁ₖ A` is determined by the images of the basis vectors.
  let Ψ : (of A (⨁ n, F.obj n) ⟶ N) → (ℕ → N) := fun g n ↦
    g.hom (lof A ℕ (fun n ↦ F.obj n) n (1 : A))
  have hΨ : Function.Bijective Ψ := by
    refine ⟨fun g g' h ↦ hom_ext (linearMap_ext A fun n ↦ LinearMap.ext_ring (congrFun h n)),
      fun x ↦ ⟨ofHom (toModule A ℕ N fun n ↦ LinearMap.toSpanSingleton A N (x n)), ?_⟩⟩
    funext n
    simp only [Ψ, hom_ofHom, toModule_lof]
    -- Every stage of `ModuleCat.smulSequence` is definitionally `A`, so this is `1 • x n = x n`.
    exact one_smul A (x n)
  have hcomm : Ψ ∘ (fun g ↦ ofHom (telescopeDiff F) ≫ g) = TauCeti.seqTelescope N a ∘ Ψ := by
    funext g n
    -- The transition `Fₙ → Fₙ₊₁` is multiplication by `aₙ`.
    have h : F.map (homOfLE (n.le_add_right 1)) (1 : A) = a n • (1 : A) := by
      simp [F]
    simp only [Function.comp_apply, Ψ, hom_comp, hom_ofHom, LinearMap.comp_apply,
      telescopeDiff_lof, map_sub, h, map_smul, TauCeti.seqTelescope_apply]
  rw [← Function.Bijective.of_comp_iff' hΨ, hcomm, Function.Bijective.of_comp_iff _ hΨ]

/-- Precomposition with the first map of the telescope sequence of `A →a₀ A →a₁ ⋯` is bijective
on maps to `N` if and only if the telescope map of `a` is bijective on `N`. -/
private lemma bijective_telescopeShortComplex_f_comp_iff (c : Cocone ((of A A).smulSequence a))
    (N : ModuleCat.{u} A) :
    Function.Bijective (fun g : (telescopeShortComplex ((of A A).smulSequence a) c).X₂ ⟶ N ↦
      (telescopeShortComplex ((of A A).smulSequence a) c).f ≫ g) ↔
      Function.Bijective (TauCeti.seqTelescope N a) := by
  rw [telescopeShortComplex_f, ← bijective_telescopeDiff_comp_iff a N]
  -- Identify the first two terms of the telescope sequence with `⨁ₖ A`, removing the `eqToHom`s.
  generalize telescopeShortComplex_X₁ ((of A A).smulSequence a) c = h₁,
    telescopeShortComplex_X₂ ((of A A).smulSequence a) c = h₂
  generalize (telescopeShortComplex ((of A A).smulSequence a) c).X₁ = X₁ at h₁ ⊢
  generalize (telescopeShortComplex ((of A A).smulSequence a) c).X₂ = X₂ at h₂ ⊢
  subst h₁ h₂
  simp

end ModuleCat

namespace TauCeti

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- **Morphisms from a sequential colimit of copies of the ring.** Let `c` be a colimit cocone over
the sequence `A →a₀ A →a₁ A → ⋯` of multiplications by the terms of `a`, for instance the
localization at a multiplicative set in which `a` is cofinal. For every object `M` of `D(A)`, with
no boundedness assumption, every map from `c.pt` placed in degree zero to every shift of `M`
vanishes, that is `RHom_A(c.pt, M) = 0`, if and only if the telescope map
`(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)` is bijective on every cohomology module `Hⁿ(M)`. -/
theorem forall_singleFunctor_hom_eq_zero_iff_bijective_seqTelescope (a : ℕ → A)
    {c : Cocone ((ModuleCat.of A A).smulSequence a)} (hc : IsColimit c)
    (M : DerivedCategory (ModuleCat.{u} A)) :
    (∀ (n : ℤ) (φ : (singleFunctor (ModuleCat.{u} A) 0).obj c.pt ⟶ M⟦n⟧), φ = 0) ↔
      ∀ n : ℤ,
        Function.Bijective (seqTelescope ((homologyFunctor (ModuleCat.{u} A) n).obj M) a) := by
  let F := (ModuleCat.of A A).smulSequence a
  -- The telescope sequence `0 → ⨁ₖ A → ⨁ₖ A → c.pt → 0` is a free resolution of `c.pt`.
  have : ∀ n, Module.Projective A (F.obj n) := fun _ ↦ inferInstanceAs (Module.Projective A A)
  have : Projective (ModuleCat.telescopeShortComplex F c).X₁ := by
    rw [ModuleCat.telescopeShortComplex_X₁]
    exact ModuleCat.projective_of_categoryTheory_projective _
  have : Projective (ModuleCat.telescopeShortComplex F c).X₂ := by
    rw [ModuleCat.telescopeShortComplex_X₂]
    exact ModuleCat.projective_of_categoryTheory_projective _
  have h :=
    (ModuleCat.shortExact_telescopeShortComplex F hc).forall_singleFunctor_hom_eq_zero_iff M
  rw [ModuleCat.telescopeShortComplex_X₃] at h
  exact h.trans (forall_congr' fun n ↦ ModuleCat.bijective_telescopeShortComplex_f_comp_iff a c _)

end TauCeti
