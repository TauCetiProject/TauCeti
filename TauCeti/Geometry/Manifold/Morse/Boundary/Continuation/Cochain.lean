/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Cochain
public import TauCeti.Geometry.Manifold.Morse.Boundary.Commutation
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Data.Finsupp.MapDomain

/-!
# The continuation map on mod-two Morse cohomology

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them, and let `V` be a field on `M × ℝ` whose mod-two
continuation map `Φ = TauCeti.morseContinuationMap` commutes with the Morse boundaries, so that it
is a continuation morphism of mod-two Morse chain complexes (`TauCeti.morseContinuationHom`) from
that of `f₀` to that of `f₁`. Precomposition with `Φ` is a map of mod-two Morse cochain complexes in
the opposite direction (`TauCeti.morseContinuationCochainHom`), sending a cochain `a` of degree `n`
to the cochain `c ↦ a (Φ c)` (`TauCeti.morseContinuationCochainHom_f_hom_hom_apply`). It induces
the continuation map `Φ^*` on mod-two Morse cohomology. Since `Φ` preserves the Morse index, the
extension by zero of `Φ^* a` to a linear form on all Morse chains is the extension of `a` composed
with the total continuation map (`TauCeti.morseCochainExtension_morseContinuationCochainHom`). The
continuation cochain map of a constant path is the identity.

## Main declarations

* `TauCeti.morseContinuationCochainHom`: the map of mod-two Morse cochain complexes induced by a
  continuation morphism.
* `TauCeti.morseCochainExtension_morseContinuationCochainHom`: the extension by zero of a pulled
  back cochain is the pulled back extension.
* `IsMorseSmale.morseContinuationCochainHom_constantContinuationField`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: the continuation cochain map of a constant path is the
  identity.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (continuation maps).
-/

public section

noncomputable section

universe u

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

variable {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {V : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (h₁ : hX₁.IsMorseSmale) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hcomm : h₁.morseBoundary hf₁ ∘ₗ morseContinuationMap f₀ hf₁ V =
    morseContinuationMap f₀ hf₁ V ∘ₗ h₀.morseBoundary hf₀)

/-- **The continuation cochain map.** For a mod-two continuation map along `V` that commutes with
the Morse boundaries, the map from the mod-two Morse cochain complex of `(f₁, X₁)` to that of
`(f₀, X₀)` given by precomposition with the continuation morphism
`TauCeti.morseContinuationHom`. It induces the continuation map on mod-two Morse cohomology. -/
def morseContinuationCochainHom :
    h₁.morseCochainComplex hf₁ ⟶ h₀.morseCochainComplex hf₀ :=
  (ChainComplex.linearYonedaFunctor (ZMod 2) (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))).map
    (morseContinuationHom h₀ hf₀ h₁ hf₁ hcomm).op

/-- The continuation cochain map sends a cochain `a` of degree `n` to the cochain whose value on a
chain `c` of index `n` is the value of `a` on the graded continuation of `c`. -/
@[simp]
theorem morseContinuationCochainHom_f_hom_hom_apply (n : ℕ) (a : (h₁.morseCochainComplex hf₁).X n)
    (c : {p : criticalPoints 𝓘(ℝ, E) f₀ // manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} →₀ ZMod 2) :
    (((morseContinuationCochainHom h₀ hf₀ h₁ hf₁ hcomm).f n).hom a).hom c =
      a.hom (morseContinuationMapAt f₀ hf₁ V n c) := by
  -- The functor `Hom(-, ULift (ZMod 2))` acts on a chain map by precomposition.
  have hpre : ((morseContinuationCochainHom h₀ hf₀ h₁ hf₁ hcomm).f n).hom a =
      (morseContinuationHom h₀ hf₀ h₁ hf₁ hcomm).f n ≫
        (a : (h₁.morseComplex hf₁).X n ⟶ ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) :=
    ChainComplex.linearYonedaFunctor_map_f_hom_apply _ _ _ n a
  -- `ModuleCat.comp_apply` evaluates the composite with `ModuleCat.ofHom` of the graded
  -- continuation map. Rewriting with it, or with `ModuleCat.hom_comp` and `ModuleCat.hom_ofHom`,
  -- fails: the free module on which that map acts is the term of the Morse complex only up to
  -- unfolding (`IsAdaptedPseudoGradient.IsMorseSmale.morseComplex_X`), so the rewritten goal does
  -- not typecheck. Hence the lemma is applied with `exact`.
  rw [hpre, morseContinuationHom_f]
  exact ModuleCat.comp_apply (ModuleCat.ofHom (morseContinuationMapAt f₀ hf₁ V n)) a c

/-- The continuation cochain map in degree `n` is the restriction to the chains of index `n` of the
extension by zero of a cochain composed with the total continuation map. -/
theorem morseContinuationCochainHom_f_hom (n : ℕ) (a : (h₁.morseCochainComplex hf₁).X n) :
    ((morseContinuationCochainHom h₀ hf₀ h₁ hf₁ hcomm).f n).hom a =
      h₀.morseCochainRestriction hf₀ n
        (h₁.morseCochainExtension hf₁ n a ∘ₗ morseContinuationMap f₀ hf₁ V) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (c : {p : criticalPoints 𝓘(ℝ, E) f₀ //
    manifoldMorseIndex 𝓘(ℝ, E) f₀ p = n} →₀ ZMod 2) ↦ ULift.ext ?_)
  rw [morseContinuationCochainHom_f_hom_hom_apply, h₀.morseCochainRestriction_hom_apply,
    LinearMap.comp_apply, ← mapDomain_morseContinuationMapAt, h₁.morseCochainExtension_apply,
    Finsupp.subtypeDomain_mapDomain_subtype]

/-- **The extension of a pulled back cochain.** The extension by zero of the image of a cochain `a`
of degree `n` under the continuation cochain map is the extension of `a` composed with the total
continuation map: the latter already vanishes at the critical points of index other than `n`, since
the continuation map preserves the Morse index. -/
theorem morseCochainExtension_morseContinuationCochainHom (n : ℕ)
    (a : (h₁.morseCochainComplex hf₁).X n) :
    h₀.morseCochainExtension hf₀ n (((morseContinuationCochainHom h₀ hf₀ h₁ hf₁ hcomm).f n).hom a) =
      h₁.morseCochainExtension hf₁ n a ∘ₗ morseContinuationMap f₀ hf₁ V := by
  rw [morseContinuationCochainHom_f_hom]
  refine h₀.morseCochainExtension_morseCochainRestriction hf₀ n fun p hp ↦ ?_
  -- The continuation of `p` has no component of index `n`.
  have h0 : (morseContinuationMap f₀ hf₁ V (Finsupp.single p 1)).subtypeDomain
      (fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ q = n) = 0 := by
    ext q
    rw [Finsupp.subtypeDomain_apply, morseContinuationMap_single_apply, Finsupp.coe_zero,
      Pi.zero_apply, mul_eq_zero_of_right _
        (morseContinuationCoeff_eq_zero_of_manifoldMorseIndex_ne (hp.trans_eq q.property.symm))]
  rw [LinearMap.comp_apply, h₁.morseCochainExtension_apply, h0]
  exact congrArg ULift.down (map_zero a.hom)

/-- **The continuation cochain map of a constant path is the identity** of the mod-two Morse
cochain complex, so it induces the identity on mod-two Morse cohomology. -/
theorem IsAdaptedPseudoGradient.IsMorseSmale.morseContinuationCochainHom_constantContinuationField
    {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {C : ℝ} {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (hC : 0 < C)
    (hcomm : h.morseBoundary hf ∘ₗ morseContinuationMap f hf (constantContinuationField X C) =
      morseContinuationMap f hf (constantContinuationField X C) ∘ₗ h.morseBoundary hf) :
    morseContinuationCochainHom h hf h hf hcomm = 𝟙 (h.morseCochainComplex hf) := by
  rw [morseContinuationCochainHom, h.morseContinuationHom_constantContinuationField hf hC hcomm,
    op_id]
  exact CategoryTheory.Functor.map_id _ _

end TauCeti
