/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Commutation
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Cohomology
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Continuation.Basic
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Data.Finsupp.MapDomain

/-!
# Continuation naturality of the mod-two Morse cup product on cohomology

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them and forming a Morse–Smale triple, and let
`g₀`, `g₁` and `g₂` be a second such triple of Morse functions, with pseudo-gradients `Y₀`, `Y₁`
and `Y₂`. Each triple has a mod-two Morse cup product on cohomology
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple.morseCohomologyCupProduct`): `∪` for the first
and `∪'` for the second. Fields `Vᵢ` on `M × ℝ` whose continuation maps
`Φᵢ = TauCeti.morseContinuationMap` commute with the Morse boundaries give continuation morphisms of
mod-two Morse chain complexes (`TauCeti.morseContinuationHom`) from those of `fᵢ` to those of `gᵢ`.
This file shows that the induced maps on Morse cohomology, in the opposite direction, carry `∪'` to
`∪`.

**The continuation cochain map.** Precomposition with a continuation morphism `Φ` from the Morse
chain complex of `f₀` to that of `f₁` is a map of mod-two Morse cochain complexes in the opposite
direction (`TauCeti.morseContinuationCochainHom`), sending a cochain `a` of degree `n` to the
cochain `c ↦ a (Φ c)` (`TauCeti.morseContinuationCochainHom_f_hom_hom_apply`). It induces the
continuation map `Φ^*` on mod-two Morse cohomology. Since `Φ` preserves the Morse index, the
extension by zero of `Φ^* a` to a linear form on all Morse chains is the extension of `a` composed
with the total continuation map (`TauCeti.morseCochainExtension_morseContinuationCochainHom`).

**Naturality on cohomology.**

* *From cocycles to cohomology.* Suppose that for all linear forms `a` and `b` on the mod-two Morse
  chains of `g₁` and `g₂` vanishing on boundaries, the sum `(a ∪' b) ∘ Φ₀ + (a ∘ Φ₁) ∪ (b ∘ Φ₂)` is
  a linear form composed with the Morse boundary of `f₀`. Then
  `Φ₀^* (α ∪' β) = Φ₁^* α ∪ Φ₂^* β` for all classes `α` and `β` of `g₁` and `g₂`
  (`IsMorseSmaleTriple.homologyMap_morseContinuationCochainHom_morseCohomologyCupProduct_of_exists`
  in the namespace `TauCeti.IsAdaptedPseudoGradient`).
  The graded cochains `Φ₀^* (a ∪' b)` and `Φ₁^* a ∪ Φ₂^* b` are the restrictions to degree `n` of
  the corresponding forms on all Morse chains, so they differ by the restriction of a form composed
  with the boundary, a coboundary; over `ZMod 2` a sum is a difference, and the naturality of
  products on cohomology up to coboundaries
  (`TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂_of_sub_mem_range`) applies.
* *From the ends of continuation Y-flow lines to cohomology.* The continuation homotopy
  `TauCeti.morseCupContinuationHomotopy` of a family `T` of slices satisfies the continuation
  homotopy formula exactly when the five kinds of ends of the one-parameter families of
  continuation Y-flow lines are evenly many
  (`TauCeti.morseCupProduct_comp_morseContinuationMap_add_eq_iff`). On forms vanishing on
  boundaries the formula reads `(a ∪' b) ∘ Φ₀ + (a ∘ Φ₁) ∪ (b ∘ Φ₂) = K(a, b) ∘ ∂₀`. So when the
  rigid slices of `T` and the rigid continuation slices are finite and the ends are evenly many,
  the cup product is natural under continuation on cohomology
  (`IsMorseSmaleTriple.homologyMap_morseContinuationCochainHom_morseCohomologyCupProduct_of_even`
  in the namespace `TauCeti.IsAdaptedPseudoGradient`).

For the geometric slices of continuation Y-flow lines, that their rigid slices are finite and that
the ends are evenly many, as the ends of compact one-dimensional spaces, needs the compactness and
gluing of these spaces; both are hypotheses here, as is the commutation of each `Φᵢ` with the Morse
boundaries, which holds for transverse continuations
(`TauCeti.IsTransverseContinuation.morseBoundary_comp_morseContinuationMap`).

## Main declarations

* `TauCeti.morseContinuationCochainHom`: the map of mod-two Morse cochain complexes induced by a
  continuation morphism.
* `TauCeti.morseCochainExtension_morseContinuationCochainHom`: the extension by zero of a pulled
  back cochain is the pulled back extension.
* `IsMorseSmale.morseContinuationCochainHom_constantContinuationField`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: the continuation cochain map of a constant path is the
  identity.
* In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`,
  `homologyMap_morseContinuationCochainHom_morseCohomologyCupProduct_of_exists` and
  `homologyMap_morseContinuationCochainHom_morseCohomologyCupProduct_of_even`: the continuation
  maps on cohomology intertwine the two cup products.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (continuation maps and their chain homotopies).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (the independence of the Morse cup product from its data on cohomology).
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

/-! ### The continuation cochain map -/

section Cochain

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
  -- The composite with `ModuleCat.ofHom` of the graded continuation map evaluates to `a` on it.
  rw [hpre, morseContinuationHom_f]
  rfl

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

end Cochain

/-! ### Naturality of the cup product on cohomology -/

namespace IsAdaptedPseudoGradient.IsMorseSmaleTriple

variable {f₀ f₁ f₂ g₀ g₁ g₂ : M → ℝ} {X₀ X₁ X₂ Y₀ Y₁ Y₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {V₀ V₁ V₂ : (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z}
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hY₀ : IsAdaptedPseudoGradient g₀ Y₀}
  {hY₁ : IsAdaptedPseudoGradient g₁ Y₁} {hY₂ : IsAdaptedPseudoGradient g₂ Y₂}
  (hY : IsMorseSmaleTriple hY₀ hY₁ hY₂) (hX : IsMorseSmaleTriple hX₀ hX₁ hX₂)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (h₂ : hX₂.IsMorseSmale)
  (k₀ : hY₀.IsMorseSmale) (k₁ : hY₁.IsMorseSmale) (k₂ : hY₂.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  (hg₀ : IsMorse 𝓘(ℝ, E) g₀) (hg₁ : IsMorse 𝓘(ℝ, E) g₁) (hg₂ : IsMorse 𝓘(ℝ, E) g₂)
  (hcomm₀ : k₀.morseBoundary hg₀ ∘ₗ morseContinuationMap f₀ hg₀ V₀ =
    morseContinuationMap f₀ hg₀ V₀ ∘ₗ h₀.morseBoundary hf₀)
  (hcomm₁ : k₁.morseBoundary hg₁ ∘ₗ morseContinuationMap f₁ hg₁ V₁ =
    morseContinuationMap f₁ hg₁ V₁ ∘ₗ h₁.morseBoundary hf₁)
  (hcomm₂ : k₂.morseBoundary hg₂ ∘ₗ morseContinuationMap f₂ hg₂ V₂ =
    morseContinuationMap f₂ hg₂ V₂ ∘ₗ h₂.morseBoundary hf₂)

include hY hX in
/-- **Continuation naturality of the mod-two Morse cup product, from cocycles.** Let `(Y₀; Y₁, Y₂)`
and `(X₀; X₁, X₂)` be Morse–Smale triples of Morse–Smale pseudo-gradients, with cup products `∪'`
and `∪`, and let `Φᵢ` be continuation maps from the mod-two Morse chains of `fᵢ` to those of `gᵢ`
commuting with the Morse boundaries. Suppose that for all linear forms `a` and `b` on the mod-two
Morse chains of `g₁` and `g₂` vanishing on boundaries, the sum `(a ∪' b) ∘ Φ₀ + (a ∘ Φ₁) ∪ (b ∘ Φ₂)`
is a linear form composed with the Morse boundary of `f₀`. Then for classes `α` and `β` of degrees
`i` and `j`, `Φ₀^* (α ∪' β) = Φ₁^* α ∪ Φ₂^* β` in the mod-two Morse cohomology of `f₀`. -/
theorem homologyMap_morseContinuationCochainHom_morseCohomologyCupProduct_of_exists
    (hnat : ∀ (a : (criticalPoints 𝓘(ℝ, E) g₁ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
      (b : (criticalPoints 𝓘(ℝ, E) g₂ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2),
      a ∘ₗ k₁.morseBoundary hg₁ = 0 → b ∘ₗ k₂.morseBoundary hg₂ = 0 →
      ∃ φ : (criticalPoints 𝓘(ℝ, E) f₀ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2,
        morseCupProduct g₀ hg₁ hg₂ (hY₀.morseYSlice hY₁ hY₂) a b ∘ₗ
            morseContinuationMap f₀ hg₀ V₀ +
          morseCupProduct f₀ hf₁ hf₂ (hX₀.morseYSlice hX₁ hX₂)
            (a ∘ₗ morseContinuationMap f₁ hg₁ V₁) (b ∘ₗ morseContinuationMap f₂ hg₂ V₂) =
        φ ∘ₗ h₀.morseBoundary hf₀)
    {i j n : ℕ} (hn : i + j = n) (α : (k₁.morseCochainComplex hg₁).homology i)
    (β : (k₂.morseCochainComplex hg₂).homology j) :
    (HomologicalComplex.homologyMap (morseContinuationCochainHom h₀ hf₀ k₀ hg₀ hcomm₀) n).hom
        (hY.morseCohomologyCupProduct k₀ k₁ k₂ hg₀ hg₁ hg₂ i j n hn α β) =
      hX.morseCohomologyCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ i j n hn
        ((HomologicalComplex.homologyMap (morseContinuationCochainHom h₁ hf₁ k₁ hg₁ hcomm₁) i).hom
          α)
        ((HomologicalComplex.homologyMap (morseContinuationCochainHom h₂ hf₂ k₂ hg₂ hcomm₂) j).hom
          β) := by
  simp only [morseCohomologyCupProduct_def]
  refine CochainComplex.homologyMap_moduleCatHomologyMap₂_of_sub_mem_range _ _ _ _ _ _ _ (n - 1)
    hn (fun a b ha hb ↦ ?_) α β
  obtain ⟨φ, hφ⟩ := hnat _ _
    ((k₁.morseCochainExtension_comp_morseBoundary_eq_zero_iff hg₁ a).2 ha)
    ((k₂.morseCochainExtension_comp_morseBoundary_eq_zero_iff hg₂ b).2 hb)
  -- Both composites of graded cochains are restrictions to degree `n` of the corresponding forms
  -- on all Morse chains, whose sum is `φ ∘ ∂₀`.
  have hsum : ((morseContinuationCochainHom h₀ hf₀ k₀ hg₀ hcomm₀).f n).hom
        (k₀.morseCochainCupProduct k₁ k₂ hg₀ hg₁ hg₂ i j n hn a b) -
      h₀.morseCochainCupProduct h₁ h₂ hf₀ hf₁ hf₂ i j n hn
        (((morseContinuationCochainHom h₁ hf₁ k₁ hg₁ hcomm₁).f i).hom a)
        (((morseContinuationCochainHom h₂ hf₂ k₂ hg₂ hcomm₂).f j).hom b) =
      h₀.morseCochainRestriction hf₀ n (φ ∘ₗ h₀.morseBoundary hf₀) := by
    rw [ZModModule.sub_eq_add, ← hφ, map_add, morseContinuationCochainHom_f_hom,
      IsMorseSmale.morseCochainExtension_morseCochainCupProduct,
      IsMorseSmale.morseCochainCupProduct_apply, morseCochainExtension_morseContinuationCochainHom,
      morseCochainExtension_morseContinuationCochainHom]
  exact hsum ▸ h₀.morseCochainRestriction_comp_morseBoundary_mem_range hf₀ n φ

include hY hX in
/-- **Continuation naturality of the mod-two Morse cup product, from the ends of continuation
Y-flow lines.** Let `(Y₀; Y₁, Y₂)` and `(X₀; X₁, X₂)` be Morse–Smale triples of Morse–Smale
pseudo-gradients, with cup products `∪'` and `∪`, and let `Φᵢ` be the continuation maps of fields
`Vᵢ`, from the mod-two Morse chains of `fᵢ` to those of `gᵢ`, commuting with the Morse boundaries
and with finite middle-level slices between critical points of equal index. Let `T` be a slice
family whose slices `T p q r` with `ind p + 1 = ind q + ind r` are finite. Suppose that for all
critical points `p`, `q` and `r` of `f₀`, `g₁` and `g₂` with `ind p = ind q + ind r`, the
continuation Y-flow lines from `p` to `q` and `r` at the two ends of the family, broken at the root
and broken at each leaf (`TauCeti.morseRootContinuationDiagonalSet` and its four companions) are
evenly many in total. Then for classes `α` and `β` of degrees `i` and `j`,
`Φ₀^* (α ∪' β) = Φ₁^* α ∪ Φ₂^* β` in the mod-two Morse cohomology of `f₀`: the continuation
homotopy `TauCeti.morseCupContinuationHomotopy` of `T` relates the two sides. -/
theorem homologyMap_morseContinuationCochainHom_morseCohomologyCupProduct_of_even {β' : Type*}
    {T : M → M → M → Set β'}
    (hT : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) g₁)
      (r : criticalPoints 𝓘(ℝ, E) g₂), manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 =
        manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r → (T p q r).Finite)
    (hV₀ : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (p' : criticalPoints 𝓘(ℝ, E) g₀),
      manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) g₀ p' →
        (morseContinuationSlice V₀ p p').Finite)
    (hV₁ : ∀ (q' : criticalPoints 𝓘(ℝ, E) f₁) (q : criticalPoints 𝓘(ℝ, E) g₁),
      manifoldMorseIndex 𝓘(ℝ, E) f₁ q' = manifoldMorseIndex 𝓘(ℝ, E) g₁ q →
        (morseContinuationSlice V₁ q' q).Finite)
    (hV₂ : ∀ (r' : criticalPoints 𝓘(ℝ, E) f₂) (r : criticalPoints 𝓘(ℝ, E) g₂),
      manifoldMorseIndex 𝓘(ℝ, E) f₂ r' = manifoldMorseIndex 𝓘(ℝ, E) g₂ r →
        (morseContinuationSlice V₂ r' r).Finite)
    (heven : ∀ (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) g₁)
      (r : criticalPoints 𝓘(ℝ, E) g₂), manifoldMorseIndex 𝓘(ℝ, E) f₀ p =
        manifoldMorseIndex 𝓘(ℝ, E) g₁ q + manifoldMorseIndex 𝓘(ℝ, E) g₂ r →
      Even ((morseRootContinuationDiagonalSet g₀ V₀ (hY₀.morseYSlice hY₁ hY₂) p q r).ncard +
        (morseLeafContinuationDiagonalSet f₁ f₂ (hX₀.morseYSlice hX₁ hX₂) V₁ V₂ p q r).ncard +
        (morseRootBrokenCupContinuationSet g₁ g₂ T hX₀ p q r).ncard +
        (morseFirstLeafBrokenCupContinuationSet f₀ g₂ T hY₁ p q r).ncard +
        (morseSecondLeafBrokenCupContinuationSet f₀ g₁ T hY₂ p q r).ncard))
    {i j n : ℕ} (hn : i + j = n) (α : (k₁.morseCochainComplex hg₁).homology i)
    (β : (k₂.morseCochainComplex hg₂).homology j) :
    (HomologicalComplex.homologyMap (morseContinuationCochainHom h₀ hf₀ k₀ hg₀ hcomm₀) n).hom
        (hY.morseCohomologyCupProduct k₀ k₁ k₂ hg₀ hg₁ hg₂ i j n hn α β) =
      hX.morseCohomologyCupProduct h₀ h₁ h₂ hf₀ hf₁ hf₂ i j n hn
        ((HomologicalComplex.homologyMap (morseContinuationCochainHom h₁ hf₁ k₁ hg₁ hcomm₁) i).hom
          α)
        ((HomologicalComplex.homologyMap (morseContinuationCochainHom h₂ hf₂ k₂ hg₂ hcomm₂) j).hom
          β) := by
  have hK := (morseCupProduct_comp_morseContinuationMap_add_eq_iff h₀ hf₀ hf₁ hf₂ hg₀ k₁ hg₁ k₂
    hg₂ (fun _ _ _ hind ↦ hX.finite_morseYSlice h₀ h₁ h₂ hf₀ hf₁ hf₂ hind.le)
    (fun _ _ _ hind ↦ hY.finite_morseYSlice k₀ k₁ k₂ hg₀ hg₁ hg₂ hind.le) hT hV₀ hV₁ hV₂).2 heven
  -- On forms vanishing on boundaries, the continuation homotopy formula leaves only the term
  -- `K(a, b) ∘ ∂₀`.
  refine hY.homologyMap_morseContinuationCochainHom_morseCohomologyCupProduct_of_exists hX h₀ h₁ h₂
    k₀ k₁ k₂ hf₀ hf₁ hf₂ hg₀ hg₁ hg₂ hcomm₀ hcomm₁ hcomm₂
    (fun a b ha hb ↦ ⟨morseCupContinuationHomotopy f₀ hg₁ hg₂ T a b, ?_⟩) hn α β
  rw [hK a b, ha, hb]
  simp

end IsAdaptedPseudoGradient.IsMorseSmaleTriple

end TauCeti
