/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ElementaryModification.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.LineBundleAction

/-!
# Chains of elementary modifications with signs

Let `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` be a chain of modifications of vector bundles on `Z`, let `γ_i : S ⟶ Z` be
a family of morphisms, for instance the graphs of `S`-points of a curve, and let `c` assign to each
`i` one of the `m` steps of the chain. Given signs `μ_i ∈ {1, -1}`, the chain is _elementary of
sign_ `μ` if for each `i` the step `c i` is an elementary modification of sign `μ_i` along `γ_i`:
either `E_{c i} ⊂ E_{c i + 1}` or `E_{c i + 1} ⊂ E_{c i}`, with a line bundle on `S` as quotient.
Chains of this kind define the Hecke correspondences for the standard representation of `GL_n` and
its dual. The definition is intended for injective `c`, so that each step belongs to at most one
`γ_i`.

If `γ_i` are sections of a proper morphism `Z ⟶ S`, `c` is injective and the steps not of the form
`c i` are defined on all of `Z`, the degree of `E_j` on the fibres is that of `E₀` plus the sum of
the signs of the steps before `j`.

## Main declarations

* `TauCeti.AlgebraicGeometry.ModificationChain.isElementaryOfSign`: chains of elementary
  modifications of given signs;
* `TauCeti.AlgebraicGeometry.ModificationChain.isElementaryOfSign.pullback`: stability under base
  change;
* the instance that `isElementaryOfSign` is stable under the action of line bundles;
* `TauCeti.AlgebraicGeometry.ModificationChain.isElementaryOfSign.fiberDegree_bundle`: the degrees
  of the bundles.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.1.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.ModificationChain

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf (IsElementaryOfSign)
open FiniteLocallyFreeSheaf.FixedRank (fiberDegree fiberDegree_congr)

variable {S Z : Scheme.{u}} {n m : ℕ} {U V : Fin m → Z.Opens} {I : Type*} {c : I → Fin m}
  {γ : I → (S ⟶ Z)} {μ : I → ℤˣ}

variable (n U c γ μ) in
/-- The chains of modifications in which, for each `i`, the step `c i` is an elementary modification
of sign `μ i` along `γ i`. -/
def isElementaryOfSign : ObjectProperty (ModificationChain n U) :=
  fun C ↦ ∀ i, IsElementaryOfSign (γ i) (μ i) (C.modification (c i))

theorem isElementaryOfSign_iff {C : ModificationChain n U} :
    isElementaryOfSign n U c γ μ C ↔
      ∀ i, IsElementaryOfSign (γ i) (μ i) (C.modification (c i)) :=
  Iff.rfl

-- `bundleFunctor n U j ⋙ FixedRank.toFiniteLocallyFree Z n` sends a chain `C` to `(C.bundle j).obj`
-- and a morphism `f` to `f.app j` by definition.
instance : (isElementaryOfSign n U c γ μ).IsClosedUnderIsomorphisms where
  of_iso e h := isElementaryOfSign_iff.mpr fun i ↦
    (FiniteLocallyFreeSheaf.isElementaryOfSign_iff_of_iso
      ((bundleFunctor n U _ ⋙ FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree Z n).mapIso e)
      ((bundleFunctor n U _ ⋙ FiniteLocallyFreeSheaf.FixedRank.toFiniteLocallyFree Z n).mapIso e)
      (e.hom.comm (c i))).mp (isElementaryOfSign_iff.mp h i)

/-- Tensoring with a line bundle does not change the signs. -/
instance : (isElementaryOfSign n U c γ μ).IsStableUnderLeftAction (InvertibleSheaf Z) where
  prop_actionObj L _ hC := isElementaryOfSign_iff.mpr fun i ↦
    -- The modifications of `L ⊙ₗ C` are those of `C`, tensored with `L`, by definition
    -- (`actionObj_modification`).
    (isElementaryOfSign_iff.mp hC i).tensorOpenIso L

/-- Restricting the modifications to smaller opens does not change the signs. -/
theorem isElementaryOfSign.restrict {C : ModificationChain n U}
    (hC : isElementaryOfSign n U c γ μ C) (h : ∀ j, V j ≤ U j) :
    isElementaryOfSign n V c γ μ ((ModificationChain.restrict h).obj C) :=
  -- The bundles of the restricted chain are those of `C` by definition (`restrict_obj_bundle`).
  isElementaryOfSign_iff.mpr fun i ↦
    (isElementaryOfSign_iff.mp hC i).restrictOpenHom (h (c i))
      (restrict_obj_modification_hom h C (c i))

/-- **Base change.** Let `γ_i : S ⟶ Z` be affine morphisms and `π : Z ⟶ B` a morphism such that `S`
is flat over `B` along each `γ_i ≫ π`, for instance sections of a separated `π`. Let `g : Z' ⟶ Z` be
the base change of a morphism `b : B' ⟶ B`, and `γ'_i : S' ⟶ Z'` that of `γ_i`. The pullback along
`g` of a chain of elementary modifications along the `γ_i` is one along the `γ'_i`, with the same
signs. -/
protected theorem isElementaryOfSign.pullback {S' Z' B B' : Scheme.{u}} [∀ i, IsAffineHom (γ i)]
    {π : Z ⟶ B} [∀ i, Flat (γ i ≫ π)] {π' : Z' ⟶ B'} {b : B' ⟶ B} {g : Z' ⟶ Z}
    {γ' : I → (S' ⟶ Z')} {φ : I → (S' ⟶ S)} (H : IsPullback g π' π b)
    (Hγ : ∀ i, IsPullback (φ i) (γ' i) (γ i) g) {W : Fin m → Z'.Opens} {C : ModificationChain n U}
    (hC : isElementaryOfSign n U c γ μ C) (h : ∀ j, W j ≤ g ⁻¹ᵁ U j) :
    isElementaryOfSign n W c γ' μ ((ModificationChain.pullback g h).obj C) :=
  -- The bundles of the pulled back chain are the pullbacks of those of `C` by definition
  -- (`pullback_obj_bundle`).
  isElementaryOfSign_iff.mpr fun i ↦
    (isElementaryOfSign_iff.mp hC i).pullbackOpenHom H (Hγ i) (h (c i))
      (pullback_obj_modification_hom _ h C (c i))

/-- **Degrees in a chain of elementary modifications.** Let `γ_i` be sections of a proper morphism
`g : Z ⟶ S` and let `c` be injective, so that each step belongs to at most one `γ_i`. If the steps
of the chain that are not of the form `c i` are defined on all of `Z`, then on every fibre of `g`
the degree of `E_j` is the degree of `E₀` plus the sum of the signs of the steps before `j`. -/
theorem isElementaryOfSign.fiberDegree_bundle [Fintype I] {g : Z ⟶ S} [IsProper g]
    (hγ : ∀ i, γ i ≫ g = 𝟙 S) (hc : c.Injective) (hU : ∀ j, (∀ i, c i ≠ j) → U j = ⊤)
    {C : ModificationChain n U} (hC : isElementaryOfSign n U c γ μ C) (s : S) (j : Fin (m + 1)) :
    fiberDegree g (C.bundle j) s =
      fiberDegree g (C.bundle 0) s + ∑ i with (c i).castSucc < j, (μ i : ℤ) := by
  classical
  induction j using Fin.induction with
  | zero => simp
  | succ j hj =>
    by_cases h : ∃ i, c i = j
    · obtain ⟨i, rfl⟩ := h
      have hi : ({i' | (c i').castSucc < (c i).succ} : Finset I) =
          insert i ({i' | (c i').castSucc < (c i).castSucc} : Finset I) := by
        ext i'
        simp [Fin.castSucc_lt_succ_iff, le_iff_eq_or_lt, hc.eq_iff]
      rw [(isElementaryOfSign_iff.mp hC i).fiberDegree_eq_add (hγ i) s, hj, hi,
        Finset.sum_insert (by simp)]
      ring
    · push Not at h
      have := FiniteLocallyFreeSheaf.isEquivalence_pullback_ι_of_eq_top (hU j h)
      have hi : ({i' | (c i').castSucc < j.succ} : Finset I) =
          ({i' | (c i').castSucc < j.castSucc} : Finset I) := by
        ext i'
        simp [Fin.castSucc_lt_succ_iff, le_iff_eq_or_lt, h i']
      rw [← fiberDegree_congr g ((FiniteLocallyFreeSheaf.pullback _).preimageIso
        (C.modification j)) s, hj, hi]

end TauCeti.AlgebraicGeometry.ModificationChain
