/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import TauCeti.AlgebraicTopology.Cohomology.Local.OrientedProduct
public import TauCeti.AlgebraicTopology.Cohomology.Local.ZeroClass
public import TauCeti.Topology.ContinuousMap.Pi
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension

/-!
# Products of the zero classes of complex coordinates

The zero class of a continuous function `g : B → ℂ` (`ContinuousMap.zeroClass`) is the pull-back of
the generator `γ ∈ H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation. This file multiplies the
zero classes of the coordinates `w₀, …, wₙ` of `ℂⁿ⁺¹ = Fin (n + 1) → ℂ`. A nonzero vector has a
nonzero coordinate, so the relative cup product of the zero classes of the coordinates, nested to
the right,

`κₙ = w₀^* γ ⌣ (w₁^* γ ⌣ ⋯ ⌣ wₙ^* γ) ∈ H²ⁿ⁺²(ℂⁿ⁺¹, ℂⁿ⁺¹ ∖ {0}; ℤ)`

(`TauCeti.complexCoordinateClass`), is a class of the local cohomology of `ℂⁿ⁺¹` at the origin.
The main result is that **it generates** that group, which is free of rank one
(`TauCeti.span_complexCoordinateClass_eq_top`). More precisely, it is the generator selected by an
orientation of `ℂⁿ⁺¹` (`TauCeti.exists_complexCoordinateClass_eq_localCohomologyClass`). The proof
is by induction on `n`: under `ℂⁿ⁺² ≅ ℂ × ℂⁿ⁺¹`, `κₙ₊₁` is the product `γ × κₙ` of local classes
(`TauCeti.complexCoordinateClass_succ_eq_singularCohomologyMap_complZeroPairCross`), and the
product of the generators selected by two orientations is, up to sign, the generator selected by
the product orientation (`Orientation.complZeroPairCross_localCohomologyClass_reindex`).

For a continuous map `G : B → ℂⁿ⁺¹` nonzero off a set `Z`, the pull-back of `κₙ` along
`G : (B, B ∖ Z) ⟶ (ℂⁿ⁺¹, ℂⁿ⁺¹ ∖ {0})` is the **zero class of `G`** (`ContinuousMap.piZeroClass`),
a class of `H²ⁿ⁺²(B, B ∖ Z; ℤ)` supported on the zeros of `G`. It is the relative cup product of
the zero classes of the coordinate functions of `G` (`ContinuousMap.piZeroClass_fin_one`,
`ContinuousMap.piZeroClass_succ`), so its image in `H²ⁿ⁺²(B; ℤ)` is the cup product of their
images (`ContinuousMap.singularCohomologyπ_piZeroClass_succ`). When
`G` is an open embedding vanishing at `x`, its zero class generates the local cohomology
`H²ⁿ⁺²(B, B ∖ {x}; ℤ)` (`ContinuousMap.span_piZeroClass_eq_top_of_isOpenEmbedding`).

This is the local model for products of divisor classes meeting transversally at a point: when
`n + 1` complex lines carry sections which, in frames over a chart centred at `x`, read as the
coordinates of the chart, the product of their relative Euler classes restricts near `x` to the
zero class of the chart. For the facet classes of a toric manifold, whose coordinate sections cut
out the coordinate hyperplanes of the chart at a vertex, this is the local input to the statement
that the product of the facet classes through a vertex generates the top cohomology; that
application is not made here.

## Main definitions

* `TauCeti.complexCoordinateClass`: the product of the zero classes of the coordinates of `ℂⁿ⁺¹`.
* `ContinuousMap.piZeroClass`: the zero class `G^* κₙ ∈ H²ⁿ⁺²(B, B ∖ Z; ℤ)` of a map
  `G : B → ℂⁿ⁺¹` nonzero off `Z`.

## Main results

* `TauCeti.complexCoordinateClass_succ_eq_singularCohomologyMap_complZeroPairCross`: under
  `ℂⁿ⁺² ≅ ℂ × ℂⁿ⁺¹`, `κₙ₊₁` is the product `γ × κₙ` of local classes.
* `TauCeti.exists_complexCoordinateClass_eq_localCohomologyClass`,
  `TauCeti.span_complexCoordinateClass_eq_top`: the product of the zero classes of the coordinates
  is the generator selected by an orientation of `ℂⁿ⁺¹`, so it generates the local cohomology.
* `ContinuousMap.piZeroClass_fin_one`, `ContinuousMap.piZeroClass_succ`: the zero class of `G` is
  the relative cup product of the zero classes of its coordinate functions.
* `ContinuousMap.piZeroClass_id`: the zero class of the identity of `ℂⁿ⁺¹` is
  `TauCeti.complexCoordinateClass`.
* `ContinuousMap.singularCohomologyMap_piZeroClass`: naturality.
* `ContinuousMap.span_piZeroClass_eq_top_of_isOpenEmbedding`: the zero class of an open embedding
  vanishing at `x` generates the local cohomology at `x`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (relative cup and cross products) and Section 3.3 (local orientations).
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.2 (the cohomology ring of a smooth projective toric variety).
-/

public section

noncomputable section

open CategoryTheory Module Set

-- Integral cup products need `ModuleCat ℤ` to be monoidal linear over `ℤ` for the `ℤ`-linear
-- structure found by instance search.
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TauCeti

/-- The coefficients `ULift ℤ` of integral local cohomology. -/
local notation "𝐙" => ModuleCat.of ℤ (ULift ℤ)

/-- The generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation of `ℂ`. -/
local notation "γ" => Complex.orientation.localCohomologyClass Complex.finrank_real_complex

variable {V : Type*} [TopologicalSpace V] [Zero V]

/-- A nonzero vector of `V¹` has nonzero coordinate. -/
theorem mapsTo_eval_zero_compl_zero :
    MapsTo (ContinuousMap.eval 0 : C(Fin 1 → V, V)) ({0}ᶜ : Set (Fin 1 → V)) {0}ᶜ :=
  fun w hw h0 ↦ hw (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)

/-- A nonzero vector of `Vⁿ⁺²` has a nonzero first coordinate or a nonzero tail. -/
theorem compl_zero_subset_eval_zero_union_finTail (n : ℕ) :
    ({0}ᶜ : Set (Fin (n + 2) → V)) ⊆
      (ContinuousMap.eval 0 : C(Fin (n + 2) → V, V)) ⁻¹' {0}ᶜ ∪
        ContinuousMap.finTail (fun _ : Fin (n + 2) ↦ V) ⁻¹' {0}ᶜ := by
  intro w hw
  by_contra h
  simp only [mem_union, mem_preimage, mem_compl_singleton_iff, not_or, not_not,
    ContinuousMap.eval_apply, ContinuousMap.finTail_apply] at h
  have h0 : w 0 = 0 := h.1
  refine hw (funext fun i ↦ Fin.cases h0 (fun j ↦ ?_) i)
  exact congrFun h.2 j

/-- **The product of the zero classes of the complex coordinates.** The class
`κₙ = w₀^* γ ⌣ (w₁^* γ ⌣ ⋯ ⌣ wₙ^* γ) ∈ H²ⁿ⁺²(ℂⁿ⁺¹, ℂⁿ⁺¹ ∖ {0}; ℤ)`, where `γ` is the generator of
`H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation and `wᵢ` is the `i`-th coordinate: for
`n = 0` it is the zero class of the coordinate of `ℂ¹`, and `κₙ₊₁` is the relative cup product of
the zero class of the first coordinate and the pull-back of `κₙ` along the projection forgetting
it, along the multiplication of `ULift ℤ`. It generates the local cohomology of `ℂⁿ⁺¹` at the
origin (`TauCeti.span_complexCoordinateClass_eq_top`). -/
def complexCoordinateClass : (n : ℕ) →
    (TopPair.ofSubset (X := TopCat.of (Fin (n + 1) → ℂ))
      ({0}ᶜ : Set (Fin (n + 1) → ℂ))).singularCohomology 𝐙 ℤ 𝐙 (2 * n + 2)
  | 0 => TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.eval 0)) mapsTo_eval_zero_compl_zero) 2 γ
  | n + 1 => TopCat.singularRelativeCupPullback ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
      (ModuleCat.uliftTensorSelfIso ℤ).hom (TopCat.ofHom (ContinuousMap.eval 0))
      (TopCat.ofHom (ContinuousMap.finTail fun _ : Fin (n + 2) ↦ ℂ)) isOpen_compl_singleton
      isOpen_compl_singleton
      (compl_zero_subset_eval_zero_union_finTail n) 2 (2 * n + 2) (2 * (n + 1) + 2) (by ring) γ
      (complexCoordinateClass n)

/-- For `n = 0`, the product of the zero classes of the coordinates is the zero class of the
coordinate of `ℂ¹`. -/
theorem complexCoordinateClass_zero :
    complexCoordinateClass 0 = TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.eval 0)) mapsTo_eval_zero_compl_zero) 2 γ :=
  (rfl)

/-- The product of the zero classes of the coordinates of `ℂⁿ⁺²` is the relative cup product of the
zero class of the first coordinate and the pull-back of the product for `ℂⁿ⁺¹` along the
projection forgetting the first coordinate. -/
theorem complexCoordinateClass_succ (n : ℕ) :
    complexCoordinateClass (n + 1) = TopCat.singularRelativeCupPullback ℤ
      (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
      (TopCat.ofHom (ContinuousMap.eval 0))
      (TopCat.ofHom (ContinuousMap.finTail fun _ : Fin (n + 2) ↦ ℂ))
      isOpen_compl_singleton isOpen_compl_singleton (compl_zero_subset_eval_zero_union_finTail n) 2
      (2 * n + 2) (2 * (n + 1) + 2) (by ring) γ (complexCoordinateClass n) :=
  (rfl)

/-- `ℂⁿ⁺¹` has real dimension `2n + 2`. -/
theorem finrank_real_fin_succ_complex (n : ℕ) : finrank ℝ (Fin (n + 1) → ℂ) = 2 * n + 1 + 1 := by
  rw [Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- **The product of the zero classes of the coordinates as a product of local classes.** Under
the splitting `ℂⁿ⁺² ≅ ℂ × ℂⁿ⁺¹`, `w ↦ (w₀, (w₁, …, wₙ₊₁))`, inverse to `Fin.consEquivL`, the class
`κₙ₊₁` is the pull-back of the product `γ × κₙ` (`TauCeti.complZeroPairCross`) of the local
classes `γ ∈ H²(ℂ, ℂ ∖ {0}; ℤ)` and `κₙ ∈ H²ⁿ⁺²(ℂⁿ⁺¹, ℂⁿ⁺¹ ∖ {0}; ℤ)`. -/
theorem complexCoordinateClass_succ_eq_singularCohomologyMap_complZeroPairCross (n : ℕ) :
    complexCoordinateClass (n + 1) = TopPair.singularCohomologyMap
      (Fin.consEquivL ℝ fun _ : Fin (n + 2) ↦ ℂ).symm.complZeroPairIso.hom (2 * (n + 1) + 2)
      (complZeroPairCross ℤ ℂ (Fin (n + 1) → ℂ) (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom 2 (2 * n + 2) (2 * (n + 1) + 2) (by ring) γ
        (complexCoordinateClass n)) := by
  rw [complexCoordinateClass_succ, ContinuousLinearEquiv.complZeroPairIso_hom,
    complZeroPairCross_def]
  refine Eq.trans ?_ (TopCat.singularCohomologyMap_singularRelativeCupPullback ℤ _ _ _ _ _ _ _
    _ _ (fun w hw ↦ compl_zero_subset_eval_zero_union_finTail n hw) _ _ _ _ _ _).symm
  -- The two components of the splitting are the first coordinate and the tail, by definition of
  -- `Fin.consEquiv`.
  exact DFunLike.congr_fun (DFunLike.congr_fun (TopCat.singularRelativeCupPullback_congr ℤ _ _
    (by ext; rfl) (by ext; rfl) _ _ _ _ _ _ _ _) γ) (complexCoordinateClass n)

/-- **The product of the zero classes of the coordinates is selected by an orientation.** The
class `κₙ = w₀^* γ ⌣ ⋯ ⌣ wₙ^* γ` (`TauCeti.complexCoordinateClass`) is the generator of
`H²ⁿ⁺²(ℂⁿ⁺¹, ℂⁿ⁺¹ ∖ {0}; ℤ)` selected by one of the two orientations of `ℂⁿ⁺¹`. -/
theorem exists_complexCoordinateClass_eq_localCohomologyClass (n : ℕ) :
    ∃ ω : Orientation ℝ (Fin (n + 1) → ℂ) (Fin (2 * n + 1 + 1)),
      complexCoordinateClass n = ω.localCohomologyClass (finrank_real_fin_succ_complex n) := by
  induction n with
  | zero =>
    -- The coordinate of `ℂ¹` is a linear equivalence `e : ℂ¹ ≃ ℂ`, and `γ` is selected by the
    -- orientation of `ℂ` transported from one of `ℂ¹`.
    let e : (Fin 1 → ℂ) ≃L[ℝ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ
    obtain ⟨ω, hω⟩ := (Orientation.map (Fin 2) e.toLinearEquiv).surjective Complex.orientation
    refine ⟨ω, ?_⟩
    have he : TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.eval 0))
        mapsTo_eval_zero_compl_zero = e.complZeroPairIso.hom := by
      rw [ContinuousLinearEquiv.complZeroPairIso_hom]
      -- `e` is evaluation at the unique index `0`, so the two maps agree by definition.
      rfl
    rw [complexCoordinateClass_zero, he, ← Orientation.singularCohomologyMap_localCohomologyClass e
      ω (finrank_real_fin_succ_complex 0) Complex.finrank_real_complex, hω]
  | succ n ih =>
    obtain ⟨ω, hω⟩ := ih
    -- Split off the first coordinate: `e : ℂⁿ⁺² ≃ ℂ × ℂⁿ⁺¹`, `w ↦ (w₀, (w₁, …, wₙ₊₁))`.
    let e : (Fin (n + 2) → ℂ) ≃L[ℝ] ℂ × (Fin (n + 1) → ℂ) :=
      (Fin.consEquivL ℝ fun _ : Fin (n + 2) ↦ ℂ).symm
    have h : 1 + 1 + (2 * n + 1 + 1) = 2 * (n + 1) + 1 + 1 := by ring
    -- The product of `γ` and the generator selected by `ω` is the generator selected by the
    -- product orientation, up to sign.
    have hcross : complZeroPairCross ℤ ℂ (Fin (n + 1) → ℂ) (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom 2 (2 * n + 2) (2 * (n + 1) + 2) (by ring) γ
        (complexCoordinateClass n) = (-1 : ℤ) ^ ((1 + 1) * (2 * n + 1 + 1)) •
          (Orientation.reindex ℝ (ℂ × (Fin (n + 1) → ℂ)) (finCongr h)
            (Complex.orientation.prod ω Complex.finrank_real_complex
              (finrank_real_fin_succ_complex n))).localCohomologyClass
            (finrank_prod_eq_succ Complex.finrank_real_complex (finrank_real_fin_succ_complex n)
              h) := by
      rw [hω]
      exact Orientation.complZeroPairCross_localCohomologyClass_reindex Complex.orientation ω
        Complex.finrank_real_complex (finrank_real_fin_succ_complex n) h
    obtain ⟨ω', hω'⟩ := (Orientation.map (Fin (2 * (n + 1) + 1 + 1)) e.toLinearEquiv).surjective
      (Orientation.reindex ℝ (ℂ × (Fin (n + 1) → ℂ)) (finCongr h)
        (Complex.orientation.prod ω Complex.finrank_real_complex
          (finrank_real_fin_succ_complex n)))
    -- `κₙ₊₁` is the pull-back of that product along `e`.
    rw [complexCoordinateClass_succ_eq_singularCohomologyMap_complZeroPairCross, hcross, map_zsmul,
      ← hω', Orientation.singularCohomologyMap_localCohomologyClass e
      ω' (finrank_real_fin_succ_complex (n + 1))]
    -- The sign is absorbed by the choice of orientation.
    rcases neg_one_pow_eq_or ℤ ((1 + 1) * (2 * n + 1 + 1)) with hs | hs
    · exact ⟨ω', by rw [hs, one_zsmul]⟩
    · exact ⟨-ω', by rw [hs, neg_one_zsmul, Orientation.localCohomologyClass_neg]⟩

/-- **The product of the zero classes of the complex coordinates generates local cohomology.**
The class `κₙ = w₀^* γ ⌣ ⋯ ⌣ wₙ^* γ` (`TauCeti.complexCoordinateClass`) generates
`H²ⁿ⁺²(ℂⁿ⁺¹, ℂⁿ⁺¹ ∖ {0}; ℤ) ≅ ℤ`. -/
theorem span_complexCoordinateClass_eq_top (n : ℕ) :
    Submodule.span ℤ {complexCoordinateClass n} = ⊤ := by
  obtain ⟨ω, hω⟩ := exists_complexCoordinateClass_eq_localCohomologyClass n
  rw [hω]
  exact ω.span_localCohomologyClass _

end TauCeti

namespace ContinuousMap

open TauCeti

/-- The coefficients `ULift ℤ` of integral relative cohomology. -/
local notation "𝐙" => ModuleCat.of ℤ (ULift ℤ)

/-- The generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex orientation of `ℂ`. -/
local notation "γ" => Complex.orientation.localCohomologyClass Complex.finrank_real_complex

variable {B : Type} [TopologicalSpace B] {n : ℕ} {V : Type*} [TopologicalSpace V] [Zero V]

/-- **The zero class of a map to `ℂⁿ⁺¹`.** For a continuous `G : B → ℂⁿ⁺¹` nonzero off `Z`, the
pull-back along the map of pairs `G : (B, B ∖ Z) ⟶ (ℂⁿ⁺¹, ℂⁿ⁺¹ ∖ {0})` of the product
`κₙ = w₀^* γ ⌣ ⋯ ⌣ wₙ^* γ` of the zero classes of the coordinates
(`TauCeti.complexCoordinateClass`), a class of `H²ⁿ⁺²(B, B ∖ Z; ℤ)`. It is the relative cup
product of the zero classes of the coordinate functions of `G` (`ContinuousMap.piZeroClass_fin_one`,
`ContinuousMap.piZeroClass_succ`). -/
def piZeroClass (G : C(B, Fin (n + 1) → ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, G b ≠ 0) :
    (TopPair.ofSubset (Zᶜ : Set (TopCat.of B))).singularCohomology 𝐙 ℤ 𝐙 (2 * n + 2) :=
  TopPair.singularCohomologyMap
    (TopPair.ofSubsetMap (TopCat.ofHom G) (G.mapsTo_compl_compl_zero hZ)) (2 * n + 2)
    (complexCoordinateClass n)

theorem piZeroClass_def (G : C(B, Fin (n + 1) → ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, G b ≠ 0) :
    G.piZeroClass hZ = TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (TopCat.ofHom G) (G.mapsTo_compl_compl_zero hZ)) (2 * n + 2)
      (complexCoordinateClass n) :=
  (rfl)

/-- The zero class of the identity of `ℂⁿ⁺¹`, nonzero off the origin, is the product
`κₙ = w₀^* γ ⌣ ⋯ ⌣ wₙ^* γ` of the zero classes of the coordinates
(`TauCeti.complexCoordinateClass`). -/
@[simp]
theorem piZeroClass_id :
    (ContinuousMap.id (Fin (n + 1) → ℂ)).piZeroClass (Z := {0}) (fun _ hz ↦ by simpa using hz) =
      complexCoordinateClass n := by
  rw [piZeroClass_def, show TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.id _)) _ = 𝟙 _ from
    TopPair.ofSubsetMap_id _, TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]

/-- **Naturality of the zero class of a map to `ℂⁿ⁺¹`.** Pulling the zero class of `G` back along
a map of pairs `h : (B', B' ∖ Z') ⟶ (B, B ∖ Z)` gives the zero class of `G ∘ h`. -/
theorem singularCohomologyMap_piZeroClass {B' : Type} [TopologicalSpace B'] (h : C(B', B))
    {Z : Set B} {Z' : Set B'} (hh : MapsTo h Z'ᶜ Zᶜ) (G : C(B, Fin (n + 1) → ℂ))
    (hZ : ∀ b ∉ Z, G b ≠ 0) (hZ' : ∀ b ∉ Z', G.comp h b ≠ 0) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of B') (Y := TopCat.of B) (TopCat.ofHom h) hh)
        (2 * n + 2) (G.piZeroClass hZ) =
      (G.comp h).piZeroClass hZ' := by
  rw [piZeroClass_def, piZeroClass_def, ← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq (g'' := TopCat.ofHom (G.comp h)) _ _
      ((G.comp h).mapsTo_compl_compl_zero hZ') (by ext; rfl)]

/-- A map to `V¹` nonzero off `Z` has coordinate nonzero off `Z`. -/
theorem eval_zero_comp_ne_zero (G : C(B, Fin 1 → V)) {Z : Set B} (hZ : ∀ b ∉ Z, G b ≠ 0) :
    ∀ b ∉ Z, (ContinuousMap.eval 0).comp G b ≠ 0 :=
  fun b hb ↦ mapsTo_eval_zero_compl_zero (hZ b hb)

/-- **The zero class of a map to `ℂ¹`** is the zero class of its coordinate. -/
@[simp]
theorem piZeroClass_fin_one (G : C(B, Fin 1 → ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, G b ≠ 0) :
    G.piZeroClass hZ = ((ContinuousMap.eval 0).comp G).zeroClass (G.eval_zero_comp_ne_zero hZ) := by
  rw [piZeroClass_def, complexCoordinateClass_zero, zeroClass_def,
    ← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
      (g'' := TopCat.ofHom ((ContinuousMap.eval 0).comp G)) _ _
      (((ContinuousMap.eval 0).comp G).mapsTo_compl_compl_zero (G.eval_zero_comp_ne_zero hZ))
      (by ext; rfl)]

/-- A map to `Vⁿ⁺²` nonzero off `Z` has, at each point off `Z`, a nonzero first coordinate or
nonzero remaining coordinates. -/
theorem mapsTo_compl_eval_zero_union_finTail (G : C(B, Fin (n + 2) → V)) {Z : Set B}
    (hZ : ∀ b ∉ Z, G b ≠ 0) :
    MapsTo (𝟙 (TopCat.of B)) Zᶜ ({b | (ContinuousMap.eval 0).comp G b = 0}ᶜ ∪
      {b | (ContinuousMap.finTail fun _ : Fin (n + 2) ↦ V).comp G b = 0}ᶜ) := by
  intro b hb
  exact compl_zero_subset_eval_zero_union_finTail n (show G b ∈ ({0}ᶜ : Set _) from hZ b hb)

/-- **The zero class of a map to `ℂⁿ⁺²` is a relative cup product.** For `G : B → ℂⁿ⁺²` nonzero
off `Z`, its zero class is the restriction to `(B, B ∖ Z)` of the relative cup product, along the
multiplication of `ULift ℤ`, of the zero class of its first coordinate `G₀`, a class of
`H²(B, B ∖ {G₀ = 0}; ℤ)`, and the zero class of its remaining coordinates `G'`, a class of
`H²ⁿ⁺²(B, B ∖ {G' = 0}; ℤ)`. -/
theorem piZeroClass_succ (G : C(B, Fin (n + 2) → ℂ)) {Z : Set B} (hZ : ∀ b ∉ Z, G b ≠ 0) :
    G.piZeroClass hZ = TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of B)) (G.mapsTo_compl_eval_zero_union_finTail hZ))
        (2 * (n + 1) + 2)
      (TopCat.singularRelativeCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom
        ({b | (ContinuousMap.eval 0).comp G b = 0}ᶜ : Set (TopCat.of B))
        ({b | (ContinuousMap.finTail fun _ : Fin (n + 2) ↦ ℂ).comp G b = 0}ᶜ : Set (TopCat.of B))
        (TopCat.quasiIso_cochainComplexMap_smallSingularSubcomplexPairToUnion 𝐙 ℤ 𝐙 _ _
          ((isOpen_ne_fun ((ContinuousMap.eval 0).comp G).continuous continuous_const).preimage
            continuous_subtypeVal)
          ((isOpen_ne_fun ((ContinuousMap.finTail fun _ : Fin (n + 2) ↦ ℂ).comp G).continuous
            continuous_const).preimage continuous_subtypeVal))
        2 (2 * n + 2) (2 * (n + 1) + 2) (by ring)
        (((ContinuousMap.eval 0).comp G).zeroClass
          (Z := {b | (ContinuousMap.eval 0).comp G b = 0}) fun _ hb ↦ hb)
        (((ContinuousMap.finTail fun _ : Fin (n + 2) ↦ ℂ).comp G).piZeroClass
          (Z := {b | (ContinuousMap.finTail fun _ : Fin (n + 2) ↦ ℂ).comp G b = 0})
          fun _ hb ↦ hb)) := by
  rw [piZeroClass_def, piZeroClass_def, zeroClass_def, complexCoordinateClass_succ]
  refine (TopCat.singularCohomologyMap_singularRelativeCupPullback ℤ _ _ _ _ _ _ _ (TopCat.ofHom G)
    _ (fun b hb ↦ compl_zero_subset_eval_zero_union_finTail n (show G b ∈ {0}ᶜ from hZ b hb)) _ _
    _ _ _ _).trans ?_
  -- The two sides differ only in how the coordinate maps of `G` are written, `ofHom G ≫ ofHom f`
  -- against `ofHom (f.comp G)`, and in their preimages of `{0}ᶜ`, written `{b | f.comp G b = 0}ᶜ`
  -- on the right; these agree by unfolding `TopCat.ofHom`, composition and preimages.
  exact (TopCat.singularRelativeCupPullback_apply ℤ _ _ _ _ _ _ _ _ _ _ _ _ _).trans rfl

/-- **The zero class of a map to `ℂⁿ⁺²` in absolute cohomology.** The image in `H²ⁿ⁺⁴(B; ℤ)` of the
zero class of `G : B → ℂⁿ⁺²` is the cup product, along the multiplication of `ULift ℤ`, of the
images of the zero classes of its first coordinate `G₀` and of its remaining coordinates `G'`. -/
theorem singularCohomologyπ_piZeroClass_succ (G : C(B, Fin (n + 2) → ℂ)) {Z : Set B}
    (hZ : ∀ b ∉ Z, G b ≠ 0) :
    (TopPair.ofSubset (Zᶜ : Set (TopCat.of B))).singularCohomologyπ 𝐙 ℤ 𝐙 (2 * (n + 1) + 2)
        (G.piZeroClass hZ) =
      (TopCat.of B).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom 2 (2 * n + 2) (2 * (n + 1) + 2) (by ring)
        ((TopPair.ofSubset ({b | (ContinuousMap.eval 0).comp G b = 0}ᶜ :
          Set (TopCat.of B))).singularCohomologyπ 𝐙 ℤ 𝐙 2
          (((ContinuousMap.eval 0).comp G).zeroClass fun _ hb ↦ hb))
        ((TopPair.ofSubset ({b | (ContinuousMap.finTail fun _ : Fin (n + 2) ↦ ℂ).comp G b = 0}ᶜ :
          Set (TopCat.of B))).singularCohomologyπ 𝐙 ℤ 𝐙 (2 * n + 2)
          (((ContinuousMap.finTail fun _ : Fin (n + 2) ↦ ℂ).comp G).piZeroClass
            fun _ hb ↦ hb)) := by
  rw [piZeroClass_succ, TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap,
    TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply,
    TopCat.singularCohomologyπ_singularRelativeCup]

/-- **The zero class of an open embedding generates the local cohomology.** If
`G : B → ℂⁿ⁺¹` is an open embedding with `G x = 0`, then `G` vanishes only at `x`, and its zero
class generates `H²ⁿ⁺²(B, B ∖ {x}; ℤ) ≅ ℤ`. -/
theorem span_piZeroClass_eq_top_of_isOpenEmbedding (G : C(B, Fin (n + 1) → ℂ))
    (hG : Topology.IsOpenEmbedding G) {x : B} (hx : G x = 0) :
    Submodule.span ℤ {(G.piZeroClass (Z := {x})
      fun _ hb h0 ↦ hb (hG.injective (h0.trans hx.symm)))} = ⊤ := by
  -- By excision, pulling back along `G` is an isomorphism from the local cohomology of `ℂⁿ⁺¹` at
  -- `G x = 0` to that of `B` at `x`.
  obtain ⟨T, hT, hiso⟩ : ∃ T : Set (Fin (n + 1) → ℂ), T = {G x} ∧
      ∀ hm, IsIso (TopPair.singularCohomologyMap (R := 𝐙) (k := ℤ) (M := 𝐙)
        (TopPair.ofSubsetMap (X := TopCat.of B) (Y := TopCat.of (Fin (n + 1) → ℂ))
          (B := ({x}ᶜ : Set B)) (B' := Tᶜ) (TopCat.ofHom G) hm) (2 * n + 2)) :=
    ⟨_, rfl, fun _ ↦ TopCat.isIso_singularCohomologyMap_ofSubsetMap_compl_singleton (R := 𝐙)
      (k := ℤ) (M := 𝐙) (U := TopCat.of B) (X := TopCat.of (Fin (n + 1) → ℂ))
      (f := TopCat.ofHom G) hG x (2 * n + 2)⟩
  rw [hx] at hT
  subst hT
  rw [piZeroClass_def]
  exact (@asIso _ _ _ _ _ (hiso (G.mapsTo_compl_compl_zero fun _ hb h0 ↦
    hb (hG.injective (h0.trans hx.symm))))).toLinearEquiv.span_singleton_apply_eq_top_iff.2
      (span_complexCoordinateClass_eq_top n)

end ContinuousMap
