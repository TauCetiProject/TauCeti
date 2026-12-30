/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Datum
public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.ModTwoDegree
import TauCeti.Geometry.Manifold.CollapsePoints
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Perturbation

/-!
# Umkehr maps, direct maps and the degree formula between DG Morse data of closed manifolds

Let `j : M → M'` be a continuous map between closed manifolds with maps `p₀ : M → Y₀` and
`p₁ : M' → Y` to based spaces, `g : Y₀ → Y` a based map, and `Hj` a homotopy from `g ∘ p₀` to
`p₁ ∘ j`. For a DG local system `𝓕` on `(Y, y₀)` there are a direct map `j_*` and an Umkehr map
`j_!` between the DG Morse homology of `M` with coefficients in `p₀^* g^* 𝓕` and that of `M'` with
coefficients in `p₁^* 𝓕`,

`j_* : H_k(M; 𝓕) → H_k(M'; 𝓕)` and `j_! : H_k(M'; 𝓕) → H_{k + m - m'}(M; 𝓕)`, `m = dim M`,
`m' = dim M'`.

They are constructed in `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom` and
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom` from Morse data on `M` and `M'`, a
Morse–Smale map, evaluation maps, and chain systems. This file bundles these choices, over any
commutative ring, and proves that they exist for coefficients in a ring whose only unit is `1`, such
as `ZMod 2`. No orientation is needed there.

* A **continuation datum** (`TauCeti.DGMorseDatum.ContinuationDatum`) along a Morse–Smale map
  between two DG Morse data `D₀` and `D₁` is a chain system on the continuation spaces which
  represents their fundamental classes, with a marked homotopy. It defines a direct map between the
  complexes of `D₀` and `D₁`, and an Umkehr map between those of the opposite data.
* A **map datum** (`TauCeti.DGMorseDatum.MapDatum`) along `j` is a map homotopic to `j` with
  continuation data between `D₀` and `D₁` and between their opposites. So it defines an Umkehr map
  and a direct map between the same two complexes, those of `-f₀` and `-f₁`, in opposite directions.

The map of a map datum has to be Morse–Smale for `(X₀, X₁)` and for `(-X₀, -X₁)`. Each condition
holds for almost every member of a suitable family of small perturbations of a smooth map, so both
can be achieved at once
(`TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmaleMap_and_neg_homotopic`). The evaluation map of
`D₁` has to send the images of the critical points of `f₀` to `y₀` as well as those of `f₁`. This
fails for a given `D₁` in general, and is achieved by replacing its evaluation map by a homotopic
one (`TauCeti.DGMorseDatum.exists_nonempty_mapDatum`).

The main result is the **degree formula** `j_* j_! = d · Id` on the DG Morse homology of `M'`, when
`M` and `M'` have the same dimension, `M'` is connected and `p₁` is a weak homotopy equivalence. The
degree `d` is read on singular homology with coefficients in the ring, `j_*[M] = d • [M']`. For
fixed Morse data this is
`homologyMap_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_eq_smul`, in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`. It assumes chain systems representing fundamental
classes of the continuation spaces and of the Latour cells, and that the DG Morse complex of `-f₁`
with coefficients in the loop chains is a Brown model. Here these are part of the data or are
proved.

## Main definitions

* `TauCeti.DGMorseDatum.ContinuationDatum`, with `TauCeti.DGMorseDatum.ContinuationDatum.directHom`
  and `TauCeti.DGMorseDatum.ContinuationDatum.umkehrHom`.
* `TauCeti.DGMorseDatum.MapDatum`, with `TauCeti.DGMorseDatum.MapDatum.directHom` and
  `TauCeti.DGMorseDatum.MapDatum.umkehrHom`.

## Main results

* `TauCeti.DGMorseDatum.nonempty_continuationDatum`: continuation data exist along Morse–Smale maps.
* `TauCeti.DGMorseDatum.exists_nonempty_mapDatum`, `TauCeti.DGMorseDatum.exists_mapDatum`: map data
  exist along every continuous map.
* `TauCeti.DGMorseDatum.exists_mapDatum_comp`: map data exist along two composable maps and their
  composite, with composable Morse–Smale maps.
* `TauCeti.DGMorseDatum.MapDatum.nonempty_homotopy_umkehrHom_comp_directHom_smul_id`,
  `TauCeti.DGMorseDatum.MapDatum.homologyMap_umkehrHom_comp_directHom_eq_smul`: the degree formula
  for a map datum.
* `TauCeti.IsMorse.exists_homologyMap_umkehrHom_comp_directHom_eq_smul`: the degree formula along
  every continuous map, for all Morse functions.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6, 9 and 10
  (Proposition 10.6.1).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Module Set
open scoped ContDiff Manifold

namespace TauCeti

universe uM

namespace DGMorseDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {k : Type} [CommRing k]

/-! ### Continuation data along a map -/

section ContinuationDatum

variable {Y₀ : Type*} [TopologicalSpace Y₀] {p₀ : C(M, Y₀)} {x₀ : Y₀}
  {Y : Type*} [TopologicalSpace Y] {p₁ : C(M', Y)} {y₀ : Y}

/-- **A continuation datum** along a map `φ : M → M'`, between DG Morse data `D₀` of `M` and `D₁` of
`M'`: a proof that `φ` is Morse–Smale for the two pseudo-gradients, a chain system on the spaces of
continuation trajectories along `φ` which represents their fundamental classes
(`TauCeti.DGMorseRegionDatum.RepresentingContinuation`), and a marked homotopy for the change of the
evaluation map of `D₀`.

Over a ring whose only unit is `1`, such as `ZMod 2`, the fundamental classes of the continuation
spaces are unique, so no choice of orientations is involved. Over a ring with other units, they are
not required to be compatible with orientations. -/
structure ContinuationDatum (D₀ : DGMorseDatum E p₀ x₀ k) (D₁ : DGMorseDatum E' p₁ y₀ k)
    (φ : C(M, M')) extends DGMorseRegionDatum.RepresentingContinuation D₀ D₁ φ where
  /-- The marked homotopy for the change of evaluation map on `M`. -/
  markedHomotopy : D₀.chainSystem.MarkedHomotopy
    (D₀.isAdapted.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp D₀.isMorse
      D₀.subset_closure_range_level D₀.level_ne)

variable {D₀ : DGMorseDatum E p₀ x₀ k} {D₁ : DGMorseDatum E' p₁ y₀ k} {φ : C(M, M')}

/-- **Continuation data exist along Morse–Smale maps** of class `C¹`, with coefficients in a ring
whose only unit is `1`. -/
theorem nonempty_continuationDatum [Subsingleton kˣ]
    (h : IsAdaptedPseudoGradient.IsMorseSmaleMap D₀.isAdapted D₁.isAdapted φ)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) : Nonempty (D₀.ContinuationDatum D₁ φ) := by
  obtain ⟨Tm⟩ := TwistingChainSystem.nonempty_markedHomotopy
    (D₀.isAdapted.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp D₀.isMorse
      D₀.subset_closure_range_level D₀.level_ne) D₀.chainSystem
    (D₀.isAdapted.morseBrokenTrajectorySpaceComp_assoc D₀.level_ne)
  obtain ⟨T⟩ := DGMorseRegionDatum.nonempty_representingContinuation h hφ
  exact ⟨⟨T, Tm⟩⟩

namespace ContinuationDatum

variable {Y : Type} [TopologicalSpace Y] {p₁ : C(M', Y)} {y₀ : Y} {D₁ : DGMorseDatum E' p₁ y₀ k}
  [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]
  (T : D₀.ContinuationDatum D₁ φ) (g : C(Y₀, Y)) (hg : g x₀ = y₀)
  (h : ∀ x : criticalPoints 𝓘(ℝ, E) D₀.morseFunction, D₁.evalMap (φ x) = y₀)
  (H : (g.comp D₀.evalMap).Homotopy (D₁.evalMap.comp φ))

/-- **The direct map of a continuation datum** along `φ : M → M'`, for a based map `g : Y₀ → Y` and
a homotopy `H` between the evaluation maps: a natural transformation `C(M; g^* 𝓕) → C(M'; 𝓕)` of
functors of the DG local system `𝓕` on `(Y, y₀)`. -/
def directHom : DGLocalSystem.pullback k g hg ⋙ D₀.dgMorseComplexFunctor ⟶
    D₁.dgMorseComplexFunctor :=
  D₀.isAdapted.dgMorseComplexFunctorDirectHom φ D₁.isAdapted D₀.isMorseSmale D₁.isMorseSmale
    D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
    D₁.subset_closure_range_level D₀.evalMap_eq h D₁.evalMap_eq g hg H T.markedHomotopy
    T.chainSystem

/-- The direct map of a continuation datum at a DG local system is the direct map
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom` of its chain system. -/
@[simp]
theorem directHom_app (𝓕 : DGLocalSystem Y y₀ k) :
    (T.directHom g hg h H).app 𝓕 =
      D₀.isAdapted.dgMorseComplexDirectHom φ D₁.isAdapted D₀.isMorseSmale D₁.isMorseSmale
        D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
        D₁.subset_closure_range_level D₀.evalMap_eq h D₁.evalMap_eq g hg H T.markedHomotopy
        T.chainSystem 𝓕 :=
  D₀.isAdapted.dgMorseComplexFunctorDirectHom_app φ D₁.isAdapted D₀.isMorseSmale D₁.isMorseSmale
    D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
    D₁.subset_closure_range_level D₀.evalMap_eq h D₁.evalMap_eq g hg H T.markedHomotopy
    T.chainSystem 𝓕

/-- **The Umkehr map of a continuation datum** along `φ : M → M'`, for a based map `g : Y₀ → Y` and
a homotopy `H` between the evaluation maps: a natural transformation from the DG Morse complex
`C(M'; 𝓕)` of the opposite of `D₁` to the DG Morse complex `C(M; g^* 𝓕)` of the opposite of `D₀`,
shifted by `dim M' - dim M`. -/
def umkehrHom : D₁.neg.dgMorseComplexFunctor ⟶
    DGLocalSystem.pullback k g hg ⋙ D₀.neg.dgMorseComplexFunctor ⋙
      shiftFunctor _ ((finrank ℝ E' : ℤ) - finrank ℝ E) where
  app 𝓕 := D₀.isAdapted.dgMorseComplexUmkehrHom φ D₁.isAdapted D₀.isMorseSmale D₁.isMorseSmale
    D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
    D₁.subset_closure_range_level D₀.evalMap_eq h D₁.evalMap_eq g hg H T.markedHomotopy
    T.chainSystem 𝓕
  naturality _ _ ψ := D₀.isAdapted.dgMorseComplexUmkehrHom_naturality φ D₁.isAdapted
    D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne
    D₀.subset_closure_range_level D₁.subset_closure_range_level D₀.evalMap_eq h D₁.evalMap_eq g hg H
    T.markedHomotopy T.chainSystem ψ

/-- The Umkehr map of a continuation datum at a DG local system is the Umkehr map
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom` of its chain system. -/
@[simp]
theorem umkehrHom_app (𝓕 : DGLocalSystem Y y₀ k) :
    (T.umkehrHom g hg h H).app 𝓕 =
      D₀.isAdapted.dgMorseComplexUmkehrHom φ D₁.isAdapted D₀.isMorseSmale D₁.isMorseSmale
        D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
        D₁.subset_closure_range_level D₀.evalMap_eq h D₁.evalMap_eq g hg H T.markedHomotopy
        T.chainSystem 𝓕 :=
  (rfl)

end ContinuationDatum

end ContinuationDatum

/-! ### Map data -/

section MapDatum

variable {Y₀ : Type*} [TopologicalSpace Y₀] {p₀ : C(M, Y₀)} {x₀ : Y₀}
  {Y : Type*} [TopologicalSpace Y] {p₁ : C(M', Y)} {y₀ : Y}

/-- **A map datum** along a continuous map `j : M → M'`, between DG Morse data `D₀` of `M` and `D₁`
of `M'`, for a map `g : Y₀ → Y` and a homotopy `Hj` from `g ∘ p₀` to `p₁ ∘ j`: the choices from
which the Umkehr map and the direct map along `j` are built. They are a map of class `C¹` homotopic
to `j`, whose composite with the evaluation map of `D₁` sends the critical points of `D₀` to `y₀`,
and continuation data along it, between `D₀` and `D₁` for the Umkehr map and between the opposite
data for the direct map.

Over a ring with units other than `1`, the fundamental classes represented by the two continuation
data are not required to be compatible with orientations or with each other. -/
structure MapDatum (D₀ : DGMorseDatum E p₀ x₀ k) (D₁ : DGMorseDatum E' p₁ y₀ k) (j : C(M, M'))
    (g : C(Y₀, Y)) (Hj : (g.comp p₀).Homotopy (p₁.comp j)) where
  /-- The Morse–Smale map. -/
  map : C(M, M')
  contMDiff_map : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 map
  /-- The homotopy from `j` to the Morse–Smale map. -/
  mapHomotopy : j.Homotopy map
  evalMap_map_eq : ∀ x : criticalPoints 𝓘(ℝ, E) D₀.morseFunction, D₁.evalMap (map x) = y₀
  /-- The continuation datum for the two pseudo-gradients. -/
  continuation : D₀.ContinuationDatum D₁ map
  /-- The continuation datum for the negatives of the two pseudo-gradients. -/
  negContinuation : D₀.neg.ContinuationDatum D₁.neg map

variable {D₀ : DGMorseDatum E p₀ x₀ k} {D₁ : DGMorseDatum E' p₁ y₀ k}
  {j : C(M, M')} {g : C(Y₀, Y)} {Hj : (g.comp p₀).Homotopy (p₁.comp j)}

/-- **The evaluation map can be changed to send finitely many more points to the base point.** Let
`D` be a DG Morse datum of a closed manifold `M` with a map `p : M → Y`, and `S` a finite set of
points of `M` which `p` sends into the path component of `y₀`. Then `p` is homotopic to a map which
sends `S` and the critical points to `y₀`, and which can thus replace the evaluation map of `D`. -/
theorem exists_eval_eq_of_joined (D₁ : DGMorseDatum E' p₁ y₀ k) {S : Set M'} (hS : S.Finite)
    (h : ∀ x ∈ S, Joined (p₁ x) y₀) :
    ∃ (θ : C((univ : Set M'), Y)) (_ : (p₁.restrict univ).Homotopy θ),
      (∀ x : criticalPointsIn 𝓘(ℝ, E') D₁.morseFunction univ, θ ⟨x, x.property⟩ = y₀) ∧
      ∀ x ∈ S, θ ⟨x, mem_univ x⟩ = y₀ := by
  obtain ⟨θ, ⟨G⟩, hθ⟩ := Set.Finite.exists_homotopic_apply_eq_of_joined 𝓘(ℝ, E')
    (S := criticalPoints 𝓘(ℝ, E') D₁.morseFunction ∪ S)
    (D₁.isMorse.finite_criticalPoints.union hS) p₁ (y₀ := y₀) <| by
      rintro _ (hx | hx)
      · rw [← D₁.evalMap_eq ⟨_, hx⟩]
        exact ⟨D₁.evalMapHomotopy.evalAt _⟩
      · exact h _ hx
  exact ⟨θ.restrict univ, G.symm.compContinuousMap (.subtypeVal univ),
    fun x ↦ hθ _ (.inl x.val.property), fun x hx ↦ hθ _ (.inr hx)⟩

omit [CompactSpace M] [T2Space M] [CompactSpace M'] [T2Space M'] in
/-- A map `φ` homotopic to `j` sends a point `x` with `p₀ x` in the path component of `x₀` to a
point with `p₁ (φ x)` in the path component of `y₀`. -/
private theorem joined_apply_of_homotopy (hg : g x₀ = y₀) (Hj : (g.comp p₀).Homotopy (p₁.comp j))
    {φ : C(M, M')} (F : j.Homotopy φ) {x : M} (hx : Joined (p₀ x) x₀) : Joined (p₁ (φ x)) y₀ := by
  have h₁ : Joined (g (p₀ x)) (g x₀) := hx.map g.continuous
  have h₂ : Joined (p₁ (j x)) (p₁ (φ x)) := Joined.map ⟨F.evalAt x⟩ p₁.continuous
  rw [hg] at h₁
  exact h₂.symm.trans (Joined.symm ⟨Hj.evalAt x⟩ |>.trans h₁)

/-- **Map data exist along every continuous map**, after changing the evaluation map of the target.
Let `D₀` and `D₁` be DG Morse data of `M` and `M'`, with coefficients in a ring whose only unit is
`1`, such as `ZMod 2`. Along every continuous map `j : M → M'`, with a based map `g` and a homotopy
from `g ∘ p₀` to `p₁ ∘ j`, there is a map datum from `D₀` to the datum obtained from `D₁` by
replacing its evaluation map by a homotopic one. -/
theorem exists_nonempty_mapDatum [Subsingleton kˣ] (D₀ : DGMorseDatum E p₀ x₀ k)
    (D₁ : DGMorseDatum E' p₁ y₀ k) (j : C(M, M')) (hg : g x₀ = y₀)
    (Hj : (g.comp p₀).Homotopy (p₁.comp j)) :
    ∃ (θ : C((univ : Set M'), Y)) (Hθ : (p₁.restrict univ).Homotopy θ)
      (hθ : ∀ x : criticalPointsIn 𝓘(ℝ, E') D₁.morseFunction univ, θ ⟨x, x.property⟩ = y₀),
      Nonempty (D₀.MapDatum { D₁ with eval := θ, evalHomotopy := Hθ, eval_eq := hθ } j g Hj) := by
  obtain ⟨φ, hφ, hMS, hMS', ⟨F⟩⟩ := D₀.isAdapted.exists_isMorseSmaleMap_and_neg_homotopic
    D₁.isAdapted D₀.isMorse D₁.isMorse j
  have hφ₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ := hφ.of_le (by simp)
  obtain ⟨θ, Hθ, hθ, hθφ⟩ := D₁.exists_eval_eq_of_joined
    (S := φ '' criticalPoints 𝓘(ℝ, E) D₀.morseFunction)
    (D₀.isMorse.finite_criticalPoints.image _) <| by
      rintro _ ⟨x, hx, rfl⟩
      exact joined_apply_of_homotopy hg Hj F (D₀.joined_apply_base ⟨x, hx⟩)
  let D : DGMorseDatum E' p₁ y₀ k := { D₁ with eval := θ, evalHomotopy := Hθ, eval_eq := hθ }
  obtain ⟨T⟩ := nonempty_continuationDatum (D₀ := D₀) (D₁ := D) hMS hφ₁
  obtain ⟨T'⟩ := nonempty_continuationDatum (D₀ := D₀.neg) (D₁ := D.neg) hMS' hφ₁
  exact ⟨_, _, D.eval_eq, ⟨⟨φ, hφ₁, F, fun x ↦ hθφ _ ⟨x, x.property, rfl⟩, T, T'⟩⟩⟩

/-- **DG Morse data and map data exist along every continuous map** `j : M → M'`, for all Morse
functions `f₀` on `M` and `f₁` on `M'`, with coefficients in a ring whose only unit is `1`, such as
`ZMod 2`. The critical points have to be sent by `p₀` and `p₁` to points which can be joined to the
base points. -/
theorem exists_mapDatum [Subsingleton kˣ] {f₀ : M → ℝ} {f₁ : M' → ℝ}
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (h₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, Joined (p₀ x) x₀)
    (h₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, Joined (p₁ x) y₀) (j : C(M, M')) (hg : g x₀ = y₀)
    (Hj : (g.comp p₀).Homotopy (p₁.comp j)) :
    ∃ (D₀ : DGMorseDatum E p₀ x₀ k) (D₁ : DGMorseDatum E' p₁ y₀ k),
      D₀.morseFunction = f₀ ∧ D₁.morseFunction = f₁ ∧ Nonempty (D₀.MapDatum D₁ j g Hj) := by
  obtain ⟨D₀, h₀, -⟩ := exists_morseFunction_eq (k := k) hf₀ h₀
  obtain ⟨D₁, h₁, -⟩ := exists_morseFunction_eq (k := k) hf₁ h₁
  obtain ⟨θ, Hθ, hθ, T⟩ := D₀.exists_nonempty_mapDatum D₁ j hg Hj
  exact ⟨D₀, { D₁ with eval := θ, evalHomotopy := Hθ, eval_eq := hθ }, h₀, h₁, T⟩

/-- **DG Morse data and map data exist along two composable maps and their composite.** Let
`u : M → M'` and `v : M' → M''` be continuous maps between closed manifolds, and let `U` be an open
set containing the image of `u`. For all Morse functions `f₀`, `f₁` and `f₂` on `M`, `M'` and `M''`,
with coefficients in a ring whose only unit is `1`, such as `ZMod 2`, there are DG Morse data and
map data along `u`, `v` and `v ∘ u` such that the Morse–Smale map along `v ∘ u` is the composite of
those along `u` and `v`, and `U` contains the image of the one along `u`. -/
theorem exists_mapDatum_comp [Subsingleton kˣ]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
    {M'' : Type} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℝ, E'') ∞ M'']
    [CompactSpace M''] [T2Space M''] {Y₂ : Type*} [TopologicalSpace Y₂] {p₂ : C(M'', Y₂)} {z₀ : Y₂}
    {g' : C(Y, Y₂)} {f₀ : M → ℝ} {f₁ : M' → ℝ} {f₂ : M'' → ℝ} (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hf₂ : IsMorse 𝓘(ℝ, E'') f₂)
    (h₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, Joined (p₀ x) x₀)
    (h₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, Joined (p₁ x) y₀)
    (h₂ : ∀ x : criticalPoints 𝓘(ℝ, E'') f₂, Joined (p₂ x) z₀) {u : C(M, M')} {v : C(M', M'')}
    {U : Set M'} (hU : IsOpen U) (huU : ∀ x, u x ∈ U) (hg : g x₀ = y₀) (hg' : g' y₀ = z₀)
    (Hu : (g.comp p₀).Homotopy (p₁.comp u)) (Hv : (g'.comp p₁).Homotopy (p₂.comp v))
    (H : ((g'.comp g).comp p₀).Homotopy (p₂.comp (v.comp u))) :
    ∃ (D₀ : DGMorseDatum E p₀ x₀ k) (D₁ : DGMorseDatum E' p₁ y₀ k) (D₂ : DGMorseDatum E'' p₂ z₀ k)
      (T₀ : D₀.MapDatum D₁ u g Hu) (T₁ : D₁.MapDatum D₂ v g' Hv)
      (T : D₀.MapDatum D₂ (v.comp u) (g'.comp g) H),
      D₀.morseFunction = f₀ ∧ D₁.morseFunction = f₁ ∧ D₂.morseFunction = f₂ ∧
      T.map = T₁.map.comp T₀.map ∧ ∀ x, T₀.map x ∈ U := by
  obtain ⟨D₀, rfl, -⟩ := exists_morseFunction_eq (k := k) hf₀ h₀
  obtain ⟨D₁, rfl, -⟩ := exists_morseFunction_eq (k := k) hf₁ h₁
  obtain ⟨D₂, rfl, -⟩ := exists_morseFunction_eq (k := k) hf₂ h₂
  obtain ⟨φ, ψ, hφ, hψ, ⟨hMφ, hMφ'⟩, ⟨hMψ, hMψ'⟩, ⟨hMψφ, hMψφ'⟩, ⟨F⟩, ⟨G⟩, hφU⟩ :=
    D₀.isAdapted.exists_isMorseSmaleMap_comp_and_neg_homotopic D₁.isAdapted D₂.isAdapted hf₀ hf₁ hf₂
      u v hU huU
  have hφ₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ := hφ.of_le (by simp)
  have hψ₁ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') 1 ψ := hψ.of_le (by simp)
  let GF : (v.comp u).Homotopy (ψ.comp φ) := G.comp F
  -- The evaluation map of `D₁` has to be adapted to `φ`, and that of `D₂` to `ψ` and to `ψ ∘ φ`.
  obtain ⟨θ₁, Hθ₁, hθ₁, hθφ⟩ := D₁.exists_eval_eq_of_joined
    (S := φ '' criticalPoints 𝓘(ℝ, E) D₀.morseFunction) (hf₀.finite_criticalPoints.image _) <| by
      rintro _ ⟨x, hx, rfl⟩
      exact joined_apply_of_homotopy hg Hu F (h₀ ⟨x, hx⟩)
  obtain ⟨θ₂, Hθ₂, hθ₂, hθψ⟩ := D₂.exists_eval_eq_of_joined
    (S := ψ '' criticalPoints 𝓘(ℝ, E') D₁.morseFunction ∪
      ψ.comp φ '' criticalPoints 𝓘(ℝ, E) D₀.morseFunction)
    ((hf₁.finite_criticalPoints.image _).union (hf₀.finite_criticalPoints.image _)) <| by
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact joined_apply_of_homotopy hg' Hv G (h₁ ⟨x, hx⟩)
      · exact joined_apply_of_homotopy (by simp [hg, hg']) H GF (h₀ ⟨x, hx⟩)
  let D₁' : DGMorseDatum E' p₁ y₀ k := { D₁ with eval := θ₁, evalHomotopy := Hθ₁, eval_eq := hθ₁ }
  let D₂' : DGMorseDatum E'' p₂ z₀ k := { D₂ with eval := θ₂, evalHomotopy := Hθ₂, eval_eq := hθ₂ }
  obtain ⟨Tφ⟩ := nonempty_continuationDatum (D₀ := D₀) (D₁ := D₁') hMφ hφ₁
  obtain ⟨Tφ'⟩ := nonempty_continuationDatum (D₀ := D₀.neg) (D₁ := D₁'.neg) hMφ' hφ₁
  obtain ⟨Tψ⟩ := nonempty_continuationDatum (D₀ := D₁') (D₁ := D₂') hMψ hψ₁
  obtain ⟨Tψ'⟩ := nonempty_continuationDatum (D₀ := D₁'.neg) (D₁ := D₂'.neg) hMψ' hψ₁
  obtain ⟨Tψφ⟩ := nonempty_continuationDatum (D₀ := D₀) (D₁ := D₂') hMψφ (hψ₁.comp hφ₁)
  obtain ⟨Tψφ'⟩ := nonempty_continuationDatum (D₀ := D₀.neg) (D₁ := D₂'.neg) hMψφ' (hψ₁.comp hφ₁)
  exact ⟨D₀, D₁', D₂', ⟨φ, hφ₁, F, fun x ↦ hθφ _ ⟨x, x.property, rfl⟩, Tφ, Tφ'⟩,
    ⟨ψ, hψ₁, G, fun x ↦ hθψ _ (.inl ⟨x, x.property, rfl⟩), Tψ, Tψ'⟩,
    ⟨ψ.comp φ, hψ₁.comp hφ₁, GF, fun x ↦ hθψ _ (.inr ⟨x, x.property, rfl⟩), Tψφ, Tψφ'⟩,
    rfl, rfl, rfl, rfl, hφU⟩

namespace MapDatum

variable (T : D₀.MapDatum D₁ j g Hj)

/-- **The homotopy of evaluation maps** of a map datum: from `g` composed with the evaluation map of
`D₀` back to `g ∘ p₀`, to `p₁ ∘ j` by `Hj`, to `p₁` composed with the Morse–Smale map, and to the
evaluation map of `D₁` composed with it. -/
def evalHomotopy : (g.comp D₀.evalMap).Homotopy (D₁.evalMap.comp T.map) :=
  ((ContinuousMap.Homotopy.refl g).comp D₀.evalMapHomotopy).symm.trans <| Hj.trans <|
    ((ContinuousMap.Homotopy.refl p₁).comp T.mapHomotopy).trans <|
      D₁.evalMapHomotopy.compContinuousMap _

/-- The homotopy of evaluation maps is the concatenation of the recorded homotopies. -/
theorem evalHomotopy_def :
    T.evalHomotopy =
      ((ContinuousMap.Homotopy.refl g).comp D₀.evalMapHomotopy).symm.trans (Hj.trans
        (((ContinuousMap.Homotopy.refl p₁).comp T.mapHomotopy).trans
          (D₁.evalMapHomotopy.compContinuousMap _))) :=
  (rfl)

variable {Y : Type} [TopologicalSpace Y] {p₁ : C(M', Y)} {y₀ : Y} {D₁ : DGMorseDatum E' p₁ y₀ k}
  {g : C(Y₀, Y)} {Hj : (g.comp p₀).Homotopy (p₁.comp j)}
  [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-D₀.morseFunction))]
  (T : D₀.MapDatum D₁ j g Hj) (hg : g x₀ = y₀)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) (-D₀.morseFunction))] in
/-- **The Umkehr map of a map datum**, `j_! : C(M'; 𝓕) → C(M; g^* 𝓕)` shifted by `dim M' - dim M`,
between the DG Morse complexes of the opposite data and natural in the DG local system. -/
def umkehrHom : D₁.neg.dgMorseComplexFunctor ⟶
    DGLocalSystem.pullback k g hg ⋙ D₀.neg.dgMorseComplexFunctor ⋙
      shiftFunctor _ ((finrank ℝ E' : ℤ) - finrank ℝ E) :=
  T.continuation.umkehrHom g hg T.evalMap_map_eq T.evalHomotopy

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) (-D₀.morseFunction))] in
/-- The Umkehr map of a map datum is the Umkehr map of its continuation datum. -/
theorem umkehrHom_def :
    T.umkehrHom hg = T.continuation.umkehrHom g hg T.evalMap_map_eq T.evalHomotopy :=
  (rfl)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) (-D₀.morseFunction))] in
/-- The Umkehr map of a map datum at a DG local system is the Umkehr map
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexUmkehrHom` of its Morse–Smale map and chain
system. -/
@[simp]
theorem umkehrHom_app (𝓕 : DGLocalSystem Y y₀ k) :
    (T.umkehrHom hg).app 𝓕 =
      D₀.isAdapted.dgMorseComplexUmkehrHom T.map D₁.isAdapted D₀.isMorseSmale D₁.isMorseSmale
        D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
        D₁.subset_closure_range_level D₀.evalMap_eq T.evalMap_map_eq D₁.evalMap_eq g hg
        T.evalHomotopy T.continuation.markedHomotopy T.continuation.chainSystem 𝓕 :=
  T.continuation.umkehrHom_app g hg T.evalMap_map_eq T.evalHomotopy 𝓕

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)] in
/-- **The direct map of a map datum**, `j_* : C(M; g^* 𝓕) → C(M'; 𝓕)`, between the DG Morse
complexes of the opposite data and natural in the DG local system. -/
def directHom : DGLocalSystem.pullback k g hg ⋙ D₀.neg.dgMorseComplexFunctor ⟶
    D₁.neg.dgMorseComplexFunctor :=
  T.negContinuation.directHom g hg
    (fun x ↦ T.evalMap_map_eq (Set.equivOfEq criticalPoints_neg x)) T.evalHomotopy

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)] in
/-- The direct map of a map datum is the direct map of its continuation datum between the opposite
data. -/
theorem directHom_def :
    T.directHom hg = T.negContinuation.directHom g hg
      (fun x ↦ T.evalMap_map_eq (Set.equivOfEq criticalPoints_neg x)) T.evalHomotopy :=
  (rfl)

omit [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)] in
/-- The direct map of a map datum at a DG local system is the direct map
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom` of its Morse–Smale map and chain system,
for the negatives of the Morse functions and of the pseudo-gradients. -/
@[simp]
theorem directHom_app (𝓕 : DGLocalSystem Y y₀ k) :
    (T.directHom hg).app 𝓕 =
      (D₀.isAdapted.neg D₀.isMorse).dgMorseComplexDirectHom T.map (D₁.isAdapted.neg D₁.isMorse)
        (D₀.isMorseSmale.neg D₀.isMorse) (D₁.isMorseSmale.neg D₁.isMorse) D₀.isMorse.neg
        D₁.isMorse.neg (neg_apply_ne_of_forall_criticalPoints_ne D₀.level_ne)
        (neg_apply_ne_of_forall_criticalPoints_ne D₁.level_ne)
        D₀.neg.subset_closure_range_level D₁.neg.subset_closure_range_level D₀.neg.evalMap_eq
        (fun x ↦ T.evalMap_map_eq (Set.equivOfEq criticalPoints_neg x)) D₁.neg.evalMap_eq g hg
        T.evalHomotopy T.negContinuation.markedHomotopy T.negContinuation.chainSystem 𝓕 :=
  T.negContinuation.directHom_app g hg _ T.evalHomotopy 𝓕

end MapDatum

end MapDatum

/-! ### The degree formula -/

section Degree

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] [ConnectedSpace M']
  {k : Type} [CommRing k] [Subsingleton kˣ]
  {Y₀ : Type*} [TopologicalSpace Y₀] {p₀ : C(M, Y₀)} {x₀ : Y₀}
  {Y : Type} [TopologicalSpace Y] {p₁ : C(M', Y)} {y₀ : Y}
  {D₀ : DGMorseDatum E p₀ x₀ k} {D₁ : DGMorseDatum E' p₁ y₀ k}
  {j : C(M, M')} {g : C(Y₀, Y)} {Hj : (g.comp p₀).Homotopy (p₁.comp j)}
  [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-D₀.morseFunction))]

namespace MapDatum

variable (T : D₀.MapDatum D₁ j g Hj) (hg : g x₀ = y₀) (hp₁ : p₁.IsWeakHomotopyEquivalence)
  (hdim : finrank ℝ E = finrank ℝ E')
  {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of k k) (finrank ℝ E) : ModuleCat k)}
  (hμ : IsFundamentalClass μ)
  {ν : ((TopCat.toSSet.obj (TopCat.of M')).homology (ModuleCat.of k k) (finrank ℝ E) :
    ModuleCat k)}
  (hν : IsFundamentalClass ν) {d : k}
  (hd : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat k) (finrank ℝ E)).obj
    (ModuleCat.of k k)).map (TopCat.ofHom j)).hom μ = d • ν)

include hp₁ hμ hν hd in
/-- **The direct map after the Umkehr map is homotopic to the degree**, for a map datum along a
continuous map `j : M → M'` between closed manifolds of the same dimension, with `M'` connected and
`p₁ : M' → Y` a weak homotopy equivalence. The degree `d` is taken with coefficients in the ring
`k`, whose only unit is `1`: `j_* μ = d • ν` for the fundamental classes `μ` of `M` and `ν` of `M'`.
No orientation is needed. -/
theorem nonempty_homotopy_umkehrHom_comp_directHom_smul_id (𝓕 : DGLocalSystem Y y₀ k) :
    Nonempty (Homotopy
      ((T.umkehrHom hg).app 𝓕 ≫
        (CochainComplex.shiftFunctorZero' (ModuleCat k)
          ((finrank ℝ E' : ℤ) - finrank ℝ E) (by rw [hdim, sub_self])).hom.app _ ≫
        (T.directHom hg).app 𝓕)
      (d • 𝟙 (D₁.neg.dgMorseComplexFunctor.obj 𝓕))) := by
  obtain ⟨μT, hμT, hT⟩ := (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff
    ..).1 T.continuation.representsFundamentalClasses
  obtain ⟨μT', hμT', hT'⟩ := (D₀.neg.isAdapted.continuationRepresentsFundamentalClasses_iff
    ..).1 T.negContinuation.representsFundamentalClasses
  obtain ⟨μΓ, Γ, hμΓ, hΓ, hε⟩ := D₁.neg.exists_cellChainSystem_isRepresenting
    D₁.neg.extendsToLatourCells hp₁ Unit
  rw [ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic _ _ ⟨T.mapHomotopy⟩] at hd
  rw [umkehrHom_app, directHom_app]
  -- The formula is applied in two steps, so that the opposite chain systems of `D₀` and `D₁` are
  -- known when the data built from them are supplied.
  have key := T.continuation.isMorseSmaleMap
    |>.nonempty_homotopy_dgMorseComplexUmkehrHom_comp_dgMorseComplexDirectHom_smul_id
      D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₁.isMorse T.negContinuation.isMorseSmaleMap
      T.contMDiff_map D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
      D₁.subset_closure_range_level D₀.evalMap_eq T.evalMap_map_eq D₁.evalMap_eq g hg T.evalHomotopy
      T.continuation.markedHomotopy T.continuation.chainSystem
  -- `hε` is stated with `D₁.neg.barraudCorneaCocycle`, which `exact` unfolds to the cocycle
  -- `negBarraudCorneaCocycle` in `key`, as in `barraudCorneaCocycle_neg`.
  exact key T.negContinuation.markedHomotopy T.negContinuation.chainSystem Unit Γ hε
    hT (fun x y _ ↦ hμT x y) hT' (fun x y _ ↦ hμT' x y) (fun x _ ↦ hμΓ x) hΓ hdim hμ hν hd 𝓕

include hp₁ hμ hν hd in
/-- **The direct map after the Umkehr map is the degree**, `j_* j_! = d · Id` on the DG Morse
homology of `M'` with coefficients in any DG local system, under the hypotheses of
`nonempty_homotopy_umkehrHom_comp_directHom_smul_id`. -/
theorem homologyMap_umkehrHom_comp_directHom_eq_smul (𝓕 : DGLocalSystem Y y₀ k) (i : ℤ) :
    homologyMap ((T.umkehrHom hg).app 𝓕 ≫
        (CochainComplex.shiftFunctorZero' (ModuleCat k)
          ((finrank ℝ E' : ℤ) - finrank ℝ E) (by rw [hdim, sub_self])).hom.app _ ≫
        (T.directHom hg).app 𝓕) i =
      d • 𝟙 _ := by
  obtain ⟨h⟩ := T.nonempty_homotopy_umkehrHom_comp_directHom_smul_id hg hp₁ hdim hμ hν hd 𝓕
  rw [h.homologyMap_eq i, homologyMap_smul, homologyMap_id]

end MapDatum

/-- **The degree formula for DG Morse homology with mod 2 coefficients**
(Barraud–Damian–Humilière–Oancea, Proposition 10.6.1, without orientations). Let `j : M → M'` be a
continuous map between closed manifolds of the same dimension, with `M'` connected, `y₀` a point of
`M'`, and `k` a ring whose only unit is `1`, such as `ZMod 2`. For all Morse functions `f₀` on `M`
and `f₁` on `M'` there are DG Morse data and a map datum along `j`, such that for every DG local
system `𝓕` on `(M', y₀)` the Umkehr map `j_!` followed by the direct map `j_*` is multiplication by
the degree `d` of `j` with coefficients in `k`, on the DG Morse homology of `M'` with coefficients
in `𝓕`. The coefficients on `M` are the pullback of `𝓕` along `j`. -/
theorem _root_.TauCeti.IsMorse.exists_homologyMap_umkehrHom_comp_directHom_eq_smul
    {f₀ : M → ℝ} {f₁ : M' → ℝ} (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (hdim : finrank ℝ E = finrank ℝ E') (j : C(M, M')) (y₀ : M') (k : Type) [CommRing k]
    [Subsingleton kˣ] :
    ∃ (D₀ : DGMorseDatum E j y₀ k) (D₁ : DGMorseDatum E' (.id M') y₀ k)
      (T : D₀.MapDatum D₁ j (.id M') (.refl _)),
      D₀.morseFunction = f₀ ∧ D₁.morseFunction = f₁ ∧
      ∀ [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]
        [DecidableEq (criticalPoints 𝓘(ℝ, E) (-D₀.morseFunction))]
        (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of k k) (finrank ℝ E) :
          ModuleCat k)) (_ : IsFundamentalClass μ)
        (ν : ((TopCat.toSSet.obj (TopCat.of M')).homology (ModuleCat.of k k) (finrank ℝ E) :
          ModuleCat k)) (_ : IsFundamentalClass ν) (d : k)
        (_ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat k) (finrank ℝ E)).obj
          (ModuleCat.of k k)).map (TopCat.ofHom j)).hom μ = d • ν)
        (𝓕 : DGLocalSystem M' y₀ k) (i : ℤ),
        homologyMap ((T.umkehrHom rfl).app 𝓕 ≫
          (CochainComplex.shiftFunctorZero' (ModuleCat k)
            ((finrank ℝ E' : ℤ) - finrank ℝ E) (by rw [hdim, sub_self])).hom.app _ ≫
          (T.directHom rfl).app 𝓕) i = d • 𝟙 _ := by
  have := ChartedSpace.locallyPathConnectedSpace E' M'
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace M'›
  obtain ⟨D₀, D₁, h₀, h₁, ⟨T⟩⟩ := exists_mapDatum (k := k) (p₀ := j) (p₁ := .id M') (x₀ := y₀)
    (y₀ := y₀) (g := .id M') hf₀ hf₁ (fun _ ↦ PathConnectedSpace.joined _ _)
    (fun _ ↦ PathConnectedSpace.joined _ _) j rfl (.refl _)
  exact ⟨D₀, D₁, T, h₀, h₁, fun μ hμ ν hν d hd 𝓕 i ↦
    T.homologyMap_umkehrHom_comp_directHom_eq_smul rfl .id hdim hμ hν hd 𝓕 i⟩

end Degree

end DGMorseDatum

end TauCeti
