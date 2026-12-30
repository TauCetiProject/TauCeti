/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Datum.Umkehr
public import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Restriction
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Components
import TauCeti.AlgebraicTopology.Singular.LocalHomology.ModTwo.Coefficients
import TauCeti.Geometry.Manifold.CollapsePoints
import TauCeti.Geometry.Manifold.Morse.DG.Umkehr.Kernel
import TauCeti.Geometry.Manifold.Morse.Generic.Basic

/-!
# The Umkehr map of a sublevel and its kernel, for DG Morse data

Let `j : M → M'` be a continuous map between closed manifolds, `f₀` a Morse function on `M` and
`W = {f₀ ≤ b}` a sublevel, a compact manifold with boundary for a regular value `b`. The Umkehr map
of the restriction of `j` to `W` is

`(j|_W)_! : H_k(M'; 𝓕) → H_{k + dim M - dim M'}(W, ∂W; g^* 𝓕)`.

For fixed Morse data it is `TauCeti.IsAdaptedPseudoGradient.dgMorseComplexSublevelUmkehrHom`. This
file defines it for a map datum along `j` (`TauCeti.DGMorseDatum.MapDatum`), and bounds its kernel
by the degree of a map from a closed manifold: if `u : S → M` is a map from a closed manifold with
image in `W`, `dim S = dim M'` and `j ∘ u` has degree `d`, then `d` kills the kernel of `(j|_W)_!`.
The degree is taken with coefficients in the ground ring, whose only unit has to be `1`, as for
`ZMod 2`, and no orientation is needed.

This is Proposition 5.13 of Barraud, Damian, Humilière and Oancea, where `M'` is a closed manifold
`Q`, `W` is a compact domain in `T^*Q` and `j` is the projection. Here `W` is a sublevel of a Morse
function on a closed manifold, and `j` is defined on the whole manifold.

For fixed Morse data the statement is, in the namespace
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
`smul_eq_zero_of_homologyMap_dgMorseComplexSublevelUmkehrHom_eq_zero`. It needs map data along `u`,
`j` and `j ∘ u` whose Morse–Smale maps compose. These exist for all Morse functions
(`TauCeti.DGMorseDatum.exists_mapDatum_comp`), and the image of the map along `u` can be kept in the
open set `{f₀ < b}`. So for all Morse functions `f₀` and `f₁` with `f₀ ∘ u < b` there is a map datum
along `j` for which `d` kills the kernel. Over `ℤ/2`, the source `S` need not be connected: if
`j ∘ u` is not zero on `H_n(-; ℤ/2)`, `n = dim S`, some connected component of `S` has mod 2 degree
one, and `(j|_W)_!` is injective.

## Main definitions

* `TauCeti.DGMorseDatum.dgMorseSuperlevelComplexFunctor`: the superlevel complex of a DG Morse
  datum.
* `TauCeti.DGMorseDatum.superlevelProjection`: the projection of the DG Morse complex onto it.
* `TauCeti.DGMorseDatum.MapDatum.sublevelUmkehrHom`: the Umkehr map of the restriction to a
  sublevel.

## Main results

* `TauCeti.DGMorseDatum.MapDatum.smul_eq_zero_of_homologyMap_sublevelUmkehrHom_eq_zero`: the kernel
  is killed by the degree, for map data whose Morse–Smale maps compose.
* `TauCeti.IsMorse.exists_mapDatum_smul_eq_zero_of_homologyMap_sublevelUmkehrHom_eq_zero`: the same
  for all Morse functions, with the map data provided.
* `TauCeti.IsMorse.exists_mapDatum_homologyMap_sublevelUmkehrHom_injective_zmod_two`: injectivity
  over `ℤ/2`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.13 and the proof of
  Theorem 5.15.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.3 and Chapters 9 and 10.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Module Set
open scoped ContDiff Manifold

namespace TauCeti

universe uM

namespace DGMorseDatum

/-! ### The superlevel complex of a datum -/

section Superlevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {k : Type} [CommRing k] {Y : Type*} [TopologicalSpace Y] {p : C(M, Y)} {y₀ : Y}
  (D : DGMorseDatum E p y₀ k) (b : ℝ)

/-- **The superlevel DG Morse complex of a DG Morse datum** of a closed manifold, as a functor of
the DG local system: the quotient of the DG Morse complex spanned by the critical points at which
the Morse function `f` is at least `b`. For a regular value `b` its homology is that of the pair
`({f ≥ b}, {f = b})` with DG coefficients. -/
@[expose] def dgMorseSuperlevelComplexFunctor :
    DGLocalSystem.{uM} Y y₀ k ⥤ CochainComplex (ModuleCat k) ℤ :=
  D.isAdapted.dgMorseSuperlevelComplexFunctor D.isMorse D.subset_closure_range_level D.evalMap_eq
    D.level_ne D.chainSystem b

/-- The superlevel complex of a datum at a DG local system is that of its Morse function. -/
@[simp]
theorem dgMorseSuperlevelComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (D.dgMorseSuperlevelComplexFunctor b).obj 𝓕 =
      D.isAdapted.dgMorseSuperlevelComplex D.isMorse D.subset_closure_range_level D.evalMap_eq
        D.level_ne D.chainSystem b 𝓕 :=
  (rfl)

/-- A morphism of DG local systems acts on the superlevel complexes of a datum as on those of its
Morse function. -/
@[simp]
theorem dgMorseSuperlevelComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ k} (ψ : 𝓕 ⟶ 𝓖) :
    (D.dgMorseSuperlevelComplexFunctor b).map ψ =
      (D.isAdapted.dgMorseSuperlevelComplexFunctor D.isMorse D.subset_closure_range_level
        D.evalMap_eq D.level_ne D.chainSystem b).map ψ :=
  (rfl)

variable [DecidableEq (criticalPoints 𝓘(ℝ, E) D.morseFunction)]

/-- **The projection of the DG Morse complex onto the superlevel complex**, natural in the DG local
system. -/
def superlevelProjection : D.dgMorseComplexFunctor.{uM} ⟶ D.dgMorseSuperlevelComplexFunctor b :=
  Functor.whiskerLeft (D.isAdapted.dgMorseStrictSublevelShortComplexFunctor D.isMorse
    D.subset_closure_range_level D.evalMap_eq D.level_ne D.chainSystem b) ShortComplex.π₂Toπ₃

/-- The projection onto the superlevel complex at a DG local system is that of the short complex of
the strict sublevel. -/
@[simp]
theorem superlevelProjection_app (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    (D.superlevelProjection b).app 𝓕 =
      (D.isAdapted.dgMorseStrictSublevelShortComplex D.isMorse D.subset_closure_range_level
        D.evalMap_eq D.level_ne D.chainSystem b 𝓕).g :=
  (rfl)

end Superlevel

namespace MapDatum

/-! ### The Umkehr map of the restriction to a sublevel -/

section SublevelUmkehrHom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {k : Type} [CommRing k]
  {Y₀ : Type*} [TopologicalSpace Y₀] {p₀ : C(M, Y₀)} {x₀ : Y₀}
  {Y : Type} [TopologicalSpace Y] {p₁ : C(M', Y)} {y₀ : Y}
  {D₀ : DGMorseDatum E p₀ x₀ k} {D₁ : DGMorseDatum E' p₁ y₀ k}
  {j : C(M, M')} {g : C(Y₀, Y)} {Hj : (g.comp p₀).Homotopy (p₁.comp j)}
  [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E) (-D₀.morseFunction))]
  (T : D₀.MapDatum D₁ j g Hj) (hg : g x₀ = y₀) (b : ℝ)

/-- **The Umkehr map of the restriction of `j` to the sublevel `W = {f₀ ≤ b}`**, for a map datum
along `j : M → M'`: a map `(j|_W)_! : C(M'; 𝓕) → C(W, ∂W; g^* 𝓕)` shifted by `dim M' - dim M` and
natural in the DG local system. It is the Umkehr map of the map datum followed by the projection
onto the superlevel complex of `-f₀` at `-b`, which is spanned by the critical points of `f₀` at or
below `b`. -/
def sublevelUmkehrHom : D₁.neg.dgMorseComplexFunctor ⟶
    DGLocalSystem.pullback k g hg ⋙ D₀.neg.dgMorseSuperlevelComplexFunctor (-b) ⋙
      shiftFunctor _ ((finrank ℝ E' : ℤ) - finrank ℝ E) :=
  T.umkehrHom hg ≫ Functor.whiskerLeft (DGLocalSystem.pullback k g hg)
    (Functor.whiskerRight (D₀.neg.superlevelProjection (-b)) _)

/-- The Umkehr map of the restriction to a sublevel is the Umkehr map followed by the projection
onto the superlevel complex of the opposite datum. -/
theorem sublevelUmkehrHom_def :
    T.sublevelUmkehrHom hg b = T.umkehrHom hg ≫ Functor.whiskerLeft (DGLocalSystem.pullback k g hg)
      (Functor.whiskerRight (D₀.neg.superlevelProjection (-b)) _) :=
  (rfl)

/-- The Umkehr map of the restriction to a sublevel, at a DG local system, is the Umkehr map
`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexSublevelUmkehrHom` of the Morse–Smale map and chain
system of the map datum. -/
@[simp]
theorem sublevelUmkehrHom_app (𝓕 : DGLocalSystem Y y₀ k) :
    (T.sublevelUmkehrHom hg b).app 𝓕 =
      D₀.isAdapted.dgMorseComplexSublevelUmkehrHom T.map D₁.isAdapted D₀.isMorseSmale
        D₁.isMorseSmale D₀.isMorse D₁.isMorse D₀.level_ne D₁.level_ne D₀.subset_closure_range_level
        D₁.subset_closure_range_level D₀.evalMap_eq T.evalMap_map_eq D₁.evalMap_eq g hg
        T.evalHomotopy T.continuation.markedHomotopy T.continuation.chainSystem b 𝓕 := by
  rw [IsAdaptedPseudoGradient.dgMorseComplexSublevelUmkehrHom_def, sublevelUmkehrHom_def,
    NatTrans.comp_app, umkehrHom_app]
  -- The two projections agree by definition of `superlevelProjection`.
  rfl

end SublevelUmkehrHom

/-! ### The kernel, for map data whose Morse–Smale maps compose -/

section Kernel

variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {M'' : Type} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℝ, E'') ∞ M'']
  [CompactSpace M''] [T2Space M''] [ConnectedSpace M'']
  {k : Type} [CommRing k] [Subsingleton kˣ]
  {Y₀ Y Y₂ : Type} [TopologicalSpace Y₀] [TopologicalSpace Y] [TopologicalSpace Y₂]
  {p₀ : C(M, Y₀)} {x₀ : Y₀} {p₁ : C(M', Y)} {y₀ : Y} {p₂ : C(M'', Y₂)} {z₀ : Y₂}
  {D₀ : DGMorseDatum E p₀ x₀ k} {D₁ : DGMorseDatum E' p₁ y₀ k} {D₂ : DGMorseDatum E'' p₂ z₀ k}
  {u : C(M, M')} {v : C(M', M'')} {w : C(M, M'')} {g : C(Y₀, Y)} {g' : C(Y, Y₂)}
  {Hu : (g.comp p₀).Homotopy (p₁.comp u)} {Hv : (g'.comp p₁).Homotopy (p₂.comp v)}
  {Hw : ((g'.comp g).comp p₀).Homotopy (p₂.comp w)}
  [DecidableEq (criticalPoints 𝓘(ℝ, E') D₁.morseFunction)]
  [DecidableEq (criticalPoints 𝓘(ℝ, E') (-D₁.morseFunction))]

-- `open ... in` shortens the name of the statement for fixed Morse data applied in the proof.
open IsAdaptedPseudoGradient.IsMorseSmale in
/-- **The kernel of the Umkehr map of a sublevel is killed by the degree**, for map data. Let `T₀`,
`T₁` and `T` be map data along `u : M → M'`, `v : M' → M''` and `w : M → M''` between closed
manifolds, such that the Morse–Smale map of `T` is that of `T₁` after that of `T₀`. Suppose that `M`
and `M''` have the same dimension, that `M''` is connected, that the three maps to the spaces
`Y₀`, `Y` and `Y₂` are weak homotopy equivalences, and that the Morse–Smale map of `T₀` has image in
the sublevel `W = {f₁ ≤ b}` of `M'`. Let `d` be the degree of `w` with coefficients in the ring `k`,
whose only unit is `1`: `w_* μ = d • ν` for the fundamental classes `μ` of `M` and `ν` of `M''`.
Then `d` kills every class of the DG Morse homology of `M''` which `(v|_W)_!` kills. -/
theorem smul_eq_zero_of_homologyMap_sublevelUmkehrHom_eq_zero
    (T₀ : D₀.MapDatum D₁ u g Hu) (T₁ : D₁.MapDatum D₂ v g' Hv) (T : D₀.MapDatum D₂ w (g'.comp g) Hw)
    (hT : T.map = T₁.map.comp T₀.map) (hg : g x₀ = y₀) (hg' : g' y₀ = z₀)
    (hp₀ : p₀.IsWeakHomotopyEquivalence) (hp₁ : p₁.IsWeakHomotopyEquivalence)
    (hp₂ : p₂.IsWeakHomotopyEquivalence) (hdim : finrank ℝ E = finrank ℝ E'')
    {b : ℝ} (hb : ∀ x, D₁.morseFunction (T₀.map x) ≤ b)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of k k) (finrank ℝ E) :
      ModuleCat k)} (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of M'')).homology (ModuleCat.of k k) (finrank ℝ E) :
      ModuleCat k)} (hν : IsFundamentalClass ν) {d : k}
    (hd : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat k) (finrank ℝ E)).obj
      (ModuleCat.of k k)).map (TopCat.ofHom w)).hom μ = d • ν)
    (𝓕 : DGLocalSystem Y₂ z₀ k) (i : ℤ) {α}
    (hα : (homologyMap ((T₁.sublevelUmkehrHom hg' b).app 𝓕) i).hom α = 0) : d • α = 0 := by
  classical
  obtain ⟨φ, hφ, F, hθφ, T, T'⟩ := T
  subst hT
  let H'' := MapDatum.evalHomotopy (D₀ := D₀) (D₁ := D₂) (Hj := Hw) ⟨_, hφ, F, hθφ, T, T'⟩
  obtain ⟨μ₀, hμ₀, h₀⟩ := (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff
    ..).1 T₀.continuation.representsFundamentalClasses
  obtain ⟨μ₁, hμ₁, h₁⟩ := (D₁.isAdapted.continuationRepresentsFundamentalClasses_iff
    ..).1 T₁.continuation.representsFundamentalClasses
  obtain ⟨μT, hμT, hT⟩ := (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff
    ..).1 T.representsFundamentalClasses
  obtain ⟨μT', hμT', hT'⟩ := (D₀.neg.isAdapted.continuationRepresentsFundamentalClasses_iff
    ..).1 T'.representsFundamentalClasses
  obtain ⟨_, Γ₀, hμΓ₀, hΓ₀, hε₀⟩ := D₀.exists_cellChainSystem_isRepresenting
    D₀.extendsToLatourCells hp₀ Unit
  obtain ⟨_, Γ₁, hμΓ₁, hΓ₁, hε₁⟩ := D₁.exists_cellChainSystem_isRepresenting
    D₁.extendsToLatourCells hp₁ Unit
  obtain ⟨_, Γ₂, hμΓ₂, hΓ₂, hε₂⟩ := D₂.exists_cellChainSystem_isRepresenting
    D₂.extendsToLatourCells hp₂ Unit
  obtain ⟨_, Γ, hμΓ, hΓ, hε⟩ := D₂.neg.exists_cellChainSystem_isRepresenting
    D₂.neg.extendsToLatourCells hp₂ Unit
  rw [ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic _ _ ⟨F⟩] at hd
  rw [sublevelUmkehrHom_app] at hα
  -- The statement for fixed Morse data is applied in two steps, so that the opposite chain systems
  -- are known when the data built from them are supplied.
  have key :=
    smul_eq_zero_of_homologyMap_dgMorseComplexSublevelUmkehrHom_eq_zero
      D₀.isMorseSmale D₁.isMorseSmale D₂.isMorseSmale D₀.isMorse D₁.isMorse D₂.isMorse
      D₀.level_ne D₁.level_ne D₂.level_ne D₀.subset_closure_range_level
      D₁.subset_closure_range_level D₂.subset_closure_range_level D₀.evalMap_eq D₁.evalMap_eq
      D₂.evalMap_eq T₀.evalMap_map_eq T₁.evalMap_map_eq hθφ g hg g' hg' T₀.evalHomotopy
      T₁.evalHomotopy H'' T₀.continuation.markedHomotopy T₁.continuation.markedHomotopy
      T₀.continuation.chainSystem T₁.continuation.chainSystem T.chainSystem Unit Γ₀ Γ₁ Γ₂ hε₀ hε₁
      hε₂
  exact key T'.markedHomotopy T'.chainSystem Γ hε hdim hb T₀.continuation.isMorseSmaleMap
    T₁.continuation.isMorseSmaleMap T.isMorseSmaleMap T'.isMorseSmaleMap hφ
    h₀ (fun x y _ ↦ hμ₀ x y) h₁ (fun x y _ ↦ hμ₁ x y) hT (fun x y _ ↦ hμT x y)
    (fun x _ ↦ hμΓ₀ x) hΓ₀ (fun x _ ↦ hμΓ₁ x) hΓ₁ (fun x _ ↦ hμΓ₂ x) hΓ₂ hT' (fun x y _ ↦ hμT' x y)
    (fun x _ ↦ hμΓ x) hΓ hμ hν hd 𝓕 i hα

end Kernel

end MapDatum

/-! ### The kernel, for all Morse functions -/

section Exists

variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {S : Type} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S] [CompactSpace S]
  [T2Space S]
  {M : Type} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E'' M'] [IsManifold 𝓘(ℝ, E'') ∞ M']
  [CompactSpace M'] [T2Space M'] [ConnectedSpace M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ}

/-- **The kernel of the Umkehr map of a compact domain is killed by the degree**
(Barraud–Damian–Humilière–Oancea, Proposition 5.13, for a sublevel of a closed manifold and without
orientations). Let `f₀` and `f₁` be Morse functions on closed connected manifolds `M` and `M'`, and
`j : M → M'` a continuous map. Let `u : S → M` be a map from a closed connected manifold of the
dimension of `M'`, with `f₀ ∘ u < b`. Over a ring `k` whose only unit is `1`, there are DG Morse
data with these Morse functions and a map datum along `j` such that, for every DG local system `𝓕`
on `M'`, the degree of `j ∘ u` with coefficients in `k` kills the kernel of
`(j|_W)_! : H_*(M'; 𝓕) → H_*(W, ∂W; j^* 𝓕)`, where `W = {f₀ ≤ b}`. The base point `x₀` of `M` is
arbitrary, and that of `M'` is `j x₀`. -/
theorem _root_.TauCeti.IsMorse.exists_mapDatum_smul_eq_zero_of_homologyMap_sublevelUmkehrHom_eq_zero
    [ConnectedSpace S] (hf₀ : IsMorse 𝓘(ℝ, E') f₀) (hf₁ : IsMorse 𝓘(ℝ, E'') f₁)
    (hdim : finrank ℝ E = finrank ℝ E'') (u : C(S, M)) (j : C(M, M')) {b : ℝ}
    (hb : ∀ x, f₀ (u x) < b) (x₀ : M) (k : Type) [CommRing k] [Subsingleton kˣ] :
    ∃ (D₀ : DGMorseDatum E' (.id M) x₀ k) (D₁ : DGMorseDatum E'' (.id M') (j x₀) k)
      (T : D₀.MapDatum D₁ j j (.refl _)),
      D₀.morseFunction = f₀ ∧ D₁.morseFunction = f₁ ∧
      ∀ [DecidableEq (criticalPoints 𝓘(ℝ, E') D₀.morseFunction)]
        [DecidableEq (criticalPoints 𝓘(ℝ, E') (-D₀.morseFunction))]
        (μ : ((TopCat.toSSet.obj (TopCat.of S)).homology (ModuleCat.of k k) (finrank ℝ E) :
          ModuleCat k)) (_ : IsFundamentalClass μ)
        (ν : ((TopCat.toSSet.obj (TopCat.of M')).homology (ModuleCat.of k k) (finrank ℝ E) :
          ModuleCat k)) (_ : IsFundamentalClass ν) (d : k)
        (_ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat k) (finrank ℝ E)).obj
          (ModuleCat.of k k)).map (TopCat.ofHom (j.comp u))).hom μ = d • ν)
        (𝓕 : DGLocalSystem M' (j x₀) k) (i : ℤ) (α)
        (_ : (homologyMap ((T.sublevelUmkehrHom rfl b).app 𝓕) i).hom α = 0), d • α = 0 := by
  have := ChartedSpace.locallyPathConnectedSpace E S
  have := ChartedSpace.locallyPathConnectedSpace E' M
  have := ChartedSpace.locallyPathConnectedSpace E'' M'
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace S›
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace M›
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace M'›
  obtain ⟨s₀⟩ : Nonempty S := inferInstance
  obtain ⟨f, hf⟩ := exists_isMorse (I := 𝓘(ℝ, E)) (M := S)
  -- The based map `g` is homotopic to `u` and sends `s₀` to the given base point `x₀`.
  obtain ⟨g, ⟨G⟩, hg⟩ := (finite_singleton s₀).exists_homotopic_apply_eq_of_joined 𝓘(ℝ, E) u
    (y₀ := x₀) fun _ _ ↦ PathConnectedSpace.joined _ _
  obtain ⟨D, D₀, D₁, T₀, T₁, T, -, rfl, rfl, hT, hU⟩ := exists_mapDatum_comp (k := k)
    (p₀ := .id S) (p₁ := .id M) (p₂ := .id M') (x₀ := s₀) (y₀ := x₀) (z₀ := j x₀) (g := g)
    (g' := j) hf hf₀ hf₁ (fun _ ↦ PathConnectedSpace.joined _ _)
    (fun _ ↦ PathConnectedSpace.joined _ _) (fun _ ↦ PathConnectedSpace.joined _ _)
    (isOpen_lt hf₀.contMDiff.continuous continuous_const) hb (hg _ rfl) rfl G (.refl _)
    ((ContinuousMap.Homotopy.refl j).comp G)
  exact ⟨D₀, D₁, T₁, rfl, rfl, fun μ hμ ν hν d hd 𝓕 i α hα ↦
    MapDatum.smul_eq_zero_of_homologyMap_sublevelUmkehrHom_eq_zero T₀ T₁ T hT (hg _ rfl) rfl .id .id
      .id hdim (fun x ↦ (hU x).le) hμ hν hd 𝓕 i hα⟩

/-- **The Umkehr map of a compact domain is injective over `ℤ/2`** when the domain contains the
image of a closed manifold of nonzero mod 2 degree. Let `f₀` and `f₁` be Morse functions on closed
connected manifolds `M` and `M'`, `j : M → M'` a continuous map, and `u : S → M` a map from a closed
manifold of the dimension `n` of `M'`, with `f₀ ∘ u < b`. The manifold `S` need not be connected.
Suppose that `j ∘ u` is not zero on `H_n(-; ℤ/2)`. Then there are DG Morse data with these Morse
functions and a map datum along `j` such that `(j|_W)_! : H_*(M'; 𝓕) → H_*(W, ∂W; j^* 𝓕)` is
injective for every DG local system `𝓕` on `M'`, where `W = {f₀ ≤ b}`. -/
theorem _root_.TauCeti.IsMorse.exists_mapDatum_homologyMap_sublevelUmkehrHom_injective_zmod_two
    (hf₀ : IsMorse 𝓘(ℝ, E') f₀) (hf₁ : IsMorse 𝓘(ℝ, E'') f₁)
    (hdim : finrank ℝ E = finrank ℝ E'') (u : C(S, M)) (j : C(M, M')) {b : ℝ}
    (hb : ∀ x, f₀ (u x) < b)
    (hju : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat (ZMod 2)) (finrank ℝ E)).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom (j.comp u)) ≠ 0) (x₀ : M) :
    ∃ (D₀ : DGMorseDatum E' (.id M) x₀ (ZMod 2)) (D₁ : DGMorseDatum E'' (.id M') (j x₀) (ZMod 2))
      (T : D₀.MapDatum D₁ j j (.refl _)),
      D₀.morseFunction = f₀ ∧ D₁.morseFunction = f₁ ∧
      ∀ [DecidableEq (criticalPoints 𝓘(ℝ, E') D₀.morseFunction)]
        [DecidableEq (criticalPoints 𝓘(ℝ, E') (-D₀.morseFunction))]
        (𝓕 : DGLocalSystem M' (j x₀) (ZMod 2)) (i : ℤ),
        Function.Injective (homologyMap ((T.sublevelUmkehrHom rfl b).app 𝓕) i).hom := by
  have := ChartedSpace.locallyConnectedSpace E S
  have h (C : ConnectedComponents S) := exists_isFundamentalClass_of_two_eq_zero (E := E)
    (M := C.opens) (Λ := ZMod 2) (by decide) rfl
  choose μ hμ using h
  obtain ⟨ν, hν⟩ := exists_isFundamentalClass_of_two_eq_zero (M := M') (Λ := ZMod 2) (by decide)
    hdim.symm
  -- On some component `C` of `S` the composite `j ∘ u` has mod 2 degree one.
  obtain ⟨C, hC⟩ := (singularHomologyFunctor_map_ne_zero_iff_exists_connectedComponents rfl
    hdim.symm hμ hν (j.comp u)).1 hju
  obtain ⟨D₀, D₁, T, h₀, h₁, H⟩ :=
    hf₀.exists_mapDatum_smul_eq_zero_of_homologyMap_sublevelUmkehrHom_eq_zero (S := C.opens) hf₁
      hdim (u.comp (.subtypeVal _)) j (fun x ↦ hb x) x₀ (ZMod 2)
  refine ⟨D₀, D₁, T, h₀, h₁, fun 𝓕 i ↦ (injective_iff_map_eq_zero _).2 fun α hα ↦ ?_⟩
  simpa using H (μ C) (hμ C) ν hν 1 (hC.trans (one_smul _ ν).symm) 𝓕 i α hα

end Exists

end DGMorseDatum

end TauCeti
