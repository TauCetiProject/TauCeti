/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RestrictedCoefficients
public import TauCeti.Algebra.Homology.DG.Twisted.Transpose
public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra.Reversal
public import TauCeti.Geometry.Manifold.Morse.DG.Parametrized

/-!
# DG Morse cochains and the cochain pullback along a map

Let `f` be a Morse function on a compact boundaryless manifold `M` with an adapted
pseudo-gradient, and `S` a twisting chain system on its trajectory spaces, graded by `ind`. The
Barraud–Cornea cocycle `m` of `S` (`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`) evaluates
the broken trajectories into the Moore loops of a space `Y` at `y₀`, through a map `θ : M → Y`
sending every critical point to `y₀`, and the DG Morse complex is its twisted complex with
coefficients in a DG local system, a right DG module over `C_*(Ω_{y₀} Y)`.

The DG Morse **cochains** are the twisted complex of the transpose `mᵀ`
(`TauCeti.TwistingCocycle.transpose`), the cocycle with values in the graded opposite of
`C_*(Ω_{y₀} Y)` that runs against the trajectories, on the generators graded by `-ind`. With
coefficients in a left module `N` this twisted complex is the Hom complex `Hom(K_m, N)` out of the
semi-free module of `m` (`TauCeti.TwistingCocycle.dgRightModuleHomComplexIso`), the cochain side of
Poincaré duality for DG Morse homology. A DG local system `𝓕` is a right module; the reversal of
loops `C_*(Ω_{y₀} Y)ᵒᵖ → C_*(Ω_{y₀} Y)` (`TauCeti.loopChainOpReversal`) makes it a left module, and
carrying `mᵀ` along the reversal gives the **Barraud–Cornea cochain cocycle**
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCochainCocycle`), with values in `C_*(Ω_{y₀} Y)`
itself, whose twisted complexes with coefficients in `𝓕` are those of `mᵀ` with coefficients in `𝓕`
restricted along the reversal
(`TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso`), and whose entry from `y`
to `x` is the reversed chain of trajectories from `x` down to `y`, with the transpose sign
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCochainCocycle_m`). Its
twisted complex with coefficients in `𝓕` is the **DG Morse cochain complex**
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainComplex`), functorial in `𝓕`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainComplexFunctor`). Like the Barraud–Cornea cocycle,
the cochain cocycle is natural in the target space: for a based map `g : (Y, y₀) → (Y', y₁)` the
cochain cocycle for `g ∘ θ` is the image of the one for `θ` under `C_*(Ωg)`
(`TauCeti.IsAdaptedPseudoGradient.map_loopChainMap_barraudCorneaCochainCocycle`), and the twisted
complex of that image with coefficients `𝓖` is the DG Morse cochain complex for `θ` with the
pulled-back coefficients `g^* 𝓖`
(`TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso`).

For a continuous map `φ : M → M'` between such manifolds and a continuation chain system `T` on
the continuation spaces along `φ`, the transpose of the continuation cocycle of `T`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationCocycle`), carried along the reversal of loops,
is a continuation cocycle between the cochain cocycles running against `T`
(`TauCeti.IsAdaptedPseudoGradient.morseContinuationCochainCocycle`). Its continuation map is the
**cochain continuation map** `C^*(M'; 𝓕) → C^*(M; 𝓕)`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainContinuationHom`), natural in the coefficients. For
`φ` the identity it is the map that Poincaré duality matches with the continuation map of the
opposite functions.

For such a map `φ`, the direct map
`φ_* : H_*(M; g^* 𝓕) → H_*(M'; 𝓕)` (`TauCeti.IsAdaptedPseudoGradient.dgMorseComplexDirectHom`) is,
after reading the pulled-back coefficients through the pushed-forward cocycle, the continuation map
of a single continuation cocycle `ν` (`TauCeti.IsAdaptedPseudoGradient.morseDirectCocycle`). Its
transpose `νᵀ` runs backwards (`TauCeti.ContinuationCocycle.transpose`), and carried along the
reversal of loops it is the **cochain continuation cocycle**
(`TauCeti.IsAdaptedPseudoGradient.morseDirectCochainCocycle`), from the cochain cocycle of `M'` to
the image under `C_*(Ωg)` of that of `M`. Its continuation map, followed by the identification of
coefficients, is the **cochain pullback**

`φ^* : C^*(M'; 𝓕) → C^*(M; g^* 𝓕)`

(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHom`), a morphism of DG Morse cochain
complexes running against `φ`, natural in the coefficients
(`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHom_naturality`). It does not depend on the
continuation chain system up to chain homotopy: the parametrized cocycle joining the direct maps of
two continuation chain systems transposes to a parametrized cocycle between their cochain
continuation cocycles (`TauCeti.ParametrizedCocycle.transpose`), whence a chain homotopy between
the cochain pullbacks (`TauCeti.IsAdaptedPseudoGradient.dgMorseCochainPullbackHomHomotopy`), and the
same map on DG Morse cohomology
(`TauCeti.IsAdaptedPseudoGradient.homologyMap_dgMorseCochainPullbackHom_eq`).

This is the cochain pullback from which Barraud, Damian, Humilière and Oancea build the Umkehr map
`φ_! = D_M ∘ φ^* ∘ D_{M'}⁻¹` through Poincaré duality. As for the direct map, the continuation chain
system and the marked homotopy of the chain system of `f` are inputs.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `barraudCorneaCochainCocycle`: the transposed Barraud–Cornea cocycle, read through the reversal
  of loops.
* `dgMorseCochainComplex`, `dgMorseCochainComplexFunctor`: the DG Morse cochain complex with
  coefficients in a DG local system, and its functoriality in the coefficients.
* `morseContinuationCochainCocycle`, `dgMorseCochainContinuationHom`: the transposed continuation
  cocycle of a continuation chain system along a map, read through the reversal of loops, and its
  continuation map of DG Morse cochain complexes.
* `morseDirectCochainCocycle`: the transposed continuation cocycle of the direct map, read through
  the reversal of loops.
* `dgMorseCochainPullbackHom`: the cochain pullback `φ^*`.
* `dgMorseCochainPullbackHomHomotopy`: the chain homotopy between the cochain pullbacks of two
  continuation chain systems joined by a parametrized chain system.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `twistedCochainComplexXEquiv_dgMorseCochainContinuationHom_f`,
  `dgMorseCochainContinuationHom_naturality`: the cochain continuation map on the underlying
  functions on the critical points, and its naturality in the coefficients.
* `barraudCorneaCochainCocycle_m`, `morseContinuationCochainCocycle_ν`,
  `morseDirectCochainCocycle_ν`, `morseDirectCochainParametrizedCocycle_h`: the entries of the three
  cochain cocycles and of the parametrized cochain cocycle.
* `morseDirectCochainCocycle_ν_eq_map_transpose`: the cochain continuation cocycle of the direct map
  has the matrix of the transposed direct cocycle, carried back by the reversal of loops.
* `morseDirectCochainCocycle_ν_eq_zero_of_mapsTo`: if `φ` maps `{f₀ ≤ a}` into `{f₁ ≤ b}`, the
  cochain continuation cocycle never runs from the critical points above `b` to the sublevel
  `{f₀ ≤ a}`.
* `morseDirectCochainParametrizedCocycle_h_eq_zero_of_mapsTo`: the same for the parametrized cochain
  cocycle.
* `morseDirectCochainCocycle_ν_eq_zero_of_chain_eq_zero`: the entry into a critical point of index
  `0` of `f₀` vanishes with the chain of `T`.
* `morseDirectCochainCocycle_ν_eq_zero_of_lt`: the entry from a critical point of `f₁` into one of
  `f₀` of smaller index vanishes.
* `isTranspose_barraudCorneaCochainCocycle`: the Barraud–Cornea cocycle is the transpose of the
  cochain cocycle through the reversal of loops.
* `barraudCorneaCochainCocycle_m_eq_zero_of_le`: the cochain cocycle runs up `f`.
* `map_loopChainMap_barraudCorneaCochainCocycle`: the cochain cocycle is natural in the target.
* `twistedCochainComplexXEquiv_dgMorseCochainPullbackHom_f`: the cochain pullback on the underlying
  functions on the critical points.
* `dgMorseCochainPullbackHom_naturality`: the cochain pullback is natural in the coefficients.
* `homologyMap_dgMorseCochainPullbackHom_eq`: on DG Morse cohomology it does not depend on the
  continuation chain system.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3, 7 and 9.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.4 and 2.1.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff ContinuousMap Manifold

namespace TauCeti

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

/-! ### The Barraud–Cornea cochain cocycle -/

section Cocycle

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}

/-- **The Barraud–Cornea cochain cocycle** of a twisting chain system `S` graded by `ind`: the
transpose of the Barraud–Cornea cocycle of `S`, a twisting cocycle over the graded opposite of
`C_*(Ω_{y₀} Y)` graded by `-ind`, carried back to `C_*(Ω_{y₀} Y)` by the reversal of loops. Its
twisted complexes are the DG Morse cochains of `S`. -/
def barraudCorneaCochainCocycle
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R) :
    TwistingCocycle (R := R) (A := loopChainAlgebra Y y₀ R)
      (cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (cubicalChainDifferential (MooreLoopSpace Y y₀) R) (criticalPoints 𝓘(ℝ, E) f)
      (fun x ↦ -ind x) :=
  ((hX.barraudCorneaCocycle hf hdense hθ hc S).transpose
    (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)).map (loopChainOpReversal Y y₀ R)

/-- The Barraud–Cornea cochain cocycle is the transposed Barraud–Cornea cocycle, read through the
reversal of loops. -/
theorem barraudCorneaCochainCocycle_def
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R) :
    hX.barraudCorneaCochainCocycle hf hdense hθ hc S =
      ((hX.barraudCorneaCocycle hf hdense hθ hc S).transpose
        (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)).map
          (loopChainOpReversal Y y₀ R) :=
  (rfl)

/-- **The entries of the Barraud–Cornea cochain cocycle**: the entry from `y` to `x` is
`-(-1) ^ ((ind x - ind y) choose 2)` times the reversal of the entry of the Barraud–Cornea cocycle
from `x` to `y`, the chain of trajectories from `x` down to `y` with its loops and its coordinates
reversed. -/
@[simp]
theorem barraudCorneaCochainCocycle_m
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    (y x : criticalPoints 𝓘(ℝ, E) f) :
    (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m y x =
      -((InternalGrading.quadraticExponent (ind x - ind y)).negOnePow •
        GradedOpposite.unop (cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)
          (loopChainReversal Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x y))) := by
  rw [barraudCorneaCochainCocycle_def, TwistingCocycle.map_m, TwistingCocycle.transpose_m,
    map_neg, map_zsmul_unit, loopChainOpReversal_op]

/-- **The Barraud–Cornea cocycle is the transpose of the cochain cocycle**, through the reversal of
loops. -/
theorem isTranspose_barraudCorneaCochainCocycle
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R) :
    (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).IsTranspose
      (loopChainReversalLinearMap Y y₀ R) (hX.barraudCorneaCocycle hf hdense hθ hc S) :=
  have h : (hX.barraudCorneaCocycle hf hdense hθ hc S).IsTranspose
      (loopChainReversalLinearMap Y y₀ R) (hX.barraudCorneaCochainCocycle hf hdense hθ hc S) := by
    rw [barraudCorneaCochainCocycle_def]
    convert ((hX.barraudCorneaCocycle hf hdense hθ hc S).isTranspose_transpose
      (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)).map (loopChainOpReversal Y y₀ R)
    funext a
    rw [Function.comp_apply, loopChainOpReversal_op, loopChainReversalLinearMap_apply]
  h.symm loopChainReversalLinearMap_loopChainReversalLinearMap

/-- **The Barraud–Cornea cochain cocycle runs up `f`**: its entry from `y` to `x` vanishes unless
`f y < f x`, since the trajectory spaces from `x` down to `y` are then empty. -/
theorem barraudCorneaCochainCocycle_m_eq_zero_of_le
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R)
    {y x : criticalPoints 𝓘(ℝ, E) f} (hxy : f x ≤ f y) :
    (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).m y x = 0 := by
  rw [barraudCorneaCochainCocycle_m, hX.barraudCorneaCocycle_m_eq_zero_of_le hf hdense hθ hc S hxy]
  simp

/-- **The Barraud–Cornea cochain cocycle is natural in the target**: the cochain cocycle of `S`
for `g ∘ θ` is the image of the cochain cocycle for `θ` under the morphism `C_*(Ωg)` of chain
algebras. -/
@[simp]
theorem map_loopChainMap_barraudCorneaCochainCocycle {Y' : Type*} [TopologicalSpace Y'] {y₁ : Y'}
    (g : C(Y, Y')) (hg : g y₀ = y₁)
    (S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R) :
    (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).map (loopChainMap R g hg) =
      hX.barraudCorneaCochainCocycle hf hdense (θ := g.comp θ)
        (comp_apply_criticalPoints_eq hθ g hg) hc S :=
  TwistingCocycle.ext fun y x ↦ by
    -- Both entries are read through `barraudCorneaCochainCocycle_m`; the one for `g ∘ θ` is that
    -- of the image of the Barraud–Cornea cocycle under `C_*(Ωg)`, and the reversal of loops
    -- commutes with `C_*(Ωg)`.
    rw [TwistingCocycle.map_m, barraudCorneaCochainCocycle_m, barraudCorneaCochainCocycle_m,
      ← hX.map_loopChainMap_barraudCorneaCocycle hf hdense hθ g hg hc S, TwistingCocycle.map_m,
      loopChainReversal_loopChainMap,
      GradedOpposite.unop_op (cubicalChainInternalGrading (MooreLoopSpace Y' y₁) R), map_neg,
      map_zsmul_unit]

end Cocycle

/-! ### The DG Morse cochain complex -/

section Complex

variable (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R)

/-- **The DG Morse cochain complex** of a twisting chain system `S` on the trajectory spaces of
`f`, graded by the Morse index, with coefficients in a DG local system `𝓕` on `(Y, y₀)`: the
twisted complex of the Barraud–Cornea cochain cocycle of `S`, in which the generator `x` sits in
cohomological degree `ind x` and the differential runs from `y` to the critical points `x` above
it. Its body is exposed so that the continuation maps of twisted complexes are morphisms of DG
Morse cochain complexes. -/
@[expose] def dgMorseCochainComplex (𝓕 : DGLocalSystem Y y₀ R) :=
  (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).twistedCochainComplex 𝓕.differential
    𝓕.isDGRightModule

/-- The DG Morse cochain complex is the twisted complex of the Barraud–Cornea cochain cocycle. -/
theorem dgMorseCochainComplex_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX.dgMorseCochainComplex hf hdense hθ hc S 𝓕 =
      (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).twistedCochainComplex 𝓕.differential
        𝓕.isDGRightModule :=
  (rfl)

/-- **The DG Morse cochain complex as a functor of the coefficients**: a DG local system `𝓕` on
`(Y, y₀)` goes to the DG Morse cochain complex of `S`, and a morphism of DG local systems acts on
the coefficient of every critical point. -/
@[expose] def dgMorseCochainComplexFunctor :
    DGLocalSystem.{uM} Y y₀ R ⥤ CochainComplex (ModuleCat R) ℤ where
  obj 𝓕 := hX.dgMorseCochainComplex hf hdense hθ hc S 𝓕
  map {𝓕 𝓖} φ := (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).twistedCochainComplexMap
    𝓕.isDGRightModule 𝓖.isDGRightModule φ
  map_id _ := TwistingCocycle.twistedCochainComplexMap_id _ _
  map_comp φ ψ := TwistingCocycle.twistedCochainComplexMap_comp _ _ _ _ φ ψ

/-- The DG Morse cochain complex functor sends a DG local system to its DG Morse cochain complex.
-/
@[simp]
theorem dgMorseCochainComplexFunctor_obj (𝓕 : DGLocalSystem.{uM} Y y₀ R) :
    (hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).obj 𝓕 =
      hX.dgMorseCochainComplex hf hdense hθ hc S 𝓕 :=
  (rfl)

/-- A morphism of DG local systems acts on the DG Morse cochain complexes through the morphism of
twisted complexes of the Barraud–Cornea cochain cocycle. -/
@[simp]
theorem dgMorseCochainComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} (φ : 𝓕 ⟶ 𝓖) :
    (hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map φ =
      (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).twistedCochainComplexMap
        𝓕.isDGRightModule 𝓖.isDGRightModule φ :=
  (rfl)

/-- **DG Morse cohomology is invariant under quasi-isomorphisms of DG local systems**: a
quasi-isomorphism `𝓕 → 𝓖` induces a quasi-isomorphism of DG Morse cochain complexes. -/
theorem quasiIso_dgMorseCochainComplexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} Y y₀ R} {φ : 𝓕 ⟶ 𝓖}
    (hφ : DGRightModuleCat.IsQuasiIso φ) :
    QuasiIso ((hX.dgMorseCochainComplexFunctor hf hdense hθ hc S).map φ) :=
  (hX.barraudCorneaCochainCocycle hf hdense hθ hc S).quasiIso_twistedCochainComplexMap _ _ hφ

end Complex

/-! ### The cochain continuation map along a map -/

section CochainContinuation

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y : Type*} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ₁ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)

variable {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The cochain continuation cocycle along `φ`**: the transpose of the continuation cocycle along
`φ` of a continuation chain system `T` (`morseContinuationCocycle`), carried back from the graded
opposite of `C_*(Ω_{y₀} Y)` by the reversal of loops. It runs against `T`, from the Barraud–Cornea
cochain cocycle of `S₁` for `θ` to that of `S₀` for `θ ∘ φ`. -/
def morseContinuationCochainCocycle :
    ContinuationCocycle (hX₁.barraudCorneaCochainCocycle hf₁ hdense₁ hθ₁ hc₁ S₁)
      (hX₀.barraudCorneaCochainCocycle (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀) :=
  (hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ (θ.comp φ)
    (fun _ ↦ rfl) T).transpose.map (loopChainOpReversal Y y₀ R)

/-- **The entries of the cochain continuation cocycle**: the entry from `z`, a critical point of
`f₁`, to `x`, a critical point of `f₀`, is `(-1) ^ ((ind x - ind z) choose 2)` times the reversal
of the entry of the continuation cocycle along `φ` from `x` to `z`. -/
@[simp]
theorem morseContinuationCochainCocycle_ν (z : criticalPoints 𝓘(ℝ, E') f₁)
    (x : criticalPoints 𝓘(ℝ, E) f₀) :
    (hX₀.morseContinuationCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
        T).ν z x =
      (InternalGrading.quadraticExponent ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
          manifoldMorseIndex 𝓘(ℝ, E') f₁ z)).negOnePow •
        GradedOpposite.unop (cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)
          (loopChainReversal Y y₀ R ((hX₀.morseContinuationCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
            hdense₀ hdense₁ hθ₀ hθ₁ (θ.comp φ) (fun _ ↦ rfl) T).ν x z)) := by
  simp only [morseContinuationCochainCocycle, ContinuationCocycle.map_ν,
    ContinuationCocycle.transpose_ν, map_zsmul_unit, loopChainOpReversal_op]

/-- **The cochain continuation map of DG Morse cochain complexes along `φ`**, for a continuation
chain system `T` from `S₀` to `S₁` on the continuation spaces along `φ` and a DG local system `𝓕`
on `(Y, y₀)`: the continuation map of `morseContinuationCochainCocycle T`, from the DG Morse cochain
complex of `S₁` for `θ` to the DG Morse cochain complex of `S₀` for `θ ∘ φ`. It runs against the
continuation map of DG Morse complexes along `φ` (`dgMorseComplexContinuationHom`), whose matrix it
transposes. -/
def dgMorseCochainContinuationHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₁.dgMorseCochainComplex hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕 ⟶
      hX₀.dgMorseCochainComplex (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀ 𝓕 :=
  (hX₀.morseContinuationCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
    T).continuationHom 𝓕.isDGRightModule

/-- The cochain continuation map is the continuation map of the cochain continuation cocycle. -/
theorem dgMorseCochainContinuationHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseCochainContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 =
      (hX₀.morseContinuationCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁
        T).continuationHom 𝓕.isDGRightModule :=
  (rfl)

/-- **The cochain continuation map on the underlying functions**: it sends a function `a` on the
critical points of `f₁` to the function on the critical points of `f₀` whose value at `x` is
`Σ_z a z · νᵀ z x`, the right action of the entries of the cochain continuation cocycle `νᵀ`. -/
theorem twistedCochainComplexXEquiv_dgMorseCochainContinuationHom_f (𝓕 : DGLocalSystem Y y₀ R)
    (n : ℤ) (a : (hX₁.dgMorseCochainComplex hf₁ hdense₁ hθ₁ hc₁ S₁ 𝓕).X n) :
    (twistedCochainComplexXEquiv
        (hX₀.barraudCorneaCochainCocycle (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀).mem_graded
        (hX₀.barraudCorneaCochainCocycle (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀).twisting
        𝓕.isDGRightModule n
        (((hX₀.dgMorseCochainContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T
          𝓕).f n).hom a) : criticalPoints 𝓘(ℝ, E) f₀ → 𝓕) =
      fun x ↦ ∑ z, MulOpposite.op ((hX₀.morseContinuationCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
          hdense₀ hdense₁ hθ₀ hθ₁ T).ν z x) •
        (twistedCochainComplexXEquiv
          (hX₁.barraudCorneaCochainCocycle hf₁ hdense₁ hθ₁ hc₁ S₁).mem_graded
          (hX₁.barraudCorneaCochainCocycle hf₁ hdense₁ hθ₁ hc₁ S₁).twisting
          𝓕.isDGRightModule n a : criticalPoints 𝓘(ℝ, E') f₁ → 𝓕) z :=
  (ContinuationCocycle.continuationHom_f_apply (hX₀.morseContinuationCochainCocycle φ hX₁ h₀ h₁ hf₀
    hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T) 𝓕.isDGRightModule n a).trans
    (funext fun _ ↦ continuationMap_apply _ _ _)

/-- **The cochain continuation map is natural in the coefficients**: for a morphism `ψ : 𝓕 ⟶ 𝓖` of
DG local systems on `(Y, y₀)`, it commutes with the morphisms of DG Morse cochain complexes induced
by `ψ` for `θ` and for `θ ∘ φ`. -/
@[reassoc]
theorem dgMorseCochainContinuationHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX₁.dgMorseCochainComplexFunctor hf₁ hdense₁ hθ₁ hc₁ S₁).map ψ ≫
      hX₀.dgMorseCochainContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓖 =
    hX₀.dgMorseCochainContinuationHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθ₁ T 𝓕 ≫
      (hX₀.dgMorseCochainComplexFunctor (θ := θ.comp φ) hf₀ hdense₀ hθ₀ hc₀ S₀).map ψ := by
  rw [dgMorseCochainComplexFunctor_map, dgMorseCochainComplexFunctor_map,
    dgMorseCochainContinuationHom_def, dgMorseCochainContinuationHom_def]
  exact (ContinuationCocycle.continuationHom_twistedCochainComplexMap _ _ _ ψ).symm

end CochainContinuation

/-! ### The cochain pullback along a map -/

section CochainPullback

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type u} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type*} [Countable ι]

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
  (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))

variable {Y₀ : Type*} [TopologicalSpace Y₀] {θ₀ : C(M, Y₀)} {x₀ : Y₀}
  (hθ₀ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ₀ x = x₀)
  {Y : Type v} [TopologicalSpace Y] {θ : C(M', Y)} {y₀ : Y}
  (hθφ : ∀ x : criticalPoints 𝓘(ℝ, E) f₀, θ (φ x) = y₀)
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E') f₁, θ x = y₀)
  (g : C(Y₀, Y)) (hg : g x₀ = y₀) (H : (g.comp θ₀).Homotopy (θ.comp φ))

variable {R : Type v} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f₀)]
  [Fintype (criticalPoints 𝓘(ℝ, E') f₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) f₀)]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) R}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) R}
  (Tm : S₀.MarkedHomotopy
    (hX₀.length_morseLevelPath_comp_inclusion_morseBrokenTrajectorySpaceComp hf₀ hdense₀ hc₀))
  (T : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁)

/-- **The cochain continuation cocycle of the direct map along `φ`**: the transpose of the
continuation cocycle of the direct map (`morseDirectCocycle`), carried back from the graded
opposite of `C_*(Ω_{y₀} Y)` by the reversal of loops. It runs against `φ`, from the Barraud–Cornea
cochain cocycle of `S₁` for `θ` to the one of `S₀` for `g ∘ θ₀`, which is the image under `C_*(Ωg)`
of the one for `θ₀` (`map_loopChainMap_barraudCorneaCochainCocycle`); it is stated with the
latter target, from which the pulled-back coefficients are read. -/
def morseDirectCochainCocycle :
    ContinuationCocycle (hX₁.barraudCorneaCochainCocycle hf₁ hdense₁ hθ hc₁ S₁)
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).map (loopChainMap R g hg)) :=
  let ν := (hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
    T).transpose.map (loopChainOpReversal Y y₀ R)
  { ν := ν.ν
    mem_graded := ν.mem_graded
    continuation := fun z x ↦ by
      rw [map_loopChainMap_barraudCorneaCochainCocycle]
      exact ν.continuation z x }

/-- **The entries of the cochain continuation cocycle**: the entry from `z`, a critical point of
`f₁`, to `x`, a critical point of `f₀`, is `(-1) ^ ((ind x - ind z) choose 2)` times the reversal
of the entry of the continuation cocycle of the direct map from `x` to `z`. -/
@[simp]
theorem morseDirectCochainCocycle_ν (z : criticalPoints 𝓘(ℝ, E') f₁)
    (x : criticalPoints 𝓘(ℝ, E) f₀) :
    (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν z x =
      (InternalGrading.quadraticExponent ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
          manifoldMorseIndex 𝓘(ℝ, E') f₁ z)).negOnePow •
        GradedOpposite.unop (cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)
          (loopChainReversal Y y₀ R ((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν x z)) := by
  simp only [morseDirectCochainCocycle, ContinuationCocycle.map_ν, ContinuationCocycle.transpose_ν,
    map_zsmul_unit, loopChainOpReversal_op]

/-- **The cochain continuation cocycle of a map of sublevels.** If `φ` maps `{f₀ ≤ a}` into
`{f₁ ≤ b}`, the entry of the cochain continuation cocycle from a critical point `z` of `f₁` with
`b < f₁ z` to a critical point `x` of `f₀` with `f₀ x ≤ a` vanishes. -/
theorem morseDirectCochainCocycle_ν_eq_zero_of_mapsTo {a b : ℝ}
    (hab : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b}) {z : criticalPoints 𝓘(ℝ, E') f₁}
    {x : criticalPoints 𝓘(ℝ, E) f₀} (hz : b < f₁ z) (hx : f₀ x ≤ a) :
    (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T).ν z x = 0 := by
  rw [morseDirectCochainCocycle_ν, morseDirectCocycle_ν_eq_zero_of_mapsTo hX₀ φ hX₁ h₀ h₁ hf₀ hf₁
    hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hab hx hz]
  simp

/-- **The entry of the cochain continuation cocycle into a minimum vanishes along a vanishing
chain.** If the chain of `T` from a critical point `p` of index `0` of `f₀` to `r` vanishes, as when
the continuation space from `p` to `r` is empty, so does the entry `νᵀ r p` of the cochain
continuation cocycle (`morseDirectCochainCocycle`). -/
theorem morseDirectCochainCocycle_ν_eq_zero_of_chain_eq_zero {p : criticalPoints 𝓘(ℝ, E) f₀}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 0) {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hT : T.chain p r = 0) :
    (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm T).ν r p = 0 := by
  rw [morseDirectCochainCocycle_ν, morseDirectCocycle_ν_eq_zero_of_chain_eq_zero hX₀ φ hX₁ h₀ h₁
    hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T hp hT]
  simp

/-- **The entries of the cochain continuation cocycle never lower the index.** The entry `νᵀ r p`
of the cochain continuation cocycle (`morseDirectCochainCocycle`) from a critical point `r` of `f₁`
into a critical point `p` of `f₀` of smaller index vanishes. In particular only minima of `f₁` have
entries into a minimum of `f₀`. -/
theorem morseDirectCochainCocycle_ν_eq_zero_of_lt
    {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E') f₁}
    (hpr : manifoldMorseIndex 𝓘(ℝ, E) f₀ p < manifoldMorseIndex 𝓘(ℝ, E') f₁ r) :
    (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
      Tm T).ν r p = 0 :=
  ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ (fun _ ↦ cubicalChainGrading_eq_bot _ R)
    (by simpa using hpr)

/-- **The cochain continuation cocycle is the transposed direct cocycle**: its matrix is that of
the transpose of the continuation cocycle of the direct map, carried back by the reversal of loops.
The two cocycles differ only in the twisting cocycles of their types. -/
theorem morseDirectCochainCocycle_ν_eq_map_transpose :
    (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T).ν =
      (((hX₀.morseDirectCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T).transpose (G := cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)).map
          (loopChainOpReversal Y y₀ R)).ν :=
  (rfl)

/-- **The cochain pullback of DG Morse cochain complexes along `φ`**, from the DG Morse cochain
complex of `S₁` for `θ` with coefficients in `𝓕` to the DG Morse cochain complex of `S₀` for `θ₀`
with coefficients in the pullback `g^* 𝓕`: the continuation map of the cochain continuation cocycle
`morseDirectCochainCocycle`, followed by the identification
`TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso` of the twisted complex of the
pushed-forward cochain cocycle with that of the cochain cocycle with pulled-back coefficients. For
`Y₀ = M`, `Y = M'`, `g = φ` and `T` given by fundamental chains of the continuation spaces, it
models the chain-level pullback `φ^* : C^*(M'; 𝓕) → C^*(M; φ^* 𝓕)`. -/
def dgMorseCochainPullbackHom (𝓕 : DGLocalSystem Y y₀ R) :
    hX₁.dgMorseCochainComplex hf₁ hdense₁ hθ hc₁ S₁ 𝓕 ⟶
      hX₀.dgMorseCochainComplex hf₀ hdense₀ hθ₀ hc₀ S₀ ((DGLocalSystem.pullback R g hg).obj 𝓕) :=
  (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T).continuationHom 𝓕.isDGRightModule ≫
    ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀
      S₀).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg) 𝓕).inv

/-- The cochain pullback is the continuation map of the cochain continuation cocycle, followed by
the identification of the pulled-back coefficients. -/
theorem dgMorseCochainPullbackHom_def (𝓕 : DGLocalSystem Y y₀ R) :
    hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 =
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T).continuationHom 𝓕.isDGRightModule ≫
        ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀
          S₀).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg) 𝓕).inv :=
  (rfl)

/-- **The cochain pullback on the underlying functions**: it sends a function `a` on the critical
points of `f₁` to the function on the critical points of `f₀` whose value at `x` is
`Σ_z a z · νᵀ z x`, the right action of the entries of the cochain continuation cocycle `νᵀ`, read
in the pulled-back coefficients. -/
theorem twistedCochainComplexXEquiv_dgMorseCochainPullbackHom_f (𝓕 : DGLocalSystem Y y₀ R)
    (n : ℤ) (a : (hX₁.dgMorseCochainComplex hf₁ hdense₁ hθ hc₁ S₁ 𝓕).X n) :
    (twistedCochainComplexXEquiv (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).mem_graded
        (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀ S₀).twisting
        ((DGLocalSystem.pullback R g hg).obj 𝓕).isDGRightModule n
        (((hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
          hg H Tm T 𝓕).f n).hom a) :
          criticalPoints 𝓘(ℝ, E) f₀ → (DGLocalSystem.pullback R g hg).obj 𝓕) =
      fun x ↦ (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R g hg) 𝓕).symm
        (∑ z, MulOpposite.op ((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
            hdense₁ hθ₀ hθφ hθ g hg H Tm T).ν z x) •
          (twistedCochainComplexXEquiv
            (hX₁.barraudCorneaCochainCocycle hf₁ hdense₁ hθ hc₁ S₁).mem_graded
            (hX₁.barraudCorneaCochainCocycle hf₁ hdense₁ hθ hc₁ S₁).twisting
            𝓕.isDGRightModule n a : criticalPoints 𝓘(ℝ, E') f₁ → 𝓕) z) := by
  -- The `f n` of the composite is the composite of the `f n` by definition; `rw` cannot see it
  -- because the DG Morse cochain complexes unfold to twisted complexes only at default
  -- transparency, so the identification of coefficients is applied as a term.
  refine ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀
    S₀).twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f
      (loopChainMap R g hg) 𝓕 n ((((hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
        hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T).continuationHom 𝓕.isDGRightModule).f n).hom
          a)).trans ?_
  funext x
  refine congrArg _ ((congrFun (ContinuationCocycle.continuationHom_f_apply
    (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
      T) 𝓕.isDGRightModule n a) x).trans ?_)
  rw [continuationMap_apply]

/-- **The cochain pullback is natural in the coefficients**: for a morphism `ψ : 𝓕 ⟶ 𝓖` of DG local
systems on `(Y, y₀)`, the cochain pullback commutes with the morphism of DG Morse cochain complexes
induced by `ψ` on the source and by its pullback `g^* ψ` on the target. -/
@[reassoc]
theorem dgMorseCochainPullbackHom_naturality {𝓕 𝓖 : DGLocalSystem Y y₀ R} (ψ : 𝓕 ⟶ 𝓖) :
    (hX₁.dgMorseCochainComplexFunctor hf₁ hdense₁ hθ hc₁ S₁).map ψ ≫
      hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T 𝓖 =
    hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm
        T 𝓕 ≫
      (hX₀.dgMorseCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀).map
        ((DGLocalSystem.pullback R g hg).map ψ) := by
  have hK := (ContinuationCocycle.continuationHom_twistedCochainComplexMap
    (ν := hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg
      H Tm T) (f := ψ)).symm
  have hP' := (hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀
    S₀).twistedCochainComplexRestrictScalarsObjIso_inv_naturality (loopChainMap R g hg) ψ
  -- The objects of `hK` and `hP'` are stated through `dgMorseCochainComplexFunctor.obj`, those of
  -- the goal through `dgMorseCochainComplex`; the two agree only after unfolding the functor, so
  -- `rw` cannot rewrite with them in the goal, and the steps are chained as terms.
  rw [dgMorseCochainPullbackHom_def, dgMorseCochainPullbackHom_def]
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker hK _).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ hP').trans (Category.assoc _ _ _).symm)))

/-- **The cochain pullbacks as a natural transformation**: the cochain pullbacks form a natural
transformation from the DG Morse cochain complex functor of `S₁` for `θ` to the DG Morse cochain
complex functor of `S₀` for `θ₀`, precomposed with the pullback along `g`. -/
def dgMorseCochainComplexFunctorPullbackHom :
    hX₁.dgMorseCochainComplexFunctor hf₁ hdense₁ hθ hc₁ S₁ ⟶
      DGLocalSystem.pullback R g hg ⋙ hX₀.dgMorseCochainComplexFunctor hf₀ hdense₀ hθ₀ hc₀ S₀ where
  app 𝓕 := hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
    hg H Tm T 𝓕
  naturality _ _ ψ := hX₀.dgMorseCochainPullbackHom_naturality φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
    hdense₁ hθ₀ hθφ hθ g hg H Tm T ψ

/-- The components of `dgMorseCochainComplexFunctorPullbackHom` are the cochain pullbacks. -/
@[simp]
theorem dgMorseCochainComplexFunctorPullbackHom_app (𝓕 : DGLocalSystem Y y₀ R) :
    (hX₀.dgMorseCochainComplexFunctorPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm T).app 𝓕 =
      hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T 𝓕 :=
  (rfl)

/-! ### Independence of the continuation chain system -/

variable {T} {T' : ContinuationChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁}
  (η : ParametrizedChainSystem
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceSourceComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceTargetComp (φ.comp ContinuousMap.snd) hX₁ hf₁ hc₁ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 0 x y)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseParametrizedSpaceIncl (φ.comp ContinuousMap.snd) hX₁ hf₁ c₀ c₁ 1 x y) T T')

/-- **The parametrized cocycle between the cochain continuation cocycles** of two continuation
chain systems `T` and `T'` along `φ`, joined by a parametrized chain system `η` on the constant
homotopy at `φ`: the parametrized cocycle of `η` (`morseParametrizedCocycle`), composed on the left
with the continuation cocycle of the homotopy of collapse maps, is a parametrized cocycle between
the continuation cocycles of the two direct maps; its transpose, carried back by the reversal of
loops, joins the two cochain continuation cocycles. -/
def morseDirectCochainParametrizedCocycle :
    ParametrizedCocycle
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T)
      (hX₀.morseDirectCochainCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T') :=
  let η' := (((ParametrizedCocycle.ofEq (hX₀.morseDirectCocycle_def φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
      hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T)).trans
    (((hX₀.morseParametrizedCocycle (φ.comp ContinuousMap.snd) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀
      hdense₁ (ψ := θ.comp φ) (fun _ _ ↦ rfl) hθφ hθ η).compLeft (loopChain_isDGAlgebra Y y₀ R)
    (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀ (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀
      H Tm)).trans (ParametrizedCocycle.ofEq (hX₀.morseDirectCocycle_def φ hX₁ h₀ h₁ hf₀ hf₁ hc₀
        hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H Tm T').symm))).transpose).map
    (loopChainOpReversal Y y₀ R)
  { h := η'.h
    mem_graded := η'.mem_graded
    parametrized := fun z x ↦ by
      -- The cocycle also occurs in the types of the continuation cocycles, which `rw` cannot
      -- rewrite, so the entries of the target cocycle are rewritten by `simp only`.
      simp only [map_loopChainMap_barraudCorneaCochainCocycle]
      exact η'.parametrized z x }

/-- **The entries of the parametrized cochain cocycle**: the entry from `z`, a critical point of
`f₁`, to `x`, a critical point of `f₀`, is `(-1) ^ ((ind x - ind z) choose 2)` times the reversal
of the entry from `x` to `z` of the parametrized cocycle of `η` composed on the left with the
continuation cocycle of the homotopy of collapse maps. -/
@[simp]
theorem morseDirectCochainParametrizedCocycle_h (z : criticalPoints 𝓘(ℝ, E') f₁)
    (x : criticalPoints 𝓘(ℝ, E) f₀) :
    (hX₀.morseDirectCochainParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
        hθ g hg H Tm η).h z x =
      (InternalGrading.quadraticExponent ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) -
          manifoldMorseIndex 𝓘(ℝ, E') f₁ z)).negOnePow •
        GradedOpposite.unop (cubicalChainInternalGrading (MooreLoopSpace Y y₀) R)
          (loopChainReversal Y y₀ R
            (((hX₀.morseParametrizedCocycle (φ.comp ContinuousMap.snd) hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁
              hdense₀ hdense₁ (ψ := θ.comp φ) (fun _ _ ↦ rfl) hθφ hθ η).compLeft
                (loopChain_isDGAlgebra Y y₀ R)
                (hX₀.barraudCorneaCollapseCocycle hf₀ hdense₀
                  (comp_apply_criticalPoints_eq hθ₀ g hg) hθφ hc₀ H Tm)).h x z)) := by
  simp only [morseDirectCochainParametrizedCocycle, ParametrizedCocycle.map_h,
    ParametrizedCocycle.transpose_h, map_zsmul_unit, loopChainOpReversal_op]
  refine congrArg (fun a ↦ _ • GradedOpposite.unop _ (loopChainReversal Y y₀ R a)) ?_
  -- The two `ofEq` factors contribute zero entries. The endpoints of the composed cocycles agree
  -- with those of the `ofEq` factors only up to unfolding `ContinuousMap.curry`, so `rw` and `simp`
  -- cannot rewrite with `ParametrizedCocycle.trans_h`, and it is applied as a term.
  refine (congrFun₂ (ParametrizedCocycle.trans_h _ _) x z).trans ?_
  simp only [ParametrizedCocycle.ofEq_h, Pi.add_apply, Pi.zero_apply, zero_add]
  refine (congrFun₂ (ParametrizedCocycle.trans_h _ _) x z).trans ?_
  rw [Pi.add_apply, Pi.add_apply]
  exact (congrArg (_ + ·) (congrFun₂ (ParametrizedCocycle.ofEq_h _) x z)).trans (add_zero _)

/-- **The parametrized cochain cocycle of a map of sublevels.** If `φ` maps `{f₀ ≤ a}` into
`{f₁ ≤ b}`, the entry of the parametrized cochain cocycle from a critical point `z` of `f₁` with
`b < f₁ z` to a critical point `x` of `f₀` with `f₀ x ≤ a` vanishes: the homotopy of collapse maps
does not raise `f₀`, and the parametrized cocycle on the constant homotopy at `φ` vanishes from the
sublevel `{f₀ ≤ a}` to the points above `b`. -/
theorem morseDirectCochainParametrizedCocycle_h_eq_zero_of_mapsTo {a b : ℝ}
    (hab : MapsTo φ {m | f₀ m ≤ a} {m | f₁ m ≤ b}) {z : criticalPoints 𝓘(ℝ, E') f₁}
    {x : criticalPoints 𝓘(ℝ, E) f₀} (hz : b < f₁ z) (hx : f₀ x ≤ a) :
    (hX₀.morseDirectCochainParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
      hθ g hg H Tm η).h z x = 0 := by
  rw [morseDirectCochainParametrizedCocycle_h, ParametrizedCocycle.compLeft_h, Matrix.mul_apply,
    Finset.sum_eq_zero fun y _ ↦ ?_]
  · simp
  rw [Matrix.signTwist_apply, Matrix.of_apply, Matrix.of_apply]
  rcases lt_or_ge (f₀ x) (f₀ y) with hxy | hyx
  · rw [barraudCorneaCollapseCocycle_ν_eq_zero_of_value_le _ _ _ _ _ _ _ _ hxy.le
      fun h ↦ hxy.ne (by rw [h]), smul_zero, zero_mul]
  · rw [morseParametrizedCocycle_h_eq_zero_of_mapsTo (ψ := θ.comp φ) hX₀ _ hX₁ h₀ h₁ hf₀ hf₁ hc₀
      hc₁ hdense₀ hdense₁ (fun _ _ ↦ rfl) hθφ hθ η (fun _ ↦ hab) (hyx.trans hx) hz, mul_zero]

/-- **The cochain pullback along `φ` does not depend on the continuation chain system, up to chain
homotopy.** Two continuation chain systems `T` and `T'` along `φ`, joined by a parametrized chain
system `η` on the constant homotopy at `φ`, give chain homotopic cochain pullbacks, by the homotopy
of `morseDirectCochainParametrizedCocycle`. -/
def dgMorseCochainPullbackHomHomotopy (𝓕 : DGLocalSystem Y y₀ R) :
    Homotopy
      (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T' 𝓕)
      (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
        Tm T 𝓕) :=
  ((hX₀.morseDirectCochainParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ
    hθ g hg H Tm η).homotopy 𝓕.isDGRightModule).compRight
      ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀
        S₀).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg) 𝓕).inv

/-- The components of the chain homotopy between the cochain pullbacks of `T'` and of `T` are those
of the homotopy of `morseDirectCochainParametrizedCocycle`, followed by the identification of the
pulled-back coefficients. -/
@[simp]
theorem dgMorseCochainPullbackHomHomotopy_hom (𝓕 : DGLocalSystem Y y₀ R) (i j : ℤ) :
    (hX₀.dgMorseCochainPullbackHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
        hg H Tm η 𝓕).hom i j =
      ((hX₀.morseDirectCochainParametrizedCocycle φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀
          hθφ hθ g hg H Tm η).homotopy 𝓕.isDGRightModule).hom i j ≫
        ((hX₀.barraudCorneaCochainCocycle hf₀ hdense₀ hθ₀ hc₀
          S₀).twistedCochainComplexRestrictScalarsObjIso (loopChainMap R g hg) 𝓕).inv.f j :=
  (rfl)

include η in
/-- **The cochain pullback along `φ` on DG Morse cohomology does not depend on the continuation
chain system**: two continuation chain systems along `φ`, joined by a parametrized chain system on
the constant homotopy at `φ`, induce the same map in every degree. -/
theorem homologyMap_dgMorseCochainPullbackHom_eq (𝓕 : DGLocalSystem Y y₀ R) (n : ℤ) :
    HomologicalComplex.homologyMap
        (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T' 𝓕) n =
      HomologicalComplex.homologyMap
        (hX₀.dgMorseCochainPullbackHom φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g hg H
          Tm T 𝓕) n :=
  (hX₀.dgMorseCochainPullbackHomHomotopy φ hX₁ h₀ h₁ hf₀ hf₁ hc₀ hc₁ hdense₀ hdense₁ hθ₀ hθφ hθ g
    hg H Tm η 𝓕).homologyMap_eq n

end CochainPullback

end IsAdaptedPseudoGradient

end TauCeti
