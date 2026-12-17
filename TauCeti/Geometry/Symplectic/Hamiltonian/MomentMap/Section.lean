/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree

/-!
# Sections of a torus moment map and their angle maps

Let a commutative Lie group `G` with Lie algebra `𝔤` act smoothly on a manifold `M` with a closed
two-form `σ`, preserving it, with moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData`), with the convention `ι_{ξ_M} σ = -dμ_ξ`. A *section*
of `μ` over an open set `U ⊆ 𝔤*` is a map `s : 𝔤* → M`, smooth on `U`, with `μ (s c) = c` for
`c ∈ U`. Its **angle map**

`Ψ_s(X, c) = exp X • s c`, for `(X, c) ∈ 𝔤 × U`

(`TauCeti.torusAngleMap`), sweeps the section around by the group. The angle map and its
differential are defined for maps `s : P → M` from any normed space, such as a family
`s : 𝔤* × F → M` of sections parametrized by a slice `F` of the levels of `μ`. Its differential is
`dΨ_s(Y, b) = Y_M + d(g •)(ds b)` for `g = exp X` (`TauCeti.mfderiv_torusAngleMap`), and it pulls
`σ` back to

`Ψ_s^* σ ((Y, b), (Y', b')) = b Y' - b' Y + (s^* σ)(b, b')`

(`eval₂_mfderiv_torusAngleMap`): the orbits are isotropic, since `μ` is invariant, an orbit
direction `Y_M` pairs with `d(g •)(ds b)` to `-b Y`, since `μ ∘ s` is the identity, and `g`
preserves `σ`. So `Ψ_s^* σ` is the canonical form `ω₀((Y, b), (Y', b')) = b Y' - b' Y` of
`𝔤 × 𝔤*` exactly when `s` is *isotropic*, `s^* σ = 0`.

Every section over a star-convex open set can be made isotropic by moving it by the group,
`c ↦ exp (k c) • s c` (`exists_contDiffOn_eval₂_mfderiv_torusAngleMap_section_eq_zero`). The
moved section is `c ↦ Ψ_s(k c, c)`, so it pulls `σ` back to `s^* σ` plus the two-form
`(b, b') ↦ b (dk b') - b' (dk b)` (`eval₂_mfderiv_torusAngleMap_section`). Since `σ` is closed,
`s^* σ = dβ` for a one-form `β` on `U` by the Poincaré lemma, and `k = β`, read in `𝔤 = 𝔤**`,
cancels it.

On a symplectic manifold, a moment map is a submersion at every point with trivial stabilizer, so
it has smooth local sections there; hence every point near which the action is free lies on an
isotropic section over a ball, through free points
(`exists_contMDiffOn_section_eval₂_mfderiv_eq_zero`). If moreover `dim M = 2 dim G`, the angle
map of an isotropic section pulls `σ` back to the nondegenerate form `ω₀`, so it is a local
diffeomorphism (`isLocalDiffeomorphAt_torusAngleMap`). These are the local action–angle
coordinates of a free Hamiltonian torus action of maximal rank, in which `σ = ∑ᵢ dcᵢ ∧ dXᵢ` for
dual coordinates `X` on `𝔤` and `c` on `𝔤*`.

Unqualified names below are in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

## Main definitions

* `TauCeti.torusAngleMap I G s`: the angle map `(X, c) ↦ exp X • s c` of a map `s : P → M`.

## Main results

* `TauCeti.mfderiv_torusAngleMap_inl`, `TauCeti.mfderiv_torusAngleMap_inr`,
  `TauCeti.mfderiv_torusAngleMap`: the differential of the angle map.
* `TauCeti.mfderiv_mulInvariantExp_smul_const`: the differential `Y ↦ Y_M` of the orbit map
  `X ↦ exp X • y`.
* `eval₂_fundamentalVectorField_mfderiv_smul`: `σ(ξ_M, d(g •) v) = -dμ_x(v)(ξ)` at `g • x`.
* `differential_mfderiv_section`: `dμ(ds b)(ξ) = π b ξ` for a map `s` with `μ ∘ s` linear.
* `eval₂_fundamentalVectorField_mfderiv_smul_section`: `σ(Y_M, d(g •)(ds b)) = -π b Y` when the
  moment map along `s` is a continuous linear map `π`, such as the identity along a section.
* `eval₂_mfderiv_torusAngleMap`: the pullback of `σ` by the angle map of a section.
* `eval₂_fundamentalVectorField_mfderiv_torusAngleMap`: `σ(Y_M, dΨ_s(Z, (b, w))) = -b Y` for the
  angle map of a family `s : 𝔤* × F → M` of sections.
* `eval₂_mfderiv_torusAngleMap_section`: the pullback of `σ` by a section moved by the group.
* `exists_contDiffOn_eval₂_mfderiv_torusAngleMap_section_eq_zero`: every section over a
  star-convex open set can be made isotropic by moving it by the group.
* `exists_contMDiffOn_section_eval₂_mfderiv_eq_zero`: isotropic sections through points near
  which the action is free.
* `torusAngleMap_eq_torusAngleMap_iff`: over free points, the angle map identifies exactly the
  angles with the same exponential.
* `injective_mfderiv_torusAngleMap`, `isLocalDiffeomorphAt_torusAngleMap`: the angle map of an
  isotropic section is an immersion, and for `dim M = 2 dim G` a local diffeomorphism.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 18.4 and 29.
* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706 (Lagrangian sections and the symplectic form in action-angle coordinates).
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
-/

public section

noncomputable section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ### The angle map of a section -/

variable (I G) in
/-- The **angle map** `(X, c) ↦ exp X • s c` of a map `s : P → M`, typically a section of a
moment map (`P = 𝔤*`) or a family of such sections parametrized by a slice
(`P = 𝔤* × F`), for the action of a Lie group `G` with Lie algebra `𝔤 = E` on `M`. -/
def torusAngleMap (s : P → M) (p : E × P) : M :=
  mulInvariantExp (I := I) (G := G) (p.1 : GroupLieAlgebra I G) • s p.2

omit [TopologicalSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The angle map sends `(X, c)` to `exp X • s c`. -/
@[simp]
theorem torusAngleMap_apply (s : P → M) (X : E) (c : P) :
    torusAngleMap I G s (X, c) =
      mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) • s c :=
  (rfl)

omit [TopologicalSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The angle map at the angle `0` is the section itself. -/
theorem torusAngleMap_zero (s : P → M) (c : P) :
    torusAngleMap I G s (0, c) = s c :=
  -- The zero of `E` is the zero of the Lie algebra `𝔤 = E`.
  (congrArg (· • s c) (mulInvariantExp_zero (I := I) (G := G))).trans (one_smul G (s c))

omit [TopologicalSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- **The angle map is equivariant**: translating the angle by `Y` acts by `exp Y`. -/
theorem mulInvariantExp_smul_torusAngleMap (s : P → M) (Y X : E) (c : P) :
    mulInvariantExp (I := I) (G := G) (Y : GroupLieAlgebra I G) • torusAngleMap I G s (X, c) =
      torusAngleMap I G s (Y + X, c) :=
  -- The sum in `E` is the sum in the Lie algebra `𝔤 = E`.
  (smul_smul _ _ (s c)).trans
    (congrArg (· • s c) (GroupLieAlgebra.mulInvariantExp_add (I := I) (G := G) Y X).symm)

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
/-- The angle map of a section smooth on `U` is smooth on `𝔤 × U`. -/
theorem contMDiffOn_torusAngleMap {s : P → M} {U : Set P} (hs : ContMDiffOn 𝓘(ℝ, P) I' ∞ s U) :
    ContMDiffOn 𝓘(ℝ, E × P) I' ∞ (torusAngleMap I G s) (univ ×ˢ U) := by
  have hexp : ContMDiff 𝓘(ℝ, E × P) I ∞
      fun p : E × P ↦ mulInvariantExp (I := I) (G := G) (p.1 : GroupLieAlgebra I G) :=
    contMDiff_mulInvariantExp.comp (contMDiff_iff_contDiff.2 contDiff_fst)
  have hsec : ContMDiffOn 𝓘(ℝ, E × P) I' ∞ (fun p : E × P ↦ s p.2) (univ ×ˢ U) :=
    hs.comp (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffOn fun _ hp ↦ hp.2
  exact (contMDiff_smul (I := I) (I' := I') (n := ∞)).comp_contMDiffOn
    (hexp.contMDiffOn.prodMk hsec)

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
/-- The angle map of a section smooth on `U` is continuous on every set of points over `U`. -/
theorem continuousOn_torusAngleMap {s : P → M} {U : Set P} (hs : ContMDiffOn 𝓘(ℝ, P) I' ∞ s U)
    {W : Set (E × P)} (hWU : ∀ p ∈ W, p.2 ∈ U) : ContinuousOn (torusAngleMap I G s) W :=
  ((contMDiffOn_torusAngleMap hs).mono fun p hp ↦ ⟨mem_univ _, hWU p hp⟩).continuousOn

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
/-- The angle map of a section smooth on an open set `U` is differentiable over `U`. -/
theorem mdifferentiableAt_torusAngleMap {s : P → M} {U : Set P} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, P) I' ∞ s U) {c : P} (hc : c ∈ U) (X : E) :
    MDifferentiableAt 𝓘(ℝ, E × P) I' (torusAngleMap I G s) (X, c) :=
  ((contMDiffOn_torusAngleMap hs).contMDiffAt
    ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hc⟩)).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
/-- **The angle directions.** In the direction `(Y, 0)`, the angle map moves its points along the
fundamental vector field of `Y`: `dΨ_s(Y, 0) = Y_M`. -/
theorem mfderiv_torusAngleMap_inl {s : P → M} {U : Set P} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, P) I' ∞ s U) {c : P} (hc : c ∈ U) (X Y : E) :
    mfderiv 𝓘(ℝ, E × P) I' (torusAngleMap I G s) (X, c) (Y, 0) =
      fundamentalVectorField (I := I) (G := G) I' (Y : GroupLieAlgebra I G)
        (torusAngleMap I G s (X, c)) := by
  -- The curve `t ↦ Ψ(X + t Y, c) = exp (t Y) • Ψ(X, c)` is an integral curve of `Y_M`.
  have hd0 : MDifferentiableAt 𝓘(ℝ, E × P) I' (torusAngleMap I G s)
      ((X, c) + (0 : ℝ) • ((Y, 0) : E × P)) := by
    rw [zero_smul, add_zero]
    exact mdifferentiableAt_torusAngleMap (I := I) (G := G) hU hs hc X
  have hline := hd0.mfderiv_comp_add_smul_apply_one
  rw [zero_smul, add_zero] at hline
  have hcurve : (fun t : ℝ ↦ torusAngleMap I G s ((X, c) + t • ((Y, 0) : E × P))) =
      fun t ↦ mulInvariantExp (I := I) (G := G) (t • (Y : GroupLieAlgebra I G)) •
        torusAngleMap I G s (X, c) := by
    funext t
    refine (congrArg (torusAngleMap I G s) ?_).trans
      (mulInvariantExp_smul_torusAngleMap (I := I) (G := G) s (t • Y) X c).symm
    simp [add_comm]
  have hflow (ξ : GroupLieAlgebra I G) (z : M) : HasMFDerivAt 𝓘(ℝ, ℝ) I'
      (fun t : ℝ ↦ mulInvariantExp (I := I) (G := G) (t • ξ) • z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (fundamentalVectorField (I := I) (G := G) I' ξ z)) := by
    have h := isMIntegralCurve_mulInvariantExp_smul_smul (I := I) (G := G) (I' := I') ξ z 0
    beta_reduce at h
    rw [zero_smul, mulInvariantExp_zero, one_smul] at h
    exact h
  rw [← hline, hcurve]
  -- `smulRight 1 u` is a map into a tangent space, where `smulRight_apply` does not match; its
  -- value at `1` is definitionally `1 • u`.
  exact (congrArg (fun L ↦ L (1 : ℝ)) (hflow Y (torusAngleMap I G s (X, c))).mfderiv).trans
    (one_smul ℝ _)

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
/-- **The differential of the exponential orbit map.** The map `X ↦ exp X • y` from `𝔤 = E` to `M`
has differential `Y ↦ Y_M (exp X • y)` at `X`. -/
theorem mfderiv_mulInvariantExp_smul_const (y : M) (X Y : E) :
    mfderiv 𝓘(ℝ, E) I' (fun X : E ↦ mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) • y)
        X Y =
      fundamentalVectorField (I := I) (G := G) I' (Y : GroupLieAlgebra I G)
        (mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) • y) := by
  -- The map is the angle map of the constant section `y`, along the line `X ↦ (X, 0)`.
  have hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ (fun _ : StrongDual ℝ E ↦ y) univ :=
    contMDiffOn_const
  have hι : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E × StrongDual ℝ E)
      (fun X : E ↦ ((X, 0) : E × StrongDual ℝ E)) X
      ((ContinuousLinearMap.id ℝ E).prod 0) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id X).prodMk (hasFDerivAt_const 0 X))
  have hf : (fun X : E ↦ mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) • y) =
      torusAngleMap I G (fun _ ↦ y) ∘ fun X : E ↦ ((X, 0) : E × StrongDual ℝ E) :=
    funext fun X ↦ (torusAngleMap_apply (I := I) (G := G) (fun _ ↦ y) X 0).symm
  rw [hf, ((mdifferentiableAt_torusAngleMap (I := I) (G := G) isOpen_univ hs (mem_univ 0)
    X).hasMFDerivAt.comp X hι).mfderiv]
  have h := mfderiv_torusAngleMap_inl (I := I) (G := G) isOpen_univ hs (mem_univ 0) X Y
  rw [torusAngleMap_apply] at h
  exact h

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
/-- **The action directions.** In the direction `(0, b)`, the angle map at `(X, c)` is the section
followed by the action of `exp X`: `dΨ_s(0, b) = d(exp X •)(ds b)`. -/
theorem mfderiv_torusAngleMap_inr {s : P → M} {U : Set P} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, P) I' ∞ s U) {c : P} (hc : c ∈ U) (X : E) (b : P) :
    mfderiv 𝓘(ℝ, E × P) I' (torusAngleMap I G s) (X, c) (0, b) =
      mfderiv I' I' (fun x : M ↦ mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) • x)
        (s c) (mfderiv 𝓘(ℝ, P) I' s c b) := by
  set g := mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G)
  have hd0 : MDifferentiableAt 𝓘(ℝ, E × P) I' (torusAngleMap I G s)
      ((X, c) + (0 : ℝ) • ((0, b) : E × P)) := by
    rw [zero_smul, add_zero]
    exact mdifferentiableAt_torusAngleMap (I := I) (G := G) hU hs hc X
  have hline := hd0.mfderiv_comp_add_smul_apply_one
  rw [zero_smul, add_zero] at hline
  have hcurve : (fun t : ℝ ↦ torusAngleMap I G s ((X, c) + t • ((0, b) : E × P))) =
      (fun x : M ↦ g • x) ∘ fun t ↦ s (c + t • b) := by
    funext t
    simp [torusAngleMap_apply, g]
  have hc0 : c + (0 : ℝ) • b = c := by simp
  have hsc : MDifferentiableAt 𝓘(ℝ, P) I' s (c + (0 : ℝ) • b) := by
    rw [hc0]
    exact (hs.contMDiffAt (hU.mem_nhds hc)).mdifferentiableAt (by simp)
  have hg : HasMFDerivAt I' I' (fun x : M ↦ g • x) (s (c + (0 : ℝ) • b))
      (mfderiv I' I' (fun x : M ↦ g • x) (s c)) := by
    rw [hc0]
    exact ((ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiableAt
      (by simp)).hasMFDerivAt
  rw [← hline, hcurve, (hg.comp (0 : ℝ) hsc.hasMFDerivAt_comp_add_smul).mfderiv]
  -- Unfold the composite applied to `1`; `rw` cannot see through the tangent-space types.
  change mfderiv I' I' (fun x : M ↦ g • x) (s c)
    (mfderiv 𝓘(ℝ, P) I' s (c + (0 : ℝ) • b) ((1 : ℝ) • b)) = _
  rw [one_smul, hc0]

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] in
/-- **The differential of the angle map.** At `(X, c)`, the angle map moves points along the
fundamental vector fields in the angle directions, and acts by `exp X` on the differential of the
section in the action directions: `dΨ_s(Y, b) = Y_M + d(exp X •)(ds b)`. -/
theorem mfderiv_torusAngleMap {s : P → M} {U : Set P} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, P) I' ∞ s U) {c : P} (hc : c ∈ U) (X Y : E) (b : P) :
    mfderiv 𝓘(ℝ, E × P) I' (torusAngleMap I G s) (X, c) (Y, b) =
      fundamentalVectorField (I := I) (G := G) I' (Y : GroupLieAlgebra I G)
          (mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) • s c) +
        mfderiv I' I' (fun x : M ↦ mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) • x)
          (s c) (mfderiv 𝓘(ℝ, P) I' s c b) := by
  -- Split `(Y, b) = (Y, 0) + (0, b)`; the differential is additive.
  refine (congrArg _ (Prod.ext (add_zero Y).symm (zero_add b).symm)).trans
    ((map_add (mfderiv 𝓘(ℝ, E × P) I' (torusAngleMap I G s) (X, c)) (Y, 0)
      (0, b)).trans ?_)
  exact congrArg₂ (· + ·) (mfderiv_torusAngleMap_inl hU hs hc X Y)
    (mfderiv_torusAngleMap_inr hU hs hc X b)

/-! ### The symplectic form in the coordinates of the angle map -/

namespace SmoothTwoForm.HamiltonianTorusData

variable {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {s : StrongDual ℝ E → M} {U : Set (StrongDual ℝ E)}

omit [I.Boundaryless] [T2Space G] in
/-- **The pairing of an orbit direction with a moved vector.** For every `g` and `v ∈ T_x M`,
`σ(ξ_M, d(g •) v) = -dμ_x(v)(ξ)` at `g • x`: the moment map is invariant. -/
theorem eval₂_fundamentalVectorField_mfderiv_smul (h : σ.HamiltonianTorusData μ) (g : G)
    (x : M) (ξ : GroupLieAlgebra I G) (v : TangentSpace I' x) :
    SmoothBundleForm.eval₂ σ (g • x) (fundamentalVectorField I' ξ (g • x))
        (mfderiv I' I' (fun y : M ↦ g • y) x v) =
      -h.toIsMomentMap.differential x v ξ := by
  set f : M → ℝ := fun y ↦ μ y ξ
  have hf : ContMDiff I' 𝓘(ℝ) ∞ f := h.contMDiff ξ
  have hg : MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (n := ∞) g).mdifferentiableAt (by simp)
  have hinv : f ∘ (fun y : M ↦ g • y) = f := funext fun y ↦ by simp [f, h.apply_smul_eq]
  rw [← InfinitesimalAction.fundamental_apply (I := I) (G := G) (I' := I') (M := M) ξ]
  refine ((isHamiltonianVectorField_iff.1 (h.isHamiltonianVectorField ξ)) (g • x) _).trans ?_
  rw [← mvfderiv_comp_apply x (hf.mdifferentiableAt (by simp)) hg, hinv]
  exact congrArg Neg.neg (h.toIsMomentMap.differential_apply x v ξ).symm

omit [I.Boundaryless] [T2Space G] in
/-- **The moment map along a section.** If `μ ∘ s` agrees with a continuous linear map
`π : P → 𝔤*` on an open set `U`, then `dμ(ds_c b)(ξ) = π b ξ` for `c ∈ U`: near `c`, the
differential of `μ ∘ s` is `π`. -/
theorem differential_mfderiv_section (h : σ.HamiltonianTorusData μ) {s : P → M} {U : Set P}
    (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, P) I' ∞ s U) (π : P →L[ℝ] StrongDual ℝ E)
    (hμs : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = π c)
    {c : P} (hc : c ∈ U) (b : P) (ξ : GroupLieAlgebra I G) :
    h.toIsMomentMap.differential (s c) (mfderiv 𝓘(ℝ, P) I' s c b) ξ = π b ξ := by
  set f : M → ℝ := fun x ↦ μ x ξ
  have hf : ContMDiff I' 𝓘(ℝ) ∞ f := h.contMDiff ξ
  have hsc : MDifferentiableAt 𝓘(ℝ, P) I' s c :=
    (hs.contMDiffAt (hU.mem_nhds hc)).mdifferentiableAt (by simp)
  -- `ξ` lives in `𝔤 = T₁G`, read as a vector of the model space `E` to evaluate covectors.
  -- Near `c`, the component `μ_ξ ∘ s` is the linear map `c' ↦ π c' ξ`.
  have hloc : f ∘ s =ᶠ[𝓝 c] fun c' : P ↦ π c' (show E from ξ) :=
    eventually_of_mem (hU.mem_nhds hc) fun c' hc' ↦
      congrArg (fun L : StrongDual ℝ E ↦ L ξ) (hμs c' hc')
  rw [h.toIsMomentMap.differential_apply]
  refine (mvfderiv_comp_apply c (hf.mdifferentiableAt (by simp)) hsc b).symm.trans ?_
  rw [hloc.mvfderiv_eq]
  refine (mvfderiv_eq_fderiv_apply _ c b).trans ?_
  have hev := ((ContinuousLinearMap.apply ℝ ℝ (show E from ξ)).comp π).hasFDerivAt (x := c)
  exact congrArg (fun L : P →L[ℝ] ℝ ↦ L b) hev.fderiv

omit [I.Boundaryless] [T2Space G] in
/-- **The pairing of the orbit and section directions.** If `s : P → M` is smooth on an open set
`U` and the moment map along `s` is a continuous linear map `π : P → 𝔤*` on `U`, then
`σ(ξ_M, d(g •)(ds b)) = -π b ξ` at `g • s c` for `c ∈ U`: the moment map is invariant. For a section
of the moment map, `P = 𝔤*` and `π` is the identity. -/
theorem eval₂_fundamentalVectorField_mfderiv_smul_section (h : σ.HamiltonianTorusData μ)
    {s : P → M} {U : Set P} (hU : IsOpen U) (hs : ContMDiffOn 𝓘(ℝ, P) I' ∞ s U)
    (π : P →L[ℝ] StrongDual ℝ E)
    (hμs : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = π c)
    {c : P} (hc : c ∈ U) (g : G) (ξ : GroupLieAlgebra I G) (b : P) :
    SmoothBundleForm.eval₂ σ (g • s c) (fundamentalVectorField I' ξ (g • s c))
      (mfderiv I' I' (fun x : M ↦ g • x) (s c) (mfderiv 𝓘(ℝ, P) I' s c b)) = -π b ξ := by
  rw [h.eval₂_fundamentalVectorField_mfderiv_smul, neg_inj]
  exact h.differential_mfderiv_section hU hs π hμs hc b ξ

/-- **The symplectic form in angle coordinates.** If `s` is a section of the moment map over an
open set `U`, its angle map `Ψ_s(X, c) = exp X • s c` pulls `σ` back to

`Ψ_s^* σ ((Y, b), (Y', b')) = b Y' - b' Y + (s^* σ)(b, b')`

at every `(X, c)` with `c ∈ U`. -/
theorem eval₂_mfderiv_torusAngleMap (h : σ.HamiltonianTorusData μ) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ s U)
    (hμs : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = c)
    {c : StrongDual ℝ E} (hc : c ∈ U) (X Y Y' : E) (b b' : StrongDual ℝ E) :
    SmoothBundleForm.eval₂ σ (torusAngleMap I G s (X, c))
        (mfderiv 𝓘(ℝ, E × StrongDual ℝ E) I' (torusAngleMap I G s) (X, c) (Y, b))
        (mfderiv 𝓘(ℝ, E × StrongDual ℝ E) I' (torusAngleMap I G s) (X, c) (Y', b')) =
      b Y' - b' Y + SmoothBundleForm.eval₂ σ (s c) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b)
        (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b') := by
  -- Write `x = Ψ_s(X, c) = g • s c` and `A b = d(g •)(ds b)` for `g = exp X`.
  set x := torusAngleMap I G s (X, c)
  let A : StrongDual ℝ E → TangentSpace I' x := fun b ↦
    mfderiv I' I' (fun z : M ↦ mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) • z)
      (s c) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b)
  -- The orbits are isotropic, the cross terms are `-b' Y` and `b Y'`, and `g` preserves `σ`.
  have horb : SmoothBundleForm.eval₂ σ x
      (fundamentalVectorField (I := I) (G := G) I' (Y : GroupLieAlgebra I G) x)
      (fundamentalVectorField (I := I) (G := G) I' (Y' : GroupLieAlgebra I G) x) = 0 :=
    h.eval₂_fundamentalVectorField_fundamentalVectorField _ _ x
  have hcross₁ : SmoothBundleForm.eval₂ σ x
      (fundamentalVectorField (I := I) (G := G) I' (Y : GroupLieAlgebra I G) x) (A b') = -b' Y :=
    h.eval₂_fundamentalVectorField_mfderiv_smul_section hU hs (.id ℝ _) hμs hc _ _ b'
  have hcross₂ : SmoothBundleForm.eval₂ σ x (A b)
      (fundamentalVectorField (I := I) (G := G) I' (Y' : GroupLieAlgebra I G) x) = b Y' := by
    rw [SmoothBundleForm.eval₂_swap, neg_eq_iff_eq_neg]
    exact h.eval₂_fundamentalVectorField_mfderiv_smul_section hU hs (.id ℝ _) hμs hc _ _ b
  have hpres : SmoothBundleForm.eval₂ σ x (A b) (A b') =
      SmoothBundleForm.eval₂ σ (s c) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b)
        (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b') :=
    (SmoothForm.eval₂_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I)
      (mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G))) σ (s c) _ _).symm.trans
        (by rw [h.mpullback_smul])
  have hΨ (Z : E) (a : StrongDual ℝ E) :
      mfderiv 𝓘(ℝ, E × StrongDual ℝ E) I' (torusAngleMap I G s) (X, c) (Z, a) =
        fundamentalVectorField (I := I) (G := G) I' (Z : GroupLieAlgebra I G) x + A a :=
    mfderiv_torusAngleMap hU hs hc X Z a
  rw [hΨ, hΨ, SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_add_right, horb, hcross₁, hcross₂, hpres]
  ring

section Slice

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- **The moment map in angle–slice coordinates.** If `s : 𝔤* × F → M` is a family of sections of
the moment map over `U`, then `μ (Ψ_s(X, (c, y))) = c` for `(c, y) ∈ U`: the moment map is
invariant. -/
theorem toContinuousLinearMap_apply_torusAngleMap (h : σ.HamiltonianTorusData μ)
    {s : StrongDual ℝ E × F → M} {U : Set (StrongDual ℝ E × F)}
    (hμs : ∀ q ∈ U, (LinearMap.toContinuousLinearMap (μ (s q)) : StrongDual ℝ E) = q.1)
    {q : StrongDual ℝ E × F} (hq : q ∈ U) (X : E) :
    (LinearMap.toContinuousLinearMap (μ (torusAngleMap I G s (X, q))) : StrongDual ℝ E) = q.1 := by
  rw [torusAngleMap_apply, h.apply_smul_eq, hμs q hq]

/-- **The pairing of an orbit direction with the angle–slice coordinates.** If `s : 𝔤* × F → M` is
a family of sections of the moment map over an open set `U`, then at `Ψ_s(X, q)` with `q ∈ U` an
orbit direction `Y_M` pairs with `dΨ_s(Z, (b, w))` to `-b Y`: the orbit directions pair only with
the action coordinates. -/
theorem eval₂_fundamentalVectorField_mfderiv_torusAngleMap (h : σ.HamiltonianTorusData μ)
    {s : StrongDual ℝ E × F → M} {U : Set (StrongDual ℝ E × F)} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E × F) I' ∞ s U)
    (hμs : ∀ q ∈ U, (LinearMap.toContinuousLinearMap (μ (s q)) : StrongDual ℝ E) = q.1)
    {q : StrongDual ℝ E × F} (hq : q ∈ U) (X Y : E) (v : E × (StrongDual ℝ E × F)) :
    SmoothBundleForm.eval₂ σ (torusAngleMap I G s (X, q))
        (fundamentalVectorField (I := I) (G := G) I' (Y : GroupLieAlgebra I G)
          (torusAngleMap I G s (X, q)))
        (mfderiv 𝓘(ℝ, E × (StrongDual ℝ E × F)) I' (torusAngleMap I G s) (X, q) v) =
      -v.2.1 Y := by
  -- Split `dΨ_s(Z, w) = Z_M + d(g •)(ds w)`; the orbits are isotropic, and the moment map along `s`
  -- is the projection `(c, y) ↦ c`.
  obtain ⟨Z, w⟩ := v
  set x := torusAngleMap I G s (X, q)
  let A : TangentSpace I' x :=
    mfderiv I' I' (fun z : M ↦ mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) • z)
      (s q) (mfderiv 𝓘(ℝ, StrongDual ℝ E × F) I' s q w)
  have hΨ : mfderiv 𝓘(ℝ, E × (StrongDual ℝ E × F)) I' (torusAngleMap I G s) (X, q) (Z, w) =
      fundamentalVectorField (I := I) (G := G) I' (Z : GroupLieAlgebra I G) x + A :=
    mfderiv_torusAngleMap hU hs hq X Z w
  have horb : SmoothBundleForm.eval₂ σ x
      (fundamentalVectorField (I := I) (G := G) I' (Y : GroupLieAlgebra I G) x)
      (fundamentalVectorField (I := I) (G := G) I' (Z : GroupLieAlgebra I G) x) = 0 :=
    h.eval₂_fundamentalVectorField_fundamentalVectorField _ _ x
  rw [hΨ, SmoothBundleForm.eval₂_add_right, horb, zero_add]
  exact h.eval₂_fundamentalVectorField_mfderiv_smul_section hU hs
    (.fst ℝ (StrongDual ℝ E) F) hμs hq _ _ w

end Slice

/-! ### Isotropic sections -/

/-- **Moving a section by the group.** Let `s` be a section of the moment map over an open set `U`
and let `k : 𝔤* → 𝔤` be differentiable at `c ∈ U`. The moved section `c ↦ exp (k c) • s c`, which
is `c ↦ Ψ_s(k c, c)`, pulls `σ` back at `c` to `s^* σ` plus `(b, b') ↦ b (dk b') - b' (dk b)`. -/
theorem eval₂_mfderiv_torusAngleMap_section (h : σ.HamiltonianTorusData μ) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ s U)
    (hμs : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = c)
    {k : StrongDual ℝ E → E} {c : StrongDual ℝ E} (hc : c ∈ U) (hk : DifferentiableAt ℝ k c)
    (b b' : StrongDual ℝ E) :
    SmoothBundleForm.eval₂ σ (torusAngleMap I G s (k c, c))
        (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' (fun c ↦ torusAngleMap I G s (k c, c)) c b)
        (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' (fun c ↦ torusAngleMap I G s (k c, c)) c b') =
      b (fderiv ℝ k c b') - b' (fderiv ℝ k c b) +
        SmoothBundleForm.eval₂ σ (s c) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b)
          (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b') := by
  -- The moved section is `Ψ_s ∘ φ` for `φ c = (k c, c)`, so its differential sends `a` to
  -- `dΨ_s(dk a, a)`.
  have hφ : HasFDerivAt (fun c ↦ ((k c, c) : E × StrongDual ℝ E))
      ((fderiv ℝ k c).prod (ContinuousLinearMap.id ℝ (StrongDual ℝ E))) c :=
    hk.hasFDerivAt.prodMk (hasFDerivAt_id c)
  have hcomp (a : StrongDual ℝ E) :
      mfderiv 𝓘(ℝ, StrongDual ℝ E) I' (fun c ↦ torusAngleMap I G s (k c, c)) c a =
        mfderiv 𝓘(ℝ, E × StrongDual ℝ E) I' (torusAngleMap I G s) (k c, c) (fderiv ℝ k c a, a) :=
    congrArg (fun L ↦ L a) ((mdifferentiableAt_torusAngleMap (I := I) (G := G) hU hs hc
      (k c)).hasMFDerivAt.comp c (f := fun c ↦ ((k c, c) : E × StrongDual ℝ E))
        (hasMFDerivAt_iff_hasFDerivAt.2 hφ)).mfderiv
  rw [hcomp, hcomp, eval₂_mfderiv_torusAngleMap h hU hs hμs hc]


/-- **Making a section isotropic.** Let `s` be a smooth section of the moment map over an open set
`U ⊆ 𝔤*`, star-convex with respect to `c₀`, and let `σ` be closed. Then there is a smooth map
`k : 𝔤* → 𝔤` on `U`, vanishing at `c₀`, such that the moved section `c ↦ exp (k c) • s c`, which is
`c ↦ Ψ_s(k c, c)`, is isotropic on `U`. -/
theorem exists_contDiffOn_eval₂_mfderiv_torusAngleMap_section_eq_zero (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsClosed) {c₀ : StrongDual ℝ E} (hU : IsOpen U) (hUc : StarConvex ℝ c₀ U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ s U)
    (hμs : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = c) :
    ∃ k : StrongDual ℝ E → E, ContDiffOn ℝ ∞ k U ∧ k c₀ = 0 ∧
      ∀ c ∈ U, ∀ b b' : StrongDual ℝ E,
        SmoothBundleForm.eval₂ σ (torusAngleMap I G s (k c, c))
          (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' (fun c ↦ torusAngleMap I G s (k c, c)) c b)
          (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' (fun c ↦ torusAngleMap I G s (k c, c)) c b') = 0 := by
  classical
  -- The flat two-form `ρ = s^* σ` on `U` is smooth and closed, so the Poincaré lemma gives a
  -- primitive `β`, a one-form on `U ⊆ 𝔤*` vanishing at `c₀`.
  set ρ : StrongDual ℝ E → StrongDual ℝ E [⋀^Fin 2]→L[ℝ] ℝ :=
    mpullbackWithin 𝓘(ℝ, StrongDual ℝ E) I' s U σ.val with hρ
  have hρs : ContDiffOn ℝ ∞ ρ U := by
    have h := ContMDiffOn.mpullbackWithin_form (σ.contMDiff.contMDiffOn (s := univ)) hs
      (by simp) (mapsTo_univ _ _) hU.uniqueMDiffOn
    exact fun c hc ↦ RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (h c hc)
  have hdρ : ∀ c ∈ U, extDeriv ρ c = 0 := by
    intro c hcU
    have h := extDerivWithin_mpullbackWithin (φ := σ.val) ((hs c hcU).of_le (by simp))
      hU.uniqueDiffOn (subset_closure (hU.interior_eq.symm ▸ hcU)) hcU (σ.mdifferentiable _)
    rw [(SmoothForm.isClosed_def σ).1 hσ, map_zero] at h
    rwa [← extDerivWithin_of_isOpen hU hcU]
  obtain ⟨β, hβs, hβ0, hβ⟩ := hUc.exists_contDiffOn_forall_extDeriv_eq hU (r := ⊤) le_top hρs hdρ
  -- Read `β` as a map `k = β♯ : 𝔤* → 𝔤 = 𝔤**`: a one-form on `𝔤*` is a functional on `𝔤*`.
  let P : (StrongDual ℝ E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E :=
    (inclusionInDoubleDualEquiv ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := StrongDual ℝ E) (F := ℝ)
        (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  set k : StrongDual ℝ E → E := fun c ↦ P (β c) with hk_def
  have hk (c : StrongDual ℝ E) (y : StrongDual ℝ E) : y (k c) = β c (fun _ ↦ y) := by
    simp only [hk_def, P, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, apply_inclusionInDoubleDualEquiv_symm]
    exact ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply ..
  have hks : ContDiffOn ℝ ∞ k U :=
    (P.contDiff.comp_contDiffOn hβs : ContDiffOn ℝ ∞ (P ∘ β) U)
  refine ⟨k, hks, by simp [hk_def, hβ0], fun c hcU b b' ↦ ?_⟩
  have hcn := hU.mem_nhds hcU
  have hkd : DifferentiableAt ℝ k c := (hks.differentiableOn (by simp)).differentiableAt hcn
  have hβd : DifferentiableAt ℝ β c := (hβs.differentiableOn (by simp)).differentiableAt hcn
  rw [h.eval₂_mfderiv_torusAngleMap_section hU hs hμs hcU hkd]
  -- `s^* σ (b, b') = ρ_c (b, b') = dβ_c (b, b')`.
  have h1 : SmoothBundleForm.eval₂ σ (s c) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b') = extDeriv β c ![b, b'] := by
    rw [hβ c hcU, SmoothBundleForm.eval₂_apply, hρ]
    refine Eq.trans ?_ (mpullbackWithin_apply s U σ.val c ![b, b']).symm
    congr 1
    funext i
    fin_cases i <;> simp [mfderivWithin_of_isOpen hU hcU]
  -- `y ∘ dk = d(β(y))` for every covector `y`.
  have h2 (y a : StrongDual ℝ E) :
      y (fderiv ℝ k c a) = fderiv ℝ (fun c' ↦ β c' (fun _ ↦ y)) c a := by
    have hyk : (fun c' ↦ y (k c')) = fun c' ↦ β c' (fun _ ↦ y) := funext fun c' ↦ hk c' y
    have hd := (y.hasFDerivAt.comp c hkd.hasFDerivAt).fderiv
    rw [show y ∘ k = fun c' ↦ y (k c') from rfl, hyk] at hd
    exact (congrArg (fun L : StrongDual ℝ E →L[ℝ] ℝ ↦ L a) hd).symm.trans (by simp)
  rw [h1, extDeriv_apply_pair_of_differentiableAt hβd, h2, h2]
  ring

/-- **Isotropic sections through free points.** Let `σ` be symplectic, and let the action be free
near `x`. Then over a neighbourhood `U` of `μ x` there is a smooth isotropic section `s` of the
moment map through `x`, through points with trivial stabilizer. -/
theorem exists_contMDiffOn_section_eval₂_mfderiv_eq_zero [I'.Boundaryless] [T2Space M]
    (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic) {x : M}
    (hx : ∀ᶠ y in 𝓝 x, MulAction.stabilizer G y = ⊥) :
    ∃ U : Set (StrongDual ℝ E), IsOpen U ∧
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ U ∧
      ∃ s : StrongDual ℝ E → M, s (LinearMap.toContinuousLinearMap (μ x)) = x ∧
        ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ s U ∧
        (∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = c) ∧
        (∀ c ∈ U, MulAction.stabilizer G (s c) = ⊥) ∧
        ∀ c ∈ U, ∀ b b' : StrongDual ℝ E, SmoothBundleForm.eval₂ σ (s c)
          (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b') = 0 := by
  -- A free point is a regular point of the moment map, so `μ` has a smooth section `s₀` through it.
  have hiso : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
    have : Subsingleton (MulAction.stabilizer G x) := by
      rw [hx.self_of_nhds]
      infer_instance
    exact (Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot (I := I) (I' := I')).1
      inferInstance
  have hsurj := (h.toIsMomentMap.surjective_mfderiv_toContinuousLinearMap_iff
    (hσ.isNondegenerate.nondegenerate_bilinFormAt x)).2 hiso
  obtain ⟨U₁, hU₁, hxU₁, s₀, hs₀x, hs₀, hμs₀⟩ :=
    (h.toIsMomentMap.contMDiff_toContinuousLinearMap.contMDiffOn
      |>.isSubmersionAtOfComplement_of_surjective_mfderiv isOpen_univ (mem_univ x) (by simp)
        hsurj).exists_contMDiffOn_section
  -- Shrink to a ball over which `s₀` takes free values.
  obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1 hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hs₀.continuousOn.isOpen_inter_preimage hU₁ hto)
    _ ⟨hxU₁, by rwa [mem_preimage, hs₀x]⟩
  have hs₀U : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ s₀ (Metric.ball _ ε) :=
    hs₀.mono fun c hc ↦ (hball hc).1
  -- Move `s₀` by the group to make it isotropic, keeping its value at the centre.
  obtain ⟨k, hk, hk0, hL⟩ :=
    h.exists_contDiffOn_eval₂_mfderiv_torusAngleMap_section_eq_zero hσ.isClosed
      Metric.isOpen_ball ((convex_ball _ ε).starConvex (Metric.mem_ball_self hε)) hs₀U
      fun c hc ↦ hμs₀ c (hball hc).1
  refine ⟨Metric.ball _ ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
    fun c ↦ torusAngleMap I G s₀ (k c, c), ?_, ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, hL⟩
  · simp only [hk0, torusAngleMap_zero, hs₀x]
  · exact (contMDiffOn_torusAngleMap hs₀U).comp
      (contMDiffOn_iff_contDiffOn.2 (hk.prodMk contDiffOn_id)) fun c hc ↦ ⟨mem_univ _, hc⟩
  · beta_reduce
    rw [torusAngleMap_apply, h.apply_smul_eq]
    exact hμs₀ c (hball hc).1
  · beta_reduce
    rw [torusAngleMap_apply, MulAction.stabilizer_smul_eq_stabilizer_map_conj,
      ht _ (hball hc).2, Subgroup.map_bot]

/-- **The values of the angle map.** For a section `s` of the moment map over `U` through points
with trivial stabilizer, two points `(X, c)` and `(X', c')` over `U` have the same image under the
angle map exactly when `c = c'` and `exp X = exp X'`. -/
theorem torusAngleMap_eq_torusAngleMap_iff (h : σ.HamiltonianTorusData μ)
    (hμs : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = c)
    (hfree : ∀ c ∈ U, MulAction.stabilizer G (s c) = ⊥) {X X' : E} {c c' : StrongDual ℝ E}
    (hc : c ∈ U) (hc' : c' ∈ U) :
    torusAngleMap I G s (X, c) = torusAngleMap I G s (X', c') ↔
      c = c' ∧ mulInvariantExp (I := I) (G := G) (X : GroupLieAlgebra I G) =
        mulInvariantExp (I := I) (G := G) (X' : GroupLieAlgebra I G) := by
  refine ⟨fun hXX' ↦ ?_, fun ⟨hcc', hXX'⟩ ↦ by
    rw [torusAngleMap_apply, torusAngleMap_apply, hcc', hXX']⟩
  -- The moment map is invariant, so it recovers `c` from `exp X • s c`.
  have hcc' : c = c' := by
    rw [← hμs c hc, ← hμs c' hc', ← h.apply_smul_eq (mulInvariantExp (I := I) (G := G)
      (X : GroupLieAlgebra I G)), ← h.apply_smul_eq (mulInvariantExp (I := I) (G := G)
      (X' : GroupLieAlgebra I G)) (s c')]
    exact congrArg (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) hXX'
  subst hcc'
  -- Then `exp X'⁻¹ * exp X` fixes the free point `s c`.
  refine ⟨rfl, inv_mul_eq_one.1 (Subgroup.mem_bot.1 (hfree c hc ▸ ?_))⟩
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, ← torusAngleMap_apply,
    ← torusAngleMap_apply]
  exact hXX'.symm

/-- **The differential of the angle map is injective** at every point over which the section is
isotropic, since it pulls `σ` back to the nondegenerate canonical form
`ω₀((Y, b), (Y', b')) = b Y' - b' Y` of `𝔤 × 𝔤*`. -/
theorem injective_mfderiv_torusAngleMap (h : σ.HamiltonianTorusData μ) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ s U)
    (hμs : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = c)
    {c : StrongDual ℝ E} (hc : c ∈ U)
    (hL : ∀ b b' : StrongDual ℝ E, SmoothBundleForm.eval₂ σ (s c)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b') = 0)
    (X : E) :
    Injective (mfderiv 𝓘(ℝ, E × StrongDual ℝ E) I' (torusAngleMap I G s) (X, c)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  -- A vector `(Y, b)` in the kernel pairs to zero with every vector under `ω₀`, so `Y = 0` and
  -- `b = 0`.
  obtain ⟨Y, b⟩ := v
  have hω (Y' : E) (b' : StrongDual ℝ E) : b Y' - b' Y = 0 := by
    have := h.eval₂_mfderiv_torusAngleMap hU hs hμs hc X Y Y' b b'
    rwa [hv, SmoothBundleForm.eval₂_zero_left, hL, add_zero, eq_comm] at this
  refine Prod.ext (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun b' ↦ ?_)
    (ContinuousLinearMap.ext fun Y' ↦ ?_)
  · simpa using hω 0 b'
  · -- The zero tangent vector is `(0, 0)` by definition.
    exact (by simpa using hω Y' 0 : b Y' = 0).trans rfl

/-- **Angle coordinates.** Let `dim M = 2 dim G`, and let `s` be a section of the moment map over
an open set `U` which is isotropic at `c ∈ U`. Then its angle map `(X, c) ↦ exp X • s c` is a
local diffeomorphism at `(X, c)` for every `X`, since it pulls `σ` back to the nondegenerate
canonical form of `𝔤 × 𝔤*`. -/
theorem isLocalDiffeomorphAt_torusAngleMap (h : σ.HamiltonianTorusData μ)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, StrongDual ℝ E) I' ∞ s U)
    (hμs : ∀ c ∈ U, (LinearMap.toContinuousLinearMap (μ (s c)) : StrongDual ℝ E) = c)
    {c : StrongDual ℝ E} (hc : c ∈ U)
    (hL : ∀ b b' : StrongDual ℝ E, SmoothBundleForm.eval₂ σ (s c)
      (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b) (mfderiv 𝓘(ℝ, StrongDual ℝ E) I' s c b') = 0)
    (X : E) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E × StrongDual ℝ E) I' ∞ (torusAngleMap I G s) (X, c) := by
  refine isLocalDiffeomorphAt_of_injective_mfderiv (contMDiffOn_torusAngleMap hs)
    (isOpen_univ.prod hU) ⟨mem_univ _, hc⟩ BoundarylessManifold.isInteriorPoint (by simp)
    (h.injective_mfderiv_torusAngleMap hU hs hμs hc hL X) ?_
  rw [Module.finrank_prod, hdim, two_mul,
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).finrank_eq.symm,
    Subspace.dual_finrank_eq]

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
