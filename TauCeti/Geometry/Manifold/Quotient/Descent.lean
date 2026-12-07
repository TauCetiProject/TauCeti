/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Descending maps to quotient manifolds

Let a group `G` act freely and properly discontinuously by `C^n` maps on a `C^n` manifold `M`. The
orbit space `MulAction.orbitRel.Quotient G M` is then a `C^n` manifold whose orbit projection is a
surjective `C^n` local diffeomorphism (`TauCeti.isLocalDiffeomorph_quotientMk`). A map `f : M → N`
that is invariant under `G` descends to the orbit space
(`TauCeti.MulAction.orbitRelQuotientLift`). This file shows that the descended map is `C^m` for
`m ≤ n` exactly when `f` is (continuity is `TauCeti.continuous_orbitRelQuotientLift_iff`), and that
an equivariant `C^m` map between two such manifolds induces a `C^m` map of their orbit spaces
(`MulActionHom.orbitRelQuotientMap`). The same holds for submersions: an equivariant `C^n`
submersion with complement `F` induces a `C^n` submersion with complement `F` of orbit spaces,
because both orbit projections are local diffeomorphisms.

The same descent is packaged for bundled `C^n` maps: the orbit projection is the bundled `C^n` map
`TauCeti.smoothQuotientMk`, and an invariant bundled `C^n` map descends to the bundled `C^n` map
`ContMDiffMap.orbitRelQuotientLift`, the unique map whose pullback along the orbit projection it
is (`ContMDiffMap.eq_orbitRelQuotientLift_iff`).

Over `𝕜 = ℂ` with `n = m = ∞` this is holomorphic descent: an invariant holomorphic map on a
complex manifold descends to a holomorphic map on the quotient by a free properly discontinuous
group of biholomorphisms. Conversely, a map on the quotient is the descent of its pullback along
the orbit projection (`TauCeti.MulAction.eq_orbitRelQuotientLift_iff`), so it is holomorphic
exactly when that pullback is. The hypotheses ask for an action by holomorphic maps; an action
that is only smooth after restricting scalars to `ℝ` gives the real statement instead.

## Main results

* `TauCeti.contMDiffAt_orbitRelQuotientLift_iff` and `TauCeti.contMDiff_orbitRelQuotientLift_iff`:
  the descent of an invariant map is `C^m`, at the orbit of a point or globally, exactly when the
  map is.
* `TauCeti.contMDiff_orbitRelQuotientMap`: the map of orbit spaces induced by an equivariant
  `C^m` map is `C^m`; `TauCeti.contMDiff_addOrbitRelQuotientMap` is the additive version.
* `TauCeti.isSubmersionOfComplement_orbitRelQuotientMap`: the map of orbit spaces induced by an
  equivariant `C^n` submersion with complement `F` is a `C^n` submersion with complement `F`;
  `TauCeti.isSubmersion_orbitRelQuotientMap` is the version without a fixed complement.
* `TauCeti.smoothQuotientMk`: the orbit projection, as a `C^n` map; `TauCeti.smoothAddQuotientMk`
  is the additive version.
* `ContMDiffMap.orbitRelQuotientLift`: a `G`-invariant `C^n` map into any manifold, as a `C^n`
  map on the orbit space; `ContMDiffMap.addOrbitRelQuotientLift` is the additive version.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotients by discrete group actions).
* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §§4–5 (holomorphic maps through coverings).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {G M N : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [TopologicalSpace N]
  {f : M → N} {hf : ∀ (g : G) (x : M), f (g • x) = f x}
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} [ChartedSpace H' N] {m n : ℕ∞ω}
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M] [T2Space M]
  [LocallyCompactSpace M] [IsManifold I n M] [ContMDiffConstSMul I n G M]

/-- For a free properly discontinuous action by `C^n` maps on a `C^n` manifold and `m ≤ n`, the
descent of a `G`-invariant map is `C^m` at the orbit of `x` exactly when the map is `C^m` at
`x`. -/
@[to_additive contMDiffAt_addOrbitRelQuotientLift_iff /-- For a free properly discontinuous
additive action by `C^n` maps and `m ≤ n`, the descent is `C^m` at the orbit of `x` exactly
when the original map is `C^m` at `x`. -/]
theorem contMDiffAt_orbitRelQuotientLift_iff (hm : m ≤ n) {x : M} :
    ContMDiffAt I I' m (MulAction.orbitRelQuotientLift f hf)
        (Quotient.mk (MulAction.orbitRel G M) x) ↔ ContMDiffAt I I' m f x := by
  rw [← (isLocalDiffeomorph_quotientMk (I := I) (n := n) (G := G) x).contMDiffAt_comp_iff hm,
    MulAction.orbitRelQuotientLift_comp_mk]

/-- For a free properly discontinuous action by `C^n` maps on a `C^n` manifold and `m ≤ n`, the
descent of a `G`-invariant map is `C^m` exactly when the map is. For holomorphic actions on complex
manifolds, this is the holomorphic descent of invariant holomorphic maps. -/
@[to_additive contMDiff_addOrbitRelQuotientLift_iff /-- For a free properly discontinuous
additive action by `C^n` maps and `m ≤ n`, the descent is `C^m` exactly when the original map
is `C^m`. -/]
theorem contMDiff_orbitRelQuotientLift_iff (hm : m ≤ n) :
    ContMDiff I I' m (MulAction.orbitRelQuotientLift f hf) ↔ ContMDiff I I' m f := by
  rw [← (isLocalDiffeomorph_quotientMk (I := I) (n := n) (G := G)).contMDiff_comp_iff
    Quotient.mk_surjective hm, MulAction.orbitRelQuotientLift_comp_mk]

variable {K N' : Type*} [Group K] [MulAction K N'] [TopologicalSpace N'] [ChartedSpace H' N']
  [ProperlyDiscontinuousSMul K N'] [ContinuousConstSMul K N'] [IsCancelSMul K N'] [T2Space N']
  [LocallyCompactSpace N'] [IsManifold I' n N'] [ContMDiffConstSMul I' n K N'] {σ : G → K}

/-- For free properly discontinuous actions by `C^n` maps on `C^n` manifolds and `m ≤ n`, a
`C^m` map carrying one action to the other along `σ` induces a `C^m` map of orbit spaces. -/
@[to_additive contMDiff_addOrbitRelQuotientMap /-- For free properly discontinuous additive
actions by `C^n` maps on `C^n` manifolds and `m ≤ n`, a `C^m` map carrying one action to the other
along `σ` induces a `C^m` map of orbit spaces. -/]
theorem contMDiff_orbitRelQuotientMap (hm : m ≤ n) {φ : M →ₑ[σ] N'}
    (hφ : ContMDiff I I' m φ) : ContMDiff I I' m (MulActionHom.orbitRelQuotientMap φ) := by
  rw [← (isLocalDiffeomorph_quotientMk (I := I) (n := n) (G := G)).contMDiff_comp_iff
    Quotient.mk_surjective hm, MulActionHom.orbitRelQuotientMap_comp_mk]
  exact ((isLocalDiffeomorph_quotientMk (I := I') (n := n) (G := K)).contMDiff.of_le hm).comp hφ

/-- For free properly discontinuous actions by `C^n` maps on `C^n` manifolds, a `C^n` submersion
with complement `F` carrying one action to the other along `σ` induces a `C^n` submersion with
complement `F` of orbit spaces. For holomorphic actions on complex manifolds, an equivariant
holomorphic submersion descends to a holomorphic submersion of the quotients. -/
theorem isSubmersionOfComplement_orbitRelQuotientMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {φ : M →ₑ[σ] N'} (hφ : Manifold.IsSubmersionOfComplement F I I' n φ) :
    Manifold.IsSubmersionOfComplement F I I' n (MulActionHom.orbitRelQuotientMap φ) := by
  refine Manifold.isSubmersionOfComplement_iff.2 fun x ↦ ?_
  induction x using Quotient.inductionOn with
  | h x =>
    -- Through the orbit projections, the induced map is the orbit projection of `N'` after `φ`.
    refine ((isLocalDiffeomorph_quotientMk (I := I) (n := n) (G := G)
      x).isSubmersionAtOfComplement_comp_iff).1 ?_
    rw [MulActionHom.orbitRelQuotientMap_comp_mk]
    exact (isLocalDiffeomorph_quotientMk (I := I') (n := n) (G := K)
      (φ x)).comp_isSubmersionAtOfComplement (hφ.isSubmersionAt x)

/-- For free properly discontinuous actions by `C^n` maps on `C^n` manifolds, a `C^n` submersion
carrying one action to the other along `σ` induces a `C^n` submersion of orbit spaces. -/
theorem isSubmersion_orbitRelQuotientMap {φ : M →ₑ[σ] N'} (hφ : Manifold.IsSubmersion I I' n φ) :
    Manifold.IsSubmersion I I' n (MulActionHom.orbitRelQuotientMap φ) :=
  (isSubmersionOfComplement_orbitRelQuotientMap hφ.isSubmersionOfComplement_complement).isSubmersion

end TauCeti

/-! ### Descent of `C^n` maps -/

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I n G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [T2Space M] [LocallyCompactSpace M] [IsManifold I n M]

variable (I M n G) in
/-- The orbit projection `M → M ⧸ G` of a free, properly discontinuous action by `C^n` maps, as a
`C^n` map. -/
@[to_additive smoothAddQuotientMk /-- The orbit projection of a free, properly discontinuous
additive action by `C^n` maps, as a `C^n` map. -/]
def smoothQuotientMk : C^n⟮I, M; I, MulAction.orbitRel.Quotient G M⟯ :=
  ⟨Quotient.mk _, isLocalDiffeomorph_quotientMk.contMDiff⟩

/-- The underlying function of `TauCeti.smoothQuotientMk` is the orbit projection. -/
@[to_additive coe_smoothAddQuotientMk /-- The underlying function of
`TauCeti.smoothAddQuotientMk` is the orbit projection. -/]
theorem coe_smoothQuotientMk :
    ⇑(smoothQuotientMk I M n G) = Quotient.mk (MulAction.orbitRel G M) :=
  (rfl)

@[to_additive (attr := simp) smoothAddQuotientMk_apply]
theorem smoothQuotientMk_apply (x : M) :
    smoothQuotientMk I M n G x = Quotient.mk (MulAction.orbitRel G M) x :=
  (rfl)

end TauCeti

namespace ContMDiffMap

open TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I n G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [T2Space M] [LocallyCompactSpace M] [IsManifold I n M]

/-- A `C^n` map constant on the orbits of a free, properly discontinuous action by `C^n` maps
descends to a `C^n` map on the orbit space. -/
@[to_additive addOrbitRelQuotientLift /-- A `C^n` map constant on the orbits of a free, properly
discontinuous additive action by `C^n` maps descends to a `C^n` map on the orbit space. -/]
def orbitRelQuotientLift (f : C^n⟮I, M; I', N⟯) (hf : ∀ (g : G) (x : M), f (g • x) = f x) :
    C^n⟮I, MulAction.orbitRel.Quotient G M; I', N⟯ :=
  ⟨MulAction.orbitRelQuotientLift f hf, (contMDiff_orbitRelQuotientLift_iff le_rfl).2 f.contMDiff⟩

/-- The underlying function of `ContMDiffMap.orbitRelQuotientLift` is the descent
`TauCeti.MulAction.orbitRelQuotientLift` of the underlying function. -/
@[to_additive coe_addOrbitRelQuotientLift /-- The underlying function of
`ContMDiffMap.addOrbitRelQuotientLift` is the descent `TauCeti.AddAction.orbitRelQuotientLift` of
the underlying function. -/]
theorem coe_orbitRelQuotientLift (f : C^n⟮I, M; I', N⟯)
    (hf : ∀ (g : G) (x : M), f (g • x) = f x) :
    ⇑(f.orbitRelQuotientLift hf) = MulAction.orbitRelQuotientLift f hf :=
  (rfl)

@[to_additive (attr := simp) addOrbitRelQuotientLift_apply_mk]
theorem orbitRelQuotientLift_apply_mk (f : C^n⟮I, M; I', N⟯)
    (hf : ∀ (g : G) (x : M), f (g • x) = f x) (x : M) :
    f.orbitRelQuotientLift hf (Quotient.mk (MulAction.orbitRel G M) x) = f x :=
  MulAction.orbitRelQuotientLift_mk x

@[to_additive (attr := simp) addOrbitRelQuotientLift_comp_smoothAddQuotientMk]
theorem orbitRelQuotientLift_comp_smoothQuotientMk (f : C^n⟮I, M; I', N⟯)
    (hf : ∀ (g : G) (x : M), f (g • x) = f x) :
    (f.orbitRelQuotientLift hf).comp (smoothQuotientMk I M n G) = f :=
  ContMDiffMap.ext fun x ↦ by simp

/-- The descent of `f` is the unique map on the orbit space whose pullback is `f`. -/
@[to_additive eq_addOrbitRelQuotientLift_iff /-- The descent of `f` is the unique map on the
orbit space whose pullback is `f`. -/]
theorem eq_orbitRelQuotientLift_iff (f : C^n⟮I, M; I', N⟯)
    (hf : ∀ (g : G) (x : M), f (g • x) = f x)
    {u : C^n⟮I, MulAction.orbitRel.Quotient G M; I', N⟯} :
    u = f.orbitRelQuotientLift hf ↔ u.comp (smoothQuotientMk I M n G) = f := by
  refine ⟨fun h ↦ h ▸ orbitRelQuotientLift_comp_smoothQuotientMk f hf, fun h ↦ DFunLike.ext' ?_⟩
  rw [coe_orbitRelQuotientLift, MulAction.eq_orbitRelQuotientLift_iff]
  exact funext fun x ↦ by simpa using DFunLike.congr_fun h x

end ContMDiffMap
