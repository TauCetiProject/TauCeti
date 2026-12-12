/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Quotient.Covering
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteRank.Picard
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.AutomorphyFactor.Basic
public import TauCeti.Topology.Covering.AssociatedBundle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Vector bundles attached to automorphy factors on quotient coverings

Let `p : E → X` be a quotient covering map for a group `G` (`IsQuotientCoveringMap p G`). Given a
continuous automorphy factor `J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ`
satisfying `J (g * h) y = J g (h • y) * J h y`, the transition from the local section `sᵢ`
through `surjInv p i` to the local section `sⱼ` through `surjInv p j` over `x` is
`J (deckChange eᵢ eⱼ x) (sᵢ x)`. This satisfies the cocycle identity because
`sⱼ x = deckChange eᵢ eⱼ x • sᵢ x`, yielding a finite-rank vector bundle core
`IsQuotientCoveringMap.automorphyFiniteRankCore`.

When `p` is a `C^n` local diffeomorphism and each `J g` is `C^n` on `E`, the local sections `sᵢ`
are `C^n`, so the transitions are `C^n` and define an object
`IsQuotientCoveringMap.automorphyContMDiffCore` of `ContMDiffFiniteRankBundleCore IB n X`.
Over complex manifolds at regularity `ω` (or `∞`), this constructs holomorphic vector bundles from
holomorphic automorphy factors.

The bundle recovers the quotient of `E × (Fin r → 𝕜)` by `(y, v) ∼ (g • y, J g y v)` via the
open quotient map `IsQuotientCoveringMap.automorphyMk`. Sections correspond bijectively to
equivariant functions `f (g • y) = J g y (f y)`, and `C^m` regularity (`m ≤ n`) can be tested
upstairs (`IsQuotientCoveringMap.contMDiff_section_automorphyFiniteRankCore_iff`). Bundle
morphisms correspond to equivariant operator families `H (g • y) ∘ J g y = K g y ∘ H y`, and
isomorphisms correspond to frame changes `K = J.changeFrame u` by `C^n` invertible families `u`.

## Main definitions

* `IsQuotientCoveringMap.automorphyFiniteRankCore`: topological finite-rank bundle core `V_J`.
* `IsQuotientCoveringMap.automorphyContMDiffCore`: `C^n` finite-rank bundle core.
* `IsQuotientCoveringMap.automorphyMk`: quotient projection `E × (Fin r → 𝕜) → V_J`.
* `IsQuotientCoveringMap.automorphySectionEquiv`: sections as equivariant maps on `E`.
* `IsQuotientCoveringMap.automorphyHomEquiv`, `automorphyContMDiffHomEquiv`: bundle morphisms.
* `IsQuotientCoveringMap.automorphyChangeFrameIso`: isomorphism induced by a frame change.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, Section 2.2.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. Éc. Norm. Sup. **36**
  (2003), §1.2.
-/

public section

open Bundle CategoryTheory Set Topology VectorBundleCore
open TauCeti (ContMDiffFiniteRankBundleCore FiniteRankBundleCore)
open TauCeti.AutomorphicBundles (AutomorphyFactor)
open scoped Manifold ContDiff

section PrivateHelpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {E X : Type*} [TopologicalSpace E] [ChartedSpace HE E] [TopologicalSpace X] [ChartedSpace HB X]
  {n : ℕ∞ω}

private theorem isLocalDiffeomorphAt_localInverseAt {p : E → X}
    (hp : IsLocalHomeomorph p) (hp_diff : IsLocalDiffeomorph IE IB n p) (e : E) {x : X}
    (hx : x ∈ (hp.localInverseAt e).source) :
    IsLocalDiffeomorphAt IB IE n (hp.localInverseAt e) x := by
  set L := hp.localInverseAt e
  have hloc := hp_diff (L x)
  have hpx : p (L x) = x := hp.apply_localInverseAt_of_mem hx
  have heq : L =ᶠ[𝓝 x] hloc.localInverse := by
    have h1 : hloc.localInverse ∘ (p ∘ L) =ᶠ[𝓝 x] L :=
      (hloc.localInverse_eventuallyEq_left.comp_tendsto (L.continuousAt hx)).mono fun _ h ↦ h
    have h2 : p ∘ L =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem (L.open_source.mem_nhds hx) fun x' hx' ↦
        hp.apply_localInverseAt_of_mem hx'
    exact h1.symm.trans (h2.fun_comp hloc.localInverse)
  exact (by simpa only [hpx] using
    hloc.localInverse_isLocalDiffeomorphAt : IsLocalDiffeomorphAt IB IE n _ x).congr_of_eventuallyEq
    heq

private theorem contMDiffOn_localInverseAt {p : E → X}
    (hp : IsLocalHomeomorph p) (hp_diff : IsLocalDiffeomorph IE IB n p) (e : E) :
    ContMDiffOn IB IE n (hp.localInverseAt e) (hp.localInverseAt e).source :=
  fun _ hx ↦ (isLocalDiffeomorphAt_localInverseAt hp hp_diff e hx).contMDiffAt.contMDiffWithinAt

private theorem contMDiff_units_inv [CompleteSpace 𝕜] {r : ℕ}
    (u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hu : ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (u y).val) :
    ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (u y)⁻¹.val :=
  Units.contMDiff_val.comp (hu.of_comp_isOpenEmbedding Units.isOpenEmbedding_val).inv

end PrivateHelpers

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G) {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Core

variable {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
  (hJ : ∀ g, Continuous fun y ↦ (J g y).val)

/-- The point-indexed finite-rank vector-bundle core over `X` attached to a continuous automorphy
factor `J` on `E`. The chart at `x : X` uses the local section of `p` through `surjInv p x`, and
the transition from chart `i` to chart `j` at `x` evaluates `J` on the deck transformation
between the local sections at the point of the `i`-section over `x`. -/
-- Exposed and implicit-reducible so `.rank` reduces to `r` in dependent fibre statements.
@[expose, implicit_reducible]
noncomputable def automorphyFiniteRankCore : FiniteRankBundleCore 𝕜 X where
  rank := r
  core :=
    { baseSet x := (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).source
      isOpen_baseSet x :=
        (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).open_source
      indexAt := id
      mem_baseSet_at x := by
        simpa only [id_eq, Function.surjInv_eq hp.surjective x] using
          hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
            (x := Function.surjInv hp.surjective x)
      coordChange i j x :=
        (J (hp.deckChange (Function.surjInv hp.surjective i) (Function.surjInv hp.surjective j) x)
          (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x)).val
      coordChange_self i x hx v := by
        rw [hp.deckChange_self hx, J.map_one, Units.val_one, one_apply_eq_self]
      continuousOn_coordChange i j x hx := by
        have hs := (hp.isLocalHomeomorph.localInverseAt
          (Function.surjInv hp.surjective i)).continuousAt hx.1
        have hconst := (hJ (hp.deckChange (Function.surjInv hp.surjective i)
          (Function.surjInv hp.surjective j) x)).continuousAt.comp hs
        exact (hconst.congr (by filter_upwards [hp.eventually_deckChange_eq hx] with x' hx'
                                dsimp only [Function.comp_apply]; rw [hx'])).continuousWithinAt
      coordChange_comp i j k x hx v := by
        rw [← hp.deckChange_smul_localInverseAt hx.1, ← hp.deckChange_mul_deckChange hx,
          J.map_mul, Units.val_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] }
  indexAt_eq _ := rfl

@[simp] theorem rank_automorphyFiniteRankCore : (hp.automorphyFiniteRankCore J hJ).rank = r := rfl

theorem automorphyFiniteRankCore_baseSet (x : X) :
    (hp.automorphyFiniteRankCore J hJ).core.baseSet x =
      (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).source := rfl

@[simp] theorem automorphyFiniteRankCore_localTriv_baseSet (x : X) :
    ((hp.automorphyFiniteRankCore J hJ).core.localTriv x).baseSet =
      (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).source := rfl

@[simp] theorem automorphyFiniteRankCore_coordChange (i j x : X) :
    (hp.automorphyFiniteRankCore J hJ).core.coordChange i j x =
      (J (hp.deckChange (Function.surjInv hp.surjective i) (Function.surjInv hp.surjective j) x)
        (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x)).val := rfl

end Core

section SmoothCore

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HE E] [ChartedSpace HB X] {n : ℕ∞ω}

/-- When `p` is a `C^n` local diffeomorphism and each `J g` is `C^n`, the automorphy bundle core
has `C^n` transition functions. -/
theorem isContMDiff_automorphyFiniteRankCore {r : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    (hp.automorphyFiniteRankCore J fun g ↦ (hJ g).continuous).core.IsContMDiff IB n where
  contMDiffOn_coordChange i j x hx := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hinv := (isLocalDiffeomorphAt_localInverseAt hp.isLocalHomeomorph hp_diff
      (Function.surjInv hp.surjective i) hx.1).contMDiffAt
    have hcomp := (hJ (hp.deckChange (Function.surjInv hp.surjective i)
      (Function.surjInv hp.surjective j) x)).contMDiffAt.comp x hinv
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hp.eventually_deckChange_eq hx] with x' hx'
    dsimp only [Function.comp_apply]; rw [automorphyFiniteRankCore_coordChange, hx']

/-- The `C^n` finite-rank vector-bundle core over `X` attached to a `C^n` automorphy factor `J`
along a `C^n` local diffeomorphism quotient covering `p`. -/
@[expose, implicit_reducible]
noncomputable def automorphyContMDiffCore (IB : ModelWithCorners 𝕜 EB HB) (n : ℕ∞ω)
    {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    ContMDiffFiniteRankBundleCore IB n X :=
  letI := hp.isContMDiff_automorphyFiniteRankCore J hp_diff hJ
  ⟨hp.automorphyFiniteRankCore J fun g ↦ (hJ g).continuous, inferInstance⟩

@[simp] theorem toCore_automorphyContMDiffCore (IB : ModelWithCorners 𝕜 EB HB) (n : ℕ∞ω)
    {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val) :
    (hp.automorphyContMDiffCore IB n J hp_diff hJ).toCore =
      hp.automorphyFiniteRankCore J fun g ↦ (hJ g).continuous := rfl

end SmoothCore

section QuotientAndSections

variable {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
  (hJ : ∀ g, Continuous fun y ↦ (J g y).val)

private theorem mem_localInverseAt_surjInv_source (x : X) :
    x ∈ (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x)).source := by
  simpa only [Function.surjInv_eq hp.surjective x] using
    hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
      (x := Function.surjInv hp.surjective x)

private theorem localInverseAt_surjInv_apply_self (x : X) :
    hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x) x =
      Function.surjInv hp.surjective x := by
  nth_rw 2 [← Function.surjInv_eq hp.surjective x]
  exact hp.isLocalHomeomorph.localInverseAt_apply_self

private theorem deckChange_symm {e e' : E} {x : X}
    (h : x ∈ (hp.isLocalHomeomorph.localInverseAt e).source ∩
      (hp.isLocalHomeomorph.localInverseAt e').source) :
    hp.deckChange e' e x = (hp.deckChange e e' x)⁻¹ := by
  have hm := hp.deckChange_mul_deckChange ⟨⟨h.1, h.2⟩, h.1⟩
  rw [hp.deckChange_self h.1] at hm; exact eq_inv_of_mul_eq_one_left hm

private theorem deckChange_comp_surjInv (y : E) :
    hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y) • y =
      Function.surjInv hp.surjective (p y) := by
  have h := hp.deckChange_smul_localInverseAt
    ⟨hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y),
      hp.mem_localInverseAt_surjInv_source (p y)⟩
  rwa [IsLocalHomeomorph.localInverseAt_apply_self, hp.localInverseAt_surjInv_apply_self] at h

private theorem deckChange_surjInv_comp (y : E) :
    hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y) •
        Function.surjInv hp.surjective (p y) = y := by
  have h := hp.deckChange_smul_localInverseAt
    ⟨hp.mem_localInverseAt_surjInv_source (p y),
      hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y)⟩
  rwa [IsLocalHomeomorph.localInverseAt_apply_self, hp.localInverseAt_surjInv_apply_self] at h

private theorem deckChange_surjInv_localInverseAt {i x : X}
    (hx : x ∈ (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i)).source) :
    hp.deckChange (Function.surjInv hp.surjective x)
        (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x) x =
      hp.deckChange (Function.surjInv hp.surjective x) (Function.surjInv hp.surjective i) x := by
  set y := hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x
  have hmem_y : x ∈ (hp.isLocalHomeomorph.localInverseAt y).source := by
    rw [← hp.isLocalHomeomorph.apply_localInverseAt_of_mem hx]
    exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  rw [← hp.deckChange_mul_deckChange ⟨⟨hp.mem_localInverseAt_surjInv_source x, hx⟩, hmem_y⟩,
    hp.deckChange_localInverseAt hx, one_mul]

private theorem deckChange_localInverseAt_surjInv {i x : X}
    (hx : x ∈ (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i)).source) :
    hp.deckChange (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x)
        (Function.surjInv hp.surjective x) x =
      hp.deckChange (Function.surjInv hp.surjective i) (Function.surjInv hp.surjective x) x := by
  set y := hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x
  have hmem_y : x ∈ (hp.isLocalHomeomorph.localInverseAt y).source := by
    rw [← hp.isLocalHomeomorph.apply_localInverseAt_of_mem hx]
    exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  rw [← hp.deckChange_mul_deckChange ⟨⟨hx, hmem_y⟩, hp.mem_localInverseAt_surjInv_source x⟩,
    hp.deckChange_localInverseAt hx, mul_one]

private theorem automorphy_surjInv_eq_inv (y : E) :
    J (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y)) =
      (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y)⁻¹ := by
  have h := J.map_inv_smul (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y
  rw [hp.deckChange_comp_surjInv y] at h
  rw [hp.deckChange_symm ⟨hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y),
      hp.mem_localInverseAt_surjInv_source (p y)⟩]
  exact h

private theorem automorphy_surjInv_comp (y : E) :
    (J (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y))).val.comp
      (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y).val =
      ContinuousLinearMap.id 𝕜 (Fin r → 𝕜) := by
  rw [hp.automorphy_surjInv_eq_inv J y, ← ContinuousLinearMap.mul_def, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, ContinuousLinearMap.one_def]

private theorem automorphy_comp_surjInv (y : E) :
    (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y).val.comp
      (J (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y))).val =
      ContinuousLinearMap.id 𝕜 (Fin r → 𝕜) := by
  rw [hp.automorphy_surjInv_eq_inv J y, ← ContinuousLinearMap.mul_def, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, ContinuousLinearMap.one_def]

/-- The quotient projection `E × (Fin r → 𝕜) → V_J` onto the total space of the automorphy
bundle. Two pairs `(y, v)` and `(y', v')` have the same image exactly when they lie in the same
orbit under `g • (y, v) = (g • y, J g y v)`. -/
noncomputable def automorphyMk (q : E × (Fin r → 𝕜)) :
    (hp.automorphyFiniteRankCore J hJ).core.TotalSpace :=
  ⟨p q.1, (J (hp.deckChange q.1 (Function.surjInv hp.surjective (p q.1)) (p q.1)) q.1).val q.2⟩

@[simp] theorem automorphyMk_proj (q : E × (Fin r → 𝕜)) :
    (hp.automorphyMk J hJ q).proj = p q.1 := by dsimp only [automorphyMk]

/-- Identifying `(y, v)` with `(g • y, J g y v)` under `automorphyMk`. -/
@[simp] theorem automorphyMk_smul (g : G) (y : E) (v : Fin r → 𝕜) :
    hp.automorphyMk J hJ (g • y, (J g y).val v) = hp.automorphyMk J hJ (y, v) := by
  refine TotalSpace.ext (hp.map_smul g) (heq_of_eq ?_)
  dsimp only [automorphyMk]; rw [hp.map_smul g]
  have hy := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y)
  have hgy := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := g • y)
  rw [hp.map_smul g] at hgy
  have hdc : hp.deckChange (g • y) (Function.surjInv hp.surjective (p y)) (p y) * g =
      hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y) := by
    have h := hp.deckChange_mul_deckChange ⟨⟨hy, hgy⟩, hp.mem_localInverseAt_surjInv_source (p y)⟩
    rwa [hp.deckChange_self_smul] at h
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← Units.val_mul,
    ← J.map_mul, hdc]

/-- In chart `i`, the point `automorphyMk (y, v)` has coordinate `J (deckChange y eᵢ (p y)) y v`. -/
theorem localTriv_automorphyMk (i : X) {y : E} {v : Fin r → 𝕜}
    (hy : p y ∈ (hp.automorphyFiniteRankCore J hJ).core.baseSet i) :
    ((hp.automorphyFiniteRankCore J hJ).core.localTriv i (hp.automorphyMk J hJ (y, v))).2 =
      (J (hp.deckChange y (Function.surjInv hp.surjective i) (p y)) y).val v := by
  rw [VectorBundleCore.localTriv_apply, automorphyMk_proj]
  dsimp only [automorphyMk]
  rw [FiniteRankBundleCore.indexAt_eq, automorphyFiniteRankCore_coordChange,
    hp.localInverseAt_surjInv_apply_self]
  have hy₀ := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y)
  have hdc := hp.deckChange_mul_deckChange ⟨⟨hy₀, hp.mem_localInverseAt_surjInv_source (p y)⟩, hy⟩
  have hmul : J (hp.deckChange (Function.surjInv hp.surjective (p y))
        (Function.surjInv hp.surjective i) (p y))
        (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y) • y) *
      J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y =
      J (hp.deckChange y (Function.surjInv hp.surjective i) (p y)) y := by rw [← J.map_mul, hdc]
  rw [hp.deckChange_comp_surjInv y] at hmul
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← Units.val_mul, hmul]

/-- Near `eᵢ`, along the local section through `eᵢ`, the chart `i` reads `automorphyMk (y, v)`
as `(p y, v)`. -/
theorem localTriv_automorphyMk_of_mem_target {i : X} {y : E}
    (hy : y ∈ (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i)).target)
    (v : Fin r → 𝕜) :
    (hp.automorphyFiniteRankCore J hJ).core.localTriv i (hp.automorphyMk J hJ (y, v)) =
      (p y, v) := by
  have hsrc : p y ∈ (hp.automorphyFiniteRankCore J hJ).core.baseSet i :=
    hp.isLocalHomeomorph.apply_mem_localInverseAt_source_of_mem_target hy
  refine Prod.ext rfl ?_
  rw [hp.localTriv_automorphyMk J hJ i hsrc, hp.deckChange_eq_one_of_mem_target hy, J.map_one,
    Units.val_one, ContinuousLinearMap.one_def]; rfl

/-- Two pairs represent the same point of `V_J` exactly when they lie in the same orbit under the
automorphy action. -/
theorem automorphyMk_eq_automorphyMk_iff {y y' : E} {v v' : Fin r → 𝕜} :
    hp.automorphyMk J hJ (y, v) = hp.automorphyMk J hJ (y', v') ↔
      ∃ g : G, g • y = y' ∧ (J g y).val v = v' := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg, hv⟩ ↦ by
    subst hg hv; exact (hp.automorphyMk_smul J hJ g y v).symm⟩
  obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 (congrArg TotalSpace.proj h).symm
  rw [← hp.automorphyMk_smul J hJ g y v] at h
  refine ⟨g, rfl, ?_⟩
  have htriv := congrArg
    (fun z ↦ ((hp.automorphyFiniteRankCore J hJ).core.localTriv (p (g • y)) z).2) h
  rw [VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply, automorphyMk_proj]
    at htriv
  change ((hp.automorphyFiniteRankCore J hJ).core.coordChange (p (g • y)) (p (g • y)) (p (g • y)))
      (hp.automorphyMk J hJ (g • y, (J g y).val v)).snd =
    ((hp.automorphyFiniteRankCore J hJ).core.coordChange (p (g • y)) (p (g • y)) (p (g • y)))
      (hp.automorphyMk J hJ (g • y, v')).snd at htriv
  rw [(hp.automorphyFiniteRankCore J hJ).coordChange_self (p (g • y))] at htriv
  dsimp only [automorphyMk, ContinuousLinearMap.coe_id', id_eq] at htriv
  let d := hp.deckChange (g • y) (Function.surjInv hp.surjective (p (g • y))) (p (g • y))
  have hid (w : Fin r → 𝕜) : (J d (g • y))⁻¹.val ((J d (g • y)).val w) = w := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, ContinuousLinearMap.one_def]; rfl
  have hinj := congrArg (fun w ↦ (J d (g • y))⁻¹.val w) htriv
  rwa [hid, hid] at hinj

/-- Every point of `V_J` is represented by a pair in `E × (Fin r → 𝕜)`. -/
theorem automorphyMk_surjective : Function.Surjective (hp.automorphyMk J hJ) := by
  rintro ⟨x, v⟩
  have hx : p (Function.surjInv hp.surjective x) = x := Function.surjInv_eq hp.surjective x
  refine ⟨(Function.surjInv hp.surjective x, v), TotalSpace.ext hx (heq_of_eq ?_)⟩
  dsimp only [automorphyMk]
  rw [hx, hp.deckChange_self (hp.mem_localInverseAt_surjInv_source x), J.map_one, Units.val_one,
    ContinuousLinearMap.one_def]; rfl

/-- The quotient projection `E × (Fin r → 𝕜) → V_J` is a local homeomorphism. -/
theorem isLocalHomeomorph_automorphyMk : IsLocalHomeomorph (hp.automorphyMk J hJ) := by
  refine IsLocalHomeomorph.mk _ fun q ↦ ?_
  set e := Function.surjInv hp.surjective (p q.1)
  set g := hp.deckChange q.1 e (p q.1)
  set s := hp.isLocalHomeomorph.localInverseAt e
  set T := (hp.automorphyFiniteRankCore J hJ).core.localTriv (p q.1)
  have : ContinuousConstSMul G E := hp.toContinuousConstSMul
  have hmul (a b : G) (hab : a * b = 1) (y : E) (v : Fin r → 𝕜) :
      (J a (b • y)).val ((J b y).val v) = v := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← Units.val_mul,
      ← J.map_mul, hab, J.map_one, Units.val_one, ContinuousLinearMap.one_def]; rfl
  let Gφ : Homeomorph (E × (Fin r → 𝕜)) (E × (Fin r → 𝕜)) :=
    { toFun p' := (g • p'.1, (J g p'.1).val p'.2)
      invFun p' := (g⁻¹ • p'.1, (J g⁻¹ p'.1).val p'.2)
      left_inv p' := Prod.ext (inv_smul_smul g p'.1) (hmul g⁻¹ g (inv_mul_cancel g) p'.1 p'.2)
      right_inv p' := Prod.ext (smul_inv_smul g p'.1) (hmul g g⁻¹ (mul_inv_cancel g) p'.1 p'.2)
      continuous_toFun := (continuous_const_smul g |>.comp continuous_fst).prodMk
        ((hJ g).comp continuous_fst |>.clm_apply continuous_snd)
      continuous_invFun := (continuous_const_smul g⁻¹ |>.comp continuous_fst).prodMk
        ((hJ g⁻¹).comp continuous_fst |>.clm_apply continuous_snd) }
  let Φ := Gφ.toOpenPartialHomeomorph.trans
    ((s.symm.prod (OpenPartialHomeomorph.refl _)).trans T.toOpenPartialHomeomorph.symm)
  refine ⟨Φ, ⟨trivial, ⟨⟨?_, trivial⟩, (T.mem_target).2 ?_⟩⟩, ?_⟩
  · rw [OpenPartialHomeomorph.symm_symm, Homeomorph.toOpenPartialHomeomorph_apply]
    change g • q.1 ∈ s.target
    rw [hp.deckChange_comp_surjInv q.1]; exact hp.isLocalHomeomorph.self_mem_localInverseAt_target
  · rw [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_symm,
      OpenPartialHomeomorph.prod_apply, Homeomorph.toOpenPartialHomeomorph_apply]
    change s.symm (g • q.1) ∈ T.baseSet
    rw [IsLocalHomeomorph.localInverseAt_symm, hp.map_smul g]
    exact (hp.automorphyFiniteRankCore J hJ).mem_baseSet_self _
  · rintro ⟨y, v⟩ hmem
    have hy' : g • y ∈ s.target := by
      have h' := hmem.2.1.1
      rwa [OpenPartialHomeomorph.symm_symm, Homeomorph.toOpenPartialHomeomorph_apply] at h'
    have hsrc : hp.automorphyMk J hJ (g • y, (J g y).val v) ∈ T.source := by
      dsimp only [T]; rw [VectorBundleCore.mem_localTriv_source, automorphyMk_proj]
      exact hp.isLocalHomeomorph.apply_mem_localInverseAt_source_of_mem_target hy'
    dsimp only [Φ, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    rw [OpenPartialHomeomorph.prod_apply, Homeomorph.toOpenPartialHomeomorph_apply]
    change hp.automorphyMk J hJ (y, v) =
      T.toOpenPartialHomeomorph.symm (s.symm (g • y), (J g y).val v)
    rw [IsLocalHomeomorph.localInverseAt_symm,
      ← hp.localTriv_automorphyMk_of_mem_target J hJ hy' ((J g y).val v)]
    exact (hp.automorphyMk_smul J hJ g y v).symm.trans
      (T.toOpenPartialHomeomorph.left_inv hsrc).symm

/-- The quotient projection `E × (Fin r → 𝕜) → V_J` is an open quotient map. -/
theorem isOpenQuotientMap_automorphyMk : IsOpenQuotientMap (hp.automorphyMk J hJ) :=
  ⟨hp.automorphyMk_surjective J hJ, (hp.isLocalHomeomorph_automorphyMk J hJ).continuous,
    (hp.isLocalHomeomorph_automorphyMk J hJ).isOpenMap⟩

private theorem sectionToEquivariant_smul
    (σ : ∀ x, (hp.automorphyFiniteRankCore J hJ).core.Fiber x) (g : G) (y : E) :
    (J (hp.deckChange (Function.surjInv hp.surjective (p (g • y))) (g • y) (p (g • y)))
        (Function.surjInv hp.surjective (p (g • y)))).val (σ (p (g • y))) =
      (J g y).val ((J (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y))).val (σ (p y))) := by
  rw [hp.map_smul g]
  have hy := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y)
  have hgy := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := g • y)
  rw [hp.map_smul g] at hgy
  have hdc := hp.deckChange_mul_deckChange ⟨⟨hp.mem_localInverseAt_surjInv_source (p y), hy⟩, hgy⟩
  rw [hp.deckChange_self_smul] at hdc
  rw [← hdc, J.map_mul, hp.deckChange_surjInv_comp y, Units.val_mul, ContinuousLinearMap.mul_def]
  rfl

/-- Sections of the automorphy bundle `V_J` correspond bijectively to `J`-equivariant
functions `f : E → Fin r → 𝕜` satisfying `f (g • y) = J g y (f y)`. -/
noncomputable def automorphySectionEquiv :
    (∀ x, (hp.automorphyFiniteRankCore J hJ).core.Fiber x) ≃
      {f : E → Fin r → 𝕜 // ∀ (g : G) (y : E), f (g • y) = (J g y).val (f y)} where
  toFun σ :=
    ⟨fun y ↦ (J (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y))).val (σ (p y)),
      hp.sectionToEquivariant_smul J hJ σ⟩
  invFun f x := f.val (Function.surjInv hp.surjective x)
  left_inv σ := funext fun x ↦ by
    have hx : p (Function.surjInv hp.surjective x) = x := Function.surjInv_eq hp.surjective x
    dsimp only; rw [hx, hp.deckChange_self (hp.mem_localInverseAt_surjInv_source x), J.map_one,
      Units.val_one, ContinuousLinearMap.one_def]; rfl
  right_inv f := Subtype.ext <| funext fun y ↦ by
    dsimp only; rw [← f.property (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
      (Function.surjInv hp.surjective (p y)), hp.deckChange_surjInv_comp y]

@[simp] theorem automorphySectionEquiv_apply_coe
    (σ : ∀ x, (hp.automorphyFiniteRankCore J hJ).core.Fiber x) (y : E) :
    (hp.automorphySectionEquiv J hJ σ : E → Fin r → 𝕜) y =
      (J (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y))).val (σ (p y)) := by rfl

@[simp] theorem automorphySectionEquiv_symm_apply
    (f : {f : E → Fin r → 𝕜 // ∀ (g : G) (y : E), f (g • y) = (J g y).val (f y)}) (x : X) :
    (hp.automorphySectionEquiv J hJ).symm f x =
      (f : E → Fin r → 𝕜) (Function.surjInv hp.surjective x) := by rfl

/-- Over chart `i`, a section reads as the corresponding equivariant function composed with the
local section through `surjInv p i`. -/
theorem localTriv_automorphyFiniteRankCore_apply_snd
    (σ : ∀ x, (hp.automorphyFiniteRankCore J hJ).core.Fiber x) {i x : X}
    (hx : x ∈ (hp.automorphyFiniteRankCore J hJ).core.baseSet i) :
    ((hp.automorphyFiniteRankCore J hJ).core.localTriv i ⟨x, σ x⟩).2 =
      (hp.automorphySectionEquiv J hJ σ : E → Fin r → 𝕜)
        (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x) := by
  have hpx := hp.isLocalHomeomorph.apply_localInverseAt_of_mem hx
  rw [VectorBundleCore.localTriv_apply, FiniteRankBundleCore.indexAt_eq,
    automorphyFiniteRankCore_coordChange, automorphySectionEquiv_apply_coe, hpx,
    hp.localInverseAt_surjInv_apply_self, hp.deckChange_surjInv_localInverseAt hx]

section SectionRegularity

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HE E] [ChartedSpace HB X] {m n : ℕ∞ω}
  (hp_diff : IsLocalDiffeomorph IE IB n p)

private theorem contMDiffAt_equivariant_smul [ContMDiffConstSMul IE n G E]
    (hJn : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hm : m ≤ n) {f : E → Fin r → 𝕜}
    (hf : ∀ (g : G) (y : E), f (g • y) = (J g y).val (f y)) (g : G) (y : E) :
    ContMDiffAt IE 𝓘(𝕜, Fin r → 𝕜) m f (g • y) ↔ ContMDiffAt IE 𝓘(𝕜, Fin r → 𝕜) m f y := by
  constructor <;> intro h
  · have hcomp := h.comp y ((contMDiff_const_smul g).contMDiffAt.of_le hm)
    have hJg := (hJn g⁻¹).contMDiffAt.of_le hm |>.comp y
      ((contMDiff_const_smul g).contMDiffAt.of_le hm)
    exact (hJg.clm_apply hcomp).congr_of_eventuallyEq <| Filter.Eventually.of_forall fun z ↦ by
      dsimp only [Function.comp_apply]; rw [← hf g⁻¹ (g • z), inv_smul_smul]
  · have hcomp := h.comp_of_eq ((contMDiff_const_smul g⁻¹).contMDiffAt.of_le hm) (inv_smul_smul g y)
    have hJg := (hJn g).contMDiffAt.of_le hm |>.comp (g • y)
      ((contMDiff_const_smul g⁻¹).contMDiffAt.of_le hm)
    exact (hJg.clm_apply hcomp).congr_of_eventuallyEq <| Filter.Eventually.of_forall fun z ↦ by
      dsimp only [Function.comp_apply]; rw [← hf g (g⁻¹ • z), smul_inv_smul]

include hp_diff in
/-- A section of `V_J` is `C^m` at `p y` (`m ≤ n`) exactly when its equivariant function is `C^m`
at `y`. -/
theorem contMDiffAt_section_automorphyFiniteRankCore_iff
    (hJn : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hm : m ≤ n) (σ : ∀ x, (hp.automorphyFiniteRankCore J hJ).core.Fiber x) (y : E) :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, Fin (hp.automorphyFiniteRankCore J hJ).rank → 𝕜)) m
        (fun x ↦ TotalSpace.mk' (Fin (hp.automorphyFiniteRankCore J hJ).rank → 𝕜) x (σ x))
        (p y) ↔
      ContMDiffAt IE 𝓘(𝕜, Fin r → 𝕜) m (hp.automorphySectionEquiv J hJ σ : E → Fin r → 𝕜) y := by
  have : ContMDiffConstSMul IE n G E := hp.contMDiffConstSMul hp_diff
  have : (hp.automorphyFiniteRankCore J hJ).core.IsContMDiff IB m :=
    hp.isContMDiff_automorphyFiniteRankCore J (hp_diff.of_le hm) fun g ↦ (hJn g).of_le hm
  set e := Function.surjInv hp.surjective (p y)
  set L := hp.isLocalHomeomorph.localInverseAt e
  have hmem : p y ∈ L.source := hp.mem_localInverseAt_surjInv_source (p y)
  have : MemTrivializationAtlas ((hp.automorphyFiniteRankCore J hJ).core.localTriv (p y)) :=
    ⟨⟨p y, rfl⟩⟩
  rw [Trivialization.contMDiffAt_section_iff
    ((hp.automorphyFiniteRankCore J hJ).core.localTriv (p y)) hmem]
  have hL : IsLocalDiffeomorphAt IB IE m L (p y) :=
    isLocalDiffeomorphAt_localInverseAt hp.isLocalHomeomorph (hp_diff.of_le hm) e hmem
  have heq :
      (fun x ↦ ((hp.automorphyFiniteRankCore J hJ).core.localTriv (p y) ⟨x, σ x⟩).2) =ᶠ[𝓝 (p y)]
        ((hp.automorphySectionEquiv J hJ σ : E → Fin r → 𝕜) ∘ L) :=
    Filter.eventuallyEq_of_mem (L.open_source.mem_nhds hmem) fun x hx ↦
      hp.localTriv_automorphyFiniteRankCore_apply_snd J hJ σ hx
  rw [heq.contMDiffAt_iff, hL.contMDiffAt_comp_iff le_rfl]
  have hLy : L (p y) = hp.deckChange y e (p y) • y := by
    rw [hp.localInverseAt_surjInv_apply_self, hp.deckChange_comp_surjInv y]
  rw [hLy]
  exact contMDiffAt_equivariant_smul J hJn hm (hp.automorphySectionEquiv J hJ σ).property
    (hp.deckChange y e (p y)) y

include hp_diff in
/-- A section of `V_J` is `C^m` (`m ≤ n`) exactly when its equivariant function is `C^m`. -/
theorem contMDiff_section_automorphyFiniteRankCore_iff
    (hJn : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hm : m ≤ n) (σ : ∀ x, (hp.automorphyFiniteRankCore J hJ).core.Fiber x) :
    ContMDiff IB (IB.prod 𝓘(𝕜, Fin (hp.automorphyFiniteRankCore J hJ).rank → 𝕜)) m
        (fun x ↦ TotalSpace.mk' (Fin (hp.automorphyFiniteRankCore J hJ).rank → 𝕜) x (σ x)) ↔
      ContMDiff IE 𝓘(𝕜, Fin r → 𝕜) m (hp.automorphySectionEquiv J hJ σ : E → Fin r → 𝕜) := by
  refine ⟨fun h y ↦ (hp.contMDiffAt_section_automorphyFiniteRankCore_iff J hJ hp_diff hJn hm σ y).1
    (h (p y)), fun h x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hp.surjective x
  exact (hp.contMDiffAt_section_automorphyFiniteRankCore_iff J hJ hp_diff hJn hm σ y).2 (h y)

end SectionRegularity

end QuotientAndSections

section Morphisms

variable {r s : ℕ}
  (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
  (hJ : ∀ g, Continuous fun y ↦ (J g y).val)
  (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
  (hK : ∀ g, Continuous fun y ↦ (K g y).val)

private noncomputable def homToEquivariant
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK)
    (y : E) : (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜 :=
  (K (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
    (Function.surjInv hp.surjective (p y))).val.comp
    ((a.fiberMap (p y)).comp
      (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y).val)

private theorem homToEquivariant_smul
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) (g : G) (y : E) :
    (hp.homToEquivariant J hJ K hK a (g • y)).comp (J g y).val =
      (K g y).val.comp (hp.homToEquivariant J hJ K hK a y) := by
  dsimp only [homToEquivariant]; rw [hp.map_smul g]
  have hy := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y)
  have hgy := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := g • y)
  rw [hp.map_smul g] at hgy
  have hdcK := hp.deckChange_mul_deckChange ⟨⟨hp.mem_localInverseAt_surjInv_source (p y), hy⟩, hgy⟩
  have hdcJ := hp.deckChange_mul_deckChange ⟨⟨hy, hgy⟩, hp.mem_localInverseAt_surjInv_source (p y)⟩
  rw [hp.deckChange_self_smul] at hdcK hdcJ
  have hJeq : (J (hp.deckChange (g • y) (Function.surjInv hp.surjective (p y)) (p y))
      (g • y)).val.comp (J g y).val =
      (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) y).val := by
    rw [← ContinuousLinearMap.mul_def, ← Units.val_mul, ← J.map_mul, hdcJ]
  have hKeq : (K (hp.deckChange (Function.surjInv hp.surjective (p y)) (g • y) (p y))
      (Function.surjInv hp.surjective (p y))).val =
      (K g y).val.comp (K (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
        (Function.surjInv hp.surjective (p y))).val := by
    rw [← hdcK, K.map_mul, hp.deckChange_surjInv_comp y, Units.val_mul, ContinuousLinearMap.mul_def]
  simp only [ContinuousLinearMap.comp_assoc, hJeq, hKeq]

private theorem eventuallyEq_homToEquivariant
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) (y : E) :
    (fun z ↦ (K (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y))⁻¹
        (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y) • z)).val.comp
      (((hp.automorphyFiniteRankCore J hJ).core.inChartCoordinates
        (hp.automorphyFiniteRankCore K hK).core (p y) (p y) (p z) (a.fiberMap (p z))).comp
        (J (hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)) z).val)) =ᶠ[𝓝 y]
      hp.homToEquivariant J hJ K hK a := by
  set s₀ := hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective (p y))
  let g := hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)
  have : ContinuousConstSMul G E := hp.toContinuousConstSMul
  filter_upwards [(continuous_const_smul g).continuousAt (s₀.open_target.mem_nhds
    (by rw [hp.deckChange_comp_surjInv y]
        exact hp.isLocalHomeomorph.self_mem_localInverseAt_target))] with z hz
  have hpx : p z ∈ s₀.source := by
    simpa only [hp.map_smul g] using
      hp.isLocalHomeomorph.apply_mem_localInverseAt_source_of_mem_target hz
  have hinv : s₀ (p z) = g • z := by
    simpa only [s₀, IsLocalHomeomorph.localInverseAt_symm, hp.map_smul g] using s₀.right_inv hz
  rw [FiniteRankBundleCore.inChartCoordinates_core, automorphyFiniteRankCore_coordChange,
    automorphyFiniteRankCore_coordChange, hp.localInverseAt_surjInv_apply_self]
  have h2 : (K (hp.deckChange (Function.surjInv hp.surjective (p z))
        (Function.surjInv hp.surjective (p y)) (p z))
      (Function.surjInv hp.surjective (p z))).val.comp
      ((a.fiberMap (p z)).comp (J (hp.deckChange (Function.surjInv hp.surjective (p y))
        (Function.surjInv hp.surjective (p z)) (p z)) (s₀ (p z))).val) =
      hp.homToEquivariant J hJ K hK a (s₀ (p z)) := by
    dsimp only [homToEquivariant]
    rw [hp.isLocalHomeomorph.apply_localInverseAt_of_mem hpx,
      hp.deckChange_surjInv_localInverseAt hpx, hp.deckChange_localInverseAt_surjInv hpx]
  rw [h2, hinv]
  change (K g⁻¹ (g • z)).val.comp
      ((hp.homToEquivariant J hJ K hK a (g • z)).comp (J g z).val) = _
  rw [hp.homToEquivariant_smul J hJ K hK a g z, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.mul_def, ← Units.val_mul, ← K.map_mul, inv_mul_cancel, K.map_one,
    Units.val_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

private theorem continuous_homToEquivariant
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) :
    Continuous (hp.homToEquivariant J hJ K hK a) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  let g := hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)
  let s₀ := hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective (p y))
  have hmem : p y ∈ (hp.automorphyFiniteRankCore J hJ).core.baseSet (p y) ∩
      (hp.automorphyFiniteRankCore K hK).core.baseSet (p y) :=
    ⟨(hp.automorphyFiniteRankCore J hJ).mem_baseSet_self _,
      (hp.automorphyFiniteRankCore K hK).mem_baseSet_self _⟩
  have hchart : ContinuousAt (fun z ↦ (hp.automorphyFiniteRankCore J hJ).core.inChartCoordinates
      (hp.automorphyFiniteRankCore K hK).core (p y) (p y) (p z) (a.fiberMap (p z))) y :=
    ((VectorBundleCore.continuousOn_inChartCoordinates
      (Z := (hp.automorphyFiniteRankCore J hJ).core)
      (W := (hp.automorphyFiniteRankCore K hK).core) (i := p y) (j := p y)
      a.continuous_fiberMap.continuousOn).continuousAt
      ((s₀.open_source.inter s₀.open_source).mem_nhds hmem)).comp hp.continuous.continuousAt
  have : ContinuousConstSMul G E := hp.toContinuousConstSMul
  exact (((hK g⁻¹).comp (continuous_const_smul g)).continuousAt.clm_comp
    (hchart.clm_comp (hJ g).continuousAt)).congr_of_eventuallyEq
      (hp.eventuallyEq_homToEquivariant J hJ K hK a y).symm

private noncomputable def equivariantToHom
    (H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜) (hHc : Continuous H)
    (hHeq : ∀ (g : G) (y : E), (H (g • y)).comp (J g y).val = (K g y).val.comp (H y)) :
    hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK where
  operator i j :=
    ⟨fun x ↦ ((hp.automorphyFiniteRankCore K hK).core.coordChange i j x).comp
        (H (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x)),
      continuous_iff_continuousAt.2 fun x ↦
        (((hp.automorphyFiniteRankCore K hK).core.continuousOn_coordChange i j x.val
          x.property).clm_comp ((hHc.comp_continuousOn (hp.isLocalHomeomorph.localInverseAt
            (Function.surjInv hp.surjective i)).continuousOn).mono Set.inter_subset_left x.val
            x.property)).continuousAt ((hp.automorphyFiniteRankCore J hJ).core.isOpen_baseSet i
            |>.inter ((hp.automorphyFiniteRankCore K hK).core.isOpen_baseSet j) |>.mem_nhds
            x.property) |>.comp continuousAt_subtypeVal⟩
  compatible i i' j j' x hi hi' hj hj' v := by
    simp only [ContinuousMap.coe_mk]
    set sᵢ := hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i)
    set sᵢ' := hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i')
    set g := hp.deckChange (Function.surjInv hp.surjective i) (Function.surjInv hp.surjective i') x
    have hH := congrArg (fun L ↦ L v) (hHeq g (sᵢ x))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at hH
    rw [hp.deckChange_smul_localInverseAt ⟨hi, hi'⟩] at hH
    have h1 := (hp.automorphyFiniteRankCore K hK).core.coordChange_comp i j j' x
      ⟨⟨hi, hj⟩, hj'⟩ (H (sᵢ x) v)
    have h2 := (hp.automorphyFiniteRankCore K hK).core.coordChange_comp i i' j' x
      ⟨⟨hi, hi'⟩, hj'⟩ (H (sᵢ x) v)
    change (hp.automorphyFiniteRankCore K hK).core.coordChange j j' x
      ((hp.automorphyFiniteRankCore K hK).core.coordChange i j x (H (sᵢ x) v)) =
      (hp.automorphyFiniteRankCore K hK).core.coordChange i' j' x
        (H (sᵢ' x) ((hp.automorphyFiniteRankCore J hJ).core.coordChange i i' x v))
    rw [h1, ← h2]
    simp only [automorphyFiniteRankCore_coordChange]
    exact congrArg ((hp.automorphyFiniteRankCore K hK).core.coordChange i' j' x) hH.symm

private theorem equivariantToHom_fiberMap
    (H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜) (hHc : Continuous H)
    (hHeq : ∀ (g : G) (y : E), (H (g • y)).comp (J g y).val = (K g y).val.comp (H y)) (x : X) :
    (hp.equivariantToHom J hJ K hK H hHc hHeq).fiberMap x =
      H (Function.surjInv hp.surjective x) := by
  ext v : 1
  rw [CoordinateHom.fiberMap_def]; dsimp only [equivariantToHom, ContinuousMap.coe_mk]
  change ((hp.automorphyFiniteRankCore K hK).core.coordChange x x x)
      (H (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective x) x) v) = _
  rw [(hp.automorphyFiniteRankCore K hK).coordChange_self x, hp.localInverseAt_surjInv_apply_self]
  rfl

/-- Bundle morphisms `V_J ⟶ V_K` correspond bijectively to continuous equivariant operator
families `H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜` with `H (g • y) ∘ J g y = K g y ∘ H y`. -/
noncomputable def automorphyHomEquiv :
    (hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) ≃
      {H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜 // Continuous H ∧ ∀ (g : G) (y : E),
        (H (g • y)).comp (J g y).val = (K g y).val.comp (H y)} where
  toFun a := ⟨hp.homToEquivariant J hJ K hK a,
    hp.continuous_homToEquivariant J hJ K hK a, hp.homToEquivariant_smul J hJ K hK a⟩
  invFun H := hp.equivariantToHom J hJ K hK H.val H.property.1 H.property.2
  left_inv a := FiniteRankBundleCore.hom_ext fun x ↦ by
    rw [hp.equivariantToHom_fiberMap]; dsimp only [homToEquivariant]
    have hx : p (Function.surjInv hp.surjective x) = x := Function.surjInv_eq hp.surjective x
    simp only [hx, hp.deckChange_self (hp.mem_localInverseAt_surjInv_source x), J.map_one,
      K.map_one, Units.val_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id]
  right_inv H := Subtype.ext <| funext fun y ↦ by
    dsimp only [homToEquivariant]; rw [hp.equivariantToHom_fiberMap]
    have hH := H.property.2 (hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y))
      (Function.surjInv hp.surjective (p y))
    rw [hp.deckChange_surjInv_comp y] at hH
    have hmul := congrArg (· ∘L (J (hp.deckChange y (Function.surjInv hp.surjective (p y))
      (p y)) y).val) hH
    rw [ContinuousLinearMap.comp_assoc, hp.automorphy_surjInv_comp J y,
      ContinuousLinearMap.comp_id] at hmul
    exact hmul.symm

@[simp] theorem automorphyHomEquiv_apply_fiberMap
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) (x : X) :
    ((hp.automorphyHomEquiv J hJ K hK a).val (Function.surjInv hp.surjective x)) =
      a.fiberMap x := by
  have hx := congrArg (fun M ↦ M.fiberMap x) ((hp.automorphyHomEquiv J hJ K hK).left_inv a)
  dsimp only [automorphyHomEquiv, Equiv.coe_fn_symm_mk] at hx
  rwa [hp.equivariantToHom_fiberMap] at hx

@[simp] theorem automorphyHomEquiv_id :
    (hp.automorphyHomEquiv J hJ J hJ (𝟙 _)).val = fun _ ↦ ContinuousLinearMap.id 𝕜 (Fin r → 𝕜) := by
  funext y; dsimp only [automorphyHomEquiv, Equiv.coe_fn_mk, homToEquivariant]
  rw [FiniteRankBundleCore.fiberMap_id, ContinuousLinearMap.id_comp,
    hp.automorphy_surjInv_comp J y]

@[simp] theorem automorphyHomEquiv_comp {t : ℕ}
    {L : AutomorphyFactor G E ((Fin t → 𝕜) →L[𝕜] Fin t → 𝕜)ˣ}
    {hL : ∀ g, Continuous fun y ↦ (L g y).val}
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK)
    (b : hp.automorphyFiniteRankCore K hK ⟶ hp.automorphyFiniteRankCore L hL) (y : E) :
    (hp.automorphyHomEquiv J hJ L hL (a ≫ b)).val y =
      ((hp.automorphyHomEquiv K hK L hL b).val y).comp
        ((hp.automorphyHomEquiv J hJ K hK a).val y) := by
  dsimp only [automorphyHomEquiv, Equiv.coe_fn_mk, homToEquivariant]
  rw [FiniteRankBundleCore.fiberMap_comp]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (K _ y).val (K _ _).val,
    hp.automorphy_comp_surjInv K y, ContinuousLinearMap.id_comp]

/-- In charts `i` and `j`, the chart operator of a bundle morphism `a` is the target transition
from `i` to `j` composed with the equivariant family evaluated along the `i`-section. -/
theorem inChartCoordinates_automorphyHomEquiv
    (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK)
    {i j x : X} (hi : x ∈ (hp.automorphyFiniteRankCore J hJ).core.baseSet i)
    (hj : x ∈ (hp.automorphyFiniteRankCore K hK).core.baseSet j) :
    (hp.automorphyFiniteRankCore J hJ).core.inChartCoordinates
        (hp.automorphyFiniteRankCore K hK).core i j x (a.fiberMap x) =
      ((hp.automorphyFiniteRankCore K hK).core.coordChange i j x).comp
        ((hp.automorphyHomEquiv J hJ K hK a).val
          (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective i) x)) := by
  have heq := congrArg (fun m ↦ m.operator i j ⟨x, hi, hj⟩)
    ((hp.automorphyHomEquiv J hJ K hK).left_inv a)
  rw [CoordinateHom.operator_eq (a := a)] at heq
  dsimp only [automorphyHomEquiv, Equiv.coe_fn_symm_mk, equivariantToHom,
    ContinuousMap.coe_mk] at heq
  exact heq.symm

end Morphisms

section SmoothMorphisms

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HE E] [ChartedSpace HB X] {m n : ℕ∞ω}

/-- A morphism of automorphy bundles has a `C^m` map of total spaces (`m ≤ n`) exactly when its
equivariant operator family is `C^m`. -/
theorem contMDiff_totalSpaceMap_automorphyHomEquiv_iff {r s : ℕ}
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    {hJ : ∀ g, Continuous fun y ↦ (J g y).val}
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    {hK : ∀ g, Continuous fun y ↦ (K g y).val}
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJn : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hKn : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val)
    (hm : m ≤ n) (a : hp.automorphyFiniteRankCore J hJ ⟶ hp.automorphyFiniteRankCore K hK) :
    ContMDiff (IB.prod 𝓘(𝕜, Fin (hp.automorphyFiniteRankCore J hJ).rank → 𝕜))
        (IB.prod 𝓘(𝕜, Fin (hp.automorphyFiniteRankCore K hK).rank → 𝕜)) m a.totalSpaceMap ↔
      ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜) m
        (hp.automorphyHomEquiv J hJ K hK a).val := by
  have : ContMDiffConstSMul IE n G E := hp.contMDiffConstSMul hp_diff
  have : (hp.automorphyFiniteRankCore J hJ).core.IsContMDiff IB m :=
    hp.isContMDiff_automorphyFiniteRankCore J (hp_diff.of_le hm) fun g ↦ (hJn g).of_le hm
  have : (hp.automorphyFiniteRankCore K hK).core.IsContMDiff IB m :=
    hp.isContMDiff_automorphyFiniteRankCore K (hp_diff.of_le hm) fun g ↦ (hKn g).of_le hm
  rw [FiniteRankBundleCore.contMDiff_totalSpaceMap_iff_inChartCoordinates]
  constructor
  · intro ha y
    let g := hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y)
    let s₀ := hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective (p y))
    have hmem : p y ∈ (hp.automorphyFiniteRankCore J hJ).core.baseSet (p y) ∩
        (hp.automorphyFiniteRankCore K hK).core.baseSet (p y) :=
      ⟨(hp.automorphyFiniteRankCore J hJ).mem_baseSet_self _,
        (hp.automorphyFiniteRankCore K hK).mem_baseSet_self _⟩
    have hchart := (ha (p y) (p y)).contMDiffAt
      ((s₀.open_source.inter s₀.open_source).mem_nhds hmem)
    have hKinv := (hKn g⁻¹).contMDiffAt.of_le hm |>.comp y
      ((contMDiff_const_smul g).contMDiffAt.of_le hm)
    exact (hKinv.clm_comp ((hchart.comp y ((hp_diff y).contMDiffAt.of_le hm)).clm_comp
      ((hJn g).contMDiffAt.of_le hm))).congr_of_eventuallyEq
      (hp.eventuallyEq_homToEquivariant J hJ K hK a y).symm
  · intro ha i j
    have hKcc := (hp.automorphyFiniteRankCore K hK).core.contMDiffOn_coordChange (n := m) IB i j
    have hinv := (contMDiffOn_localInverseAt hp.isLocalHomeomorph hp_diff
      (Function.surjInv hp.surjective i)).of_le hm
    exact (hKcc.clm_comp ((ha.comp_contMDiffOn hinv).mono Set.inter_subset_left)).congr
      fun x hx ↦ hp.inChartCoordinates_automorphyHomEquiv J hJ K hK a hx.1 hx.2

/-- Morphisms in `ContMDiffFiniteRankBundleCore IB n X` between `C^n` automorphy bundles correspond
bijectively to `C^n` equivariant operator families on `E`. -/
noncomputable def automorphyContMDiffHomEquiv {r s : ℕ}
    (IB : ModelWithCorners 𝕜 EB HB) (n : ℕ∞ω)
    (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (K : AutomorphyFactor G E ((Fin s → 𝕜) →L[𝕜] Fin s → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin s → 𝕜) →L[𝕜] Fin s → 𝕜) n fun y ↦ (K g y).val) :
    (hp.automorphyContMDiffCore IB n J hp_diff hJ ⟶
        hp.automorphyContMDiffCore IB n K hp_diff hK) ≃
      {H : E → (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜 //
        ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin s → 𝕜) n H ∧ ∀ (g : G) (y : E),
          (H (g • y)).comp (J g y).val = (K g y).val.comp (H y)} where
  toFun a :=
    ⟨(hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous)
        K (fun g ↦ (hK g).continuous) a.toHom).val,
      (hp.contMDiff_totalSpaceMap_automorphyHomEquiv_iff J K hp_diff hJ hK le_rfl a.toHom).1
        a.contMDiff_totalSpaceMap,
      (hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous)
        K (fun g ↦ (hK g).continuous) a.toHom).property.2⟩
  invFun H :=
    ⟨(hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous)
        K (fun g ↦ (hK g).continuous)).symm ⟨H.val, H.property.1.continuous, H.property.2⟩,
      (hp.contMDiff_totalSpaceMap_automorphyHomEquiv_iff J K hp_diff hJ hK le_rfl _).2
        (by simpa using H.property.1)⟩
  left_inv a := ContMDiffFiniteRankBundleCore.hom_ext
    ((hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous)
      K (fun g ↦ (hK g).continuous)).left_inv a.toHom)
  right_inv H := Subtype.ext <| by
    change (hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous) K (fun g ↦ (hK g).continuous)
      ((hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous) K
        (fun g ↦ (hK g).continuous)).symm ⟨H.val, H.property.1.continuous, H.property.2⟩)).val = _
    rw [Equiv.apply_symm_apply]

end SmoothMorphisms

section FrameChange

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HE E] [ChartedSpace HB X] {n : ℕ∞ω}

/-- A `C^n` invertible frame change `u` produces a `C^n` automorphy factor `J.changeFrame u`
whose bundle is isomorphic to `V_J`. -/
theorem contMDiff_changeFrame [CompleteSpace 𝕜] [ContMDiffConstSMul IE n G E]
    {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hu : ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (u y).val) :
    ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n
      fun y ↦ (J.changeFrame u g y).val := fun g ↦
  (((hu.comp (contMDiff_const_smul g)).clm_comp (hJ g)).clm_comp (contMDiff_units_inv u hu)).congr
    fun y ↦ by simp [AutomorphyFactor.changeFrame_apply, ContinuousLinearMap.mul_def]

/-- A `C^n` frame change induces an isomorphism of `C^n` automorphy bundles. -/
noncomputable def automorphyChangeFrameIso [CompleteSpace 𝕜]
    {r : ℕ} (J : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hu : ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (u y).val) :
    have := hp.contMDiffConstSMul hp_diff
    hp.automorphyContMDiffCore IB n J hp_diff hJ ≅
      hp.automorphyContMDiffCore IB n (J.changeFrame u) hp_diff
        (contMDiff_changeFrame J hJ u hu) := by
  have : ContMDiffConstSMul IE n G E := hp.contMDiffConstSMul hp_diff
  have hJu := contMDiff_changeFrame J hJ u hu
  have hcJ : ∀ g, Continuous fun y ↦ (J g y).val := fun g ↦ (hJ g).continuous
  have hcJu : ∀ g, Continuous fun y ↦ (J.changeFrame u g y).val := fun g ↦ (hJu g).continuous
  let hom := (hp.automorphyContMDiffHomEquiv IB n J (J.changeFrame u) hp_diff hJ hJu).symm
    ⟨fun y ↦ (u y).val, hu, fun g y ↦ by
      simp [AutomorphyFactor.changeFrame_apply, ← ContinuousLinearMap.mul_def, ← Units.val_mul]⟩
  let inv := (hp.automorphyContMDiffHomEquiv IB n (J.changeFrame u) J hp_diff hJu hJ).symm
    ⟨fun y ↦ (u y)⁻¹.val, contMDiff_units_inv u hu, fun g y ↦ by
      simp [AutomorphyFactor.changeFrame_apply, ← ContinuousLinearMap.mul_def, ← Units.val_mul,
        ← mul_assoc]⟩
  have h1 (y : E) : (hp.automorphyHomEquiv J hcJ (J.changeFrame u) hcJu hom.toHom).val y =
      (u y).val := by
    change (hp.automorphyContMDiffHomEquiv IB n J (J.changeFrame u) hp_diff hJ hJu hom).val y = _
    dsimp only [hom]; rw [Equiv.apply_symm_apply]
  have h2 (y : E) : (hp.automorphyHomEquiv (J.changeFrame u) hcJu J hcJ inv.toHom).val y =
      (u y)⁻¹.val := by
    change (hp.automorphyContMDiffHomEquiv IB n (J.changeFrame u) J hp_diff hJu hJ inv).val y = _
    dsimp only [inv]; rw [Equiv.apply_symm_apply]
  refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · refine (hp.automorphyContMDiffHomEquiv IB n J J hp_diff hJ hJ).injective <|
      Subtype.ext <| funext fun y ↦ ?_
    dsimp only [automorphyContMDiffHomEquiv, Equiv.coe_fn_mk]
    rw [ContMDiffFiniteRankBundleCore.comp_toHom, ContMDiffFiniteRankBundleCore.id_toHom,
      hp.automorphyHomEquiv_comp J hcJ (J.changeFrame u) hcJu hom.toHom inv.toHom y,
      h1 y, h2 y, ← ContinuousLinearMap.mul_def, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, ContinuousLinearMap.one_def]
    exact (congrFun (hp.automorphyHomEquiv_id J hcJ) y).symm
  · refine (hp.automorphyContMDiffHomEquiv IB n (J.changeFrame u) (J.changeFrame u)
        hp_diff hJu hJu).injective <| Subtype.ext <| funext fun y ↦ ?_
    dsimp only [automorphyContMDiffHomEquiv, Equiv.coe_fn_mk]
    rw [ContMDiffFiniteRankBundleCore.comp_toHom, ContMDiffFiniteRankBundleCore.id_toHom,
      hp.automorphyHomEquiv_comp (J.changeFrame u) hcJu J hcJ inv.toHom hom.toHom y,
      h1 y, h2 y, ← ContinuousLinearMap.mul_def, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, ContinuousLinearMap.one_def]
    exact (congrFun (hp.automorphyHomEquiv_id (J.changeFrame u) hcJu) y).symm

/-- Two rank-`r` `C^n` automorphy bundles are isomorphic in `ContMDiffFiniteRankBundleCore IB n X`
if and only if their automorphy factors differ by a `C^n` frame change. -/
theorem nonempty_automorphyContMDiffCore_iso_iff [CompleteSpace 𝕜]
    {r : ℕ} (J K : AutomorphyFactor G E ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ)
    (hp_diff : IsLocalDiffeomorph IE IB n p)
    (hJ : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (J g y).val)
    (hK : ∀ g, ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (K g y).val) :
    Nonempty (hp.automorphyContMDiffCore IB n J hp_diff hJ ≅
        hp.automorphyContMDiffCore IB n K hp_diff hK) ↔
      ∃ (u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ),
        (ContMDiff IE 𝓘(𝕜, (Fin r → 𝕜) →L[𝕜] Fin r → 𝕜) n fun y ↦ (u y).val) ∧
          K = J.changeFrame u := by
  have : ContMDiffConstSMul IE n G E := hp.contMDiffConstSMul hp_diff
  constructor
  · rintro ⟨e⟩
    let hH := hp.automorphyContMDiffHomEquiv IB n J K hp_diff hJ hK e.hom
    let hHinv := hp.automorphyContMDiffHomEquiv IB n K J hp_diff hK hJ e.inv
    have hLR (y : E) : (hH.val y).comp (hHinv.val y) = ContinuousLinearMap.id 𝕜 (Fin r → 𝕜) := by
      have h := congrArg (fun a ↦ (hp.automorphyHomEquiv K (fun g ↦ (hK g).continuous)
        K (fun g ↦ (hK g).continuous) a.toHom).val y) e.inv_hom_id
      rw [ContMDiffFiniteRankBundleCore.comp_toHom, ContMDiffFiniteRankBundleCore.id_toHom] at h
      exact (hp.automorphyHomEquiv_comp K (fun g ↦ (hK g).continuous)
        J (fun g ↦ (hJ g).continuous) e.inv.toHom e.hom.toHom y).symm.trans
        (h.trans (congrFun (hp.automorphyHomEquiv_id K (fun g ↦ (hK g).continuous)) y))
    have hRL (y : E) : (hHinv.val y).comp (hH.val y) = ContinuousLinearMap.id 𝕜 (Fin r → 𝕜) := by
      have h := congrArg (fun a ↦ (hp.automorphyHomEquiv J (fun g ↦ (hJ g).continuous)
        J (fun g ↦ (hJ g).continuous) a.toHom).val y) e.hom_inv_id
      rw [ContMDiffFiniteRankBundleCore.comp_toHom, ContMDiffFiniteRankBundleCore.id_toHom] at h
      exact (hp.automorphyHomEquiv_comp J (fun g ↦ (hJ g).continuous)
        K (fun g ↦ (hK g).continuous) e.hom.toHom e.inv.toHom y).symm.trans
        (h.trans (congrFun (hp.automorphyHomEquiv_id J (fun g ↦ (hJ g).continuous)) y))
    let u : E → ((Fin r → 𝕜) →L[𝕜] Fin r → 𝕜)ˣ := fun y ↦ ⟨hH.val y, hHinv.val y, hLR y, hRL y⟩
    refine ⟨u, hH.property.1, AutomorphyFactor.ext fun g y ↦ Units.ext ?_⟩
    have h2 := congrArg (· ∘L (u y)⁻¹.val) (hH.property.2 g y)
    simp only [ContinuousLinearMap.comp_assoc] at h2
    rw [show (hH.val y).comp (u y)⁻¹.val = ContinuousLinearMap.id 𝕜 _ from hLR y,
      ContinuousLinearMap.comp_id] at h2
    rw [AutomorphyFactor.changeFrame_apply, Units.val_mul, Units.val_mul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    exact h2.symm
  · rintro ⟨u, hu, rfl⟩; exact ⟨hp.automorphyChangeFrameIso J hp_diff hJ u hu⟩

end FrameChange

end IsQuotientCoveringMap
