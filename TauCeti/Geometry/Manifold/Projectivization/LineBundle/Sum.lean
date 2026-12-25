/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

import TauCeti.Geometry.Manifold.Projectivization.Polynomial

/-!
# Direct sums of the line bundles `𝒪(k)` on projective space

For a finite family of integers `k : κ → ℤ`, the vector bundle `⨁ₗ 𝒪(k l)` on projective space
`ℙ 𝕜 (Fin (n + 1) → 𝕜)` is glued, like each `𝒪(k)` (`Projectivization.twistCore`), from the trivial
bundles with fibre `κ → 𝕜` over the standard affine opens `U_i`, now along the diagonal transition
functions `c ↦ (l ↦ (v i / v j) ^ (k l) * c l)` on `U_i ∩ U_j`. It is the Mathlib vector-bundle
core `Projectivization.twistSumCore k`, with model fibre `κ → 𝕜`; the coordinate `c l` of a vector
in the frame of the chart `i` is its component in the summand `𝒪(k l)`. The transitions are
analytic, so it is an analytic vector bundle (`Projectivization.isContMDiff_twistSumCore`).

The summands are visible on total spaces: the projection onto the summand `l` and the inclusion of
the summand `l` are analytic maps between the total spaces of `⨁ₗ 𝒪(k l)` and of `𝒪(k l)`
(`Projectivization.contMDiff_twistSumCore_apply`,
`Projectivization.contMDiff_twistSumCore_single`), since in every frame they are the coordinate
projection and the coordinate inclusion. Likewise, for `e : κ' → κ` keeping the components indexed
by `e` is an analytic map from `⨁ₗ 𝒪(k l)` to `⨁ₗ' 𝒪(k (e l'))`
(`Projectivization.contMDiff_twistSumCore_comp`), and a split bundle with a single summand is that
summand (`Projectivization.twistSumCoreUniqueDiffeomorph`).

A family `p` of homogeneous polynomials of degrees `d : κ → ℕ` defines the section
`Projectivization.homogeneousSumSection d p` of `⨁ₗ 𝒪(d l)`, whose component `l` is the section
`Projectivization.homogeneousSection (d l) (p l)` of `𝒪(d l)`. In the frame of the chart `j` its
coordinates are the chart equations of `p` in that chart, and it is analytic
(`Projectivization.contMDiff_homogeneousSumSection`).

Split bundles of this form are the normal forms of holomorphic bundles on the projective line, and
the restriction of the tangent bundle of `ℙⁿ` to the coordinate line is `𝒪(2) ⊕ 𝒪(1)ⁿ⁻¹`
(`Projectivization.coordLineTangentDiffeomorph`, in
`TauCeti.Geometry.Manifold.Projectivization.LineBundle.Tangent`).

## Main declarations

* `Projectivization.twistSumCore k`: the vector-bundle core of `⨁ₗ 𝒪(k l)`.
* `Projectivization.isContMDiff_twistSumCore`: it is an analytic vector bundle.
* `Projectivization.contMDiff_twistSumCore_apply`: the projection onto a summand is analytic.
* `Projectivization.contMDiff_twistSumCore_single`: the inclusion of a summand is analytic.
* `Projectivization.contMDiff_twistSumCore_comp`: keeping a family of summands is analytic.
* `Projectivization.homogeneousSumSection d p`: the section of `⨁ₗ 𝒪(d l)` defined by a
  homogeneous family `p`, analytic by `Projectivization.contMDiff_homogeneousSumSection`.
* `Projectivization.twistSumCoreUniqueDiffeomorph`: `⨁ₗ 𝒪(k)` over a one-element type is `𝒪(k)`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0, §5
  (vector bundles given by transition functions).
* C. Okonek, M. Schneider and H. Spindler, *Vector Bundles on Complex Projective Spaces*,
  Birkhäuser, 1980, Chapter I, §2 (split bundles).
-/

public noncomputable section

open Bundle Set
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ} {κ : Type*} [Fintype κ]

/-- The vector bundle `⨁ₗ 𝒪(k l)` on projective space `ℙ 𝕜 (Fin (n + 1) → 𝕜)`, as a Mathlib
vector-bundle core with model fibre `κ → 𝕜`. The chart `i` is trivial over the standard affine open
`U_i`, the coordinate change from the chart `i` to the chart `j` multiplies the coordinate `l` by
`twistTransition (k l) i j`, the transition of `𝒪(k l)`, and the preferred chart at `x` is the one
used by `chartAt`, as for `Projectivization.twistCore`. -/
def twistSumCore (k : κ → ℤ) :
    VectorBundleCore 𝕜 (ℙ 𝕜 (Fin (n + 1) → 𝕜)) (κ → 𝕜) (Fin (n + 1)) where
  baseSet i := affineOpen i
  isOpen_baseSet i := isOpen_affineOpen i
  indexAt x := (exists_mem_affineOpen x).choose
  mem_baseSet_at x := (exists_mem_affineOpen x).choose_spec
  coordChange i j x := ContinuousLinearMap.mul 𝕜 (κ → 𝕜) fun l ↦ twistTransition (k l) i j x
  coordChange_self i x hx v := by
    ext l
    simp [twistTransition_self _ hx]
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.mul 𝕜 (κ → 𝕜)).continuous.comp_continuousOn <|
      continuousOn_pi.2 fun l ↦ (contMDiffOn_twistTransition (k l) i j 0).continuousOn
  coordChange_comp i j l x hx v := by
    ext l'
    simp only [ContinuousLinearMap.mul_apply', Pi.mul_apply, ← mul_assoc]
    rw [twistTransition_mul_twistTransition _ i l hx.1.2]

variable (k : κ → ℤ)

/-- The chart `i` of `⨁ₗ 𝒪(k l)` is defined over the standard affine open `U_i`. It is not a simp
lemma, since `VectorBundleCore.baseSet_at` already rewrites its left side into the left side of
`twistSumCore_localTriv_baseSet`. -/
theorem twistSumCore_baseSet (i : Fin (n + 1)) :
    (twistSumCore (𝕜 := 𝕜) k).baseSet i = affineOpen i :=
  (rfl)

/-- The chart `i` of `⨁ₗ 𝒪(k l)` is trivial over the standard affine open `U_i`. -/
@[simp]
theorem twistSumCore_localTriv_baseSet (i : Fin (n + 1)) :
    ((twistSumCore (𝕜 := 𝕜) k).localTriv i).baseSet = affineOpen i :=
  (rfl)

/-- A point lies in the affine open of its preferred chart. -/
theorem mem_affineOpen_twistSumCore_indexAt (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    x ∈ affineOpen ((twistSumCore (𝕜 := 𝕜) k).indexAt x) := by
  rw [← twistSumCore_baseSet k]
  exact (twistSumCore k).mem_baseSet_at x

/-- The coordinate of the preferred chart at `[v]` does not vanish on `v`, as for each `𝒪(k')`
(`Projectivization.apply_indexAt_twistCore_mk_ne_zero`). -/
theorem apply_indexAt_twistSumCore_mk_ne_zero {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) :
    v ((twistSumCore (𝕜 := 𝕜) k).indexAt (mk 𝕜 v hv)) ≠ 0 :=
  (mk_mem_affineOpen_iff _ v hv).1 (mem_affineOpen_twistSumCore_indexAt k (mk 𝕜 v hv))

/-- The preferred chart of `⨁ₗ 𝒪(k l)` at `x` is the affine open chosen by
`exists_mem_affineOpen`, as for each `𝒪(k')` (`Projectivization.twistCore_indexAt`). -/
theorem twistSumCore_indexAt (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (twistSumCore (𝕜 := 𝕜) k).indexAt x = (exists_mem_affineOpen x).choose :=
  (rfl)

/-- The coordinate change of `⨁ₗ 𝒪(k l)` from the chart `i` to the chart `j` multiplies the
coordinate `l` by the transition of `𝒪(k l)`. -/
@[simp]
theorem twistSumCore_coordChange_apply (i j : Fin (n + 1)) (x : ℙ 𝕜 (Fin (n + 1) → 𝕜))
    (v : κ → 𝕜) (l : κ) :
    (twistSumCore k).coordChange i j x v l = twistTransition (k l) i j x * v l :=
  (rfl)

/-- In the frame of the chart `j`, the coordinate `l` of a vector `v` of `⨁ₗ 𝒪(k l)` at `x` is
its coordinate in the frame of the preferred chart at `x`, multiplied by the transition of
`𝒪(k l)`. -/
theorem twistSumCore_localTriv_apply_snd (j : Fin (n + 1)) (x : ℙ 𝕜 (Fin (n + 1) → 𝕜))
    (v : (twistSumCore k).Fiber x) (l : κ) :
    ((twistSumCore k).localTriv j ⟨x, v⟩).2 l =
      twistTransition (k l) ((twistSumCore k).indexAt x) j x * v l :=
  (rfl)

/-- The preferred chart for a split bundle is independent of the summand degrees. -/
theorem twistSumCore_trivializationAt_baseSet (x₀ : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (trivializationAt (κ → 𝕜) (twistSumCore k).Fiber x₀).baseSet =
      affineOpen ((twistSumCore k).indexAt x₀) := (rfl)

/-- In the trivialization of `⨁ₗ 𝒪(k l)` at `x₀`, a vector at `x` is read by the coordinate change
from the preferred chart at `x` to the preferred chart at `x₀`. -/
theorem twistSumCore_trivializationAt_snd (x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (v : κ → 𝕜) :
    (trivializationAt (κ → 𝕜) (twistSumCore k).Fiber x₀ ⟨x, v⟩).2 =
      (twistSumCore k).coordChange ((twistSumCore k).indexAt x) ((twistSumCore k).indexAt x₀) x v :=
  (rfl)

/-- In the trivialization of `⨁ₗ 𝒪(k l)` at `x₀`, the coordinate `l` of a vector at `x` is its
coordinate `l` in the frame of the preferred chart at `x`, multiplied by the transition of
`𝒪(k l)` to the preferred chart at `x₀`. -/
theorem twistSumCore_trivializationAt_apply_snd (x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (v : κ → 𝕜)
    (l : κ) :
    (trivializationAt (κ → 𝕜) (twistSumCore k).Fiber x₀ ⟨x, v⟩).2 l =
      twistTransition (k l) ((twistSumCore k).indexAt x) ((twistSumCore k).indexAt x₀) x * v l :=
  (rfl)

/-- In the trivializations at `x₀`, the coordinate `l` of a vector `v` of `⨁ₗ 𝒪(k l)` at `x` is
the coordinate of its component `v l` in `𝒪(k l)`: both read the frame of the preferred chart at
`x` in that of the preferred chart at `x₀`. -/
theorem twistSumCore_trivializationAt_apply_snd_eq_twistCore (x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜))
    (v : κ → 𝕜) (l : κ) :
    (trivializationAt (κ → 𝕜) (twistSumCore k).Fiber x₀ ⟨x, v⟩).2 l =
      (trivializationAt 𝕜 (twistCore (k l)).Fiber x₀ ⟨x, v l⟩).2 := by
  rw [twistSumCore_trivializationAt_apply_snd, twistCore_trivializationAt_apply_snd,
    twistSumCore_indexAt, twistSumCore_indexAt, twistCore_indexAt, twistCore_indexAt]

/-- **The frames of `⨁ₗ 𝒪(0)` agree.** All transitions of the sum of copies of `𝒪(0)` are `1`, so
its trivialization at any point reads a vector at any point as itself. -/
@[simp]
theorem twistSumCore_zero_trivializationAt_snd (x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (v : κ → 𝕜) :
    (trivializationAt (κ → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) (0 : κ → ℤ)).Fiber x₀ ⟨x, v⟩).2 =
      v := by
  ext l
  simp [twistSumCore_trivializationAt_apply_snd, twistTransition_def]

/-- **`⨁ₗ 𝒪(k l)` is an analytic vector bundle.** Its transition functions are analytic, so for
`𝕜 = ℂ` it is a holomorphic vector bundle on `ℂℙⁿ`. -/
instance isContMDiff_twistSumCore :
    (twistSumCore (𝕜 := 𝕜) (n := n) k).IsContMDiff 𝓘(𝕜, Fin n → 𝕜) ω where
  contMDiffOn_coordChange i j :=
    (ContinuousLinearMap.mul 𝕜 (κ → 𝕜)).contMDiff.comp_contMDiffOn <|
      contMDiffOn_pi_module_iff.2 fun l ↦ contMDiffOn_twistTransition (k l) i j ω

/-- The fibres of `⨁ₗ 𝒪(k l)` are the model fibre `κ → 𝕜`, which is finite-dimensional. -/
instance (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) : FiniteDimensional 𝕜 ((twistSumCore k).Fiber x) :=
  inferInstanceAs (FiniteDimensional 𝕜 (κ → 𝕜))

/-- The fibres of `⨁ₗ 𝒪(k l)` are the model fibre `κ → 𝕜`, which is Hausdorff. -/
instance (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) : T2Space ((twistSumCore k).Fiber x) :=
  inferInstanceAs (T2Space (κ → 𝕜))

/-! ### The summands -/

/-- **The projection onto a summand is analytic.** The map of total spaces from `⨁ₗ 𝒪(k l)` to
`𝒪(k l)` taking a vector to its component `l` is analytic, and so `C^r` for every `r`. -/
theorem contMDiff_twistSumCore_apply (l : κ) {r : ℕ∞ω} :
    ContMDiff (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ → 𝕜)) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜)) r
      (fun p : TotalSpace (κ → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) k).Fiber ↦
        TotalSpace.mk' 𝕜 (E := (twistCore (k l)).Fiber) p.proj (p.snd l)) := by
  refine ContMDiff.of_le (fun p ↦ ?_) le_top
  have hid := (Bundle.contMDiffAt_totalSpace_iff (n := ω) (IB := 𝓘(𝕜, Fin n → 𝕜))
    (IM := 𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ → 𝕜))
    (f := fun q : TotalSpace (κ → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) k).Fiber ↦ q)
    (x₀ := p)).1 contMDiffAt_id
  refine Bundle.contMDiffAt_totalSpace_iff.2 ⟨hid.1, ?_⟩
  -- In the frames of the preferred chart at `p.proj`, the projection is the coordinate `l`.
  refine (((contDiff_apply 𝕜 (fun _ : κ ↦ 𝕜) l).contMDiff.contMDiffAt).comp p
    hid.2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨x, v⟩ ↦ ?_)
  exact (twistSumCore_trivializationAt_apply_snd_eq_twistCore k p.proj x v l).symm

/-- **The inclusion of a summand is analytic.** The map of total spaces from `𝒪(k l)` to
`⨁ₗ 𝒪(k l)` placing a vector in the summand `l` is analytic, and so `C^r` for every `r`. -/
theorem contMDiff_twistSumCore_single [DecidableEq κ] (l : κ) {r : ℕ∞ω} :
    ContMDiff (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜)) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ → 𝕜)) r
      (fun p : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (k l)).Fiber ↦
        TotalSpace.mk' (κ → 𝕜) (E := (twistSumCore k).Fiber) p.proj (Pi.single l p.snd)) := by
  refine ContMDiff.of_le (fun p ↦ ?_) le_top
  have hid := (Bundle.contMDiffAt_totalSpace_iff (n := ω) (IB := 𝓘(𝕜, Fin n → 𝕜))
    (IM := 𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜))
    (f := fun q : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (k l)).Fiber ↦ q)
    (x₀ := p)).1 contMDiffAt_id
  refine Bundle.contMDiffAt_totalSpace_iff.2 ⟨hid.1, ?_⟩
  -- In the frames of the preferred chart at `p.proj`, the inclusion is the coordinate inclusion.
  refine (((ContinuousLinearMap.single 𝕜 (fun _ : κ ↦ 𝕜) l).contMDiff.contMDiffAt).comp p
    hid.2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨x, c⟩ ↦ ?_)
  ext l'
  refine (twistSumCore_trivializationAt_apply_snd_eq_twistCore k p.proj x (Pi.single l c) l').trans
    ?_
  simp only [Function.comp_apply, ContinuousLinearMap.single_apply, Pi.single_apply]
  -- The fibres of `twistCore` are `𝕜` only up to unfolding, so `Pi.single` is evaluated by `erw`.
  split_ifs with h
  · subst h
    erw [Pi.single_eq_same]
  · rw [twistCore_trivializationAt_apply_snd]
    erw [Pi.single_eq_of_ne h, mul_zero]

/-- **Keeping a family of summands is analytic.** For `e : κ' → κ`, the map of total spaces from
`⨁ₗ 𝒪(k l)` to `⨁ₗ' 𝒪(k (e l'))` taking a vector `c` to `c ∘ e`, whose component `l'` is the
component `e l'` of `c`, is analytic, and so `C^r` for every `r`. -/
theorem contMDiff_twistSumCore_comp {κ' : Type*} [Fintype κ'] (e : κ' → κ) {k' : κ' → ℤ}
    (hk : k ∘ e = k') {r : ℕ∞ω} :
    ContMDiff (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ → 𝕜)) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ' → 𝕜)) r
      (fun p : TotalSpace (κ → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) k).Fiber ↦
        TotalSpace.mk' (κ' → 𝕜) (E := (twistSumCore k').Fiber) p.proj fun l' ↦ p.snd (e l')) := by
  subst hk
  -- In the frames of the preferred chart at any point, both sides multiply `v (e l')` by the
  -- transition of `𝒪(k (e l'))`, so the map is the precomposition with `e`.
  exact TauCeti.contMDiff_bundleMap_of_constant_coordinates (E₁ := (twistSumCore k).Fiber)
    (E₂ := (twistSumCore (k ∘ e)).Fiber) (fun _ c l' ↦ c (e l'))
    (ContinuousLinearMap.pi fun l' ↦ ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : κ ↦ 𝕜) (e l'))
    fun a x _ v ↦ funext fun l' ↦ (twistSumCore_trivializationAt_apply_snd (k ∘ e) a x _ l').trans
      (twistSumCore_trivializationAt_apply_snd k a x v (e l')).symm

section HomogeneousSumSection

open MvPolynomial Filter
open scoped Topology

/-- The section of `⨁ₗ 𝒪(d l)` defined by a family of polynomials. -/
def homogeneousSumSection (d : κ → ℕ) (p : κ → MvPolynomial (Fin (n + 1)) 𝕜)
    (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) : (twistSumCore (𝕜 := 𝕜) fun l ↦ (d l : ℤ)).Fiber x :=
  fun l ↦ homogeneousSection (d l) (p l) x

variable {d : κ → ℕ} {p : κ → MvPolynomial (Fin (n + 1)) 𝕜}

/-- The component `l` of `homogeneousSumSection d p` is the section of `𝒪(d l)` defined by
`p l`. -/
@[simp]
theorem homogeneousSumSection_apply (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (l : κ) :
    homogeneousSumSection d p x l = homogeneousSection (d l) (p l) x :=
  (rfl)

/-- On the standard affine open `U_j`, the coordinates of `homogeneousSumSection d p` in the
frame of the chart `j` are the chart equations of `p` in that chart. -/
theorem twistSumCore_localTriv_homogeneousSumSection (hp : ∀ l, (p l).IsHomogeneous (d l))
    {j : Fin (n + 1)} {x : ℙ 𝕜 (Fin (n + 1) → 𝕜)} (hx : x ∈ affineOpen j) :
    ((twistSumCore fun l ↦ (d l : ℤ)).localTriv j ⟨x, homogeneousSumSection d p x⟩).2 =
      fun l ↦ eval (affineChart j x) (TauCeti.dehomogenize j (p l)) := by
  funext l
  rw [twistSumCore_localTriv_apply_snd, homogeneousSumSection_apply, twistSumCore_indexAt,
    ← twistCore_indexAt (d l : ℤ)]
  exact homogeneousSection_coord (hp l) hx

/-- In homogeneous coordinates, the coordinate `l` of `homogeneousSumSection d p` at `[v]` in the
frame of the chart `j` is `p l (v) / v j ^ d l`. -/
theorem twistSumCore_localTriv_homogeneousSumSection_mk (hp : ∀ l, (p l).IsHomogeneous (d l))
    (j : Fin (n + 1)) {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) :
    ((twistSumCore fun l ↦ (d l : ℤ)).localTriv j
        ⟨mk 𝕜 v hv, homogeneousSumSection d p (mk 𝕜 v hv)⟩).2 =
      fun l ↦ eval v (p l) / v j ^ d l := by
  funext l
  rw [twistSumCore_localTriv_apply_snd, homogeneousSumSection_apply, twistSumCore_indexAt,
    ← twistCore_indexAt (d l : ℤ)]
  exact twistTransition_mul_homogeneousSection_mk (hp l) j hv

/-- Near a point of the chart `j`, the coordinates of `homogeneousSumSection d p` in the frame of
the chart `j` are the chart equations. -/
theorem eventuallyEq_twistSumCore_localTriv_homogeneousSumSection
    (hp : ∀ l, (p l).IsHomogeneous (d l)) {j : Fin (n + 1)} {x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ affineOpen j) :
    (fun y ↦ ((twistSumCore fun l ↦ (d l : ℤ)).localTriv j
        ⟨y, homogeneousSumSection d p y⟩).2) =ᶠ[𝓝 x]
      fun y ↦ fun l ↦ eval (affineChart j y) (TauCeti.dehomogenize j (p l)) := by
  filter_upwards [(isOpen_affineOpen j).mem_nhds hx] with y hy
  exact twistSumCore_localTriv_homogeneousSumSection hp hy

/-- **Homogeneous families are analytic sections of `⨁ₗ 𝒪(d l)`.** For a family `p` of
homogeneous polynomials of degrees `d`, the section `homogeneousSumSection d p` is `C^r` for every
`r`, including the analytic order `ω`. -/
theorem contMDiff_homogeneousSumSection (hp : ∀ l, (p l).IsHomogeneous (d l)) (r : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, Fin n → 𝕜) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ → 𝕜)) r
      (fun x ↦ TotalSpace.mk' (κ → 𝕜) (E := (twistSumCore fun l ↦ (d l : ℤ)).Fiber) x
        (homogeneousSumSection d p x)) := by
  intro x
  set j := (twistSumCore (𝕜 := 𝕜) (n := n) fun l ↦ (d l : ℤ)).indexAt x
  have hx : x ∈ affineOpen j := mem_affineOpen_twistSumCore_indexAt _ x
  have : MemTrivializationAtlas
      ((twistSumCore (𝕜 := 𝕜) (n := n) fun l ↦ (d l : ℤ)).localTriv j) := ⟨⟨j, rfl⟩⟩
  rw [((twistSumCore _).localTriv j).contMDiffAt_section_iff
    (by rwa [twistSumCore_localTriv_baseSet])]
  exact ((TauCeti.contMDiffOn_eval_dehomogenize_affineChart p j r).contMDiffAt
    ((isOpen_affineOpen j).mem_nhds hx)).congr_of_eventuallyEq
      (eventuallyEq_twistSumCore_localTriv_homogeneousSumSection hp hx)

/-- The section `homogeneousSumSection d p` vanishes at `[v]` exactly when `v` is a common zero
of the family `p`. -/
@[simp]
theorem homogeneousSumSection_mk_eq_zero_iff (hp : ∀ l, (p l).IsHomogeneous (d l))
    {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) :
    homogeneousSumSection d p (mk 𝕜 v hv) = 0 ↔ ∀ l, eval v (p l) = 0 := by
  refine (funext_iff (f := (homogeneousSumSection d p (mk 𝕜 v hv) : κ → 𝕜)) (g := 0)).trans ?_
  exact forall_congr' fun l ↦ homogeneousSection_mk_eq_zero_iff (hp l) v hv

end HomogeneousSumSection

section Unique

variable [CompleteSpace 𝕜]

/-- The fibres of `⨁ₗ 𝒪(k)` over a one-element type `κ` are those of `𝒪(k)`: a vector is its only
component. -/
private def twistSumCoreUniqueEquiv [Unique κ] (k : ℤ) (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (twistSumCore (𝕜 := 𝕜) (n := n) fun _ : κ ↦ k).Fiber x ≃L[𝕜] (twistCore k).Fiber x :=
  -- The fibres of both cores are their model fibres `κ → 𝕜` and `𝕜`, by definition.
  ContinuousLinearEquiv.funUnique κ 𝕜 𝕜

variable (𝕜 n κ) in
/-- **A split bundle with one summand is that summand.** For a type `κ` with a single element, the
map taking a vector `c` of `⨁ₗ 𝒪(k)` to its only component `c default` is a `C^r` diffeomorphism of
total spaces onto `𝒪(k)` over the identity of projective space, for every `r` and hence analytic
at `r = ω`. -/
def twistSumCoreUniqueDiffeomorph [Unique κ] (k : ℤ) (r : ℕ∞ω) :
    TotalSpace (κ → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) fun _ : κ ↦ k).Fiber
      ≃ₘ^r⟮𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, κ → 𝕜), 𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜)⟯
      TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) k).Fiber :=
  TauCeti.bundleDiffeomorph (twistSumCoreUniqueEquiv k)
    (contMDiff_twistSumCore_apply (fun _ : κ ↦ k) default)

/-- The diffeomorphism `⨁ₗ 𝒪(k) ≃ 𝒪(k)` takes a vector to its only component. -/
@[simp]
theorem twistSumCoreUniqueDiffeomorph_apply [Unique κ] (k : ℤ) (r : ℕ∞ω)
    (p : TotalSpace (κ → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) fun _ : κ ↦ k).Fiber) :
    twistSumCoreUniqueDiffeomorph 𝕜 n κ k r p = ⟨p.proj, p.snd default⟩ :=
  TauCeti.bundleDiffeomorph_apply _ _ p

/-- The inverse diffeomorphism `𝒪(k) ≃ ⨁ₗ 𝒪(k)` takes a vector to the constant family. -/
@[simp]
theorem twistSumCoreUniqueDiffeomorph_symm_apply [Unique κ] (k : ℤ) (r : ℕ∞ω)
    (p : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) k).Fiber) :
    (twistSumCoreUniqueDiffeomorph 𝕜 n κ k r).symm p = ⟨p.proj, fun _ ↦ p.snd⟩ :=
  TauCeti.bundleDiffeomorph_symm_apply _ _ p

end Unique

end Projectivization
