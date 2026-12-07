/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Naturality

/-!
# Integral classes of closed suspension orbits and their tori

A point of period `d` determines an integral one-cycle in the mapping torus: push forward
the circuit class of `AddCircle d` along its closed orbit. The cross product of this class
with the independent unit circle is the integral class of the parametrized orbit torus.
We identify this cross product with the pushforward along the actual periodic-torus map.

Traversing an orbit `k` times multiplies both classes by `k`. The proof uses the reduction
map `AddCircle (k * d) → AddCircle d`, which factors the actual orbit parametrizations,
and its action on the circuit class. Thus multiple covers retain their integral
multiplicity, although their images coincide. These statements need no symplectic form
or compactness of the fiber manifold.

The classes are natural in the periodic orbit:

* **Change of starting point.** The closed orbits through `x` and through `φ^[j] x` differ by a
  rotation of the period circle, which is homotopic to the identity, so they have the same
  integral class, and so do their orbit tori.
* **Conjugacies.** The map `[t, y] ↦ [t, g y]` of mapping tori induced by a continuous map `g`
  intertwining `φ` and `ψ` sends the class of the closed orbit through `x` to that of the closed
  orbit through `g x`, and likewise for the orbit tori.
* **Iterates.** For `k ≠ 0` and `d > 0`, the map `Y_(φ^k) → Y_φ`, `[t, x] ↦ [k t, x]`, sends the
  class of the closed orbit of `φ ^ k` through `x` to `k.sign` times the class of the closed orbit
  of `φ` through `x` of period `k.natAbs * d`. The parameter map is the rescaling `[t] ↦ [k t]`
  of period circles, which reverses orientation exactly when `k < 0`. The orbit tori behave in
  the same way.
* **Differences.** Let `x` and `y` be points of period `d` and `q` a path from `y` to `x` in the
  fibre, so that `q' = φ^[d] ∘ q` is another one. The map `(θ, s) ↦ [θ d, q s]` of the square has
  the closed orbits through `y` and `x` as bottom and top edges and the images of `q` and `q'` in
  the fibre `y ↦ [0, y]` (`TauCeti.SmoothMappingTorus.fiberInclusion`) as left and right edges.
  So the classes of the two closed orbits differ by the image under the inclusion of the fibre of
  the class of the loop `q'` followed by `q` backwards. The inclusion of the fibre is homotopic to
  its composite with `φ`, since `[1, y] = [0, φ y]`.

## Main results

* `TauCeti.SmoothMappingTorus.singularHomologyMap_orbitTorus_addCircleProdFundamentalClass`: the
  orbit-torus class is the pushforward of the class of the parameter torus.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_const_mul`,
  `TauCeti.SmoothMappingTorus.orbitTorusHomologyClass_const_mul`: traversing an orbit `k` times
  multiplies its class by `k`.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_nsmul`: the same for any period `k * e`.
* `TauCeti.SmoothMappingTorus.singularHomologyMap_proj_closedOrbitHomologyClass`: the projection
  to the base circle sends the class of a closed orbit of period `d` to `d` times its circuit class.
* `TauCeti.SmoothMappingTorus.singularHomologyMap_fundamentalClass_of_apply_eq_mk`: a loop
  `t ↦ [t, x]` of `ℝ/ℤ` through a fixed point `x` represents the closed orbit through `x`.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_apply_iterate`,
  `TauCeti.SmoothMappingTorus.orbitTorusHomologyClass_apply_iterate`: the classes do not depend
  on the starting point in the periodic orbit.
* `TauCeti.SmoothMappingTorus.singularHomologyMap_map_closedOrbitHomologyClass`,
  `TauCeti.SmoothMappingTorus.singularHomologyMap_prodMap_map_orbitTorusHomologyClass`:
  naturality under conjugacies.
* `TauCeti.SmoothMappingTorus.singularHomologyMap_iterateMap_closedOrbitHomologyClass`,
  `TauCeti.SmoothMappingTorus.singularHomologyMap_prodMap_iterateMap_orbitTorusHomologyClass`:
  the iterate map multiplies the classes by the sign of the iterate.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass`: two closed
  orbits of the same period differ by the image of a loop of the fibre.
* `TauCeti.SmoothMappingTorus.singularHomologyMap_fiberInclusion_singularHomologyMap`: the
  inclusion of the fibre and its composite with `φ` induce the same map on homology.

## References

* M. Hutchings and M. Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2.
* A. Hatcher, *Algebraic Topology*, Theorem 2A.1 and Section 3.B.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology MonoidalCategory
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {φ : M ≃ₘ^n⟮I, I⟯ M} {d : ℕ} {x : M}

/-- The integral class obtained by pushing the circuit of the period quotient along the
closed orbit. For positive period the parameter follows the positive real time direction. -/
def closedOrbitHomologyClass (hx : Function.IsPeriodicPt φ d x) :
    ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  ContinuousMap.singularHomologyMap ℤ 1 ⟨closedOrbit φ hx, continuous_closedOrbit hx⟩
    (AddCircle.fundamentalClass d)

/-- The orbit class is the pushforward of the circuit class of its period circle. -/
theorem closedOrbitHomologyClass_def (hx : Function.IsPeriodicPt φ d x) :
    closedOrbitHomologyClass hx =
      ContinuousMap.singularHomologyMap ℤ 1 ⟨closedOrbit φ hx, continuous_closedOrbit hx⟩
        (AddCircle.fundamentalClass d) := (rfl)

/-- The cross product of the independent unit circle with the closed suspension orbit.
For positive orbit period this is the integral class of the parametrized periodic torus. -/
def orbitTorusHomologyClass (hx : Function.IsPeriodicPt φ d x) :
    ((singularChains ℤ).obj (TopCat.of (UnitAddCircle × SmoothMappingTorus φ))).homology 2 :=
  TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
    (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl
      (AddCircle.fundamentalClass 1) (closedOrbitHomologyClass hx)

/-- The orbit-torus class is the ordered cross product of the two one-dimensional classes. -/
theorem orbitTorusHomologyClass_def (hx : Function.IsPeriodicPt φ d x) :
    orbitTorusHomologyClass hx =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl
          (AddCircle.fundamentalClass 1) (closedOrbitHomologyClass hx) := (rfl)

/-- The cross-product class is represented by the actual periodic-torus parametrization,
with the orientation given by the independent circle followed by the orbit circle. -/
theorem singularHomologyMap_orbitTorus_addCircleProdFundamentalClass
    (hx : Function.IsPeriodicPt φ d x) :
    ContinuousMap.singularHomologyMap ℤ 2
        ⟨orbitTorus φ hx, continuous_orbitTorus hx⟩
        (addCircleProdFundamentalClass 1 d) = orbitTorusHomologyClass hx := by
  have hmap : (ContinuousMap.id UnitAddCircle).prodMap
      ⟨closedOrbit φ hx, continuous_closedOrbit hx⟩ =
      ⟨orbitTorus φ hx, continuous_orbitTorus hx⟩ := by
    apply ContinuousMap.ext
    intro p
    exact (orbitTorus_apply hx p).symm
  rw [addCircleProdFundamentalClass_def, ← hmap,
    TopCat.singularHomologyCrossBilinear_naturality_right, orbitTorusHomologyClass_def,
    closedOrbitHomologyClass_def]

/-- Repeated traversal multiplies the integral closed-orbit class by `k`. The factorization
is through the actual reduction map from the circle of length `k * d` to that of length `d`. -/
theorem closedOrbitHomologyClass_const_mul (hx : Function.IsPeriodicPt φ d x)
    (k : ℕ) :
    closedOrbitHomologyClass (hx.const_mul k) = k • closedOrbitHomologyClass hx := by
  have hdm : ((k * d : ℕ) : ℝ) ∈ AddSubgroup.zmultiples (d : ℝ) := by
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ℤ), ?_⟩
    simp [Nat.cast_mul]
  have hcomp :
      (⟨closedOrbit φ hx, continuous_closedOrbit hx⟩ : C(AddCircle (d : ℝ), _)).comp
        ⟨AddCircle.coverMap hdm, AddCircle.continuous_coverMap hdm⟩ =
      ⟨closedOrbit φ (hx.const_mul k), continuous_closedOrbit (hx.const_mul k)⟩ := by
    ext θ
    exact closedOrbit_coverMap hx (hx.const_mul k) hdm θ
  rw [closedOrbitHomologyClass_def, ← hcomp, ContinuousMap.singularHomologyMap_comp,
    AddCircle.singularHomologyMap_coverMap_fundamentalClass hdm (k : ℤ)
      (by simp [Nat.cast_mul])]
  rw [map_zsmul, closedOrbitHomologyClass_def, natCast_zsmul]

/-- The integral closed-orbit class depends only on the period, not on the proof that `x` is
periodic with that period, so equal periods give equal classes. -/
theorem closedOrbitHomologyClass_congr {d' : ℕ} (hx : Function.IsPeriodicPt φ d x)
    (hx' : Function.IsPeriodicPt φ d' x) (h : d = d') :
    closedOrbitHomologyClass hx = closedOrbitHomologyClass hx' := by
  subst h
  rfl

/-- Repeated traversal multiplies the integral closed-orbit class by `k`, for any period `d` with
`d = k * e`: the form of `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_const_mul` for an
arbitrary proof of periodicity with period `d`. -/
theorem closedOrbitHomologyClass_eq_nsmul {e k : ℕ} (hx : Function.IsPeriodicPt φ d x)
    (he : Function.IsPeriodicPt φ e x) (hk : k * e = d) :
    closedOrbitHomologyClass hx = k • closedOrbitHomologyClass he := by
  subst hk
  exact closedOrbitHomologyClass_const_mul he k

/-- The projection of the mapping torus to the base circle `ℝ / ℤ` sends the integral class of
the closed orbit through a point of period `d` to `d` times the circuit class of `ℝ / ℤ`: the
projection of the closed orbit is the `d`-fold cover `AddCircle d → ℝ / ℤ`. -/
@[simp]
theorem singularHomologyMap_proj_closedOrbitHomologyClass (hx : Function.IsPeriodicPt φ d x) :
    ContinuousMap.singularHomologyMap ℤ 1 ⟨proj φ, continuous_proj φ⟩
      (closedOrbitHomologyClass hx) = (d : ℤ) • AddCircle.fundamentalClass 1 := by
  have hd : (d : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := ⟨d, by simp⟩
  have hcomp : (⟨proj φ, continuous_proj φ⟩ : C(SmoothMappingTorus φ, UnitAddCircle)).comp
      ⟨closedOrbit φ hx, continuous_closedOrbit hx⟩ =
      ⟨AddCircle.coverMap hd, AddCircle.continuous_coverMap hd⟩ := by
    ext θ
    induction θ using QuotientAddGroup.induction_on with
    | H t => simp [closedOrbit_coe, proj_mk]
  rw [closedOrbitHomologyClass_def, ← ContinuousMap.singularHomologyMap_comp, hcomp,
    AddCircle.singularHomologyMap_coverMap_fundamentalClass hd d (by simp)]

/-- Repeated traversal multiplies the integral orbit-torus class. For `k > 0` the orbit
tori have the same image, while their parametrized classes retain the factor `k`. -/
theorem orbitTorusHomologyClass_const_mul (hx : Function.IsPeriodicPt φ d x)
    (k : ℕ) :
    orbitTorusHomologyClass (hx.const_mul k) = k • orbitTorusHomologyClass hx := by
  rw [orbitTorusHomologyClass_def, closedOrbitHomologyClass_const_mul hx k, map_nsmul,
    orbitTorusHomologyClass_def]

/-! ### Change of starting point -/

/-- Starting the closed orbit at `φ^[j] x` instead of `x` does not change its integral class:
the two parametrizations differ by a rotation of the period circle, which is homotopic to the
identity. -/
@[simp]
theorem closedOrbitHomologyClass_apply_iterate (hx : Function.IsPeriodicPt φ d x) (j : ℕ) :
    closedOrbitHomologyClass (hx.apply_iterate j) = closedOrbitHomologyClass hx := by
  have hcomp : (⟨closedOrbit φ (hx.apply_iterate j), continuous_closedOrbit _⟩ :
      C(AddCircle (d : ℝ), SmoothMappingTorus φ)) =
      (⟨closedOrbit φ hx, continuous_closedOrbit hx⟩ : C(AddCircle (d : ℝ), _)).comp
        (ContinuousMap.addRight ((j : ℝ) : AddCircle (d : ℝ))) := by
    ext θ
    exact closedOrbit_apply_iterate hx j θ
  rw [closedOrbitHomologyClass_def, hcomp, ContinuousMap.singularHomologyMap_comp,
    AddCircle.singularHomologyMap_addRight, closedOrbitHomologyClass_def]

/-- Starting the orbit torus at `φ^[j] x` instead of `x` does not change its integral class. -/
@[simp]
theorem orbitTorusHomologyClass_apply_iterate (hx : Function.IsPeriodicPt φ d x) (j : ℕ) :
    orbitTorusHomologyClass (hx.apply_iterate j) = orbitTorusHomologyClass hx := by
  rw [orbitTorusHomologyClass_def, closedOrbitHomologyClass_apply_iterate,
    orbitTorusHomologyClass_def]

/-! ### Conjugacies -/

section Map

variable {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {ψ : N ≃ₘ^n⟮J, J⟯ N} {g : M → N} (hgc : Continuous g) (hg : Function.Semiconj g φ ψ)

/-- The map of mapping tori induced by a continuous map `g` intertwining `φ` and `ψ` sends the
integral class of the closed orbit through `x` to that of the closed orbit through `g x`. -/
theorem singularHomologyMap_map_closedOrbitHomologyClass (hx : Function.IsPeriodicPt φ d x) :
    ContinuousMap.singularHomologyMap ℤ 1 ⟨map φ ψ g hg, continuous_map φ ψ g hg hgc⟩
      (closedOrbitHomologyClass hx) = closedOrbitHomologyClass (hx.map hg) := by
  have hcomp : (⟨map φ ψ g hg, continuous_map φ ψ g hg hgc⟩ :
      C(SmoothMappingTorus φ, SmoothMappingTorus ψ)).comp
        ⟨closedOrbit φ hx, continuous_closedOrbit hx⟩ =
      ⟨closedOrbit ψ (hx.map hg), continuous_closedOrbit _⟩ := by
    ext θ
    exact map_closedOrbit g hg hx θ
  rw [closedOrbitHomologyClass_def, ← ContinuousMap.singularHomologyMap_comp, hcomp,
    closedOrbitHomologyClass_def]

/-- The map `(s, [t, y]) ↦ (s, [t, g y])` induced by a continuous map `g` intertwining `φ` and
`ψ` sends the integral class of the orbit torus through `x` to that of the orbit torus through
`g x`. -/
theorem singularHomologyMap_prodMap_map_orbitTorusHomologyClass
    (hx : Function.IsPeriodicPt φ d x) :
    ContinuousMap.singularHomologyMap ℤ 2
        ((ContinuousMap.id UnitAddCircle).prodMap ⟨map φ ψ g hg, continuous_map φ ψ g hg hgc⟩)
        (orbitTorusHomologyClass hx) = orbitTorusHomologyClass (hx.map hg) := by
  rw [orbitTorusHomologyClass_def, TopCat.singularHomologyCrossBilinear_naturality_right,
    singularHomologyMap_map_closedOrbitHomologyClass hgc hg hx, orbitTorusHomologyClass_def]

end Map

/-! ### Iterates -/

section Iterate

variable (k : ℤ) (hx : Function.IsPeriodicPt (φ ^ k) d x)
  (hx' : Function.IsPeriodicPt φ (k.natAbs * d) x)

/-- For nonzero `k` and positive `d`, the iterate map `Y_(φ^k) → Y_φ` sends the integral class of
the closed orbit of `φ ^ k` through `x` to `k.sign` times the integral class of the closed orbit
of `φ` through `x`, of period `k.natAbs * d`: the parameter map is the rescaling
`[t] ↦ [k t]`, which reverses orientation exactly when `k` is negative. -/
theorem singularHomologyMap_iterateMap_closedOrbitHomologyClass [Fact (0 < (d : ℝ))]
    (hk : k ≠ 0) :
    ContinuousMap.singularHomologyMap ℤ 1 ⟨iterateMap φ k, continuous_iterateMap φ k⟩
      (closedOrbitHomologyClass hx) = k.sign • closedOrbitHomologyClass hx' := by
  have hd : (d : ℝ) ≠ 0 := (Fact.out : (0 : ℝ) < d).ne'
  have hkd : ((k.natAbs * d : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hk)) hd
  have hcomp : (⟨iterateMap φ k, continuous_iterateMap φ k⟩ :
      C(SmoothMappingTorus (φ ^ k), SmoothMappingTorus φ)).comp
        ⟨closedOrbit (φ ^ k) hx, continuous_closedOrbit hx⟩ =
      (⟨closedOrbit φ hx', continuous_closedOrbit hx'⟩ : C(_, SmoothMappingTorus φ)).comp
        ((AddCircle.homeomorphAddCircle _ _ hd hkd).toContinuousMap.comp
          ⟨fun θ : AddCircle (d : ℝ) ↦ k.sign • θ, continuous_zsmul _⟩) := by
    ext θ
    exact congrFun (iterateMap_comp_closedOrbit k hx hx' hd hkd) θ
  rw [closedOrbitHomologyClass_def, ← ContinuousMap.singularHomologyMap_comp, hcomp,
    ContinuousMap.singularHomologyMap_comp, ContinuousMap.singularHomologyMap_comp,
    AddCircle.singularHomologyMap_zsmul_fundamentalClass, map_zsmul,
    AddCircle.singularHomologyMap_homeomorphAddCircle_fundamentalClass, map_zsmul,
    closedOrbitHomologyClass_def]

/-- For nonzero `k` and positive `d`, the map `(s, y) ↦ (s, iterateMap φ k y)` sends the integral
class of the orbit torus of `φ ^ k` through `x` to `k.sign` times the integral class of the orbit
torus of `φ` through `x`, of period `k.natAbs * d`. -/
theorem singularHomologyMap_prodMap_iterateMap_orbitTorusHomologyClass [Fact (0 < (d : ℝ))]
    (hk : k ≠ 0) :
    ContinuousMap.singularHomologyMap ℤ 2
        ((ContinuousMap.id UnitAddCircle).prodMap ⟨iterateMap φ k, continuous_iterateMap φ k⟩)
        (orbitTorusHomologyClass hx) = k.sign • orbitTorusHomologyClass hx' := by
  rw [orbitTorusHomologyClass_def, TopCat.singularHomologyCrossBilinear_naturality_right,
    singularHomologyMap_iterateMap_closedOrbitHomologyClass k hx hx' hk, map_zsmul,
    orbitTorusHomologyClass_def]

end Iterate

/-! ### Differences of closed orbits -/

section Difference

open TauCeti.HurewiczOne

variable {y : M}

/-- The class of a closed orbit is the Hurewicz class of the loop `θ ↦ [θ d, x]`. -/
theorem closedOrbitHomologyClass_eq_loopClass (hx : Function.IsPeriodicPt φ d x) :
    closedOrbitHomologyClass hx = H₁AddEquivHomology ℤ _ (loopClass ℤ
      ((AddCircle.zsmulLoop (d : ℝ) 0 1).map (continuous_closedOrbit hx))) := by
  rw [closedOrbitHomologyClass_def, AddCircle.fundamentalClass_def,
    ContinuousMap.singularHomologyMap_loopClass]

/-- A loop `γ : ℝ/ℤ → Y_φ` of the form `t ↦ [t, x]` through a fixed point `x` of `φ` carries the
circuit class of `ℝ/ℤ` to the class of the closed orbit of period `1` through `x`. -/
theorem singularHomologyMap_fundamentalClass_of_apply_eq_mk
    (γ : C(UnitAddCircle, SmoothMappingTorus φ)) (hx : Function.IsPeriodicPt φ 1 x)
    (hγ : ∀ t : ℝ, γ t = mk φ t x) :
    ContinuousMap.singularHomologyMap ℤ 1 γ (AddCircle.fundamentalClass 1) =
      closedOrbitHomologyClass hx := by
  rw [AddCircle.fundamentalClass_def, ContinuousMap.singularHomologyMap_loopClass,
    closedOrbitHomologyClass_eq_loopClass]
  congr 1
  refine loopClass_eq_of_apply_eq _ _ fun t ↦ ?_
  simp only [Path.map_coe, Function.comp_apply, AddCircle.zsmulLoop_zero_apply_eq_coe,
    closedOrbit_coe, hγ]
  simp

/-- The inclusion of the fibre induces the same map on singular homology as its composite with
the monodromy. -/
@[simp]
theorem singularHomologyMap_fiberInclusion_singularHomologyMap (R : Type) [Ring R] (k : ℕ)
    (z : ((singularChains R).obj (TopCat.of M)).homology k) :
    ContinuousMap.singularHomologyMap R k (fiberInclusion φ)
        (ContinuousMap.singularHomologyMap R k ⟨φ, φ.continuous⟩ z) =
      ContinuousMap.singularHomologyMap R k (fiberInclusion φ) z := by
  rw [← ContinuousMap.singularHomologyMap_comp,
    ContinuousMap.singularHomologyMap_eq_of_homotopic R k homotopic_fiberInclusion_comp.symm]

/-- The square `(θ, s) ↦ [θ d, q s]` has the closed orbits through `y` and `x` as bottom and top
edges, and the images in the fibre of `q` and of `q' = φ^[d] ∘ q` as left and right edges, so the
chain of its boundary is a boundary. -/
private theorem pathChain_closedOrbit_add_sub_mem_boundaries₁ (hx : Function.IsPeriodicPt φ d x)
    (hy : Function.IsPeriodicPt φ d y) (q q' : Path y x) (hq : ∀ t, q' t = (⇑φ)^[d] (q t)) :
    pathChain ℤ ((AddCircle.zsmulLoop (d : ℝ) 0 1).map
          (continuous_closedOrbit hy)).toContinuousMap +
        pathChain ℤ (q'.map (fiberInclusion φ).continuous).toContinuousMap -
        pathChain ℤ (q.map (fiberInclusion φ).continuous).toContinuousMap -
        pathChain ℤ ((AddCircle.zsmulLoop (d : ℝ) 0 1).map
          (continuous_closedOrbit hx)).toContinuousMap ∈
      boundaries₁ ℤ (TopCat.of (SmoothMappingTorus φ)) := by
  let G : C(ℝ × ℝ, SmoothMappingTorus φ) :=
    ⟨fun z ↦ mk φ (z.1 * d) (q.extend z.2), (continuous_uncurry_mk φ).comp
      ((continuous_fst.mul continuous_const).prodMk (q.continuous_extend.comp continuous_snd))⟩
  have hG (z : ℝ × ℝ) : G z = mk φ (z.1 * d) (q.extend z.2) := rfl
  let s₁ := Path.segment ((0 : ℝ), (0 : ℝ)) (1, 0)
  let s₂ := Path.segment ((1 : ℝ), (0 : ℝ)) (1, 1)
  let s₃ := Path.segment ((0 : ℝ), (0 : ℝ)) (0, 1)
  let s₄ := Path.segment ((0 : ℝ), (1 : ℝ)) (1, 1)
  -- the two ways around the square are homotopic, since `ℝ × ℝ` is simply connected
  have hhom : Path.Homotopic ((s₁.trans s₂).map G.continuous) ((s₃.trans s₄).map G.continuous) :=
    (SimplyConnectedSpace.paths_homotopic _ _).map G
  rw [Path.map_trans, Path.map_trans] at hhom
  let Y := TopCat.of (SmoothMappingTorus φ)
  have h₁ := pathChain_add_sub_trans_mem_boundaries₁ ℤ (X := Y) (s₁.map G.continuous)
    (s₂.map G.continuous)
  have h₂ := pathChain_add_sub_trans_mem_boundaries₁ ℤ (X := Y) (s₃.map G.continuous)
    (s₄.map G.continuous)
  have h₃ := pathChain_sub_mem_boundaries₁_of_homotopy ℤ (X := Y) hhom.some
  -- the four edges
  have e₁ : (s₁.map G.continuous).toContinuousMap =
      ((AddCircle.zsmulLoop (d : ℝ) 0 1).map (continuous_closedOrbit hy)).toContinuousMap := by
    ext t
    simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply, s₁, Path.segment_apply,
      AffineMap.lineMap_apply_module, hG, AddCircle.zsmulLoop_zero_apply_eq_coe, closedOrbit_coe]
    norm_num [mul_comm]
  have e₂ : (s₂.map G.continuous).toContinuousMap =
      (q'.map (fiberInclusion φ).continuous).toContinuousMap := by
    ext t
    simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply, s₂, Path.segment_apply,
      AffineMap.lineMap_apply_module, hG, fiberInclusion_apply, hq, ← mk_add_natCast]
    norm_num
  have e₃ : (s₃.map G.continuous).toContinuousMap =
      (q.map (fiberInclusion φ).continuous).toContinuousMap := by
    ext t
    simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply, s₃, Path.segment_apply,
      AffineMap.lineMap_apply_module, hG, fiberInclusion_apply]
    norm_num
  have e₄ : (s₄.map G.continuous).toContinuousMap =
      ((AddCircle.zsmulLoop (d : ℝ) 0 1).map (continuous_closedOrbit hx)).toContinuousMap := by
    ext t
    simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply, s₄, Path.segment_apply,
      AffineMap.lineMap_apply_module, hG, AddCircle.zsmulLoop_zero_apply_eq_coe, closedOrbit_coe]
    norm_num [mul_comm]
  rw [e₁, e₂] at h₁
  rw [e₃, e₄] at h₂
  convert add_mem (sub_mem h₁ h₂) h₃ using 1
  abel

/-- **Two closed orbits of the same period differ by a loop in the fibre.** Let `x` and `y` be
points of period `d` and `q` a path from `y` to `x` in `M`; then `q' = φ^[d] ∘ q` is another such
path, and the class of the closed orbit through `x` minus that through `y` is the image under the
inclusion of the fibre of the class of the loop `q'` followed by `q` backwards. -/
theorem closedOrbitHomologyClass_sub_closedOrbitHomologyClass (hx : Function.IsPeriodicPt φ d x)
    (hy : Function.IsPeriodicPt φ d y) (q q' : Path y x) (hq : ∀ t, q' t = (⇑φ)^[d] (q t)) :
    closedOrbitHomologyClass hx - closedOrbitHomologyClass hy =
      ContinuousMap.singularHomologyMap ℤ 1 (fiberInclusion φ)
        (H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of M) (q'.trans q.symm))) := by
  rw [ContinuousMap.singularHomologyMap_loopClass, closedOrbitHomologyClass_eq_loopClass,
    closedOrbitHomologyClass_eq_loopClass, ← map_sub, Path.map_trans, ← Path.map_symm]
  congr 1
  rw [sub_eq_iff_eq_add, loopClass_def, loopClass_def, loopClass_def, ← map_add,
    H₁.mk_eq_mk_iff]
  let Y := TopCat.of (SmoothMappingTorus φ)
  have h₁ := pathChain_closedOrbit_add_sub_mem_boundaries₁ hx hy q q' hq
  have h₂ := pathChain_add_symm_mem_boundaries₁ ℤ (X := Y) (q.map (fiberInclusion φ).continuous)
  have h₃ := pathChain_add_sub_trans_mem_boundaries₁ ℤ (X := Y)
    (q'.map (fiberInclusion φ).continuous) (q.map (fiberInclusion φ).continuous).symm
  convert add_mem (sub_mem (neg_mem h₁) h₂) h₃ using 1
  simp only [Submodule.coe_add]
  abel

end Difference

end TauCeti.SmoothMappingTorus
