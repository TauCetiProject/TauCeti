/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.TimeClass
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Homology
import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang

/-!
# Torsion labels of the closed orbits of a mapping torus

Let `φ` be a diffeomorphism of a manifold `M` and `Y_φ` its smooth mapping torus. The integral
classes of the closed orbits of the suspension flow of `Y_φ` live in `H₁(Y_φ; ℤ)`, which in general
has torsion. This file describes `H₁(Y_φ; ℤ)` through the monodromy, keeping its torsion, and
reads off the class of each closed orbit from a label in the coinvariants of the monodromy.

**The coinvariants of the monodromy.** By the Wang sequence, the kernel of the map
`H_m(M; k) → H_m(Y_φ; k)` induced by the inclusion of the fibre is the image of `1 - φ_*`
(`TauCeti.SmoothMappingTorus.ker_singularHomologyMap_fiberInclusion`). So the inclusion of the fibre
induces an injective map from the coinvariants `H_m(M; k) ⧸ (1 - φ_*)` of the monodromy
(`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap`,
`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap_injective`).

**Torsion labels.** Let `M` be path-connected and let `x₀` be a fixed point of `φ`. For a point `x`
of period `d`, choose a path `q` from `x₀` to `x`; then `q' = φ^[d] ∘ q` is another one. The
*torsion label* `τ_d(x)` of `x` (`TauCeti.SmoothMappingTorus.torsionLabel`) is the class in the
coinvariants of the loop `q` followed by `q'` backwards. It does not depend on `q`
(`TauCeti.SmoothMappingTorus.torsionLabel_eq_mk`): changing `q` changes the loop by a class
`(φ^[d])_* c - c`, which lies in the image of `1 - φ_*`. The class of the closed orbit through `x`
is

`[γ_x] = d [γ₀] - ι (τ_d x)`

(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap`), where
`[γ₀]` is the class of the closed orbit of period `1` through `x₀` and `ι` is the map induced by
the inclusion of the fibre. This comes from comparing the closed orbits through `x` and through
`x₀` along the square swept by `q`
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass`). Hence two
points of the same period have closed orbits of the same integral class exactly when they have the
same torsion label (`TauCeti.SmoothMappingTorus.torsionLabel_eq_torsionLabel_iff`).

**The first homology of the mapping torus.** For a smooth `φ` of a finite-dimensional
path-connected manifold with a fixed point `x₀`, the map `(c, n) ↦ n [γ₀] - ι c` is an isomorphism

`H₁(M; ℤ) ⧸ (1 - φ_*) × ℤ ≃ H₁(Y_φ; ℤ)`

(`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv`): its second coordinate is the time
period `∫ dt`, and surjectivity is the Wang sequence again, through which the classes of time
period zero are those coming from the fibre
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff_mem_range`). It sends the torsion label
and the period of a periodic point to the class of its closed orbit
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_coinvariantsPeriodClassHom`), so its
inverse reads off both from the class
(`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv_symm_closedOrbitHomologyClass`). For a
linear map of a torus the coinvariants are `ℤⁱ ⧸ (1 - A) ℤⁱ`, computed in
`TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorsionLabel.Torus`.

## Main definitions

* `TauCeti.SmoothMappingTorus.fiberCoinvariantsMap`: the map `H_m(M; k) ⧸ (1 - φ_*) → H_m(Y_φ; k)`
  induced by the inclusion of the fibre.
* `TauCeti.SmoothMappingTorus.torsionLabel`: the torsion label `τ_d(x)` of a point of period `d`,
  relative to a fixed point `x₀`.
* `TauCeti.SmoothMappingTorus.coinvariantsPeriodClassHom`,
  `TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv`: the isomorphism
  `H₁(M; ℤ) ⧸ (1 - φ_*) × ℤ ≃ H₁(Y_φ; ℤ)`, `(c, n) ↦ n [γ₀] - ι c`.

## Main results

* `TauCeti.SmoothMappingTorus.ker_singularHomologyMap_fiberInclusion`: the kernel of the inclusion
  of the fibre on homology is the image of `1 - φ_*`.
* `TauCeti.SmoothMappingTorus.fiberCoinvariantsMap_injective`: the coinvariants of the monodromy
  inject into the homology of the mapping torus.
* `TauCeti.SmoothMappingTorus.torsionLabel_eq_mk`: the torsion label is computed by any path from
  `x₀` to `x`.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap`:
  `[γ_x] = d [γ₀] - ι (τ_d x)`.
* `TauCeti.SmoothMappingTorus.torsionLabel_eq_torsionLabel_iff`: points of the same period have the
  same torsion label exactly when their closed orbits have the same integral class.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_coinvariantsPeriodClassHom`: the class of
  a closed orbit is the class of its torsion label and its period.
* `TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv_symm_closedOrbitHomologyClass`: the
  torsion label and the period of a closed orbit are read off from its class.

## References

* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, §3.
* A. Hatcher, *Algebraic Topology*, Example 2.48 (the Wang sequence of a mapping torus) and
  Theorem 2A.1 (the Hurewicz theorem in degree one).
-/

public noncomputable section

open TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

/-! ### The coinvariants of the monodromy -/

section FiberInclusion

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  (φ : M ≃ₘ^n⟮I, I⟯ M) (k : Type) [CommRing k] (m : ℕ)

/-- `1 - φ_*⁻¹` and `1 - φ_*` have the same image, since `1 - φ_*⁻¹ = -(1 - φ_*) φ_*⁻¹`. -/
private theorem range_id_sub_singularHomologyMap_symm :
    LinearMap.range (LinearMap.id -
        ContinuousMap.singularHomologyMap k m φ.toHomeomorph.symm.toContinuousMap) =
      LinearMap.range
        (LinearMap.id - ContinuousMap.singularHomologyMap k m φ.toHomeomorph.toContinuousMap) := by
  set f := ContinuousMap.singularHomologyMap k m φ.toHomeomorph.toContinuousMap
  set g := ContinuousMap.singularHomologyMap k m φ.toHomeomorph.symm.toContinuousMap
  have hgf (z) : g (f z) = z := φ.toHomeomorph.singularHomologyMap_symm_apply_apply z
  have hfg (z) : f (g z) = z := φ.toHomeomorph.singularHomologyMap_apply_symm_apply z
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨-g z, by simp [hfg, neg_add_eq_sub]⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨-f z, by simp [hgf, neg_add_eq_sub]⟩

/-- **The kernel of the inclusion of the fibre.** By the Wang sequence, the kernel of the map
`H_m(M; k) → H_m(Y_φ; k)` induced by the inclusion of the fibre is the image of `1 - φ_*`. -/
theorem ker_singularHomologyMap_fiberInclusion :
    LinearMap.ker (ContinuousMap.singularHomologyMap k m (fiberInclusion φ)) =
      LinearMap.range
        (LinearMap.id - ContinuousMap.singularHomologyMap k m ⟨φ, φ.continuous⟩) := by
  set e := homeomorphMappingTorus φ
  have hinj : Function.Injective (ContinuousMap.singularHomologyMap k m ⟨e, e.continuous⟩) :=
    Function.LeftInverse.injective e.singularHomologyMap_symm_apply_apply
  -- through `Y_φ ≃ₜ T_(φ⁻¹)`, the inclusion of the fibre is the fibre inclusion of `T_(φ⁻¹)`
  have hker : LinearMap.ker (ContinuousMap.singularHomologyMap k m (fiberInclusion φ)) =
      LinearMap.ker (HomologicalComplex.homologyMap
        (MappingTorus.fibreInclusionChainMap φ.toHomeomorph.symm (ModuleCat.of k k)) m).hom := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_ker,
      ← singularHomologyMap_homeomorphMappingTorus_fiberInclusion φ k m z,
      ← map_zero (ContinuousMap.singularHomologyMap k m ⟨e, e.continuous⟩), hinj.eq_iff]
  rw [hker, MappingTorus.ker_homologyMap_fibreInclusionChainMap, MappingTorus.monodromyChainMap_def]
  -- `ContinuousMap.singularHomologyMap` is by definition (an `abbrev`) the homology map of the
  -- singular chain functor, so this is the comparison of the images of `1 - φ_*⁻¹` and `1 - φ_*`.
  exact range_id_sub_singularHomologyMap_symm φ k m

/-- The map from the coinvariants `H_m(M; k) ⧸ (1 - φ_*)` of the monodromy to `H_m(Y_φ; k)`
induced by the inclusion of the fibre. It is well defined because the inclusion of the fibre is
homotopic to its composite with `φ`, and it is injective
(`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap_injective`). -/
def fiberCoinvariantsMap :
    (((singularChains k).obj (TopCat.of M)).homology m ⧸ LinearMap.range
        (LinearMap.id - ContinuousMap.singularHomologyMap k m ⟨φ, φ.continuous⟩)) →ₗ[k]
      ((singularChains k).obj (TopCat.of (SmoothMappingTorus φ))).homology m :=
  Submodule.liftQ _ (ContinuousMap.singularHomologyMap k m (fiberInclusion φ))
    (ker_singularHomologyMap_fiberInclusion φ k m).ge

@[simp]
theorem fiberCoinvariantsMap_mk (z : ((singularChains k).obj (TopCat.of M)).homology m) :
    fiberCoinvariantsMap φ k m (Submodule.Quotient.mk z) =
      ContinuousMap.singularHomologyMap k m (fiberInclusion φ) z :=
  (rfl)

/-- **The coinvariants of the monodromy inject into the homology of the mapping torus.** -/
theorem fiberCoinvariantsMap_injective : Function.Injective (fiberCoinvariantsMap φ k m) := by
  rw [← LinearMap.ker_eq_bot, fiberCoinvariantsMap]
  exact Submodule.ker_liftQ_eq_bot' _ _ (ker_singularHomologyMap_fiberInclusion φ k m).symm

end FiberInclusion

/-! ### Torsion labels -/

section TorsionLabel

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {φ : M ≃ₘ^n⟮I, I⟯ M} {d : ℕ} {x₀ x : M}

/-- The class of the loop `q` followed by `q' = φ^[d] ∘ q` backwards, for a path `q` from a fixed
point `x₀` to a point `x` of period `d`, is sent by the inclusion of the fibre to the class of the
closed orbit of period `d` through `x₀` minus that of the closed orbit through `x`. -/
private theorem singularHomologyMap_fiberInclusion_loopClass_trans_symm
    (hx₀ : Function.IsFixedPt φ x₀) (hx : Function.IsPeriodicPt φ d x) (q q' : Path x₀ x)
    (hq : ∀ t, q' t = (⇑φ)^[d] (q t)) :
    ContinuousMap.singularHomologyMap ℤ 1 (fiberInclusion φ)
        (H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of M) (q.trans q'.symm))) =
      closedOrbitHomologyClass (hx₀.isPeriodicPt d) - closedOrbitHomologyClass hx := by
  rw [← neg_sub, closedOrbitHomologyClass_sub_closedOrbitHomologyClass hx _ q q' hq, ← map_neg,
    ← map_neg, ← loopClass_symm, Path.trans_symm, Path.symm_symm]

variable (φ) in
/-- **The torsion label** of a point `x` of period `d` of `φ`, relative to a fixed point `x₀`, in a
path-connected manifold: the class in the coinvariants `H₁(M; ℤ) ⧸ (1 - φ_*)` of the loop `q`
followed by `φ^[d] ∘ q` backwards, for a path `q` from `x₀` to `x`. It does not depend on the path
(`TauCeti.SmoothMappingTorus.torsionLabel_eq_mk`), and it determines the class of the closed orbit
through `x`
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap`). -/
def torsionLabel [PathConnectedSpace M] (hx₀ : Function.IsFixedPt φ x₀)
    (hx : Function.IsPeriodicPt φ d x) :
    ((singularChains ℤ).obj (TopCat.of M)).homology 1 ⧸ LinearMap.range
      (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩) :=
  Submodule.Quotient.mk (H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of M)
    ((PathConnectedSpace.somePath x₀ x).trans
      (((PathConnectedSpace.somePath x₀ x).map (φ.continuous.iterate d)).cast
        (hx₀.iterate d).symm hx.symm).symm)))

/-- **The torsion label is computed by any path.** For every path `q` from the fixed point `x₀` to
the point `x` of period `d`, with `q' = φ^[d] ∘ q`, the torsion label of `x` is the class of the
loop `q` followed by `q'` backwards. -/
theorem torsionLabel_eq_mk [PathConnectedSpace M] (hx₀ : Function.IsFixedPt φ x₀)
    (hx : Function.IsPeriodicPt φ d x)
    (q q' : Path x₀ x) (hq : ∀ t, q' t = (⇑φ)^[d] (q t)) :
    torsionLabel φ hx₀ hx =
      Submodule.Quotient.mk (H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of M)
        (q.trans q'.symm))) := by
  -- both classes are sent by the injective map `ι` to `[γ_x₀] - [γ_x]`
  apply fiberCoinvariantsMap_injective φ ℤ 1
  rw [torsionLabel, fiberCoinvariantsMap_mk, fiberCoinvariantsMap_mk,
    singularHomologyMap_fiberInclusion_loopClass_trans_symm hx₀ hx q q' hq,
    singularHomologyMap_fiberInclusion_loopClass_trans_symm hx₀ hx _ _ fun _ ↦ rfl]

/-- **The class of a closed orbit through its torsion label.** For a fixed point `x₀` and a point
`x` of period `d` of `φ`, the class of the closed orbit through `x` is `d` times the class `[γ₀]`
of the closed orbit of period `1` through `x₀`, minus the image of the torsion label `τ_d x` under
the inclusion of the fibre: `[γ_x] = d [γ₀] - ι (τ_d x)`. -/
theorem closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap [PathConnectedSpace M]
    (hx₀ : Function.IsFixedPt φ x₀) (hx : Function.IsPeriodicPt φ d x) :
    closedOrbitHomologyClass hx = d • closedOrbitHomologyClass (hx₀.isPeriodicPt 1) -
      fiberCoinvariantsMap φ ℤ 1 (torsionLabel φ hx₀ hx) := by
  rw [torsionLabel, fiberCoinvariantsMap_mk,
    singularHomologyMap_fiberInclusion_loopClass_trans_symm hx₀ hx _ _ fun _ ↦ rfl,
    ← closedOrbitHomologyClass_eq_nsmul (hx₀.isPeriodicPt d) (hx₀.isPeriodicPt 1) (mul_one d)]
  abel

/-- **Closed orbits with the same torsion label.** Two points of period `d` have the same torsion
label exactly when their closed orbits have the same integral class in `H₁(Y_φ; ℤ)`. -/
theorem torsionLabel_eq_torsionLabel_iff [PathConnectedSpace M] (hx₀ : Function.IsFixedPt φ x₀)
    {x' : M} (hx : Function.IsPeriodicPt φ d x) (hx' : Function.IsPeriodicPt φ d x') :
    torsionLabel φ hx₀ hx = torsionLabel φ hx₀ hx' ↔
      closedOrbitHomologyClass hx = closedOrbitHomologyClass hx' := by
  rw [closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap hx₀ hx,
    closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap hx₀ hx', sub_right_inj,
    (fiberCoinvariantsMap_injective φ ℤ 1).eq_iff]

variable (φ) in
/-- **The class of a torsion label and a period.** For a fixed point `x₀` of `φ`, the map
`H₁(M; ℤ) ⧸ (1 - φ_*) × ℤ → H₁(Y_φ; ℤ)` sending `(c, n)` to `n [γ₀] - ι c`, where `[γ₀]` is the
class of the closed orbit of period `1` through `x₀` and `ι` is induced by the inclusion of the
fibre (`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap`). It sends the torsion label and the period
of a periodic point to the class of its closed orbit
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_coinvariantsPeriodClassHom`), and it is an
isomorphism when `M` is path-connected
(`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv`). -/
def coinvariantsPeriodClassHom (hx₀ : Function.IsFixedPt φ x₀) :
    (((singularChains ℤ).obj (TopCat.of M)).homology 1 ⧸ LinearMap.range
        (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩)) × ℤ →+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  (zmultiplesHom _ (closedOrbitHomologyClass (hx₀.isPeriodicPt 1))).comp (AddMonoidHom.snd _ ℤ) -
    (fiberCoinvariantsMap φ ℤ 1).toAddMonoidHom.comp (AddMonoidHom.fst _ ℤ)

@[simp]
theorem coinvariantsPeriodClassHom_apply (hx₀ : Function.IsFixedPt φ x₀)
    (c : ((singularChains ℤ).obj (TopCat.of M)).homology 1 ⧸ LinearMap.range
      (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩)) (n : ℤ) :
    coinvariantsPeriodClassHom φ hx₀ (c, n) =
      n • closedOrbitHomologyClass (hx₀.isPeriodicPt 1) - fiberCoinvariantsMap φ ℤ 1 c :=
  (rfl)

/-- **The class of a closed orbit from its torsion label and its period.** For a fixed point `x₀`
and a point `x` of period `d` of `φ`, the class of the closed orbit through `x` in `H₁(Y_φ; ℤ)` is
the class `d [γ₀] - ι (τ_d x)` of its torsion label and its period. -/
theorem closedOrbitHomologyClass_eq_coinvariantsPeriodClassHom [PathConnectedSpace M]
    (hx₀ : Function.IsFixedPt φ x₀) (hx : Function.IsPeriodicPt φ d x) :
    closedOrbitHomologyClass hx = coinvariantsPeriodClassHom φ hx₀ (torsionLabel φ hx₀ hx, d) := by
  rw [closedOrbitHomologyClass_eq_nsmul_sub_fiberCoinvariantsMap hx₀ hx,
    coinvariantsPeriodClassHom_apply, natCast_zsmul]

end TorsionLabel

/-! ### The first homology of the mapping torus -/

section PeriodClass

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {x₀ : M}

/-- The classes of `H₁(Y_φ; ℤ)` coming from the coinvariants of the monodromy through the
inclusion of the fibre have integral time period `0`. -/
@[simp]
theorem intTimePeriodHom_fiberCoinvariantsMap
    (c : ((singularChains ℤ).obj (TopCat.of M)).homology 1 ⧸ LinearMap.range
      (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩)) :
    intTimePeriodHom φ (fiberCoinvariantsMap φ ℤ 1 c) = 0 := by
  induction c using Submodule.Quotient.induction_on with
  | H z => rw [fiberCoinvariantsMap_mk, intTimePeriodHom_singularHomologyMap_fiberInclusion]

/-- The class of a torsion label `c` and a period `n` has integral time period `n`. -/
@[simp]
theorem intTimePeriodHom_coinvariantsPeriodClassHom (hx₀ : Function.IsFixedPt φ x₀)
    (a : (((singularChains ℤ).obj (TopCat.of M)).homology 1 ⧸ LinearMap.range
      (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩)) × ℤ) :
    intTimePeriodHom φ (coinvariantsPeriodClassHom φ hx₀ a) = a.2 := by
  obtain ⟨c, n⟩ := a
  simp [intTimePeriodHom_closedOrbitHomologyClass]

/-- The map `(c, n) ↦ n [γ₀] - ι c` is injective: the period is read off from the time period, and
the inclusion of the fibre is injective on the coinvariants
(`TauCeti.SmoothMappingTorus.fiberCoinvariantsMap_injective`). -/
theorem coinvariantsPeriodClassHom_injective (hx₀ : Function.IsFixedPt φ x₀) :
    Function.Injective (coinvariantsPeriodClassHom φ hx₀) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, n⟩ h
  obtain rfl : n = 0 := by
    simpa [h] using (intTimePeriodHom_coinvariantsPeriodClassHom hx₀ (c, n)).symm
  rw [coinvariantsPeriodClassHom_apply, zero_smul, zero_sub, neg_eq_zero,
    ← map_zero (fiberCoinvariantsMap φ ℤ 1)] at h
  rw [fiberCoinvariantsMap_injective φ ℤ 1 h, Prod.mk_zero_zero]

/-- The map `(c, n) ↦ n [γ₀] - ι c` is surjective when `M` is path-connected: a class `h` differs
from `N(h) [γ₀]` by a class of time period zero, which comes from the fibre
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff_mem_range`). -/
theorem coinvariantsPeriodClassHom_surjective [PathConnectedSpace M]
    (hx₀ : Function.IsFixedPt φ x₀) :
    Function.Surjective (coinvariantsPeriodClassHom φ hx₀) := by
  intro h
  set g₀ := closedOrbitHomologyClass (hx₀.isPeriodicPt 1)
  obtain ⟨z, hz⟩ := (intTimePeriodHom_eq_zero_iff_mem_range φ
    (h - intTimePeriodHom φ h • g₀)).1 (by simp [g₀, intTimePeriodHom_closedOrbitHomologyClass])
  refine ⟨(Submodule.Quotient.mk (-z), intTimePeriodHom φ h), ?_⟩
  rw [coinvariantsPeriodClassHom_apply, Submodule.Quotient.mk_neg, map_neg, fiberCoinvariantsMap_mk,
    sub_neg_eq_add, hz]
  abel

variable (φ) in
/-- **The first homology of a mapping torus.** For a fixed point `x₀` of a diffeomorphism `φ` of a
path-connected manifold `M`, the isomorphism `H₁(M; ℤ) ⧸ (1 - φ_*) × ℤ ≃ H₁(Y_φ; ℤ)`,
`(c, n) ↦ n [γ₀] - ι c` (`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassHom`). -/
def coinvariantsPeriodClassEquiv [PathConnectedSpace M] (hx₀ : Function.IsFixedPt φ x₀) :
    (((singularChains ℤ).obj (TopCat.of M)).homology 1 ⧸ LinearMap.range
        (LinearMap.id - ContinuousMap.singularHomologyMap ℤ 1 ⟨φ, φ.continuous⟩)) × ℤ ≃+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  AddEquiv.ofBijective (coinvariantsPeriodClassHom φ hx₀)
    ⟨coinvariantsPeriodClassHom_injective hx₀, coinvariantsPeriodClassHom_surjective hx₀⟩

@[simp]
theorem coe_coinvariantsPeriodClassEquiv [PathConnectedSpace M] (hx₀ : Function.IsFixedPt φ x₀) :
    ⇑(coinvariantsPeriodClassEquiv φ hx₀) = coinvariantsPeriodClassHom φ hx₀ :=
  (rfl)

/-- The period coordinate of a class of `H₁(Y_φ; ℤ)` in
`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv` is its time period. -/
@[simp]
theorem snd_coinvariantsPeriodClassEquiv_symm_apply [PathConnectedSpace M]
    (hx₀ : Function.IsFixedPt φ x₀)
    (h : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    ((coinvariantsPeriodClassEquiv φ hx₀).symm h).2 = intTimePeriodHom φ h := by
  conv_rhs => rw [← (coinvariantsPeriodClassEquiv φ hx₀).apply_symm_apply h]
  rw [coe_coinvariantsPeriodClassEquiv, intTimePeriodHom_coinvariantsPeriodClassHom]

/-- **The torsion label and the period of a closed orbit from its class.** The inverse of
`TauCeti.SmoothMappingTorus.coinvariantsPeriodClassEquiv` sends the class of the closed orbit
through a point `x` of period `d` to its torsion label and its period. -/
@[simp]
theorem coinvariantsPeriodClassEquiv_symm_closedOrbitHomologyClass [PathConnectedSpace M] {d : ℕ}
    {x : M} (hx₀ : Function.IsFixedPt φ x₀) (hx : Function.IsPeriodicPt φ d x) :
    (coinvariantsPeriodClassEquiv φ hx₀).symm (closedOrbitHomologyClass hx) =
      (torsionLabel φ hx₀ hx, (d : ℤ)) := by
  rw [AddEquiv.symm_apply_eq, coe_coinvariantsPeriodClassEquiv,
    closedOrbitHomologyClass_eq_coinvariantsPeriodClassHom hx₀ hx]

end PeriodClass

end TauCeti.SmoothMappingTorus
