/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Lefschetz
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.Isotopy

/-!
# Orbit zeta functions of perturbations within a homotopy class

Let `f` be a continuous self-map of a manifold `M`, whose fixed points may be degenerate or not
isolated, so that it has no orbit zeta function. Its Lefschetz zeta function
`ζ_f = exp (∑_{n ≥ 1} L(fⁿ) tⁿ / n)` (`ContinuousMap.lefschetzZeta`) is defined from homology
alone, and it is a homotopy invariant (`ContinuousMap.lefschetzZeta_eq_of_homotopic`). So it can be
computed from any diffeomorphism `ψ` homotopic to `f` whose iterates have finitely many fixed
points, such as a Hamiltonian perturbation of an area-preserving surface map making its periodic
orbits nondegenerate: the univariate orbit zeta function of the mapping torus `Y_ψ` is `ζ_f`
exactly when the signed fixed-point count of every iterate `ψⁿ` is the Lefschetz number `L(fⁿ)`
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff_of_homotopic`).
The Lefschetz side depends on `f` only through its homotopy class, so it is the same for every
such perturbation `ψ`.
For a degree-one map `f` of a closed oriented surface, `ζ_f` is the homology determinant formula
`det (1 - t P) / (1 - t)²` with `P = f_*` on `H₁(M; k)`
(`TauCeti.SmoothMappingTorus.`
`mapRingHom_orbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv_iff_of_homotopic`).
A perturbation `ψ` with `ψ ∘ Φ₁ = φ` for a diffeotopy `Φ`, such as `ψ = φ ∘ Φ₁⁻¹` for the final
map `Φ₁` of a Hamiltonian isotopy, is homotopic to `φ`
(`TauCeti.Diffeotopy.continuousMap_homotopic_of_mul_final_eq`), so `f = φ` applies.

**The classes of the orbits.** The orbit zeta function of `ψ` before specialization is indexed by
`H₁(Y_ψ; ℤ)`. A continuous map `Y_ψ → Y_φ` of mapping tori lying over the circle preserves time
periods (`TauCeti.SmoothMappingTorus.timePeriodHom_singularHomologyMap_of_forall_proj_eq`), so it
carries the orbit zeta function of `ψ` to the orbit zeta function, in the Novikov completion of
`H₁(Y_φ; ℤ)` along the time period of `φ`, of the transported classes of the closed orbits of `ψ`,
with the same signs
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_singularHomologyMap_of_forall_proj_eq`). When
`ψ ∘ Φ₁ = φ`, the diffeomorphism `Y_φ ≃ Y_ψ` of mapping tori induced by `Φ`
(`TauCeti.SmoothMappingTorus.congrDiffeotopy`) lies over the circle, so its inverse is such a map
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_symm_congrDiffeotopy`). This puts the orbit zeta
functions of all perturbations of `φ` in one completed group ring.

## Main results

* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff_of_homotopic`:
  the univariate orbit zeta function of `ψ` is the Lefschetz zeta function of any map homotopic
  to `ψ` if and only if the Lefschetz fixed-point formula holds for the iterates of `ψ`.
* `TauCeti.SmoothMappingTorus.`
  `mapRingHom_orbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv_iff_of_homotopic`: the surface
  form, with the homology determinant formula of the homotopic map.
* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_symm_congrDiffeotopy`: the orbit zeta function
  of an isotopic perturbation `ψ` of `φ`, transported to `H₁(Y_φ; ℤ)`.
* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_symm_congrDiffeotopy_of_finite`: the same for
  finitely many closed orbits of `ψ`.

## References

* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, Lemma 3.1 (the homological zeta function of a degenerate map).
* S. Smale, *Differentiable dynamical systems*, Bull. Amer. Math. Soc. 73 (1967), 747–817 (the
  Lefschetz zeta function and its determinant formula).
-/

public section

noncomputable section

open Function Module
open scoped Manifold ContDiff PowerSeries

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

section Lefschetz

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {ψ : M ≃ₘ⟮I, I⟯ M}
  (hfin : ∀ n, 0 < n → (ptsOfPeriod ψ n).Finite) {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
  (k : Type) [Field k] [Algebra ℚ k]

include hfin hxd hd hmin hrep in
/-- **The orbit zeta function of a perturbation and the Lefschetz zeta function.** Let `ψ`
satisfy the hypotheses of `TauCeti.SmoothMappingTorus.hasSum_single_sign_det_div_orbitLog`, and let
`f` be a continuous map homotopic to `ψ`, such as a diffeomorphism of which `ψ` is an isotopic
perturbation. Over a field `k` of characteristic zero, the pushforward of the orbit zeta function
of the periodic orbits of `ψ` along the integral time period is the image at `t = e^1` of the
Lefschetz zeta function of `f` if and only if, for every `n ≥ 1`, the fixed points of `ψ^[n]`
counted with their signs `sgn det (1 - d(ψ^[n])_y)` add up to the Lefschetz number `L(fⁿ)`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff_of_homotopic {f : C(M, M)}
    (hf : (⟨ψ, ψ.continuous⟩ : C(M, M)).Homotopic f) :
    mapRingHom (RingHom.id k) (intTimePeriodHom ψ) (exists_period_rescale_intTimePeriodHom ψ)
        (orbitZeta k (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp) (f.lefschetzZeta k) ↔
    ∀ n, 0 < n → ((∑ᶠ y : {y : M // (⇑ψ)^[n] y = y}, (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑ψ)^[n] y)) : ℤ) : ℤ) : k) =
      (⟨f^[n], f.continuous.iterate n⟩ : C(M, M)).lefschetzNumber k := by
  simp_rw [← ContinuousMap.lefschetzZeta_eq_of_homotopic hf,
    ← ContinuousMap.lefschetzNumber_iterate_eq_of_homotopic hf]
  exact mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff hfin hxd hd hmin hrep k

end Lefschetz

section Surface

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [FiniteCWType M] {ψ : M ≃ₘ⟮I, I⟯ M}
  (hfin : ∀ n, 0 < n → (ptsOfPeriod ψ n).Finite) {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
  (o : HomologicalOrientation M E 2) (hE : finrank ℝ E = 2) (k : Type) [Field k] [Algebra ℚ k]

include hfin hxd hd hmin hrep in
/-- **The orbit zeta function of a perturbation and the homology determinant formula.** Let `M`
be a closed connected surface with a homological orientation, of finite CW type, let `ψ` be a
diffeomorphism of `M` satisfying the hypotheses of
`TauCeti.SmoothMappingTorus.hasSum_single_sign_det_div_orbitLog`, and let `f` be a continuous map
of degree one homotopic to `ψ`, such as an orientation-preserving diffeomorphism of which `ψ` is an
isotopic perturbation. Over a field `k` of characteristic zero, the pushforward of the orbit zeta
function of the periodic orbits of `ψ` along the integral time period is the image at `t = e^1` of
`det (1 - t P) / (1 - t)²`, with `P = f_*` on `H₁(M; k)`, if and only if, for every `n ≥ 1`, the
fixed points of `ψ^[n]` counted with their signs `sgn det (1 - d(ψ^[n])_y)` add up to the
Lefschetz number `L(fⁿ)`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv_iff_of_homotopic
    {f : C(M, M)} (hf : (⟨ψ, ψ.continuous⟩ : C(M, M)).Homotopic f) (hf₁ : o.degree o hE f = 1) :
    mapRingHom (RingHom.id k) (intTimePeriodHom ψ) (exists_period_rescale_intTimePeriodHom ψ)
        (orbitZeta k (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp)
        (((ContinuousMap.singularHomologyMap k 1 f).charpoly.reverse : k⟦X⟧) *
          ((1 - PowerSeries.X) ^ 2)⁻¹) ↔
    ∀ n, 0 < n → ((∑ᶠ y : {y : M // (⇑ψ)^[n] y = y}, (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑ψ)^[n] y)) : ℤ) : ℤ) : k) =
      (⟨f^[n], f.continuous.iterate n⟩ : C(M, M)).lefschetzNumber k := by
  rw [← o.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one hE k hf₁]
  exact mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff_of_homotopic
    hfin hxd hd hmin hrep k hf

end Surface

section Isotopy

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ ψ : M ≃ₘ⟮I, I⟯ M}

variable (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ)

/-- The inverse of the diffeomorphism `Y_φ ≃ Y_ψ` induced by a diffeotopy `Φ` with `ψ ∘ Φ₁ = φ`
preserves time periods, so it is an exponent map for the Novikov completions along the time
periods. -/
theorem exists_period_rescale_singularHomologyMap_symm_congrDiffeotopy :
    ∃ c > 0, ∀ h, timePeriodHom φ ((ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap).toAddMonoidHom h) =
        c * timePeriodHom ψ h :=
  exists_period_rescale_singularHomologyMap_of_forall_proj_eq _ fun _ ↦ by simp

/-- The inverse of the diffeomorphism `Y_φ ≃ Y_ψ` induced by a diffeotopy `Φ` with `ψ ∘ Φ₁ = φ`
lies over the circle, so it intertwines the integral time periods of `ψ` and `φ`. -/
theorem intTimePeriodHom_comp_singularHomologyMap_symm_congrDiffeotopy :
    (intTimePeriodHom φ).comp (ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap).toAddMonoidHom =
      intTimePeriodHom ψ :=
  AddMonoidHom.ext <| intTimePeriodHom_singularHomologyMap_of_forall_proj_eq _ fun _ ↦ by simp

/-- The class of a closed orbit of period `n` of `ψ`, carried to `H₁(Y_φ; ℤ)` by the inverse of the
diffeomorphism `Y_φ ≃ Y_ψ` induced by a diffeotopy `Φ` with `ψ ∘ Φ₁ = φ`, has integral time period
`n`. -/
theorem intTimePeriodHom_singularHomologyMap_symm_congrDiffeotopy_closedOrbitHomologyClass {n : ℕ}
    {x : M} (hx : IsPeriodicPt ψ n x) :
    intTimePeriodHom φ (ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
        (closedOrbitHomologyClass hx)) = n := by
  rw [← intTimePeriodHom_closedOrbitHomologyClass hx,
    ← intTimePeriodHom_comp_singularHomologyMap_symm_congrDiffeotopy Φ hΦ, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe]

/-- The class of a closed orbit of period `n` of `ψ`, carried to `H₁(Y_φ; ℤ)` by the inverse of the
diffeomorphism `Y_φ ≃ Y_ψ` induced by a diffeotopy `Φ` with `ψ ∘ Φ₁ = φ`, has time period `n`. -/
theorem timePeriodHom_singularHomologyMap_symm_congrDiffeotopy_closedOrbitHomologyClass {n : ℕ}
    {x : M} (hx : IsPeriodicPt ψ n x) :
    timePeriodHom φ (ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
        (closedOrbitHomologyClass hx)) = n := by
  rw [← intCast_intTimePeriodHom,
    intTimePeriodHom_singularHomologyMap_symm_congrDiffeotopy_closedOrbitHomologyClass Φ hΦ hx,
    Int.cast_natCast]

variable {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hfin : ∀ n, 0 < n → (ptsOfPeriod ψ n).Finite) (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i))
  (hd : ∀ i, 0 < d i) (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
  (K : Type*) [CommRing K] [Algebra ℚ K]

include hfin hd hrep in
/-- **The orbit zeta function of an isotopic perturbation in the homology of the original mapping
torus.** Let `ψ ∘ Φ₁ = φ` for a diffeotopy `Φ`, so that `Φ` induces a diffeomorphism
`F : Y_φ ≃ Y_ψ` over the circle, and let the points `x i`, one on each periodic orbit of `ψ`, have
positive periods `d i`, the positive iterates of `ψ` having finitely many fixed points. The
pushforward along `F⁻¹` of the orbit zeta function of the closed orbits of `ψ`, with any signs
`ε`, is the orbit zeta function of the transported classes `F⁻¹_* [γ_(x i)] ∈ H₁(Y_φ; ℤ)` in the
Novikov completion along the time period of `φ`. -/
theorem mapRingHom_orbitZeta_symm_congrDiffeotopy (ε : ι → ℕ → ℤ) :
    mapRingHom (RingHom.id K) (ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap).toAddMonoidHom
        (exists_period_rescale_singularHomologyMap_symm_congrDiffeotopy Φ hΦ)
        (orbitZeta K (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i)) ε) =
      orbitZeta K (timePeriodHom φ) (fun i ↦ ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
          (closedOrbitHomologyClass (hxd i))) ε :=
  mapRingHom_orbitZeta_singularHomologyMap_of_forall_proj_eq hfin hxd hd hrep K _
    (fun _ ↦ by simp) ε

include hd in
/-- **The orbit zeta function of finitely many closed orbits of an isotopic perturbation in the
homology of the original mapping torus.** Let `ψ ∘ Φ₁ = φ` for a diffeotopy `Φ`, so that `Φ`
induces a diffeomorphism `F : Y_φ ≃ Y_ψ` over the circle, and let `x i` be finitely many points of
positive periods `d i`. The pushforward along `F⁻¹` of the orbit zeta function of their closed
orbits, with any signs `ε`, is the orbit zeta function of the transported classes
`F⁻¹_* [γ_(x i)] ∈ H₁(Y_φ; ℤ)` in the Novikov completion along the time period of `φ`. -/
theorem mapRingHom_orbitZeta_symm_congrDiffeotopy_of_finite [Finite ι] (ε : ι → ℕ → ℤ) :
    mapRingHom (RingHom.id K) (ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap).toAddMonoidHom
        (exists_period_rescale_singularHomologyMap_symm_congrDiffeotopy Φ hΦ)
        (orbitZeta K (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i)) ε) =
      orbitZeta K (timePeriodHom φ) (fun i ↦ ContinuousMap.singularHomologyMap ℤ 1
        (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
          (closedOrbitHomologyClass (hxd i))) ε :=
  mapRingHom_orbitZeta _ _ _ (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
    (by simp [Filter.cofinite_eq_bot]) ε

end Isotopy

end TauCeti.SmoothMappingTorus
