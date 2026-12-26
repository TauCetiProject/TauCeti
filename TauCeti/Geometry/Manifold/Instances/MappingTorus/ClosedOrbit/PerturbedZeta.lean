/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.IsotopyInvariance
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.Dynamics.PeriodicPts.PeriodicPair
import TauCeti.RingTheory.NovikovSeries.OrbitZeta.Restrict

/-!
# The orbit zeta function of a degenerate map, through its perturbations

Let `φ` be a diffeomorphism of a compact boundaryless manifold `M`, possibly with degenerate or
non-isolated periodic points, so that the product over its primitive periodic orbits that defines
an orbit zeta function is not available. Suppose that for every period cutoff `C` it has a
perturbation `ψ ∘ Φ₁ = φ` in its isotopy class, `Φ` a diffeotopy, whose periodic points of period
at most `C` are nondegenerate; on a compact surface with a symplectic form preserved by `φ`,
Hamiltonian perturbations are such
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_mul_final_eq_isNondegenerateUpToPeriod`). The
diffeomorphism `F : Y_φ ≃ Y_ψ` of mapping tori induced by `Φ`
(`TauCeti.SmoothMappingTorus.congrDiffeotopy`) carries the orbit zeta function of the orbits of
`ψ` of period at most `C` to the Novikov completion of `H₁(Y_φ; ℤ)` along the time period of `φ`.
Two such perturbations give series that agree in every period at most `C`
(`TauCeti.SmoothMappingTorus.`
`orbitZeta_symm_congrDiffeotopy_sub_orbitZeta_symm_congrDiffeotopy_mem_periodFiltration`), and
the orbits of period above `C` contribute only in periods above `C`
(`TauCeti.NovikovSeries.orbitZeta_sub_orbitZeta_comp_mem_periodFiltration`). So, as `C` grows,
these series form a Cauchy sequence in the period topology, which is complete.

Its limit is the **orbit zeta function of `φ` through its perturbations**
(`TauCeti.SmoothMappingTorus.perturbedOrbitZeta`), a series indexed by `H₁(Y_φ; ℤ)` that depends on
`φ` alone. It is determined by its defining property
(`TauCeti.SmoothMappingTorus.perturbedOrbitZeta_sub_orbitZeta_mem_periodFiltration`,
`TauCeti.SmoothMappingTorus.eq_perturbedOrbitZeta_of_forall_sub_orbitZeta_mem_periodFiltration`):
for every perturbation `ψ` nondegenerate up to `C` and any choice of one point on each periodic
orbit of `ψ`, it agrees in every period at most `C` with the transported orbit zeta function of the
orbits of `ψ` of period at most `C`; in particular its coefficient at a class `g` of time period at
most `C` is the coefficient at `g` of that series
(`TauCeti.SmoothMappingTorus.coeff_perturbedOrbitZeta`). No product over the periodic orbits of
`φ` enters, every class of `H₁(Y_φ; ℤ)` is kept apart, torsion classes and classes in the kernel of
the time period included, and no condition on `φ` beyond the existence of the perturbations is
imposed.

When the perturbations do not exist the definition returns a junk value, and the theorems assume
them.

## Main definitions

* `TauCeti.SmoothMappingTorus.perturbedOrbitZeta K φ`: the limit, in the Novikov completion of
  `H₁(Y_φ; ℤ)` with coefficients in a `ℚ`-algebra `K`, of the transported orbit zeta functions of
  the perturbations of `φ` nondegenerate up to growing period cutoffs.

## Main results

* `TauCeti.SmoothMappingTorus.perturbedOrbitZeta_sub_orbitZeta_mem_periodFiltration`: the series
  agrees with the transported orbit zeta function of every perturbation nondegenerate up to `C`,
  in every period at most `C`.
* `TauCeti.SmoothMappingTorus.eq_perturbedOrbitZeta_of_forall_sub_orbitZeta_mem_periodFiltration`:
  it is the only series with this property.
* `TauCeti.SmoothMappingTorus.coeff_perturbedOrbitZeta`: its coefficients are those of the
  perturbations.

## References

* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, §3 (the zeta function of a degenerate symplectic map, through its perturbations).
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {φ ψ : M ≃ₘ⟮I, I⟯ M} (K : Type*) [CommRing K] [Algebra ℚ K]

/-- The orbit zeta function of the periodic orbits of period at most `C` of a perturbation
`ψ ∘ Φ₁ = φ`, through the points `x i` of periods `d i`, transported to `H₁(Y_φ; ℤ)`. -/
private abbrev cutoffZeta (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ) {ι : Type*} {x : ι → M}
    {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (C : ℕ) :
    NovikovSeries K (((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1)
      (timePeriodHom φ) :=
  orbitZeta K (timePeriodHom φ) (fun i : {i // d i ≤ C} ↦ ContinuousMap.singularHomologyMap ℤ 1
      (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
        (closedOrbitHomologyClass (hxd i)))
    (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
      fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))

omit [I.Boundaryless] in
/-- For a perturbation nondegenerate up to `C'`, the orbits of period above `C ≤ C'` contribute
only in periods above `C`. -/
private theorem cutoffZeta_sub_cutoffZeta_mem_periodFiltration (Φ : Diffeotopy I ∞ M)
    (hΦ : ψ * Φ.final = φ) {ι : Type*} {x : ι → M} {d : ι → ℕ}
    (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y) {C C' : ℕ} (hC : C ≤ C')
    (hnd : IsNondegenerateUpToPeriod I ψ C') :
    cutoffZeta K Φ hΦ hxd C' - cutoffZeta K Φ hΦ hxd C ∈
      periodFiltration K (timePeriodHom φ) (C + 1) := by
  have : Finite {i // d i ≤ C'} := (finite_setOf_le_of_finite_ptsOfPeriod
    (fun _ hm hmC ↦ hnd.finite_ptsOfPeriod ψ.continuous hm hmC) (injective_of_existsUnique_iterate
      (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep) hxd hd).to_subtype
  refine orbitZeta_sub_orbitZeta_comp_mem_periodFiltration
    (e := fun i : {i // d i ≤ C} ↦ (⟨i.val, i.property.trans hC⟩ : {i // d i ≤ C'}))
    (fun i ↦ by
      rw [timePeriodHom_singularHomologyMap_symm_congrDiffeotopy_closedOrbitHomologyClass]
      exact_mod_cast hd i)
    (by simp [Filter.cofinite_eq_bot]) (fun i j h ↦ Subtype.ext (congrArg Subtype.val h :)) ?_ _
  -- An orbit of period at most `C'` but not at most `C` has period at least `C + 1`.
  intro i hi
  rw [timePeriodHom_singularHomologyMap_symm_congrDiffeotopy_closedOrbitHomologyClass]
  have : C < d i.val := lt_of_not_ge fun h ↦ hi ⟨⟨i.val, h⟩, rfl⟩
  exact_mod_cast this

/-- A perturbation of `φ` nondegenerate up to the period `C`, when there is one. -/
private def IsPerturbation (φ : M ≃ₘ⟮I, I⟯ M) (C : ℕ) : Prop :=
  ∃ (ψ : M ≃ₘ⟮I, I⟯ M) (Φ : Diffeotopy I ∞ M), ψ * Φ.final = φ ∧ IsNondegenerateUpToPeriod I ψ C

namespace IsPerturbation

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

variable {C : ℕ}

/-- The chosen perturbation `ψ` of `φ` nondegenerate up to `C`. -/
private def perturbation (h : IsPerturbation φ C) : M ≃ₘ⟮I, I⟯ M := h.choose

/-- The diffeotopy `Φ` with `ψ ∘ Φ₁ = φ` of the chosen perturbation `ψ`. -/
private def diffeotopy (h : IsPerturbation φ C) : Diffeotopy I ∞ M := h.choose_spec.choose

private theorem mul_final_eq (h : IsPerturbation φ C) :
    h.perturbation * h.diffeotopy.final = φ :=
  h.choose_spec.choose_spec.1

private theorem isNondegenerateUpToPeriod (h : IsPerturbation φ C) :
    IsNondegenerateUpToPeriod I h.perturbation C :=
  h.choose_spec.choose_spec.2

/-- The chosen point on each periodic orbit of the chosen perturbation. -/
private def rep (h : IsPerturbation φ C) :
    Set.range (fun y : periodicPts h.perturbation ↦ periodicOrbit h.perturbation y) → M :=
  (exists_forall_mem_periodicPts_existsUnique_iterate_eq h.perturbation).choose

private theorem rep_mem_periodicPts (h : IsPerturbation φ C) (o : _) :
    h.rep o ∈ periodicPts h.perturbation :=
  (exists_forall_mem_periodicPts_existsUnique_iterate_eq h.perturbation).choose_spec.1 o

private theorem existsUnique_iterate_rep_eq (h : IsPerturbation φ C) :
    ∀ y ∈ periodicPts h.perturbation, ∃! o, ∃ j, (⇑h.perturbation)^[j] (h.rep o) = y :=
  (exists_forall_mem_periodicPts_existsUnique_iterate_eq h.perturbation).choose_spec.2

private theorem isPeriodicPt_rep (h : IsPerturbation φ C) (o : _) :
    IsPeriodicPt h.perturbation (minimalPeriod h.perturbation (h.rep o)) (h.rep o) :=
  isPeriodicPt_minimalPeriod _ _

private theorem minimalPeriod_rep_pos (h : IsPerturbation φ C) (o : _) :
    0 < minimalPeriod h.perturbation (h.rep o) :=
  minimalPeriod_pos_of_mem_periodicPts (h.rep_mem_periodicPts o)

end IsPerturbation

open scoped Classical in
/-- The transported orbit zeta function of the orbits of period at most `C` of a chosen perturbation
of `φ` nondegenerate up to `C`, with one chosen point on each periodic orbit, or `0` when there is
no such perturbation. -/
private def approxZeta (φ : M ≃ₘ⟮I, I⟯ M) (C : ℕ) :
    NovikovSeries K (((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1)
      (timePeriodHom φ) :=
  if h : IsPerturbation φ C then
    cutoffZeta K h.diffeotopy h.mul_final_eq h.isPeriodicPt_rep C
  else 0

/-- **The orbit zeta function of `φ` through its perturbations.** The limit, in the Novikov
completion of `H₁(Y_φ; ℤ)` along the time period with coefficients in the `ℚ`-algebra `K`, of the
orbit zeta functions of the periodic orbits of period at most `C` of perturbations `ψ ∘ Φ₁ = φ`
nondegenerate up to `C`, transported to `H₁(Y_φ; ℤ)` by the diffeomorphisms `Y_φ ≃ Y_ψ` induced by
the diffeotopies `Φ`, as `C` grows. When such perturbations exist for every `C`, the limit exists
and does not depend on the perturbations
(`TauCeti.SmoothMappingTorus.perturbedOrbitZeta_sub_orbitZeta_mem_periodFiltration`); otherwise
this is a junk value. -/
def perturbedOrbitZeta (φ : M ≃ₘ⟮I, I⟯ M) :
    NovikovSeries K (((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1)
      (timePeriodHom φ) :=
  limUnder atTop (approxZeta K φ)

/-- The chosen perturbation agrees with any other perturbation nondegenerate up to `C`, below
`C`. -/
private theorem approxZeta_sub_cutoffZeta_mem_periodFiltration {C : ℕ} (hC : IsPerturbation φ C)
    (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ) {ι : Type*} {x : ι → M} {d : ι → ℕ}
    (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
    (hnd : IsNondegenerateUpToPeriod I ψ C) :
    approxZeta K φ C - cutoffZeta K Φ hΦ hxd C ∈ periodFiltration K (timePeriodHom φ) (C + 1) := by
  rw [approxZeta, dite_eq_left hC]
  exact orbitZeta_symm_congrDiffeotopy_sub_orbitZeta_symm_congrDiffeotopy_mem_periodFiltration K
    hC.diffeotopy hC.mul_final_eq hC.isPeriodicPt_rep hC.minimalPeriod_rep_pos (fun _ ↦ rfl)
    hC.existsUnique_iterate_rep_eq hC.isNondegenerateUpToPeriod Φ hΦ hxd hd hmin hrep hnd

/-- The approximations agree below the smaller cutoff. -/
private theorem approxZeta_sub_approxZeta_mem_periodFiltration
    (hex : ∀ C, IsPerturbation φ C) {C C' : ℕ} (hC : C ≤ C') :
    approxZeta K φ C' - approxZeta K φ C ∈ periodFiltration K (timePeriodHom φ) (C + 1) := by
  -- Compare both with the orbits of period at most `C` of the perturbation chosen for `C'`.
  have h' := hex C'
  have hfix := approxZeta_sub_cutoffZeta_mem_periodFiltration K (hex C) h'.diffeotopy
    h'.mul_final_eq h'.isPeriodicPt_rep h'.minimalPeriod_rep_pos (fun _ ↦ rfl)
    h'.existsUnique_iterate_rep_eq (h'.isNondegenerateUpToPeriod.mono hC)
  have htrunc := cutoffZeta_sub_cutoffZeta_mem_periodFiltration K h'.diffeotopy h'.mul_final_eq
    h'.isPeriodicPt_rep h'.minimalPeriod_rep_pos h'.existsUnique_iterate_rep_eq hC
    h'.isNondegenerateUpToPeriod
  have h := sub_mem htrunc hfix
  rw [sub_sub_sub_cancel_right] at h
  rwa [approxZeta, dite_eq_left h']

/-- The approximations converge to the perturbed orbit zeta function. -/
private theorem tendsto_approxZeta (hex : ∀ C, IsPerturbation φ C) :
    Tendsto (approxZeta K φ) atTop (𝓝 (perturbedOrbitZeta K φ)) := by
  -- The approximations form a Cauchy sequence in the period topology, which is complete.
  have hcauchy : CauchySeq (approxZeta K φ) := by
    refine hasBasis_uniformity.cauchySeq_iff'.2 fun B _ ↦ ⟨⌈B⌉₊, fun n hn ↦ ?_⟩
    have h := neg_mem (approxZeta_sub_approxZeta_mem_periodFiltration K hex hn)
    rw [neg_sub] at h
    exact antitone_periodFiltration (by linarith [Nat.le_ceil B]) h
  rw [perturbedOrbitZeta]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)

/-- The perturbed orbit zeta function agrees with the chosen approximation below its cutoff. -/
private theorem perturbedOrbitZeta_sub_approxZeta_mem_periodFiltration
    (hex : ∀ C, IsPerturbation φ C) (C : ℕ) :
    perturbedOrbitZeta K φ - approxZeta K φ C ∈ periodFiltration K (timePeriodHom φ) (C + 1) := by
  -- The condition below the cutoff `C` is closed and holds eventually along the sequence.
  have hclosed := (isClosed_periodFiltration (R := K) (N := timePeriodHom φ) ((C : ℝ) + 1)).preimage
    (continuous_id.sub (continuous_const (y := approxZeta K φ C)))
  exact hclosed.mem_of_tendsto (tendsto_approxZeta K hex)
    (eventually_atTop.2 ⟨C, fun _ hC' ↦ approxZeta_sub_approxZeta_mem_periodFiltration K hex hC'⟩)

/-- **The orbit zeta function of `φ` through its perturbations agrees with that of every
perturbation, below its cutoff.** Let `φ` be a diffeomorphism of a compact boundaryless manifold,
possibly with degenerate periodic points, such that for every period cutoff `C` it has a
perturbation in its isotopy class nondegenerate up to `C`. Let `ψ ∘ Φ₁ = φ` for a diffeotopy `Φ`,
with `ψ` nondegenerate up to the period `C`, and let `x i` be points of least periods `d i > 0`,
one on each periodic orbit of `ψ`. Then over a `ℚ`-algebra `K`, the orbit zeta function of `φ`
through its perturbations agrees, in every period at most `C`, with the orbit zeta function of the
closed orbits of the `x i` with `d i ≤ C`, transported to `H₁(Y_φ; ℤ)` through the diffeomorphism
`Y_φ ≃ Y_ψ` induced by `Φ`. -/
theorem perturbedOrbitZeta_sub_orbitZeta_mem_periodFiltration
    (hex : ∀ C : ℕ, ∃ (ψ' : M ≃ₘ⟮I, I⟯ M) (Φ' : Diffeotopy I ∞ M), ψ' * Φ'.final = φ ∧
      IsNondegenerateUpToPeriod I ψ' C)
    (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ) {ι : Type*} {x : ι → M} {d : ι → ℕ}
    (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
    {C : ℕ} (hnd : IsNondegenerateUpToPeriod I ψ C) :
    perturbedOrbitZeta K φ -
        orbitZeta K (timePeriodHom φ) (fun i : {i // d i ≤ C} ↦
          ContinuousMap.singularHomologyMap ℤ 1
            (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
              (closedOrbitHomologyClass (hxd i)))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) ∈
      periodFiltration K (timePeriodHom φ) (C + 1) := by
  have h := add_mem (perturbedOrbitZeta_sub_approxZeta_mem_periodFiltration K hex C)
    (approxZeta_sub_cutoffZeta_mem_periodFiltration K (hex C) Φ hΦ hxd hd hmin hrep hnd)
  rwa [sub_add_sub_cancel] at h

/-- **The orbit zeta function of `φ` through its perturbations is determined by its defining
property.** Let `φ` be a diffeomorphism of a compact boundaryless manifold, and let `Z` be a series
over a `ℚ`-algebra `K` such that for every period cutoff `C` there are a perturbation `ψ ∘ Φ₁ = φ`,
for a diffeotopy `Φ`, nondegenerate up to `C`, and points `x i` of least periods `d i > 0`, one on
each periodic orbit of `ψ`, for which `Z` agrees in every period at most `C` with the orbit zeta
function of the closed orbits of the `x i` with `d i ≤ C`, transported to `H₁(Y_φ; ℤ)`. Then `Z` is
the orbit zeta function of `φ` through its perturbations. -/
theorem eq_perturbedOrbitZeta_of_forall_sub_orbitZeta_mem_periodFiltration
    {Z : NovikovSeries K (((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1)
      (timePeriodHom φ)}
    (hZ : ∀ C : ℕ, ∃ (ψ : M ≃ₘ⟮I, I⟯ M) (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ) (ι : Type*)
      (x : ι → M) (d : ι → ℕ) (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)), (∀ i, 0 < d i) ∧
      (∀ i, minimalPeriod ψ (x i) = d i) ∧ (∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y) ∧
      IsNondegenerateUpToPeriod I ψ C ∧
      Z - orbitZeta K (timePeriodHom φ) (fun i : {i // d i ≤ C} ↦
          ContinuousMap.singularHomologyMap ℤ 1
            (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
              (closedOrbitHomologyClass (hxd i)))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) ∈
        periodFiltration K (timePeriodHom φ) (C + 1)) :
    Z = perturbedOrbitZeta K φ := by
  have hex (C : ℕ) : IsPerturbation φ C :=
    let ⟨ψ, Φ, hΦ, _, _, _, _, _, _, _, hnd, _⟩ := hZ C
    ⟨ψ, Φ, hΦ, hnd⟩
  -- Compare both series with a perturbation nondegenerate up to the time period of `g`.
  refine NovikovSeries.ext fun g ↦ ?_
  obtain ⟨ψ, Φ, hΦ, ι, x, d, hxd, hd, hmin, hrep, hnd, hZC⟩ := hZ ⌈timePeriodHom φ g⌉₊
  have h := sub_mem hZC
    (perturbedOrbitZeta_sub_orbitZeta_mem_periodFiltration K hex Φ hΦ hxd hd hmin hrep hnd)
  rw [sub_sub_sub_cancel_right] at h
  have hg := mem_periodFiltration.1 h g (by linarith [Nat.le_ceil (timePeriodHom φ g)])
  rwa [coeff_sub, sub_eq_zero] at hg

/-- **The coefficients of the orbit zeta function of `φ` through its perturbations.** Under the
hypotheses of `TauCeti.SmoothMappingTorus.perturbedOrbitZeta_sub_orbitZeta_mem_periodFiltration`,
the coefficient of the orbit zeta function of `φ` through its perturbations at a class `g` of
`H₁(Y_φ; ℤ)` of time period at most `C` is the coefficient at `g` of the transported orbit zeta
function of the closed orbits of `ψ` of period at most `C`. -/
theorem coeff_perturbedOrbitZeta
    (hex : ∀ C : ℕ, ∃ (ψ' : M ≃ₘ⟮I, I⟯ M) (Φ' : Diffeotopy I ∞ M), ψ' * Φ'.final = φ ∧
      IsNondegenerateUpToPeriod I ψ' C)
    (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ) {ι : Type*} {x : ι → M} {d : ι → ℕ}
    (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
    {C : ℕ} (hnd : IsNondegenerateUpToPeriod I ψ C)
    {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hg : timePeriodHom φ g ≤ C) :
    (perturbedOrbitZeta K φ).coeff g =
      (orbitZeta K (timePeriodHom φ) (fun i : {i // d i ≤ C} ↦
          ContinuousMap.singularHomologyMap ℤ 1
            (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
              (closedOrbitHomologyClass (hxd i)))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff g := by
  have h := mem_periodFiltration.1 (perturbedOrbitZeta_sub_orbitZeta_mem_periodFiltration K hex Φ
    hΦ hxd hd hmin hrep hnd) g (by linarith)
  rwa [coeff_sub, sub_eq_zero] at h

end TauCeti.SmoothMappingTorus
