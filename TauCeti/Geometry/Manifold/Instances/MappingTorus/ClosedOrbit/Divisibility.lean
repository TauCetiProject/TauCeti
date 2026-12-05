/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Flow
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorsionLabel
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Covering multiplicity and homology divisibility of closed suspension orbits

Let `φ` be a diffeomorphism of a manifold `M` and `Y_φ` its smooth mapping torus. A point `x` of
period `d` under `φ` gives a closed orbit `γ` of the suspension flow, of period `d`
(`TauCeti.SmoothMappingTorus.flowClosedOrbit`). In the suspension coordinates its real period is
the integer `d`, which is also the number of times it winds around the base circle `ℝ / ℤ`
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_closedOrbitHomologyClass`), and its covering
multiplicity is `d / m`, where `m` is the least period of `x`
(`TauCeti.SmoothMappingTorus.multiplicity_flowClosedOrbit`). This file compares the multiplicity
with a further invariant, the divisibility of the integral class `[γ] ∈ H₁(Y_φ; ℤ)`
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass`): the integers `k` for which `[γ] = k • c`
for some class `c`.

* **Multiplicity divides the class.** The class of `γ` is its multiplicity times the class of the
  underlying primitive closed orbit, the closed orbit through `x` of period `m`
  (`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_multiplicity_nsmul`), and the same holds
  for the classes of the orbit tori `(ℝ / ℤ) × γ` in `(ℝ / ℤ) × Y_φ`
  (`TauCeti.SmoothMappingTorus.orbitTorusHomologyClass_eq_multiplicity_nsmul`). These tori have
  the same image for every multiple of `m`, so their image does not record the multiplicity.
* **Divisors of the class divide the period.** If `[γ] = k • c`, then `k` divides `d`, since the
  projection of `Y_φ` to the base circle sends `[γ]` to `d` times the circuit class of `ℝ / ℤ`
  (`TauCeti.SmoothMappingTorus.dvd_of_zsmul_eq_closedOrbitHomologyClass`).

So the multiplicity divides the class, and every divisor of the class divides the period. For a
linear map `φ(x) = A • x` of the torus `ι → ℝ / pℤ`, with `det (1 - Aᵈ) ≠ 0`, the class of `γ` is
`d • [γ₀] - j (τ_d x)`, where `[γ₀]` is the class of the closed orbit of period `1` through `0`,
`τ_d x ∈ ℤⁱ ⧸ (1 - A) ℤⁱ` is the torsion label of `x` and `j` is induced by the inclusion of the
fibre
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodClassHom`). Since
`(c, n) ↦ n • [γ₀] - j c` is an isomorphism `ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ ≃ H₁(Y_φ; ℤ)`, the class `[γ]` is
divisible by `k` exactly when `k` divides both `d` and the torsion label
(`TauCeti.SmoothMappingTorus.exists_zsmul_eq_closedOrbitHomologyClass_iff`). When
`det (1 - A) = ±1`, the torsion group `ℤⁱ ⧸ (1 - A) ℤⁱ` is trivial, `[γ] = d • [γ₀]`
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_nsmul_of_natAbs_det_eq_one`), and `[γ]`
is divisible by exactly the divisors of its period
(`TauCeti.SmoothMappingTorus.exists_zsmul_eq_closedOrbitHomologyClass_iff_of_natAbs_det_eq_one`),
whatever its multiplicity.

**The cat map.** For Arnold's cat map `A = !![2, 1; 1, 1]`, `det (1 - A) = -1`, the square of the
cat map has five fixed points and the cat map only one, so the cat map has a point of least period
two (`TauCeti.SmoothMappingTorus.exists_minimalPeriod_eq_two_of_coe_eq_catMapUnit_smul`). Its
closed orbit is primitive, of multiplicity one, and its class is `2 • [γ₀]`
(`TauCeti.SmoothMappingTorus.`
`exists_isPrimitive_and_closedOrbitHomologyClass_eq_two_nsmul_of_coe_eq_catMapUnit_smul`).
So the homology divisibility of a closed orbit is not its covering multiplicity: a primitive closed
orbit may lie in a divisible class.

## Main results

* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_multiplicity_nsmul`,
  `TauCeti.SmoothMappingTorus.orbitTorusHomologyClass_eq_multiplicity_nsmul`: the class of a
  closed orbit, and of its orbit torus, is its multiplicity times the class of the underlying
  primitive one.
* `TauCeti.SmoothMappingTorus.dvd_of_zsmul_eq_closedOrbitHomologyClass`: every divisor of the
  class of a closed orbit divides its period.
* `TauCeti.SmoothMappingTorus.exists_zsmul_eq_closedOrbitHomologyClass_iff`: for a linear torus
  map, the divisors of the class of a closed orbit are the common divisors of its period and its
  torsion label.
* `TauCeti.SmoothMappingTorus.exists_zsmul_eq_closedOrbitHomologyClass_iff_of_natAbs_det_eq_one`:
  when `det (1 - A) = ±1`, they are the divisors of its period.
* `TauCeti.SmoothMappingTorus.`
  `exists_isPrimitive_and_closedOrbitHomologyClass_eq_two_nsmul_of_coe_eq_catMapUnit_smul`:
  the cat map has a primitive closed orbit whose class is divisible by two.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158.
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

/-! ### Multiplicity and divisibility for an arbitrary monodromy -/

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [LocallyCompactSpace M] {n : ℕ∞ω} {φ : M ≃ₘ^n⟮I, I⟯ M} {d : ℕ} {x : M}

/-- **The class of a closed orbit is a multiple of its primitive class.** The integral class of the
closed orbit through a point `x` of period `d > 0` is its multiplicity `d / m` times the class of
the underlying primitive closed orbit, the closed orbit through `x` of period the least period `m`
of `x`. -/
theorem closedOrbitHomologyClass_eq_multiplicity_nsmul (h : IsPeriodicPt φ d x) (hd : 0 < d) :
    closedOrbitHomologyClass h = ((flowClosedOrbit φ h hd).multiplicity : ℕ) •
      closedOrbitHomologyClass (isPeriodicPt_minimalPeriod φ x) :=
  closedOrbitHomologyClass_eq_nsmul h _ (multiplicity_mul_minimalPeriod_flowClosedOrbit h hd)

/-- **The class of an orbit torus is a multiple of its primitive class.** The integral class of
the orbit torus `(ℝ / ℤ) × γ` of the closed orbit `γ` through a point `x` of period `d > 0` is the
multiplicity of `γ` times the class of the orbit torus of the underlying primitive closed orbit.
Both tori have the same image (`TauCeti.SmoothMappingTorus.range_orbitTorus`). -/
theorem orbitTorusHomologyClass_eq_multiplicity_nsmul (h : IsPeriodicPt φ d x) (hd : 0 < d) :
    orbitTorusHomologyClass h = ((flowClosedOrbit φ h hd).multiplicity : ℕ) •
      orbitTorusHomologyClass (isPeriodicPt_minimalPeriod φ x) := by
  rw [orbitTorusHomologyClass_def, closedOrbitHomologyClass_eq_multiplicity_nsmul h hd,
    map_nsmul, orbitTorusHomologyClass_def]

omit [T2Space M] [LocallyCompactSpace M] in
/-- **Divisors of the class of a closed orbit divide its period.** If the integral class of the
closed orbit through a point of period `d` is `k • c` for some class `c`, then `k` divides `d`. -/
theorem dvd_of_zsmul_eq_closedOrbitHomologyClass (h : IsPeriodicPt φ d x) {k : ℤ}
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hc : k • c = closedOrbitHomologyClass h) : k ∣ d := by
  have hd : (d : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := ⟨d, by simp⟩
  let π : C(SmoothMappingTorus φ, UnitAddCircle) := ⟨proj φ, continuous_proj φ⟩
  -- The base projection of the closed orbit winds `d` times around the base circle.
  have hcomp : π.comp ⟨closedOrbit φ h, continuous_closedOrbit h⟩ =
      ⟨AddCircle.coverMap hd, AddCircle.continuous_coverMap hd⟩ := by
    ext θ
    induction θ using QuotientAddGroup.induction_on with
    | H t => simp [π, closedOrbit_coe, proj_mk]
  have hπ : ContinuousMap.singularHomologyMap ℤ 1 π (closedOrbitHomologyClass h) =
      (d : ℤ) • AddCircle.fundamentalClass 1 := by
    rw [closedOrbitHomologyClass_def, ← ContinuousMap.singularHomologyMap_comp, hcomp,
      AddCircle.singularHomologyMap_coverMap_fundamentalClass hd d (by simp)]
  refine ⟨AddCircle.firstHomologyAddEquiv 1 (ContinuousMap.singularHomologyMap ℤ 1 π c), ?_⟩
  have := congrArg (AddCircle.firstHomologyAddEquiv 1) hπ
  rw [← hc, map_zsmul, map_zsmul, map_zsmul, AddCircle.firstHomologyAddEquiv_fundamentalClass,
    smul_eq_mul, smul_eq_mul, mul_one] at this
  exact this.symm


end General

/-! ### Linear torus maps -/

section Linear

variable {d : ℕ} {p : ℝ} [Fact (0 < p)] {ι : Type} [Fintype ι] [DecidableEq ι] {A : GL ι ℤ}
  {φ : (ι → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ),
    ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p)}

/-- **Divisibility of the class of a torsion label and a period.** For the mapping torus of
`φ(x) = A • x`, the class `n • [γ₀] - j c` of `H₁(Y_φ; ℤ)`
(`TauCeti.SmoothMappingTorus.torsionPeriodClassHom`) is divisible by `k` exactly when the torsion
label `c ∈ ℤⁱ ⧸ (1 - A) ℤⁱ` is divisible by `k` and `k` divides `n`. -/
theorem exists_zsmul_eq_torsionPeriodClassHom_iff (hφ : ⇑φ = fun y ↦ A • y) (k : ℤ)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) (n : ℤ) :
    (∃ h, k • h = torsionPeriodClassHom φ hφ (c, n)) ↔ (∃ c', k • c' = c) ∧ k ∣ n := by
  constructor
  · rintro ⟨h, hh⟩
    -- Write `h` in the coordinates of `torsionPeriodClassEquiv` and compare coordinates.
    obtain ⟨⟨c', n'⟩, rfl⟩ := torsionPeriodClassHom_surjective hφ h
    rw [← map_zsmul] at hh
    have := torsionPeriodClassHom_injective hφ hh
    rw [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul] at this
    exact ⟨⟨c', this.1⟩, ⟨n', this.2.symm⟩⟩
  · rintro ⟨⟨c', rfl⟩, ⟨n', rfl⟩⟩
    exact ⟨torsionPeriodClassHom φ hφ (c', n'), by rw [← map_zsmul, Prod.smul_mk, smul_eq_mul]⟩

/-- **Divisibility of the class of a closed orbit of a linear torus map.** For a point `x` of
period `d` of `φ(x) = A • x`, with `det (1 - Aᵈ) ≠ 0`, the class of its closed orbit in
`H₁(Y_φ; ℤ)` is divisible by `k` exactly when `k` divides `d` and the torsion label `τ_d x` of `x`
is divisible by `k` in `ℤⁱ ⧸ (1 - A) ℤⁱ`. -/
theorem exists_zsmul_eq_closedOrbitHomologyClass_iff (hφ : ⇑φ = fun y ↦ A • y)
    (hd : (1 - (A : Matrix ι ι ℤ) ^ d).det ≠ 0) {x : ι → AddCircle p} (hx : IsPeriodicPt φ d x)
    (k : ℤ) :
    (∃ h, k • h = closedOrbitHomologyClass hx) ↔
      (∃ c, k • c = Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd (Fact.out : 0 < p).ne'
        ⟨x, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hx)⟩) ∧ k ∣ d := by
  rw [closedOrbitHomologyClass_eq_torsionPeriodClassHom hφ hd hx,
    exists_zsmul_eq_torsionPeriodClassHom_iff]

variable (hφ : ⇑φ = fun y ↦ A • y) (hdet : (1 - (A : Matrix ι ι ℤ)).det.natAbs = 1)
include hdet

include hφ in
/-- **Closed orbits when `det (1 - A) = ±1`.** For `φ(x) = A • x` with `det (1 - A) = ±1`, as for
Arnold's cat map, the class of the closed orbit through a point of period `d` is `d • [γ₀]`, where
`[γ₀]` is the class of the closed orbit of period `1` through `0`: the torsion group
`ℤⁱ ⧸ (1 - A) ℤⁱ` is trivial, so a class of `H₁(Y_φ; ℤ)` is determined by its time period. -/
theorem closedOrbitHomologyClass_eq_nsmul_of_natAbs_det_eq_one {x : ι → AddCircle p}
    (hx : IsPeriodicPt φ d x) :
    closedOrbitHomologyClass hx =
      d • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) := by
  have : Subsingleton ((ι → ℤ) ⧸
      (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
    Matrix.subsingleton_quotient_range_mulVecLin_of_natAbs_det_eq_one hdet
  -- Write the class as `n • [γ₀] - j c`; then `c = 0`, and `n = d` is its time period.
  obtain ⟨⟨c, n⟩, hcn⟩ := torsionPeriodClassHom_surjective hφ (closedOrbitHomologyClass hx)
  have hn : (d : ℤ) = n := by
    rw [← intTimePeriodHom_closedOrbitHomologyClass hx, ← hcn,
      intTimePeriodHom_torsionPeriodClassHom]
  rw [← hcn, Subsingleton.elim c 0, ← hn, torsionPeriodClassHom_apply, map_zero, sub_zero,
    natCast_zsmul]

include hφ in
/-- **Divisibility of closed orbits when `det (1 - A) = ±1`.** For `φ(x) = A • x` with
`det (1 - A) = ±1`, the class of the closed orbit through a point of period `d` is divisible by `k`
exactly when `k` divides `d`, whatever the multiplicity of the closed orbit. -/
theorem exists_zsmul_eq_closedOrbitHomologyClass_iff_of_natAbs_det_eq_one {x : ι → AddCircle p}
    (hx : IsPeriodicPt φ d x) (k : ℤ) :
    (∃ h, k • h = closedOrbitHomologyClass hx) ↔ k ∣ d := by
  have hγ : closedOrbitHomologyClass hx = torsionPeriodClassHom φ hφ (0, d) := by
    rw [closedOrbitHomologyClass_eq_nsmul_of_natAbs_det_eq_one hφ hdet hx,
      torsionPeriodClassHom_apply, map_zero, sub_zero, natCast_zsmul]
  rw [hγ, exists_zsmul_eq_torsionPeriodClassHom_iff, and_iff_right ⟨0, smul_zero k⟩]

end Linear

/-! ### The cat map -/

section CatMap

variable {p : ℝ} [Fact (0 < p)]
  {φ : (Fin 2 → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ),
    ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)⟯ (Fin 2 → AddCircle p)}

/-- **The cat map has a point of least period two.** The square of the cat map `x ↦ P • x` of the
torus `Fin 2 → AddCircle p`, `P = !![2, 1; 1, 1]`, has `|2 - tr P²| = 5` fixed points, while the
cat map has only `|2 - tr P| = 1`, so some fixed point of the square has least period two. -/
theorem exists_minimalPeriod_eq_two_of_coe_eq_catMapUnit_smul
    (hφ : ⇑φ = fun y ↦ catMapUnit • y) : ∃ x, minimalPeriod φ x = 2 := by
  have hp : p ≠ 0 := (Fact.out : 0 < p).ne'
  have h₁ := nat_card_fixedPoints_iterate_catMapUnit_smul p hp 1
  have h₂ := nat_card_fixedPoints_iterate_catMapUnit_smul p hp 2
  rw [show (2 - (catMap ^ 1).trace).natAbs = 1 by
    simp [catMap_def, Matrix.trace_fin_two]] at h₁
  rw [show (2 - (catMap ^ 2).trace).natAbs = 5 by
    simp [catMap_def, Matrix.trace_fin_two, sq]] at h₂
  rw [← hφ] at h₁ h₂
  by_contra hne
  simp only [not_exists] at hne
  -- Every fixed point of `φ²` has least period `1` or `2`, so it is a fixed point of `φ`.
  have hsub : fixedPoints (⇑φ)^[2] ⊆ fixedPoints (⇑φ)^[1] := by
    intro y hy
    have hy : IsPeriodicPt φ 2 y := hy
    have hdvd := hy.minimalPeriod_dvd
    have hpos := hy.minimalPeriod_pos two_pos
    have hle := Nat.le_of_dvd two_pos hdvd
    have h1 : minimalPeriod φ y = 1 := by
      have := hne y
      omega
    rw [← h1]
    exact isPeriodicPt_minimalPeriod φ y
  have hfin : (fixedPoints (⇑φ)^[1]).Finite :=
    have : Finite (fixedPoints (⇑φ)^[1]) :=
      Nat.finite_of_card_ne_zero (by rw [h₁]; exact one_ne_zero)
    Set.toFinite _
  have := Nat.card_mono hfin hsub
  rw [h₁, h₂] at this
  omega

/-- **A primitive closed orbit in a divisible class.** For the cat map `φ(x) = P • x` of the torus
`Fin 2 → AddCircle p`, `P = !![2, 1; 1, 1]`, there is a point `x` of period two whose closed orbit
is primitive, of multiplicity one, and whose class in `H₁(Y_φ; ℤ)` is `2 • [γ₀]`, where `[γ₀]` is
the class of the closed orbit of period `1` through `0`. So the homology divisibility of a closed
orbit is not its covering multiplicity. -/
theorem exists_isPrimitive_and_closedOrbitHomologyClass_eq_two_nsmul_of_coe_eq_catMapUnit_smul
    (hφ : ⇑φ = fun y ↦ catMapUnit • y) :
    ∃ (x : Fin 2 → AddCircle p) (hx : IsPeriodicPt φ 2 x),
      (flowClosedOrbit φ hx two_pos).IsPrimitive ∧
        closedOrbitHomologyClass hx =
          2 • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) := by
  obtain ⟨x, hx⟩ := exists_minimalPeriod_eq_two_of_coe_eq_catMapUnit_smul hφ
  have hper := isPeriodicPt_minimalPeriod φ x
  rw [hx] at hper
  refine ⟨x, hper, (isPrimitive_flowClosedOrbit_iff hper two_pos).2 hx, ?_⟩
  exact closedOrbitHomologyClass_eq_nsmul_of_natAbs_det_eq_one hφ
    (by rw [coe_catMapUnit, det_one_sub_catMap]; rfl) hper

end CatMap

end TauCeti.SmoothMappingTorus
