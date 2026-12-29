/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic

/-!
# Monotone continuation cylinders between orbits of equal action are stationary

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `H_{(s, t)}` be a homotopy
from `H₋` to `H₊`, equal to `H₋` for `s ≤ -R` and to `H₊` for `s ≥ R`, which is *monotone*:
`∂_s H ≥ 0`. The energy of a Floer cylinder `u` of the homotopy from an orbit `x₋` of `H₋` to an
orbit `x₊` of `H₊` is at most `A(x₊) - A(x₋)`
(`TauCeti.SymplecticForm.connectingCylinderSet_subset_floerCylinderSet`, with `b = 0`). This file
draws the conclusion in the extreme case.

* **Zero energy.** A Floer cylinder of energy zero for the data `(J, 0, H_{(s, t)})` is stationary,
  `u(s, t) = u(0, t)` (`TauCeti.SymplecticForm.apply_eq_apply_zero_of_mem_floerCylinderSet_zero`).
  Here `H` may depend on `s`; for `s`-independent data this is one direction of
  `TauCeti.SymplecticForm.lintegral_floerEnergyDensity_eq_zero_iff`.
* **Rigidity.** If `A(x₊) ≤ A(x₋)`, the only possible cylinder from `x₋` to `x₊` is the stationary
  one, `u(s, t) = x₋(t)`
  (`TauCeti.SymplecticForm.eq_comp_snd_of_mem_connectingCylinderSet_of_monotone`).
* **The cylinder over a common orbit.** If `x` is a one-periodic orbit of every `H_{(s, ·)}`, the
  stationary cylinder over `x` solves the Floer equation of the homotopy. So if moreover
  `A_{H₊}(x) ≤ A_{H₋}(x)`, it is the only Floer cylinder from `x` to `x`
  (`TauCeti.SymplecticForm.connectingCylinderSet_eq_singleton_of_monotone`).

The set `B` in which the cylinders take their values is arbitrary, and may be all of `V`: a
cylinder with ends at two periodic orbits is bounded
(`TauCeti.SymplecticForm.isBounded_range_of_mem_connectingCylinderSet`), so the energy estimate for
compact sets applies to each cylinder separately. No regularity of the data is assumed, and none is
claimed: the stationary cylinder need not be cut out transversely.

The action `A` (`TauCeti.SymplecticForm.hamiltonianAction`) increases along Floer trajectories.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  §3, on monotone homotopies and continuation maps between different slopes.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace TauCeti.SymplecticForm

open Floer

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {Kt : ℝ × ℝ → V → ℝ}
  {B : Set V} {u : ℝ × ℝ → V}

/-- **Floer cylinders of zero energy are stationary.** Let `K_{(s, t)}` be a `C¹` family of
Hamiltonians, which may depend on `s`, and let `J` be tamed by `ω` on `B`. A Floer cylinder `u` in
`B` for the data `(J, 0, K)` with energy at most zero satisfies `u(s, t) = u(0, t)`. -/
theorem apply_eq_apply_zero_of_mem_floerCylinderSet_zero (hKt : ContDiff ℝ 1 (uncurry Kt))
    (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) (hu : u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) Kt B 0)
    (s t : ℝ) : u (s, t) = u (0, t) :=
  ω.apply_eq_apply_zero_of_lintegral_floerEnergyDensity_eq_zero hKt isOpen_univ
    (contDiff_of_mem_floerCylinderSet (n := 1) hu).contDiffOn (subset_univ _)
    (fun z _ ↦ hJt z _ (mem_of_mem_floerCylinderSet hu z))
    (fun z _ ↦ isComplexLinearMap_of_mem_floerCylinderSet hu z)
    (periodic_of_mem_floerCylinderSet hu)
    (le_antisymm ((setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet hu).trans_eq
      ENNReal.ofReal_zero) zero_le) s t

/-- **The stationary cylinder over a common orbit.** If `x` is a one-periodic orbit in `B` of every
Hamiltonian `H_{(s, ·)}` of a smooth family, the map `(s, t) ↦ x(t)` is a Floer cylinder from `x`
to `x` for the data `(J, 0, H_{(s, t)})`, whatever `J` is. -/
theorem comp_snd_mem_connectingCylinderSet {H : ℝ × ℝ → V → ℝ} {x : ℝ → V}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hper : Periodic x 1)
    (hx : ∀ s t, HasDerivAt x (ω.hamiltonianVectorField (H (s, t)) (x t)) t) (hxB : ∀ t, x t ∈ B) :
    (fun z ↦ x z.2) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x x := by
  -- At `z = (s, t)` the data are those of the `s`-independent Hamiltonian `H_{(s, ·)}`.
  have hzero (z : ℝ × ℝ) : ω.perturbedFDeriv (fun _ _ ↦ 0) H (fun w ↦ x w.2) z = 0 := by
    refine (ω.perturbedFDeriv_congr (Kt' := fun w ↦ H (z.1, w.2)) _ rfl rfl).trans
      (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [perturbedFDeriv_comp_snd_apply (H := fun t ↦ H (z.1, t)) (hx z.1 z.2).differentiableAt,
      (hx z.1 z.2).deriv, sub_self, smul_zero, zero_apply]
  have hxs : ContDiff ℝ (⊤ : ℕ∞) x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ⊤)
    (H := fun t ↦ H (0, t))
    (hH.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)) (hx 0)
  refine mem_connectingCylinderSet.2 ⟨⟨0, mem_floerCylinderSet.2 ⟨hxs.comp contDiff_snd,
    fun _ t ↦ hper t, fun z ↦ hxB z.2, fun z ↦ ?_, ?_⟩⟩, ?_, ?_⟩
  · rw [hzero, isComplexLinearMap_stdComplexLine_iff]
    simp
  · simp [floerEnergyDensity_def, hzero]
  all_goals exact fun v hv ↦ .of_forall fun _ _ ↦ refl_mem_uniformity hv

end NormedSpace

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {u₀ : ℝ × ℝ → V}
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hHper : ∀ s t, H (s, t + 1) = H (s, t)) (hJt : ∀ z, ∀ x ∈ closure B, ω.Tames (J z x))
  (hmono : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ closure B,
    0 ≤ fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal)
include hcyl hH hJ hHper hJt hmono

/-- **Rigidity of monotone continuation cylinders.** Let `H_{(s, t)}` be a smooth homotopy of period
one in `t`, equal to `H₋` for `s ≤ -R` and to `H₊` for `s ≥ R`, with `∂_s H ≥ 0` on the closure of
`B`, and let `J` be smooth, cylindrical near the ends and tamed by `ω` on the closure of `B`. Let
`x₋` and `x₊` be orbits of `H₋` and `H₊` with `A(x₊) ≤ A(x₋)`. Then a Floer cylinder in `B` from
`x₋` to `x₊` is the stationary cylinder `(s, t) ↦ x₋(t)`; in particular `x₊ = x₋` if there is
one. The set `B` need not be bounded. -/
theorem eq_comp_snd_of_mem_connectingCylinderSet_of_monotone {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hA : ω.hamiltonianAction Hp xp ≤ ω.hamiltonianAction Hm xm) {u : ℝ × ℝ → V}
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) : u = fun z ↦ xm z.2 := by
  -- The cylinder lies in the compact set `C`, the closure of its image, where the energy estimate
  -- applies.
  set C := closure (range u)
  have hC : IsCompact C := (isBounded_range_of_mem_connectingCylinderSet hu).isCompact_closure
  obtain ⟨⟨E, huE⟩, hm, hp⟩ := mem_connectingCylinderSet.1 hu
  have hCB : C ⊆ closure B :=
    closure_mono (range_subset_iff.2 (mem_of_mem_floerCylinderSet huE))
  have huC : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H C xm xp :=
    mem_connectingCylinderSet.2 ⟨⟨E, mem_floerCylinderSet.2 ⟨(mem_floerCylinderSet.1 huE).1,
      periodic_of_mem_floerCylinderSet huE, fun z ↦ subset_closure (mem_range_self z),
      isComplexLinearMap_of_mem_floerCylinderSet huE,
      setLIntegral_floerEnergyDensity_le_of_mem_floerCylinderSet huE⟩⟩, hm, hp⟩
  have hJC (z : ℝ × ℝ) (x : V) (hx : x ∈ C) := hJt z x (hCB hx)
  have h0 : u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H C 0 :=
    floerCylinderSet_mono subset_rfl (by simpa using hA)
      (connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hC hJC hxm hxp
        (b := fun _ ↦ 0) integrableOn_zero (fun z hz x hx ↦ by simpa using hmono z hz x (hCB hx))
        huC)
  -- So the cylinder is stationary, and equal to its negative end.
  have hstat := apply_eq_apply_zero_of_mem_floerCylinderSet_zero (hH.of_le (by simp)) hJC h0
  refine funext fun ⟨s, t⟩ ↦ (hstat s t).trans (tendsto_nhds_unique ?_ (hm.tendsto_at t))
  exact tendsto_const_nhds.congr fun s ↦ (hstat s t).symm

/-- **The stationary cylinder is the only one.** Under the hypotheses of
`TauCeti.SymplecticForm.eq_comp_snd_of_mem_connectingCylinderSet_of_monotone` on the monotone
homotopy `H_{(s, t)}` and on `J`, let `x` be a one-periodic orbit in `B` of every Hamiltonian
`H_{(s, ·)}`, whose action for `H₊` is at most its action for `H₋`. Then there is exactly one Floer
cylinder in `B` from `x` to `x`, the stationary cylinder `(s, t) ↦ x(t)`. -/
theorem connectingCylinderSet_eq_singleton_of_monotone {x : ℝ → V}
    (hper : Periodic x 1)
    (hx : ∀ s t, HasDerivAt x (ω.hamiltonianVectorField (H (s, t)) (x t)) t) (hxB : ∀ t, x t ∈ B)
    (hA : ω.hamiltonianAction Hp x ≤ ω.hamiltonianAction Hm x) :
    ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x x = {fun z ↦ x z.2} :=
  eq_singleton_iff_unique_mem.2 ⟨comp_snd_mem_connectingCylinderSet hH hper hx hxB,
    fun _ hu ↦ eq_comp_snd_of_mem_connectingCylinderSet_of_monotone hcyl hH hJ hHper hJt hmono
      (fun t ↦ hcyl.hamiltonianT_eq_of_le_neg (-R, t) le_rfl ▸ hx (-R) t)
      (fun t ↦ hcyl.hamiltonianT_eq_of_le (R, t) le_rfl ▸ hx R t) hA hu⟩

end InnerProductSpace

end TauCeti.SymplecticForm
