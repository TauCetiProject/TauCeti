/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection

/-!
# The reflection of Floer cylinders with ends of two Hamiltonians

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `(J, K_s, K_t)` be Floer data
on the cylinder that are cylindrical near the ends, with end data `(J₋, H₋)` and `(J₊, H₊)`. The
point reflection `z ↦ -z` of the cylinder takes them to the data `J(-z)`, `-K_s(-z)`, `-K_t(-z)`,
which are cylindrical near the ends too, with the end data `(J₊_{-t}, -H₊_{-t})` at `-∞` and
`(J₋_{-t}, -H₋_{-t})` at `+∞` (`TauCeti.Floer.IsCylindricalNearEnds.comp_neg`). It takes the
solutions of the Floer equation to the solutions for the reflected data and, for `K_s` and `K_t` of
period one in `t`, preserves the energy
(`TauCeti.SymplecticForm.comp_neg_mem_floerCylinderSet`). So a statement about the positive ends of
these cylinders gives one about their negative ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation cylinders.
-/

public section

open Function Set

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- If a family `J` of almost complex structures is `Cⁿ`, then so is its reflection `J(-z)`. -/
theorem Floer.contDiff_almostComplex_comp_neg {n : WithTop ℕ∞}
    (hJ : ContDiff ℝ n
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) :
    ContDiff ℝ n
      fun p : (ℝ × ℝ) × V ↦ (J (-p.1) p.2).toLinearMap.toContinuousLinearMap :=
  hJ.comp (g := fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (contDiff_fst.neg.prodMk contDiff_snd)

/-- **The reflection exchanges the ends of Floer data.** If `(J, K_s, K_t)` are cylindrical near the
ends along `u`, with end data `(J₋, H₋)` and `(J₊, H₊)`, then the reflected data `J(-z)`,
`-K_s(-z)`, `-K_t(-z)` are cylindrical near the ends along `z ↦ u (-z)`, with end data
`(J₊_{-t}, -H₊_{-t})` at `-∞` and `(J₋_{-t}, -H₋_{-t})` at `+∞`. -/
theorem Floer.IsCylindricalNearEnds.comp_neg {Jm Jp : ℝ → V → AlmostComplexStructure V}
    {Hm Hp : ℝ → V → ℝ} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) :
    IsCylindricalNearEnds (fun z ↦ J (-z)) (fun z y ↦ -Ks (-z) y) (fun z y ↦ -Kt (-z) y)
      (fun t ↦ Jp (-t)) (fun t ↦ Jm (-t)) (fun t y ↦ -Hp (-t) y) (fun t y ↦ -Hm (-t) y) R
      fun z ↦ u (-z) := by
  have hneg : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (-p.1, p.2) :=
    contDiff_fst.neg.prodMk contDiff_snd
  exact
  { almostComplex_eq_of_le_neg := fun z hz ↦
      (hcyl.almostComplex_eq_of_le (-z) (by simpa using le_neg_of_le_neg hz)).trans
        (by rw [Prod.snd_neg])
    almostComplex_eq_of_le := fun z hz ↦
      (hcyl.almostComplex_eq_of_le_neg (-z) (by simpa using hz)).trans (by rw [Prod.snd_neg])
    hamiltonianS_eq_zero := fun z hz ↦ by
      rw [hcyl.hamiltonianS_eq_zero (-z) fun h ↦ hz
        ⟨by simpa using neg_lt_neg h.2, by simpa using neg_lt_neg h.1⟩]
      exact funext fun _ ↦ neg_zero
    hamiltonianT_eq_of_le_neg := fun z hz ↦ by
      rw [hcyl.hamiltonianT_eq_of_le (-z) (by simpa using le_neg_of_le_neg hz), Prod.snd_neg]
    hamiltonianT_eq_of_le := fun z hz ↦ by
      rw [hcyl.hamiltonianT_eq_of_le_neg (-z) (by simpa using hz), Prod.snd_neg]
    contDiffAt_almostComplex := fun z ↦
      ContDiffAt.comp (g := fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
        (z, u (-z)) (hcyl.contDiffAt_almostComplex (-z)) (hneg.of_le one_le_two).contDiffAt
    contDiffAt_hamiltonianS := fun z ↦
      ((hcyl.contDiffAt_hamiltonianS (-z)).comp (z, u (-z)) hneg.contDiffAt).neg
    contDiffAt_hamiltonianT := fun z ↦
      ((hcyl.contDiffAt_hamiltonianT (-z)).comp (z, u (-z)) hneg.contDiffAt).neg }

/-- **The reflection of a Floer cylinder.** For perturbations of period one in `t`, if `u` is a
Floer cylinder for `(J, K_s, K_t)` with values in `B` and energy at most `E`, then `z ↦ u (-z)` is
one for the reflected data `J(-z)`, `-K_s(-z)`, `-K_t(-z)`. -/
theorem SymplecticForm.comp_neg_mem_floerCylinderSet {ω : SymplecticForm V} {B : Set V} {E : ℝ}
    {u : ℝ × ℝ → V} (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) :
    (fun z ↦ u (-z)) ∈ ω.floerCylinderSet (fun z ↦ J (-z)) (fun z y ↦ -Ks (-z) y)
      (fun z y ↦ -Kt (-z) y) B E := by
  obtain ⟨hs, hper, hB, hF, hE⟩ := mem_floerCylinderSet.1 hu
  refine mem_floerCylinderSet.2 ⟨hs.comp contDiff_neg, fun s t ↦ ?_, fun z ↦ hB (-z),
    fun z ↦ (ω.isComplexLinearMap_perturbedFDeriv_comp_neg_iff u z _ (fun _ _ ↦ rfl)
      fun _ _ ↦ rfl).2 (hF (-z)), ?_⟩
  · exact Periodic.comp_neg (f := fun t ↦ u (-s, t)) (hper (-s)) t
  · rwa [ω.setLIntegral_floerEnergyDensity_comp_neg_univ_prod_Icc u (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      hper hKs hKt]

end TauCeti
