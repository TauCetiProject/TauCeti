/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Worked example: the indiscrete real line has no separating dual

The instance `TauCeti.instSeparatingDualOfPolynormableSpace` gives a separating dual to every
polynormable topological vector space over `ℝ` or `ℂ` that is `T₀`. The real line with the
indiscrete topology shows that the separation hypothesis cannot be dropped. It is a topological
vector space whose topology is given by the zero seminorm, so it is polynormable
(`TauCeti.IndiscreteReal.polynormableSpace`); it is not `T₀`, let alone Hausdorff
(`TauCeti.IndiscreteReal.not_t0Space`); its only continuous linear functional is `0`
(`StrongDual.eq_zero_indiscreteReal`), so its dual does not separate points
(`TauCeti.IndiscreteReal.not_separatingDual`).
-/

public section

open Filter Topology

namespace TauCeti

/-- The real line with the indiscrete topology. As a real vector space it is identified with `ℝ` by
`TauCeti.IndiscreteReal.linearEquiv`. -/
def IndiscreteReal : Type := ℝ

namespace IndiscreteReal

@[no_expose] noncomputable instance : AddCommGroup IndiscreteReal :=
  inferInstanceAs (AddCommGroup ℝ)

@[no_expose] noncomputable instance : Module ℝ IndiscreteReal := inferInstanceAs (Module ℝ ℝ)

/-- The identification of the indiscrete real line with `ℝ` as a real vector space. It forgets the
topology. -/
noncomputable def linearEquiv : IndiscreteReal ≃ₗ[ℝ] ℝ := LinearEquiv.refl ℝ ℝ

instance : Nontrivial IndiscreteReal := inferInstanceAs (Nontrivial ℝ)

noncomputable instance : TopologicalSpace IndiscreteReal := ⊤

instance : IndiscreteTopology IndiscreteReal := ⟨rfl⟩

/-- The indiscrete real line is polynormable: its topology is given by the zero seminorm. -/
instance polynormableSpace : PolynormableSpace ℝ IndiscreteReal := by
  refine WithSeminorms.toPolynormableSpace (p := fun _ : Unit ↦ (0 : Seminorm ℝ IndiscreteReal)) ?_
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, IndiscreteTopology.nhds_eq]
  simpa [Pi.zero_def] using (comap_const_of_mem fun _ ↦ mem_of_mem_nhds).symm

/-- The indiscrete real line is not `T₀`, and in particular not Hausdorff. -/
theorem not_t0Space : ¬T0Space IndiscreteReal := fun _ ↦
  not_subsingleton IndiscreteReal (subsingleton_iff_indiscreteTopology.mpr inferInstance)

end IndiscreteReal

end TauCeti

/-- The only continuous linear functional on the indiscrete real line is `0`. -/
theorem StrongDual.eq_zero_indiscreteReal (φ : StrongDual ℝ TauCeti.IndiscreteReal) : φ = 0 := by
  ext x
  simpa using ((Inseparable.all x 0).map φ.continuous).eq

namespace TauCeti.IndiscreteReal

/-- The continuous linear functionals on the indiscrete real line do not separate points, although
it is a polynormable topological vector space. -/
theorem not_separatingDual : ¬SeparatingDual ℝ IndiscreteReal := by
  intro _
  obtain ⟨x, hx⟩ := exists_ne (0 : IndiscreteReal)
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hx
  exact hφ (by simp [φ.eq_zero_indiscreteReal])

end TauCeti.IndiscreteReal
