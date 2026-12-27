/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Analysis.SierpinskiGasket.Harmonic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.SierpinskiGasket.Dirichlet

/-!
# Corner coordinates for continuous harmonic functions

The continuous harmonic functions on a Sierpiński gasket form a three-dimensional subspace of
the continuous functions on the gasket. Evaluation at the three corners gives a linear
equivalence with triples of real numbers. Its inverse is harmonic extension.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets* (1993), Theorem 4.7.
-/

public section

open Set

namespace TauCeti.SierpinskiGasket

/-- The submodule of continuous functions on `K` that are restrictions of harmonic functions.
For a Sierpiński gasket, membership amounts to harmonicity on all its level graphs. -/
def harmonicSubmodule (K : Set Plane) : Submodule ℝ C(K, ℝ) where
  carrier := {u | ∃ f : Plane → ℝ, IsHarmonic f ∧ ∀ x : K, f x = u x}
  zero_mem' := ⟨0, isHarmonic_const 0, fun _ ↦ rfl⟩
  add_mem' := by
    rintro u v ⟨f, hf, hfu⟩ ⟨g, hg, hgv⟩
    exact ⟨f + g, hf.add hg, fun x ↦ by
      simp only [Pi.add_apply, add_apply, hfu x, hgv x]⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hfu⟩
    exact ⟨c • f, hf.const_smul c, fun x ↦ by
      simp only [Pi.smul_apply, smul_apply, hfu x]⟩

/-- Membership in the harmonic submodule means admitting a harmonic extension to the plane. -/
theorem mem_harmonicSubmodule_iff {K : Set Plane} {u : C(K, ℝ)} :
    u ∈ harmonicSubmodule K ↔ ∃ f : Plane → ℝ, IsHarmonic f ∧ ∀ x : K, f x = u x :=
  Iff.rfl

/-- On a set containing all level vertices, harmonicity of an ambient extension is equivalent to
membership in the harmonic submodule. -/
theorem mem_harmonicSubmodule_iff_of_restrict {K : Set Plane}
    (hK : vertexSet ⊆ K) {u : C(K, ℝ)} {f : Plane → ℝ}
    (hu : ∀ x : K, f x = u x) : u ∈ harmonicSubmodule K ↔ IsHarmonic f := by
  rw [mem_harmonicSubmodule_iff]
  refine ⟨?_, fun hf ↦ ⟨f, hf, hu⟩⟩
  rintro ⟨g, hg, hgu⟩
  exact hg.congr fun x hx ↦ (hgu ⟨x, hK hx⟩).trans (hu ⟨x, hK hx⟩).symm

variable {K : Set Plane}

/-- Evaluation at the corners identifies continuous harmonic functions with triples of real
numbers. The inverse extends prescribed corner values harmonically. -/
noncomputable def harmonicCornerEquiv (hK : sierpinskiIFS.IsAttractor K) :
    harmonicSubmodule K ≃ₗ[ℝ] (Fin 3 → ℝ) := by
  let eval : harmonicSubmodule K →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun u i ↦ u.val ⟨corner i, corner_mem_of_isAttractor hK i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective eval ⟨?_, ?_⟩
  · intro u v huv
    obtain ⟨f, hf, hfu⟩ := mem_harmonicSubmodule_iff.mp u.property
    obtain ⟨g, hg, hgv⟩ := mem_harmonicSubmodule_iff.mp v.property
    have hcont {w : C(K, ℝ)} {a : Plane → ℝ} (ha : ∀ x : K, a x = w x) :
        ContinuousOn a K := by
      rw [continuousOn_iff_continuous_domRestrict, show K.domRestrict a = ⇑w from funext ha]
      exact w.continuous
    have hcorners (i : Fin 3) : f (corner i) = g (corner i) :=
      (hfu _).trans ((congrFun huv i).trans (hgv _).symm)
    have hfg := hf.eqOn_of_isAttractor hK hg (hcont hfu) (hcont hgv) hcorners
    apply Subtype.ext
    exact ContinuousMap.ext fun x ↦ (hfu x).symm.trans ((hfg x.property).trans (hgv x))
  · intro b
    obtain ⟨f, hf, hc, hb⟩ := exists_isHarmonic hK b
    let u : C(K, ℝ) := ⟨fun x ↦ f x, continuousOn_iff_continuous_domRestrict.mp hc⟩
    exact ⟨⟨u, mem_harmonicSubmodule_iff.mpr ⟨f, hf, fun _ ↦ rfl⟩⟩, funext hb⟩

/-- The coordinates of a continuous harmonic function are its corner values. -/
@[simp]
theorem harmonicCornerEquiv_apply (hK : sierpinskiIFS.IsAttractor K)
    (u : harmonicSubmodule K) (i : Fin 3) :
    harmonicCornerEquiv hK u i = u.val ⟨corner i, corner_mem_of_isAttractor hK i⟩ :=
  (rfl)

/-- The harmonic extension of corner data takes the prescribed values at the corners. -/
@[simp]
theorem harmonicCornerEquiv_symm_apply_corner (hK : sierpinskiIFS.IsAttractor K)
    (b : Fin 3 → ℝ) (i : Fin 3) :
    ((harmonicCornerEquiv hK).symm b).val ⟨corner i, corner_mem_of_isAttractor hK i⟩ = b i := by
  rw [← harmonicCornerEquiv_apply hK, LinearEquiv.apply_symm_apply]

/-- The real vector space of continuous harmonic functions on the gasket has dimension three. -/
theorem finrank_harmonicSubmodule (hK : sierpinskiIFS.IsAttractor K) :
    Module.finrank ℝ (harmonicSubmodule K) = 3 :=
  (harmonicCornerEquiv hK).finrank_eq.trans (Module.finrank_fin_fun ℝ)

end TauCeti.SierpinskiGasket
