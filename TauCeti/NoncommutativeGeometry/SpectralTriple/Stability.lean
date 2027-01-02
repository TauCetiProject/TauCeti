/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NoncommutativeGeometry.SpectralTriple.Dimension
public import TauCeti.NoncommutativeGeometry.SpectralTriple.Iso
import TauCeti.Analysis.InnerProductSpace.DouglasFactorization
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Stability of the spectral dimension bound

The upper dimension bound of Connes, *On the spectral characterization of manifolds*, §2,
condition 1, depends only on how the Dirac domain sits in the Hilbert space. Indeed the
resolvent at `i` has precisely this range. Douglas factorization and the two-sided ideal
inequality therefore transfer the bound to a smaller domain, even in a complemented subspace.

In particular, changing the operator on its finite-dimensional kernel while keeping its domain
preserves the bound (`dimensionCondition_iff_of_domain_eq`), as does an isomorphism of triples
(`Iso.dimensionCondition_iff`).
-/

public section

open ContinuousLinearMap LinearPMap

namespace TauCeti.SpectralTriple

variable {A B H K : Type*} [Semiring A] [Algebra ℂ A] [Star A]
  [Semiring B] [Algebra ℂ B] [Star B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {S : SpectralTriple A H} {T : SpectralTriple B K} {p : ℝ}

/-- The dimension bound passes along a bounded embedding with bounded left inverse
that sends the new Dirac domain into the old one. No intertwining of operators is required. -/
theorem DimensionCondition.of_mapsTo_domain (h : S.DimensionCondition p)
    (u : K →L[ℂ] H) (v : H →L[ℂ] K) (hv : Function.LeftInverse v u)
    (hu : Set.MapsTo u T.operator.domain S.operator.domain) : T.DimensionCondition p := by
  have hr : (u ∘L T.operator.resolvent Complex.I).range ≤
      (S.operator.resolvent Complex.I).range := by
    rintro _ ⟨x, rfl⟩
    have hx := T.operator.resolvent_mem_domain Complex.I x
    refine ⟨Complex.I • u (T.operator.resolvent Complex.I x) - S.operator ⟨_, hu hx⟩, ?_⟩
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      resolvent_smul_sub_apply S.isSelfAdjoint_operator.I_mem_continuousResolventSet ⟨_, hu hx⟩]
  obtain ⟨w, hw⟩ := range_le_range_iff_exists_eq_comp.mp hr
  have hfactor : T.operator.resolvent Complex.I = v ∘L S.operator.resolvent Complex.I ∘L w := by
    rw [← hw]
    ext x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv]
  obtain ⟨C, hC⟩ := (dimensionCondition_iff S p).mp h
  refine (dimensionCondition_iff T p).mpr ⟨‖v‖ * C * ‖w‖, fun j ↦ ?_⟩
  simp only [singularValue_modulus] at hC ⊢
  rw [hfactor]
  calc
    _ ≤ ‖v‖ * ((S.operator.resolvent Complex.I).singularValue j : ℝ) * ‖w‖ := by
      exact_mod_cast singularValue_comp_comp_le v (S.operator.resolvent Complex.I) w j
    _ ≤ ‖v‖ * (C / ((j : ℝ) + 1) ^ (1 / p)) * ‖w‖ := by gcongr; exact hC j
    _ = _ := by ring

/-- On a common Hilbert space the dimension bound passes to smaller Dirac domains. -/
theorem DimensionCondition.of_domain_le {T : SpectralTriple B H} (h : S.DimensionCondition p)
    (hdom : T.operator.domain ≤ S.operator.domain) : T.DimensionCondition p :=
  h.of_mapsTo_domain (.id ℂ H) (.id ℂ H) (fun _ ↦ rfl) (fun _ hx ↦ hdom hx)

/-- Two spectral triples with the same Dirac domain satisfy the same dimension bounds.
This includes bounded perturbations, in particular modifications on the kernel. -/
theorem dimensionCondition_iff_of_domain_eq {T : SpectralTriple B H}
    (hdom : S.operator.domain = T.operator.domain) :
    S.DimensionCondition p ↔ T.DimensionCondition p :=
  ⟨fun h ↦ h.of_domain_le hdom.ge, fun h ↦ h.of_domain_le hdom.le⟩

/-- Isomorphic spectral triples satisfy the same upper dimension bounds. -/
theorem Iso.dimensionCondition_iff (e : S.Iso T) :
    T.DimensionCondition p ↔ S.DimensionCondition p :=
  ⟨fun h ↦ h.of_mapsTo_domain (e.unitary : H ≃L[ℂ] K) (e.unitary.symm : K ≃L[ℂ] H)
    e.unitary.symm_apply_apply (fun _ hx ↦ e.mem_domain_iff.mpr hx),
    fun h ↦ h.of_mapsTo_domain (e.symm.unitary : K ≃L[ℂ] H) (e.symm.unitary.symm : H ≃L[ℂ] K)
      e.symm.unitary.symm_apply_apply (fun _ hx ↦ e.symm.mem_domain_iff.mpr hx)⟩

end TauCeti.SpectralTriple
