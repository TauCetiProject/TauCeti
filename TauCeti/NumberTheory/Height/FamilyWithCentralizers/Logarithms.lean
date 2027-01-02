/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Logarithm.Subgroup
public import TauCeti.NumberTheory.Height.FamilyWithCentralizers.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Subgroup logarithms as a family with centralizers

The vectors of `MonoidHom.logFamily` are the coordinates of subgroup logarithms.
On a commuting subspace, addition of logarithms corresponds to multiplication
of subgroup elements. Thus the logarithms in the subspace form an additive group.
-/

public section

open Set TauCeti

namespace MonoidHom

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {ι G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [CompleteSpace R] (ρ : G →* Rˣ) (Γ : Subgroup G) (e : R ≃ₗ[ℝ] (ι → ℝ))

/-- Logarithms in linear coordinates. Every commuting subspace
meets the set of logarithms in an additive subgroup. -/
noncomputable def logFamily : FamilyWithCentralizers ι where
  vectors := e.symm ⁻¹' logSet ρ Γ
  centralizer x := (Subalgebra.centralizer ℝ {e.symm x}).toSubmodule.comap e.symm.toLinearMap
  refl x := e.symm.toLinearMap.mem_comap_centralizer_iff.mpr (Commute.refl (e.symm x))
  symm x y h :=
    e.symm.toLinearMap.mem_comap_centralizer_iff.mpr
      (e.symm.toLinearMap.mem_comap_centralizer_iff.mp h).symm
  group W hW := by
    let L : AddSubgroup (ι → ℝ) :=
      { carrier := e.symm ⁻¹' logSet ρ Γ ∩ W
        zero_mem' := ⟨by rw [mem_preimage, map_zero]; exact zero_mem_logSet, W.zero_mem⟩
        add_mem' := fun {x y} hx hy ↦ ⟨by
          rw [mem_preimage, map_add]
          exact add_mem_logSet hx.1 hy.1
            (e.symm.toLinearMap.mem_comap_centralizer_iff.mp (hW y hy.2 hx.2)),
          W.add_mem hx.2 hy.2⟩
        neg_mem' := fun {x} hx ↦ ⟨by
          rw [mem_preimage, map_neg]
          exact neg_mem_logSet hx.1, W.neg_mem hx.2⟩ }
    exact ⟨L.toIntSubmodule, L.coe_toIntSubmodule⟩

@[simp] theorem mem_logFamily_vectors {x : ι → ℝ} :
    x ∈ (logFamily ρ Γ e).vectors ↔ e.symm x ∈ logSet ρ Γ := Iff.rfl

@[simp] theorem mem_logFamily_centralizer {x y : ι → ℝ} :
    y ∈ (logFamily ρ Γ e).centralizer x ↔ Commute (e.symm y) (e.symm x) :=
  e.symm.toLinearMap.mem_comap_centralizer_iff

end MonoidHom
