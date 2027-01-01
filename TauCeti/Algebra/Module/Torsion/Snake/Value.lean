/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Snake

/-!
# The value of the connecting map from torsion to a quotient

For a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of `R`-modules, with maps `f` and `g`, and
`r ∈ R`, the connecting map `TauCeti.torsionByδ : M₃[r] → M₁ ⧸ r M₁` sends `g y` to the class of `z`
if `f z = r y` (`TauCeti.torsionByδ_eq`). This file proves the converse: whenever `x` goes to the
class of `z`, there is a preimage `y` of `x` with `f z = r y`.

## Main results

* `TauCeti.torsionByδ_eq_mk_iff`: the characterization of the value of the connecting map.
-/

public section

open Function Submodule

namespace TauCeti

variable {R : Type*} [CommRing R] {r : R} {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] {f : M₁ →ₗ[R] M₂}
  {g : M₂ →ₗ[R] M₃}

/-- **The value of the connecting map.** The connecting map sends `x ∈ M₃[r]` to the class of
`z ∈ M₁` exactly when `x` has a preimage `y` in `M₂` with `r y = f z`. -/
theorem torsionByδ_eq_mk_iff (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    {x : torsionBy R M₃ r} {z : M₁} :
    torsionByδ r hfg hf hg x = Submodule.Quotient.mk z ↔ ∃ y, g y = x ∧ f z = r • y := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hy, hz⟩ ↦ torsionByδ_eq hfg hf hg x hy hz⟩
  obtain ⟨y, hy⟩ := hg x
  obtain ⟨z', hz'⟩ := (hfg (r • y)).1 <| by
    rw [map_smul, hy]
    exact (mem_torsionBy_iff _ _).1 x.property
  -- `z` and `z'` differ by some `r w`, so replace `y` by `y + f w`
  rw [torsionByδ_eq hfg hf hg x hy hz', eq_comm, Submodule.Quotient.eq,
    mem_smul_pointwise_iff_exists] at h
  obtain ⟨w, -, hw⟩ := h
  have hfw := congrArg f hw
  rw [map_sub, map_smul, hz'] at hfw
  exact ⟨y + f w, by rw [map_add, hy, hfg.apply_apply_eq_zero, add_zero],
    by rw [smul_add, hfw, add_sub_cancel]⟩

end TauCeti
