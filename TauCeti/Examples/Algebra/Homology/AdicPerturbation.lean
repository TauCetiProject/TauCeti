/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Perturbation.Adic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# A perturbation that can be transferred only after `U`-adic completion

Over `R = 𝔽₂[U]`, the complex `R --1--> R`, the module `M = R × R` with differential
`dM (a, b) = (b, 0)`, is contractible: the homotopy `h (a, b) = (0, a)` contracts it onto the zero
module (`TauCeti.AdicPerturbation.contraction`). Perturbing its differential by
`δ (a, b) = (U b, 0)` gives the complex `R --(1 + U)--> R`, and `δ h (a, b) = (U a, 0)`.

* The perturbation `δ` is divisible by `U` (`TauCeti.AdicPerturbation.perturbation_apply_mem`).
* Over `𝔽₂[U]` the perturbation lemma does not apply: `1 + δ h` is not invertible
  (`TauCeti.AdicPerturbation.not_isUnit_one_add_mul_homotopy`), since `1 + U` has no inverse in
  `𝔽₂[U]`. Indeed `R --(1 + U)--> R` has homology `𝔽₂[U] / (1 + U) ≠ 0`, so it is not a
  deformation retract of the zero module.
* After `U`-adic completion it does: `1 + δ' h'` is invertible, for the completions `δ'` and `h'`
  (`TauCeti.AdicPerturbation.isUnit_one_add_mul_homotopy_adicCompletion`), by
  `TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_adicCompletion`, since
  `(1 + U) (1 + U + U² + ⋯) = 1` in `𝔽₂[[U]]`.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti.AdicPerturbation

/-- The differential `(a, b) ↦ (b, 0)` of the complex `𝔽₂[U] --1--> 𝔽₂[U]`. -/
def differential : Module.End (ZMod 2)[X] ((ZMod 2)[X] × (ZMod 2)[X]) :=
  LinearMap.inl _ _ _ ∘ₗ LinearMap.snd _ _ _

@[simp]
theorem differential_apply (x : (ZMod 2)[X] × (ZMod 2)[X]) : differential x = (x.2, 0) := (rfl)

/-- The contracting homotopy `(a, b) ↦ (0, a)`. -/
def homotopy : Module.End (ZMod 2)[X] ((ZMod 2)[X] × (ZMod 2)[X]) :=
  LinearMap.inr _ _ _ ∘ₗ LinearMap.fst _ _ _

@[simp]
theorem homotopy_apply (x : (ZMod 2)[X] × (ZMod 2)[X]) : homotopy x = (0, x.1) := (rfl)

/-- The perturbation `(a, b) ↦ (U b, 0)`, turning the differential into
`(a, b) ↦ ((1 + U) b, 0)`. -/
def perturbation : Module.End (ZMod 2)[X] ((ZMod 2)[X] × (ZMod 2)[X]) :=
  (X : (ZMod 2)[X]) • differential

@[simp]
theorem perturbation_apply (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    perturbation x = (X * x.2, 0) := by
  simp [perturbation]

/-- The special contraction of `𝔽₂[U] --1--> 𝔽₂[U]` onto the zero module. -/
def contraction : LinearSpecialContraction differential (0 : Module.End (ZMod 2)[X] PUnit) where
  incl := 0
  proj := 0
  homotopy := homotopy
  dM_comp_incl := by simp
  proj_comp_dM := by simp
  proj_comp_incl := Subsingleton.elim _ _
  dM_comp_homotopy_add_homotopy_comp_dM := by ext <;> simp
  homotopy_comp_incl := by simp
  proj_comp_homotopy := by simp
  homotopy_comp_homotopy := by ext <;> simp

@[simp]
theorem contraction_homotopy : contraction.homotopy = homotopy := (rfl)

/-- The perturbed differential `(a, b) ↦ ((1 + U) b, 0)` squares to zero. -/
theorem perturbation_sq :
    (differential + perturbation) ∘ₗ (differential + perturbation) =
      differential ∘ₗ differential := by
  ext <;> simp

/-- The perturbation is divisible by `U`. -/
theorem perturbation_apply_mem (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    perturbation x ∈ Ideal.span {(X : (ZMod 2)[X])} • (⊤ : Submodule (ZMod 2)[X] _) := by
  rw [perturbation, LinearMap.smul_apply]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self X) trivial

/-- Over `𝔽₂[U]` the perturbation lemma does not apply to this perturbation: `1 + δ h` is not
invertible, since it multiplies the first coordinate by `1 + U`. -/
theorem not_isUnit_one_add_mul_homotopy :
    ¬IsUnit (1 + perturbation * contraction.homotopy) := by
  intro hU
  obtain ⟨⟨a, b⟩, hab⟩ := ((Module.End.isUnit_iff _).1 hU).2 (1, 0)
  have h1 : (1 + X) * a = 1 := by
    have h : a + X * a = 1 := by simpa using congrArg Prod.fst hab
    calc (1 + X) * a = a + X * a := by ring
      _ = 1 := h
  have hdeg := degree_eq_zero_of_isUnit (isUnit_iff_exists_inv.2 ⟨a, h1⟩)
  rw [add_comm, ← C_1, degree_X_add_C] at hdeg
  exact one_ne_zero hdeg

/-- After `U`-adic completion the perturbation lemma applies: `1 + δ' h'` is invertible, for the
completions `δ'` and `h'` of `δ` and `h`. -/
theorem isUnit_one_add_mul_homotopy_adicCompletion :
    IsUnit (1 + AdicCompletion.map (Ideal.span {(X : (ZMod 2)[X])}) perturbation *
      (contraction.adicCompletion (Ideal.span {(X : (ZMod 2)[X])})).homotopy) :=
  contraction.isUnit_one_add_mul_homotopy_adicCompletion _ _ (Submodule.fg_span_singleton _)
    perturbation_apply_mem

end TauCeti.AdicPerturbation
