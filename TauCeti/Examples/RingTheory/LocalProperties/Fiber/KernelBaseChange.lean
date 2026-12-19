/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalProperties.Fiber.KernelBaseChange

import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Cohomology and base change from the closed fibres: checks

Over a domain `R`, multiplication by a nonzero nonunit `a` (for instance `2` on `ℤ`) has kernel
zero, but its cokernel `R ⧸ aR` is torsion, so it is not projective. Hence the base change map
`κ(m) ⊗ ker f → ker (κ(m) ⊗ f)` fails to be surjective at some maximal ideal (at `m ∋ a`, where
`κ(m) ⊗ f = 0`): the hypothesis of
`LinearMap.bijective_tensorKer_of_forall_surjective_tensorKer_residueField` is not automatic.
-/

public section

namespace TauCeti.KernelBaseChangeChecks

/-- Over a domain, for multiplication by a nonzero nonunit `a`, the base change map on kernels is
not surjective at every closed fibre, since the cokernel `R ⧸ aR` is not projective. -/
example {R : Type*} [CommRing R] [IsDomain R] (a : R) (ha₀ : a ≠ 0) (ha : ¬IsUnit a) :
    ¬ ∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective ((LinearMap.lsmul R R a).tensorKer I.ResidueField I.ResidueField) := by
  rw [LinearMap.forall_surjective_tensorKer_residueField_iff_projective_quotient_range]
  intro _
  have : Module.Flat R (R ⧸ LinearMap.range (LinearMap.lsmul R R a)) := .of_projective
  have ha1 : a • (Submodule.Quotient.mk 1 : R ⧸ LinearMap.range (LinearMap.lsmul R R a)) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨1, by simp⟩
  have h1 : (Submodule.Quotient.mk 1 : R ⧸ LinearMap.range (LinearMap.lsmul R R a)) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    rintro ⟨b, hb⟩
    exact ha (.of_mul_eq_one b (by simpa [mul_comm] using hb))
  exact h1 ((smul_eq_zero.mp ha1).resolve_left ha₀)

end TauCeti.KernelBaseChangeChecks
