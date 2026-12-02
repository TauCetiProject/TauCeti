/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.GradedComul

import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Filtered and graded bialgebra properties of universal enveloping algebras

For an arbitrary `Γ`-graded Lie algebra `L`, the bialgebra comultiplication
`Δ : U(L) → U(L) ⊗[R] U(L)` preserves total Lie degree (`isHomogeneous_comul` in
`TauCeti.Algebra.Lie.UniversalEnveloping.GradedComul`). When `Γ` carries an integer-valued degree
functional `d : Γ →+ ℤ` and all negative-degree pieces of `L` vanish, `Δ` preserves the
total-degree filtration (`degreeFiltration_le_comap_comulAlgHom`), and the first ideals of the
enveloping degree filtration and the induced tensor-product filtration lie in the kernels of their
respective counits.
-/

public section

open scoped TensorProduct

namespace TauCeti.UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra

section Filtered

variable {Γ R L : Type*} [AddCommMonoid Γ] [CommRing R] [LieRing L] [LieAlgebra R L]
  (ℒ : Γ → Submodule R L) (d : Γ →+ ℤ) [DecidableEq Γ] [GradedLieAlgebra ℒ]

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "𝓕" => degreeFiltration ℒ d

/-- When all negative-degree pieces of `L` vanish, comultiplication preserves the total-degree
filtration on `U(L)`. -/
theorem degreeFiltration_le_comap_comulAlgHom (hneg : ∀ n, d n < 0 → ℒ n = ⊥) (k : ℕ) :
    (𝓕 hneg).ideal k ≤
      (((𝓕 hneg).tensorProduct R (𝓕 hneg)).ideal k).comap (Bialgebra.comulAlgHom R U) :=
  fun _ ha => comul_mem_tensorProduct_ideal ℒ d hneg ha

/-- The first degree-filtration ideal lies in the kernel of the enveloping counit. -/
theorem degreeFiltration_one_le_ker_counitAlgHom (hneg : ∀ n, d n < 0 → ℒ n = ⊥) :
    (𝓕 hneg).ideal 1 ≤ RingHom.ker (Bialgebra.counitAlgHom R U) :=
  fun _ hu => (HopfIdeal.mem_augmentation R U).mp
    (HopfIdeal.mem_toIdeal.mp (degreeFiltration_le_augmentation ℒ d hneg Nat.one_pos hu))

/-- The first tensor degree-filtration ideal lies in the kernel of the tensor counit. -/
theorem tensorProduct_degreeFiltration_one_le_ker_counitAlgHom (hneg : ∀ n, d n < 0 → ℒ n = ⊥) :
    ((𝓕 hneg).tensorProduct R (𝓕 hneg)).ideal 1 ≤
      RingHom.ker (Bialgebra.counitAlgHom R (U ⊗[R] U)) := by
  intro t ht
  refine ((tensorFiltrationTail_le_iff (fun n => ((𝓕 hneg).ideal n).restrictScalars R)
      (fun n => ((𝓕 hneg).ideal n).restrictScalars R)
      (P := (RingHom.ker (Bialgebra.counitAlgHom R (U ⊗[R] U))).restrictScalars R)).mpr
    fun a b hab u hu v hv => ?_) (((𝓕 hneg).mem_tensorProduct_ideal_iff R (𝓕 hneg)).mp ht)
  rw [Submodule.restrictScalars_mem, RingHom.mem_ker, Bialgebra.counitAlgHom_apply,
    TensorProduct.counit_tmul]
  have hzero {w : U} (hw : w ∈ (𝓕 hneg).ideal 1) : Coalgebra.counit (R := R) w = 0 := by
    simpa [Bialgebra.counitAlgHom_apply] using degreeFiltration_one_le_ker_counitAlgHom ℒ d hneg hw
  rcases Nat.lt_or_ge 0 a with ha | ha
  · simp [hzero ((𝓕 hneg).antitone ha hu)]
  · simp [hzero ((𝓕 hneg).antitone (by omega) hv)]

end Filtered

end TauCeti.UniversalEnvelopingAlgebra
