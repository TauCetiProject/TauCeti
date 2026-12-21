/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.Calkin
public import TauCeti.Analysis.CStarAlgebra.Ideal
public import TauCeti.RingTheory.TwoSidedIdeal.Unitization
public import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal.Essential

/-!
# Annihilators and essential ideals in `M₂(ℂ)`, `ℂ ⊕ ℂ` and `K(H)`

Checks of the annihilator `I.annihilator = {a | ∀ x ∈ I, a * x = 0}` of a two-sided ideal `I`
(`TwoSidedIdeal.annihilator`) and of essentiality among closed ideals
(`TwoSidedIdeal.IsClosedEssential`) in three C⋆-algebras:

* `M₂(ℂ) = CStarMatrix (Fin 2) (Fin 2) ℂ` with `I = 0`: `Ann(0) = M₂(ℂ)`, `0 ⊓ Ann(0) = 0`
  and `Ann(Ann(0)) = Ann(M₂(ℂ)) = 0`, consistent with `I ≤ Ann(Ann(I))`; the zero ideal is not
  essential.
* `ℂ ⊕ ℂ = ℂ × ℂ` with `I = ℂ ⊕ 0`, the kernel of the second projection: `Ann(I) = 0 ⊕ ℂ`, the
  kernel of the first projection, which is nonzero, so `I` is not essential.
* The compact operators `K(H) = compactOperatorIdeal ℂ H` on a complex Hilbert space `H`, a
  nonunital C⋆-algebra when `H` is infinite-dimensional, for instance `H = ℓ²(ℕ, ℂ)`: `K(H)` is
  essential in itself and `Ann(K(H)) = 0`. The annihilator of a closed ideal `I` of `K(H)` is the
  preimage under `Unitization.inrNonUnitalAlgHom` of the module annihilator of `I` for the left
  action `(z, a) • x = z • x + a * x` of `Unitization ℂ K(H)`. This action is defined because
  closed ideals of C⋆-algebras absorb complex scalars (`TwoSidedIdeal.smul_mem_of_isClosed`).
-/

public section

open scoped ComplexOrder
open TauCeti TwoSidedIdeal

/-! ### `M₂(ℂ)` and the zero ideal -/

example : (⊥ : TwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)).annihilator = ⊤ :=
  annihilator_bot

example : (⊥ : TwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)) ⊓
    (⊥ : TwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)).annihilator = ⊥ :=
  inf_annihilator_eq_bot _

example : (⊥ : TwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)).annihilator.annihilator = ⊥ := by
  rw [annihilator_bot, annihilator_top]

example : (⊥ : TwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)) ≤
    (⊥ : TwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)).annihilator.annihilator :=
  le_annihilator_annihilator _

example : ¬(⊥ : TwoSidedIdeal (CStarMatrix (Fin 2) (Fin 2) ℂ)).IsClosedEssential :=
  not_isClosedEssential_bot

/-! ### `ℂ ⊕ ℂ` and the summand `ℂ ⊕ 0` -/

/-- In `ℂ ⊕ ℂ`, the annihilator of the summand `ℂ ⊕ 0`, the kernel of the second projection, is
the other summand `0 ⊕ ℂ`, the kernel of the first projection. -/
example :
    (TwoSidedIdeal.ker (RingHom.snd ℂ ℂ)).annihilator = TwoSidedIdeal.ker (RingHom.fst ℂ ℂ) := by
  ext a
  rw [mem_annihilator, mem_ker, RingHom.coe_fst]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa using congrArg Prod.fst (h (1, 0) ((mem_ker _).mpr rfl))
  · rw [mem_ker, RingHom.coe_snd] at hx
    exact Prod.ext (by simp [h]) (by simp [hx])

/-- In `ℂ ⊕ ℂ`, the summand `ℂ ⊕ 0` is not essential: its annihilator contains `(0, 1) ≠ 0`. -/
example : ¬(TwoSidedIdeal.ker (RingHom.snd ℂ ℂ)).IsClosedEssential := by
  rw [isClosedEssential_iff_annihilator_eq_bot]
  intro h
  have h01 : ((0, 1) : ℂ × ℂ) ∈ (TwoSidedIdeal.ker (RingHom.snd ℂ ℂ)).annihilator := by
    rw [mem_annihilator]
    intro x hx
    rw [mem_ker, RingHom.coe_snd] at hx
    exact Prod.ext (by simp) (by simp [hx])
  rw [h, mem_bot] at h01
  exact one_ne_zero (congrArg Prod.snd h01)

/-! ### The compact operators `K(H)` -/

section CompactOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

example : (⊤ : TwoSidedIdeal (compactOperatorIdeal ℂ H)).IsClosedEssential :=
  isClosedEssential_top

example : (⊤ : TwoSidedIdeal (compactOperatorIdeal ℂ H)).annihilator = ⊥ :=
  annihilator_top

variable (I : TwoSidedIdeal (compactOperatorIdeal ℂ H))
  [IsClosed (I : Set (compactOperatorIdeal ℂ H))]

example :
    letI := I.unitizationModuleOfSMulMem I.smul_mem_of_isClosed
    I.annihilator = TwoSidedIdeal.comap
      (Unitization.inrNonUnitalAlgHom ℂ (compactOperatorIdeal ℂ H))
      (Module.annihilator (Unitization ℂ (compactOperatorIdeal ℂ H)) I).toTwoSided :=
  I.annihilator_eq_comap_annihilator_unitization_of_smul_mem I.smul_mem_of_isClosed

/-- The preimage of the module annihilator, which is `Ann(I)`, is closed, absorbs complex scalars
and is self-adjoint. -/
example :
    letI := I.unitizationModuleOfSMulMem I.smul_mem_of_isClosed
    let J := TwoSidedIdeal.comap (Unitization.inrNonUnitalAlgHom ℂ (compactOperatorIdeal ℂ H))
      (Module.annihilator (Unitization ℂ (compactOperatorIdeal ℂ H)) I).toTwoSided
    IsClosed (J : Set (compactOperatorIdeal ℂ H)) ∧ (∀ (c : ℂ) a, a ∈ J → c • a ∈ J) ∧
      ∀ a, a ∈ J → star a ∈ J := by
  intro J
  have hJ : J = I.annihilator :=
    (I.annihilator_eq_comap_annihilator_unitization_of_smul_mem I.smul_mem_of_isClosed).symm
  rw [hJ]
  exact ⟨I.isClosed_annihilator, fun c _ ↦ I.smul_mem_annihilator c, fun _ ↦ star_mem_annihilator⟩

end CompactOperators
