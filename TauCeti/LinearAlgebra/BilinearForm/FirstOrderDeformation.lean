/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.LinearAlgebra.BilinearMap.QuotKer

/-!
# First-order deformations of bilinear forms

Modified port of Leonardo Rastelli's `VOA/Maintained/Foundations/Core/DeformedForm.lean`
in `jcguu95/Lean_VOA`, commit `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`.
See Popov and Rastelli, *Vertex Operator Algebras in Lean*, v1.1 (2026-11-17),
§8.6.1, Proposition 8.18, printed page 383.

For symmetric `B₀` and arbitrary `B₁`, a first-order correction of any vector `s`
exists exactly when `B₁ s` vanishes on the radical `LinearMap.ker B₀`.
The first layer F₁ is this existing kernel submodule. `secondLayer` is F₂:
its vectors belong to F₁ and pair trivially with F₁ under `B₁`.
The criterion only needs reflexivity of `B₀`, which symmetry implies.
Only representability requires finite dimensionality; the obstruction direction does not.
No vertex algebra, rigidity assertion or higher layer is involved.

The induced quotient form is the existing `LinearMap.IsRefl.liftQ₂` applied to
`LinearMap.ker B₀`. Its representative formula is `LinearMap.liftQ₂_mk`, and its
left nondegeneracy is `LinearMap.IsRefl.separatingLeft_liftQ₂_ker` from `QuotKer`.
We reuse those constructions instead of adding a second quotient API.
-/

public section

namespace LinearMap.BilinForm

variable {K E : Type*} [CommSemiring K] [AddCommMonoid E] [Module K E]
  {B₀ B₁ : LinearMap.BilinForm K E}

/-- A first-order correction can exist only if the deformation pairs the vector
trivially with the radical of the reflexive undeformed form. -/
theorem pairing_zero_of_firstOrderLift (hB₀ : LinearMap.IsRefl B₀) {s : E}
    (h : ∃ s₁ : E, ∀ v : E, B₁ s v + B₀ s₁ v = 0) :
    ∀ v ∈ LinearMap.ker B₀, B₁ s v = 0 := by
  rintro v hv
  obtain ⟨s₁, hs₁⟩ := h
  have hv' : B₀ v = 0 := LinearMap.mem_ker.mp hv
  have hzero : B₀ s₁ v = 0 := hB₀.eq_zero (by rw [hv', LinearMap.zero_apply])
  simpa only [hzero, add_zero] using hs₁ v

/-- The second layer F₂: radical vectors whose deformation functional kills F₁.
The first layer F₁ is the native submodule `LinearMap.ker B₀`. -/
def secondLayer (B₀ B₁ : LinearMap.BilinForm K E) : Submodule K E where
  carrier := {s | s ∈ LinearMap.ker B₀ ∧ ∀ v ∈ LinearMap.ker B₀, B₁ s v = 0}
  zero_mem' := ⟨(LinearMap.ker B₀).zero_mem, by simp⟩
  add_mem' := fun ha hb =>
    ⟨(LinearMap.ker B₀).add_mem ha.1 hb.1, fun v hv => by simp [ha.2 v hv, hb.2 v hv]⟩
  smul_mem' := fun c {a} ha =>
    ⟨(LinearMap.ker B₀).smul_mem c ha.1, fun v hv => by simp [ha.2 v hv]⟩

/-- Membership in F₂ consists of membership in F₁ and vanishing of its radical pairing. -/
@[simp]
theorem mem_secondLayer {s : E} : s ∈ secondLayer B₀ B₁ ↔
    s ∈ LinearMap.ker B₀ ∧ ∀ v ∈ LinearMap.ker B₀, B₁ s v = 0 := Iff.rfl

/-- The first two layers are nested. -/
theorem secondLayer_le_ker (B₀ B₁ : LinearMap.BilinForm K E) :
    secondLayer B₀ B₁ ≤ LinearMap.ker B₀ := fun _ hs => hs.1

/-- A radical vector outside F₂ admits no first-order correction, in any dimension. -/
theorem not_firstOrderLift_of_not_mem_secondLayer (hB₀ : LinearMap.IsRefl B₀) {s : E}
    (hs₁ : s ∈ LinearMap.ker B₀) (hs₂ : s ∉ secondLayer B₀ B₁) :
    ¬∃ s₁ : E, ∀ v : E, B₁ s v + B₀ s₁ v = 0 := by
  intro h
  exact hs₂ ⟨hs₁, pairing_zero_of_firstOrderLift hB₀ h⟩

/-- One nonzero radical pairing obstructs every first-order correction, in any dimension. -/
theorem not_firstOrderLift_of_pairing_ne_zero (hB₀ : LinearMap.IsRefl B₀) {s v : E}
    (hv : v ∈ LinearMap.ker B₀) (hsv : B₁ s v ≠ 0) :
    ¬∃ s₁ : E, ∀ v : E, B₁ s v + B₀ s₁ v = 0 := by
  intro h
  exact hsv (pairing_zero_of_firstOrderLift hB₀ h v hv)

/-- A trivial deformation leaves all radical vectors in the second layer. -/
@[simp]
theorem secondLayer_zero (B₀ : LinearMap.BilinForm K E) : secondLayer B₀ 0 = LinearMap.ker B₀ := by
  ext s
  simp

/-- For a nondegenerate undeformed form the second layer is zero, as is the first. -/
theorem secondLayer_eq_bot_of_nondegenerate (hB₀ : B₀.Nondegenerate)
    (B₁ : LinearMap.BilinForm K E) : secondLayer B₀ B₁ = ⊥ := by
  apply le_bot_iff.mp
  exact (secondLayer_le_ker B₀ B₁).trans_eq hB₀.ker_eq_bot

section Quotient

variable {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]

/-- A symmetric form remains symmetric after descent by any submodule of its radical. -/
theorem IsSymm.liftQ₂ {B : LinearMap.BilinForm K E} (hB : B.IsSymm)
    (N : Submodule K E) (hN : N ≤ LinearMap.ker B) :
    (hB.isRefl.liftQ₂ B N hN).IsSymm := by
  constructor
  intro p q
  induction p using Submodule.Quotient.induction_on with | H x => ?_
  induction q using Submodule.Quotient.induction_on with | H y => ?_
  exact hB.eq x y

end Quotient

section Field

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  {B₀ B₁ : LinearMap.BilinForm K E}

/-- For any vector, a first-order correction exists exactly when its deformation
functional kills the radical. Reflexivity of `B₀` suffices; `B₁` remains arbitrary. -/
theorem firstOrderLift_iff [FiniteDimensional K E] (hB₀ : LinearMap.IsRefl B₀) (s : E) :
    (∃ s₁ : E, ∀ v : E, B₁ s v + B₀ s₁ v = 0) ↔
      ∀ v ∈ LinearMap.ker B₀, B₁ s v = 0 := by
  refine ⟨pairing_zero_of_firstOrderLift hB₀, fun h => ?_⟩
  have hmem : -(B₁ s) ∈ (LinearMap.ker B₀).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).mpr fun v hv => by simp [h v hv]
  rw [← hB₀.ker_flip, LinearMap.dualAnnihilator_ker_eq_range_flip,
    LinearMap.flip_flip] at hmem
  obtain ⟨s₁, hs₁⟩ := hmem
  refine ⟨s₁, fun v => ?_⟩
  have : B₀ s₁ v = -(B₁ s v) := by simpa using LinearMap.congr_fun hs₁ v
  rw [this, add_neg_cancel]

/-- An element lies in F₂ exactly when it lies in F₁ and admits a first-order correction. -/
theorem mem_secondLayer_iff_firstOrderLift [FiniteDimensional K E]
    (hB₀ : LinearMap.IsRefl B₀) (s : E) : s ∈ secondLayer B₀ B₁ ↔
      s ∈ LinearMap.ker B₀ ∧ ∃ s₁ : E, ∀ v : E, B₁ s v + B₀ s₁ v = 0 := by
  rw [mem_secondLayer, firstOrderLift_iff hB₀]

end Field

end LinearMap.BilinForm

namespace LinearMap.IsRefl

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Quotienting a reflexive bilinear form by its kernel makes it nondegenerate.
Symmetry and finite dimensionality are unnecessary. -/
theorem nondegenerate_liftQ₂_ker {B : LinearMap.BilinForm R M} (hB : LinearMap.IsRefl B) :
    (hB.liftQ₂ B (LinearMap.ker B) le_rfl).Nondegenerate := by
  have hleft := hB.separatingLeft_liftQ₂_ker
  refine ⟨hleft, fun q hq => hleft q fun p => ?_⟩
  induction q using Submodule.Quotient.induction_on with | H x => ?_
  induction p using Submodule.Quotient.induction_on with | H y => ?_
  exact hB.eq_zero (hq (Submodule.Quotient.mk y))

end LinearMap.IsRefl
