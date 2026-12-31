/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.GroupTheory.GroupAction.Orbit.Card
public import TauCeti.GroupTheory.SurfaceGroup.Prym.Basic

/-!
# The Putman–Wieland property

For a finite group `H` and a homomorphism `φ : Orientable g n →* H` (a quotient of an orientable
surface group), the algebraic Prym stabilizer `prymStabilizer φ` acts on the compact Prym
cohomology `compactPrymCohomology φ ℂ` through `compactPrymCohomologyRepresentation φ ℂ`.

The **Putman–Wieland property** `PutmanWieland H g n` says that for every surjective `φ` and every
nonzero vector of `compactPrymCohomology φ ℂ`, the orbit under `prymStabilizer φ` is infinite.
The main theorem `putmanWieland_iff_forall_fixedBy_eq_bot` identifies this with the vanishing of
the fixed vectors of every finite-index subgroup of `prymStabilizer φ`, and
`putmanWieland_of_no_surjection` records the vacuous case. The underlying linear-algebra fact,
`infinite_orbit_iff_forall_fixedBy_finiteIndex`, is proved for an arbitrary action with zero and
uses only the orbit–stabilizer theorem.
-/

public section

noncomputable section

open MulAction

namespace TauCeti

/-- For a group action on a pointed type, every nonzero point has infinite orbit if and only if
no nonzero point is fixed by a finite-index subgroup of the acting group. -/
theorem infinite_orbit_iff_forall_fixedBy_finiteIndex {G V : Type*} [Group G] [MulAction G V]
    [Zero V] :
    (∀ v : V, v ≠ 0 → (orbit G v).Infinite) ↔
      ∀ (Γ' : Subgroup G), Γ'.FiniteIndex → ∀ v : V, (∀ g ∈ Γ', g • v = v) → v = 0 := by
  classical
  constructor
  · intro h Γ' hΓ' v hv
    by_contra hv0
    have hstab : Γ' ≤ stabilizer G v := fun g hg ↦ by
      rw [mem_stabilizer_iff]
      exact hv g hg
    have hfinStab : (stabilizer G v).FiniteIndex :=
      @Subgroup.finiteIndex_of_le G _ Γ' (stabilizer G v) hΓ' hstab
    have hfinOrbit : (orbit G v).Finite :=
      (MulAction.finite_orbit_iff_finiteIndex_stabilizer v).2 hfinStab
    exact (h v hv0) hfinOrbit
  · intro h v hv0
    by_contra hnot
    have hfinOrbit : (orbit G v).Finite := Set.not_infinite.mp hnot
    have hfinStab : (stabilizer G v).FiniteIndex :=
      (MulAction.finite_orbit_iff_finiteIndex_stabilizer v).1 hfinOrbit
    have hvzero : v = 0 := h (stabilizer G v) hfinStab v fun g hg ↦ by
      rw [mem_stabilizer_iff] at hg
      exact hg
    exact hv0 hvzero

end TauCeti

namespace TauCeti.SurfaceGroup.Orientable

variable {g n : ℕ} {H : Type*} [Group H]

private instance compactPrymMulAction (φ : Orientable g n →* H) :
    MulAction (prymStabilizer φ) (compactPrymCohomology φ ℂ) where
  smul γ v := compactPrymCohomologyRepresentation φ ℂ γ v
  one_smul v := by
    change compactPrymCohomologyRepresentation φ ℂ 1 v = v
    rw [map_one]
    rfl
  mul_smul γ δ v := by
    change compactPrymCohomologyRepresentation φ ℂ (γ * δ) v =
      compactPrymCohomologyRepresentation φ ℂ γ
        (compactPrymCohomologyRepresentation φ ℂ δ v)
    rw [map_mul]
    rfl

private theorem range_compactPrym_apply (φ : Orientable g n →* H)
    (v : compactPrymCohomology φ ℂ) :
    Set.range (fun γ : prymStabilizer φ ↦ compactPrymCohomologyRepresentation φ ℂ γ v) =
      orbit (prymStabilizer φ) v := by
  ext x
  constructor <;> rintro ⟨γ, rfl⟩ <;> exact ⟨γ, rfl⟩

/-- The algebraic **Putman–Wieland property** for `H, g, n`: for every surjection
`φ : Orientable g n →* H`, every nonzero class in the compact Prym cohomology has infinite orbit
under `prymStabilizer φ`. -/
def PutmanWieland (H : Type*) [Group H] (g n : ℕ) : Prop :=
  ∀ (φ : Orientable g n →* H), Function.Surjective φ →
    ∀ v : compactPrymCohomology φ ℂ, v ≠ 0 →
      (Set.range fun γ : prymStabilizer φ ↦
        compactPrymCohomologyRepresentation φ ℂ γ v).Infinite

/-- The fixed vectors of a subgroup `Γ' ≤ prymStabilizer φ` on the compact Prym cohomology. -/
def fixedBy (φ : Orientable g n →* H) (Γ' : Subgroup (prymStabilizer φ)) :
    Submodule ℂ (compactPrymCohomology φ ℂ) where
  carrier := {v | ∀ γ ∈ Γ', compactPrymCohomologyRepresentation φ ℂ γ v = v}
  zero_mem' := by
    intro γ _
    simp
  add_mem' := by
    intro a b ha hb γ hγ
    simp only [map_add, ha γ hγ, hb γ hγ]
  smul_mem' := by
    intro c a ha γ hγ
    simp only [map_smul, ha γ hγ]

/-- Membership in the fixed-vector submodule is invariance under the subgroup. -/
@[simp]
theorem mem_fixedBy {φ : Orientable g n →* H} {Γ' : Subgroup (prymStabilizer φ)}
    {v : compactPrymCohomology φ ℂ} :
    v ∈ fixedBy φ Γ' ↔ ∀ γ ∈ Γ', compactPrymCohomologyRepresentation φ ℂ γ v = v :=
  Iff.rfl

/-- **Putman–Wieland via fixed vectors.** Every nonzero vector of compact Prym cohomology has
infinite orbit under the Prym stabilizer exactly when every finite-index subgroup of the stabilizer
has no nonzero fixed vector. -/
theorem putmanWieland_iff_forall_fixedBy_eq_zero :
    PutmanWieland H g n ↔
      ∀ (φ : Orientable g n →* H), Function.Surjective φ →
        ∀ Γ' : Subgroup (prymStabilizer φ), Γ'.FiniteIndex →
          ∀ v : compactPrymCohomology φ ℂ,
            (∀ γ ∈ Γ', compactPrymCohomologyRepresentation φ ℂ γ v = v) → v = 0 := by
  constructor
  · intro h φ hφ
    have h' : ∀ v : compactPrymCohomology φ ℂ, v ≠ 0 →
        (orbit (prymStabilizer φ) v).Infinite := by
      intro v hv
      rw [← range_compactPrym_apply φ v]
      exact h φ hφ v hv
    exact (infinite_orbit_iff_forall_fixedBy_finiteIndex
      (G := prymStabilizer φ) (V := compactPrymCohomology φ ℂ)).1 h'
  · intro h φ hφ
    have h' : ∀ (Γ' : Subgroup (prymStabilizer φ)), Γ'.FiniteIndex →
        ∀ v : compactPrymCohomology φ ℂ,
          (∀ γ ∈ Γ', γ • v = v) → v = 0 := by
      intro Γ' hΓ' v hv
      exact h φ hφ Γ' hΓ' v hv
    have h'' := (infinite_orbit_iff_forall_fixedBy_finiteIndex
      (G := prymStabilizer φ) (V := compactPrymCohomology φ ℂ)).2 h'
    intro v hv
    rw [range_compactPrym_apply φ v]
    exact h'' v hv

/-- **Putman–Wieland as vanishing of fixed subspaces**: `V_K^{Γ'} = 0` for every finite-index
subgroup `Γ' ≤ prymStabilizer φ` and every surjective quotient `φ`. -/
theorem putmanWieland_iff_forall_fixedBy_eq_bot :
    PutmanWieland H g n ↔
      ∀ (φ : Orientable g n →* H), Function.Surjective φ →
        ∀ Γ' : Subgroup (prymStabilizer φ), Γ'.FiniteIndex → fixedBy φ Γ' = ⊥ := by
  rw [putmanWieland_iff_forall_fixedBy_eq_zero]
  refine forall_congr' fun φ ↦ forall_congr' fun _hφ ↦ forall_congr' fun Γ' ↦
    forall_congr' fun _hΓ' ↦ ?_
  rw [Submodule.eq_bot_iff]
  constructor
  · intro h v hv
    exact h v (by simpa using hv)
  · intro h v hv
    exact h v (by simpa using hv)

/-- The Putman–Wieland property holds vacuously when no surjection `Orientable g n →* H`
exists. -/
theorem putmanWieland_of_no_surjection
    (h : ¬ ∃ φ : Orientable g n →* H, Function.Surjective φ) : PutmanWieland H g n := by
  intro φ hφ
  exact (h ⟨φ, hφ⟩).elim

end TauCeti.SurfaceGroup.Orientable

end

end
