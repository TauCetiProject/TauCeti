/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Examples.RepresentationTheory.BrauerNesbitt
public import TauCeti.RepresentationTheory.Lattice.Finite
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Examples for the finiteness of stable lattices

* The finiteness theorem over `ℚ_ℓ`: a semisimple representation of a group on a
  finite-dimensional `ℚ_ℓ`-vector space has finitely many stable `ℤ_ℓ`-lattices up to equivariant
  automorphism.
* Semisimplicity cannot be dropped. Let `O` be a domain with fraction field `K`, not a field, for
  instance a discrete valuation ring, and let its additive group act on `K²` through `(1 x; 0 1)`.
  The lattices `O e₀ ⊕ r ^ k O e₁`, for a nonzero nonunit `r` and `k ≥ 0`, are stable and pairwise
  inequivalent, because an equivariant automorphism has the form `(α β; 0 α)`.
  This is `infinite_quotient_stableLatticeSetoid_integralUnipotent`.
* The zero submodule of a nonzero space is invariant, but it is not a stable lattice.
-/

public section

open IsLocalRing Submodule

namespace TauCeti.StableLatticeExample

/-- Finiteness of stable lattices in a semisimple `ℓ`-adic representation, with the semisimplicity
stated for the module over the group algebra. -/
example {ℓ : ℕ} [Fact ℓ.Prime] {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ_[ℓ] V]
    [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] Γ V)
    [h : IsSemisimpleModule (MonoidAlgebra ℚ_[ℓ] Γ) ρ.asModule] :
    ∃ F : Finset (Submodule ℤ_[ℓ] V), (∀ L ∈ F, ρ.IsStableLattice L) ∧
      ∀ L, ρ.IsStableLattice L → ∃ L₀ ∈ F, ∃ e : ρ.Equiv ρ,
        L₀.map (e.toLinearMap.restrictScalars ℤ_[ℓ]) = L :=
  have := ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.2 h
  Representation.finite_quotient_stableLatticeSetoid_iff.1
    Representation.finite_quotient_stableLatticeSetoid_of_isSemisimpleRepresentation

/-- The zero submodule of a nonzero space is not a stable lattice. -/
example {O K G V : Type*} [CommRing O] [Field K] [Algebra O K] [Monoid G] [AddCommGroup V]
    [Module K V] [Module O V] [IsScalarTower O K V] [Nontrivial V] (ρ : Representation K G V) :
    ¬ρ.IsStableLattice (⊥ : Submodule O V) := fun h ↦ by
  simpa using h.span_eq_top

/-! ### Semisimplicity is needed -/

section Unipotent

open Examples.RepresentationTheory.BrauerNesbitt

variable (O K : Type*) [CommRing O] [Field K] [Algebra O K]

/-- The representation `x ↦ (1 x; 0 1)` of the additive group of `O` on `K²`. -/
noncomputable def integralUnipotent : Representation K (Multiplicative O) (Fin 2 → K) :=
  (unipotent K).comp (AddMonoidHom.toMultiplicative (algebraMap O K).toAddMonoidHom)

variable {O K}

/-- The element `x` acts by `(v₀, v₁) ↦ (v₀ + x v₁, v₁)`. -/
theorem integralUnipotent_apply (x : Multiplicative O) (v : Fin 2 → K) :
    integralUnipotent O K x v = ![v 0 + algebraMap O K x.toAdd * v 1, v 1] := by
  ext i
  fin_cases i <;> simp [integralUnipotent, dotProduct, Fin.sum_univ_two]

/-- An equivariant automorphism of `K²` has the form `(α β; 0 α)`. -/
theorem _root_.Representation.Equiv.exists_integralUnipotent_apply
    (e : (integralUnipotent O K).Equiv (integralUnipotent O K)) :
    ∃ α : K, e ![1, 0] = ![α, 0] ∧ ∀ v, e v 1 = α * v 1 := by
  -- `e₀ = ρ(1) e₁ - e₁`, so `e e₀ = ρ(1) (e e₁) - e e₁`
  have h₀ : e ![1, 0] = ![e ![0, 1] 1, 0] := by
    have h := e.toIntertwiningMap.isIntertwining _ _ (Multiplicative.ofAdd 1) ![0, 1]
    have h' : integralUnipotent O K (Multiplicative.ofAdd 1) ![0, 1] = ![1, 0] + ![0, 1] := by
      rw [integralUnipotent_apply]
      simp
    rw [h', map_add, ← eq_sub_iff_add_eq, integralUnipotent_apply] at h
    refine h.trans ?_
    ext i
    fin_cases i <;> simp
  refine ⟨_, h₀, fun v ↦ ?_⟩
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul, h₀]
  simp [mul_comm]

variable (K) in
/-- The lattice `O e₀ ⊕ r O e₁` in `K²`. -/
def diagonalLattice (r : O) : Submodule O (Fin 2 → K) :=
  span O {![1, 0], ![0, algebraMap O K r]}

/-- The elements of `O e₀ ⊕ r O e₁`. -/
theorem mem_diagonalLattice_iff {r : O} {v : Fin 2 → K} :
    v ∈ diagonalLattice K r ↔ ∃ a b : O, ![algebraMap O K a, algebraMap O K (b * r)] = v := by
  rw [diagonalLattice, mem_span_pair]
  refine exists₂_congr fun a b ↦ Eq.congr_left ?_
  ext i
  fin_cases i <;> simp [← algebraMap_smul K]

variable [IsFractionRing O K]

/-- For `r ≠ 0` the lattice `O e₀ ⊕ r O e₁` is stable. -/
theorem isStableLattice_diagonalLattice {r : O} (hr : r ≠ 0) :
    (integralUnipotent O K).IsStableLattice (diagonalLattice K r) where
  isFullLattice := by
    have hr' : algebraMap O K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 hr
    refine isFullLattice_span (Set.toFinite _) (eq_top_iff.2 fun v _ ↦
      mem_span_pair.2 ⟨v 0, v 1 / algebraMap O K r, ?_⟩)
    ext i
    fin_cases i <;> simp [hr']
  apply_mem x v hv := by
    obtain ⟨a, b, rfl⟩ := mem_diagonalLattice_iff.1 hv
    refine mem_diagonalLattice_iff.2 ⟨a + x.toAdd * (b * r), b, ?_⟩
    simp [integralUnipotent_apply]

/-- If an equivariant automorphism carries `O e₀ ⊕ r O e₁` onto `O e₀ ⊕ s O e₁`, then `s`
divides `r`. -/
theorem _root_.Representation.Equiv.dvd_of_map_diagonalLattice_eq {r s : O}
    (e : (integralUnipotent O K).Equiv (integralUnipotent O K))
    (h : (diagonalLattice K r).map (e.toLinearMap.restrictScalars O) = diagonalLattice K s) :
    s ∣ r := by
  have hinj := IsFractionRing.injective O K
  obtain ⟨α, hα₀, hα⟩ := e.exists_integralUnipotent_apply
  have hmem {v} (hv : v ∈ diagonalLattice K r) : e v ∈ diagonalLattice K s := h ▸ mem_map_of_mem hv
  -- `α` is a unit of `O`: a multiple `c α` with `c ∈ O` is `1`
  have h₀ : ![(1 : K), 0] ∈ diagonalLattice K s := mem_diagonalLattice_iff.2 ⟨1, 0, by simp⟩
  rw [← h] at h₀
  obtain ⟨v, hv, hve⟩ := h₀
  obtain ⟨c, b, rfl⟩ := mem_diagonalLattice_iff.1 hv
  have hα' : α ≠ 0 := by
    rintro rfl
    have := e.injective (hα₀.trans (by simp : _ = e 0))
    simpa using congrFun this 0
  have hb : algebraMap O K (b * r) = 0 := by
    have := (hα _).symm.trans (congrFun hve 1)
    simpa [hα'] using this
  have hc : algebraMap O K c * α = 1 := by
    have h₁ : ![algebraMap O K c, algebraMap O K (b * r)] = algebraMap O K c • ![(1 : K), 0] := by
      ext i
      fin_cases i <;> simp [hb, -algebraMap_smul]
    have := congrFun hve 0
    rw [LinearMap.restrictScalars_apply, h₁, map_smul] at this
    simpa [hα₀] using this
  -- compare second coordinates of the image of `r e₁`
  obtain ⟨a', b', h'⟩ := mem_diagonalLattice_iff.1
    (hmem (mem_diagonalLattice_iff.2 ⟨0, 1, rfl⟩))
  have h₂ : algebraMap O K (b' * s) = α * algebraMap O K r := by
    simpa using (congrFun h' 1).trans (hα _)
  refine ⟨c * b', hinj ?_⟩
  rw [mul_comm s, mul_assoc, map_mul, h₂, ← mul_assoc, hc, one_mul]

/-- **Semisimplicity is needed.** Let `O` be a domain which is not a field, with fraction field `K`.
The representation `x ↦ (1 x; 0 1)` of the additive group of `O` on `K²` has infinitely many classes
of stable lattices: the lattices `O e₀ ⊕ r ^ k O e₁`, for a nonzero nonunit `r` and `k ≥ 0`, are
pairwise inequivalent. -/
theorem infinite_quotient_stableLatticeSetoid_integralUnipotent (hO : ¬IsField O) :
    Infinite (Quotient (Representation.stableLatticeSetoid O (integralUnipotent O K))) := by
  have := IsDomain.of_faithfulSMul O K
  obtain ⟨r, hr, hru⟩ := Ring.exists_not_isUnit_of_not_isField hO
  refine Infinite.of_injective (fun k : ℕ ↦ Quotient.mk _
    ⟨diagonalLattice K (r ^ k), isStableLattice_diagonalLattice (pow_ne_zero k hr)⟩)
    fun j k hjk ↦ ?_
  have h := Quotient.exact hjk
  obtain ⟨e, he⟩ := Representation.stableLatticeSetoid_iff.1 h
  obtain ⟨e', he'⟩ := Representation.stableLatticeSetoid_iff.1 (Setoid.symm' _ h)
  exact le_antisymm
    ((pow_dvd_pow_iff hr hru).1 (e'.dvd_of_map_diagonalLattice_eq he'))
    ((pow_dvd_pow_iff hr hru).1 (e.dvd_of_map_diagonalLattice_eq he))

end Unipotent

end TauCeti.StableLatticeExample
