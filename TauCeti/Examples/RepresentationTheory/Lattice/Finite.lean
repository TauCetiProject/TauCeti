/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Algebra.Module.Lattice.ZPowLattice
public import TauCeti.Examples.RepresentationTheory.BrauerNesbitt
public import TauCeti.RepresentationTheory.Lattice.Finite
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Examples for the finiteness of stable lattices

* The finiteness theorem over `ℚ_ℓ`: a semisimple representation of a group on a
  finite-dimensional `ℚ_ℓ`-vector space has finitely many stable `ℤ_ℓ`-lattices up to equivariant
  automorphism.
* Semisimplicity cannot be dropped. Let `O` be a domain which is not a field, contained in a field
  `K`, for instance a discrete valuation ring in its fraction field, and let its additive group act
  on `K²` through `(1 x; 0 1)`. The lattices `O e₀ ⊕ r ^ k O e₁`, for a nonzero nonunit `r` and
  `k ≥ 0`, are stable and pairwise inequivalent, because an equivariant automorphism has the form
  `(α β; 0 α)`.
  This is `infinite_quotient_stableLatticeSetoid_integralUnipotent`.
* The zero submodule of a nonzero space is invariant, but it is not a stable lattice.
-/

public section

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

variable (O K : Type*) [CommRing O] [CommRing K] [Algebra O K]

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

end Unipotent

section Lattice

variable {O K : Type*} [CommRing O] [Field K] [Algebra O K] [FaithfulSMul O K] {r : O} {π : Kˣ}

/-- For a nonzero `r`, with image `π` in `K`, the lattice `O e₀ ⊕ r ^ k O e₁` is stable. -/
theorem isStableLattice_zpowLattice (hπ : (π : K) = algebraMap O K r) (k : ℕ) :
    (integralUnipotent O K).IsStableLattice ((Pi.basisFun K (Fin 2)).zpowLattice O π ![0, k]) where
  isFullLattice := inferInstance
  apply_mem x v hv := by
    simp only [Module.Basis.mem_zpowLattice, Fin.forall_fin_two, integralUnipotent_apply] at hv ⊢
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hv
    refine ⟨⟨a + x.toAdd * (r ^ k * b), ?_⟩, b, by simpa using hb⟩
    simp [ha, hb, ← hπ]

/-- If an equivariant automorphism carries `O e₀ ⊕ r ^ j O e₁` onto `O e₀ ⊕ r ^ k O e₁`, then
`r ^ k` divides `r ^ j`. -/
theorem _root_.Representation.Equiv.pow_dvd_pow_of_map_zpowLattice_eq
    (hπ : (π : K) = algebraMap O K r) {j k : ℕ}
    (e : (integralUnipotent O K).Equiv (integralUnipotent O K))
    (h : ((Pi.basisFun K (Fin 2)).zpowLattice O π ![0, j]).map (e.toLinearMap.restrictScalars O) =
      (Pi.basisFun K (Fin 2)).zpowLattice O π ![0, k]) :
    r ^ k ∣ r ^ j := by
  obtain ⟨α, -, hα⟩ := e.exists_integralUnipotent_apply
  obtain ⟨β, hβ₀, hβ⟩ := e.symm.exists_integralUnipotent_apply
  have hβα : β * α = 1 := by
    simpa [hα] using (hβ (e ![0, 1])).symm
  -- `β` lies in `O`, since `e⁻¹ e₀ = β e₀` lies in the first lattice
  have hmem : e.symm ![1, 0] ∈ (Pi.basisFun K (Fin 2)).zpowLattice O π ![0, j] := by
    have h₀ : ![1, 0] ∈ (Pi.basisFun K (Fin 2)).zpowLattice O π ![0, k] := by
      simp [Fin.forall_fin_two]
    obtain ⟨v, hv, hve⟩ := h ▸ h₀
    rw [← hve]
    simpa using hv
  obtain ⟨c, hc⟩ : β ∈ Set.range (algebraMap O K) := by
    simpa [hβ₀] using Module.Basis.mem_zpowLattice.1 hmem 0
  -- compare second coordinates of the image of `r ^ j e₁`
  have hr : ![0, algebraMap O K r ^ j] ∈ (Pi.basisFun K (Fin 2)).zpowLattice O π ![0, j] := by
    simp [Fin.forall_fin_two, ← hπ]
  obtain ⟨d, hd⟩ := Module.Basis.mem_zpowLattice.1 (h ▸ Submodule.mem_map_of_mem hr) 1
  replace hd : algebraMap O K r ^ k * algebraMap O K d = α * algebraMap O K r ^ j := by
    rw [hd]
    simp [hα, ← hπ]
  refine ⟨c * d, FaithfulSMul.algebraMap_injective O K ?_⟩
  simp only [map_mul, map_pow, hc]
  linear_combination (-algebraMap O K r ^ j) * hβα - β * hd

/-- **Semisimplicity is needed.** Let `O` be a domain which is not a field, contained in a
field `K`, for instance its fraction field. The representation `x ↦ (1 x; 0 1)` of the additive
group of `O` on `K²` has infinitely many classes of stable lattices: the lattices
`O e₀ ⊕ r ^ k O e₁`, for a nonzero nonunit `r` and `k ≥ 0`, are pairwise inequivalent. -/
theorem infinite_quotient_stableLatticeSetoid_integralUnipotent (hO : ¬IsField O) :
    Infinite (Quotient (Representation.stableLatticeSetoid O (integralUnipotent O K))) := by
  have := IsDomain.of_faithfulSMul O K
  obtain ⟨r, hr, hru⟩ := Ring.exists_not_isUnit_of_not_isField hO
  let π : Kˣ := .mk0 (algebraMap O K r)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).2 hr)
  have hπ : (π : K) = algebraMap O K r := Units.val_mk0 _
  refine Infinite.of_injective
    (fun k : ℕ ↦ Quotient.mk _ ⟨_, isStableLattice_zpowLattice hπ k⟩) fun j k hjk ↦ ?_
  have h := Quotient.exact hjk
  obtain ⟨e, he⟩ := Representation.stableLatticeSetoid_iff.1 h
  obtain ⟨e', he'⟩ := Representation.stableLatticeSetoid_iff.1 (Setoid.symm' _ h)
  exact le_antisymm
    ((pow_dvd_pow_iff hr hru).1 (e'.pow_dvd_pow_of_map_zpowLattice_eq hπ he'))
    ((pow_dvd_pow_iff hr hru).1 (e.pow_dvd_pow_of_map_zpowLattice_eq hπ he))

end Lattice

end TauCeti.StableLatticeExample
