/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
public import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.Basis.Exact

/-!
# Parameters for vector-valued weak forms with bounded poles

Fix an exponent and a pole bound in each row. Only the intersection of the principal map's
range with the cutoff space consists of realizable data. The map from bounded forms onto this
intersection has the entire principal kernel as its kernel, even at cutoff zero.

* `boundedPrincipalMap` and `exact_inclusion_boundedPrincipalMap` give the short exact
  sequence without finiteness assumptions on the kernel.
* `finrank_boundedWeakForms` counts the parameters when the kernel is finite dimensional.
* `boundedWeakFormParameters` uses bases of the realizable data and the kernel, with arbitrary
  lifts of the former. It gives unique coordinates for actual functions. In particular,
  prescribing coefficients gives linear equations in the two parameter blocks.

The inclusive principal part follows T. Gannon, *The theory of vector-valued modular forms
for the modular group* (arXiv:1310.4458), §3. The parameterization uses
`Module.Basis.ofExactLift` and does not require the index formula or a bijective exponent.
-/

public noncomputable section

open Matrix Module Function
open scoped MatrixGroups

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}
  {η : ι → ℂ} (hη : IsExponent ρ η) (N : ι → ℕ)

local notation "K₀" => LinearMap.ker (gaugePrincipalMap k ρ η hη)
local notation "W₀" => boundedWeakForms k ρ η hη N
local notation "R₀" =>
  (LinearMap.range (gaugePrincipalMap k ρ η hη) ⊓ cutoffParts N : Submodule ℂ (ι → ℕ →₀ ℂ))

/-- The principal map on bounded forms, with codomain the realizable bounded data. -/
def boundedPrincipalMap : W₀ →ₗ[ℂ] R₀ :=
  ((gaugePrincipalMap k ρ η hη).domRestrict W₀).codRestrict R₀ fun F ↦
    ⟨⟨F.val, rfl⟩, gaugePrincipalMap_mem_cutoffParts_iff.mpr F.property⟩

@[simp]
theorem coe_boundedPrincipalMap_apply (F : W₀) :
    (boundedPrincipalMap (k := k) hη N F : ι → ℕ →₀ ℂ) = gaugePrincipalMap k ρ η hη F.val := (rfl)

/-- Every realizable datum satisfying the cutoffs lifts to a bounded form. -/
theorem surjective_boundedPrincipalMap : Surjective (boundedPrincipalMap (k := k) hη N) := by
  rintro ⟨p, ⟨F, rfl⟩, hp⟩
  exact ⟨⟨F, gaugePrincipalMap_mem_cutoffParts_iff.mp hp⟩, Subtype.ext rfl⟩

/-- The inclusion of the full kernel and the bounded principal map are exact. -/
theorem exact_inclusion_boundedPrincipalMap :
    Exact (Submodule.inclusion (ker_gaugePrincipalMap_le_boundedWeakForms hη N))
      (boundedPrincipalMap (k := k) hη N) := by
  intro F
  rw [← Subtype.coe_inj, coe_boundedPrincipalMap_apply, Submodule.coe_zero]
  constructor
  · intro h
    exact ⟨⟨F.val, LinearMap.mem_ker.mpr h⟩, Subtype.ext rfl⟩
  · rintro ⟨G, rfl⟩
    exact LinearMap.mem_ker.mp G.property

section Dimension

variable [FiniteDimensional ℂ (LinearMap.ker (gaugePrincipalMap k ρ η hη))]

/-- A finite principal kernel suffices for finite dimensionality at every cutoff. -/
instance : FiniteDimensional ℂ W₀ :=
  Module.Finite.of_exact (M := ↥K₀) (N := ↥W₀) (P := ↥R₀)
    (R := ℂ) (g := boundedPrincipalMap (k := k) hη N)
    (exact_inclusion_boundedPrincipalMap (k := k) hη N)
    (surjective_boundedPrincipalMap (k := k) hη N)

/-- The dimension counts independent realizable principal parts and kernel parameters. -/
theorem finrank_boundedWeakForms :
    finrank ℂ W₀ = finrank ℂ K₀ + finrank ℂ R₀ :=
  Function.Exact.finrank_eq_add (M := ↥K₀) (N := ↥W₀) (P := ↥R₀)
    (k := ℂ) (g := boundedPrincipalMap (k := k) hη N)
    (exact_inclusion_boundedPrincipalMap (k := k) hη N)
    (Submodule.inclusion_injective _) (surjective_boundedPrincipalMap (k := k) hη N)

/-- Each row contributes at most its pole bound plus one, including the constant term,
in addition to the kernel freedom. -/
theorem finrank_boundedWeakForms_le_finrank_ker_add :
    finrank ℂ W₀ ≤ finrank ℂ K₀ + ∑ j, (N j + 1) := by
  rw [finrank_boundedWeakForms, ← finrank_cutoffParts]
  exact add_le_add le_rfl (Submodule.finrank_mono inf_le_right)

end Dimension

section Parameters

variable {hη N} {α β : Type*} [Fintype α] [Fintype β]
  (p : Basis α ℂ
    (LinearMap.range (gaugePrincipalMap k ρ η hη) ⊓ cutoffParts N : Submodule ℂ (ι → ℕ →₀ ℂ)))
  (H : Basis β ℂ (LinearMap.ker (gaugePrincipalMap k ρ η hη)))
  (X : α → boundedWeakForms k ρ η hη N) (hX : ∀ a, boundedPrincipalMap hη N (X a) = p a)

/-- Coordinates for bounded forms, ordered as realizable principal data followed by kernel
coordinates. The second block depends on the chosen lifts `X`. -/
def boundedWeakFormParameters : ((α → ℂ) × (β → ℂ)) ≃ₗ[ℂ] W₀ :=
  (LinearEquiv.prodComm ℂ _ _) ≪≫ₗ
    (LinearEquiv.sumPiEquivProdPi ℂ β α fun _ ↦ ℂ).symm ≪≫ₗ
    (Basis.ofExactLift (R := ℂ) (A := ↥K₀) (B := ↥W₀) (C := ↥R₀)
      (g := boundedPrincipalMap (k := k) hη N) (Submodule.inclusion_injective _)
      (exact_inclusion_boundedPrincipalMap (k := k) hη N) H p X hX).equivFun.symm

/-- Synthesis in the ambient space of actual weak forms. -/
@[simp]
theorem boundedWeakFormParameters_apply (c : (α → ℂ) × (β → ℂ)) :
    (boundedWeakFormParameters p H X hX c).val =
      (∑ a, c.1 a • (X a).val) + ∑ b, c.2 b • (H b).val := by
  simp only [boundedWeakFormParameters, LinearEquiv.trans_apply, Basis.equivFun_symm_apply,
    Fintype.sum_sum_type, Basis.ofExactLift_inl, Basis.ofExactLift_inr,
    Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.inclusion_apply]
  -- The product swap puts the kernel first in the sum-indexed basis.
  simp [add_comm]

/-- The first coordinate block is determined by the principal part alone. -/
@[simp]
theorem boundedWeakFormParameters_symm_fst (F : W₀) :
    ((boundedWeakFormParameters p H X hX).symm F).1 =
      p.equivFun (boundedPrincipalMap hη N F) := by
  funext a
  simp [boundedWeakFormParameters, Basis.equivFun_apply, Basis.ofExactLift_repr_inr]

/-- The kernel coordinates of a pure kernel element are its original basis coordinates. -/
@[simp]
theorem boundedWeakFormParameters_symm_snd_inclusion (G : K₀) :
    ((boundedWeakFormParameters p H X hX).symm
      (Submodule.inclusion (ker_gaugePrincipalMap_le_boundedWeakForms hη N) G)).2 =
        H.equivFun G := by
  funext b
  simp [boundedWeakFormParameters, Basis.equivFun_apply, Basis.ofExactLift_repr_apply_inl]

/-- The synthesized principal part is independent of the kernel parameters. -/
@[simp]
theorem boundedPrincipalMap_boundedWeakFormParameters (c : (α → ℂ) × (β → ℂ)) :
    boundedPrincipalMap hη N (boundedWeakFormParameters p H X hX c) = p.equivFun.symm c.1 := by
  apply p.equivFun.injective
  rw [← boundedWeakFormParameters_symm_fst p H X hX, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]

/-- Every signed gauge coefficient is a linear expression in the two parameter blocks. -/
theorem gaugeCoeff_boundedWeakFormParameters (c : (α → ℂ) × (β → ℂ)) (j : ι) (n : ℤ) :
    gaugeCoeff η (boundedWeakFormParameters p H X hX c).val j n =
      (∑ a, c.1 a * gaugeCoeff η (X a).val j n) + ∑ b, c.2 b * gaugeCoeff η (H b).val j n := by
  rw [← gaugeCoeffLinearMap_apply hη, boundedWeakFormParameters_apply]
  simp only [map_add, map_sum, map_smul, gaugeCoeffLinearMap_apply, smul_eq_mul]

end Parameters

end TauCeti.PrincipalPartsOfVectorValuedModularForms
