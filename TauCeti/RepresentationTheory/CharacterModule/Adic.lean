/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.CharacterModule.Bidual
public import TauCeti.RepresentationTheory.CharacterModule.Basic
public import TauCeti.RepresentationTheory.Continuous.Adic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.CharacterModule
import TauCeti.Algebra.Module.Torsion.Powers
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Adic character duals of representations

A jointly continuous action on a compact adic module induces a smooth contragredient
action on its continuous characters. Conversely, when right translations are continuous,
the full character module of a smooth representation with finite ideal torsion for a
finitely generated ideal carries a jointly continuous adic action. Both evaluation
pairings are invariant.

This is the untwisted action in compact/discrete coefficient duality. For Cartier duality
one must also act on the values by the cyclotomic character.
-/

public section

open Submodule TauCeti.CharacterModule Filter Topology

namespace Representation

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]

/-- The contragredient action restricted to the `I`-power torsion characters, i.e.
the characters continuous for the `I`-adic topology and discrete target. -/
def adicCharacterDual (ρ : Representation R G M) (I : Ideal R) :
    Representation R G (I.primaryComponent (CharacterModule M)) :=
  ρ.characterDual.subrepresentation _ fun g χ hχ ↦
    I.primaryComponent_map_mem (ρ.characterDual g) ⟨χ, hχ⟩

/-- Forgetting the primary component recovers the ordinary character dual action. -/
@[simp]
theorem coe_adicCharacterDual_apply (ρ : Representation R G M) (I : Ideal R) (g : G)
    (χ : I.primaryComponent (CharacterModule M)) :
    (ρ.adicCharacterDual I g χ).val = ρ.characterDual g χ.val :=
  (rfl)

/-- Evaluation into the double dual of an adic representation is equivariant. -/
@[simp]
theorem characterDual_adicCharacterDual_adicEval (ρ : Representation R G M) (I : Ideal R)
    (g : G) (x : M) :
    (ρ.adicCharacterDual I).characterDual g (adicEval M I x) = adicEval M I (ρ g x) := by
  ext χ
  simp

/-- Evaluation into the double dual of a discrete representation is equivariant. -/
@[simp]
theorem adicCharacterDual_characterDual_discreteEval (ρ : Representation R G M)
    {I : Ideal R} (hM : I.primaryComponent M = ⊤) (g : G) (x : M) :
    ρ.characterDual.adicCharacterDual I g (discreteEval hM x) = discreteEval hM (ρ g x) := by
  ext χ
  simp

variable [TopologicalSpace G]

/-- Joint continuity on a compact adic module gives open stabilizers on its adic
character dual. No assumption on the size of the residue ring is needed. -/
theorem isSmooth_adicCharacterDual (ρ : Representation R G M) (I : Ideal R)
    [@CompactSpace M (I.adicModuleTopology M)]
    (hρ : letI := I.adicModuleTopology M; Continuous fun p : G × M ↦ ρ p.1 p.2) :
    IsSmooth (ρ.adicCharacterDual I) := by
  let := I.adicModuleTopology M
  refine ⟨fun χ ↦ ?_⟩
  have hχ := (χ.val.isLocallyConstant_iff_mem_primaryComponent I).mpr χ.property
  -- Test the stabilizer at g⁻¹ so that no continuity assumption on inversion is needed.
  have ho : IsLocallyConstant fun g : G ↦ ρ.characterDual g⁻¹ χ.val := by
    apply IsLocallyConstant.of_uncurry_coe
    simp only [characterDual_apply_apply, inv_inv]
    exact hχ.comp_continuous hρ
  have he : ((ρ.adicCharacterDual I).stabilizer χ : Set G) =
      (fun g : G ↦ ρ.characterDual g⁻¹ χ.val) ⁻¹' {χ.val} := by
    ext g
    rw [SetLike.mem_coe, ← inv_mem_iff, mem_stabilizer, Subtype.ext_iff,
      coe_adicCharacterDual_apply]
    rfl
  rw [he]
  exact ho.isOpen_fiber χ.val

variable [ContinuousConstSMul Gᵐᵒᵖ G]

/-- Suppose right translations on `G` are continuous and `I` is finitely generated.
If a smooth module `M` has finitely generated `I`-torsion, the reduction modulo `I`
of its full character dual is smooth. -/
theorem isSmooth_characterDual_quotientSMulTop
    (ρ : Representation R G M) [IsSmooth ρ] {I : Ideal R} (hI : I.FG)
    [Module.Finite R (torsionBySet R M I)] :
    IsSmooth (ρ.characterDual.quotientSMulTop I) := by
  obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin (R := R) (M := torsionBySet R M I)
  have h : ∀ᶠ g in 𝓝 (1 : G), ∀ i, g ∈ ρ.stabilizer (a i).val :=
    eventually_all.mpr fun i ↦ (IsSmooth.isOpen_stabilizer (ρ := ρ) (a i).val).mem_nhds
      (Subgroup.one_mem _)
  refine ⟨fun t ↦ isOpen_iff_mem_nhds.mpr fun g hg ↦ ?_⟩
  obtain ⟨χ, rfl⟩ := (I • ⊤ : Submodule R (CharacterModule M)).mkQ_surjective t
  have ht : Tendsto (· * g⁻¹) (𝓝 g) (𝓝 (1 : G)) := by
    rw [← mul_inv_cancel g]
    exact (continuous_const_smul (MulOpposite.op g⁻¹)).tendsto g
  filter_upwards [ht.eventually h] with y hy
  apply (mul_mem_cancel_right (inv_mem hg)).mp
  rw [mem_stabilizer, mkQ_apply, quotientSMulTop_apply_mk]
  apply (torsionBySetDualEquiv M hI).injective
  have he : ρ (y * g⁻¹)⁻¹ ∘ₗ (torsionBySet R M I).subtype = (torsionBySet R M I).subtype :=
    LinearMap.ext_on_range ha fun i ↦ mem_stabilizer.mp (inv_mem (hy i))
  ext x
  rw [hI.torsionBySetDualEquiv_apply_mk, hI.torsionBySetDualEquiv_apply_mk,
    characterDual_apply_apply]
  exact congrArg χ (DFunLike.congr_fun he x)

/-- When right translations on `G` are continuous, a smooth action with finite first
torsion layer for a finitely generated ideal induces a jointly continuous action on
the full character dual in its adic topology. -/
theorem continuous_characterDual_adicModuleTopology
    (ρ : Representation R G M) [IsSmooth ρ] {I : Ideal R} (hI : I.FG)
    [Finite (torsionBySet R M I)] :
    letI := I.adicModuleTopology (CharacterModule M)
    Continuous fun p : G × CharacterModule M ↦ ρ.characterDual p.1 p.2 :=
  (continuous_adicModuleTopology_iff _ _).mpr fun n ↦
    have := hI.finite_torsionBySet_pow (M := M) n
    ρ.isSmooth_characterDual_quotientSMulTop hI.pow

end Representation
