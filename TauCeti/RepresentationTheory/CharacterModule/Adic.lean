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

The contragredient action on the continuous characters of a compact adic module is
smooth. In the opposite direction, the full character module of a smooth representation
with finite ideal torsion for a finitely generated ideal carries a jointly continuous adic action.
Both evaluation pairings are invariant.

This is the untwisted action in compact/discrete coefficient duality. For Cartier duality
one must also act on the values by the cyclotomic character.
-/

public section

open Submodule CharacterModule Filter Topology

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

/-- Each reduction of the full character dual of a smooth module is smooth whenever
the corresponding ideal torsion is finite. -/
theorem isSmooth_characterDual_quotientSMulTop [SeparatelyContinuousMul G]
    (ρ : Representation R G M) [IsSmooth ρ] {I : Ideal R} (hI : I.FG)
    [Finite (torsionBySet R M I)] :
    IsSmooth (ρ.characterDual.quotientSMulTop I) := by
  refine ⟨fun t ↦ ?_⟩
  obtain ⟨χ, rfl⟩ := (I • ⊤ : Submodule R (CharacterModule M)).mkQ_surjective t
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h : ∀ᶠ g in 𝓝 (1 : G), ∀ x : torsionBySet R M I, g ∈ ρ.stabilizer x.val :=
    eventually_all.mpr fun x ↦ (IsSmooth.isOpen_stabilizer (ρ := ρ) x.val).mem_nhds
      (Subgroup.one_mem _)
  filter_upwards [h] with g hg
  rw [SetLike.mem_coe, mem_stabilizer, mkQ_apply, quotientSMulTop_apply_mk]
  apply (torsionBySetDualEquiv M hI).injective
  ext x
  rw [torsionBySetDualEquiv_apply_mk, torsionBySetDualEquiv_apply_mk,
    characterDual_apply_apply, mem_stabilizer.mp ((ρ.stabilizer x.val).inv_mem (hg x))]

/-- A smooth action with finite first torsion layer for a finitely generated ideal
induces a jointly continuous action on the full character dual in its adic topology. -/
theorem continuous_characterDual_adicModuleTopology [SeparatelyContinuousMul G]
    (ρ : Representation R G M) [IsSmooth ρ] {I : Ideal R} (hI : I.FG)
    [Finite (torsionBySet R M I)] :
    letI := I.adicModuleTopology (CharacterModule M)
    Continuous fun p : G × CharacterModule M ↦ ρ.characterDual p.1 p.2 :=
  (continuous_adicModuleTopology_iff _ _).mpr fun n ↦
    have := finite_torsionBySet_pow (M := M) hI n
    ρ.isSmooth_characterDual_quotientSMulTop hI.pow

end Representation
