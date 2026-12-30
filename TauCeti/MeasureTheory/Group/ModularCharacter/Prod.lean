/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Data.Finset.NoncommProd
import TauCeti.MeasureTheory.Group.ModularCharacter.ProperMap

/-!
# The modular character of a product of groups

For locally compact groups `G` and `H` the modular character of `G × H` is
`Δ (g, h) = Δ g * Δ h`, and for a finite family of locally compact groups `G i` the modular
character of `Π i, G i` is `Δ x = ∏ i, Δ (x i)`. In particular finite products of unimodular groups
are unimodular. No countability is assumed, so the product of Borel measures need not be a Borel
measure on the product group.

The analogue for restricted products is `RestrictedProduct.modularCharacter_eq_finprod`.

## Main results

* `TauCeti.modularCharacter_prod`, `TauCeti.modularCharacter_pi`: the modular character of a product
  of two groups, and of a finite product of groups.
* `TauCeti.modularCharacter_prod_eq_one`, `TauCeti.modularCharacter_pi_eq_one`: products of
  unimodular groups are unimodular.
-/

public section

open MeasureTheory.Measure (modularCharacter)
open Set
open scoped NNReal Topology

namespace TauCeti

section Prod

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H]

private theorem modularCharacter_inl (g : G) :
    modularCharacter (g, (1 : H)) = modularCharacter g := by
  obtain ⟨D, hDc, hD⟩ := exists_compact_mem_nhds (1 : H)
  refine ((MonoidHom.fst G H).modularCharacter_apply_of_isCompact_preimage_inter continuous_fst
    (C := Prod.snd ⁻¹' D)
    ⟨1, mem_interior_iff_mem_nhds.2 (continuous_snd.continuousAt.preimage_mem_nhds hD)⟩
    (fun K hK ↦ ?_) (fun b ↦ ⟨(b, 1), by simp⟩) (g := (g, 1)) (by simp)).symm
  simpa [Set.prod_eq] using hK.prod hDc

/-- **The modular character of a product of two groups** is `Δ (g, h) = Δ g * Δ h`. -/
@[simp]
theorem modularCharacter_prod (x : G × H) :
    modularCharacter x = modularCharacter x.1 * modularCharacter x.2 := by
  have hinr : modularCharacter ((1 : G), x.2) = modularCharacter x.2 := by
    rw [← modularCharacter_inl (H := G) x.2]
    exact (ContinuousMulEquiv.mk' (.prodComm H G) fun _ _ ↦ rfl).modularCharacter_apply (x.2, 1)
  rw [← modularCharacter_inl (H := H) x.1, ← hinr, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- **A product of two unimodular groups is unimodular.** -/
theorem modularCharacter_prod_eq_one (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hH : (modularCharacter : H →* ℝ≥0) = 1) : (modularCharacter : G × H →* ℝ≥0) = 1 := by
  ext x
  simp [hG, hH]

end Prod

section Pi

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)]

private theorem modularCharacter_mulSingle [Finite ι] [DecidableEq ι] (i : ι) (g : G i) :
    modularCharacter (Pi.mulSingle i g : ∀ i, G i) = modularCharacter g := by
  choose D hDc hD using fun j ↦ exists_compact_mem_nhds (1 : G j)
  have hne {j : ι} (hj : j ∈ ({i}ᶜ : Set ι)) (b : G i) : Pi.mulSingle i b j = 1 :=
    Pi.mulSingle_eq_of_ne hj b
  have h := (Pi.evalMonoidHom G i).modularCharacter_apply_of_isCompact_preimage_inter
    (continuous_apply i) (C := ({i}ᶜ : Set ι).pi D)
    ⟨1, mem_interior_iff_mem_nhds.2 (set_pi_mem_nhds (toFinite _) fun j _ ↦ hD j)⟩
    (fun K hK ↦ ?_)
    (fun b ↦ ⟨Pi.mulSingle i b, by simp, fun x ↦ forall₂_congr fun j hj ↦ by simp [hne hj]⟩)
    (g := Pi.mulSingle i g) (fun x ↦ forall₂_congr fun j hj ↦ by simp [hne hj])
  · simpa using h.symm
  · rw [show Pi.evalMonoidHom G i ⁻¹' K ∩ ({i}ᶜ : Set ι).pi D = univ.pi (Function.update D i K) from
      (univ_pi_update i D K fun _ s ↦ s).symm]
    refine isCompact_univ_pi fun j ↦ ?_
    obtain rfl | hj := eq_or_ne j i
    · simpa using hK
    · simpa [hj] using hDc j

/-- **The modular character of a finite product of groups** is `Δ x = ∏ i, Δ (x i)`. -/
@[simp]
theorem modularCharacter_pi [Fintype ι] (x : ∀ i, G i) :
    modularCharacter x = ∏ i, modularCharacter (x i) := by
  classical
  have h : (modularCharacter : (∀ i, G i) →* ℝ≥0) =
      ∏ i, modularCharacter.comp (Pi.evalMonoidHom G i) := by
    refine MonoidHom.pi_ext fun i g ↦ ?_
    rw [modularCharacter_mulSingle, _root_.prod_apply, Finset.prod_eq_single i] <;>
      simp +contextual [Pi.mulSingle_eq_of_ne]
  simp [h]

/-- **A finite product of unimodular groups is unimodular.** -/
theorem modularCharacter_pi_eq_one [Finite ι]
    (h : ∀ i, (modularCharacter : G i →* ℝ≥0) = 1) :
    (modularCharacter : (∀ i, G i) →* ℝ≥0) = 1 := by
  cases nonempty_fintype ι
  ext x
  simp [h]

end Pi

end TauCeti
