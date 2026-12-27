/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Finite flat coverings of affine schemes

A finite family of affine scheme morphisms belongs to the flat precoverage exactly when the
product of the corresponding ring maps is faithfully flat. An arbitrary family of affine scheme
morphisms is an fpqc covering exactly when it consists of flat morphisms and has a finite subfamily
for which the product of the ring maps is faithfully flat.

## Main results

* `TauCeti.faithfullyFlat_pi_iff_mem_flat_precoverage`: finite flat coverings.
* `TauCeti.ofArrows_specMap_mem_fpqcPrecoverage_iff`: fpqc coverings.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

universe u

/-- The product of a finite family of ring maps is faithfully flat exactly when the corresponding
family of affine scheme morphisms is flat and jointly surjective. -/
theorem faithfullyFlat_pi_iff_mem_flat_precoverage {ι : Type*} [_root_.Finite ι]
    {A : CommRingCat.{u}} {B : ι → CommRingCat.{u}} (f : ∀ i, A ⟶ B i) :
    (RingHom.pi fun i ↦ (f i).hom).FaithfullyFlat ↔
      Presieve.ofArrows (fun i ↦ Spec (B i)) (fun i ↦ Spec.map (f i)) ∈
        Scheme.precoverage @Flat (Spec A) := by
  refine (faithfullyFlat_pi_iff _).trans ?_
  refine Iff.trans ?_ (Scheme.ofArrows_mem_precoverage_iff (@Flat.{u})
    (f := fun i ↦ Spec.map (f i))).symm
  simp only [Set.mem_range, Spec.map_apply]
  exact and_comm.trans (and_congr Iff.rfl (forall_congr' fun i ↦
    (HasRingHomProperty.Spec_iff (P := @Flat.{u}) (φ := f i)).symm))

/-- **Affine fpqc coverings.** A family of ring maps `f i : A ⟶ B i` gives an fpqc covering of
`Spec A` exactly when all `f i` are flat and `A → ∏ B i` is faithfully flat for a finite
subfamily. -/
theorem ofArrows_specMap_mem_fpqcPrecoverage_iff {ι : Type*} {A : CommRingCat.{u}}
    {B : ι → CommRingCat.{u}} (f : ∀ i, A ⟶ B i) :
    Presieve.ofArrows (fun i ↦ Spec (B i)) (fun i ↦ Spec.map (f i)) ∈
        Scheme.fpqcPrecoverage (Spec A) ↔
      (∀ i, (f i).hom.Flat) ∧
        ∃ s : Finset ι, (RingHom.pi fun i : s ↦ (f i).hom).FaithfullyFlat := by
  classical
  let E : PreZeroHypercover (Spec A) := ⟨ι, fun i ↦ Spec (B i), fun i ↦ Spec.map (f i)⟩
  have hflat (i : ι) : Flat (Spec.map (f i)) ↔ (f i).hom.Flat :=
    HasRingHomProperty.Spec_iff (P := @Flat.{u})
  have hmem : Presieve.ofArrows (fun i ↦ Spec (B i)) (fun i ↦ Spec.map (f i)) ∈
      Scheme.fpqcPrecoverage (Spec A) ↔ QuasiCompactCover E ∧ (∀ x : Spec A, ∃ i,
        x ∈ Set.range (Spec.map (f i))) ∧ ∀ i, Flat (Spec.map (f i)) :=
    and_congr (Scheme.presieve₀_mem_qcPrecoverage_iff (E := E))
      (Scheme.ofArrows_mem_precoverage_iff (@Flat.{u}))
  rw [hmem]
  refine ⟨fun ⟨_, _, h⟩ ↦ ⟨fun i ↦ (hflat i).mp (h i), ?_⟩, fun ⟨h, s, hs⟩ ↦ ?_⟩
  · -- `Spec A` is the union of the images of quasi-compact opens in finitely many `Spec (B i)`.
    obtain ⟨s, hs, V, -, hV⟩ := (isAffineOpen_top (Spec A)).isCompactOpenCovered E
    refine ⟨hs.toFinset, (faithfullyFlat_pi_iff _).mpr ⟨fun i ↦ (hflat i).mp (h i), fun x ↦ ?_⟩⟩
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp (hV.ge (Set.mem_univ x))
    obtain ⟨hi, y, -, hy⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨i, hs.mem_toFinset.mpr hi⟩, y, hy⟩
  · let 𝒰 : (Spec A).Cover (Scheme.precoverage @Flat.{u}) :=
      { I₀ := s
        X i := Spec (B i)
        f i := Spec.map (f i)
        mem₀ := (faithfullyFlat_pi_iff_mem_flat_precoverage fun i : s ↦ f i).mp hs }
    have (i : s) : QuasiCompact (𝒰.f i) := inferInstanceAs (QuasiCompact (Spec.map (f i)))
    have : Scheme.JointlySurjective (Scheme.precoverage @Flat.{u}) :=
      Scheme.instJointlySurjectivePrecoverage (P := @Flat.{u})
    have : QuasiCompactCover 𝒰.toPreZeroHypercover := .of_finite (𝒰 := 𝒰)
    let φ : 𝒰.toPreZeroHypercover.Hom E := { s₀ i := i, h₀ i := 𝟙 _ }
    exact ⟨.of_hom φ, fun x ↦ ⟨𝒰.idx x, 𝒰.covers x⟩, fun i ↦ (hflat i).mpr (h i)⟩

end TauCeti
