/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Pullbacks
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import Mathlib.CategoryTheory.Sites.Coverage

/-!
# The fpqc sheaf condition

A presheaf on the affine site `(CommAlgCat R)ᵒᵖ` is a sheaf for the algebraic fpqc topology iff
it satisfies the sheaf condition for every finite family of flat algebra maps `A ⟶ Bᵢ` with
`A → ∏ Bᵢ` faithfully flat. Since the fpqc covering families are stable under base change, no
further pullbacks are needed. For a single faithfully flat map `φ : A ⟶ B` the sheaf condition is
the equalizer condition `F(A) → F(B) ⇉ F(B ⊗_A B)`, where `B ⊗_A B` is the pushout of `φ` along
itself in `CommAlgCat R`.

## Main declarations

* `TauCeti.CommAlgCat.isSheaf_fpqcTopology_iff`: the fpqc sheaf condition reduces to the finite
  covering families.
* `TauCeti.CommAlgCat.isSheaf_fpqcTopology_iff_faithfullyFlat`: the same, phrased with the
  faithfully flat product map.
* `TauCeti.CommAlgCat.isSheafFor_singleton_op_iff`: for a single map `φ : A ⟶ B`, the sheaf
  condition is the equalizer condition for `F(A) → F(B) ⇉ F(B ⊗_A B)`.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- **The fpqc sheaf condition.** A presheaf on `(CommAlgCat R)ᵒᵖ` is an fpqc sheaf iff it is a
sheaf for every finite fpqc covering family. -/
theorem isSheaf_fpqcTopology_iff (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type*) :
    Presieve.IsSheaf (fpqcTopology R) F ↔
      ∀ ⦃X : (CommAlgCat.{u} R)ᵒᵖ⦄ (n : ℕ) (Y : Fin n → (CommAlgCat.{u} R)ᵒᵖ) (g : ∀ i, Y i ⟶ X),
        Presieve.ofArrows Y g ∈ fpqcPrecoverage R X → Presieve.IsSheafFor F (.ofArrows Y g) := by
  rw [fpqcTopology_def, Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  refine ⟨fun h X n Y g hg ↦ h _ hg, fun h X T hT ↦ ?_⟩
  -- A covering presieve contains a finite covering family; its pullbacks are again finite
  -- covering families, so the sheaf condition for the family gives the one for the presieve.
  obtain ⟨-, n, B, f, hfT, hff⟩ := mem_fpqcPrecoverage_iff.mp hT
  have hS : Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op) ∈ fpqcPrecoverage R X :=
    (ofArrows_mem_fpqcPrecoverage_iff_faithfullyFlat _).mpr hff
  rw [Presieve.isSheafFor_iff_generate]
  refine Presieve.isSheafFor_subsieve F (S := Sieve.generate (.ofArrows _ _))
    (Sieve.generate_mono (Presieve.ofArrows_le_iff.mpr hfT)) fun Z g ↦ ?_
  rw [← Sieve.pullbackArrows_comm, ← Presieve.isSheafFor_iff_generate,
    ← Presieve.ofArrows_pullback]
  exact h _ _ _ (by rw [Presieve.ofArrows_pullback]; exact Precoverage.pullbackArrows_mem g hS)

/-- **The fpqc sheaf condition, in terms of algebra maps.** A presheaf on `(CommAlgCat R)ᵒᵖ` is an
fpqc sheaf iff it is a sheaf for every finite family of flat algebra maps `A ⟶ Bᵢ` with
`A → ∏ Bᵢ` faithfully flat. -/
theorem isSheaf_fpqcTopology_iff_faithfullyFlat (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type*) :
    Presieve.IsSheaf (fpqcTopology R) F ↔
      ∀ (A : CommAlgCat.{u} R) (n : ℕ) (B : Fin n → CommAlgCat.{u} R) (f : ∀ i, A ⟶ B i),
        (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat →
          Presieve.IsSheafFor F (.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op)) := by
  rw [isSheaf_fpqcTopology_iff]
  refine ⟨fun h A n B f hf ↦ h _ _ _ ((ofArrows_mem_fpqcPrecoverage_iff_faithfullyFlat _).mpr hf),
    fun h X n Y g hg ↦ ?_⟩
  -- Every arrow of the affine site is the opposite of an algebra map.
  exact h X.unop n (fun i ↦ (Y i).unop) (fun i ↦ (g i).unop)
    ((ofArrows_mem_fpqcPrecoverage_iff_faithfullyFlat g).mp hg)

/-- **The equalizer condition for a single map.** For an algebra map `φ : A ⟶ B`, a presheaf on
`(CommAlgCat R)ᵒᵖ` is a sheaf for `φ` iff `F(A) → F(B) ⇉ F(B ⊗_A B)` is an equalizer, where
`B ⊗_A B` is the pushout of `φ` along itself. -/
theorem isSheafFor_singleton_op_iff (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type*)
    {A B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    Presieve.IsSheafFor F (.singleton φ.op) ↔
      Nonempty (IsLimit (Fork.ofι (F.map φ.op.op) (f := F.map (pushout.inl φ φ).op.op)
        (g := F.map (pushout.inr φ φ).op.op)
        (by simp only [← Functor.map_comp, ← op_comp, pushout.condition]))) := by
  rw [Equalizer.Presieve.isSheafFor_singleton_iff (pushout.cocone φ φ).op
    ((PushoutCocone.isColimitEquivIsLimitOp _) (pushout.isColimit φ φ))]
  -- The legs of the opposite pushout cocone are `(pushout.inl φ φ).op` and
  -- `(pushout.inr φ φ).op` (`PushoutCocone.op_fst`, `PushoutCocone.op_snd`).
  rfl

/-- A faithfully flat algebra map `φ : A ⟶ B` is an fpqc cover, so an fpqc sheaf satisfies the
equalizer condition `F(A) → F(B) ⇉ F(B ⊗_A B)` for it. -/
theorem nonempty_isLimit_fork_of_isSheaf {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type*}
    (hF : Presieve.IsSheaf (fpqcTopology R) F) {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (hφ : φ.hom.toRingHom.FaithfullyFlat) :
    Nonempty (IsLimit (Fork.ofι (F.map φ.op.op) (f := F.map (pushout.inl φ φ).op.op)
      (g := F.map (pushout.inr φ φ).op.op)
      (by simp only [← Functor.map_comp, ← op_comp, pushout.condition]))) :=
  (isSheafFor_singleton_op_iff F φ).mp
    (hF.isSheafFor _ (generate_singleton_op_mem_fpqcTopology φ hφ))

end TauCeti.CommAlgCat
