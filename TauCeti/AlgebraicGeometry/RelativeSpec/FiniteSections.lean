/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.RelativeSpec.Counit
import TauCeti.AlgebraicGeometry.RelativeSpec.AlgebraGenerators

/-!
# Finiteness of sections of affine morphisms

An affine scheme of finite type over a proper scheme over a finite ring has
finitely many sections. A section is determined by its values on a coherent
module of algebra generators. These values form a morphism to the structure
sheaf, and properness makes the set of such morphisms finite.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- An affine finite-type morphism to a scheme proper over a finite ring has
finitely many sections. -/
theorem finite_sections_of_isProper (R : Type u) [CommRing R] [Finite R]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (f : Y ⟶ X) [IsAffineHom f] [LocallyOfFiniteType f] :
    Finite {s : X ⟶ Y // s ≫ f = 𝟙 X} := by
  let A := f.pushforwardStructureAlgebra
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have : LocallyOfFiniteType A.relativeSpecToBase := by
    rw [← f.relativeSpecFunctionsToScheme_comp]
    infer_instance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of R))
  obtain ⟨F, _, m, hm⟩ := A.exists_epi_symmetricAlgebraLift
  have : F.obj.IsFinitePresentation :=
    (Scheme.Modules.isPseudoCoherent_of_isLocallyNoetherian F.obj).isFinitePresentation
  let N := Scheme.Hom.pushforwardStructureAlgebra (𝟙 X)
  let e : N.X ≅ 𝟙_ X.Modules := (Scheme.Modules.pushforwardId X).app _
  have : N.X.IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso e.symm inferInstance
  let : Finite (F.obj ⟶ N.X) := Scheme.Modules.finite_hom_of_isProper R F.obj N.X
  have : Finite (A ⟶ N) := by
    refine Finite.of_injective (fun a : A ⟶ N ↦ (m ≫ a.hom.hom : F.obj ⟶ N.X))
      fun a b hab ↦ ?_
    apply (CommMon.forget X.Modules).map_injective
    apply (cancel_epi (symmetricAlgebraLift m).hom.hom).mp
    have h := congrArg (symmetricAlgebraLift (B := N)) hab
    rw [← symmetricAlgebraLift_comp m a, ← symmetricAlgebraLift_comp m b] at h
    exact congrArg (fun α ↦ α.hom.hom) h
  have := Finite.of_equiv _ (A.relativeSpecHomEquiv (𝟙 X)).symm
  refine Finite.of_injective (fun s : {s : X ⟶ Y // s ≫ f = 𝟙 X} ↦
    (⟨s.val ≫ f.relativeSpecFunctionsIso.inv, by
      rw [Category.assoc, ← f.relativeSpecFunctionsToScheme_comp,
        ← f.relativeSpecFunctionsIso_hom, Iso.inv_hom_id_assoc, s.property]⟩ :
      {t : X ⟶ A.relativeSpec // t ≫ A.relativeSpecToBase = 𝟙 X})) fun a b h ↦ ?_
  exact Subtype.ext ((cancel_mono f.relativeSpecFunctionsIso.inv).mp (congrArg Subtype.val h))

end AlgebraicGeometry.Scheme.Hom
