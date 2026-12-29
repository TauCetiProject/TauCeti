/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron.Exact

/-!
# Consumers of exact Frobenius–Perron dimension formulas

These examples exercise the exact-sequence and morphism-defect API on native categorical
morphisms.  In particular, the projection idempotent on `𝟙 ⊞ 𝟙` has equal source and target
dimensions but is not an isomorphism, so the mono/epi hypothesis in the equal-dimension criteria
cannot be removed.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open TauCeti

universe w w' v u

variable (k : Type w') [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Finite (SimpleClasses C)]

section Basic

example (X Y : C) :
    frobeniusPerronDim k (X ⊞ Y) = frobeniusPerronDim k X + frobeniusPerronDim k Y :=
  frobeniusPerronDim_shortExact k
    (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

example (X Y : C) : IsIso (biprod.inl : X ⟶ X ⊞ Y) ↔ IsZero Y := by
  rw [isIso_iff_frobeniusPerronDim_eq_of_mono k, frobeniusPerronDim_biprod]
  constructor
  · intro h
    apply (frobeniusPerronDim_eq_zero_iff k Y).1
    linarith
  · intro h
    rw [(frobeniusPerronDim_eq_zero_iff k Y).2 h, add_zero]

example (X Y : C) : IsIso (biprod.fst : X ⊞ Y ⟶ X) ↔ IsZero Y := by
  rw [isIso_iff_frobeniusPerronDim_eq_of_epi k, frobeniusPerronDim_biprod]
  constructor
  · intro h
    apply (frobeniusPerronDim_eq_zero_iff k Y).1
    linarith
  · intro h
    rw [(frobeniusPerronDim_eq_zero_iff k Y).2 h, add_zero]

example (X : C) : frobeniusPerronDim k (kernel (𝟙 X)) = 0 :=
  (mono_iff_frobeniusPerronDim_kernel_eq_zero k (𝟙 X)).1 inferInstance

example (X : C) : frobeniusPerronDim k (cokernel (𝟙 X)) = 0 :=
  (epi_iff_frobeniusPerronDim_cokernel_eq_zero k (𝟙 X)).1 inferInstance

open ZeroObject in
example : IsIso (0 : (0 : C) ⟶ (0 : C)) := by
  rw [show (0 : (0 : C) ⟶ (0 : C)) = 𝟙 _ from Subsingleton.elim _ _]
  infer_instance

example : frobeniusPerronDim k (kernel (0 : 𝟙_ C ⟶ 𝟙_ C)) = 1 := by
  rw [frobeniusPerronDim_eq_of_iso k
    (kernelZeroIsoSource (X := 𝟙_ C) (Y := 𝟙_ C)), frobeniusPerronDim_tensorUnit]

example : frobeniusPerronDim k (cokernel (0 : 𝟙_ C ⟶ 𝟙_ C)) = 1 := by
  rw [frobeniusPerronDim_eq_of_iso k
    (cokernelZeroIsoTarget (X := 𝟙_ C) (Y := 𝟙_ C)), frobeniusPerronDim_tensorUnit]

example : ¬IsIso (0 : 𝟙_ C ⟶ 𝟙_ C) := by
  intro h
  have hk :=
    (isIso_iff_frobeniusPerronDim_kernel_eq_zero_and_cokernel_eq_zero k
      (0 : 𝟙_ C ⟶ 𝟙_ C)).1 h |>.1
  rw [frobeniusPerronDim_eq_of_iso k
    (kernelZeroIsoSource (X := 𝟙_ C) (Y := 𝟙_ C)), frobeniusPerronDim_tensorUnit] at hk
  norm_num at hk

end Basic

section Projection

example :
    let p : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C ⊞ 𝟙_ C := biprod.fst ≫ biprod.inl
    p ≫ p = p := by
  dsimp
  simp [Category.assoc]

example :
    let p : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C ⊞ 𝟙_ C := biprod.fst ≫ biprod.inl
    frobeniusPerronDim k (kernel p) = 1 := by
  dsimp
  let e : kernel ((biprod.fst : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C) ≫ biprod.inl) ≅ 𝟙_ C :=
    kernelCompMono (biprod.fst : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C)
      (biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ 𝟙_ C) ≪≫
      (kernelBiprodFstIso : kernel (biprod.fst : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C) ≅ 𝟙_ C)
  rw [frobeniusPerronDim_eq_of_iso k e, frobeniusPerronDim_tensorUnit]

example :
    let p : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C ⊞ 𝟙_ C := biprod.fst ≫ biprod.inl
    frobeniusPerronDim k (Abelian.image p) = 1 := by
  dsimp
  let p : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C ⊞ 𝟙_ C := biprod.fst ≫ biprod.inl
  let e : Abelian.image p ≅ 𝟙_ C :=
    Abelian.imageIsoImage p ≪≫
      (image.isoStrongEpiMono (biprod.fst : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C) biprod.inl rfl).symm
  rw [frobeniusPerronDim_eq_of_iso k e, frobeniusPerronDim_tensorUnit]

example :
    let p : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C ⊞ 𝟙_ C := biprod.fst ≫ biprod.inl
    frobeniusPerronDim k (𝟙_ C ⊞ 𝟙_ C) = frobeniusPerronDim k (𝟙_ C ⊞ 𝟙_ C) ∧
      ¬IsIso p := by
  dsimp
  refine ⟨rfl, ?_⟩
  intro hp
  have hm : Mono ((biprod.fst : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C) ≫ biprod.inl) :=
    @IsIso.mono_of_iso C _ _ _ _ hp
  have hk := (mono_iff_frobeniusPerronDim_kernel_eq_zero k
    ((biprod.fst : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C) ≫ biprod.inl)).1 hm
  let e : kernel ((biprod.fst : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C) ≫ biprod.inl) ≅ 𝟙_ C :=
    kernelCompMono (biprod.fst : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C)
      (biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ 𝟙_ C) ≪≫
      (kernelBiprodFstIso : kernel (biprod.fst : 𝟙_ C ⊞ 𝟙_ C ⟶ 𝟙_ C) ≅ 𝟙_ C)
  rw [frobeniusPerronDim_eq_of_iso k e, frobeniusPerronDim_tensorUnit] at hk
  norm_num at hk

end Projection

section Functor

universe wD vD uD

variable {D : Type uD} [Category.{vD} D] [Abelian D] [MonoidalCategory D]
  [MonoidalPreadditive D] [RigidCategory D] [Linear k D] [IsFiniteSemisimpleCategory D]
  [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
  [EssentiallySmall.{wD} D] [Finite (SimpleClasses D)]

example (F : C ⥤ D) [F.Additive] [F.Monoidal] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {S : ShortComplex C} (hS : S.ShortExact) :
    (frobeniusPerronDim.{wD} k (F.obj S.X₂) =
      frobeniusPerronDim.{wD} k (F.obj S.X₁) + frobeniusPerronDim.{wD} k (F.obj S.X₃)) ∧
    (frobeniusPerronDim.{wD} k (F.obj S.X₂) =
      frobeniusPerronDim.{w} k S.X₁ + frobeniusPerronDim.{w} k S.X₃) :=
  ⟨F.frobeniusPerronDim_map_shortExact hS,
    F.frobeniusPerronDim_map_shortExact_eq_source hS⟩

end Functor
