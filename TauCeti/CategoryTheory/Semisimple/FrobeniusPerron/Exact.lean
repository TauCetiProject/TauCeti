/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Injective
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
public import TauCeti.CategoryTheory.Semisimple.Object

/-!
# Exact-sequence formulas for Frobenius–Perron dimension

In a fusion category every short exact sequence splits.  The existing Frobenius–Perron
character on split `K₀` therefore descends canonically to abelian `K₀`.  Mapping the native
abelian-`K₀` kernel, image, coimage, and cokernel relations through this additive lift gives
rank–nullity and defect formulas for every morphism, without a monomorphism or epimorphism
hypothesis.

Positivity then identifies monomorphisms and epimorphisms by the dimensions of their kernels and
cokernels.  In particular, a monomorphism or epimorphism between objects of equal
Frobenius–Perron dimension is an isomorphism.  Equality of the dimensions alone is deliberately
not an isomorphism criterion for an arbitrary morphism.

## Main declarations

* `TauCeti.AbelianK0.frobeniusPerronAddHom`: the canonical additive lift to abelian `K₀`.
* `TauCeti.frobeniusPerronDim_shortExact`: additivity on a short exact sequence.
* `TauCeti.frobeniusPerronDim_kernel_add_image` and
  `TauCeti.frobeniusPerronDim_image_add_cokernel`: rank–nullity for an arbitrary morphism.
* `TauCeti.frobeniusPerronDim_sub_eq_kernel_sub_cokernel`: the morphism-defect identity.
* `TauCeti.mono_iff_frobeniusPerronDim_kernel_eq_zero` and its epimorphism analogue.
* `TauCeti.isIso_iff_frobeniusPerronDim_eq_of_mono` and its epimorphism analogue.
* `CategoryTheory.Functor.frobeniusPerronDim_map_shortExact`: the transported identity for an
  additive exact functor.
* `CategoryTheory.Functor.frobeniusPerronDim_map_shortExact_eq_source`: comparison of that
  identity with the source dimensions for an additive strong monoidal functor.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, AMS (2015),
  Sections 1.5, 3.3, and 4.5.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TauCeti

universe w w' v u

section Fusion

variable (k : Type w') [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [Finite (SimpleClasses C)]

omit [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (SimpleClasses C)] in
/-- The canonical family of splittings used to compare split and abelian `K₀`. -/
private theorem fusionShortExactSplittings :
    ∀ {S : ShortComplex C}, S.ShortExact → Nonempty S.Splitting :=
  fun {_} hS ↦ ⟨hS.splittingOfInjective⟩

namespace AbelianK0

/-- The Frobenius–Perron character, canonically lifted from split `K₀` to abelian `K₀` in a
fusion category. -/
noncomputable def frobeniusPerronAddHom : AbelianK0 C →+ ℝ :=
  (SplitK0.frobeniusPerronChar k C).toAddMonoidHom.comp
    (fromSplitEquiv (fusionShortExactSplittings (C := C))).symm.toAddMonoidHom

/-- The additive Frobenius–Perron lift takes an object class to its Frobenius–Perron dimension. -/
@[simp]
theorem frobeniusPerronAddHom_of (X : C) :
    frobeniusPerronAddHom k (of X) = frobeniusPerronDim k X := by
  change (SplitK0.frobeniusPerronChar k C)
    ((fromSplitEquiv (fusionShortExactSplittings (C := C))).symm (of X)) =
      frobeniusPerronDim k X
  rw [fromSplitEquiv_symm_of, SplitK0.frobeniusPerronChar_of]

/-- Composing the additive Frobenius–Perron lift with the split-to-abelian comparison recovers the
existing Frobenius–Perron character. -/
theorem frobeniusPerronAddHom_comp_fromSplit :
    (frobeniusPerronAddHom k).comp (fromSplit C) =
      (SplitK0.frobeniusPerronChar k C).toAddMonoidHom := by
  apply SplitK0.hom_ext
  intro X
  simp

/-- The additive Frobenius–Perron lift is the unique additive homomorphism on abelian `K₀` with
the prescribed value on every object class. -/
theorem eq_frobeniusPerronAddHom (f : AbelianK0 C →+ ℝ)
    (hf : ∀ X : C, f (of X) = frobeniusPerronDim k X) : f = frobeniusPerronAddHom k := by
  apply hom_ext
  intro X
  rw [hf, frobeniusPerronAddHom_of]

end AbelianK0

/-- Frobenius–Perron dimension is additive on a short exact sequence. -/
theorem frobeniusPerronDim_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    frobeniusPerronDim k S.X₂ =
      frobeniusPerronDim k S.X₁ + frobeniusPerronDim k S.X₃ := by
  simpa using AbelianK0.map_of_shortExact (AbelianK0.frobeniusPerronAddHom k) hS

/-- The first subtraction form of additivity on a short exact sequence. -/
theorem frobeniusPerronDim_eq_sub_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    frobeniusPerronDim k S.X₁ =
      frobeniusPerronDim k S.X₂ - frobeniusPerronDim k S.X₃ := by
  rw [frobeniusPerronDim_shortExact k hS]
  ring

/-- The second subtraction form of additivity on a short exact sequence. -/
theorem frobeniusPerronDim_eq_sub_of_shortExact' {S : ShortComplex C} (hS : S.ShortExact) :
    frobeniusPerronDim k S.X₃ =
      frobeniusPerronDim k S.X₂ - frobeniusPerronDim k S.X₁ := by
  rw [frobeniusPerronDim_shortExact k hS]
  ring

/-- Rank–nullity through the coimage of an arbitrary morphism. -/
theorem frobeniusPerronDim_kernel_add_coimage {X Y : C} (f : X ⟶ Y) :
    frobeniusPerronDim k X =
      frobeniusPerronDim k (kernel f) + frobeniusPerronDim k (Abelian.coimage f) := by
  have h := congrArg (AbelianK0.frobeniusPerronAddHom k)
    (AbelianK0.of_eq_of_kernel_add_of_coimage f)
  simpa using h

/-- Rank–nullity through the image of an arbitrary morphism. -/
theorem frobeniusPerronDim_kernel_add_image {X Y : C} (f : X ⟶ Y) :
    frobeniusPerronDim k X =
      frobeniusPerronDim k (kernel f) + frobeniusPerronDim k (Abelian.image f) := by
  rw [frobeniusPerronDim_kernel_add_coimage k f,
    frobeniusPerronDim_eq_of_iso k (Abelian.coimageIsoImage f)]

/-- Rank–nullity on the target side of an arbitrary morphism. -/
theorem frobeniusPerronDim_image_add_cokernel {X Y : C} (f : X ⟶ Y) :
    frobeniusPerronDim k Y =
      frobeniusPerronDim k (Abelian.image f) + frobeniusPerronDim k (cokernel f) := by
  have h := congrArg (AbelianK0.frobeniusPerronAddHom k)
    (AbelianK0.of_eq_of_image_add_of_cokernel f)
  simpa using h

/-- The difference of source and target dimensions equals the difference of kernel and cokernel
dimensions for every morphism. -/
theorem frobeniusPerronDim_sub_eq_kernel_sub_cokernel {X Y : C} (f : X ⟶ Y) :
    frobeniusPerronDim k X - frobeniusPerronDim k Y =
      frobeniusPerronDim k (kernel f) - frobeniusPerronDim k (cokernel f) := by
  have h := congrArg (AbelianK0.frobeniusPerronAddHom k)
    (AbelianK0.of_sub_of_eq_of_kernel_sub_of_cokernel f)
  simpa using h

/-- A morphism is monic exactly when its kernel has Frobenius–Perron dimension zero. -/
theorem mono_iff_frobeniusPerronDim_kernel_eq_zero {X Y : C} (f : X ⟶ Y) :
    Mono f ↔ frobeniusPerronDim k (kernel f) = 0 := by
  rw [Preadditive.mono_iff_isZero_kernel, frobeniusPerronDim_eq_zero_iff]

/-- A morphism is epic exactly when its cokernel has Frobenius–Perron dimension zero. -/
theorem epi_iff_frobeniusPerronDim_cokernel_eq_zero {X Y : C} (f : X ⟶ Y) :
    Epi f ↔ frobeniusPerronDim k (cokernel f) = 0 := by
  rw [Preadditive.epi_iff_isZero_cokernel, frobeniusPerronDim_eq_zero_iff]

/-- A morphism is an isomorphism exactly when both its kernel and cokernel have
Frobenius–Perron dimension zero. -/
theorem isIso_iff_frobeniusPerronDim_kernel_eq_zero_and_cokernel_eq_zero {X Y : C}
    (f : X ⟶ Y) :
    IsIso f ↔
      frobeniusPerronDim k (kernel f) = 0 ∧ frobeniusPerronDim k (cokernel f) = 0 := by
  rw [isIso_iff_mono_and_epi, mono_iff_frobeniusPerronDim_kernel_eq_zero k,
    epi_iff_frobeniusPerronDim_cokernel_eq_zero k]

/-- A monomorphism is an isomorphism exactly when its source and target have equal
Frobenius–Perron dimensions. -/
theorem isIso_iff_frobeniusPerronDim_eq_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    IsIso f ↔ frobeniusPerronDim k X = frobeniusPerronDim k Y := by
  constructor
  · intro _
    exact frobeniusPerronDim_eq_of_iso k (asIso f)
  · intro hXY
    have hker : frobeniusPerronDim k (kernel f) = 0 :=
      (mono_iff_frobeniusPerronDim_kernel_eq_zero k f).1 inferInstance
    have hcoker : frobeniusPerronDim k (cokernel f) = 0 := by
      have hX := frobeniusPerronDim_kernel_add_image k f
      have hY := frobeniusPerronDim_image_add_cokernel k f
      linarith
    exact @isIso_of_mono_of_epi C _ _ X Y f inferInstance
      ((epi_iff_frobeniusPerronDim_cokernel_eq_zero k f).2 hcoker)

/-- An epimorphism is an isomorphism exactly when its source and target have equal
Frobenius–Perron dimensions. -/
theorem isIso_iff_frobeniusPerronDim_eq_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] :
    IsIso f ↔ frobeniusPerronDim k X = frobeniusPerronDim k Y := by
  constructor
  · intro _
    exact frobeniusPerronDim_eq_of_iso k (asIso f)
  · intro hXY
    have hcoker : frobeniusPerronDim k (cokernel f) = 0 :=
      (epi_iff_frobeniusPerronDim_cokernel_eq_zero k f).1 inferInstance
    have hker : frobeniusPerronDim k (kernel f) = 0 := by
      have hX := frobeniusPerronDim_kernel_add_image k f
      have hY := frobeniusPerronDim_image_add_cokernel k f
      linarith
    exact @isIso_of_mono_of_epi C _ _ X Y f
      ((mono_iff_frobeniusPerronDim_kernel_eq_zero k f).2 hker) inferInstance

/-- A noninvertible monomorphism strictly increases Frobenius–Perron dimension. -/
theorem frobeniusPerronDim_lt_of_mono_not_isIso {X Y : C} (f : X ⟶ Y) [Mono f]
    (hf : ¬IsIso f) : frobeniusPerronDim k X < frobeniusPerronDim k Y :=
  lt_of_le_of_ne (frobeniusPerronDim_le_of_mono k f)
    fun h ↦ hf ((isIso_iff_frobeniusPerronDim_eq_of_mono k f).2 h)

/-- A noninvertible epimorphism strictly decreases Frobenius–Perron dimension. -/
theorem frobeniusPerronDim_lt_of_epi_not_isIso {X Y : C} (f : X ⟶ Y) [Epi f]
    (hf : ¬IsIso f) : frobeniusPerronDim k Y < frobeniusPerronDim k X :=
  lt_of_le_of_ne (frobeniusPerronDim_le_of_epi k f)
    fun h ↦ hf ((isIso_iff_frobeniusPerronDim_eq_of_epi k f).2 h.symm)

end Fusion

section Endomorphism

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]

/-- An endomorphism in a finite semisimple abelian category is monic exactly when it is epic. -/
theorem mono_iff_epi_of_endomorphism {X : C} (f : X ⟶ X) : Mono f ↔ Epi f := by
  constructor
  · intro hf
    have hIso : IsIso f := @isIso_of_mono_of_length_eq C _ _ X X f hf rfl
      (IsFiniteSemisimpleCategory.isSemisimpleObject X).length_ne_top
    exact @IsIso.epi_of_iso C _ X X f hIso
  · intro hf
    have hIso : IsIso f := @isIso_of_epi_of_length_eq C _ _ X X f hf rfl
      (IsFiniteSemisimpleCategory.isSemisimpleObject X).length_ne_top
    exact @IsIso.mono_of_iso C _ X X f hIso

/-- An endomorphism in a finite semisimple abelian category is monic exactly when it is an
isomorphism. -/
theorem mono_iff_isIso_of_endomorphism {X : C} (f : X ⟶ X) : Mono f ↔ IsIso f := by
  constructor
  · intro hf
    exact @isIso_of_mono_of_length_eq C _ _ X X f hf rfl
      (IsFiniteSemisimpleCategory.isSemisimpleObject X).length_ne_top
  · exact @IsIso.mono_of_iso C _ X X f

/-- An endomorphism in a finite semisimple abelian category is epic exactly when it is an
isomorphism. -/
theorem epi_iff_isIso_of_endomorphism {X : C} (f : X ⟶ X) : Epi f ↔ IsIso f := by
  constructor
  · intro hf
    exact @isIso_of_epi_of_length_eq C _ _ X X f hf rfl
      (IsFiniteSemisimpleCategory.isSemisimpleObject X).length_ne_top
  · exact @IsIso.epi_of_iso C _ X X f

end Endomorphism

section Functor

universe wD vD uD

variable {k : Type w'} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [RigidCategory D] [Linear k D] [IsFiniteSemisimpleCategory D]
  [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
  [EssentiallySmall.{wD} D] [Finite (SimpleClasses D)]

/-- An additive exact functor transports the Frobenius–Perron dimension identity of a short exact
sequence. The monoidal comparison with source dimensions is recorded separately
in `CategoryTheory.Functor.frobeniusPerronDim_map_shortExact_eq_source`. -/
theorem _root_.CategoryTheory.Functor.frobeniusPerronDim_map_shortExact
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {S : ShortComplex C} (hS : S.ShortExact) :
    frobeniusPerronDim.{wD} k (F.obj S.X₂) =
      frobeniusPerronDim.{wD} k (F.obj S.X₁) +
        frobeniusPerronDim.{wD} k (F.obj S.X₃) := by
  exact frobeniusPerronDim_shortExact k (hS.map_of_exact F)

end Functor

section MonoidalFunctor

variable {k : Type w'} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (SimpleClasses C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [RigidCategory D] [Linear k D] [IsFiniteSemisimpleCategory D]
  [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)]
  [EssentiallySmall.{wD} D] [Finite (SimpleClasses D)]

/-- For an additive strong monoidal functor, the mapped middle-term dimension equals the sum of
the source outer-term dimensions of a short exact sequence. -/
theorem _root_.CategoryTheory.Functor.frobeniusPerronDim_map_shortExact_eq_source
    (F : C ⥤ D) [F.Additive] [F.Monoidal] {S : ShortComplex C} (hS : S.ShortExact) :
    frobeniusPerronDim.{wD} k (F.obj S.X₂) =
      frobeniusPerronDim.{w} k S.X₁ + frobeniusPerronDim.{w} k S.X₃ := by
  rw [F.frobeniusPerronDim_obj]
  exact frobeniusPerronDim_shortExact k hS

end MonoidalFunctor

end TauCeti
