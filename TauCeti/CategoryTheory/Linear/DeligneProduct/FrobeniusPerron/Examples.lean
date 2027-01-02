/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.FrobeniusPerron.Basic
import TauCeti.CategoryTheory.GradedObject.VecTwisted.Free
import TauCeti.CategoryTheory.GradedObject.VecTwisted.Homogeneous
import TauCeti.CategoryTheory.GradedObject.VecTwisted.Simple
import Mathlib.Data.ZMod.Basic

/-!
# Examples of Frobenius–Perron dimensions in Deligne products

The finite-family formula covers empty and unit families and direct sums of pure pairs.
Two independent diagonal summands need not be a pure pair. The untwisted cyclic cases
give a Deligne product of global Frobenius–Perron dimension six.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BigOperators
open TauCeti TauCeti.DeligneProduct

noncomputable section

section Generic

universe w v₁ v₂ u₁ u₂ s₁ s₂ s

variable (k : Type w) [Field k] [IsAlgClosed k]
  (C : Type u₁) [Category.{v₁} C] [Abelian C] [HasFiniteBiproducts C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [EssentiallySmall.{s₁} C]
  (D : Type u₂) [Category.{v₂} D] [Abelian D] [HasFiniteBiproducts D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [IsFiniteSemisimpleCategory D]
  [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ D)] [EssentiallySmall.{s₂} D]
  [EssentiallySmall.{s} (DeligneProduct k C D)]

variable [Finite (SimpleClasses C)] [Finite (SimpleClasses D)]

open ZeroObject in
example (X : C) :
    frobeniusPerronDim.{s} k (((bifunctor k C D).obj X).obj (0 : D)) = 0 := by
  rw [frobeniusPerronDim_bifunctor_obj_obj, frobeniusPerronDim_zero, mul_zero]

example :
    frobeniusPerronDim.{s} k (⟨Fin 0, Fin.elim0⟩ : DeligneProduct k C D) = 0 := by
  rw [frobeniusPerronDim_family]
  simp

example : frobeniusPerronDim.{s} k
    (⟨Fin 1, fun _ ↦ ⟨𝟙_ C, 𝟙_ D⟩⟩ : DeligneProduct k C D) = 1 := by
  rw [frobeniusPerronDim_family]
  simp

example (S : SimpleClasses C) (T : SimpleClasses D) :
    frobeniusPerronDim.{s} k ((simpleClassesEquiv k C D (S, T)).repr) =
      frobeniusPerronDim.{s₁} k S.repr * frobeniusPerronDim.{s₂} k T.repr :=
  frobeniusPerronDim_simpleClassesEquiv_repr k C D (S, T)

example (X X' : C) (Y Y' : D) :
    frobeniusPerronDim.{s} k (⟨Fin 2, Fin.cases ⟨X, Y⟩ (fun _ ↦ ⟨X', Y'⟩)⟩ :
      DeligneProduct k C D) =
      frobeniusPerronDim.{s₁} k X * frobeniusPerronDim.{s₂} k Y +
        frobeniusPerronDim.{s₁} k X' * frobeniusPerronDim.{s₂} k Y' := by
  simp only [frobeniusPerronDim_family, Fin.sum_univ_two]
  rfl

end Generic

namespace TauCeti.DeligneProduct

variable (k : Type w) [Field k] [IsAlgClosed k]
  (C : Type u₁) [Category.{v₁} C] [Abelian C] [HasFiniteBiproducts C] [Linear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  (D : Type u₂) [Category.{v₂} D] [Abelian D] [HasFiniteBiproducts D] [Linear k D]
  [IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]

/-- The sum of two simple pairs with distinct components in both factors is not a pure pair.
Its diagonal multiplicities are one and the off-diagonal multiplicity is zero, whereas
the multiplicities of a pure pair factor. -/
public theorem not_nonempty_iso_twoDiagonal_purePair (S₀ S₁ : SimpleClasses C) (T₀ T₁ : SimpleClasses D)
    (hS : S₀ ≠ S₁) (hT : T₀ ≠ T₁) (X : C) (Y : D) :
    ¬ Nonempty ((⟨Fin 2, Fin.cases ⟨S₀.repr, T₀.repr⟩ (fun _ ↦ ⟨S₁.repr, T₁.repr⟩)⟩ :
      DeligneProduct k C D) ≅ ((bifunctor k C D).obj X).obj Y) := by
  let M : DeligneProduct k C D :=
    ⟨Fin 2, Fin.cases ⟨S₀.repr, T₀.repr⟩ (fun _ ↦ ⟨S₁.repr, T₁.repr⟩)⟩
  let Q : LinearTensor k C D := ⟨X, Y⟩
  have hC := TauCeti.isSplitSimpleFamily_simpleClasses (C := C) k
  have hD := TauCeti.isSplitSimpleFamily_simpleClasses (C := D) k
  intro ⟨e⟩
  have compare (S : SimpleClasses C) (T : SimpleClasses D) :=
    (Linear.homCongr k (Iso.refl ((Mat_.embedding (LinearTensor k C D)).obj
      ⟨S.repr, T.repr⟩)) e).finrank_eq
  have compareFactors (S : SimpleClasses C) (T : SimpleClasses D) :
      Module.finrank k (S.repr ⟶ S₀.repr) * Module.finrank k (T.repr ⟶ T₀.repr) +
        Module.finrank k (S.repr ⟶ S₁.repr) * Module.finrank k (T.repr ⟶ T₁.repr) =
      Module.finrank k (S.repr ⟶ X) * Module.finrank k (T.repr ⟶ Y) := by
    calc
      _ = Module.finrank k ((Mat_.embedding _).obj (⟨S.repr, T.repr⟩ : LinearTensor k C D) ⟶ M) := by
        rw [finrank_hom_purePair_family k]
        change _ = ∑ i : Fin 2, Module.finrank k (S.repr ⟶ (M.X i).fst) *
          Module.finrank k (T.repr ⟶ (M.X i).snd)
        rw [Fin.sum_univ_two]
        rfl
      _ = Module.finrank k ((Mat_.embedding _).obj (⟨S.repr, T.repr⟩ : LinearTensor k C D) ⟶
          (Mat_.embedding _).obj Q) := compare S T
      _ = _ := finrank_hom_purePairs k _ Q
  have h00 := compareFactors S₀ T₀
  have h11 := compareFactors S₁ T₁
  have h01 := compareFactors S₀ T₁
  simp only [hC.finrank_hom_self, hD.finrank_hom_self, hC.finrank_hom_of_ne hS,
    hD.finrank_hom_of_ne hT, one_mul, zero_mul, add_zero] at h00
  simp only [hC.finrank_hom_self, hD.finrank_hom_self, hC.finrank_hom_of_ne hS.symm,
    hD.finrank_hom_of_ne hT.symm, zero_mul, one_mul, zero_add] at h11
  simp only [hC.finrank_hom_self, hD.finrank_hom_self, hC.finrank_hom_of_ne hS,
    hD.finrank_hom_of_ne hT.symm, one_mul, zero_mul, zero_add] at h01
  rcases Nat.mul_eq_zero.mp h01.symm with h | h
  · simp [h] at h00
  · simp [h] at h11

end TauCeti.DeligneProduct

universe u

namespace DeligneProductExamples

variable (k : Type u) [Field k]
variable (G : Type u) [Group G]

private abbrev Vec :=
  VecTwisted k G (1 : GradedObject.TwistingCocycle (Additive G) k)

open scoped Classical in
private theorem lineFamily :
    IsSplitSimpleFamily k (VecTwisted.delta (R := k)
      (c := (1 : GradedObject.TwistingCocycle (Additive G) k))) := by
  let c : GradedObject.TwistingCocycle (Additive G) k := 1
  let F := (VecTwisted.free c).ι
  let : F.EssSurj := ⟨fun X ↦
    ⟨⟨X, by rw [VecTwisted.free_eq_top]; trivial⟩, ⟨Iso.refl X⟩⟩⟩
  exact (VecTwisted.isSplitSimpleFamily_freeDelta (c := c)).map F

local instance : Abelian (Vec k G) := (lineFamily k G).abelian
local instance : IsFiniteSemisimpleCategory (Vec k G) := (lineFamily k G).isFiniteSemisimpleCategory
local instance (X Y : Vec k G) : FiniteDimensional k (X ⟶ Y) :=
  (lineFamily k G).moduleFinite_hom X Y

open scoped Classical in
local instance [Finite G] : Finite (SimpleClasses (Vec k G)) :=
  Finite.of_equiv G (VecTwisted.simpleClassesEquiv (1 : GradedObject.TwistingCocycle (Additive G) k))

variable [DecidableEq G] [IsAlgClosed k]

local instance : Simple (𝟙_ (Vec k G)) := Simple.of_iso VecTwisted.tensorUnitIsoDelta

private theorem dim_line [Finite G] (g : G) :
    frobeniusPerronDim.{u + 1} k (VecTwisted.delta g : Vec k G) = 1 := by
  let X : Vec k G := VecTwisted.delta g
  have e : X ⊗ Xᘁ ≅ 𝟙_ (Vec k G) :=
    (Iso.refl X ⊗ᵢ VecTwisted.rightDualDeltaIso g) ≪≫
      VecTwisted.deltaTensorIso g g⁻¹ ≪≫
      eqToIso (congrArg VecTwisted.delta (mul_inv_cancel g)) ≪≫
      VecTwisted.tensorUnitIsoDelta.symm
  have h : frobeniusPerronDim.{u + 1} k (X ⊗ Xᘁ) = frobeniusPerronDim.{u + 1} k (𝟙_ _) :=
    frobeniusPerronDim_eq_of_iso k e
  rw [frobeniusPerronDim_tensorObj, frobeniusPerronDim_rightDual, frobeniusPerronDim_tensorUnit] at h
  have hpos : 0 < frobeniusPerronDim.{u + 1} k X := frobeniusPerronDim_pos_of_simple.{u + 1} k X
  change frobeniusPerronDim.{u + 1} k X = 1
  nlinarith

local instance [Fintype G] : Fintype (SimpleClasses (Vec k G)) :=
  Fintype.ofEquiv G (VecTwisted.simpleClassesEquiv (1 : GradedObject.TwistingCocycle (Additive G) k))

private theorem dim_vec [Fintype G] :
    frobeniusPerronGlobalDim.{u + 1} k (Vec k G) = Fintype.card G := by
  let e := VecTwisted.simpleClassesEquiv (1 : GradedObject.TwistingCocycle (Additive G) k)
  rw [frobeniusPerronGlobalDim_def, ← e.sum_comp]
  have h (g : G) : frobeniusPerronDim.{u + 1} k (e g).repr = 1 := by
    have he : e g = SimpleClasses.classOf (VecTwisted.delta g) :=
      VecTwisted.simpleClassesEquiv_apply _ g
    rw [he, frobeniusPerronDim_eq_of_iso k (SimpleClasses.classOfReprIso _)]
    exact dim_line k G g
  simp only [h, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

local instance (k : Type) [Field k] [IsAlgClosed k] : Fintype (SimpleClasses
    (DeligneProduct k (Vec k (Multiplicative (ZMod 2))) (Vec k (Multiplicative (ZMod 3))))) :=
  Fintype.ofFinite _

example (k : Type) [Field k] [IsAlgClosed k] :
    frobeniusPerronGlobalDim.{1} k
      (DeligneProduct k (Vec k (Multiplicative (ZMod 2))) (Vec k (Multiplicative (ZMod 3)))) = 6 := by
  calc
    _ = frobeniusPerronGlobalDim.{1} k (Vec k (Multiplicative (ZMod 2))) *
        frobeniusPerronGlobalDim.{1} k (Vec k (Multiplicative (ZMod 3))) :=
      frobeniusPerronGlobalDim_deligneProduct.{0, 0, 0, 1, 1, 1, 1, 1} k _ _
    _ = 6 := by
      rw [dim_vec, dim_vec]
      norm_num [ZMod.card]

end DeligneProductExamples
