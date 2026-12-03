/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic

/-!
# Restriction of Lie modules along a zero-inclusive `sl₂` triple

The Lie homomorphism `IsSl2TripleOrZero.toLieHom` pulls an action back to `sl (Fin 2) K`
on the same carrier. `LieRingModule.compLieHom` supplies the restricted action.
Its standard basis actions reduce to those of `e`, `f`, and `h`, in that order, by
`IsSl2TripleOrZero.restrictLieRingModule_apply` and `IsSl2TripleOrZero.toLieHom_slFinTwoBasis`.
The map `IsSl2TripleOrZero.restrictLieModuleHom` preserves identities and compositions.
-/

public section

namespace TauCeti.IsSl2TripleOrZero

open LieAlgebra.SpecialLinear

variable {K L M N P : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  {h e f : L} (t : IsSl2TripleOrZero h e f)
variable [AddCommGroup M] [LieRingModule L M]

variable (K M) in
/-- Pull the Lie ring action on `M` back along `t.toLieHom K`. -/
@[instance_reducible]
noncomputable def restrictLieRingModule : LieRingModule (sl (Fin 2) K) M :=
  LieRingModule.compLieHom M (t.toLieHom K)
/-- The restricted bracket acts through the image under `t.toLieHom K`. -/
@[simp]
theorem restrictLieRingModule_apply (x : sl (Fin 2) K) (m : M) :
    @Bracket.bracket _ _ (t.restrictLieRingModule K M).toBracket x m = ⁅t.toLieHom K x, m⁆ :=
  LieRingModule.compLieHom_apply M (t.toLieHom K) x m

variable [Module K M]
variable [AddCommGroup N] [Module K N] [LieRingModule L N]
variable [AddCommGroup P] [Module K P] [LieRingModule L P]

/-- An `L`-module morphism is also a morphism between the restricted actions along `t`,
with the same underlying linear map. -/
noncomputable def restrictLieModuleHom (φ : M →ₗ⁅K,L⁆ N) :
    @LieModuleHom K (sl (Fin 2) K) M N _ _ _ _ _ _
      (t.restrictLieRingModule K M) (t.restrictLieRingModule K N) :=
  letI := t.restrictLieRingModule K M
  letI := t.restrictLieRingModule K N
  { __ := φ.toLinearMap
    map_lie' := fun {x m} ↦ φ.map_lie (t.toLieHom K x) m }

/-- A restricted Lie module morphism has the same value as the original morphism on each `m`. -/
@[simp]
theorem restrictLieModuleHom_apply (φ : M →ₗ⁅K,L⁆ N) (m : M) : t.restrictLieModuleHom φ m = φ m :=
  congrFun (LieModuleHom.coe_toLinearMap φ) m

variable (K M) in
/-- Restricting the identity of `M` gives the identity of its restriction. -/
@[simp]
theorem restrictLieModuleHom_id :
    t.restrictLieModuleHom (LieModuleHom.id : M →ₗ⁅K,L⁆ M) =
      @LieModuleHom.id K _ M _ _ _ _ (t.restrictLieRingModule K M) := by
  have happ (m : M) : t.restrictLieModuleHom (LieModuleHom.id : M →ₗ⁅K,L⁆ M) m = m := by
    simp only [restrictLieModuleHom_apply, LieModuleHom.id_apply]
  exact DFunLike.ext _ _ happ

/-- Restricting a composite of Lie module morphisms agrees with composing their restrictions. -/
@[simp]
theorem restrictLieModuleHom_comp (ψ : N →ₗ⁅K,L⁆ P) (φ : M →ₗ⁅K,L⁆ N) :
    t.restrictLieModuleHom (ψ.comp φ) =
      @LieModuleHom.comp K _ M N P _ _ _ _ _ _ _ _
        (t.restrictLieRingModule K M) (t.restrictLieRingModule K N)
        (t.restrictLieRingModule K P) (t.restrictLieModuleHom ψ) (t.restrictLieModuleHom φ) := by
  have happ (m : M) : t.restrictLieModuleHom (ψ.comp φ) m =
      t.restrictLieModuleHom ψ (t.restrictLieModuleHom φ m) := by
    simp only [restrictLieModuleHom_apply, LieModuleHom.comp_apply]
  exact DFunLike.ext _ _ happ

end TauCeti.IsSl2TripleOrZero
