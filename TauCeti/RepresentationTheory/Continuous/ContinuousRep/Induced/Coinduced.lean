/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.Basic

import TauCeti.LinearAlgebra.Semisimple
import TauCeti.RepresentationTheory.Coinduced
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.LeftCoset
import TauCeti.RepresentationTheory.Semisimple.Induction

/-!
# Induction from an open subgroup is coinduction

Let `H` be an open subgroup of a topological group `Γ` and `σ` a continuous representation of `H`
on `U`. Since `H` is open, every `H`-equivariant function `Γ → U` is continuous, so forgetting
continuity identifies the induced module `indV H σ` with Mathlib's coinduced module of all
equivariant functions, compatibly with the actions of `Γ`. Through the left-coset coordinates of
the coinduced module, for `H` of finite index the induced module is free whenever `U` is.

If `H` is not open, forgetting continuity still embeds the induced representation in the coinduced
one. So operators of the induced representation are semisimple if those of the coinduced one are.

## Main definitions

* `TauCeti.ContinuousRep.indVLinearEquivCoindV`: the induced module of continuous functions is the
  module of all equivariant functions.

* `TauCeti.ContinuousRep.indEquivCoind`: this identification as an equivalence of representations.

## Main results

* `TauCeti.ContinuousRep.indVLinearEquivCoindV_conj_ind`: through this identification the induced
  continuous representation is Mathlib's coinduced representation.
* `TauCeti.ContinuousRep.free_indV`: for `H` open of finite index, the induced module is free when
  `U` is.
* `TauCeti.ContinuousRep.isSemisimple_ind_apply`: if `H` acts by semisimple operators, then so does
  `Γ` on the induced representation, if the index of the normal core of `H` is invertible.
-/

public section

namespace TauCeti.ContinuousRep

variable {Γ A U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing A] [TopologicalSpace A] [AddCommGroup U] [Module A U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] [ContinuousSMul A U] {H : Subgroup Γ}

/-- **Equivariant functions out of an open subgroup are continuous.** For `H` open, forgetting
continuity identifies the induced module with Mathlib's coinduced module of all functions
`f : Γ → U` with `f (h * x) = σ h (f x)`. -/
noncomputable def indVLinearEquivCoindV (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ)) :
    indV H σ ≃ₗ[A] Representation.coindV H.subtype σ.toRepresentation where
  toFun f := ⟨⇑(f : C(Γ, U)), fun h x => (mem_indV _).1 f.property h x⟩
  invFun f := indVMk σ hH f.val fun h x => f.property h x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext <| ContinuousMap.ext fun x => indVMk_apply _ _ _ _ x
  right_inv _ := Subtype.ext <| funext fun x => indVMk_apply _ _ _ _ x

@[simp]
theorem indVLinearEquivCoindV_apply_coe (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ))
    (f : indV H σ) (x : Γ) : (indVLinearEquivCoindV σ hH f : Γ → U) x = (f : C(Γ, U)) x := by
  simp [indVLinearEquivCoindV]

/-- The inverse of `TauCeti.ContinuousRep.indVLinearEquivCoindV` keeps the function. -/
@[simp]
theorem indVLinearEquivCoindV_symm_apply_coe (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ))
    (f : Representation.coindV H.subtype σ.toRepresentation) (x : Γ) :
    (((indVLinearEquivCoindV σ hH).symm f : indV H σ) : C(Γ, U)) x = f.val x :=
  indVMk_apply _ _ _ _ x

/-- For `H` open of finite index and `U` free, the induced module is free. -/
theorem free_indV (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ)) [H.FiniteIndex]
    [Module.Free A U] : Module.Free A (indV H σ) :=
  have := H.fintypeQuotientOfFiniteIndex
  Module.Free.of_equiv ((indVLinearEquivCoindV σ hH).trans
    (Representation.coindVEquivPi H σ.toRepresentation)).symm

variable [LocallyCompactSpace Γ]

/-- Through `TauCeti.ContinuousRep.indVLinearEquivCoindV`, the operators of the induced continuous
representation are those of Mathlib's coinduced representation. -/
theorem indVLinearEquivCoindV_conj_ind (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ))
    (g : Γ) :
    (indVLinearEquivCoindV σ hH).conj (ind H σ g : indV H σ →ₗ[A] indV H σ) =
      Representation.coind H.subtype σ.toRepresentation g := by
  refine LinearMap.ext fun f => Subtype.ext <| funext fun x => ?_
  obtain ⟨f, rfl⟩ := (indVLinearEquivCoindV σ hH).surjective f
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  rw [Representation.coe_coind_apply, indVLinearEquivCoindV_apply_coe,
    indVLinearEquivCoindV_apply_coe, ind_apply_apply]

/-- **Induction from an open subgroup is coinduction**, as an equivalence of representations: the
bundled form of `TauCeti.ContinuousRep.indVLinearEquivCoindV_conj_ind`. -/
noncomputable def indEquivCoind (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ)) :
    (ind H σ).toRepresentation.Equiv (σ.toRepresentation.coind H.subtype) :=
  .mk (indVLinearEquivCoindV σ hH) fun g ↦ by
    rw [← indVLinearEquivCoindV_conj_ind σ hH g]
    ext f
    simp [LinearEquiv.conj_apply]

/-- The equivalence `TauCeti.ContinuousRep.indEquivCoind` keeps the function. -/
@[simp]
theorem indEquivCoind_apply_coe (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ))
    (f : indV H σ) (x : Γ) : (indEquivCoind σ hH f).val x = (f : C(Γ, U)) x :=
  indVLinearEquivCoindV_apply_coe σ hH f x

/-- The inverse of `TauCeti.ContinuousRep.indEquivCoind` keeps the function. -/
@[simp]
theorem indEquivCoind_symm_apply_coe (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ))
    (f : Representation.coindV H.subtype σ.toRepresentation) (x : Γ) :
    (((indEquivCoind σ hH).symm f : indV H σ) : C(Γ, U)) x = f.val x :=
  indVLinearEquivCoindV_symm_apply_coe σ hH f x

/-- **Continuous induction preserves semisimplicity of the operators.** Suppose that the index of
the normal core of `H` is invertible in the field `k`; in characteristic zero this says that `H` has
finite index. If `H` acts on the finite-dimensional representation `σ` by semisimple operators, then
so does `Γ` on the induced representation. The subgroup need not be open. -/
theorem isSemisimple_ind_apply {k : Type*} [Field k] [TopologicalSpace k] [Module k U]
    [ContinuousSMul k U] [FiniteDimensional k U] {σ : ContinuousRep H k U}
    (hn : (H.normalCore.index : k) ≠ 0)
    (hσ : ∀ h, Module.End.IsSemisimple (σ h : U →ₗ[k] U)) (g : Γ) :
    Module.End.IsSemisimple (ind H σ g : indV H σ →ₗ[k] indV H σ) := by
  -- Forgetting continuity embeds the representation in the coinduced one.
  let j : indV H σ →ₗ[k] Representation.coindV H.subtype σ.toRepresentation :=
    ((FunLike.coeLinearMap k C(Γ, U)).comp (Submodule.subtype _)).codRestrict _ fun f ↦
      Representation.mem_coindV.2 ((mem_indV _).1 f.property)
  exact (Representation.isSemisimple_coind_apply hn hσ g).of_injective j
    (fun f f' hf ↦ Subtype.ext (DFunLike.coe_injective (congrArg Subtype.val hf)))
    (LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ by simp [j]))

end TauCeti.ContinuousRep
