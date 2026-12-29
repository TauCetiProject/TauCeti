/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.Basic

import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Category.GradedModuleCat.Coproducts.Basic
import TauCeti.Algebra.Category.GradedModuleCat.DualTensor
import TauCeti.Algebra.Category.GradedModuleCat.LocallyFinite
import TauCeti.Algebra.Homology.BalancedTor.Colimits
import TauCeti.Algebra.Homology.Ext.LeftDerived

/-!
# Ext of graded modules turns filtered colimits into limits

Let `A` be a graded algebra over a field `k` and `N` a graded left `A`-module whose homogeneous
pieces are finite-dimensional. This file proves that for every small filtered diagram of graded
`A`-modules `Mᵢ` the canonical map

`Extⁿ(colim Mᵢ, N) ⟶ lim Extⁿ(Mᵢ, N)`

is an isomorphism, for all `n`. Here small means that the index category fits into the universe of
the modules; this always holds for index categories in `Type`, such as `ℕ`.
Nothing is assumed of the modules `Mᵢ` or of the pieces of `A`. For a sequence of modules and a
general `N` this map is surjective, and its kernel is the derived limit of the groups
`Extⁿ⁻¹(Mᵢ, N)`.

The shifts `N{j}` of a degreewise finite module are degreewise finite, so the statement covers the
bigraded groups `Extⁿ(M, N{j})`.

If `Y₀ ← Y₁ ← ⋯` is a tower of spectra with mod `p` cohomology `Mᵢ = H^*(Yᵢ)`, then `colim Mᵢ` is
the continuous cohomology of the tower. For `A` the Steenrod algebra and `N = 𝔽_p` the theorem
identifies the `Ext` groups of the continuous cohomology with the limit of the `Ext` groups of the
terms, which is the algebraic part of the construction of an Adams spectral sequence for the
homotopy limit of the tower.

That `N` is degreewise finite cannot be dropped. Let `A = k[x]` with `x` in degree one and let `Mᵢ`
be the submodule `x⁻ⁱ k[x]` of `k[x, x⁻¹]`. The `Mᵢ` are free, so `Ext¹(Mᵢ, N) = 0` for all `N`. For
`N = ⨁ⱼ x⁻ʲ k[x]`, however, `Ext¹(k[x, x⁻¹], N)` is the derived limit of the system of the pieces
`N₋ᵢ = ⨁_{j ≥ i} k`, which is the nonzero space `(∏ k) / (⨁ k)`.

## Main results

* `TauCeti.GradedModuleCat.preservesCofilteredLimits_linearExtFunctor_flip_obj`: for `N`
  degreewise finite, the functor `Extⁿ(-, N)` on the opposite of the category of graded modules
  preserves small cofiltered limits.
* `TauCeti.GradedModuleCat.existsUnique_mk₀_comp_eq_of_isColimit`: a compatible family of classes
  in `Extⁿ(Mᵢ, N)` comes from a unique class in `Extⁿ(colim Mᵢ, N)`.
* `TauCeti.GradedModuleCat.existsUnique_mk₀_comp_gradedExt_eq_of_isColimit`: the bigraded form, with
  the shifts of the coefficient module.

## Implementation notes

Let `N^∨` be the right `A`-module `Hom_k(N, k)`. As the pieces of `N` are finite-dimensional,
`Hom(-, N)` is a natural direct summand of `Hom_k(N^∨ ⊗_A -, k)`
(`TauCeti.GradedModuleCat.linearYonedaRetractDualTensor`), and therefore `Extⁿ(-, N)` is a natural
direct summand of `Hom_k(Torₙ^A(N^∨, -), k)` (`CategoryTheory.Abelian.Ext.retractHomLeftDerived`).
As `Tor` commutes with filtered colimits, the latter functor turns them into limits.

## References

* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Doc. Math. 17 (2012),
  861–909, Proposition 2.2, for the Adams spectral sequence of a tower of spectra whose cohomology
  groups are bounded below and of finite type, with `N = 𝔽_p`.
* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press (1956), Ch. VI, §5, for
  the duality between `Tor` and `Ext`.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory CategoryTheory.Abelian Limits

universe a b t v uk uA

variable {k : Type uk} {A : Type uA} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  (N : GradedModuleCat.{max uk uA v} 𝒜) (n : ℕ)

/-- Over a field `k`, the module `k` is injective, also in larger universes. -/
private theorem injective_ulift (k : Type uk) [Field k] :
    Injective (ModuleCat.of k (ULift.{v} k)) :=
  have := Module.injective_of_isSemisimpleRing k (ULift.{v} k)
  Module.injective_object_of_injective_module k _

/-! Instance search does not find the following two instances of general ones, as it would have to
solve `max uk uA v = max uA ?w` for the universe `?w`. -/

private local instance enoughProjectives_max :
    EnoughProjectives (GradedModuleCat.{max uk uA v} 𝒜) :=
  enoughProjectives.{uk, uA, max uk v}

private local instance preservesProjectiveObjects_toModuleCat_max :
    (toModuleCat.{max uk uA v} (𝒜 := 𝒜)).PreservesProjectiveObjects :=
  preservesProjectiveObjects_toModuleCat.{uk, uA, max uk v}

/-- The left derived functors of `Hom_k(N, k) ⊗_A -` on graded modules are `Torₙ`, so they preserve
small filtered colimits. -/
private theorem preservesColimitsOfShape_leftDerived_dualTensor (J : Type (max uk uA v))
    [Category.{max uk uA v} J] [IsFiltered J] :
    PreservesColimitsOfShape J ((dualTensor.{max uA v} N).leftDerived n) := by
  have : PreservesColimitsOfShape J
      (((BalancedTensorProduct.functor k A).obj (dualModule.{max uA v} N)).leftDerived n) := by
    rw [← balancedTor_obj]
    infer_instance
  exact preservesColimitsOfShape_of_natIso
    (Functor.leftDerivedPrecompIso toModuleCat (dualTensorIso.{max uA v} N) n)

variable [HasExt.{t} (GradedModuleCat.{max uk uA v} 𝒜)] [∀ p, Module.Finite k (N.grading.piece p)]

/-- **`Ext` turns filtered colimits into limits.** Let `N` be a graded module over a graded algebra
over a field `k`, with finite-dimensional homogeneous pieces. Then the functor `Extⁿ(-, N)`, from
the opposite of the category of graded modules to `k`-modules, preserves small cofiltered limits,
which are the small filtered colimits of graded modules. -/
instance preservesCofilteredLimits_linearExtFunctor_flip_obj :
    PreservesCofilteredLimitsOfSize.{max uk uA v, max uk uA v}
      ((linearExtFunctor.{t} k (GradedModuleCat.{max uk uA v} 𝒜) n).flip.obj N) where
  preserves_cofiltered_limits J _ _ :=
    have := injective_ulift.{max uA v} k
    have := preservesColimitsOfShape_leftDerived_dualTensor.{v} N n Jᵒᵖ
    Ext.preservesLimitsOfShape_linearExtFunctor_flip_obj
      (linearYonedaRetractDualTensor.{max uA v} N) n

/-- The functor `Extⁿ(-, N)` with values in sets preserves small cofiltered limits, also if these
are larger than the universe of the `Ext` groups. -/
private theorem preservesCofilteredLimits_linearExtFunctor_flip_obj_comp_forget :
    PreservesCofilteredLimitsOfSize.{max uk uA v, max uk uA v}
      ((linearExtFunctor.{t} k (GradedModuleCat.{max uk uA v} 𝒜) n).flip.obj N ⋙ forget _) where
  preserves_cofiltered_limits J _ _ :=
    have := injective_ulift.{max uA v} k
    have := preservesColimitsOfShape_leftDerived_dualTensor.{v} N n Jᵒᵖ
    Ext.preservesLimitsOfShape_linearExtFunctor_flip_obj_comp_forget
      (linearYonedaRetractDualTensor.{max uA v} N) n

variable {J : Type b} [Category.{a} J] [IsFiltered J] [UnivLE.{a, max uk uA v}]
  [UnivLE.{b, max uk uA v}] {D : J ⥤ GradedModuleCat.{max uk uA v} 𝒜} {c : Cocone D}

/-- **Classes in the `Ext` of a filtered colimit.** Let `N` be a graded module with
finite-dimensional homogeneous pieces, and `c` a colimit of a small filtered diagram `D` of graded
modules. Every family of classes in `Extⁿ(D j, N)` compatible with the maps of the diagram is the
restriction of a unique class in `Extⁿ(c.pt, N)`. The index category is small: its objects and its
morphisms fit into the universe of the modules, which always holds if it lies in `Type`, as `ℕ`
does. -/
theorem existsUnique_mk₀_comp_eq_of_isColimit (hc : IsColimit c) (x : ∀ j, Ext.{t} (D.obj j) N n)
    (hx : ∀ {i j : J} (f : i ⟶ j), (Ext.mk₀ (D.map f)).comp (x j) (zero_add n) = x i) :
    ∃! y : Ext.{t} c.pt N n, ∀ j, (Ext.mk₀ (c.ι.app j)).comp y (zero_add n) = x j := by
  let F := (linearExtFunctor.{t} k (GradedModuleCat.{max uk uA v} 𝒜) n).flip.obj N ⋙ forget _
  have := preservesCofilteredLimits_linearExtFunctor_flip_obj_comp_forget.{t, v} N n
  have : PreservesCofilteredLimitsOfSize.{a, b} F :=
    preservesCofilteredLimitsOfSize_of_univLE.{max uk uA v, max uk uA v, a, b} F
  have h := (Types.isLimit_iff _).1 ⟨isLimitOfPreserves F hc.op⟩
  -- `F.map f` is the map `y ↦ (Ext.mk₀ f.unop).comp y _` by definition of `linearExtFunctor`; this
  -- identifies the hypothesis `hx` with a section of the diagram, and `hy` with the conclusion.
  obtain ⟨y, hy, hy'⟩ := h (fun j ↦ x j.unop) fun f ↦ hx f.unop
  exact ⟨y, fun j ↦ hy (.op j), fun z hz ↦ hy' z fun j ↦ hz j.unop⟩

/-- **Classes in the bigraded `Ext` of a filtered colimit.** Let `N` be a graded module with
finite-dimensional homogeneous pieces, and `c` a colimit of a small filtered diagram `D` of graded
modules. Every family of classes in `Extⁿ(D i, N{j})` compatible with the maps of the diagram is the
restriction of a unique class in `Extⁿ(c.pt, N{j})`. The index category is small: its objects and
its morphisms fit into the universe of the modules, which always holds if it lies in `Type`, as `ℕ`
does. -/
theorem existsUnique_mk₀_comp_gradedExt_eq_of_isColimit (hc : IsColimit c) (j : ℤ)
    (x : ∀ i, GradedExt.{t} (shift 𝒜) (D.obj i) N n j)
    (hx : ∀ {i i' : J} (f : i ⟶ i'), (Ext.mk₀ (D.map f)).comp (x i') (zero_add n) = x i) :
    ∃! y : GradedExt.{t} (shift 𝒜) c.pt N n j,
      ∀ i, (Ext.mk₀ (c.ι.app i)).comp y (zero_add n) = x i :=
  existsUnique_mk₀_comp_eq_of_isColimit.{a, b, t, v, uk, uA} _ n hc x hx

end TauCeti.GradedModuleCat
