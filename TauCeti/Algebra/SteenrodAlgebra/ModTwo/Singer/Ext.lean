/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Ext.TorEquivalence
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Graded
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Category.GradedModuleCat.Ext.Colimit
import TauCeti.Algebra.Category.GradedModuleCat.LocallyFinite
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Tor

/-!
# The Singer augmentation is an `Ext`-equivalence

Let `A` be the mod 2 Steenrod algebra and `M` a graded `A`-module. This file proves that the
augmentation `ε : R₊(M) → M` of the Singer construction induces isomorphisms

  `Ext_A^{s,t}(M, N) ≅ Ext_A^{s,t}(R₊(M), N)`

for all `s` and `t` and every graded `A`-module `N` which vanishes below some degree, for example
`N = 𝔽₂`. In degree `s = 0` this says that every graded map `R₊(M) → N` factors uniquely through
`ε`. No condition is imposed on `M`, and `N` need not be finite in each degree.

The assumption on `N` cannot be dropped: for `N = R₊(𝔽₂)`, the identity does not factor through
`ε : R₊(𝔽₂) → 𝔽₂`, since this map is not injective.

## Main results

* `TauCeti.SingerModule.ModTwo.isExtEquivFor_gradedAugmentation`: the augmentation induces
  bijections on `Ext^s(-, N)` in the category of graded modules, for `N` bounded below.
* `TauCeti.SingerModule.ModTwo.bijective_precomp_gradedExt_gradedAugmentation`: the statement for
  the bigraded groups `Ext^{s,t}`.
* `TauCeti.SingerModule.ModTwo.bijective_precomp_gradedExt_gradedAugmentation_trivialGradedModule`:
  the case of `N = 𝔽₂`, and of other vector spaces with trivial action.
* `TauCeti.SingerModule.ModTwo.existsUnique_mk₀_comp_gradedExt_eq_of_iso_gradedFunctor`: if `R₊(M)`
  is the colimit of a small filtered diagram of modules `Mⱼ`, then `Ext^{s,t}(M, N)` is the limit of
  the groups `Ext^{s,t}(Mⱼ, N)`, for `N` bounded below and finite in each degree.
* `TauCeti.SingerModule.ModTwo.existsUnique_gradedAugmentation_comp_eq`: graded maps from `R₊(M)` to
  a module which is bounded below factor uniquely through the augmentation.

## The proof

The augmentation induces isomorphisms on `Tor^A(𝔽₂, -)`. As `A` is connected, a map with this
property induces isomorphisms on `Ext_A(-, N)` for all `N` which are bounded below.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460, Proposition 1.2 and Theorem 1.3.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.1, in particular Corollary 3.5.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian MulOpposite

universe a b w v

namespace TauCeti.SingerModule.ModTwo

open ModTwoSteenrodAlgebra

/-- The field `𝔽₂` as a right module over the mod 2 Steenrod algebra, in the universe `v`. -/
private abbrev trivialRightModule : ModuleCat.{v} ModTwoSteenrodAlgebraᵐᵒᵖ :=
  (ModuleCat.restrictScalars counit.toRingHom.op).obj (.of _ (ULift.{v} (ZMod 2)ᵐᵒᵖ))

private instance : Nontrivial trivialRightModule.{v} :=
  inferInstanceAs (Nontrivial (ULift.{v} (ZMod 2)ᵐᵒᵖ))

private theorem op_smul_trivialRightModule_eq_zero (a : ModTwoSteenrodAlgebra)
    (ha : a ∈ positivePart ModTwoSteenrodAlgebra.grading) (x : trivialRightModule.{v}) :
    op a • x = 0 :=
  ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero
    (by simp [mem_positivePart_grading_iff.1 ha]) x

private theorem isIso_balancedTor_map_gradedAugmentation {R : Type*} [CommRing R]
    [Algebra R ModTwoSteenrodAlgebra] (M : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading)
    (n : ℕ) :
    IsIso (((BalancedTor.{v} R ModTwoSteenrodAlgebra n).obj trivialRightModule).map
      (GradedModuleCat.toModuleCat.map (gradedAugmentation.app M))) :=
  isIso_balancedTor_map_augmentation_restrictScalars_counit R _ M n

section Ext

variable [HasExt.{w} (GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading)]
  (M N : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading)

/-- **The Singer augmentation is an `Ext`-equivalence.** For every graded module `M` over the mod 2
Steenrod algebra and every graded module `N` which vanishes below some degree, the augmentation
`R₊(M) ⟶ M` induces bijections `Ext^s(M, N) ⟶ Ext^s(R₊(M), N)` for all `s`. -/
theorem isExtEquivFor_gradedAugmentation {b : ℤ} (hN : ∀ d < b, N.grading.piece d = ⊥) :
    IsExtEquivFor.{w} N (gradedAugmentation.app M) :=
  GradedModuleCat.isExtEquivFor_of_isIso_balancedTor_map (fun _ ↦ grading_eq_bot_of_neg)
    grading_zero.le op_smul_trivialRightModule_eq_zero (isIso_balancedTor_map_gradedAugmentation M)
    N hN

/-- **The Singer augmentation and bigraded `Ext`.** For every graded module `M` over the mod 2
Steenrod algebra and every graded module `N` which vanishes below some degree, the augmentation
`R₊(M) ⟶ M` induces bijections `Ext^s(M, N{t}) ⟶ Ext^s(R₊(M), N{t})` for all `s` and `t`. -/
theorem bijective_precomp_gradedExt_gradedAugmentation {b : ℤ}
    (hN : ∀ d < b, N.grading.piece d = ⊥) (s : ℕ) (t : ℤ) :
    Function.Bijective ((Ext.mk₀ (gradedAugmentation.app M)).precomp
      (((GradedModuleCat.shift _) ^ t).functor.obj N) (zero_add s) :
      GradedExt.{w} (GradedModuleCat.shift ModTwoSteenrodAlgebra.grading) M N s t →
        GradedExt.{w} (GradedModuleCat.shift ModTwoSteenrodAlgebra.grading)
          (gradedFunctor.obj M) N s t) :=
  GradedModuleCat.bijective_precomp_gradedExt_of_isIso_balancedTor_map
    (fun _ ↦ grading_eq_bot_of_neg) grading_zero.le op_smul_trivialRightModule_eq_zero
    (isIso_balancedTor_map_gradedAugmentation M) N hN s t

/-- For every graded module `M` over the mod 2 Steenrod algebra, the augmentation `R₊(M) ⟶ M`
induces bijections `Ext^s(M, V{t}) ⟶ Ext^s(R₊(M), V{t})` for all `s` and `t`, where `V` is a vector
space over `𝔽₂` with trivial action in a single degree, for example `𝔽₂` itself. -/
theorem bijective_precomp_gradedExt_gradedAugmentation_trivialGradedModule (V : Type v)
    [AddCommGroup V] [Module (ZMod 2) V] (d : ℤ) (s : ℕ) (t : ℤ) :
    Function.Bijective ((Ext.mk₀ (gradedAugmentation.app M)).precomp
      (((GradedModuleCat.shift _) ^ t).functor.obj (trivialGradedModule V d)) (zero_add s) :
      GradedExt.{w} (GradedModuleCat.shift ModTwoSteenrodAlgebra.grading) M
          (trivialGradedModule V d) s t →
        GradedExt.{w} (GradedModuleCat.shift ModTwoSteenrodAlgebra.grading)
          (gradedFunctor.obj M) (trivialGradedModule V d) s t) :=
  bijective_precomp_gradedExt_gradedAugmentation M _
    (fun _ he ↦ trivialGradedModule_piece_eq_bot V d he.ne) s t

/-- **`Ext` of a filtered system with colimit `R₊(M)`.** Let `D` be a small filtered diagram of
graded modules over the mod 2 Steenrod algebra whose colimit is the Singer construction `R₊(M)`, and
let `N` be a graded module which vanishes below some degree and is finite in each degree, for
example `trivialGradedModule V d` for `V` finite-dimensional, and in particular `𝔽₂`. Then every
family of classes in `Ext^s(D j, N{t})` compatible with the maps of the diagram is the restriction,
along `D j ⟶ R₊(M) ⟶ M`, of a unique class in `Ext^s(M, N{t})`. The index category is small: its
objects and its morphisms fit into the universe of the modules, which always holds if it lies in
`Type`, as `ℕ` does. -/
theorem existsUnique_mk₀_comp_gradedExt_eq_of_iso_gradedFunctor {J : Type b} [Category.{a} J]
    [IsFiltered J] [UnivLE.{a, v}] [UnivLE.{b, v}]
    {D : J ⥤ GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading} {c : Limits.Cocone D}
    (hc : Limits.IsColimit c) (e : c.pt ≅ gradedFunctor.obj M) {b : ℤ}
    (hN : ∀ d < b, N.grading.piece d = ⊥) [∀ d, Module.Finite (ZMod 2) (N.grading.piece d)]
    (s : ℕ) (t : ℤ)
    (x : ∀ j, GradedExt.{w} (GradedModuleCat.shift ModTwoSteenrodAlgebra.grading) (D.obj j) N s t)
    (hx : ∀ {i j : J} (f : i ⟶ j), (Ext.mk₀ (D.map f)).comp (x j) (zero_add s) = x i) :
    ∃! y : GradedExt.{w} (GradedModuleCat.shift ModTwoSteenrodAlgebra.grading) M N s t,
      ∀ j, (Ext.mk₀ (c.ι.app j ≫ e.hom ≫ gradedAugmentation.app M)).comp y (zero_add s) = x j := by
  have h : Function.Bijective ((Ext.mk₀ (e.hom ≫ gradedAugmentation.app M)).precomp
      (((GradedModuleCat.shift _) ^ t).functor.obj N) (zero_add s)) := by
    rw [Ext.precomp_mk₀_comp]
    exact ((isExtEquivFor_of_isIso e.hom).bijective s).comp
      (bijective_precomp_gradedExt_gradedAugmentation M N hN s t)
  have hcomp (y : GradedExt.{w} (GradedModuleCat.shift ModTwoSteenrodAlgebra.grading) M N s t)
      (j : J) : (Ext.mk₀ (c.ι.app j)).comp ((Ext.mk₀ (e.hom ≫ gradedAugmentation.app M)).precomp
        (((GradedModuleCat.shift _) ^ t).functor.obj N) (zero_add s) y) (zero_add s) =
      (Ext.mk₀ (c.ι.app j ≫ e.hom ≫ gradedAugmentation.app M)).comp y (zero_add s) := by
    simp only [Ext.precomp, Ext.bilinearComp_apply_apply, Ext.mk₀_comp_mk₀_assoc]
  obtain ⟨z, hz, hz'⟩ :=
    GradedModuleCat.existsUnique_mk₀_comp_eq_of_isColimit _ s hc x hx
  obtain ⟨y, rfl⟩ := h.surjective z
  exact ⟨y, fun j ↦ (hcomp y j).symm.trans (hz j), fun y' hy' ↦
    h.injective (hz' _ fun j ↦ (hcomp y' j).trans (hy' j))⟩

end Ext

/-- **Unique factorisation through the Singer augmentation.** Every graded map from the Singer
construction `R₊(M)` to a graded module which vanishes below some degree factors uniquely through
the augmentation `R₊(M) ⟶ M`. -/
theorem existsUnique_gradedAugmentation_comp_eq
    {M N : GradedModuleCat.{v} ModTwoSteenrodAlgebra.grading} {b : ℤ}
    (hN : ∀ d < b, N.grading.piece d = ⊥) (u : gradedFunctor.obj M ⟶ N) :
    ∃! g : M ⟶ N, gradedAugmentation.app M ≫ g = u :=
  GradedModuleCat.existsUnique_comp_eq_of_isIso_balancedTor_map (fun _ ↦ grading_eq_bot_of_neg)
    grading_zero.le op_smul_trivialRightModule_eq_zero (isIso_balancedTor_map_gradedAugmentation M)
    hN u

end TauCeti.SingerModule.ModTwo
