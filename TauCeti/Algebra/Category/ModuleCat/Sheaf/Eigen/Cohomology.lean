/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.GlobalScalars
public import TauCeti.CategoryTheory.Sites.SheafCohomology.SubOneComplex
public import TauCeti.Topology.Sheaves.Cohomology.Instances

import TauCeti.Topology.Sheaves.Cohomology.DirectImage

/-!
# The cohomology of eigensheaves

Let `φ` be an endomorphism of a sheaf of commutative rings `B` on a site, let `ι : A ⟶ B` be a
morphism with `ι ≫ φ = ι`, and let `c` be a unit of the global sections of `A`. If the sequence

```text
0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0
```

with second map `c⁻¹ φ - 1` is exact (`TauCeti.SheafOfModules.shortExact_eigensheafShortComplex`),
then over an object `U` on which `B` has no higher cohomology, the cohomology of the eigensheaf is
that of the two-term complex

```text
B(U) --(c⁻¹ φ - 1)--> B(U)
```

in degrees `0` and `1`. The differential is not `B`-linear. It is linear over every ring `k` with a
homomorphism to the global sections of `A`, and so is the comparison.

For the quotient `q : X ⟶ Z` of a ringed space by an automorphism, `B` is `q_* 𝒪_X`. It has no
higher cohomology on `U` if `𝒪_X` has none on `q⁻¹ U` and on the preimages of the members of a basis
of `Z`.

## Main definitions

* `TauCeti.SheafOfModules.scaledEndOver`: the endomorphism `c⁻¹ φ` of `B` as a sheaf of `k`-modules.
* `TauCeti.SheafOfModules.eigensheafCohomologyIso`: the cohomology of the eigensheaf is that of the
  two-term complex of `c⁻¹ φ - 1`.

## Main results

* `TauCeti.SheafOfModules.shortExact_scaledEndOver_sub_id`: the short exact sequence of the
  eigensheaf as a sequence of sheaves of `k`-modules.
* `TauCeti.SheafOfModules.subsingleton_H'_restrictedUnit_sheafMap`: a criterion for `q_* 𝒪_X` to
  have no higher cohomology on an open.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.SheafOfModules

universe u

noncomputable section

section Site

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {A B : Sheaf J CommRingCat.{u}}
  (ι : A ⟶ B) (φ : B ⟶ B) (hφ : ι ≫ φ = ι) {T : C} (hT : IsTerminal T)
  {k : Type u} (c : (A.obj.obj (op T))ˣ)

section Ring

variable [Ring k] (f : k →+* (ringCatSheaf A).obj.obj (op T))

/-- The endomorphism `c⁻¹ φ` of `B` as a sheaf of `k`-modules, for a unit `c` of the global sections
of `A` and a homomorphism `f` from `k` to the global sections of `A`. -/
abbrev scaledEndOver : (restrictToGlobalScalars hT f).obj (restrictedUnit ι) ⟶
    (restrictToGlobalScalars hT f).obj (restrictedUnit ι) :=
  (restrictToGlobalScalars hT f).map (scaledEnd ι φ hφ hT ↑c⁻¹)

/-- On sections, `scaledEndOver` is `s ↦ c⁻¹ * φ s`. -/
theorem scaledEndOver_hom_app_hom_apply {U : C} (s : B.obj.obj (op U)) :
    @Eq (B.obj.obj (op U)) (((scaledEndOver ι φ hφ hT c f).hom.app (op U)).hom s)
      (ι.hom.app (op U) (A.obj.map (hT.from U).op ↑c⁻¹) * φ.hom.app (op U) s) :=
  scaledEnd_val_app ι φ hφ hT _ s

/-- The endomorphism `c⁻¹ φ - 1` of sheaves of `k`-modules vanishes on the eigensheaf for `c`. -/
theorem map_eigenSubmodule_ι_comp_scaledEndOver_sub_id :
    (restrictToGlobalScalars hT f).map (eigenSubmodule ι φ hφ hT ↑c).ι ≫
      (scaledEndOver ι φ hφ hT c f - 𝟙 _) = 0 := by
  rw [← (restrictToGlobalScalars hT f).map_id, ← Functor.map_sub, ← Functor.map_comp,
    eigenSubmodule_ι_comp_scaledEnd_sub_id, Functor.map_zero]

variable {ι φ hφ hT c} in
/-- If the sequence `0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0` is exact, then so is the underlying sequence of
sheaves of `k`-modules. -/
theorem shortExact_scaledEndOver_sub_id [HasSheafify J AddCommGrpCat.{u}]
    (hS : (eigensheafShortComplex ι φ hφ hT c).ShortExact) :
    (ShortComplex.mk _ _
      (map_eigenSubmodule_ι_comp_scaledEndOver_sub_id ι φ hφ hT c f)).ShortExact := by
  have hg : (restrictToGlobalScalars hT f).map (scaledEnd ι φ hφ hT ↑c⁻¹ - 𝟙 _) =
      scaledEndOver ι φ hφ hT c f - 𝟙 _ := by
    rw [Functor.map_sub, CategoryTheory.Functor.map_id]
  have h := shortExact_map_restrictToGlobalScalars hT f hS
  dsimp only [ShortComplex.map] at h
  simp only [hg] at h
  exact h

end Ring

/-- **The cohomology of an eigensheaf.** Suppose that `0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0` is exact and that
`B` has no cohomology over `U` in positive degrees. Then the cohomology of the eigensheaf over `U`
in degree `n` is that of the complex `B(U) --(c⁻¹ φ - 1)--> B(U)` in degrees `0` and `1`, linearly
over every commutative ring `k` mapping to the global sections of `A`. -/
def eigensheafCohomologyIso [HasSheafify J AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [CommRing k]
    (f : k →+* (ringCatSheaf A).obj.obj (op T))
    (hS : (eigensheafShortComplex ι φ hφ hT c).ShortExact) (U : C)
    (h : ∀ n : ℕ, Subsingleton (Sheaf.H'.{u}
      ((_root_.SheafOfModules.toSheaf _).obj (restrictedUnit ι)) (n + 1) U)) (n : ℕ) :
    ((Sheaf.sectionsEnd (scaledEndOver ι φ hφ hT c f) U).subOneComplex
      (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology n ≅
        ModuleCat.of k (((sheafCompose J (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})).obj
          ((restrictToGlobalScalars hT f).obj (eigensheaf ι φ hφ hT ↑c))).H'.{u} n U) :=
  Sheaf.subOneComplexHomologyIso
    (hi := map_eigenSubmodule_ι_comp_scaledEndOver_sub_id ι φ hφ hT c f)
    (shortExact_scaledEndOver_sub_id f hS) U h n

end Site

section DirectImage

open AlgebraicGeometry AlgebraicGeometry.SheafedSpace TopologicalSpace

variable {X Z : SheafedSpace.{_, _, u} CommRingCat.{u}} {q : X ⟶ Z}

/-- Let `q : X ⟶ Z` be a morphism of ringed spaces. If `𝒪_X` has no cohomology in positive degrees
on `q⁻¹ U` and on the preimages of the members of a basis of `Z`, then `q_* 𝒪_X` has none on `U`. -/
theorem subsingleton_H'_restrictedUnit_sheafMap {𝓑 : Set (Opens Z)} (h𝓑 : Opens.IsBasis 𝓑)
    (hX : ∀ V ∈ 𝓑, ∀ n : ℕ, Subsingleton (Sheaf.H'.{u} ((_root_.SheafOfModules.toSheaf _).obj
      (_root_.SheafOfModules.unit.{u} (ringCatSheaf X.sheaf)))
        (n + 1) ((Opens.map q.hom.base).obj V)))
    {U : Opens Z}
    (hU : ∀ n : ℕ, Subsingleton (Sheaf.H'.{u} ((_root_.SheafOfModules.toSheaf _).obj
      (_root_.SheafOfModules.unit.{u} (ringCatSheaf X.sheaf)))
        (n + 1) ((Opens.map q.hom.base).obj U))) (n : ℕ) :
    Subsingleton (Sheaf.H'.{u}
      ((_root_.SheafOfModules.toSheaf _).obj (restrictedUnit.{u} (sheafMap q))) (n + 1) U) :=
  -- by definition, the abelian sheaf underlying `q_* 𝒪_X` is the direct image of that underlying
  -- `𝒪_X`
  TauCeti.Topology.subsingleton_H'_succ_pushforward q.hom.base h𝓑 _ n
    (fun V hV j _ ↦ hX V hV j) (hU n)

end DirectImage

end

end TauCeti.SheafOfModules
