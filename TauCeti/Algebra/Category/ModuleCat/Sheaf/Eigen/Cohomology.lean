/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.GlobalScalars
public import TauCeti.CategoryTheory.Sites.SheafCohomology.SubOneComplex

/-!
# The cohomology of eigensheaves

Let `φ` be an endomorphism of a sheaf of commutative rings `B` on a site, let `ι : A ⟶ B` be a
morphism with `ι ≫ φ = ι`, and let `c` be a unit of the global sections of `A`. If the sequence

```text
0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0
```

with second map `c⁻¹ φ - 1` is exact (`TauCeti.SheafOfModules.shortExact_eigensheafShortComplex`),
then over an object `U` on which `B` has no cohomology in those of the degrees `n - 1` and `n` that
are positive, the cohomology of the eigensheaf in degree `n` is that of the two-term complex

```text
B(U) --(c⁻¹ φ - 1)--> B(U)
```

in degrees `0` and `1`. The differential need not be `B`-linear. It is linear over every ring `k`
with a homomorphism to the global sections of `A`. The comparison is stated for commutative `k`,
over which the cohomology groups are modules, and is then `k`-linear.

For the quotient `q : X ⟶ Z` of a ringed space by an automorphism, `B` is `q_* 𝒪_X`. It has no
cohomology in degree `n + 1` on `U` if `𝒪_X` has none in degree `n + 1` on `q⁻¹ U` and none in the
degrees `1, …, n + 1` on the preimages of the members of a basis of `Z`, by
`TauCeti.Topology.subsingleton_H'_succ_pushforward`.

## Main definitions

* `TauCeti.SheafOfModules.scaledEndOver`: the endomorphism `a φ` of `B` as a sheaf of `k`-modules,
  for a global section `a` of `A`.
* `TauCeti.SheafOfModules.isLimitMapEigensheafScaledKernelFork`: the eigensheaf is the kernel of
  `c⁻¹ φ - 1` also as a sheaf of `k`-modules.
* `TauCeti.SheafOfModules.subOneComplexHomologyZeroIsoEigensheafH'`,
  `TauCeti.SheafOfModules.subOneComplexHomologyOneIsoEigensheafH'`: the cohomology of the eigensheaf
  in degrees `0` and `1` is that of the two-term complex of `c⁻¹ φ - 1`. In degree `0` this needs no
  exactness and no vanishing, in degree `1` only that `H¹` of the eigensheaf maps to zero in that of
  `B`.
* `TauCeti.SheafOfModules.subOneComplexHomologyIsoEigensheafH'`: the comparison in every degree.

## Main results

* `TauCeti.SheafOfModules.shortExact_map_forget₂_scaledEndOver_inv_sub_id`: if the sequence of
  abelian sheaves underlying the sequence of the eigensheaf is short exact, then so is the one underlying
  the corresponding sequence of sheaves of `k`-modules.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.SheafOfModules

universe u v w t

-- Sheaves of commutative rings are sheaves of rings on any site. Without the priority, Mathlib's
-- instances for limit-preserving functors are tried first and leave a universe constraint.
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafCompose_forget₂_commRingCat

noncomputable section

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Ring

variable {A B : Sheaf J CommRingCat.{t}}
  (ι : A ⟶ B) (φ : B ⟶ B) (hφ : ι ≫ φ = ι) {T : C} (hT : IsTerminal T)
  (c : (A.obj.obj (op T))ˣ) {k : Type w} [Ring k] (f : k →+* (ringCatSheaf A).obj.obj (op T))

/-- The endomorphism `a φ` of `B` as a sheaf of `k`-modules, for a global section `a` of `A` and a
homomorphism `f` from `k` to the global sections of `A`. -/
abbrev scaledEndOver (a : A.obj.obj (op T)) (f : k →+* (ringCatSheaf A).obj.obj (op T)) :
    (restrictToGlobalScalars hT f).obj (restrictedUnit ι) ⟶
    (restrictToGlobalScalars hT f).obj (restrictedUnit ι) :=
  (restrictToGlobalScalars hT f).map (scaledEnd ι φ hφ hT a)

/-- On sections, `scaledEndOver` is `s ↦ a * φ s`. -/
-- The sections of the source of `scaledEndOver` are those of `B` by definition. The equation is
-- stated in `B(U)`, where the product makes sense.
@[simp]
theorem scaledEndOver_hom_app_hom_apply (a : A.obj.obj (op T)) {U : C} (s : B.obj.obj (op U)) :
    @Eq (B.obj.obj (op U)) (((scaledEndOver ι φ hφ hT a f).hom.app (op U)).hom s)
      (ι.hom.app (op U) (A.obj.map (hT.from U).op a) * φ.hom.app (op U) s) :=
  show @Eq (B.obj.obj (op U)) _ _ from
    (restrictToGlobalScalars_map_hom_app_apply hT f (scaledEnd ι φ hφ hT a) (op U) s).trans
      (scaledEnd_val_app ι φ hφ hT _ s)

/-- The endomorphism `c⁻¹ φ` of sheaves of `k`-modules is the identity on the eigensheaf for `c`. -/
@[reassoc (attr := simp)]
theorem map_eigenSubmodule_ι_comp_scaledEndOver_inv :
    (restrictToGlobalScalars hT f).map (eigenSubmodule ι φ hφ hT ↑c).ι ≫
      scaledEndOver ι φ hφ hT ↑c⁻¹ f =
        (restrictToGlobalScalars hT f).map (eigenSubmodule ι φ hφ hT ↑c).ι := by
  rw [← Functor.map_comp, eigenSubmodule_ι_comp_scaledEnd_inv]

/-- The endomorphism `c⁻¹ φ - 1` of sheaves of `k`-modules vanishes on the eigensheaf for `c`. -/
-- Not `@[simp]`: `simp` distributes the composition over the difference, and then uses
-- `map_eigenSubmodule_ι_comp_scaledEndOver_inv`.
@[reassoc]
theorem map_eigenSubmodule_ι_comp_scaledEndOver_inv_sub_id :
    (restrictToGlobalScalars hT f).map (eigenSubmodule ι φ hφ hT ↑c).ι ≫
      (scaledEndOver ι φ hφ hT ↑c⁻¹ f - 𝟙 _) = 0 := by
  rw [Preadditive.comp_sub, map_eigenSubmodule_ι_comp_scaledEndOver_inv, Category.comp_id, sub_self]

/-- `restrictToGlobalScalars` sends `c⁻¹ φ - 1` to `c⁻¹ φ - 1`. -/
private theorem map_scaledEnd_inv_sub_id :
    (restrictToGlobalScalars hT f).map (scaledEnd ι φ hφ hT ↑c⁻¹ - 𝟙 _) =
      scaledEndOver ι φ hφ hT ↑c⁻¹ f - 𝟙 _ := by
  rw [Functor.map_sub, CategoryTheory.Functor.map_id]

/-- The eigensheaf for `c` is the kernel of `c⁻¹ φ - 1` also as a sheaf of `k`-modules. -/
def isLimitMapEigensheafScaledKernelFork
    [J.HasSheafCompose (forget₂ (ModuleCat.{t} k) AddCommGrpCat.{t})] :
    IsLimit (KernelFork.ofι _ (map_eigenSubmodule_ι_comp_scaledEndOver_inv_sub_id ι φ hφ hT c f)) :=
  KernelFork.isLimitOfIsLimitOfIff' (KernelFork.mapIsLimit _
    (isLimitEigensheafScaledKernelFork ι φ hφ hT c) (restrictToGlobalScalars hT f)) _
      fun _ _ ↦ by rw [map_scaledEnd_inv_sub_id]

variable {ι φ hφ hT c} in
/-- If the sequence `0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0` is short exact on the underlying abelian sheaves,
for instance as a sequence of sheaves of `A`-modules, then so is the corresponding sequence of
sheaves of `k`-modules. -/
theorem shortExact_map_forget₂_scaledEndOver_inv_sub_id
    [J.HasSheafCompose (forget₂ (ModuleCat.{t} k) AddCommGrpCat.{t})]
    (hS : ((eigensheafShortComplex ι φ hφ hT c).map
      (_root_.SheafOfModules.toSheaf.{t} _)).ShortExact) :
    ((ShortComplex.mk _ _ (map_eigenSubmodule_ι_comp_scaledEndOver_inv_sub_id ι φ hφ hT c f)).map
      (sheafCompose J (forget₂ (ModuleCat.{t} k) AddCommGrpCat.{t}))).ShortExact := by
  have h := (shortExact_map_restrictToGlobalScalars_map_forget₂_iff hT f).mpr hS
  dsimp only [ShortComplex.map, eigensheafShortComplex] at h ⊢
  simp only [map_scaledEnd_inv_sub_id] at h
  exact h

end Ring

variable {A B : Sheaf J CommRingCat.{v}}
  {k : Type w} [CommRing k] [J.HasSheafCompose (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})]
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- **Degree zero**: the sections over `U` of the eigensheaf for `c`, as its cohomology in degree
`0`, are the cohomology in degree `0` of the complex `B(U) --(c⁻¹ φ - 1)--> B(U)`. This needs
neither that `c⁻¹ φ - 1` is an epimorphism nor the vanishing of any cohomology. -/
-- This and the two definitions below are the comparisons for a general endomorphism of a sheaf of
-- `k`-modules, as abbreviations, so that the descriptions and the naturality of those apply.
abbrev subOneComplexHomologyZeroIsoEigensheafH' (ι : A ⟶ B) (φ : B ⟶ B) (hφ : ι ≫ φ = ι) {T : C}
    (hT : IsTerminal T) (c : (A.obj.obj (op T))ˣ) (f : k →+* (ringCatSheaf A).obj.obj (op T))
    (U : C) :
    ((Sheaf.sectionsEnd (scaledEndOver ι φ hφ hT ↑c⁻¹ f) U).subOneComplex
      (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology 0 ≅
        ModuleCat.of k (((sheafCompose J (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})).obj
          ((restrictToGlobalScalars hT f).obj (eigensheaf ι φ hφ hT ↑c))).H'.{v} 0 U) :=
  Sheaf.subOneComplexHomologyZeroIsoH' (isLimitMapEigensheafScaledKernelFork ι φ hφ hT c f) U

variable {ι : A ⟶ B} {φ : B ⟶ B} {hφ : ι ≫ φ = ι} {T : C} {hT : IsTerminal T}
  {c : (A.obj.obj (op T))ˣ} (f : k →+* (ringCatSheaf A).obj.obj (op T))
  (hS : ((eigensheafShortComplex ι φ hφ hT c).map
    (_root_.SheafOfModules.toSheaf.{v} _)).ShortExact) (U : C)

/-- **Degree one**: suppose that `0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0` is short exact on the underlying
abelian sheaves. If the map from `H¹` of the eigensheaf over `U` to `H¹(U, B)` is zero, for instance
if `H¹(U, B) = 0`, then `H¹` of the eigensheaf over `U` is the cohomology in degree `1` of the
complex `B(U) --(c⁻¹ φ - 1)--> B(U)`. -/
abbrev subOneComplexHomologyOneIsoEigensheafH'
    (h : Sheaf.cohomologyMapLinear.{u, v, w, v}
      ((restrictToGlobalScalars hT f).map (eigenSubmodule ι φ hφ hT ↑c).ι) 1 U = 0) :
    ((Sheaf.sectionsEnd (scaledEndOver ι φ hφ hT ↑c⁻¹ f) U).subOneComplex
      (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology 1 ≅
        ModuleCat.of k (((sheafCompose J (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})).obj
          ((restrictToGlobalScalars hT f).obj (eigensheaf ι φ hφ hT ↑c))).H'.{v} 1 U) :=
  Sheaf.subOneComplexHomologyOneIsoH'
    (hi := map_eigenSubmodule_ι_comp_scaledEndOver_inv_sub_id ι φ hφ hT c f)
    (shortExact_map_forget₂_scaledEndOver_inv_sub_id f hS) U h

/-- **The cohomology of an eigensheaf.** Suppose that `0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0` is short exact on
the underlying abelian sheaves, as it is for a short exact sequence of sheaves of `A`-modules by
`TauCeti.SheafOfModules.shortExact_map_toSheaf`, and that `B` has no cohomology over `U` in those of
the degrees `n - 1` and `n` that are positive. Then the cohomology of the eigensheaf over `U` in
degree `n` is that of the complex `B(U) --(c⁻¹ φ - 1)--> B(U)` in degrees `0` and `1`, linearly over
every commutative ring `k` mapping to the global sections of `A`. -/
abbrev subOneComplexHomologyIsoEigensheafH' (n : ℕ)
    (h : ∀ j < n, n ≤ j + 2 → Subsingleton (Sheaf.H'.{v}
      ((_root_.SheafOfModules.toSheaf _).obj (restrictedUnit ι)) (j + 1) U)) :
    ((Sheaf.sectionsEnd (scaledEndOver ι φ hφ hT ↑c⁻¹ f) U).subOneComplex
      (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology n ≅
        ModuleCat.of k (((sheafCompose J (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})).obj
          ((restrictToGlobalScalars hT f).obj (eigensheaf ι φ hφ hT ↑c))).H'.{v} n U) :=
  Sheaf.subOneComplexHomologyIsoH'
    (hi := map_eigenSubmodule_ι_comp_scaledEndOver_inv_sub_id ι φ hφ hT c f)
    -- `restrictToGlobalScalars` does not change the underlying abelian sheaf, by definition; see
    -- `sheafCompose_forget₂_obj_restrictToGlobalScalars_obj`
    (shortExact_map_forget₂_scaledEndOver_inv_sub_id f hS) U n h

end Site

end

end TauCeti.SheafOfModules
