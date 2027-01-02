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

* `TauCeti.SheafOfModules.scaledEndOver`: the endomorphism `c⁻¹ φ` of `B` as a sheaf of `k`-modules.
* `TauCeti.SheafOfModules.subOneComplexHomologyIsoEigensheafH'`: the cohomology of the eigensheaf is
  that of the two-term complex of `c⁻¹ φ - 1`.

## Main results

* `TauCeti.SheafOfModules.shortExact_map_forget₂_scaledEndOver_sub_id`: the sequence of abelian
  sheaves underlying the sequence of the eigensheaf, as a sequence of sheaves of `k`-modules, is
  short exact.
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

/-- The endomorphism `c⁻¹ φ` of `B` as a sheaf of `k`-modules, for a unit `c` of the global sections
of `A` and a homomorphism `f` from `k` to the global sections of `A`. -/
abbrev scaledEndOver : (restrictToGlobalScalars hT f).obj (restrictedUnit ι) ⟶
    (restrictToGlobalScalars hT f).obj (restrictedUnit ι) :=
  (restrictToGlobalScalars hT f).map (scaledEnd ι φ hφ hT ↑c⁻¹)

/-- On sections, `scaledEndOver` is `s ↦ c⁻¹ * φ s`. -/
-- The sections of the source of `scaledEndOver` are those of `B` by definition. The equation is
-- stated in `B(U)`, where the product makes sense.
@[simp]
theorem scaledEndOver_hom_app_hom_apply {U : C} (s : B.obj.obj (op U)) :
    @Eq (B.obj.obj (op U)) (((scaledEndOver ι φ hφ hT c f).hom.app (op U)).hom s)
      (ι.hom.app (op U) (A.obj.map (hT.from U).op ↑c⁻¹) * φ.hom.app (op U) s) :=
  show @Eq (B.obj.obj (op U)) _ _ from
    (restrictToGlobalScalars_map_hom_app_apply hT f (scaledEnd ι φ hφ hT ↑c⁻¹) (op U) s).trans
      (scaledEnd_val_app ι φ hφ hT _ s)

/-- The endomorphism `c⁻¹ φ - 1` of sheaves of `k`-modules vanishes on the eigensheaf for `c`. -/
theorem map_eigenSubmodule_ι_comp_scaledEndOver_sub_id :
    (restrictToGlobalScalars hT f).map (eigenSubmodule ι φ hφ hT ↑c).ι ≫
      (scaledEndOver ι φ hφ hT c f - 𝟙 _) = 0 := by
  rw [← (restrictToGlobalScalars hT f).map_id, ← Functor.map_sub, ← Functor.map_comp,
    eigenSubmodule_ι_comp_scaledEnd_sub_id, Functor.map_zero]

variable {ι φ hφ hT c} in
/-- If the sequence `0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0` of sheaves of `A`-modules is exact, then the
corresponding sequence of sheaves of `k`-modules has a short exact underlying sequence of abelian
sheaves. -/
theorem shortExact_map_forget₂_scaledEndOver_sub_id
    [J.HasSheafCompose (forget₂ (ModuleCat.{t} k) AddCommGrpCat.{t})]
    [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
    (hS : (eigensheafShortComplex ι φ hφ hT c).ShortExact) :
    ((ShortComplex.mk _ _ (map_eigenSubmodule_ι_comp_scaledEndOver_sub_id ι φ hφ hT c f)).map
      (sheafCompose J (forget₂ (ModuleCat.{t} k) AddCommGrpCat.{t}))).ShortExact := by
  have hg : (restrictToGlobalScalars hT f).map (scaledEnd ι φ hφ hT ↑c⁻¹ - 𝟙 _) =
      scaledEndOver ι φ hφ hT c f - 𝟙 _ := by
    rw [Functor.map_sub, CategoryTheory.Functor.map_id]
  have h := shortExact_map_restrictToGlobalScalars_map_forget₂ hT f hS
  dsimp only [ShortComplex.map] at h ⊢
  simp only [hg] at h
  exact h

end Ring

/-- **The cohomology of an eigensheaf.** Suppose that `0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0` is exact and that
`B` has no cohomology over `U` in those of the degrees `n - 1` and `n` that are positive. Then the
cohomology of the eigensheaf over `U` in degree `n` is that of the complex
`B(U) --(c⁻¹ φ - 1)--> B(U)` in degrees `0` and `1`, linearly over every commutative ring `k`
mapping to the global sections of `A`. -/
def subOneComplexHomologyIsoEigensheafH' {A B : Sheaf J CommRingCat.{v}} {ι : A ⟶ B}
    {φ : B ⟶ B} {hφ : ι ≫ φ = ι} {T : C} {hT : IsTerminal T}
    {c : (A.obj.obj (op T))ˣ} {k : Type w} [CommRing k]
    [J.HasSheafCompose (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})]
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    (f : k →+* (ringCatSheaf A).obj.obj (op T))
    (hS : (eigensheafShortComplex ι φ hφ hT c).ShortExact) (U : C) (n : ℕ)
    (h : ∀ j < n, n ≤ j + 2 → Subsingleton (Sheaf.H'.{v}
      ((_root_.SheafOfModules.toSheaf _).obj (restrictedUnit ι)) (j + 1) U)) :
    ((Sheaf.sectionsEnd (scaledEndOver ι φ hφ hT c f) U).subOneComplex
      (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology n ≅
        ModuleCat.of k (((sheafCompose J (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})).obj
          ((restrictToGlobalScalars hT f).obj (eigensheaf ι φ hφ hT ↑c))).H'.{v} n U) :=
  Sheaf.subOneComplexHomologyIsoH'
    (hi := map_eigenSubmodule_ι_comp_scaledEndOver_sub_id ι φ hφ hT c f)
    -- `restrictToGlobalScalars` does not change the underlying abelian sheaf, by definition; see
    -- `sheafCompose_forget₂_obj_restrictToGlobalScalars_obj`
    (shortExact_map_forget₂_scaledEndOver_sub_id f hS) U n h

/-- `subOneComplexHomologyIsoEigensheafH'` is the comparison
`CategoryTheory.Sheaf.subOneComplexHomologyIsoH'` for the endomorphism `c⁻¹ φ` of `B`, so the
descriptions of the latter in degrees `0` and `1` and its naturality apply. -/
theorem subOneComplexHomologyIsoEigensheafH'_def
    {A B : Sheaf J CommRingCat.{v}} {ι : A ⟶ B} {φ : B ⟶ B} {hφ : ι ≫ φ = ι} {T : C}
    {hT : IsTerminal T} {c : (A.obj.obj (op T))ˣ} {k : Type w} [CommRing k]
    [J.HasSheafCompose (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})]
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
    (f : k →+* (ringCatSheaf A).obj.obj (op T))
    (hS : (eigensheafShortComplex ι φ hφ hT c).ShortExact) (U : C) (n : ℕ)
    (h : ∀ j < n, n ≤ j + 2 → Subsingleton (Sheaf.H'.{v}
      ((_root_.SheafOfModules.toSheaf _).obj (restrictedUnit ι)) (j + 1) U)) :
    subOneComplexHomologyIsoEigensheafH' f hS U n h =
      Sheaf.subOneComplexHomologyIsoH'
        (hi := map_eigenSubmodule_ι_comp_scaledEndOver_sub_id ι φ hφ hT c f)
        (shortExact_map_forget₂_scaledEndOver_sub_id f hS) U n h :=
  (rfl)

end Site

end

end TauCeti.SheafOfModules
