/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Endomorphism.SubOneComplex
public import TauCeti.CategoryTheory.Sites.SheafCohomology.CohomologyPresheafSequence.Linear

/-!
# The cohomology of the fixed subsheaf of an endomorphism

Let `F` be a sheaf of modules over a commutative ring `R` on a site, let `ψ` be an endomorphism of
`F`, and let `V` be the kernel of `ψ - 1`. Suppose that `ψ - 1` is an epimorphism of the underlying
abelian sheaves, so that there is a short exact sequence

```text
0 ⟶ V ⟶ F ⟶ F ⟶ 0
```

with second map `ψ - 1`. Over an object `X` with `Hⁿ(X, F) = 0` for all `n > 0`, the cohomology of
`V` is that of the two-term complex of `R`-modules

```text
F(X) --(ψ - 1)--> F(X)
```

in degrees `0` and `1`, the complex `Module.End.subOneComplex` of the endomorphism `ψ` of `F(X)`: so
`H⁰(X, V) = ker (ψ - 1)`, `H¹(X, V) = coker (ψ - 1)` and the cohomology in degrees `≥ 2` vanishes.

The identification in degree `0` needs no hypothesis on `F` and holds for every `ψ`, also if `ψ - 1`
is not an epimorphism. The one in degree `1` only needs that the map `H¹(X, V) → H¹(X, F)` is zero,
and the one in degree `n` the vanishing of `Hʲ(X, F)` for those of the degrees `j = n - 1` and
`j = n` that are positive. Without a hypothesis on `H¹`, the cokernel of `ψ - 1` still embeds in
`H¹(X, V)`, by `CategoryTheory.ShortComplex.ShortExact.ker_sectionClass`.

As in `TauCeti.CategoryTheory.Sites.SheafCohomology.CohomologyPresheafSequence.Linear`, the
exactness hypothesis concerns the underlying sequence of abelian sheaves.

## Main definitions

* `CategoryTheory.Sheaf.sectionsEnd`: the endomorphism of `F(X)` given by `ψ`.
* `CategoryTheory.Sheaf.subOneComplexHomologyZeroIsoH'`,
  `CategoryTheory.Sheaf.subOneComplexHomologyOneIsoH'`: the identifications in degrees `0` and `1`.
* `CategoryTheory.Sheaf.subOneComplexHomologyIsoH'`: the identification in every degree.

## Main results

* `CategoryTheory.Sheaf.subOneComplexHomologyZeroIsoH'_hom_naturality`,
  `CategoryTheory.Sheaf.subOneComplexHomologyOneIsoH'_hom_naturality` and
  `CategoryTheory.Sheaf.subOneComplexHomologyIsoH'_hom_naturality`: the identifications are natural
  in morphisms that intertwine the endomorphisms.
* `CategoryTheory.Sheaf.subOneComplexHomologyZeroIsoH'_hom_restrict`,
  `CategoryTheory.Sheaf.subOneComplexHomologyOneIsoH'_hom_restrict` and
  `CategoryTheory.Sheaf.subOneComplexHomologyIsoH'_hom_restrict`: the identifications are compatible
  with restriction along a morphism of the site.
-/

public section

open CategoryTheory Limits Opposite

universe u v w t

noncomputable section

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w}

section Ring

variable [Ring R]

/-- The endomorphism of the module of sections of `F` over `X` given by an endomorphism of `F`. -/
abbrev sectionsEnd {F : Sheaf J (ModuleCat.{t} R)} (ψ : F ⟶ F) (X : C) :
    Module.End R (F.obj.obj (op X)) :=
  (ψ.hom.app (op X)).hom

/-- On sections over `X`, the endomorphism `ψ - 𝟙 F` of sheaves is the endomorphism `ψ - 1`. -/
theorem sub_id_hom_app_hom {F : Sheaf J (ModuleCat.{t} R)} (ψ : F ⟶ F) (X : C) :
    ((ψ - 𝟙 F).hom.app (op X)).hom = sectionsEnd ψ X - 1 :=
  (rfl)

/-- A morphism of sheaves that intertwines two endomorphisms does so on sections. -/
theorem comp_sectionsEnd_eq {F G : Sheaf J (ModuleCat.{t} R)} {ψ : F ⟶ F} {ψ' : G ⟶ G}
    {f : F ⟶ G} (hf : ψ ≫ f = f ≫ ψ') (X : C) :
    (f.hom.app (op X)).hom ∘ₗ sectionsEnd ψ X = sectionsEnd ψ' X ∘ₗ (f.hom.app (op X)).hom :=
  -- composites of morphisms of sheaves are evaluated on sections one at a time, by definition
  congr(($(hf).hom.app (op X)).hom)

/-- The endomorphisms of the sections given by an endomorphism of `F` commute with restriction. -/
theorem map_comp_sectionsEnd_eq {F : Sheaf J (ModuleCat.{t} R)} (ψ : F ⟶ F) {X Y : C} (j : X ⟶ Y) :
    (F.obj.map j.op).hom ∘ₗ sectionsEnd ψ Y = sectionsEnd ψ X ∘ₗ (F.obj.map j.op).hom :=
  (congrArg ModuleCat.Hom.hom (ψ.hom.naturality j.op)).symm

/-- A morphism `f : F ⟶ F'` that intertwines `ψ` with `ψ'`, and a morphism `g` compatible with it on
the kernels, as a morphism between the sequences `V ⟶ F ⟶ F` and `V' ⟶ F' ⟶ F'`. -/
private abbrev subIdShortComplexHom {V F V' F' : Sheaf J (ModuleCat.{t} R)} {i : V ⟶ F} {ψ : F ⟶ F}
    {hi : i ≫ (ψ - 𝟙 F) = 0} {i' : V' ⟶ F'} {ψ' : F' ⟶ F'} {hi' : i' ≫ (ψ' - 𝟙 F') = 0}
    {f : F ⟶ F'} {g : V ⟶ V'} (hf : ψ ≫ f = f ≫ ψ') (hg : g ≫ i' = i ≫ f) :
    ShortComplex.mk i (ψ - 𝟙 F) hi ⟶ ShortComplex.mk i' (ψ' - 𝟙 F') hi' where
  τ₁ := g
  τ₂ := f
  τ₃ := f
  comm₁₂ := hg
  comm₂₃ := by simp [hf]

end Ring

variable [CommRing R] [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]
  [HasSheafify J AddCommGrpCat.{v}]
  {V F V' F' : Sheaf J (ModuleCat.{v} R)} {i : V ⟶ F} {ψ : F ⟶ F} {hi : i ≫ (ψ - 𝟙 F) = 0}
  {i' : V' ⟶ F'} {ψ' : F' ⟶ F'} {hi' : i' ≫ (ψ' - 𝟙 F') = 0}

variable [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
  (hV : IsLimit (KernelFork.ofι i hi)) (hV' : IsLimit (KernelFork.ofι i' hi'))
  (hS : ((ShortComplex.mk i (ψ - 𝟙 F) hi).map
    (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))).ShortExact)
  (hS' : ((ShortComplex.mk i' (ψ' - 𝟙 F') hi').map
    (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))).ShortExact) (X : C)

/-- **Degree zero**: if `V` is the kernel of `ψ - 1`, then `H⁰(X, V)` is the cohomology in degree
`0` of `F(X) --(ψ - 1)--> F(X)`. -/
-- Here and in degree one, the last map of the sequence is `ψ - 1` on sections by
-- `sub_id_hom_app_hom`, which holds by definition.
def subOneComplexHomologyZeroIsoH' :
    ((sectionsEnd ψ X).subOneComplex (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology 0 ≅
      ModuleCat.of R
        (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{v} 0 X) :=
  (sectionsEnd ψ X).subOneComplexHomologyIso₀ _ ≪≫
    (cohomologyZeroLinearEquivKer (S := .mk i (ψ - 𝟙 F) hi) hV X).symm.toModuleIso

/-- The comparison in degree zero, as a composite. -/
private theorem subOneComplexHomologyZeroIsoH'_hom :
    (subOneComplexHomologyZeroIsoH' hV X).hom =
      ((sectionsEnd ψ X).subOneComplexHomologyIso₀ (ComplexShape.up_mk (0 : ℤ) 1 rfl)).hom ≫
        (cohomologyZeroLinearEquivKer (S := .mk i (ψ - 𝟙 F) hi) hV X).symm.toModuleIso.hom :=
  (rfl)

/-- In degree zero, the comparison is the identification of both sides with the kernel of `ψ - 1` on
`F(X)`. -/
theorem subOneComplexHomologyZeroIsoH'_hom_comp_cohomologyZeroLinearEquivKer :
    (subOneComplexHomologyZeroIsoH' hV X).hom ≫
        (cohomologyZeroLinearEquivKer (S := .mk i (ψ - 𝟙 F) hi) hV X).toModuleIso.hom =
      ((sectionsEnd ψ X).subOneComplexHomologyIso₀ (ComplexShape.up_mk (0 : ℤ) 1 rfl)).hom :=
  -- `toModuleIso` sends the inverse of an equivalence to the inverse isomorphism, by definition
  (Iso.eq_comp_inv _).mp (subOneComplexHomologyZeroIsoH'_hom hV X)

/-- **Degree one**: suppose that the sequence `0 ⟶ V ⟶ F ⟶ F ⟶ 0` with second map `ψ - 1` is short
exact on the underlying abelian sheaves. If the map `H¹(X, V) → H¹(X, F)` is zero, for instance if
`H¹(X, F) = 0`, then `H¹(X, V)` is the cohomology in degree `1` of `F(X) --(ψ - 1)--> F(X)`. -/
def subOneComplexHomologyOneIsoH'
    (h : cohomologyMapLinear.{u, v, w, v} i 1 X = 0) :
    ((sectionsEnd ψ X).subOneComplex (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology 1 ≅
      ModuleCat.of R
        (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{v} 1 X) :=
  (sectionsEnd ψ X).subOneComplexHomologyIso₁ _ ≪≫
    (hS.quotRangeLinearEquivCohomologyOne X h).toModuleIso

/-- The comparison in degree one, as a composite. -/
private theorem subOneComplexHomologyOneIsoH'_hom
    (h : cohomologyMapLinear.{u, v, w, v} i 1 X = 0) :
    (subOneComplexHomologyOneIsoH' hS X h).hom =
      ((sectionsEnd ψ X).subOneComplexHomologyIso₁ (ComplexShape.up_mk (0 : ℤ) 1 rfl)).hom ≫
        (hS.quotRangeLinearEquivCohomologyOne X h).toModuleIso.hom :=
  (rfl)

/-- In degree one, the comparison sends the residue class of a section `s` of `F` over `X` to the
class of `s` in `H¹(X, V)`. -/
theorem subOneComplexHomologyIso₁_inv_comp_subOneComplexHomologyOneIsoH'_hom_apply
    (h : cohomologyMapLinear.{u, v, w, v} i 1 X = 0)
    (s : F.obj.obj (op X)) :
    (((sectionsEnd ψ X).subOneComplexHomologyIso₁ (ComplexShape.up_mk (0 : ℤ) 1 rfl)).inv ≫
        (subOneComplexHomologyOneIsoH' hS X h).hom) (Submodule.Quotient.mk s) =
      hS.sectionClass X s := by
  have h₁ := (Iso.inv_comp_eq _).mpr (subOneComplexHomologyOneIsoH'_hom hS X h)
  -- `toModuleIso` is the given equivalence on elements, by definition
  exact congr($h₁ (Submodule.Quotient.mk s)).trans
    (hS.quotRangeLinearEquivCohomologyOne_mk X h s)

/-- **The cohomology of the fixed subsheaf.** Suppose that the sequence `0 ⟶ V ⟶ F ⟶ F ⟶ 0` with
second map `ψ - 1` is short exact on the underlying abelian sheaves. If `Hʲ(X, F) = 0` for
`j = n - 1` and `j = n`, as far as these degrees are positive, then `Hⁿ(X, V)` is the cohomology in
degree `n` of the complex `F(X) --(ψ - 1)--> F(X)` in degrees `0` and `1`. -/
-- The complex is indexed by `ℤ`. The casts of the literals `0` and `1` from `ℕ` to `ℤ` are `0` and
-- `1` by definition, so the isomorphisms in degrees zero and one have the stated types. The same
-- holds for the statements in degrees `0` and `1` below.
def subOneComplexHomologyIsoH' : ∀ (n : ℕ) (_ : ∀ j < n, n ≤ j + 2 → Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (j + 1) X)),
    ((sectionsEnd ψ X).subOneComplex (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology n ≅
      ModuleCat.of R
        (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{v} n X)
  | 0, _ =>
    -- `V` is the kernel of `ψ - 1`, because this holds for the underlying abelian sheaves
    have hV : IsLimit (KernelFork.ofι i hi) :=
      isLimitOfReflects (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))
        ((KernelFork.isLimitMapConeEquiv _ _).symm hS.fIsKernel)
    subOneComplexHomologyZeroIsoH' hV X
  | 1, h =>
    have := h 0 zero_lt_one one_le_two
    subOneComplexHomologyOneIsoH' hS X (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
  | n + 2, h =>
    ((sectionsEnd ψ X).isZero_subOneComplex_homology _ _ (by lia) (by lia)).iso
      (@ModuleCat.isZero_of_subsingleton _ _ _
        (H'.subsingleton_X₁ hS X (n + 1) (h n (by lia) (by lia)) (h (n + 1) (by lia) (by lia))))

/-- In degree `0`, `subOneComplexHomologyIsoH'` is `subOneComplexHomologyZeroIsoH'`. -/
theorem subOneComplexHomologyIsoH'_zero
    (h : ∀ j < 0, 0 ≤ j + 2 → Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (j + 1) X)) :
    subOneComplexHomologyIsoH' hS X 0 h = subOneComplexHomologyZeroIsoH' hV X :=
  -- the left side is by definition the comparison in degree zero, for another proof that `V` is the
  -- kernel of `ψ - 1`
  congrArg (subOneComplexHomologyZeroIsoH' · X) (Subsingleton.elim _ _)

/-- In degree `1`, `subOneComplexHomologyIsoH'` is `subOneComplexHomologyOneIsoH'`. -/
theorem subOneComplexHomologyIsoH'_one
    (h : ∀ j < 1, 1 ≤ j + 2 → Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (j + 1) X))
    (h₁ : cohomologyMapLinear.{u, v, w, v} i 1 X = 0) :
    subOneComplexHomologyIsoH' hS X 1 h = subOneComplexHomologyOneIsoH' hS X h₁ :=
  (rfl)

/-! ### Naturality -/

section Naturality

/-- The comparison in degree zero is compatible with a linear map `α` on the sections that
intertwines the endomorphisms, and a map `β` on `H⁰` that is `α` on the underlying sections. -/
private theorem homologyMap_comp_subOneComplexHomologyZeroIsoH'_hom {X X' : C}
    (α : F.obj.obj (op X) →ₗ[R] F'.obj.obj (op X'))
    (hα : α ∘ₗ sectionsEnd ψ X = sectionsEnd ψ' X' ∘ₗ α)
    (β : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{v} 0 X →ₗ[R]
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V').H'.{v} 0 X')
    (hβ : ∀ x, (cohomologyZeroLinearEquivKer (S := .mk i' (ψ' - 𝟙 F') hi') hV' X' (β x) :
        F'.obj.obj (op X')) =
      α (cohomologyZeroLinearEquivKer (S := .mk i (ψ - 𝟙 F) hi) hV X x)) :
    HomologicalComplex.homologyMap (Module.End.subOneComplexMap
          (ComplexShape.up_mk (0 : ℤ) 1 rfl) α hα) 0 ≫ (subOneComplexHomologyZeroIsoH' hV' X').hom =
      (subOneComplexHomologyZeroIsoH' hV X).hom ≫ ModuleCat.ofHom β := by
  have h₀ := Module.End.subOneComplexHomologyIso₀_hom_naturality
    (ComplexShape.up_mk (0 : ℤ) 1 rfl) _ hα
  have key : ModuleCat.ofHom (α.restrict (Module.End.ker_sub_one_le_comap_of_comp_eq_comp hα)) ≫
      (cohomologyZeroLinearEquivKer (S := .mk i' (ψ' - 𝟙 F') hi') hV' X').symm.toModuleIso.hom =
    (cohomologyZeroLinearEquivKer (S := .mk i (ψ - 𝟙 F) hi) hV X).symm.toModuleIso.hom ≫
      ModuleCat.ofHom β := by
    ext x
    -- composites in `ModuleCat` are evaluated on elements one map at a time, and `toModuleIso` is
    -- the given equivalence on elements, both by definition
    refine (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext ?_)
    refine .trans ?_ (hβ _).symm
    -- the restriction of `α` to the kernels is `α` on the underlying sections, by definition
    exact congrArg α (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ x).symm)
  rw [subOneComplexHomologyZeroIsoH'_hom hV', subOneComplexHomologyZeroIsoH'_hom hV]
  exact (CommSq.vert_comp ⟨h₀⟩ ⟨key⟩).w

/-- The comparison in degree one is compatible with a linear map `α` on the sections that
intertwines the endomorphisms, and a map `β` on `H¹` that sends the class of `s` to that of
`α s`. -/
private theorem homologyMap_comp_subOneComplexHomologyOneIsoH'_hom {X X' : C}
    (α : F.obj.obj (op X) →ₗ[R] F'.obj.obj (op X'))
    (hα : α ∘ₗ sectionsEnd ψ X = sectionsEnd ψ' X' ∘ₗ α)
    (β : ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{v} 1 X →ₗ[R]
      ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V').H'.{v} 1 X')
    (hβ : ∀ s : F.obj.obj (op X), hS'.sectionClass X' (α s) = β (hS.sectionClass X s))
    (h : cohomologyMapLinear.{u, v, w, v} i 1 X = 0)
    (h' : cohomologyMapLinear.{u, v, w, v} i' 1 X' = 0) :
    HomologicalComplex.homologyMap (Module.End.subOneComplexMap
          (ComplexShape.up_mk (0 : ℤ) 1 rfl) α hα) 1 ≫
        (subOneComplexHomologyOneIsoH' hS' X' h').hom =
      (subOneComplexHomologyOneIsoH' hS X h).hom ≫ ModuleCat.ofHom β := by
  have h₁ := Module.End.subOneComplexHomologyIso₁_inv_naturality
    (ComplexShape.up_mk (0 : ℤ) 1 rfl) _ hα
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv] at h₁
  have key : ModuleCat.ofHom ((LinearMap.range (sectionsEnd ψ X - 1)).mapQ _ α
        (Module.End.range_sub_one_le_comap_of_comp_eq_comp hα)) ≫
      (hS'.quotRangeLinearEquivCohomologyOne X' h').toModuleIso.hom =
    (hS.quotRangeLinearEquivCohomologyOne X h).toModuleIso.hom ≫ ModuleCat.ofHom β :=
    -- as in degree zero, composites and `toModuleIso` are evaluated on elements by definition, and
    -- so is `mapQ` on the residue class of a section
    ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun s ↦
      (hS'.quotRangeLinearEquivCohomologyOne_mk X' h' _).trans
        ((hβ s).trans (congrArg β (hS.quotRangeLinearEquivCohomologyOne_mk X h s).symm))))
  rw [subOneComplexHomologyOneIsoH'_hom hS', subOneComplexHomologyOneIsoH'_hom hS]
  exact (CommSq.vert_comp ⟨h₁⟩ ⟨key⟩).w

section Coefficients

variable (f : F ⟶ F') (g : V ⟶ V') (hf : ψ ≫ f = f ≫ ψ') (hg : g ≫ i' = i ≫ f)

include hg in
/-- **Naturality in degree zero.** Let `f : F ⟶ F'` intertwine `ψ` with `ψ'`, and let `g : V ⟶ V'`
be the induced morphism of kernels. Under `subOneComplexHomologyZeroIsoH'`, the map induced by `g`
on `H⁰` is the one induced by `f` on the cohomology of the two-term complexes. -/
theorem subOneComplexHomologyZeroIsoH'_hom_naturality :
    HomologicalComplex.homologyMap (Module.End.subOneComplexMap
          (ComplexShape.up_mk (0 : ℤ) 1 rfl) (f.hom.app (op X)).hom (comp_sectionsEnd_eq hf X)) 0 ≫
        (subOneComplexHomologyZeroIsoH' hV' X).hom =
      (subOneComplexHomologyZeroIsoH' hV X).hom ≫ ModuleCat.ofHom (cohomologyMapLinear g 0 X) :=
  homologyMap_comp_subOneComplexHomologyZeroIsoH'_hom hV hV' _ _ _
    (coe_cohomologyZeroLinearEquivKer_apply_cohomologyMapLinear hV hV'
      (subIdShortComplexHom hf hg) X)

include hg in
/-- **Naturality in degree one.** With `f` and `g` as in
`subOneComplexHomologyZeroIsoH'_hom_naturality`, the map induced by `g` on `H¹` is the one induced
by `f` on the cohomology of the two-term complexes, under `subOneComplexHomologyOneIsoH'`. -/
theorem subOneComplexHomologyOneIsoH'_hom_naturality
    (h : cohomologyMapLinear.{u, v, w, v} i 1 X = 0)
    (h' : cohomologyMapLinear.{u, v, w, v} i' 1 X = 0) :
    HomologicalComplex.homologyMap (Module.End.subOneComplexMap
          (ComplexShape.up_mk (0 : ℤ) 1 rfl) (f.hom.app (op X)).hom (comp_sectionsEnd_eq hf X)) 1 ≫
        (subOneComplexHomologyOneIsoH' hS' X h').hom =
      (subOneComplexHomologyOneIsoH' hS X h).hom ≫ ModuleCat.ofHom (cohomologyMapLinear g 1 X) :=
  homologyMap_comp_subOneComplexHomologyOneIsoH'_hom hS hS' _ _ _
    (LinearMap.congr_fun (hS.sectionClass_naturality hS' (subIdShortComplexHom hf hg) X)) h h'

include hg in
/-- **Naturality.** With `f` and `g` as in `subOneComplexHomologyZeroIsoH'_hom_naturality`, the map
induced by `g` on cohomology is the one induced by `f` on the cohomology of the two-term complexes,
under `subOneComplexHomologyIsoH'`. -/
theorem subOneComplexHomologyIsoH'_hom_naturality : ∀ (n : ℕ)
    (h : ∀ j < n, n ≤ j + 2 → Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (j + 1) X))
    (h' : ∀ j < n, n ≤ j + 2 → Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F').H'.{v} (j + 1) X)),
    HomologicalComplex.homologyMap (Module.End.subOneComplexMap
          (ComplexShape.up_mk (0 : ℤ) 1 rfl) (f.hom.app (op X)).hom (comp_sectionsEnd_eq hf X)) n ≫
        (subOneComplexHomologyIsoH' hS' X n h').hom =
      (subOneComplexHomologyIsoH' hS X n h).hom ≫ ModuleCat.ofHom (cohomologyMapLinear g n X)
  | 0, _, _ => subOneComplexHomologyZeroIsoH'_hom_naturality _ _ X f g hf hg
  | 1, _, _ => subOneComplexHomologyOneIsoH'_hom_naturality hS hS' X f g hf hg _ _
  | n + 2, _, _ =>
    (Module.End.isZero_subOneComplex_homology _ _ _ (by lia) (by lia)).eq_of_src _ _

end Coefficients

section Restriction

variable {X} {Y : C} (j : X ⟶ Y)

/-- **Restriction in degree zero.** Under `subOneComplexHomologyZeroIsoH'`, restriction along
`j : X ⟶ Y` on `H⁰` is the map induced by `F(Y) → F(X)` on the cohomology of the two-term
complexes. -/
theorem subOneComplexHomologyZeroIsoH'_hom_restrict :
    HomologicalComplex.homologyMap (Module.End.subOneComplexMap
          (ComplexShape.up_mk (0 : ℤ) 1 rfl) (F.obj.map j.op).hom (map_comp_sectionsEnd_eq ψ j)) 0 ≫
        (subOneComplexHomologyZeroIsoH' hV X).hom =
      (subOneComplexHomologyZeroIsoH' hV Y).hom ≫
        ModuleCat.ofHom (cohomologyRestrictLinear V 0 j) :=
  homologyMap_comp_subOneComplexHomologyZeroIsoH'_hom hV hV _ _ _
    (coe_cohomologyZeroLinearEquivKer_apply_cohomologyRestrictLinear
      (S := .mk i (ψ - 𝟙 F) hi) hV j)

/-- **Restriction in degree one.** Under `subOneComplexHomologyOneIsoH'`, restriction along
`j : X ⟶ Y` on `H¹` is the map induced by `F(Y) → F(X)` on the cohomology of the two-term
complexes. -/
theorem subOneComplexHomologyOneIsoH'_hom_restrict
    (h : cohomologyMapLinear.{u, v, w, v} i 1 X = 0)
    (h' : cohomologyMapLinear.{u, v, w, v} i 1 Y = 0) :
    HomologicalComplex.homologyMap (Module.End.subOneComplexMap
          (ComplexShape.up_mk (0 : ℤ) 1 rfl) (F.obj.map j.op).hom (map_comp_sectionsEnd_eq ψ j)) 1 ≫
        (subOneComplexHomologyOneIsoH' hS X h).hom =
      (subOneComplexHomologyOneIsoH' hS Y h').hom ≫
        ModuleCat.ofHom (cohomologyRestrictLinear V 1 j) :=
  homologyMap_comp_subOneComplexHomologyOneIsoH'_hom hS hS _ _ _ (hS.sectionClass_map j) h' h

/-- **Restriction.** Under `subOneComplexHomologyIsoH'`, restriction along `j : X ⟶ Y` on the
cohomology of `V` is the map induced by `F(Y) → F(X)` on the cohomology of the two-term
complexes. -/
theorem subOneComplexHomologyIsoH'_hom_restrict : ∀ (n : ℕ)
    (h : ∀ j < n, n ≤ j + 2 → Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (j + 1) X))
    (h' : ∀ j < n, n ≤ j + 2 → Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (j + 1) Y)),
    HomologicalComplex.homologyMap (Module.End.subOneComplexMap
          (ComplexShape.up_mk (0 : ℤ) 1 rfl) (F.obj.map j.op).hom (map_comp_sectionsEnd_eq ψ j)) n ≫
        (subOneComplexHomologyIsoH' hS X n h).hom =
      (subOneComplexHomologyIsoH' hS Y n h').hom ≫
        ModuleCat.ofHom (cohomologyRestrictLinear V n j)
  | 0, _, _ => subOneComplexHomologyZeroIsoH'_hom_restrict _ j
  | 1, _, _ => subOneComplexHomologyOneIsoH'_hom_restrict hS j _ _
  | n + 2, _, _ =>
    (Module.End.isZero_subOneComplex_homology _ _ _ (by lia) (by lia)).eq_of_src _ _

end Restriction

end Naturality

end CategoryTheory.Sheaf
