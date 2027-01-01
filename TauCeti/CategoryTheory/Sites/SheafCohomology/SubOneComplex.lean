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
is not an epimorphism. The one in degree `n` only needs the vanishing of `Hʲ(X, F)` for `1 ≤ j ≤ n`.
If `H¹(X, F)` does not vanish, the cokernel of `ψ - 1` still embeds in `H¹(X, V)`, by
`CategoryTheory.ShortComplex.ShortExact.ker_sectionClass`.

As in `TauCeti.CategoryTheory.Sites.SheafCohomology.CohomologyPresheafSequence.Linear`, the
exactness hypothesis concerns the underlying sequence of abelian sheaves.

## Main definitions

* `CategoryTheory.Sheaf.sectionsEnd`: the endomorphism of `F(X)` given by `ψ`.
* `CategoryTheory.Sheaf.subOneComplexHomologyZeroIso`,
  `CategoryTheory.Sheaf.subOneComplexHomologyOneIso`: the identifications in degrees `0` and `1`.
* `CategoryTheory.Sheaf.subOneComplexHomologyIso`: the identification in every degree.

## Main results

* `CategoryTheory.Sheaf.subsingleton_H'_add_two`: `Hⁿ⁺²(X, V)` vanishes if `Hⁿ⁺¹(X, F)` and
  `Hⁿ⁺²(X, F)` do.
* `CategoryTheory.Sheaf.subOneComplexHomologyZeroIso_hom_naturality`,
  `CategoryTheory.Sheaf.subOneComplexHomologyOneIso_hom_naturality` and
  `CategoryTheory.Sheaf.subOneComplexHomologyIso_hom_naturality`: the identifications are natural in
  morphisms that intertwine the endomorphisms.
-/

public section

open CategoryTheory Limits Opposite

universe u v w w' t

noncomputable section

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w}

private theorem trans_hom_naturality {D : Type*} [Category D] {A B E A' B' E' : D} (e₁ : A ≅ B)
    (e₂ : B ≅ E) (e₁' : A' ≅ B') (e₂' : B' ≅ E') {a : A ⟶ A'} {b : B ⟶ B'} {c : E ⟶ E'}
    (h₁ : a ≫ e₁'.hom = e₁.hom ≫ b) (h₂ : b ≫ e₂'.hom = e₂.hom ≫ c) :
    a ≫ (e₁' ≪≫ e₂').hom = (e₁ ≪≫ e₂).hom ≫ c := by
  simp [reassoc_of% h₁, h₂]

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
  congr(($(hf).hom.app (op X)).hom)

/-- A morphism `f : F ⟶ F'` that intertwines `ψ` with `ψ'`, and a morphism `g` compatible with it on
the kernels, as a morphism between the sequences `V ⟶ F ⟶ F` and `V' ⟶ F' ⟶ F'`. -/
abbrev subIdShortComplexHom {V F V' F' : Sheaf J (ModuleCat.{t} R)} {i : V ⟶ F} {ψ : F ⟶ F}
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

/-- Suppose that the sequence `0 ⟶ V ⟶ F ⟶ F ⟶ 0` with second map `ψ - 1` is short exact on the
underlying abelian sheaves. Then `Hⁿ⁺²(X, V)` vanishes if `Hⁿ⁺¹(X, F)` and `Hⁿ⁺²(X, F)` do. -/
theorem subsingleton_H'_add_two [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
    (hS : ((ShortComplex.mk i (ψ - 𝟙 F) hi).map
      (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))).ShortExact) (X : C) (n : ℕ)
    (h₁ : Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} (n + 1) X))
    (h₂ : Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{w'} (n + 2) X)) :
    Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{w'} (n + 2) X) :=
  H'.subsingleton_X₁ hS X (n + 1) h₁ h₂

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
def subOneComplexHomologyZeroIso :
    ((sectionsEnd ψ X).subOneComplex (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology 0 ≅
      ModuleCat.of R
        (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{v} 0 X) :=
  (sectionsEnd ψ X).subOneComplexHomologyIso₀ _ ≪≫
    (cohomologyZeroLinearEquivKer (S := .mk i (ψ - 𝟙 F) hi) hV X).symm.toModuleIso

/-- In degree zero, the comparison is the identification of both sides with the kernel of `ψ - 1` on
`F(X)`. -/
theorem subOneComplexHomologyZeroIso_hom_comp :
    (subOneComplexHomologyZeroIso hV X).hom ≫
        (cohomologyZeroLinearEquivKer (S := .mk i (ψ - 𝟙 F) hi) hV X).toModuleIso.hom =
      ((sectionsEnd ψ X).subOneComplexHomologyIso₀ (ComplexShape.up_mk (0 : ℤ) 1 rfl)).hom :=
  (Iso.eq_comp_inv _).mp rfl

/-- **Degree one**: suppose that the sequence `0 ⟶ V ⟶ F ⟶ F ⟶ 0` with second map `ψ - 1` is short
exact on the underlying abelian sheaves. If `H¹(X, F) = 0`, then `H¹(X, V)` is the cohomology in
degree `1` of `F(X) --(ψ - 1)--> F(X)`. -/
def subOneComplexHomologyOneIso
    (h : Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} 1 X)) :
    ((sectionsEnd ψ X).subOneComplex (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology 1 ≅
      ModuleCat.of R
        (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{v} 1 X) :=
  (sectionsEnd ψ X).subOneComplexHomologyIso₁ _ ≪≫
    (hS.quotRangeLinearEquivCohomologyOne X h).toModuleIso

/-- In degree one, the comparison sends the residue class of a section `s` of `F` over `X` to the
class of `s` in `H¹(X, V)`. -/
theorem subOneComplexHomologyIso₁_inv_comp_subOneComplexHomologyOneIso_hom_apply
    (h : Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} 1 X))
    (s : F.obj.obj (op X)) :
    (((sectionsEnd ψ X).subOneComplexHomologyIso₁ (ComplexShape.up_mk (0 : ℤ) 1 rfl)).inv ≫
        (subOneComplexHomologyOneIso hS X h).hom) (Submodule.Quotient.mk s) =
      hS.sectionClass X s := by
  have h₁ := Iso.inv_hom_id_assoc ((sectionsEnd ψ X).subOneComplexHomologyIso₁
    (ComplexShape.up_mk (0 : ℤ) 1 rfl)) (hS.quotRangeLinearEquivCohomologyOne X h).toModuleIso.hom
  exact congr($h₁ (Submodule.Quotient.mk s)).trans
    (hS.quotRangeLinearEquivCohomologyOne_mk X h s)

/-- **The cohomology of the fixed subsheaf.** Suppose that the sequence `0 ⟶ V ⟶ F ⟶ F ⟶ 0` with
second map `ψ - 1` is short exact on the underlying abelian sheaves. If `Hʲ(X, F) = 0` for
`1 ≤ j ≤ n`, then `Hⁿ(X, V)` is the cohomology in degree `n` of the complex
`F(X) --(ψ - 1)--> F(X)` in degrees `0` and `1`. -/
def subOneComplexHomologyIso : ∀ (n : ℕ) (_ : ∀ j < n, Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (j + 1) X)),
    ((sectionsEnd ψ X).subOneComplex (ComplexShape.up_mk (0 : ℤ) 1 rfl)).homology n ≅
      ModuleCat.of R
        (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj V).H'.{v} n X)
  | 0, _ =>
    -- `V` is the kernel of `ψ - 1`, because this holds for the underlying abelian sheaves
    have hV : IsLimit (KernelFork.ofι i hi) :=
      isLimitOfReflects (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))
        ((KernelFork.isLimitMapConeEquiv _ _).symm hS.fIsKernel)
    subOneComplexHomologyZeroIso hV X
  | 1, h => subOneComplexHomologyOneIso hS X (h 0 (by lia))
  | n + 2, h =>
    have := subsingleton_H'_add_two hS X n (h n (by lia)) (h (n + 1) (by lia))
    ((sectionsEnd ψ X).isZero_subOneComplex_homology _ _ (by lia) (by lia)).iso
      (ModuleCat.isZero_of_subsingleton _)

/-- In degree `0`, `subOneComplexHomologyIso` is `subOneComplexHomologyZeroIso`. -/
theorem subOneComplexHomologyIso_zero
    (h : ∀ j < 0, Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (j + 1) X)) :
    subOneComplexHomologyIso hS X 0 h = subOneComplexHomologyZeroIso hV X :=
  congrArg (subOneComplexHomologyZeroIso · X) (Subsingleton.elim _ _)

/-- In degree `1`, `subOneComplexHomologyIso` is `subOneComplexHomologyOneIso`. -/
theorem subOneComplexHomologyIso_one
    (h : ∀ j < 1, Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (j + 1) X)) :
    subOneComplexHomologyIso hS X 1 h = subOneComplexHomologyOneIso hS X (h 0 zero_lt_one) :=
  (rfl)

/-! ### Naturality -/

section Naturality

variable (f : F ⟶ F') (g : V ⟶ V') (hf : ψ ≫ f = f ≫ ψ') (hg : g ≫ i' = i ≫ f)

include hg in
/-- **Naturality in degree zero.** Let `f : F ⟶ F'` intertwine `ψ` with `ψ'`, and let `g : V ⟶ V'`
be the induced morphism of kernels. Under `subOneComplexHomologyZeroIso`, the map induced by `g` on
`H⁰` is the one induced by `f` on the cohomology of the two-term complexes. -/
theorem subOneComplexHomologyZeroIso_hom_naturality :
    HomologicalComplex.homologyMap (Module.End.subOneComplexMap
          (ComplexShape.up_mk (0 : ℤ) 1 rfl) (f.hom.app (op X)).hom (comp_sectionsEnd_eq hf X)) 0 ≫
        (subOneComplexHomologyZeroIso hV' X).hom =
      (subOneComplexHomologyZeroIso hV X).hom ≫ ModuleCat.ofHom (cohomologyMapLinear g 0 X) := by
  have h₀ := Module.End.subOneComplexHomologyIso₀_hom_naturality
    (ComplexShape.up_mk (0 : ℤ) 1 rfl) _ (comp_sectionsEnd_eq hf X)
  have key : ModuleCat.ofHom ((f.hom.app (op X)).hom.restrict
        (Module.End.ker_sub_one_le_comap_of_comp_eq_comp (comp_sectionsEnd_eq hf X))) ≫
      (cohomologyZeroLinearEquivKer (S := .mk i' (ψ' - 𝟙 F') hi') hV' X).symm.toModuleIso.hom =
    (cohomologyZeroLinearEquivKer (S := .mk i (ψ - 𝟙 F) hi) hV X).symm.toModuleIso.hom ≫
      ModuleCat.ofHom (cohomologyMapLinear g 0 X) := by
    ext x
    refine (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext ?_)
    refine .trans ?_ (coe_cohomologyZeroLinearEquivKer_cohomologyMapLinear hV hV'
      (subIdShortComplexHom hf hg) X _).symm
    -- the restriction of `f` to the kernels is `f` on the underlying sections, by definition
    exact congrArg _ (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ x).symm)
  exact trans_hom_naturality _ _ _ _ h₀ key

include hg in
/-- **Naturality in degree one.** With `f` and `g` as in
`subOneComplexHomologyZeroIso_hom_naturality`, the map induced by `g` on `H¹` is the one induced by
`f` on the cohomology of the two-term complexes, under `subOneComplexHomologyOneIso`. -/
theorem subOneComplexHomologyOneIso_hom_naturality
    (h : Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} 1 X))
    (h' : Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F').H'.{v} 1 X)) :
    HomologicalComplex.homologyMap (Module.End.subOneComplexMap
          (ComplexShape.up_mk (0 : ℤ) 1 rfl) (f.hom.app (op X)).hom (comp_sectionsEnd_eq hf X)) 1 ≫
        (subOneComplexHomologyOneIso hS' X h').hom =
      (subOneComplexHomologyOneIso hS X h).hom ≫ ModuleCat.ofHom (cohomologyMapLinear g 1 X) := by
  have h₁ := Module.End.subOneComplexHomologyIso₁_inv_naturality
    (ComplexShape.up_mk (0 : ℤ) 1 rfl) _ (comp_sectionsEnd_eq hf X)
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv] at h₁
  have key : ModuleCat.ofHom ((LinearMap.range (sectionsEnd ψ X - 1)).mapQ _
        (f.hom.app (op X)).hom
        (Module.End.range_sub_one_le_comap_of_comp_eq_comp (comp_sectionsEnd_eq hf X))) ≫
      (hS'.quotRangeLinearEquivCohomologyOne X h').toModuleIso.hom =
    (hS.quotRangeLinearEquivCohomologyOne X h).toModuleIso.hom ≫
      ModuleCat.ofHom (cohomologyMapLinear g 1 X) :=
    ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun s ↦
      (hS'.quotRangeLinearEquivCohomologyOne_mk X h' _).trans
        ((LinearMap.congr_fun (hS.sectionClass_comp hS' (subIdShortComplexHom hf hg) X) s).trans
          (congrArg _ (hS.quotRangeLinearEquivCohomologyOne_mk X h s).symm))))
  exact trans_hom_naturality _ _ _ _ h₁ key

include hg in
/-- **Naturality.** With `f` and `g` as in `subOneComplexHomologyZeroIso_hom_naturality`, the map
induced by `g` on cohomology is the one induced by `f` on the cohomology of the two-term complexes,
under `subOneComplexHomologyIso`. -/
theorem subOneComplexHomologyIso_hom_naturality : ∀ (n : ℕ)
    (h : ∀ j < n, Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).H'.{v} (j + 1) X))
    (h' : ∀ j < n, Subsingleton
      (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F').H'.{v} (j + 1) X)),
    HomologicalComplex.homologyMap (Module.End.subOneComplexMap
          (ComplexShape.up_mk (0 : ℤ) 1 rfl) (f.hom.app (op X)).hom (comp_sectionsEnd_eq hf X)) n ≫
        (subOneComplexHomologyIso hS' X n h').hom =
      (subOneComplexHomologyIso hS X n h).hom ≫ ModuleCat.ofHom (cohomologyMapLinear g n X)
  | 0, _, _ => subOneComplexHomologyZeroIso_hom_naturality _ _ X f g hf hg
  | 1, h, h' => subOneComplexHomologyOneIso_hom_naturality hS hS' X f g hf hg (h 0 zero_lt_one)
    (h' 0 zero_lt_one)
  | n + 2, _, _ =>
    (Module.End.isZero_subOneComplex_homology _ _ _ (by lia) (by lia)).eq_of_src _ _

end Naturality

end CategoryTheory.Sheaf
