/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Multiplication by a global section of a twisting sheaf

Let `A` be an `ℕ`-graded commutative ring. A global section `s` of the twisting sheaf `𝒪(j)` on
`Proj A` defines a morphism of sheaves of modules `𝒪(m) ⟶ 𝒪(m + j)` for every `m : ℤ`, multiplying
a section over an open `U` by the restriction of `s` to `U`
(`AlgebraicGeometry.Proj.twistingSheaf.mulSection`). It is additive in `s`, and multiplying `s` by
a global function `a` composes it with multiplication by `a`. Taking `s = r / 1` for a homogeneous
element `r` of degree `j` gives multiplication maps on the cohomology of the twisting sheaves.
When the standard opens of degree-one elements cover `Proj A`, multiplication by `s` is tensoring
with `s` followed by the isomorphism `𝒪(m) ⊗ 𝒪(j) ≅ 𝒪(m + j)`.

## Main definitions

* `AlgebraicGeometry.Proj.twistingSheaf.mulSection`: multiplication by a global section `s` of
  `𝒪(j)`, as a morphism `𝒪(m) ⟶ 𝒪(m + j)`.

## Main results

* `AlgebraicGeometry.Proj.twistingSheaf.mulSection_one`: multiplication by the unit section.
* `AlgebraicGeometry.Proj.twistingSheaf.mulSection_comp`: composition multiplies the sections.
* `AlgebraicGeometry.Proj.twistingSheaf.mulSection_add`: `mulSection` is additive in the section.
* `AlgebraicGeometry.Proj.twistingSheaf.mulSection_smul`: multiplication by `a • s` is
  multiplication by `s` followed by multiplication by the global function `a`.
* `AlgebraicGeometry.Proj.twistingSheaf.tensorWithSection_comp_tensorObjIso_hom`: `mulSection` in
  terms of the tensor product.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Proj.twistingSheaf

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- Multiplication by a global section `s` of `𝒪(j)`, as a morphism `𝒪(m) ⟶ 𝒪(m + j)` of sheaves
of modules on `Proj A`: over every open it multiplies a section by the restriction of `s`. -/
def mulSection (m : ℤ) {j : ℤ} (s : Γ(twistingSheaf 𝒜 j, ⊤)) :
    twistingSheaf 𝒜 m ⟶ twistingSheaf 𝒜 (m + j) where
  val.app U := ModuleCat.ofHom (X := (twistingSheaf 𝒜 m).val.obj U)
    (Y := (twistingSheaf 𝒜 (m + j)).val.obj U)
    ((mul 𝒜 U.unop m j).flip ((twistingSheaf 𝒜 j).presheaf.map U.unop.leTop.op s))
  val.naturality _ := rfl

/-- Over an open `U`, `mulSection m s` multiplies a section by the restriction of `s` to `U`. -/
@[simp]
theorem mulSection_app (m : ℤ) {j : ℤ} (s : Γ(twistingSheaf 𝒜 j, ⊤)) (U : (Proj 𝒜).Opens)
    (t : Γ(twistingSheaf 𝒜 m, U)) :
    (mulSection m s).app U t =
      mul 𝒜 U m j t ((twistingSheaf 𝒜 j).presheaf.map U.leTop.op s) :=
  (rfl)

/-- Tensoring with a global section `s` of `𝒪(j)`, followed by the multiplication isomorphism
`𝒪(m) ⊗ 𝒪(j) ≅ 𝒪(m + j)`, is multiplication by `s`. -/
@[reassoc (attr := simp)]
theorem tensorWithSection_comp_tensorObjIso_hom {ι : Type*} (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : ⨆ i, basicOpen 𝒜 (f i) = ⊤) (m : ℤ) {j : ℤ} (s : Γ(twistingSheaf 𝒜 j, ⊤)) :
    Scheme.Modules.tensorWithSection (twistingSheaf 𝒜 m) s ≫ (tensorObjIso f hf hcover m j).hom =
      mulSection m s := by
  ext U t
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.tensorWithSection_app_apply, tensorObjIso_hom_app_tmulRight, mulSection_app]

/-- Multiplication by a sum of global sections is the sum of the multiplications. -/
theorem mulSection_add (m : ℤ) {j : ℤ} (s s' : Γ(twistingSheaf 𝒜 j, ⊤)) :
    mulSection m (s + s') = mulSection m s + mulSection m s' := by
  ext U t x
  -- both sides are evaluated pointwise in the localizations
  change t.val x * (s.val ⟨x.val, trivial⟩ + s'.val ⟨x.val, trivial⟩) =
    t.val x * s.val ⟨x.val, trivial⟩ + t.val x * s'.val ⟨x.val, trivial⟩
  ring

/-- Multiplication by `a • s`, for a global function `a`, is multiplication by `s` followed by
multiplication by `a`. -/
theorem mulSection_smul (m : ℤ) {j : ℤ} (a : Γ(Proj 𝒜, ⊤)) (s : Γ(twistingSheaf 𝒜 j, ⊤)) :
    mulSection m (a • s) = mulSection m s ≫ (twistingSheaf 𝒜 (m + j)).globalSectionsSmul a := by
  ext U t x
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply, mulSection_app,
    mulSection_app, twistingSheaf.smul_apply, mul_apply, mul_apply, res_apply, res_apply]
  -- restrictions of global functions and of global sections keep their values
  change t.val x * ((a.val ⟨x.val, trivial⟩).val * s.val ⟨x.val, trivial⟩) =
    (a.val ⟨x.val, trivial⟩).val * (t.val x * s.val ⟨x.val, trivial⟩)
  ring

/-- Transport between equal twists preserves the value of a section in every localization. -/
@[simp]
theorem eqToHom_app_val {m n : ℤ} (h : m = n) (U : (Proj 𝒜).Opens)
    (s : Γ(twistingSheaf 𝒜 m, U)) (x : U) :
    ((eqToHom (congrArg (twistingSheaf 𝒜) h)).app U s).val x = s.val x := by
  subst n
  rfl

/-- Multiplication by the degree-zero unit section is the identity, after identifying twists. -/
@[simp]
theorem mulSection_one (m : ℤ) :
    mulSection m (Proj.sectionsLinearEquivTwistingSheafZero 𝒜 ⊤ 1) =
      eqToHom (congrArg (twistingSheaf 𝒜) (add_zero m).symm) := by
  ext U t x
  rw [eqToHom_app_val (𝒜 := 𝒜) (add_zero m).symm]
  simp only [mulSection_app, mul_apply, res_apply,
    Proj.sectionsLinearEquivTwistingSheafZero_apply_apply]
  -- The unit section takes the value one in each homogeneous localization.
  change t.val x * (1 : HomogeneousLocalization 𝒜 _).val = t.val x
  rw [HomogeneousLocalization.val_one, mul_one]

/-- Successive multiplication by two sections equals multiplication by their product, with
transport along associativity of the twist degrees. -/
theorem mulSection_comp (m : ℤ) {j k : ℤ}
    (s : Γ(twistingSheaf 𝒜 j, ⊤)) (t : Γ(twistingSheaf 𝒜 k, ⊤)) :
    mulSection m s ≫ mulSection (m + j) t =
      mulSection m (mul 𝒜 ⊤ j k s t) ≫
        eqToHom (congrArg (twistingSheaf 𝒜) (add_assoc m j k).symm) := by
  ext U v x
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [eqToHom_app_val (𝒜 := 𝒜) (add_assoc m j k).symm]
  -- Restrictions retain values, and section multiplication is pointwise.
  change (v.val x * s.val ⟨x.val, trivial⟩) * t.val ⟨x.val, trivial⟩ =
    v.val x * (s.val ⟨x.val, trivial⟩ * t.val ⟨x.val, trivial⟩)
  exact mul_assoc _ _ _

end AlgebraicGeometry.Proj.twistingSheaf
