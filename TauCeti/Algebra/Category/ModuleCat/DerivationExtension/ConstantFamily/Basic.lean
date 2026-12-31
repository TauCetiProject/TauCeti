/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.BaseChangeTwist.Basic
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Twist
public import TauCeti.Algebra.Category.ModuleCat.FirstOrderFamily.Constant
public import TauCeti.Algebra.Category.ModuleCat.FirstOrderFamily.Restriction
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.Twist

/-!
# The self-extension underlying the first-order transport of a constant family

Let `D` be a derivation of a `k`-algebra `Λ`, let `s : S ⟶ R` be a morphism of commutative
`k`-algebras, and let `e : R` have square zero. A module `N` over `S ⊗[k] Λ` gives the constant
family `R ⊗[S] N` over `R`. Restrict it along the automorphism `1 + e D` of `R ⊗[k] Λ`, and then
along `s ⊗ id` to a module over `S ⊗[k] Λ` again. In the result, `x` acts by

`x • (r ⊗ n) = r ⊗ (x • n) + (e r) ⊗ (D x • n)`.

Let `E_D(N)` be the self-extension of `N` along the extension of `D` to `S ⊗[k] Λ`, the pairs
`(u, v)` with `x • (u, v) = (x • u + D x • v, x • v)`. This file studies the natural map

`E_D(N) ⟶ R ⊗[S] N`, `(u, v) ↦ e ⊗ u + 1 ⊗ v`,

which is linear for the restricted action. If `s` is a section of a first-order thickening `R ⟶ S`
with parameter `e`, and every element of `R` killed by `e` is a multiple of `e`, then it is an
isomorphism. This applies to the dual numbers `R = S[ε]` with `e = ε`, by
`CommAlgCat.isFirstOrderThickening_dualNumberFst`, `CommAlgCat.dualNumberInl_comp_dualNumberFst` and
`CommAlgCat.dualNumberEps_mul_eq_zero_iff`. So the first-order transport of a constant family along
`D` has underlying module `E_D(N)`. Multiplication by `e` becomes `(u, v) ↦ (v, 0)`, the reduction
modulo `e` becomes `(u, v) ↦ v`, and replacing `D` by `D + ad z` becomes `(u, v) ↦ (u + z • v, v)`.

The restriction of the isomorphism to the modules with a fixed central character is in
`TauCeti.Algebra.Category.ModuleCat.DerivationExtension.ConstantFamily.Transport`.

Both functors of `N` are equivariant when a monoid `H` acts on `S ⊗[k] Λ` and on `R ⊗[k] Λ`,
compatibly and fixing the coefficients, and `b` is an inner correction of the extension of `D`
(`TauCeti.derivationLieAlgebra.IsInnerCorrection`). The natural map is equivariant for these
structures; this does not need `s` to be a section.

Over the base ring itself, `TauCeti.DerivationExtension.firstOrderEquiv` is the comparison for a
single `Λ`-module and the dual numbers of `k`. For a continuous derivation, the consequence for the
classes in `Ext¹` over `Λ` is
`CommAlgCat.IsFirstOrderThickening.extClass_firstOrderRestriction_of_iso_moduleCatBaseChange`, which
is proved there without the isomorphism.

## Main definitions

* `CommAlgCat.constantFamilyRestriction he D s`: the functor sending `N` to the restricted constant
  family.
* `CommAlgCat.extensionToConstantFamilyRestriction he D s`: the natural map from `E_D(N)`.
* `CommAlgCat.extensionIsoConstantFamilyRestriction`: the natural isomorphism.
* `CommAlgCat.constantFamilyRestrictionLeftLinear`: the equivariant structure on
  `constantFamilyRestriction he D s` given by an inner correction.

## Main results

* `CommAlgCat.smul_extensionToConstantFamily`,
  `CommAlgCat.constantReductionIso_hom_app_hom_extensionToConstantFamily` and
  `CommAlgCat.extensionToConstantFamily_innerEquiv`: multiplication by `e`, the reduction modulo `e`
  and inner changes of `D`.
* `CommAlgCat.extensionToConstantFamily_mk_add_smul`: for `b` in `S ⊗[k] Λ`, the map
  `(u, v) ↦ (u + b • v, v)` corresponds to multiplication by `1 + e (s ⊗ id) b`.
* `CommAlgCat.whiskerRight_functorInnerIso_hom_comp_extensionToConstantFamilyRestriction`: inner
  changes of `D`, as an identity of natural transformations.
* `CommAlgCat.isLeftLinear_extensionToConstantFamilyRestriction`: the natural map is equivariant.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the
  derivations of the completed enveloping algebra at the critical level.
* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §1.3, for the twisting action.
-/

public section

universe w v u

open CategoryTheory TauCeti MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear
open TauCeti.derivationLieAlgebra (IsInnerCorrection)
open scoped TensorProduct ModuleCat.Algebra

namespace CommAlgCat

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] {R S : CommAlgCat.{u} k}

section Restriction

variable {e : R} (he : e * e = 0) (D : derivationLieAlgebra k Λ) (s : S ⟶ R)

/-- The ring homomorphism `x ↦ (1 + e D) ((s ⊗ id) x)` from `S ⊗[k] Λ` to `R ⊗[k] Λ`. -/
noncomputable def constantFamilyRestrictionHom : S ⊗[k] Λ →+* R ⊗[k] Λ :=
  (derivationLieAlgebra.firstOrderAlgEquiv e he
    (derivationLieAlgebra.baseChange R D)).toRingHom.comp
      (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ)).toRingHom

theorem constantFamilyRestrictionHom_apply (x : S ⊗[k] Λ) :
    constantFamilyRestrictionHom he D s x =
      derivationLieAlgebra.firstOrderAlgEquiv e he (derivationLieAlgebra.baseChange R D)
        (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ) x) :=
  (rfl)

/-- The image of `x` under `(1 + e D) ∘ (s ⊗ id)` acts on the constant family by
`r ⊗ n ↦ r ⊗ (x • n) + (e r) ⊗ (D x • n)`. -/
@[simp]
theorem constantFamilyRestrictionHom_smul_tmul {N : ModuleCat.{u} (S ⊗[k] Λ)} (x : S ⊗[k] Λ)
    (r : R) (n : N) :
    constantFamilyRestrictionHom he D s x • moduleCatBaseChangeTmul Λ s r n =
      moduleCatBaseChangeTmul Λ s r (x • n) + moduleCatBaseChangeTmul Λ s (e * r)
        ((derivationLieAlgebra.baseChange S D : Module.End S (S ⊗[k] Λ)) x • n) := by
  simp only [constantFamilyRestrictionHom_apply, derivationLieAlgebra.firstOrderAlgEquiv_apply,
    ← derivationLieAlgebra.map_baseChange_apply, add_smul, Algebra.smul_def, mul_smul,
    tensorProductMap_smul_moduleCatBaseChangeTmul, algebraMap_smul_moduleCatBaseChangeTmul]

/-- The map `(u, v) ↦ e ⊗ u + 1 ⊗ v` from the self-extension `E_D(N)` to the constant family
`R ⊗[S] N`, semilinear along `(1 + e D) ∘ (s ⊗ id)`. -/
noncomputable def extensionToConstantFamily (N : ModuleCat.{u} (S ⊗[k] Λ)) :
    DerivationExtension (derivationLieAlgebra.baseChange S D) N
      →ₛₗ[constantFamilyRestrictionHom he D s] (moduleCatBaseChange Λ s).obj N where
  toFun x := moduleCatBaseChangeTmul Λ s e x.fst + moduleCatBaseChangeTmul Λ s 1 x.snd
  map_add' x y := by
    simp only [DerivationExtension.fst_add, DerivationExtension.snd_add,
      moduleCatBaseChangeTmul_add_right]
    abel
  map_smul' x y := by
    simp only [DerivationExtension.fst_smul, DerivationExtension.snd_smul, smul_add,
      moduleCatBaseChangeTmul_add_right, constantFamilyRestrictionHom_smul_tmul, he, mul_one,
      moduleCatBaseChangeTmul_zero_left, add_zero]
    abel

/-- The map from `E_D(N)` to the constant family is `(u, v) ↦ e ⊗ u + 1 ⊗ v`.

Not a simp lemma: the value on `DerivationExtension.inlHom` and the compatibilities below are
stated for `extensionToConstantFamily` itself. -/
theorem extensionToConstantFamily_apply {N : ModuleCat.{u} (S ⊗[k] Λ)}
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N) :
    extensionToConstantFamily he D s N x =
      moduleCatBaseChangeTmul Λ s e x.fst + moduleCatBaseChangeTmul Λ s 1 x.snd :=
  (rfl)

/-- The pair `(b • n, a • n)` in `E_D(N)` goes to `(s a + e s b) ⊗ n`. -/
theorem extensionToConstantFamily_mk_smul {N : ModuleCat.{u} (S ⊗[k] Λ)} (a b : S) (n : N) :
    extensionToConstantFamily he D s N ⟨b • n, a • n⟩ =
      moduleCatBaseChangeTmul Λ s (s.hom a + e * s.hom b) n := by
  simp only [extensionToConstantFamily_apply, ← moduleCatBaseChangeTmul_smul,
    moduleCatBaseChangeTmul_add_left, mul_one, mul_comm e]
  exact add_comm _ _

/-- The map `(u, v) ↦ e ⊗ u + 1 ⊗ v` is natural in `N`. -/
@[simp]
theorem map_extensionToConstantFamily {N N' : ModuleCat.{u} (S ⊗[k] Λ)} (φ : N ⟶ N')
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N) :
    ((moduleCatBaseChange Λ s).map φ).hom (extensionToConstantFamily he D s N x) =
      extensionToConstantFamily he D s N' (DerivationExtension.map φ.hom x) := by
  simp [extensionToConstantFamily_apply]

/-- On the submodule `N` of `E_D(N)`, the map to the constant family is `u ↦ e ⊗ u`. -/
@[simp]
theorem extensionToConstantFamily_inlHom {N : ModuleCat.{u} (S ⊗[k] Λ)} (n : N) :
    extensionToConstantFamily he D s N (DerivationExtension.inlHom _ N n) =
      moduleCatBaseChangeTmul Λ s e n := by
  simp [extensionToConstantFamily_apply]

/-- Multiplication by `e` on the constant family corresponds to `(u, v) ↦ (v, 0)`. -/
@[simp]
theorem smul_extensionToConstantFamily {N : ModuleCat.{u} (S ⊗[k] Λ)}
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N) :
    e • extensionToConstantFamily he D s N x =
      extensionToConstantFamily he D s N (DerivationExtension.inlHom _ N x.snd) := by
  rw [extensionToConstantFamily_inlHom, ← algebraMap_smul (R ⊗[k] Λ) e]
  simp only [extensionToConstantFamily_apply, smul_add, algebraMap_smul_moduleCatBaseChangeTmul, he,
    mul_one, moduleCatBaseChangeTmul_zero_left, zero_add]

/-- If `s` is a section of `f` and `f e = 0`, the reduction of the constant family along `f`
corresponds to the quotient map `(u, v) ↦ v` of `E_D(N)`.

Not a simp lemma, for the same reason as `constantReductionIso_hom_app_hom_tmul`. -/
theorem constantReductionIso_hom_app_hom_extensionToConstantFamily {f : R ⟶ S} (hs : s ≫ f = 𝟙 S)
    (hfe : f.hom e = 0) {N : ModuleCat.{u} (S ⊗[k] Λ)}
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N) :
    ((constantReductionIso Λ hs).hom.app N).hom
      (moduleCatBaseChangeTmul Λ f 1 (extensionToConstantFamily he D s N x)) = x.snd := by
  have hred (r : R) (n : N) := constantReductionIso_hom_app_hom_tmul Λ hs N 1 r n
  rw [extensionToConstantFamily_apply, moduleCatBaseChangeTmul_add_right]
  rw [map_add, hred, hred, hfe]
  simp

/-- For two derivations `D` and `D'` and an element `b` of `S ⊗[k] Λ`, the maps from `E_D(N)` and
`E_D'(N)` to the constant family carry `(u, v)` and `(u + b • v, v)` to elements which differ by
multiplication by `1 + e (s ⊗ id) b`. -/
theorem extensionToConstantFamily_mk_add_smul (D' : derivationLieAlgebra k Λ) (b : S ⊗[k] Λ)
    {N : ModuleCat.{u} (S ⊗[k] Λ)}
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N) :
    extensionToConstantFamily he D' s N ⟨x.fst + b • x.snd, x.snd⟩ =
      (1 + e • Algebra.TensorProduct.map s.hom (AlgHom.id k Λ) b) •
        extensionToConstantFamily he D s N x := by
  simp only [extensionToConstantFamily_apply, moduleCatBaseChangeTmul_add_right, add_smul, one_smul,
    smul_add, Algebra.smul_def, mul_smul, tensorProductMap_smul_moduleCatBaseChangeTmul,
    algebraMap_smul_moduleCatBaseChangeTmul, he, mul_one, moduleCatBaseChangeTmul_zero_left]
  abel

/-- For an element `z` of `Λ`, the elements `(u, v)` of `E_D(N)` and `(u + z • v, v)` of `E_D'(N)`
go to elements of the constant family which differ by multiplication by `1 + e ⊗ z`. -/
theorem extensionToConstantFamily_mk_add_one_tmul_smul (D' : derivationLieAlgebra k Λ) (z : Λ)
    {N : ModuleCat.{u} (S ⊗[k] Λ)}
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N) :
    extensionToConstantFamily he D' s N ⟨x.fst + ((1 : S) ⊗ₜ[k] z) • x.snd, x.snd⟩ =
      (1 + e ⊗ₜ[k] z) • extensionToConstantFamily he D s N x := by
  simp [extensionToConstantFamily_mk_add_smul he D s D', TensorProduct.smul_tmul']

/-- For a scalar `a` of `S`, the elements `(u, v)` of `E_D(N)` and `(u + a • v, v)` of `E_D'(N)` go
to elements of the constant family which differ by multiplication by the scalar `1 + e s(a)` of
`R`. -/
theorem extensionToConstantFamily_mk_add_coeff_smul (D' : derivationLieAlgebra k Λ) (a : S)
    {N : ModuleCat.{u} (S ⊗[k] Λ)}
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N) :
    extensionToConstantFamily he D' s N ⟨x.fst + a • x.snd, x.snd⟩ =
      (1 + e * s.hom a) • extensionToConstantFamily he D s N x := by
  rw [← algebraMap_smul (S ⊗[k] Λ) a, extensionToConstantFamily_mk_add_smul he D s D',
    ← algebraMap_smul (R ⊗[k] Λ) (1 + e * s.hom a)]
  simp [Algebra.TensorProduct.algebraMap_apply, TensorProduct.smul_tmul', TensorProduct.add_tmul,
    Algebra.TensorProduct.one_def]

/-- Replacing `D` by `D + ad z` changes the map to the constant family by the inner comparison
`(u, v) ↦ (u + z • v, v)` on the self-extensions and by multiplication by `1 + e ⊗ z` on the
constant family. -/
theorem extensionToConstantFamily_innerEquiv {D' : derivationLieAlgebra k Λ} {z : Λ}
    (hD : D' = D + innerDerivation k z) {N : ModuleCat.{u} (S ⊗[k] Λ)}
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N) :
    extensionToConstantFamily he D' s N (DerivationExtension.innerEquiv N
        (derivationLieAlgebra.baseChange_eq_add_innerDerivation S hD) x) =
      (1 + e ⊗ₜ[k] z) • extensionToConstantFamily he D s N x := by
  rw [← extensionToConstantFamily_mk_add_one_tmul_smul he D s D' z x]
  congr 1
  ext <;> simp

/-- The functor which sends a module `N` over `S ⊗[k] Λ` to the constant family `R ⊗[S] N`,
restricted along the automorphism `1 + e D` of `R ⊗[k] Λ` and then along `s ⊗ id` to a module over
`S ⊗[k] Λ`. -/
-- The body is exposed because the comparison with `derivationLieAlgebra.firstOrderTransport` on
-- strict character fibers is only type-correct once the functor unfolds.
@[expose] noncomputable def constantFamilyRestriction :
    ModuleCat.{u} (S ⊗[k] Λ) ⥤ ModuleCat.{u} (S ⊗[k] Λ) :=
  moduleCatBaseChange Λ s ⋙ firstOrderRestriction he D ⋙
    ModuleCat.restrictScalars (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ)).toRingHom

/-- The restricted constant family is base change along `s`, then restriction along `1 + e D`, then
restriction of scalars along `s ⊗ id`. -/
theorem constantFamilyRestriction_def :
    constantFamilyRestriction (Λ := Λ) he D s =
      moduleCatBaseChange Λ s ⋙ firstOrderRestriction he D ⋙
        ModuleCat.restrictScalars (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ)).toRingHom :=
  rfl

/-- The identity map from the constant family to its restriction, as an additive equivalence. -/
noncomputable def toConstantFamilyRestriction {N : ModuleCat.{u} (S ⊗[k] Λ)} :
    (moduleCatBaseChange Λ s).obj N ≃+ (constantFamilyRestriction he D s).obj N :=
  AddEquiv.refl _

section Elements

variable {he D s}

/-- An element `x` acts on the restricted constant family as its image under `(1 + e D) ∘ (s ⊗ id)`
acts on the constant family. -/
theorem toConstantFamilyRestriction_smul {N : ModuleCat.{u} (S ⊗[k] Λ)} (x : S ⊗[k] Λ)
    (m : (moduleCatBaseChange Λ s).obj N) :
    toConstantFamilyRestriction he D s (constantFamilyRestrictionHom he D s x • m) =
      x • toConstantFamilyRestriction he D s m :=
  -- `toConstantFamilyRestriction` is the identity on elements, and both sides are the action of the
  -- same element of `R ⊗[k] Λ`, by `ModuleCat.restrictScalars.smul_def`.
  (rfl)

/-- The action on the restricted constant family is
`x • (r ⊗ n) = r ⊗ (x • n) + (e r) ⊗ (D x • n)`. -/
@[simp]
theorem smul_toConstantFamilyRestriction_tmul {N : ModuleCat.{u} (S ⊗[k] Λ)} (x : S ⊗[k] Λ)
    (r : R) (n : N) :
    x • toConstantFamilyRestriction he D s (moduleCatBaseChangeTmul Λ s r n) =
      toConstantFamilyRestriction he D s (moduleCatBaseChangeTmul Λ s r (x • n) +
        moduleCatBaseChangeTmul Λ s (e * r)
          ((derivationLieAlgebra.baseChange S D : Module.End S (S ⊗[k] Λ)) x • n)) := by
  rw [← toConstantFamilyRestriction_smul, constantFamilyRestrictionHom_smul_tmul]

/-- Restriction does not change the underlying maps of constant families. -/
@[simp]
theorem constantFamilyRestriction_map_hom_toConstantFamilyRestriction
    {N N' : ModuleCat.{u} (S ⊗[k] Λ)} (φ : N ⟶ N') (m : (moduleCatBaseChange Λ s).obj N) :
    ((constantFamilyRestriction he D s).map φ).hom (toConstantFamilyRestriction he D s m) =
      toConstantFamilyRestriction he D s (((moduleCatBaseChange Λ s).map φ).hom m) :=
  -- Restriction of scalars keeps maps, by `ModuleCat.restrictScalars.map_apply`.
  (rfl)

/-- A map from the restriction of the constant family along `1 + e D` to its restriction along
`1 + e D'` has the same values after restriction of scalars along `s ⊗ id`. -/
theorem restrictScalars_map_hom_toConstantFamilyRestriction {D' : derivationLieAlgebra k Λ}
    {N : ModuleCat.{u} (S ⊗[k] Λ)}
    (φ : (firstOrderRestriction he D).obj ((moduleCatBaseChange Λ s).obj N) ⟶
      (firstOrderRestriction he D').obj ((moduleCatBaseChange Λ s).obj N))
    {m m' : (moduleCatBaseChange Λ s).obj N} (hm : φ.hom m = m') :
    ((ModuleCat.restrictScalars (Algebra.TensorProduct.map s.hom
        (AlgHom.id k Λ)).toRingHom).map φ).hom (toConstantFamilyRestriction he D s m) =
      toConstantFamilyRestriction he D' s m' :=
  -- Restriction of scalars does not change elements and maps, by definition.
  hm

end Elements

/-- The natural map `(u, v) ↦ e ⊗ u + 1 ⊗ v` from the self-extension `E_D(N)` to the constant family
`R ⊗[S] N` restricted along `1 + e D`. -/
noncomputable def extensionToConstantFamilyRestriction :
    DerivationExtension.functor (derivationLieAlgebra.baseChange S D) ⋙ ShortComplex.π₂ ⟶
      constantFamilyRestriction (Λ := Λ) he D s where
  app N := ModuleCat.ofHom (Y := (constantFamilyRestriction he D s).obj N)
    { toFun x := toConstantFamilyRestriction he D s (extensionToConstantFamily he D s N x)
      map_add' x y := by rw [map_add, map_add]
      map_smul' x y := by
        rw [map_smulₛₗ, toConstantFamilyRestriction_smul]
        -- The two sides differ by `RingHom.id_apply`.
        rfl }
  naturality N N' φ := by
    ext x
    -- By definition, the two composites are evaluated one map after the other, and the middle map
    -- of `DerivationExtension.functor _` at `φ` is `DerivationExtension.map φ.hom`. `rw` cannot do
    -- this, since the types of the maps are only definitionally those of the components above.
    exact ((constantFamilyRestriction_map_hom_toConstantFamilyRestriction φ _).trans
      (congrArg _ (map_extensionToConstantFamily he D s φ x))).symm

/-- The natural map from `E_D(N)` is `extensionToConstantFamily` on elements. -/
-- `simp↓`, since `simp` otherwise first rewrites the types of the maps by `Functor.comp_obj`.
@[simp↓]
theorem extensionToConstantFamilyRestriction_app_hom_apply (N : ModuleCat.{u} (S ⊗[k] Λ))
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N) :
    ((extensionToConstantFamilyRestriction he D s).app N).hom x =
      toConstantFamilyRestriction he D s (extensionToConstantFamily he D s N x) :=
  (rfl)

/-- **Inner changes of the derivation.** If `D' = D + ad z`, the natural maps from `E_D(N)` and
`E_D'(N)` to the constant families restricted along `1 + e D` and `1 + e D'` identify the inner
comparison `(u, v) ↦ (u + z • v, v)` with multiplication by `1 + e ⊗ z`. -/
theorem whiskerRight_functorInnerIso_hom_comp_extensionToConstantFamilyRestriction
    {D' : derivationLieAlgebra k Λ} {z : Λ} (hz : D' = D + innerDerivation k z) :
    Functor.whiskerRight (DerivationExtension.functorInnerIso
        (derivationLieAlgebra.baseChange_eq_add_innerDerivation S hz)).hom ShortComplex.π₂ ≫
        extensionToConstantFamilyRestriction (Λ := Λ) he D' s =
      extensionToConstantFamilyRestriction he D s ≫
        Functor.whiskerLeft (moduleCatBaseChange Λ s)
          (Functor.whiskerRight (derivationLieAlgebra.firstOrderRestrictionInnerIso he
            ((1 : R) ⊗ₜ[k] z) (derivationLieAlgebra.baseChange_eq_add_innerDerivation R hz)).hom
            (ModuleCat.restrictScalars
              (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ)).toRingHom)) := by
  ext N x
  have h₁ := derivationLieAlgebra.firstOrderRestrictionInnerIso_hom_app_apply he
    ((1 : R) ⊗ₜ[k] z) (derivationLieAlgebra.baseChange_eq_add_innerDerivation R hz)
    ((moduleCatBaseChange Λ s).obj N) (extensionToConstantFamily he D s N x)
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h₁
  rw [NatTrans.comp_app, Functor.whiskerRight_app, ShortComplex.π₂_map,
    DerivationExtension.functorInnerIso_hom_app_τ₂]
  -- Restriction of scalars does not change elements and maps, so both sides are by definition
  -- values in the constant family of `N`.
  exact (extensionToConstantFamily_innerEquiv he D s hz (N := N) x).trans h₁.symm

end Restriction

section Iso

variable {f : R ⟶ S} {e : R} (h : IsFirstOrderThickening f e) {s : S ⟶ R} (hs : s ≫ f = 𝟙 S)
  (D : derivationLieAlgebra k Λ)

include h hs in
/-- For a section `s` of a first-order thickening with parameter `e`, every element of the constant
family has the form `e ⊗ u + 1 ⊗ v`. -/
theorem IsFirstOrderThickening.extensionToConstantFamily_surjective
    (N : ModuleCat.{u} (S ⊗[k] Λ)) :
    Function.Surjective (extensionToConstantFamily h.mul_self D s N) := by
  intro x
  induction x using moduleCatBaseChange_obj_inductionOn with
  | tmul r n =>
    obtain ⟨b, hb⟩ := h.exists_eq_add_mul hs r
    exact ⟨⟨b • n, f.hom r • n⟩, by rw [extensionToConstantFamily_mk_smul, ← hb]⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ x y⟩

include h hs in
/-- For a section `s` of a first-order thickening with parameter `e`, such that every element killed
by `e` is a multiple of `e`, the elements `u` and `v` are determined by `e ⊗ u + 1 ⊗ v`. The last
condition fails for `e = 0`, where `u` is lost. -/
theorem IsFirstOrderThickening.extensionToConstantFamily_injective
    (he : ∀ r : R, e * r = 0 → e ∣ r) (N : ModuleCat.{u} (S ⊗[k] Λ)) :
    Function.Injective (extensionToConstantFamily h.mul_self D s N) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have hsnd : x.snd = 0 := by
    rw [← constantReductionIso_hom_app_hom_extensionToConstantFamily h.mul_self D s hs h.map_eq_zero
      x, hx, moduleCatBaseChangeTmul_zero_right, map_zero]
  rw [extensionToConstantFamily_apply, hsnd, moduleCatBaseChangeTmul_zero_right, add_zero] at hx
  exact DerivationExtension.ext
    ((h.eq_zero_of_moduleCatBaseChangeTmul_eq_zero hs he hx).trans
      DerivationExtension.fst_zero.symm) (hsnd.trans DerivationExtension.snd_zero.symm)

/-- **The self-extension underlying a restricted constant family.** Let `s` be a section of a
first-order thickening with parameter `e`, such that every element killed by `e` is a multiple of
`e`; for example, `S ⟶ S[ε]` and `ε`. Then the constant family `R ⊗[S] N`, restricted along
`1 + e D`, is isomorphic to `E_D(N)` as a module over `S ⊗[k] Λ`, naturally in `N`, by
`(u, v) ↦ e ⊗ u + 1 ⊗ v`. -/
noncomputable def extensionIsoConstantFamilyRestriction (he : ∀ r : R, e * r = 0 → e ∣ r) :
    DerivationExtension.functor (derivationLieAlgebra.baseChange S D) ⋙ ShortComplex.π₂ ≅
      constantFamilyRestriction (Λ := Λ) h.mul_self D s :=
  haveI (N : ModuleCat.{u} (S ⊗[k] Λ)) :
      IsIso ((extensionToConstantFamilyRestriction h.mul_self D s).app N) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ((toConstantFamilyRestriction h.mul_self D s).bijective.comp
        ⟨h.extensionToConstantFamily_injective hs D he N,
          h.extensionToConstantFamily_surjective hs D N⟩)
  haveI := NatIso.isIso_of_isIso_app (extensionToConstantFamilyRestriction (Λ := Λ) h.mul_self D s)
  asIso (extensionToConstantFamilyRestriction h.mul_self D s)

@[simp]
theorem extensionIsoConstantFamilyRestriction_hom (he : ∀ r : R, e * r = 0 → e ∣ r) :
    (extensionIsoConstantFamilyRestriction h hs D he).hom =
      extensionToConstantFamilyRestriction h.mul_self D s :=
  (rfl)

/-- On elements, the isomorphism with the restricted constant family is
`(u, v) ↦ e ⊗ u + 1 ⊗ v`. -/
-- `simp↓` for the same reason as in `extensionToConstantFamilyRestriction_app_hom_apply`.
@[simp↓]
theorem extensionIsoConstantFamilyRestriction_hom_app_hom_apply (he : ∀ r : R, e * r = 0 → e ∣ r)
    (N : ModuleCat.{u} (S ⊗[k] Λ))
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N) :
    ((extensionIsoConstantFamilyRestriction h hs D he).hom.app N).hom x =
      toConstantFamilyRestriction h.mul_self D s
        (extensionToConstantFamily h.mul_self D s N x) := by
  rw [extensionIsoConstantFamilyRestriction_hom, extensionToConstantFamilyRestriction_app_hom_apply]

/-- The inverse isomorphism sends `(s a + e s b) ⊗ n` to `(b • n, a • n)`.

Not a simp lemma: `simp` expands the sum on the left-hand side by
`moduleCatBaseChangeTmul_add_left`. -/
theorem extensionIsoConstantFamilyRestriction_inv_app_hom_tmul (he : ∀ r : R, e * r = 0 → e ∣ r)
    (N : ModuleCat.{u} (S ⊗[k] Λ)) (a b : S) (n : N) :
    ((extensionIsoConstantFamilyRestriction h hs D he).inv.app N).hom
        (toConstantFamilyRestriction h.mul_self D s
          (moduleCatBaseChangeTmul Λ s (s.hom a + e * s.hom b) n)) =
      (⟨b • n, a • n⟩ : DerivationExtension (derivationLieAlgebra.baseChange S D) N) := by
  rw [← extensionToConstantFamily_mk_smul h.mul_self D s a b n,
    ← extensionIsoConstantFamilyRestriction_hom_app_hom_apply h hs D he]
  exact ConcreteCategory.congr_hom ((extensionIsoConstantFamilyRestriction h hs D he).hom_inv_id_app
    N) (⟨b • n, a • n⟩ : DerivationExtension (derivationLieAlgebra.baseChange S D) N)

end Iso

section Equivariance

variable {e : R} (he : e * e = 0) {D : derivationLieAlgebra k Λ} {s : S ⟶ R}
  {H : Type*} [Monoid H] {aS : H →* RingAut (S ⊗[k] Λ)} {aR : H →* RingAut (R ⊗[k] Λ)}
  (hS : ∀ h r, aS h (algebraMap S (S ⊗[k] Λ) r) = algebraMap S (S ⊗[k] Λ) r)
  (hR : ∀ h r, aR h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hs : ∀ h x, Algebra.TensorProduct.map s.hom (AlgHom.id k Λ) (aS h x) =
    aR h (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ) x))
  {b : H → S ⊗[k] Λ} (hb : IsInnerCorrection aS (derivationLieAlgebra.baseChange S D) b)

/-- **Restricted constant families are equivariant.** Let `H` act on `S ⊗[k] Λ` and on `R ⊗[k] Λ` by
automorphisms which fix the coefficients and are intertwined by `s ⊗ id`, and let `b` be an inner
correction of the extension of `D` to `S ⊗[k] Λ`. Then the functor sending `N` to the constant
family restricted along `1 + e D` commutes coherently with the twists by `H`. The structure is the
composite of those of its three factors, where the middle one uses the correction
`(s ⊗ id) ∘ b`. -/
@[instance_reducible]
noncomputable def constantFamilyRestrictionLeftLinear :
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    (constantFamilyRestriction (Λ := Λ) he D s).LeftLinear (Discrete H) :=
  letI := aS.restrictScalarsMonoidalLeftAction.{u}
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := moduleCatBaseChangeLeftLinear hS hR hs
  letI : (firstOrderRestriction (R := R) (Λ := Λ) he D).LeftLinear (Discrete H) :=
    derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder.{u} he hR
      (hb.map_baseChange s.hom hR hs)
  letI := (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ)).toRingHom.leftLinearRestrictScalars.{u}
    hs
  inferInstanceAs ((moduleCatBaseChange Λ s ⋙ firstOrderRestriction he D ⋙
    ModuleCat.restrictScalars (Algebra.TensorProduct.map s.hom
      (AlgHom.id k Λ)).toRingHom).LeftLinear (Discrete H))

/-- The lineators of the restricted constant families are those of the composite of base change
along `s`, restriction along `1 + e D` and restriction of scalars along `s ⊗ id`. -/
theorem constantFamilyRestrictionLeftLinear_μₗ (c : Discrete H) (N : ModuleCat.{u} (S ⊗[k] Λ)) :
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hS hR hs
    letI : (firstOrderRestriction (R := R) (Λ := Λ) he D).LeftLinear (Discrete H) :=
      derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder.{u} he hR
        (hb.map_baseChange s.hom hR hs)
    letI := (Algebra.TensorProduct.map s.hom
      (AlgHom.id k Λ)).toRingHom.leftLinearRestrictScalars.{u} hs
    letI := constantFamilyRestrictionLeftLinear he hS hR hs hb
    μₗ (constantFamilyRestriction (Λ := Λ) he D s) c N =
      μₗ (moduleCatBaseChange Λ s ⋙ firstOrderRestriction he D ⋙ ModuleCat.restrictScalars
        (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ)).toRingHom) c N :=
  (rfl)

/-- The lineator of the restricted constant families sends `r ⊗ n` to
`r ⊗ n - (e r) ⊗ (a h)⁻¹ (b h) • n`. -/
@[simp]
theorem constantFamilyRestrictionLeftLinear_μₗ_hom_twistElem (c : Discrete H)
    (N : ModuleCat.{u} (S ⊗[k] Λ)) (r : R) (n : N) :
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := constantFamilyRestrictionLeftLinear he hS hR hs hb
    (μₗ (constantFamilyRestriction (Λ := Λ) he D s) c N).hom
        (aS.twistElem c (toConstantFamilyRestriction he D s (moduleCatBaseChangeTmul Λ s r n))) =
      toConstantFamilyRestriction he D s (moduleCatBaseChangeTmul Λ s r (aS.twistElem c n) -
        moduleCatBaseChangeTmul Λ s (e * r)
          (aS.twistElem c ((aS c.as).symm (b c.as) • n))) := by
  let := aS.restrictScalarsMonoidalLeftAction.{u}
  let := aR.restrictScalarsMonoidalLeftAction.{u}
  let := moduleCatBaseChangeLeftLinear hS hR hs
  let : (firstOrderRestriction (R := R) (Λ := Λ) he D).LeftLinear (Discrete H) :=
    derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder.{u} he hR
      (hb.map_baseChange s.hom hR hs)
  have hsymm : (aR c.as).symm (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ) (b c.as)) =
      Algebra.TensorProduct.map s.hom (AlgHom.id k Λ) ((aS c.as).symm (b c.as)) := by
    rw [RingEquiv.symm_apply_eq, ← hs, RingEquiv.apply_symm_apply]
  have h₂ := derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder_μₗ_twistElem.{u} he hR
    (hb.map_baseChange s.hom hR hs) c ((moduleCatBaseChange Λ s).obj N)
      (moduleCatBaseChangeTmul Λ s r n)
  simp only [hsymm, sub_smul, one_smul, Algebra.smul_def, mul_smul,
    tensorProductMap_smul_moduleCatBaseChangeTmul, algebraMap_smul_moduleCatBaseChangeTmul] at h₂
  have h₁ (r' : R) (n' : N) := moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem hS hR hs c N r' n'
  have h₃ := (Algebra.TensorProduct.map s.hom
    (AlgHom.id k Λ)).toRingHom.leftLinearRestrictScalars_μₗ_apply.{u} hs c
      ((firstOrderRestriction he D).obj ((moduleCatBaseChange Λ s).obj N))
      (moduleCatBaseChangeTmul Λ s r n)
  -- The lineator of the composite is the composite of the three lineators, by
  -- `Functor.LaxLeftLinear.comp_μₗ`, and restriction of scalars does not change maps. `h₃`, `h₂`
  -- and `h₁` compute the three factors in this order.
  refine (congrArg (fun y ↦ (μₗ (moduleCatBaseChange Λ s) c N).hom
    ((μₗ (firstOrderRestriction (R := R) (Λ := Λ) he D) c
      ((moduleCatBaseChange Λ s).obj N)).hom y)) h₃).trans ?_
  refine (congrArg (μₗ (moduleCatBaseChange Λ s) c N).hom h₂).trans ?_
  refine (map_sub (μₗ (moduleCatBaseChange Λ s) c N).hom
    (aR.twistElem c (moduleCatBaseChangeTmul Λ s r n)) (aR.twistElem c _)).trans ?_
  exact congrArg₂ (· - ·) (h₁ _ _) (h₁ _ _)

/-- The lineator of the restricted constant families is additive in the untwisted element of the
constant family. -/
private theorem constantFamilyRestrictionLeftLinear_μₗ_hom_twistElem_add (c : Discrete H)
    (N : ModuleCat.{u} (S ⊗[k] Λ)) (m m' : (moduleCatBaseChange Λ s).obj N) :
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := constantFamilyRestrictionLeftLinear he hS hR hs hb
    (μₗ (constantFamilyRestriction (Λ := Λ) he D s) c N).hom
        (aS.twistElem c (toConstantFamilyRestriction he D s (m + m'))) =
      (μₗ (constantFamilyRestriction (Λ := Λ) he D s) c N).hom
          (aS.twistElem c (toConstantFamilyRestriction he D s m)) +
        (μₗ (constantFamilyRestriction (Λ := Λ) he D s) c N).hom
          (aS.twistElem c (toConstantFamilyRestriction he D s m')) := by
  rw [map_add, aS.twistElem_add, map_add]

/-- The inverse lineator of the restricted constant families sends `r ⊗ n` to
`r ⊗ n + (e r) ⊗ (a h)⁻¹ (b h) • n`. -/
@[simp]
theorem constantFamilyRestrictionLeftLinear_δₗ_hom_tmul (c : Discrete H)
    (N : ModuleCat.{u} (S ⊗[k] Λ)) (r : R) (n : N) :
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := constantFamilyRestrictionLeftLinear he hS hR hs hb
    (δₗ (constantFamilyRestriction (Λ := Λ) he D s) c N).hom
        (toConstantFamilyRestriction he D s (moduleCatBaseChangeTmul Λ s r (aS.twistElem c n))) =
      aS.twistElem c (toConstantFamilyRestriction he D s (moduleCatBaseChangeTmul Λ s r n +
        moduleCatBaseChangeTmul Λ s (e * r) ((aS c.as).symm (b c.as) • n))) := by
  let := aS.restrictScalarsMonoidalLeftAction.{u}
  let := constantFamilyRestrictionLeftLinear he hS hR hs hb
  have hμ : (μₗ (constantFamilyRestriction he D s) c N).hom
      (aS.twistElem c (toConstantFamilyRestriction he D s (moduleCatBaseChangeTmul Λ s r n +
        moduleCatBaseChangeTmul Λ s (e * r) ((aS c.as).symm (b c.as) • n)))) =
      toConstantFamilyRestriction he D s (moduleCatBaseChangeTmul Λ s r (aS.twistElem c n)) := by
    rw [constantFamilyRestrictionLeftLinear_μₗ_hom_twistElem_add,
      constantFamilyRestrictionLeftLinear_μₗ_hom_twistElem,
      constantFamilyRestrictionLeftLinear_μₗ_hom_twistElem]
    simp only [← map_add, ← mul_assoc, he, zero_mul, moduleCatBaseChangeTmul_zero_left, sub_zero,
      sub_add_cancel]
  rw [← hμ]
  exact ConcreteCategory.congr_hom
    (Functor.LeftLinear.μₗ_comp_δₗ (constantFamilyRestriction he D s) c N) _

/-- **The comparison of self-extensions with restricted constant families is equivariant.** The
equivariant structure on `N ↦ E_D(N)` is `TauCeti.DerivationExtension.leftLinearExtension`, for the
same inner correction `b`. -/
theorem isLeftLinear_extensionToConstantFamilyRestriction :
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := DerivationExtension.leftLinearExtension.{u} hb
    letI := constantFamilyRestrictionLeftLinear he hS hR hs hb
    NatTrans.IsLeftLinear (extensionToConstantFamilyRestriction (Λ := Λ) he D s) (Discrete H) := by
  let := aS.restrictScalarsMonoidalLeftAction.{u}
  let := DerivationExtension.leftLinearExtension.{u} hb
  let := constantFamilyRestrictionLeftLinear he hS hR hs hb
  refine ⟨fun c N ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := aS.exists_twistElem_eq
    (X := ModuleCat.of _ (DerivationExtension (derivationLieAlgebra.baseChange S D) N)) c x
  -- The value of the twisted map, and the lineator of the constant family on that value.
  have happ : (c ⊴ₗ (extensionToConstantFamilyRestriction he D s).app N).hom (aS.twistElem c x) =
      aS.twistElem c (toConstantFamilyRestriction he D s
        (moduleCatBaseChangeTmul Λ s e x.fst + moduleCatBaseChangeTmul Λ s 1 x.snd)) := by
    rw [← extensionToConstantFamily_apply he D s x,
      ← extensionToConstantFamilyRestriction_app_hom_apply]
    exact aS.actionHomRight_hom_twistElem c ((extensionToConstantFamilyRestriction he D s).app N) x
  have hμ : (μₗ (constantFamilyRestriction he D s) c N).hom
      (aS.twistElem c (toConstantFamilyRestriction he D s
        (moduleCatBaseChangeTmul Λ s e x.fst + moduleCatBaseChangeTmul Λ s 1 x.snd))) =
      toConstantFamilyRestriction he D s
        (moduleCatBaseChangeTmul Λ s e (aS.twistElem c x.fst) +
          (moduleCatBaseChangeTmul Λ s 1 (aS.twistElem c x.snd) -
            moduleCatBaseChangeTmul Λ s e
              (aS.twistElem c ((aS c.as).symm (b c.as) • x.snd)))) := by
    rw [constantFamilyRestrictionLeftLinear_μₗ_hom_twistElem_add,
      constantFamilyRestrictionLeftLinear_μₗ_hom_twistElem,
      constantFamilyRestrictionLeftLinear_μₗ_hom_twistElem, ← map_add, he, mul_one,
      moduleCatBaseChangeTmul_zero_left, sub_zero]
  rw [DerivationExtension.leftLinearExtension_μₗ]
  -- `rw` cannot evaluate the two composites: their middle objects are values of functors, but
  -- `twistIso` and `twistElem` are stated for the modules to which these values reduce.
  refine ((congrArg ((extensionToConstantFamilyRestriction he D s).app (c ⊙ₗ N)).hom
    (DerivationExtension.twistIso_hom_twistElem (hb.conj_apply c.as) N x)).trans ?_).trans
      ((congrArg (μₗ (constantFamilyRestriction he D s) c N).hom happ).trans hμ).symm
  rw [extensionToConstantFamilyRestriction_app_hom_apply, extensionToConstantFamily_apply]
  congr 1
  have key : moduleCatBaseChangeTmul Λ s e (aS.twistElem c x.fst) =
      moduleCatBaseChangeTmul Λ s e
          (aS.twistElem c (x.fst - (aS c.as).symm (b c.as) • x.snd)) +
        moduleCatBaseChangeTmul Λ s e (aS.twistElem c ((aS c.as).symm (b c.as) • x.snd)) := by
    rw [← moduleCatBaseChangeTmul_add_right, ← aS.twistElem_add, sub_add_cancel]
  rw [key]
  abel

end Equivariance

end CommAlgCat
