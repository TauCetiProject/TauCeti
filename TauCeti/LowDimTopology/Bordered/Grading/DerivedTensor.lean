/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.DerivedTensor
public import TauCeti.LowDimTopology.Bordered.Grading.IntegerLift

/-!
# The box tensor product with a type `D` structure is a derived tensor product

Let `(A, d)` be a DG algebra over a ring `R` of characteristic two, graded by `𝒜`, and `N` a type
`D` structure over `A` with finitely many generators `X` whose coefficients have degree
`ind y - ind x + 1`, as an integer lift of a grading provides
(`TauCeti.TypeDStructure.coeff_mem_of_mem_homogeneousMatrices`). For a DG right module `M`, the
box tensor product `M ⊠ N` is the cochain complex of row vectors `φ : X → M` with the box tensor
differential `∂ φ = dM φ + φ ⬝ δ` (`TauCeti.TypeDStructure.boxCochainComplex`), and the induced
module `A ⊠ N` is a DG left module over `A`
(`TauCeti.TypeDStructure.isDGLeftModule_boxDifferential`).
Lipshitz, Ozsváth and Thurston use the box tensor product as a small model of the derived tensor
product. This file proves the comparison for the derived tensor product
`TauCeti.derivedTensorLocalizerMorphism` of the DG coefficient theory: when `A ⊠ N` is semi-free,
`M ⊠ N = M ⊗_A (A ⊠ N)` computes `M ⊗^L_A (A ⊠ N)`.

* **The box tensor product as a functor.** A morphism `f` of DG right modules, applied to every
  entry of a row vector, is a cochain map `M ⊠ N → M' ⊠ N`
  (`TauCeti.TypeDStructure.boxCochainComplexMap`), and `M ↦ M ⊠ N` is a functor from DG right
  modules to cochain complexes (`TauCeti.TypeDStructure.boxCochainFunctor`).
* **The twisted module of `N`.** The coefficient matrix of `N` satisfies the twisting equation
  (`TauCeti.TypeDStructure.d_coeff_eq_sum_negOnePow_smul`), so it is a row-finite twisting cocycle
  (`TauCeti.TypeDStructure.toRowFiniteTwistingCocycle`), whose free module `K_N = X →₀ A` is
  `A ⊠ N`. Its twisted complex with coefficients in `M`, `M ⊗_A K_N`, is `M ⊠ N`: on a finite set
  every function is finitely supported, and the identification of row vectors with finitely
  supported ones is an isomorphism of cochain complexes
  (`TauCeti.TypeDStructure.boxCochainComplexIsoCoefficientCochainComplex`), natural in `M`
  (`TauCeti.TypeDStructure.boxCochainFunctorIso`).
* **Semi-freeness.** The cocycle is semi-free exactly when the relation "`y` follows `x`", that is
  `coeff x y ≠ 0`, is well-founded: no infinite path of nonzero coefficients
  (`TauCeti.TypeDStructure.wellFounded_mem_support_toRowFiniteTwistingCocycle_iff`). For finitely
  many generators this says that the coefficients have no cycle. Then `K_N` is K-flat, so
  `M ↦ M ⊠ N` sends quasi-isomorphisms to quasi-isomorphisms
  (`TauCeti.TypeDStructure.quasiIso_boxCochainFunctor_map`) and is a morphism of localizers
  (`TauCeti.TypeDStructure.boxLocalizerMorphism`).
* **The comparison.** The generators `x ↦ 1 ⊗ x` identify `K_N` with the DG left module `A ⊠ N`,
  so `K_N` is a semi-free resolution of `A ⊠ N`. Hence the functor induced by `M ↦ M ⊠ N` on the
  localizations at the quasi-isomorphisms, such as the derived categories, is isomorphic to the
  derived tensor product `- ⊗^L_A (A ⊠ N)`
  (`TauCeti.TypeDStructure.nonempty_localizedFunctor_boxLocalizerMorphism_iso_derivedTensor`).

The semi-freeness hypothesis is not implied by finiteness of the box tensor differential: the
identity type `DD` bimodule of the torus algebra has the cycle `x₀ → x₁ → x₀` of nonzero
coefficients. It holds when the coefficients strictly increase a height function on the
generators, as for the bounded models of `TauCeti.TypeDStructure.isBounded_of_lt`.

## Main definitions

* `TauCeti.TypeDStructure.boxCochainComplexMap`, `TauCeti.TypeDStructure.boxCochainFunctor`: the
  box tensor product as a functor of DG right modules.
* `TauCeti.TypeDStructure.toRowFiniteTwistingCocycle`: the coefficient matrix of `N` as a row-finite
  twisting cocycle.
* `TauCeti.TypeDStructure.boxCochainComplexIsoCoefficientCochainComplex`,
  `TauCeti.TypeDStructure.boxCochainFunctorIso`: `M ⊠ N ≅ M ⊗_A K_N`, naturally in `M`.
* `TauCeti.TypeDStructure.boxLocalizerMorphism`: for semi-free `N`, the box tensor product as a
  morphism of localizers for the quasi-isomorphisms.

## Main results

* `TauCeti.TypeDStructure.quasiIso_boxCochainFunctor_map`: for semi-free `N`, a quasi-isomorphism
  of DG right modules induces a quasi-isomorphism of box tensor products.
* `TauCeti.TypeDStructure.nonempty_localizedFunctor_boxLocalizerMorphism_iso_derivedTensor`: for
  semi-free `N`, the box tensor product computes the derived tensor product with `A ⊠ N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.3
  (type `D` structures, the induced module `A ⊠ N` and the box tensor product as a model of the
  derived tensor product) and §2.4.
* B. Keller, *Deriving DG categories*, Ann. Sci. École Norm. Sup. (4) 27 (1994), Sections 3 and 6
  (semi-free modules and derived tensor products).
-/

public section

open CategoryTheory

namespace TauCeti

namespace TypeDStructure

universe uR uA uX uM

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A] [CharP R 2]
  {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A} {K : Type*} {ι : K → A}

section Cocycle

variable {X : Type uX} [Fintype X] {ind : X → ℤ} (N : TypeDStructure d ι X)
  (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1))

/-- **The coefficient matrix of an integer-graded type `D` structure as a row-finite twisting
cocycle.** In characteristic two the structure equation `d δ + δ * δ = 0` is the twisting
equation (`TauCeti.TypeDStructure.d_coeff_eq_sum_negOnePow_smul`), so when the coefficients have
degree `ind y - ind x + 1` the rows `coeff x` are the Maurer–Cartan rows of a twisting cocycle on
the generators. Its free DG left module `X →₀ A` is the induced module `A ⊠ N`. -/
noncomputable def toRowFiniteTwistingCocycle : RowFiniteTwistingCocycle 𝒜 d X ind :=
  .ofFintype N.coeff hN (N.d_coeff_eq_sum_negOnePow_smul ind)

@[simp]
theorem toRowFiniteTwistingCocycle_m (x y : X) :
    (N.toRowFiniteTwistingCocycle hN).m x y = N.coeff x y :=
  RowFiniteTwistingCocycle.ofFintype_m _ _ _ x y

/-- **Semi-freeness of `A ⊠ N`.** The twisting cocycle of `N` is semi-free, its row relation
well-founded, exactly when there is no infinite path `x₀ → x₁ → ⋯` of nonzero coefficients. -/
theorem wellFounded_mem_support_toRowFiniteTwistingCocycle_iff :
    (WellFounded fun y x ↦ y ∈ ((N.toRowFiniteTwistingCocycle hN).m x).support) ↔
      WellFounded fun y x ↦ N.coeff x y ≠ 0 := by
  simp only [Finsupp.mem_support_iff, toRowFiniteTwistingCocycle_m]

end Cocycle

variable [GradedAlgebra 𝒜] {h : IsDGAlgebra 𝒜 d}

section Box

variable {X : Type uX} [Fintype X] {ind : X → ℤ} {N : TypeDStructure d ι X}
  {hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)}
  {M M' : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M'] [IsScalarTower R Aᵐᵒᵖ M']
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {ℳ' : ℤ → Submodule R M'} [DirectSum.Decomposition ℳ']
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ']
  {dM : M →ₗ[R] M} {dM' : M' →ₗ[R] M'} (hM : IsDGRightModule h ℳ dM)
  (hM' : IsDGRightModule h ℳ' dM')

variable {hM hM'} in
/-- **A morphism of DG right modules induces a cochain map of box tensor products.** Applying a
morphism `f : M → M'` of DG right modules to every entry of a row vector is a cochain map
`M ⊠ N → M' ⊠ N`: it preserves total degrees, and it commutes with `∂ φ = dM φ + φ ⬝ δ` since `f`
commutes with the differentials and is right `A`-linear. -/
noncomputable def boxCochainComplexMap (f : DGRightModuleHom hM hM') :
    N.boxCochainComplex ℳ ind hN hM.isHomogeneous hM.isUngradedDGRightModule ⟶
      N.boxCochainComplex ℳ' ind hN hM'.isHomogeneous hM'.isUngradedDGRightModule where
  f n := ModuleCat.ofHom
    ((boxCochainComplexXEquiv (N := N) (ℳ := ℳ') (hN := hN) (hdM := hM'.isHomogeneous)
        (hM := hM'.isUngradedDGRightModule) n).symm.toLinearMap ∘ₗ
      (LinearMap.compLeft (f.toLinearMap.restrictScalars R) X).restrict
        (fun _ hg ↦ f.compLeft_mem_twistedTotalGrading hg) ∘ₗ
      (boxCochainComplexXEquiv (N := N) (ℳ := ℳ) (hN := hN) (hdM := hM.isHomogeneous)
        (hM := hM.isUngradedDGRightModule) n).toLinearMap)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    refine (boxCochainComplexXEquiv (i + 1)).injective (Subtype.ext ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      boxCochainComplexXEquiv_d, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.restrict_apply]
    rw [N.boxDifferential_eq_twistedDifferential ℳ dM,
      N.boxDifferential_eq_twistedDifferential ℳ' dM']
    exact (f.compLeft_twistedDifferential N.coeff _).symm

variable {hM hM'} in
/-- Under `TauCeti.TypeDStructure.boxCochainComplexXEquiv`, the cochain map induced by a morphism
`f` of DG right modules applies `f` to every entry. -/
@[simp]
theorem boxCochainComplexXEquiv_boxCochainComplexMap_f (f : DGRightModuleHom hM hM') (n : ℤ)
    (φ : (N.boxCochainComplex ℳ ind hN hM.isHomogeneous hM.isUngradedDGRightModule).X n) :
    (boxCochainComplexXEquiv n (((boxCochainComplexMap (N := N) (hN := hN) f).f n).hom φ) :
        X → M') =
      f ∘ (boxCochainComplexXEquiv n φ : X → M) := by
  funext x
  simp [boxCochainComplexMap]

/-- **`M ⊠ N` is the twisted complex `M ⊗_A K_N`.** The identification of row vectors `X → M`
with finitely supported ones `X →₀ M` is an isomorphism from the box tensor product to the
row-finite twisted complex of the twisting cocycle of `N` with coefficients in `M`, since the box
tensor differential is the twisted differential
(`TauCeti.TypeDStructure.boxDifferential_eq_twistedDifferential`). -/
noncomputable def boxCochainComplexIsoCoefficientCochainComplex :
    N.boxCochainComplex ℳ ind hN hM.isHomogeneous hM.isUngradedDGRightModule ≅
      (N.toRowFiniteTwistingCocycle hN).coefficientCochainComplex hM :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ LinearEquiv.toModuleIso
      (boxCochainComplexXEquiv n ≪≫ₗ
        ((Finsupp.linearEquivFunOnFinite R M X).ofSubmodules _ (twistedTotalGrading ℳ ind n) <| by
          ext g
          rw [Submodule.mem_map_equiv, mem_rowFiniteTotalGrading_iff_twistedTotalGrading,
            LinearEquiv.apply_symm_apply]).symm ≪≫ₗ
        ((N.toRowFiniteTwistingCocycle hN).coefficientCochainComplexXEquiv hM n).symm))
    (by
      rintro i j rfl
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      refine ((N.toRowFiniteTwistingCocycle hN).coefficientCochainComplexXEquiv hM
        (i + 1)).injective (Subtype.ext ((Finsupp.linearEquivFunOnFinite R M X).injective ?_))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply, RowFiniteTwistingCocycle.coefficientCochainComplexXEquiv_d,
        RowFiniteTwistingCocycle.linearEquivFunOnFinite_coefficientDifferential,
        boxCochainComplexXEquiv_d, LinearEquiv.ofSubmodules_symm_apply,
        toRowFiniteTwistingCocycle_m]
      rw [N.boxDifferential_eq_twistedDifferential ℳ dM])

/-- Under the identifications of the terms with row vectors, the isomorphism
`TauCeti.TypeDStructure.boxCochainComplexIsoCoefficientCochainComplex` sends a row vector to the
same vector, finitely supported. -/
@[simp]
theorem coefficientCochainComplexXEquiv_boxCochainComplexIsoCoefficientCochainComplex_hom_f
    (n : ℤ) (φ : (N.boxCochainComplex ℳ ind hN hM.isHomogeneous hM.isUngradedDGRightModule).X n) :
    ((N.toRowFiniteTwistingCocycle hN).coefficientCochainComplexXEquiv hM n
        (((boxCochainComplexIsoCoefficientCochainComplex hM).hom.f n).hom φ) : X →₀ M) =
      (Finsupp.linearEquivFunOnFinite R M X).symm (boxCochainComplexXEquiv n φ) := by
  simp [boxCochainComplexIsoCoefficientCochainComplex, LinearEquiv.ofSubmodules_symm_apply]

variable {hM hM'} in
/-- The isomorphism `M ⊠ N ≅ M ⊗_A K_N` is natural in the DG right module: it carries the map
induced by a morphism of DG right modules on box tensor products to its coefficient map on the
twisted complexes. -/
@[reassoc]
theorem boxCochainComplexMap_comp_boxCochainComplexIsoCoefficientCochainComplex_hom
    (f : DGRightModuleHom hM hM') :
    boxCochainComplexMap (N := N) (hN := hN) f ≫
        (boxCochainComplexIsoCoefficientCochainComplex hM').hom =
      (boxCochainComplexIsoCoefficientCochainComplex hM).hom ≫
        (N.toRowFiniteTwistingCocycle hN).coefficientCochainComplexMap hM hM' f := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
  refine ((N.toRowFiniteTwistingCocycle hN).coefficientCochainComplexXEquiv hM' n).injective
    (Subtype.ext ?_)
  ext x
  simp

end Box

section Functor

variable {X : Type uX} [Fintype X] {ind : X → ℤ} (N : TypeDStructure d ι X)
  (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1))

variable (h) in
-- Exposed so that its objects and maps reduce to the box tensor products and the maps applying a
-- morphism to every entry, which its comparison with the twisted modules is built from.
/-- **The box tensor product `M ↦ M ⊠ N` as a functor** from DG right modules over `(𝒜, d)` to
cochain complexes of `R`-modules, sending a morphism to its application to every entry of the row
vectors. -/
@[expose]
noncomputable def boxCochainFunctor :
    DGRightModuleCat.{uR, uA, uM} h ⥤ CochainComplex (ModuleCat.{max uX uM} R) ℤ where
  obj M := N.boxCochainComplex M.grading ind hN M.isDGRightModule.isHomogeneous
    M.isDGRightModule.isUngradedDGRightModule
  map f := boxCochainComplexMap f
  map_id M := HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun φ ↦
    (boxCochainComplexXEquiv n).injective <| Subtype.ext <| by
      simp only [boxCochainComplexXEquiv_boxCochainComplexMap_f, HomologicalComplex.id_f,
        ModuleCat.hom_id, LinearMap.id_apply]
      ext x
      exact DGRightModuleCat.id_apply M _
  map_comp f g := HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun φ ↦
    (boxCochainComplexXEquiv n).injective <| Subtype.ext <| by
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
        boxCochainComplexXEquiv_boxCochainComplexMap_f]
      ext x
      exact DGRightModuleCat.comp_apply f g _

@[simp]
theorem boxCochainFunctor_obj (M : DGRightModuleCat.{uR, uA, uM} h) :
    (N.boxCochainFunctor h hN).obj M = N.boxCochainComplex M.grading ind hN
      M.isDGRightModule.isHomogeneous M.isDGRightModule.isUngradedDGRightModule :=
  (rfl)

@[simp]
theorem boxCochainFunctor_map {M M' : DGRightModuleCat.{uR, uA, uM} h} (f : M ⟶ M') :
    (N.boxCochainFunctor h hN).map f = boxCochainComplexMap f :=
  (rfl)

variable (h) in
/-- **The box tensor product is tensoring with the twisted module of `N`**, naturally in the DG
right module: `M ⊠ N ≅ M ⊗_A K_N`
(`TauCeti.TypeDStructure.boxCochainComplexIsoCoefficientCochainComplex`). -/
noncomputable def boxCochainFunctorIso :
    N.boxCochainFunctor.{uR, uA, uX, uM} h hN ≅
      (N.toRowFiniteTwistingCocycle hN).coefficientFunctor h :=
  NatIso.ofComponents
    (fun M ↦ boxCochainComplexIsoCoefficientCochainComplex M.isDGRightModule)
    fun f ↦ boxCochainComplexMap_comp_boxCochainComplexIsoCoefficientCochainComplex_hom f

@[simp]
theorem boxCochainFunctorIso_hom_app (M : DGRightModuleCat.{uR, uA, uM} h) :
    (N.boxCochainFunctorIso h hN).hom.app M =
      (boxCochainComplexIsoCoefficientCochainComplex M.isDGRightModule).hom :=
  (rfl)

variable {N hN}

/-- **For semi-free `A ⊠ N`, the box tensor product preserves quasi-isomorphisms.** If no infinite
path of nonzero coefficients of `N` exists, a quasi-isomorphism `f : M → M'` of DG right modules
induces a quasi-isomorphism `M ⊠ N → M' ⊠ N`: the twisted module of `N` is semi-free, hence
K-flat (`TauCeti.RowFiniteTwistingCocycle.quasiIso_coefficientFunctor_map`). -/
theorem quasiIso_boxCochainFunctor_map (hwf : WellFounded fun y x ↦ N.coeff x y ≠ 0)
    {M M' : DGRightModuleCat.{uR, uA, uM} h} {f : M ⟶ M'} (hf : DGRightModuleCat.IsQuasiIso f) :
    QuasiIso ((N.boxCochainFunctor h hN).map f) :=
  (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoOfNatIso (N.boxCochainFunctorIso h hN) f)).2 <|
    (N.toRowFiniteTwistingCocycle hN).quasiIso_coefficientFunctor_map h
      ((wellFounded_mem_support_toRowFiniteTwistingCocycle_iff N hN).2 hwf) hf

variable (N hN) (h) in
/-- **The box tensor product as a morphism of localizers.** For semi-free `A ⊠ N`, the functor
`M ↦ M ⊠ N` sends quasi-isomorphisms of DG right modules to quasi-isomorphisms of cochain
complexes. Its `LocalizerMorphism.localizedFunctor` is the induced functor on the localizations,
such as the derived categories. -/
noncomputable def boxLocalizerMorphism (hwf : WellFounded fun y x ↦ N.coeff x y ≠ 0) :
    LocalizerMorphism (DGRightModuleCat.quasiIsos.{uR, uA, uM} h)
      (HomologicalComplex.quasiIso (ModuleCat.{max uX uM} R) (ComplexShape.up ℤ)) where
  functor := N.boxCochainFunctor h hN
  map _ _ _ hf := (HomologicalComplex.mem_quasiIso_iff _).2 <|
    quasiIso_boxCochainFunctor_map hwf ((DGRightModuleCat.quasiIsos_iff _).1 hf)

@[simp]
theorem boxLocalizerMorphism_functor (hwf : WellFounded fun y x ↦ N.coeff x y ≠ 0) :
    (boxLocalizerMorphism h N hN hwf).functor = N.boxCochainFunctor h hN :=
  (rfl)

end Functor

section DerivedTensor

variable {X : Type (max uA uX)} [Fintype X] {ind : X → ℤ} (N : TypeDStructure d ι X)
  (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1))

/-- On a finitely supported vector `c`, read as the row vector `c` of `A ⊠ N`, the twisted
differential of the twisted module of `N` is the box tensor differential of `A ⊠ N`. -/
private theorem rowFiniteTwistedDifferential_toRowFiniteTwistingCocycle (c : X →₀ A) :
    ⇑(rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) (N.toRowFiniteTwistingCocycle hN).m c) =
      N.boxDifferential d c := by
  have := linearEquivFunOnFinite_rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d)
    (N.toRowFiniteTwistingCocycle hN).m c
  simp only [toRowFiniteTwistingCocycle_m] at this
  rw [N.boxDifferential_eq_twistedDifferential 𝒜 d]
  exact this

variable {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
  (L₁ : DGRightModuleCat.{uR, uA, uM} h ⥤ D₁) [L₁.IsLocalization (DGRightModuleCat.quasiIsos h)]
  (L₂ : CochainComplex (ModuleCat.{max uA uX uM} R) ℤ ⥤ D₂)
  [L₂.IsLocalization (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))]

/-- **The box tensor product computes the derived tensor product.** Let `N` be a type `D`
structure over a DG algebra `(𝒜, d)` in characteristic two, with coefficients of degree
`ind y - ind x + 1` and no infinite path of nonzero coefficients, so that `A ⊠ N` is semi-free.
Then the functor induced by `M ↦ M ⊠ N` on the localizations at the quasi-isomorphisms, such as
the derived categories, is isomorphic to the derived tensor product `- ⊗^L_A (A ⊠ N)` with the DG
left module `A ⊠ N` of row vectors `X → A`
(`TauCeti.TypeDStructure.isDGLeftModule_boxDifferential`).
The generators live in a universe containing that of `A`, as the generators of the canonical
semi-free resolution do, so that both functors land in the same category of cochain complexes. -/
theorem nonempty_localizedFunctor_boxLocalizerMorphism_iso_derivedTensor
    (hwf : WellFounded fun y x ↦ N.coeff x y ≠ 0) :
    Nonempty ((boxLocalizerMorphism h N hN hwf).localizedFunctor L₁ L₂ ≅
      (derivedTensorLocalizerMorphism h (twistedTotalGrading 𝒜 ind)
        (N.boxDifferential d)).localizedFunctor L₁ L₂) := by
  classical
  have hwf' := (wellFounded_mem_support_toRowFiniteTwistingCocycle_iff N hN).2 hwf
  -- `M ↦ M ⊠ N` and `M ↦ M ⊗_A K_N` induce isomorphic functors on the localizations.
  let e : (boxLocalizerMorphism h N hN hwf).localizedFunctor L₁ L₂ ≅
      ((N.toRowFiniteTwistingCocycle hN).coefficientLocalizerMorphism h hwf').localizedFunctor
        L₁ L₂ :=
    Localization.liftNatIso L₁ (DGRightModuleCat.quasiIsos h)
      ((boxLocalizerMorphism h N hN hwf).functor ⋙ L₂)
      (((N.toRowFiniteTwistingCocycle hN).coefficientLocalizerMorphism h hwf').functor ⋙ L₂) _ _
      (Functor.isoWhiskerRight (N.boxCochainFunctorIso h hN) L₂)
  -- `x ↦ 1 ⊗ x`, the standard basis of `X → A`, makes `K_N` a semi-free resolution of `A ⊠ N`:
  -- it sends a finitely supported vector `c` to the row vector `c`.
  have hlc (c : X →₀ A) : Finsupp.linearCombination A (Pi.basisFun A X) c = c := by
    conv_lhs => rw [show c = (Pi.basisFun A X).repr c from
      Finsupp.ext fun x ↦ (Pi.basisFun_repr A X c x).symm]
    exact (Pi.basisFun A X).linearCombination_repr _
  refine (nonempty_localizedFunctor_iso_derivedTensor L₁ L₂
    (isDGLeftModule_boxDifferential h N hN) hwf' (ε := Pi.basisFun A X) (fun x ↦ ?_)
    (fun x ↦ ?_) fun c w _ hcw ↦ ?_).map fun e' ↦ e ≪≫ e'
  · rw [Pi.basisFun_apply, mem_twistedTotalGrading_iff]
    intro y
    rcases eq_or_ne y x with rfl | hyx
    · simpa using SetLike.GradedOne.one_mem (A := 𝒜)
    · rw [Pi.single_eq_of_ne hyx]
      exact zero_mem _
  · rw [hlc, Pi.basisFun_apply]
    ext z
    simp only [boxDifferential_apply, Pi.add_apply,
      continuationMap_single_apply (R := R) (M := A) N.coeff, op_smul_eq_mul, one_mul,
      toRowFiniteTwistingCocycle_m]
    simp [Pi.single_apply, apply_ite d, h.map_one_eq_zero]
  · refine ⟨Finsupp.equivFunOnFinite.symm w, 0, ?_, ?_⟩
    · apply DFunLike.coe_injective
      rw [rowFiniteTwistedDifferential_toRowFiniteTwistingCocycle, ← hlc c, hcw]
      simp
    · rw [hlc, map_zero, add_zero]
      simp

end DerivedTensor

end TypeDStructure

end TauCeti
