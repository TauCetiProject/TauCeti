/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Retract
public import TauCeti.LowDimTopology.Bordered.Grading.DerivedTensor
public import TauCeti.LowDimTopology.Bordered.Grading.Idempotent.CochainComplex

/-!
# The box tensor product over the idempotents is a derived tensor product

Let `(A, d)` be a DG algebra over a ring `R` of characteristic two, graded by `𝒜`, and `N` a type
`D` structure over `A` with finitely many generators `X`, whose coefficients have degree
`ind y - ind x + 1` and whose idempotents `ι k` are cycles of degree zero, as for the bordered
algebras of Lipshitz, Ozsváth and Thurston. They use the box tensor product `M ⊠ N` over the ring
of idempotents as a small model of the derived tensor product of `M` with the module `A ⊠ N`
induced by `N`. This file proves that comparison for DG right modules `M`, with the derived tensor
product `TauCeti.derivedTensorLocalizerMorphism` of the DG coefficient theory.

* **The box tensor product as a functor.** `M ↦ M ⊠ N` is a functor from DG right modules to
  cochain complexes (`TauCeti.TypeDStructure.boxTensorCochainFunctor`). It is a direct summand of
  the functor `M ↦ M ⊠_R N` over the ground ring
  (`TauCeti.TypeDStructure.boxTensorCochainFunctorRetract`).
* **Semi-freeness.** The module `A ⊠ N` is not free over `A`: it is the direct sum of the modules
  `A * ι (idem x)`. It is a direct summand, as a DG module, of the free module `A ⊠_R N` of all row
  vectors `X → A`. The latter is semi-free when there is no infinite path of nonzero coefficients of
  `N`, and then `M ↦ M ⊠ N` sends quasi-isomorphisms to quasi-isomorphisms
  (`TauCeti.TypeDStructure.quasiIso_boxTensorCochainFunctor_map`).
* **The comparison.** Under the same hypothesis the functor induced by `M ↦ M ⊠ N` on the
  localizations at the quasi-isomorphisms, such as the derived categories, is isomorphic to the
  derived tensor product `- ⊗^L_A (A ⊠ N)`
  (`TauCeti.TypeDStructure.nonempty_localizedFunctor_boxTensorLocalizerMorphism_iso_derivedTensor`).

## Main definitions

* `TauCeti.TypeDStructure.boxTensorCochainFunctor`: the functor `M ↦ M ⊠ N`.
* `TauCeti.TypeDStructure.boxTensorCochainFunctorRetract`: it is a direct summand of `M ↦ M ⊠_R N`.
* `TauCeti.TypeDStructure.boxTensorLocalizerMorphism`: `M ↦ M ⊠ N` as a morphism of localizers for
  the quasi-isomorphisms.

## Main results

* `TauCeti.TypeDStructure.boxCochainComplexIso_inv_comp_boxTensorCochainComplexRetract_comp_hom`:
  the idempotent of this direct summand is the continuation map of the identity morphism of `N`.
* `TauCeti.TypeDStructure.quasiIso_boxTensorCochainFunctor_map`: a quasi-isomorphism of DG right
  modules induces a quasi-isomorphism of box tensor products.
* `TauCeti.TypeDStructure.nonempty_localizedFunctor_boxTensorLocalizerMorphism_iso_derivedTensor`:
  the box tensor product with `N` computes the derived tensor product with `A ⊠ N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.3
  (type `D` structures and their induced modules) and §2.4 (Definition 2.26, the box tensor product,
  and Proposition 2.34, its comparison with the `A∞` tensor product).
* B. Keller, *Deriving DG categories*, Ann. Sci. École Norm. Sup. (4) 27 (1994), Sections 3 and 6
  (semi-free modules and derived tensor products).
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

namespace TypeDStructure

universe uR uA uX uM

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A] [CharP R 2]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d} {K : Type*}
  {ι : K → A}

section Retract

variable {X : Type uX} [Fintype X] [DecidableEq X] {ind : X → ℤ} {N : TypeDStructure d ι X}
  {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM)

/-- **The idempotent of the direct summand `M ⊠ N` of `M ⊠_R N`.** Under the identification of
`M ⊠_R N` with the twisted complex `M ⊗_A K_N`, the projection onto `M ⊠ N` followed by the
inclusion is the cochain map of any continuation cocycle whose matrix is the identity morphism of
`N`, the diagonal matrix of the idempotents. -/
theorem boxCochainComplexIso_inv_comp_boxTensorCochainComplexRetract_comp_hom
    (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)) (hι : ∀ k, d (ι k) = 0)
    (hidem : ∀ k, IsIdempotentElem (ι k)) (hι₀ : ∀ k, ι k ∈ 𝒜 0)
    (π : RowFiniteContinuationCocycle (N.toRowFiniteTwistingCocycle hN)
      (N.toRowFiniteTwistingCocycle hN)) (hπ : ∀ x y, π.ν x y = N.idMorphism x y) :
    ((boxCochainComplexIsoCoefficientCochainComplex hM).inv ≫
        (boxTensorCochainComplexRetract (hN := hN) (hι := hι) hidem hι₀).r) ≫
      (boxTensorCochainComplexRetract hidem hι₀).i ≫
        (boxCochainComplexIsoCoefficientCochainComplex hM).hom = π.continuationHom hM := by
  refine RowFiniteTwistingCocycle.coefficientCochainComplex_hom_ext hM fun n φ ↦
    (Finsupp.linearEquivFunOnFinite R M X).injective ?_
  rw [RowFiniteContinuationCocycle.continuationHom_f_apply,
    RowFiniteContinuationCocycle.linearEquivFunOnFinite_coefficientMap,
    show (fun x y ↦ π.ν x y) = N.idMorphism from funext₂ hπ, idMorphism_def]
  funext x
  rw [continuationMap_diagonal]
  simp

end Retract

section Functor

variable {X : Type uX} [Fintype X] {ind : X → ℤ} (N : TypeDStructure d ι X)
  (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)) (hι : ∀ k, d (ι k) = 0)

variable (h) in
-- Exposed so that its objects reduce to the box tensor products, between which the inclusion into
-- the functor over the ground ring and the projection onto it are built.
/-- **The box tensor product over the idempotents, `M ↦ M ⊠ N`, as a functor** from DG right modules
over `(𝒜, d)` to cochain complexes of `R`-modules, sending a morphism `f` to `f ⊠ 1`, its
application to every entry of the row vectors. -/
@[expose]
noncomputable def boxTensorCochainFunctor :
    DGRightModuleCat.{uR, uA, uM} h ⥤ CochainComplex (ModuleCat.{max uX uM} R) ℤ where
  obj M := N.boxTensorCochainComplex M.grading ind hN hι M.isDGRightModule.isHomogeneous
    M.isDGRightModule.isUngradedDGRightModule
  map f := boxTensorCochainComplexMap (f.toLinearMap.restrictScalars R)
    (fun a m ↦ f.toLinearMap.map_smul (op a) m)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hm ↦ by
      simpa only [add_zero, LinearMap.restrictScalars_apply] using f.map_mem' hm)
    (LinearMap.ext fun m ↦ (f.map_d' m).symm)
  map_id M := by
    have h : (𝟙 M : M ⟶ M).toLinearMap.restrictScalars R = LinearMap.id :=
      LinearMap.ext fun m ↦ DGRightModuleCat.id_apply M m
    simp only [h]
    exact boxTensorCochainComplexMap_id _ _ _
  map_comp {M M' M''} f g := by
    have h : (f ≫ g).toLinearMap.restrictScalars R =
        g.toLinearMap.restrictScalars R ∘ₗ f.toLinearMap.restrictScalars R :=
      LinearMap.ext fun m ↦ DGRightModuleCat.comp_apply f g m
    simp only [h]
    exact boxTensorCochainComplexMap_comp _ _ _ _ _ _ _ _ _

@[simp]
theorem boxTensorCochainFunctor_obj (M : DGRightModuleCat.{uR, uA, uM} h) :
    (N.boxTensorCochainFunctor h hN hι).obj M =
      N.boxTensorCochainComplex M.grading ind hN hι M.isDGRightModule.isHomogeneous
        M.isDGRightModule.isUngradedDGRightModule :=
  (rfl)

/-- The functor `M ↦ M ⊠ N` sends a morphism `f` of DG right modules to the cochain map which
applies `f` to every entry of a row vector. -/
theorem boxTensorCochainComplexXEquiv_boxTensorCochainFunctor_map_f
    {M M' : DGRightModuleCat.{uR, uA, uM} h} (f : M ⟶ M') (n : ℤ)
    (φ : ((N.boxTensorCochainFunctor h hN hι).obj M).X n) :
    ((boxTensorCochainComplexXEquiv n
        ((((N.boxTensorCochainFunctor h hN hι).map f).f n).hom φ) : N.boxTensor M') : X → M') =
      f ∘ ((boxTensorCochainComplexXEquiv n φ : N.boxTensor M) : X → M) :=
  (congrArg Subtype.val
    (boxTensorCochainComplexXEquiv_boxTensorCochainComplexMap_f _ _ _ _ n φ)).trans
    (coe_boxTensorMap_apply _ _ _)

variable (h) in
/-- **`M ↦ M ⊠ N` is a direct summand of `M ↦ M ⊠_R N`.** When the `ι k` are idempotent cycles of
degree zero, the inclusions of the box tensor products over the idempotents into those over the
ground ring, and the projections onto them
(`TauCeti.TypeDStructure.boxTensorCochainComplexRetract`), are natural in the DG right module. -/
noncomputable def boxTensorCochainFunctorRetract (hidem : ∀ k, IsIdempotentElem (ι k))
    (hι₀ : ∀ k, ι k ∈ 𝒜 0) :
    Retract (N.boxTensorCochainFunctor.{uR, uA, uX, uM} h hN hι) (N.boxCochainFunctor h hN) where
  i :=
    { app M := (boxTensorCochainComplexRetract hidem hι₀).i
      naturality M M' f := HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <|
        LinearMap.ext fun φ ↦ (boxCochainComplexXEquiv n).injective <| Subtype.ext <|
          (boxCochainComplexXEquiv_boxTensorCochainComplexRetract_i_f _ _ n _).trans <|
            (N.boxTensorCochainComplexXEquiv_boxTensorCochainFunctor_map_f hN hι f n φ).trans <|
              .symm <| (boxCochainComplexXEquiv_boxCochainComplexMap_f f n _).trans <|
                congrArg (f ∘ ·) <|
                  boxCochainComplexXEquiv_boxTensorCochainComplexRetract_i_f _ _ n φ }
  r :=
    { app M := (boxTensorCochainComplexRetract hidem hι₀).r
      naturality M M' f := HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <|
        LinearMap.ext fun φ ↦ (boxTensorCochainComplexXEquiv n).injective <| Subtype.ext <| by
          refine (boxTensorCochainComplexXEquiv_boxTensorCochainComplexRetract_r_f _ _ n _).trans <|
            Subtype.ext <| .trans ?_ <| .symm <|
              (N.boxTensorCochainComplexXEquiv_boxTensorCochainFunctor_map_f hN hι f n _).trans <|
                congrArg (fun ψ : N.boxTensor M ↦ f ∘ (ψ : X → M)) <|
                  boxTensorCochainComplexXEquiv_boxTensorCochainComplexRetract_r_f _ _ n φ
          rw [coe_boxTensorProj_apply, coe_boxTensorProj_apply]
          refine funext fun x ↦ .trans ?_ (f.toLinearMap.map_smul _ _).symm
          exact congrArg (op (ι (N.idem x)) • ·)
            (congrFun (boxCochainComplexXEquiv_boxCochainComplexMap_f f n φ) x) }
  retract := by
    ext M : 2
    exact (boxTensorCochainComplexRetract hidem hι₀).retract

@[simp]
theorem boxTensorCochainFunctorRetract_i_app (hidem : ∀ k, IsIdempotentElem (ι k))
    (hι₀ : ∀ k, ι k ∈ 𝒜 0) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (N.boxTensorCochainFunctorRetract h hN hι hidem hι₀).i.app M =
      (boxTensorCochainComplexRetract hidem hι₀).i :=
  (rfl)

@[simp]
theorem boxTensorCochainFunctorRetract_r_app (hidem : ∀ k, IsIdempotentElem (ι k))
    (hι₀ : ∀ k, ι k ∈ 𝒜 0) (M : DGRightModuleCat.{uR, uA, uM} h) :
    (N.boxTensorCochainFunctorRetract h hN hι hidem hι₀).r.app M =
      (boxTensorCochainComplexRetract hidem hι₀).r :=
  (rfl)

variable {N hN hι}

/-- **The box tensor product over the idempotents preserves quasi-isomorphisms.** Let the `ι k` be
idempotent cycles of degree zero. If no infinite path of nonzero coefficients of `N` exists, a
quasi-isomorphism `f : M → M'` of DG right modules induces a quasi-isomorphism
`M ⊠ N → M' ⊠ N`. -/
theorem quasiIso_boxTensorCochainFunctor_map (hidem : ∀ k, IsIdempotentElem (ι k))
    (hι₀ : ∀ k, ι k ∈ 𝒜 0) (hwf : WellFounded fun y x ↦ N.coeff x y ≠ 0)
    {M M' : DGRightModuleCat.{uR, uA, uM} h} {f : M ⟶ M'} (hf : DGRightModuleCat.IsQuasiIso f) :
    QuasiIso ((N.boxTensorCochainFunctor h hN hι).map f) :=
  quasiIso_map_of_retract_coefficientFunctor
    ((wellFounded_mem_support_toRowFiniteTwistingCocycle_iff N hN).2 hwf)
    ((N.boxTensorCochainFunctorRetract h hN hι hidem hι₀).trans
      (.ofIso (N.boxCochainFunctorIso h hN))) hf

variable (N hN hι) (h) in
/-- **The box tensor product over the idempotents as a morphism of localizers.** When the `ι k` are
idempotent cycles of degree zero and no infinite path of nonzero coefficients of `N` exists, the
functor `M ↦ M ⊠ N` sends quasi-isomorphisms of DG right modules to quasi-isomorphisms of cochain
complexes. Its `LocalizerMorphism.localizedFunctor` is the induced functor on the localizations,
such as the derived categories. -/
noncomputable def boxTensorLocalizerMorphism (hidem : ∀ k, IsIdempotentElem (ι k))
    (hι₀ : ∀ k, ι k ∈ 𝒜 0) (hwf : WellFounded fun y x ↦ N.coeff x y ≠ 0) :
    LocalizerMorphism (DGRightModuleCat.quasiIsos.{uR, uA, uM} h)
      (HomologicalComplex.quasiIso (ModuleCat.{max uX uM} R) (ComplexShape.up ℤ)) where
  functor := N.boxTensorCochainFunctor h hN hι
  map _ _ _ hf := (HomologicalComplex.mem_quasiIso_iff _).2 <|
    quasiIso_boxTensorCochainFunctor_map hidem hι₀ hwf ((DGRightModuleCat.quasiIsos_iff _).1 hf)

@[simp]
theorem boxTensorLocalizerMorphism_functor (hidem : ∀ k, IsIdempotentElem (ι k))
    (hι₀ : ∀ k, ι k ∈ 𝒜 0) (hwf : WellFounded fun y x ↦ N.coeff x y ≠ 0) :
    (boxTensorLocalizerMorphism h N hN hι hidem hι₀ hwf).functor =
      N.boxTensorCochainFunctor h hN hι :=
  (rfl)

end Functor

section DerivedTensor

variable {X : Type (max uA uX)} [Fintype X] {ind : X → ℤ} (N : TypeDStructure d ι X)
  (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)) (hι : ∀ k, d (ι k) = 0)

/-- Extracting from a row vector `X → A` in `A ⊠ N` its finitely supported form, as an `A`-linear
map from the induced module to the free module on the generators. -/
private noncomputable def inducedModuleToFinsupp : N.inducedModule →ₗ[A] X →₀ A :=
  (Finsupp.linearEquivFunOnFinite A A X).symm.toLinearMap ∘ₗ N.inducedModule.subtype

omit [CharP R 2] in
private theorem inducedModuleToFinsupp_apply (φ : N.inducedModule) (x : X) :
    N.inducedModuleToFinsupp φ x = (φ : X → A) x := by
  simp [inducedModuleToFinsupp]

omit [CharP R 2] in
private theorem coe_inducedModuleToFinsupp (φ : N.inducedModule) :
    ⇑(N.inducedModuleToFinsupp φ) = (φ : X → A) :=
  funext (N.inducedModuleToFinsupp_apply φ)

omit [CharP R 2] in
/-- The inclusion of `A ⊠ N` into the free module is split by `x ↦ 1 ⊗ x`. -/
private theorem linearCombination_generator_inducedModuleToFinsupp [DecidableEq X]
    (hidem : ∀ k, IsIdempotentElem (ι k)) (φ : N.inducedModule) :
    Finsupp.linearCombination A (N.generator hidem) (N.inducedModuleToFinsupp φ) = φ := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  · simpa only [inducedModuleToFinsupp_apply] using N.sum_smul_generator hidem φ
  · exact fun _ ↦ zero_smul A _

include hN in
/-- The inclusion of `A ⊠ N` into the twisted module of `N` is a chain map. -/
private theorem rowFiniteTwistedDifferential_inducedModuleToFinsupp (φ : N.inducedModule) :
    rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) (N.toRowFiniteTwistingCocycle hN).m
        (N.inducedModuleToFinsupp φ) =
      N.inducedModuleToFinsupp
        (N.inducedDifferential h.toIsNonUnitalDGAlgebra.isUngradedDGAlgebra hι φ) := by
  apply DFunLike.coe_injective
  rw [rowFiniteTwistedDifferential_toRowFiniteTwistingCocycle, coe_inducedModuleToFinsupp,
    coe_inducedModuleToFinsupp, coe_inducedDifferential_apply]

/-- The differential of the generator `1 ⊗ x`, finitely supported, is the row of the twisting
cocycle of `N`. -/
private theorem inducedModuleToFinsupp_inducedDifferential_generator [DecidableEq X]
    (hidem : ∀ k, IsIdempotentElem (ι k)) (x : X) :
    N.inducedModuleToFinsupp (N.inducedDifferential
        h.toIsNonUnitalDGAlgebra.isUngradedDGAlgebra hι (N.generator hidem x)) =
      (N.toRowFiniteTwistingCocycle hN).m x := by
  ext y
  rw [inducedModuleToFinsupp_apply, coe_inducedDifferential_generator, toRowFiniteTwistingCocycle_m]

variable {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
  (L₁ : DGRightModuleCat.{uR, uA, uM} h ⥤ D₁) [L₁.IsLocalization (DGRightModuleCat.quasiIsos h)]
  (L₂ : CochainComplex (ModuleCat.{max uA uX uM} R) ℤ ⥤ D₂)
  [L₂.IsLocalization (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))]

/-- **The box tensor product over the idempotents computes the derived tensor product.** Let `N` be
a type `D` structure over a DG algebra `(𝒜, d)` in characteristic two, with coefficients of degree
`ind y - ind x + 1`, whose `ι k` are idempotent cycles of degree zero, and with no infinite path of
nonzero coefficients. Then the functor induced by `M ↦ M ⊠ N` on the localizations at the
quasi-isomorphisms, such as the derived categories, is isomorphic to the derived tensor product
`- ⊗^L_A (A ⊠ N)` with the induced DG left module of `N`
(`TauCeti.TypeDStructure.isDGLeftModule_inducedDifferential`).
The generators live in a universe containing that of `A`, as the generators of the canonical
semi-free resolution do, so that both functors land in the same category of cochain complexes. -/
theorem nonempty_localizedFunctor_boxTensorLocalizerMorphism_iso_derivedTensor
    (hidem : ∀ k, IsIdempotentElem (ι k)) (hι₀ : ∀ k, ι k ∈ 𝒜 0)
    (hwf : WellFounded fun y x ↦ N.coeff x y ≠ 0) :
    Nonempty ((boxTensorLocalizerMorphism h N hN hι hidem hι₀ hwf).localizedFunctor L₁ L₂ ≅
      (derivedTensorLocalizerMorphism h (N.inducedGrading 𝒜 ind)
        (N.inducedDifferential h.toIsNonUnitalDGAlgebra.isUngradedDGAlgebra hι)).localizedFunctor
          L₁ L₂) := by
  classical
  let := N.inducedGradingDecomposition (𝒜 := 𝒜) (ind := ind) hι₀
  let s := N.inducedModuleToFinsupp
  let ε := N.generator hidem
  have hs : LinearMap.IsHomogeneous s (N.inducedGrading 𝒜 ind) (rowFiniteTotalGrading 𝒜 ind) 0 :=
    LinearMap.isHomogeneous_def.mpr fun n φ hφ ↦ (mem_rowFiniteTotalGrading_iff _ _).2 fun x ↦ by
      rw [add_zero, inducedModuleToFinsupp_apply]
      exact mem_inducedGrading_iff.1 hφ x
  have hε (x) : ε x ∈ N.inducedGrading 𝒜 ind (-ind x) := generator_mem_inducedGrading hidem hι₀ x
  have hsd := N.rowFiniteTwistedDifferential_inducedModuleToFinsupp (h := h) hN hι
  have hεs := N.linearCombination_generator_inducedModuleToFinsupp hidem
  have hεd (x) : Finsupp.linearCombination A ε ((N.toRowFiniteTwistingCocycle hN).m x) =
      N.inducedDifferential h.toIsNonUnitalDGAlgebra.isUngradedDGAlgebra hι (ε x) := by
    rw [← N.inducedModuleToFinsupp_inducedDifferential_generator (h := h) hN hι hidem, hεs]
  -- The idempotent `s ∘ ε` of the twisted module, as a continuation cocycle.
  let π : RowFiniteContinuationCocycle (N.toRowFiniteTwistingCocycle hN)
      (N.toRowFiniteTwistingCocycle hN) := .ofTotalGrading (s ∘ ε)
    (fun x ↦ by simpa only [add_zero, Function.comp_apply] using hs.map_mem (hε x)) fun x ↦ by
      rw [Function.comp_apply, hsd, ← hεd, Finsupp.apply_linearCombination]
  have hπ : π.ν = s ∘ ε := RowFiniteContinuationCocycle.ofTotalGrading_ν _ _ _
  let r := (N.boxTensorCochainFunctorRetract.{uR, uA, max uA uX, uM} h hN hι hidem hι₀).trans
    (.ofIso (N.boxCochainFunctorIso h hN))
  have hr : r.r ≫ r.i = π.continuationNatTrans h := by
    ext M : 2
    simp only [r, Retract.trans, Retract.ofIso, NatTrans.comp_app, boxCochainFunctorIso_hom_app,
      boxCochainFunctorIso_inv_app, boxTensorCochainFunctorRetract_i_app,
      boxTensorCochainFunctorRetract_r_app, RowFiniteContinuationCocycle.continuationNatTrans_app]
    exact boxCochainComplexIso_inv_comp_boxTensorCochainComplexRetract_comp_hom M.isDGRightModule
      hN hι hidem hι₀ π fun x y ↦ by
        rw [hπ, Function.comp_apply, inducedModuleToFinsupp_apply, coe_generator, Pi.single_apply,
          idMorphism_apply]
        simp only [eq_comm]
  exact nonempty_localizedFunctor_iso_derivedTensor_of_retract L₁ L₂
    (N.isDGLeftModule_inducedDifferential h hN hι)
    ((wellFounded_mem_support_toRowFiniteTwistingCocycle_iff N hN).2 hwf) hε hεd hs hsd hεs
    (boxTensorLocalizerMorphism h N hN hι hidem hι₀ hwf) r (congrFun hπ) hr

end DerivedTensor

end TypeDStructure

end TauCeti
