/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.Algebra.Homology.Embedding.Extend
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.GlobalSections
import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Ordered
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Id
import TauCeti.LinearAlgebra.Dual.KernelBaseChange

/-!
# Global sections of a flat family are corepresentable

Let `X` be a scheme over a Noetherian ring `R` and `M` a quasi-coherent sheaf on `X`, flat over `R`
and with finite cohomology. The formation of `H⁰(X, M)` need not commute with base change, but the
functor `A ↦ H⁰(X ×_R A, M_A)` on `R`-algebras is corepresented by a finite `R`-module `Q`: there
are isomorphisms `Hom_R(Q, A) ≃ H⁰(X ×_R A, M_A)`, natural in the `R`-algebra `A`
(`TauCeti.AlgebraicGeometry.exists_finite_linearEquiv_cohomology_zero_pullback`). A map `A → B` of
`R`-algebras acts on the left by composition, and on the right by pullback of cohomology along
`X ×_R B ⟶ X ×_R A`. If `Q` is projective, then `H⁰(X, M)` is the dual of `Q` and its formation
commutes with all base changes.

The module `Q` need not be projective, and `R` may have nilpotents. This makes it possible to give
a scheme structure to the loci in `Spec R` cut out by conditions on the sections of `M`, through
ideals attached to `Q` such as its annihilator.

The proof takes a map `P → K` from a complex of finite projective modules to the Čech complex of
`M`, which is a quasi-isomorphism after every extension of scalars. Then `H⁰(X ×_R A, M_A)` is the
kernel of `A ⊗ K⁰ → A ⊗ K¹`
(`TauCeti.AlgebraicGeometry.cohomologyZeroPullbackEquivKer`), hence that of `A ⊗ P⁰ → A ⊗ P¹`, and
the latter is `Hom_R(Q, A)` for `Q` the cokernel of the dual of `P⁰ → P¹`
(`LinearMap.kerBaseChangeEquivHomDualCokernel`). Each step is natural in `A`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique* III, 7.7.6 and 7.8.
* D. Mumford, *Abelian Varieties*, §5 and §10.
-/

public section

open CategoryTheory Limits AlgebraicGeometry ComplexShape TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

section Kernel

variable {R : Type u} [CommRing R] {P : CochainComplex (ModuleCat.{u} R) ℤ} [P.IsStrictlyGE 0]
  {K : CochainComplex (ModuleCat.{u} R) ℕ} (χ : P ⟶ K.extend embeddingUpNat)

/-- The degree-zero component of a map from a complex indexed by the integers to the extension by
zero of a complex `K` indexed by the natural numbers. -/
private noncomputable def zeroComponent : P.X 0 →ₗ[R] K.X 0 :=
  (χ.f 0 ≫ (K.extendXIso embeddingUpNat (embeddingUpNat_f 0)).hom).hom

/-- The comparison of `extendScalars` with the tensor product carries the extension of scalars of a
morphism `φ` to its base change. -/
private theorem baseChange_apply_extendScalarsAlgebraMapIso {A : Type u} [CommRing A] [Algebra R A]
    {M N : ModuleCat.{u} R} (φ : M ⟶ N) (z : (ModuleCat.extendScalars (algebraMap R A)).obj M) :
    φ.hom.baseChange A ((ModuleCat.extendScalarsAlgebraMapIso (S := A) M).hom z) =
      (ModuleCat.extendScalarsAlgebraMapIso (S := A) N).hom
        ((ModuleCat.extendScalars (algebraMap R A)).map φ z) :=
  (ConcreteCategory.congr_hom (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality φ) z).symm

/-- If `P` is nonnegative and `χ` is a quasi-isomorphism in degree zero after extension of scalars
to `A`, it induces a bijection on the kernels of the base changes to `A` of the first
differentials. -/
private theorem bijOn_ker_baseChange (A : Type u) [CommRing A] [Algebra R A]
    [QuasiIsoAt (((ModuleCat.extendScalars (algebraMap R A)).mapHomologicalComplex (.up ℤ)).map χ)
      0] :
    Set.BijOn ((zeroComponent χ).baseChange A) (LinearMap.ker ((P.d 0 1).hom.baseChange A))
      (LinearMap.ker ((K.d 0 1).hom.baseChange A)) := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R A)
  let L : CochainComplex (ModuleCat.{u} R) ℤ := K.extend embeddingUpNat
  let i (N : ModuleCat.{u} R) := (ModuleCat.extendScalarsAlgebraMapIso (S := A) N).toLinearEquiv
  let e₀ := K.extendXIso embeddingUpNat (embeddingUpNat_f 0)
  let e₁ := K.extendXIso embeddingUpNat (embeddingUpNat_f 1)
  have hP : P.d (-1) 0 = 0 := (P.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src _ _
  have hL : L.d (-1) 0 = 0 := (L.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src _ _
  have hd : L.d 0 1 ≫ e₁.hom = e₀.hom ≫ K.d 0 1 :=
    K.extend_d_comp_extendXIso_hom embeddingUpNat (embeddingUpNat_f 0) (embeddingUpNat_f 1)
  have h := HomologicalComplex.bijOn_ker_of_quasiIsoAt (i := -1) (j := 0) (k := 1) _
    (by simp) (by simp) ((F.mapHomologicalComplex (.up ℤ)).map χ)
    (by rw [Functor.mapHomologicalComplex_obj_d, hP, F.map_zero])
    (by rw [Functor.mapHomologicalComplex_obj_d, hL, F.map_zero])
  -- Identify `extendScalars` with the tensor product, and `L` with `K` in degrees zero and one.
  let β := (F.mapIso e₀).toLinearEquiv ≪≫ₗ i (K.X 0)
  have h₁ : Set.BijOn (i (P.X 0)).symm (LinearMap.ker ((P.d 0 1).hom.baseChange A))
      (LinearMap.ker (F.map (P.d 0 1)).hom) := by
    refine (i (P.X 0)).symm.toEquiv.bijOn fun w ↦ ?_
    obtain ⟨z, rfl⟩ := (i (P.X 0)).surjective w
    refine Iff.trans ?_ (Eq.congr_left (baseChange_apply_extendScalarsAlgebraMapIso _ z)).symm
    exact (iff_of_eq (congrArg (· ∈ LinearMap.ker (F.map (P.d 0 1)).hom)
      ((i (P.X 0)).symm_apply_apply z))).trans (LinearEquiv.map_eq_zero_iff (i (P.X 1))).symm
  have h₂ : Set.BijOn β (LinearMap.ker (F.map (L.d 0 1)).hom)
      (LinearMap.ker ((K.d 0 1).hom.baseChange A)) := by
    refine β.toEquiv.bijOn fun z ↦ ?_
    have hz : F.map (K.d 0 1) (F.map e₀.hom z) = F.map e₁.hom (F.map (L.d 0 1) z) :=
      ConcreteCategory.congr_hom ((F.map_comp _ _).symm.trans <| (F.congr_map hd.symm).trans
        (F.map_comp _ _)) z
    refine (Eq.congr_left (baseChange_apply_extendScalarsAlgebraMapIso _ (F.map e₀.hom z))).trans ?_
    refine (LinearEquiv.map_eq_zero_iff (i (K.X 1))).trans ((Eq.congr_left hz).trans ?_)
    exact LinearEquiv.map_eq_zero_iff (F.mapIso e₁).toLinearEquiv
  refine (h₂.comp (h.comp h₁)).congr fun w _ ↦ ?_
  obtain ⟨z, rfl⟩ := (i (P.X 0)).surjective w
  refine Eq.trans ?_ (baseChange_apply_extendScalarsAlgebraMapIso (χ.f 0 ≫ e₀.hom) z).symm
  refine congrArg (i (K.X 0)) (((congrArg _ (congrArg _ ((i (P.X 0)).symm_apply_apply z))).trans
    (ConcreteCategory.congr_hom (F.map_comp (χ.f 0) e₀.hom) z).symm))

end Kernel

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] (M : X.Modules)

/-- Families of isomorphisms `Hom_R(Q, A) ≃ H⁰(Y, g^* M)`, indexed by the base changes
`g : Y = X ×_R A ⟶ X` of `X` to `R`-algebras `A`. -/
private abbrev SectionsFamily (Q : Type u) [AddCommGroup Q] [Module R Q] : Type (u + 1) :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))] (g : Y ⟶ X),
    IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) →
    ((Q →ₗ[R] A) ≃ₗ[A] Cohomology ((Scheme.Modules.pullback g).obj M) 0)

/-- A family of isomorphisms `Hom_R(Q, A) ≃ H⁰(Y, g^* M)` is natural if, for every map `f : A → B`
of `R`-algebras and the corresponding morphism `h` between the base changes of `X`, it carries
composition with `f` to pullback of cohomology along `h`. -/
private def IsNaturalFamily {M : X.Modules} {Q : Type u} [AddCommGroup Q] [Module R Q]
    (e : SectionsFamily (R := R) M Q) : Prop :=
  ∀ (A B : Type u) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (Y Z : Scheme.{u}) [Y.Over (Spec (.of A))] [Z.Over (Spec (.of B))] (h : Z ⟶ Y) (g : Y ⟶ X)
    (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (H' : IsPullback (h ≫ g) (Z ↘ Spec (.of B)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))),
    h ≫ (Y ↘ Spec (.of A)) = (Z ↘ Spec (.of B)) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) →
    ∀ φ : Q →ₗ[R] A, cohomologyMap ((pullbackComp h g).hom.app M) 0
      (h.cohomologyPullback _ 0 (e A Y g H φ)) = e B Z (h ≫ g) H' (f.toLinearMap ∘ₗ φ)

section

variable [IsNoetherianRing R] [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  [M.IsQuasicoherent]

/-- The global sections of the base changes of `M` are `Hom_R(Q, A)`, naturally in the `R`-algebra
`A`, for a finite module `Q`. -/
private theorem exists_isNaturalFamily (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module R Q) (e : SectionsFamily (R := R) M Q),
      Module.Finite R Q ∧ IsNaturalFamily e := by
  obtain ⟨ι, _, _, U, hU, hcover⟩ := X.exists_finite_linearOrder_cover_isAffineOpen_inf
  obtain ⟨P, ψ, hP₀, -, hP, -, hψ, -⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hcover hM hfin
  have (i : ℤ) : Module.Finite R (P.X i) := (hP i).1
  have (i : ℤ) : Module.Projective R (P.X i) := (hP i).2
  let θ := orderedCechComplexToExtend R U M
  have hθ := homotopyEquivalences_orderedCechComplexToExtend R U M
  let χ := ψ ≫ θ
  have hχ (A : Type u) [CommRing A] [Algebra R A] :
      Set.BijOn ((zeroComponent χ).baseChange A) (LinearMap.ker ((P.d 0 1).hom.baseChange A))
        (LinearMap.ker ((((cechComplexFunctor U).obj
          ((sectionsBasePresheafFunctor R).obj M)).d 0 1).hom.baseChange A)) := by
    have := hψ A (algebraMap R A)
    have : QuasiIso (((ModuleCat.extendScalars (algebraMap R A)).mapHomologicalComplex
        (.up ℤ)).map θ) := homotopyEquivalences_le_quasiIso _ _ _
      ((ModuleCat.extendScalars (algebraMap R A)).homotopyEquivalences_mapHomologicalComplex_map
        θ hθ)
    have : QuasiIso (((ModuleCat.extendScalars (algebraMap R A)).mapHomologicalComplex
        (.up ℤ)).map χ) := by
      rw [Functor.map_comp]
      infer_instance
    exact bijOn_ker_baseChange χ A
  -- `H⁰(Y, g^* M) ≃ ker (A ⊗ K⁰ → A ⊗ K¹) ≃ ker (A ⊗ P⁰ → A ⊗ P¹) ≃ Hom_R(Q, A)`.
  let κ (A : Type u) [CommRing A] [Algebra R A] :=
    LinearEquiv.ofBijective (((zeroComponent χ).baseChange A).restrict (hχ A).mapsTo)
      (hχ A).bijective
  refine ⟨_, inferInstance, inferInstance, fun A _ _ Y _ g H ↦
    ((P.d 0 1).hom.kerBaseChangeEquivHomDualCokernel A).symm ≪≫ₗ κ A ≪≫ₗ
      (cohomologyZeroPullbackEquivKer H U M hU hcover).symm, inferInstance, ?_⟩
  intro A B _ _ _ _ f Y Z _ _ h g H H' hh φ
  obtain ⟨x, rfl⟩ := ((P.d 0 1).hom.kerBaseChangeEquivHomDualCokernel A).surjective φ
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.eq_symm_apply]
  have hx : f.toLinearMap.rTensor _ (x : A ⊗[R] P.X 0) ∈
      LinearMap.ker ((P.d 0 1).hom.baseChange B) :=
    LinearMap.mem_ker.2 <| (LinearMap.rTensor_baseChange f _ _).symm.trans <| by
      rw [LinearMap.mem_ker.1 x.property, _root_.map_zero]
  rw [← LinearMap.kerBaseChangeEquivHomDualCokernel_rTensor _ f x ⟨_, hx⟩ rfl,
    LinearEquiv.symm_apply_apply]
  refine Subtype.ext ((cohomologyZeroPullbackEquivKer_cohomologyPullback H U M hU hcover f hh H'
    _).trans ?_)
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.rTensor_baseChange f _ (zeroComponent χ)

end

/-- For a natural family `e`, the isomorphism `Hom_R(Q, R) ≃ H⁰(X, M)` given by the trivial base
change `𝟙 X` turns the canonical base change maps into composition with `R → A`. -/
private theorem IsNaturalFamily.exists_linearEquiv_cohomologyBaseChange_eq {Q : Type u}
    [AddCommGroup Q] [Module R Q] {e : SectionsFamily (R := R) M Q} (he : IsNaturalFamily e) :
    ∃ e₀ : (Q →ₗ[R] R) ≃ₗ[R] Cohomology M 0,
      ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R A)))) (φ : Q →ₗ[R] R),
        cohomologyBaseChange H.toCommSq M 0 (1 ⊗ₜ e₀ φ) =
          e A Y g H (Algebra.linearMap R A ∘ₗ φ) := by
  have H₀ : IsPullback (𝟙 X) (X ↘ Spec (.of R)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  let i := cohomologyBaseLinearEquivOfIso R ((pullbackId X).app M) 0
  refine ⟨e R X (𝟙 X) H₀ ≪≫ₗ i, fun A _ _ Y _ g H φ ↦ ?_⟩
  have h₀ : (𝟙 X : X ⟶ X).cohomologyPullback M 0 ((e R X (𝟙 X) H₀ ≪≫ₗ i) φ) =
      e R X (𝟙 X) H₀ φ :=
    (Scheme.Hom.cohomologyPullback_id_apply X M 0 _).trans <|
      ((congrFun (coe_cohomologyMapBaseLinear R X _ 0) _).symm.trans
        (cohomologyBaseLinearEquivOfIso_symm_apply R _ 0 _).symm).trans (i.symm_apply_apply _)
  -- `g` is the composite `g ≫ 𝟙 X`, so naturality for `R → A` applies.
  have key (g' : Y ⟶ X) (hg : g ≫ 𝟙 X = g') (H' : IsPullback g' (Y ↘ Spec (.of A))
      (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
      g'.cohomologyPullback M 0 ((e R X (𝟙 X) H₀ ≪≫ₗ i) φ) =
        e A Y g' H' (Algebra.linearMap R A ∘ₗ φ) := by
    subst hg
    rw [← Scheme.Hom.cohomologyPullback_comp_apply, h₀]
    exact he R A (Algebra.ofId R A) X Y g (𝟙 X) H₀ H' H.w φ
  rw [cohomologyBaseChange_tmul, one_smul]
  exact key g (Category.comp_id g) H

/-- If the canonical base change map is composition `Hom_R(Q, R) → Hom_R(Q, A)` with `R → A`, for a
finite projective module `Q`, it is bijective. -/
private theorem bijective_cohomologyBaseChange_of_projective {A : Type u} [CommRing A]
    [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))] {g : Y ⟶ X}
    (H : CommSq g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))) {Q : Type u} [AddCommGroup Q] [Module R Q]
    [Module.Finite R Q] [Module.Projective R Q] (e₀ : (Q →ₗ[R] R) ≃ₗ[R] Cohomology M 0)
    (e : (Q →ₗ[R] A) ≃ₗ[A] Cohomology ((Scheme.Modules.pullback g).obj M) 0)
    (he : ∀ φ, cohomologyBaseChange H M 0 (1 ⊗ₜ e₀ φ) = e (Algebra.linearMap R A ∘ₗ φ)) :
    Function.Bijective (cohomologyBaseChange H M 0) := by
  -- For projective `Q`, the forms on `Q` base change to the linear maps `Q → A`.
  have hcomp : cohomologyBaseChange H M 0 ∘ₗ (e₀.baseChange R A _ _).toLinearMap =
      (TauCeti.Module.Dual.baseChangeLinearMapEquiv ≪≫ₗ e).toLinearMap := by
    refine LinearMap.ext_one_tmul fun φ ↦ (he φ).trans (congrArg e ?_)
    ext x
    simp
  have hbij := LinearEquiv.bijective (TauCeti.Module.Dual.baseChangeLinearMapEquiv ≪≫ₗ e)
  rw [← LinearEquiv.coe_toLinearMap, ← hcomp, LinearMap.coe_comp] at hbij
  exact (Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)).1 hbij

section

variable [IsNoetherianRing R] [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  [M.IsQuasicoherent]

/-- **Global sections of a flat family are corepresentable** (EGA III, 7.7.6). Let `R` be a
Noetherian ring, `X` a quasi-compact scheme over `R` with affine diagonal and `M` a quasi-coherent
sheaf on `X` with stalks flat over `R` and finitely generated cohomology. There are a finite
`R`-module `Q`, an isomorphism `e₀ : Hom_R(Q, R) ≃ H⁰(X, M)` and, for every `R`-algebra `A` and base
change `g : Y = X ×_R A ⟶ X`, an isomorphism `e : Hom_R(Q, A) ≃ H⁰(Y, g^* M)`, such that:

* the isomorphisms `e` are natural in `A`: for a map `f : A → B` of `R`-algebras and the
  corresponding morphism `h : Z = X ×_R B ⟶ Y`, pullback of classes along `h`, followed by the
  identification of `h^* g^* M` with `(h ≫ g)^* M`, becomes composition with `f`;
* the canonical map `A ⊗ H⁰(X, M) ⟶ H⁰(Y, g^* M)` sends `1 ⊗ e₀ φ` to the class of the composite
  of `φ` with `R → A`;
* if `Q` is projective, this canonical map is bijective for every base change. -/
theorem exists_finite_linearEquiv_cohomology_zero_pullback
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module R Q)
      (e₀ : (Q →ₗ[R] R) ≃ₗ[R] Cohomology M 0)
      (e : ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        (g : Y ⟶ X), IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R A))) →
        ((Q →ₗ[R] A) ≃ₗ[A] Cohomology ((Scheme.Modules.pullback g).obj M) 0)),
      Module.Finite R Q ∧
      (∀ (A B : Type u) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
        (Y Z : Scheme.{u}) [Y.Over (Spec (.of A))] [Z.Over (Spec (.of B))] (h : Z ⟶ Y) (g : Y ⟶ X)
        (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R A))))
        (H' : IsPullback (h ≫ g) (Z ↘ Spec (.of B)) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R B)))),
        h ≫ (Y ↘ Spec (.of A)) = (Z ↘ Spec (.of B)) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) →
        ∀ φ : Q →ₗ[R] A, cohomologyMap ((pullbackComp h g).hom.app M) 0
          (h.cohomologyPullback _ 0 (e A Y g H φ)) = e B Z (h ≫ g) H' (f.toLinearMap ∘ₗ φ)) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R A)))),
        (∀ φ, cohomologyBaseChange H.toCommSq M 0 (1 ⊗ₜ e₀ φ) =
          e A Y g H (Algebra.linearMap R A ∘ₗ φ)) ∧
        (Module.Projective R Q → Function.Bijective (cohomologyBaseChange H.toCommSq M 0)) := by
  obtain ⟨Q, _, _, e, _, he⟩ := exists_isNaturalFamily M hM hfin
  obtain ⟨e₀, he₀⟩ := he.exists_linearEquiv_cohomologyBaseChange_eq
  exact ⟨Q, _, _, e₀, e, inferInstance, he, fun A _ _ Y _ g H ↦ ⟨he₀ A Y g H, fun _ ↦
    bijective_cohomologyBaseChange_of_projective M H.toCommSq e₀ (e A Y g H) (he₀ A Y g H)⟩⟩

end

end TauCeti.AlgebraicGeometry
