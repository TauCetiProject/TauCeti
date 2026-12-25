/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.RankOne
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.QuotientOfMap.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import TauCeti.AlgebraicGeometry.ProjectiveBundle.BasicOpen
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The universal quotient under the identification of `G(1, E)` with `P(E)`

Let `E` be a quasi-coherent module on a scheme `X`. The isomorphism `P(E) ≅ G(1, E)`
(`AlgebraicGeometry.Scheme.Modules.grassmannianOneIso`) is glued from the charts over the affine
opens of `X`. This file shows that it is the morphism classifying the tautological quotient
`π^* E ⟶ 𝒪(1)` on `P(E)`. It follows that a morphism `a : T ⟶ P(E)` corresponds to the point of
`G(1, E)` classifying the invertible quotient attached to `a`, and that `𝒪(1)` pulls back to the
universal quotient of `G(1, E)`, compatibly with the projections from the pullback of `E`.

The two morphisms `P(E) ⟶ G(1, E)` are compared on the standard opens `D₊(e)`, for `e` a section of
`E` over an affine open `U`. On `D₊(e)` the tautological section `τ(m)` is `(m / e) • τ(e)`, and
`τ(e)` is a basis of `𝒪(1)`. So the kernel of the tautological quotient is the point of the chart of
`G(1, Γ(E, U))` at `e` given by `m ↦ m / e`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.Hom.projectiveBundleTwistIso`: the isomorphism `a^* 𝒪(1) ≅ Q`
  when `a : T ⟶ P(E)` corresponds to the point of `G(1, E)` classifying `q : g^* E ⟶ Q`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianOneTwistIso`: the pullback of `𝒪(1)` along
  `G(1, E) ≅ P(E)` is the universal quotient of `G(1, E)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.grassmannianOneIso_inv_eq_grassmannianClassifyingHom`:
  `P(E) ≅ G(1, E)` is the morphism classifying the tautological quotient.
* `AlgebraicGeometry.Scheme.Modules.Hom.comp_grassmannianOneIso_inv`: its effect on points.
* `AlgebraicGeometry.Scheme.Modules.Hom.quotientOfMap_projectiveBundleTwistIso_hom` and
  `AlgebraicGeometry.Scheme.Modules.quotientOfMap_grassmannianOneTwistIso_hom`: the isomorphisms
  above are compatible with the projections from the pullback of `E`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits TensorProduct Module.Grassmannian TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.ProjectiveBundles HomogeneousLocalization

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]

private theorem comp_eq_SpecMap_comp {P P' Q T Z : Scheme.{u}} {A B C D : CommRingCat.{u}}
    (α : D ⟶ C) (θ : C ⟶ B) (σ : B ⟶ A) {w : Spec A ⟶ P} {a : Spec B ⟶ P'} {c : P' ⟶ P}
    {i : P ⟶ Z} {m : P' ⟶ Q} {t : Q ⟶ T} {γ : T ⟶ Z} {b : Spec C ⟶ Q} {d : Spec D ⟶ T}
    (h₁ : w = Spec.map σ ≫ a ≫ c) (h₂ : c ≫ i = m ≫ t ≫ γ) (h₃ : a ≫ m = Spec.map θ ≫ b)
    (h₄ : b ≫ t = Spec.map α ≫ d) : w ≫ i = Spec.map (α ≫ θ ≫ σ) ≫ d ≫ γ := by
  simp only [h₁, h₂, Category.assoc, Spec.map_comp, reassoc_of% h₃, reassoc_of% h₄]

/-- On `D₊(e)`, the isomorphism `P(E) ≅ G(1, E)` is the morphism to the chart of `G(1, Γ(E, U))` at
`e` given by `m ↦ m / e`. -/
private theorem exists_fromSpec_grassmannianOneIso_inv (U : X.AffineZariskiSite)
    (e : Γ(E, U.toOpens)) :
    ∃ κ : ChartAlgebra Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e) →+*
        Γ(projectiveBundle X E, projectiveBundle.basicOpen X E U.toOpens e),
      (projectiveBundle.isAffineOpen_basicOpen X E U e).fromSpec ≫ (grassmannianOneIso E).inv =
          Spec.map (CommRingCat.ofHom κ) ≫ chartι Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e) ≫
            grassmannianι E 1 ⟨U.toOpens, U.property⟩ ∧
        ∀ m, κ (ChartAlgebra.universalLinearMap _ (fun _ : Fin 1 ↦ e) m 0) •
          projectiveBundle.tautologicalSectionRes X E U.toOpens e e =
            projectiveBundle.tautologicalSectionRes X E U.toOpens e m := by
  obtain ⟨σ, hσ, hτ⟩ := projectiveBundle.exists_fromSpec_basicOpen X E U e
  obtain ⟨θ, hθ, hθm⟩ := Proj.exists_awayι_comp_map _
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (gradedSymmetricAlgebraSectionsGradedHomInv_rightInverse ⟨E, inferInstance⟩
        U.property).surjective) one_pos
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ e)
    (projectiveBundle.chartDegreeOne X E U e).property
    (gradedSymmetricAlgebraSectionsGradedHom_ι ⟨E, inferInstance⟩ U.property e)
  let α : CommRingCat.of (ChartAlgebra Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e)) ⟶ _ :=
    (ChartAlgebra.awayEquiv Γ(X, U.toOpens) e).toRingEquiv.toCommRingCatIso.hom
  refine ⟨(α ≫ CommRingCat.ofHom θ ≫ σ).hom, ?_, fun m ↦ ?_⟩
  · exact comp_eq_SpecMap_comp α (CommRingCat.ofHom θ) σ hσ
      ((chart_grassmannianOneIso_inv E ⟨U.toOpens, U.property⟩).trans
        (congrArg (· ≫ _) (projectiveBundle.sectionsProjIso_inv _ _)))
      hθ (awayι_toProjIso_inv Γ(X, U.toOpens) e)
  · rw [← hτ m]
    refine congrArg (· • _) ?_
    refine congrArg σ ((congrArg θ (ChartAlgebra.awayEquiv_universalLinearMap _ e m 0)).trans ?_)
    refine (hθm 1 _ _).trans ?_
    congr 1
    exact gradedSymmetricAlgebraSectionsGradedHom_ι ⟨E, inferInstance⟩ U.property m

/-- A ring map describing `P(E) ≅ G(1, E)` on `D₊(e)` restricts to the structure map on
`Γ(X, U)`. -/
private theorem comp_algebraMap_eq_appLE_of_fromSpec (U : X.AffineZariskiSite)
    (e : Γ(E, U.toOpens)) (hVU : projectiveBundle.basicOpen X E U.toOpens e ≤
      projectiveBundle.projection X E ⁻¹ᵁ U.toOpens)
    (κ : ChartAlgebra Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e) →+*
      Γ(projectiveBundle X E, projectiveBundle.basicOpen X E U.toOpens e))
    (hκ : (projectiveBundle.isAffineOpen_basicOpen X E U e).fromSpec ≫ (grassmannianOneIso E).inv =
      Spec.map (CommRingCat.ofHom κ) ≫ chartι Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e) ≫
        grassmannianι E 1 ⟨U.toOpens, U.property⟩) :
    κ.comp (algebraMap Γ(X, U.toOpens) _) =
      ((projectiveBundle.projection X E).appLE _ _ hVU).hom := by
  have h := congrArg (· ≫ grassmannianToBase E 1) hκ
  simp only [Category.assoc, grassmannianOneIso_inv_toBase, grassmannianι_toBase,
    chartι_toSpec_assoc] at h
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec _ U.property _ hVU, ← Spec.map_comp_assoc] at h
  have h' := Spec.map_injective ((cancel_mono _).1 h)
  exact (congrArg CommRingCat.Hom.hom h').symm

/-- Let `N = A ⊗ M` be a base change of `M` along `f : M → N`. If a linear map `φ` on `N` satisfies
`φ (f m) = c m 0 • t` for all `m`, then `φ` is the base change of `c` times `t`. -/
private theorem apply_equiv_eq_liftBaseChange_smul {R A M N P : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] [AddCommGroup P] [Module A P] {f : M →ₗ[R] N} (hf : IsBaseChange A f)
    (φ : N →ₗ[A] P) (t : P) (c : M →ₗ[R] Fin 1 → A) (hc : ∀ m, φ (f m) = c m 0 • t)
    (x : A ⊗[R] M) : φ (hf.equiv x) = c.liftBaseChange A x 0 • t := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy, Pi.add_apply, add_smul]
  | tmul a m =>
    rw [IsBaseChange.equiv_tmul, LinearMap.map_smul, hc, LinearMap.liftBaseChange_tmul,
      Pi.smul_apply, smul_assoc]

/-- **The isomorphism `P(E) ≅ G(1, E)` classifies the tautological quotient `π^* E ⟶ 𝒪(1)`.** -/
theorem grassmannianOneIso_inv_eq_grassmannianClassifyingHom :
    (grassmannianOneIso E).inv = Hom.grassmannianClassifyingHom (k := 1)
      (Q := (InvertibleSheaf.toFiniteLocallyFree _).obj (projectiveBundle.twistingSheaf X E 1))
      (projectiveBundle.universalQuotient X E)
      (InvertibleSheaf.rank_toFiniteLocallyFree_apply _) := by
  -- Reduce to the standard opens `D₊(e)`, where the left-hand side is given by a ring map `κ` with
  -- `κ(m / e) • τ(e) = τ(m)`.
  refine Scheme.hom_ext_of_isOpenCover_fromSpec
    (projectiveBundle.isOpenCover_affineBasicOpen X E) fun ⟨U, e⟩ ↦ ?_
  obtain ⟨κ, hκ, hκm⟩ := exists_fromSpec_grassmannianOneIso_inv E U e
  have hVU := projectiveBundle.basicOpen_le X E U.toOpens e
  refine hκ.trans ((Hom.fromSpec_grassmannianClassifyingHom _ _
    (W := ⟨U.toOpens, U.property⟩) (V := ⟨_, projectiveBundle.isAffineOpen_basicOpen X E U e⟩)
    hVU).trans ?_).symm
  -- `Γ(X, U)` acts on sections over `D₊(e)` through the projection, and `κ` is linear over it.
  let := ((projectiveBundle.projection X E).appLE _ _ hVU).hom.toAlgebra
  let := Module.compHom Γ((pullback (projectiveBundle.projection X E)).obj E,
    projectiveBundle.basicOpen X E U.toOpens e)
    ((projectiveBundle.projection X E).appLE _ _ hVU).hom
  have := IsScalarTower.of_compHom Γ(X, U.toOpens)
    Γ(projectiveBundle X E, projectiveBundle.basicOpen X E U.toOpens e)
    Γ((pullback (projectiveBundle.projection X E)).obj E,
      projectiveBundle.basicOpen X E U.toOpens e)
  have hκa := comp_algebraMap_eq_appLE_of_fromSpec E U e hVU κ hκ
  let κ' : ChartAlgebra Γ(X, U.toOpens) (fun _ : Fin 1 ↦ e) →ₐ[Γ(X, U.toOpens)]
      Γ(projectiveBundle X E, projectiveBundle.basicOpen X E U.toOpens e) :=
    { κ with commutes' := RingHom.congr_fun hκa }
  -- Both sides are now points of the Grassmannian of `Γ(E, U)`; the left-hand side is the point of
  -- the chart at `e` given by `κ'`.
  refine Eq.trans ?_ ((congrArg (· ≫ _) (toSchemeHom_chartHomEquiv (fun _ : Fin 1 ↦ e) κ')).trans
    (Category.assoc _ _ _))
  refine congrArg (toSchemeHom · ≫ _) ?_
  rw [IsBaseChange.grassmannianEquiv_self_baseChange]
  -- Compare the kernels defining the two points. The tautological quotient is `κ'` times `τ(e)`,
  -- and `τ(e)` is a basis of `𝒪(1)` on `D₊(e)`.
  ext x
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, Hom.toSubmodule_grassmannianQuotientPoint,
    toSubmodule_chartHomEquiv_apply]
  refine (Submodule.mem_map_equiv _).trans ?_
  rw [LinearEquiv.symm_symm, LinearMap.mem_ker, LinearMap.mem_ker, funext_iff, Fin.forall_fin_one]
  refine (Eq.congr_left (apply_equiv_eq_liftBaseChange_smul _ _
    (projectiveBundle.tautologicalSectionRes X E U.toOpens e e)
    (κ'.toLinearMap.compLeft (Fin 1) ∘ₗ ChartAlgebra.universalLinearMap Γ(X, U.toOpens) _)
    (fun m ↦ ?_) x)).trans
    (projectiveBundle.smul_tautologicalSectionRes_eq_zero_iff X E U.toOpens e _)
  rw [LinearMap.coe_toLinearMapOfCompHom, Hom.appₗ_apply,
    ← projectiveBundle.tautologicalSectionRes_eq_app_pullbackSectionsLE]
  exact (hκm m).symm

section Classifying

variable {E} {T : Scheme.{u}} {g : T ⟶ X} {Q : FiniteLocallyFreeSheaf T}
  (q : (pullback g).obj E ⟶ Q.obj) [Epi q] (hk : ∀ x, Q.rank x = 1)
  (a : T ⟶ projectiveBundle X E)

/-- **`P(E) ≅ G(1, E)` on points.** Let `a : T ⟶ P(E)` be a morphism over `g : T ⟶ X`, and let
`q : g^* E ⟶ Q` be the invertible quotient `g^* E ⟶ a^* 𝒪(1)` attached to `a`, followed by an
isomorphism `e : a^* 𝒪(1) ≅ Q`. Then `P(E) ≅ G(1, E)` sends `a` to the point classifying `q`. -/
theorem Hom.comp_grassmannianOneIso_inv (ha : a ≫ projectiveBundle.projection X E = g)
    (e : (pullback a).obj (projectiveBundle.twistingSheaf X E 1).obj ≅ Q.obj)
    (h : projectiveBundle.quotientOfMap ⟨E, inferInstance⟩ ha ≫ e.hom = q) :
    a ≫ (grassmannianOneIso E).inv = q.grassmannianClassifyingHom hk := by
  subst ha
  rw [grassmannianOneIso_inv_eq_grassmannianClassifyingHom]
  refine Hom.comp_grassmannianClassifyingHom _ _ a rfl q hk e ?_
  rw [← h, projectiveBundle.quotientOfMap_refl, pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp, Category.assoc]

variable (h : a ≫ (grassmannianOneIso E).inv = q.grassmannianClassifyingHom hk)

include h in
/-- A morphism to `P(E)` corresponding to the point of `G(1, E)` classifying a quotient of `g^* E`
lies over `g`. -/
theorem Hom.comp_projection_of_comp_grassmannianOneIso_inv :
    a ≫ projectiveBundle.projection X E = g := by
  rw [← grassmannianOneIso_inv_toBase, reassoc_of% h, q.grassmannianClassifyingHom_toBase]

/-- The invertible quotient of `g^* E` attached to `a : T ⟶ P(E)`, with target a finite locally
free sheaf. -/
private def quotientOfMapFiniteLocallyFree (ha : a ≫ projectiveBundle.projection X E = g) :
    (pullback g).obj E ⟶ ((InvertibleSheaf.toFiniteLocallyFree T).obj
      (projectiveBundle.quotientLine ⟨E, inferInstance⟩ a)).obj :=
  projectiveBundle.quotientOfMap ⟨E, inferInstance⟩ ha ≫
    eqToHom (InvertibleSheaf.pullback_obj_obj _ _).symm

private instance (ha : a ≫ projectiveBundle.projection X E = g) :
    Epi (quotientOfMapFiniteLocallyFree a ha) := by
  rw [quotientOfMapFiniteLocallyFree]
  exact epi_comp _ _

private theorem quotientOfMapFiniteLocallyFree_def
    (ha : a ≫ projectiveBundle.projection X E = g) :
    quotientOfMapFiniteLocallyFree a ha =
      projectiveBundle.quotientOfMap ⟨E, inferInstance⟩ ha ≫
        (eqToIso (InvertibleSheaf.pullback_obj_obj _ _).symm).hom := by
  rw [quotientOfMapFiniteLocallyFree, eqToIso.hom]

/-- Every `a : T ⟶ P(E)` corresponds to the point of `G(1, E)` classifying the invertible quotient
attached to `a`. -/
private theorem comp_grassmannianOneIso_inv_eq_quotientOfMapFiniteLocallyFree
    (ha : a ≫ projectiveBundle.projection X E = g) :
    a ≫ (grassmannianOneIso E).inv =
      (quotientOfMapFiniteLocallyFree a ha).grassmannianClassifyingHom
        (InvertibleSheaf.rank_toFiniteLocallyFree_apply _) :=
  Hom.comp_grassmannianOneIso_inv _ _ a ha _ (quotientOfMapFiniteLocallyFree_def a ha).symm

/-- The quotient classified by the point of `G(1, E)` corresponding to `a : T ⟶ P(E)` is
`a^* 𝒪(1)`. -/
private def classifiedQuotientIsoTwist (ha : a ≫ projectiveBundle.projection X E = g) :
    (g.grassmannianClassifiedQuotient (a ≫ (grassmannianOneIso E).inv)
      (by rw [Category.assoc, grassmannianOneIso_inv_toBase, ha])).obj ≅
      (pullback a).obj (projectiveBundle.twistingSheaf X E 1).obj :=
  Hom.grassmannianClassifiedQuotientIsoOfEq (quotientOfMapFiniteLocallyFree a ha)
      (InvertibleSheaf.rank_toFiniteLocallyFree_apply _) _ _
      (comp_grassmannianOneIso_inv_eq_quotientOfMapFiniteLocallyFree a ha) ≪≫
    (eqToIso (InvertibleSheaf.pullback_obj_obj _ _).symm).symm

private theorem quotientOfMap_classifiedQuotientIsoTwist_inv
    (ha : a ≫ projectiveBundle.projection X E = g) :
    projectiveBundle.quotientOfMap ⟨E, inferInstance⟩ ha ≫ (classifiedQuotientIsoTwist a ha).inv =
      g.grassmannianClassifiedQuotientπ (a ≫ (grassmannianOneIso E).inv)
        (by rw [Category.assoc, grassmannianOneIso_inv_toBase, ha]) := by
  have h := Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom
    (quotientOfMapFiniteLocallyFree a ha) (InvertibleSheaf.rank_toFiniteLocallyFree_apply _)
    (a ≫ (grassmannianOneIso E).inv)
    (by rw [Category.assoc, grassmannianOneIso_inv_toBase, ha])
    (comp_grassmannianOneIso_inv_eq_quotientOfMapFiniteLocallyFree a ha)
  rw [Iso.comp_inv_eq, classifiedQuotientIsoTwist, Iso.trans_hom, reassoc_of% h,
    quotientOfMapFiniteLocallyFree_def, Category.assoc, Iso.symm_hom, Iso.hom_inv_id,
    Category.comp_id]

/-- **The point classifying `q` pulls `𝒪(1)` back to the target of `q`.** Let `a : T ⟶ P(E)`
correspond, under `P(E) ≅ G(1, E)`, to the point classifying an invertible quotient `q : g^* E ⟶ Q`.
Then `a^* 𝒪(1)` is `Q`, compatibly with the projections from `g^* E`
(`AlgebraicGeometry.Scheme.Modules.Hom.quotientOfMap_projectiveBundleTwistIso_hom`). -/
def Hom.projectiveBundleTwistIso :
    (pullback a).obj (projectiveBundle.twistingSheaf X E 1).obj ≅ Q.obj :=
  (classifiedQuotientIsoTwist a
      (q.comp_projection_of_comp_grassmannianOneIso_inv hk a h)).symm ≪≫
    q.grassmannianClassifiedQuotientIsoOfEq hk _ _ h

/-- The isomorphism `a^* 𝒪(1) ≅ Q` carries the invertible quotient `g^* E ⟶ a^* 𝒪(1)` attached to
`a` to `q`. -/
@[reassoc (attr := simp)]
theorem Hom.quotientOfMap_projectiveBundleTwistIso_hom :
    projectiveBundle.quotientOfMap ⟨E, inferInstance⟩
        (q.comp_projection_of_comp_grassmannianOneIso_inv hk a h) ≫
        (q.projectiveBundleTwistIso hk a h).hom = q := by
  rw [Hom.projectiveBundleTwistIso, Iso.trans_hom, Iso.symm_hom,
    reassoc_of% quotientOfMap_classifiedQuotientIsoTwist_inv a,
    Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIsoOfEq_hom]

end Classifying

/-- **The pullback of `𝒪(1)` to `G(1, E)` is the universal quotient**, compatibly with the
projections (`quotientOfMap_grassmannianOneTwistIso_hom`). -/
def grassmannianOneTwistIso :
    (pullback (grassmannianOneIso E).hom).obj (projectiveBundle.twistingSheaf X E 1).obj ≅
      (grassmannianUniversalQuotient E 1).obj :=
  (grassmannianUniversalQuotientπ E 1).projectiveBundleTwistIso
    (rank_grassmannianUniversalQuotient E 1) (grassmannianOneIso E).hom
    (by rw [Iso.hom_inv_id, grassmannianClassifyingHom_grassmannianUniversalQuotientπ])

/-- The isomorphism of `grassmannianOneTwistIso` carries the pullback of the tautological quotient
of `P(E)` to the universal quotient map of `G(1, E)`. -/
@[reassoc (attr := simp)]
theorem quotientOfMap_grassmannianOneTwistIso_hom :
    projectiveBundle.quotientOfMap ⟨E, inferInstance⟩ (grassmannianOneIso_hom_projection E) ≫
      (grassmannianOneTwistIso E).hom = grassmannianUniversalQuotientπ E 1 :=
  Hom.quotientOfMap_projectiveBundleTwistIso_hom _ _ _ _

end AlgebraicGeometry.Scheme.Modules
