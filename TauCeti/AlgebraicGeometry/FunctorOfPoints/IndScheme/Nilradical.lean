/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.IndScheme.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import Mathlib.RingTheory.AdjoinRoot
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The functor of nilpotent elements is an ind-projective ind-scheme

Let `R` be a commutative ring. The functor `A ↦ nilradical A` on commutative `R`-algebras, that is
the subfunctor `TauCeti.FunctorOfPoints.nilpotentSubfunctor R` of the affine line, is the formal
completion of the affine line over `R` along its zero section. It is the increasing union of the
subfunctors `A ↦ {x | x ^ N = 0}`, and the `N`-th of these is represented by `Spec R[X]/(X ^ N)`,
which is finite, hence projective, over `R`. As the inclusions are induced by the closed immersions
`Spec R[X]/(X ^ N) ⟶ Spec R[X]/(X ^ (N + 1))`, the functor is an ind-projective ind-scheme.
It takes the value `0` on every reduced algebra, so nonreduced test algebras are needed to see it.

## Main declarations

* `TauCeti.FunctorOfPoints.powEqZeroSubfunctor`: the subfunctor `A ↦ {x | x ^ N = 0}`.
* `TauCeti.FunctorOfPoints.powEqZeroSubfunctorIso`: this subfunctor is represented by the algebra
  `R[X]/(X ^ N)`, a point `φ` corresponding to the image of the class of `X`
  (`TauCeti.FunctorOfPoints.coe_powEqZeroSubfunctorIso_hom_app_apply`), and the reduction maps
  `R[X]/(X ^ N) → R[X]/(X ^ M)` induce the inclusions
  (`TauCeti.FunctorOfPoints.yoneda_map_algHomOfDvd_comp_powEqZeroSubfunctorIso_hom`).
* `TauCeti.FunctorOfPoints.isIndProjectiveIndScheme_nilpotentSubfunctor`: the functor of nilpotent
  elements is an ind-projective ind-scheme.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Polynomial TauCeti.CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

variable (R) in
/-- The subfunctor `A ↦ {x | x ^ N = 0}` of the functor of nilpotent elements. -/
def powEqZeroSubfunctor (N : ℕ) : Subfunctor (nilpotentSubfunctor R).toFunctor where
  obj A := {x : {a : A.unop.unop // a ∈ (nilpotentSubfunctor R).obj A} | x.val ^ N = 0}
  map φ _ hx := (map_pow φ.unop.unop.hom _ N).symm.trans <|
    (congrArg φ.unop.unop.hom hx).trans (map_zero _)

/-- A nilpotent element `x` lies in the `N`-th subfunctor iff `x ^ N = 0`. -/
@[simp]
theorem mem_powEqZeroSubfunctor_obj_iff {N : ℕ} {A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ}
    {x : {a : A.unop.unop // a ∈ (nilpotentSubfunctor R).obj A}} :
    x ∈ (powEqZeroSubfunctor R N).obj A ↔ x.val ^ N = 0 :=
  Iff.rfl

variable (R) in
/-- The subfunctors `A ↦ {x | x ^ N = 0}` increase with `N`. -/
theorem powEqZeroSubfunctor_monotone : Monotone (powEqZeroSubfunctor R) :=
  fun _ _ hMN _ _ hx ↦
    mem_powEqZeroSubfunctor_obj_iff.mpr
      (pow_eq_zero_of_le hMN (mem_powEqZeroSubfunctor_obj_iff.mp hx))

variable (R) in
/-- The functor of nilpotent elements is the union of the subfunctors `A ↦ {x | x ^ N = 0}`. -/
theorem iSup_powEqZeroSubfunctor : ⨆ N, powEqZeroSubfunctor R N = ⊤ := by
  ext A x
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.mem_univ, iff_true]
  obtain ⟨N, hN⟩ := (mem_nilpotentSubfunctor_iff (A := A.unop.unop) x.val).mp x.property
  exact ⟨N, mem_powEqZeroSubfunctor_obj_iff.mpr hN⟩

/-- An `A`-point of `Spec R[X]/(X ^ N)` is an element of `A` whose `N`-th power is zero. -/
private noncomputable def truncatedPointsEquiv (N : ℕ) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    (yoneda.obj (op (.of R (AdjoinRoot (X ^ N : R[X]))))).obj A ≃
      (powEqZeroSubfunctor R N).toFunctor.obj A :=
  (opEquiv A.unop (op (.of R (AdjoinRoot (X ^ N : R[X]))))).trans <|
    (ConcreteCategory.homEquiv (C := CommAlgCat R)).trans <|
      (AdjoinRoot.algHomEquiv A.unop.unop (X ^ N : R[X])).trans
        ((Equiv.subtypeEquivRight (q := fun x : A.unop.unop ↦ x ^ N = 0) fun x ↦ by simp).trans
          (Equiv.subtypeSubtypeEquivSubtype
            (p := fun x : A.unop.unop ↦ x ∈ (nilpotentSubfunctor R).obj A)
            fun {x} h ↦ (mem_nilpotentSubfunctor_iff (A := A.unop.unop) x).mpr ⟨N, h⟩).symm)

/-- The point attached to `φ : R[X]/(X ^ N) → A` is the image of the class of `X`. -/
private theorem coe_truncatedPointsEquiv_apply (N : ℕ) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : A.unop ⟶ op (.of R (AdjoinRoot (X ^ N : R[X])))) :
    (truncatedPointsEquiv N A φ).val.val = φ.unop.hom (AdjoinRoot.root _) := by
  -- Every equivalence of the chain except `AdjoinRoot.algHomEquiv` keeps the underlying element or
  -- morphism, by definition, so the left-hand side is `AdjoinRoot.algHomEquiv` at `φ.unop.hom`.
  change (AdjoinRoot.algHomEquiv A.unop.unop (X ^ N : R[X]) φ.unop.hom).val = _
  rw [AdjoinRoot.coe_algHomEquiv_apply]

/-- **`Spec R[X]/(X ^ N)` represents the subfunctor `A ↦ {x | x ^ N = 0}`.** A point
`φ : R[X]/(X ^ N) → A` corresponds to the image under `φ` of the class of `X`. -/
noncomputable def powEqZeroSubfunctorIso (N : ℕ) :
    yoneda.obj (op (.of R (AdjoinRoot (X ^ N : R[X])))) ≅ (powEqZeroSubfunctor R N).toFunctor :=
  NatIso.ofComponents (fun A ↦ (truncatedPointsEquiv N A).toIso) fun {A B} ψ ↦ by
    ext φ
    refine Subtype.ext (Subtype.ext ?_)
    -- By definition, `yoneda.obj _` acts on `ψ` by composition with `ψ.unop`, and the subfunctors
    -- act on underlying elements by `ψ.unop.unop`.
    change (truncatedPointsEquiv N B (ψ.unop ≫ φ)).val.val =
      ψ.unop.unop.hom (truncatedPointsEquiv N A φ).val.val
    rw [coe_truncatedPointsEquiv_apply, coe_truncatedPointsEquiv_apply, unop_comp,
      _root_.CommAlgCat.hom_comp, AlgHom.comp_apply]

/-- The element of `A` attached to a point `φ : R[X]/(X ^ N) → A` is the image under `φ` of the
class of `X`. -/
theorem coe_powEqZeroSubfunctorIso_hom_app_apply (N : ℕ) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : A.unop ⟶ op (.of R (AdjoinRoot (X ^ N : R[X])))) :
    ((powEqZeroSubfunctorIso N).hom.app A φ).val.val = φ.unop.hom (AdjoinRoot.root _) := by
  -- The components of `powEqZeroSubfunctorIso` are the maps `truncatedPointsEquiv` by definition.
  change (truncatedPointsEquiv N A φ).val.val = _
  rw [coe_truncatedPointsEquiv_apply]

/-- Under `powEqZeroSubfunctorIso`, the reduction map `R[X]/(X ^ N) → R[X]/(X ^ M)` induces the
inclusion of the `M`-th subfunctor into the `N`-th, for `M ≤ N`. -/
@[reassoc]
theorem yoneda_map_algHomOfDvd_comp_powEqZeroSubfunctorIso_hom {M N : ℕ} (h : M ≤ N) :
    yoneda.map (_root_.CommAlgCat.ofHom (AdjoinRoot.algHomOfDvd R (X ^ N : R[X]) (X ^ M)
        (pow_dvd_pow X h))).op ≫ (powEqZeroSubfunctorIso N).hom =
      (powEqZeroSubfunctorIso M).hom ≫
        Subfunctor.homOfLe (powEqZeroSubfunctor_monotone R h) := by
  ext A φ
  refine Subtype.ext (Subtype.ext ?_)
  -- By definition, `yoneda.map` acts by composition and `Subfunctor.homOfLe` keeps the underlying
  -- element.
  change ((powEqZeroSubfunctorIso N).hom.app A (φ ≫ (_root_.CommAlgCat.ofHom
    (AdjoinRoot.algHomOfDvd R (X ^ N : R[X]) (X ^ M) (pow_dvd_pow X h))).op)).val.val =
      ((powEqZeroSubfunctorIso M).hom.app A φ).val.val
  rw [coe_powEqZeroSubfunctorIso_hom_app_apply, coe_powEqZeroSubfunctorIso_hom_app_apply,
    unop_comp, Quiver.Hom.unop_op, _root_.CommAlgCat.hom_comp, _root_.CommAlgCat.hom_ofHom,
    AlgHom.comp_apply, AdjoinRoot.algHomOfDvd_root]

private instance isClosedImmersion_algSpec_map_algHomOfDvd (N : ℕ) :
    AlgebraicGeometry.IsClosedImmersion
      ((algSpec (CommRingCat.of R)).map (_root_.CommAlgCat.ofHom (AdjoinRoot.algHomOfDvd R
        (X ^ (N + 1) : R[X]) (X ^ N) (pow_dvd_pow X N.le_succ))).op).left := by
  rw [algSpec_map_left_ofAlgHom]
  refine AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ ?_
  simp only [ConcreteCategory.hom_ofHom, RingHom.coe_coe, AdjoinRoot.algHomOfDvd,
    AdjoinRoot.coe_mapAlgHom]
  exact AdjoinRoot.map_surjective Function.surjective_id _

private instance isProjectiveOver_algSpec_adjoinRoot (N : ℕ) :
    ((algSpec (CommRingCat.of R)).obj
      (op (.of R (AdjoinRoot (X ^ N : R[X]))))).left.IsProjectiveOver R :=
  have h : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot (X ^ N : R[X]))))) := by
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    exact (monic_X_pow N).finite_adjoinRoot
  have h' : IsFinite ((algSpec (CommRingCat.of R)).obj
      (op (.of R (AdjoinRoot (X ^ N : R[X]))))).hom := by
    rw [algSpec_obj_hom]
    exact h
  -- The structure map `↘` of the scheme underlying an object of `Over` is its `hom` by definition.
  have : IsFinite (((algSpec (CommRingCat.of R)).obj
      (op (.of R (AdjoinRoot (X ^ N : R[X]))))).left ↘ Spec (.of R)) := h'
  .of_isFinite R

variable (R) in
/-- **The functor of nilpotent elements is an ind-projective ind-scheme**: `A ↦ nilradical A` is
the union of the functors of points of the finite `R`-schemes `Spec R[X]/(X ^ N)` along closed
immersions. -/
theorem isIndProjectiveIndScheme_nilpotentSubfunctor :
    (nilpotentSubfunctor R).toFunctor.IsIndProjectiveIndScheme :=
  Functor.isIndProjectiveIndScheme_of_iSup_eq_top
    (fun N ↦ powEqZeroSubfunctor_monotone R N.le_succ) (iSup_powEqZeroSubfunctor R)
    (X := fun N ↦ (algSpec (CommRingCat.of R)).obj (op (.of R (AdjoinRoot (X ^ N : R[X])))))
    (fun N ↦ (pointsFunctorAlgSpecIso R).app _ ≪≫ powEqZeroSubfunctorIso N)
    (fun N ↦ (algSpec (CommRingCat.of R)).map (_root_.CommAlgCat.ofHom (AdjoinRoot.algHomOfDvd R
      (X ^ (N + 1) : R[X]) (X ^ N) (pow_dvd_pow X N.le_succ))).op) fun N ↦ by
      simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
      rw [← yoneda_map_algHomOfDvd_comp_powEqZeroSubfunctorIso_hom N.le_succ]
      -- This is naturality on `algSpec _ ⋙ pointsFunctor R`, whose `map` is the composite one by
      -- definition (`Functor.comp_map`).
      exact (pointsFunctorAlgSpecIso R).hom.naturality_assoc _ _

end TauCeti.FunctorOfPoints
