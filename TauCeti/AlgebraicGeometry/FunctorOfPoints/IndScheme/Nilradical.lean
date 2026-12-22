/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.IndScheme.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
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
theorem monotone_powEqZeroSubfunctor : Monotone (powEqZeroSubfunctor R) :=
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

variable (R) in
/-- The truncated polynomial algebra `R[X]/(X ^ N)`. -/
private noncomputable abbrev truncated (N : ℕ) : CommAlgCat.{u} R :=
  .of R (AdjoinRoot (X ^ N : R[X]))

variable (R) in
/-- The reduction map `R[X]/(X ^ (N + 1)) → R[X]/(X ^ N)`. -/
private noncomputable abbrev truncatedMap (N : ℕ) : truncated R (N + 1) ⟶ truncated R N :=
  _root_.CommAlgCat.ofHom (AdjoinRoot.algHomOfDvd R _ _ (pow_dvd_pow X N.le_succ))

/-- An `A`-point of `Spec R[X]/(X ^ N)` is an element of `A` whose `N`-th power is zero. -/
private noncomputable def truncatedPointsEquiv (N : ℕ) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    (yoneda.obj (op (truncated R N))).obj A ≃ (powEqZeroSubfunctor R N).toFunctor.obj A :=
  (opEquiv A.unop (op (truncated R N))).trans <|
    (ConcreteCategory.homEquiv (C := CommAlgCat R)).trans <|
      (AdjoinRoot.algHomEquiv A.unop.unop (X ^ N : R[X])).trans
        ((Equiv.subtypeEquivRight (q := fun x : A.unop.unop ↦ x ^ N = 0) fun x ↦ by simp).trans
          (Equiv.subtypeSubtypeEquivSubtype
            (p := fun x : A.unop.unop ↦ x ∈ (nilpotentSubfunctor R).obj A)
            fun {x} h ↦ (mem_nilpotentSubfunctor_iff (A := A.unop.unop) x).mpr ⟨N, h⟩).symm)

/-- The point attached to `φ : R[X]/(X ^ N) → A` is the image of the class of `X`. -/
private theorem coe_truncatedPointsEquiv_apply (N : ℕ) (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (φ : A.unop ⟶ op (truncated R N)) :
    (truncatedPointsEquiv N A φ).val.val = φ.unop.hom (AdjoinRoot.root _) :=
  AdjoinRoot.coe_algHomEquiv_apply φ.unop.hom

/-- `Spec R[X]/(X ^ N)` represents the subfunctor `A ↦ {x | x ^ N = 0}`. -/
private noncomputable def truncatedPointsIso (N : ℕ) :
    yoneda.obj (op (truncated R N)) ≅ (powEqZeroSubfunctor R N).toFunctor :=
  NatIso.ofComponents (fun A ↦ (truncatedPointsEquiv N A).toIso) fun {A B} ψ ↦ by
    ext φ
    refine Subtype.ext (Subtype.ext ?_)
    -- Both sides are the image of the class of `X` under `φ`, mapped along `ψ`.
    exact (coe_truncatedPointsEquiv_apply N B (ψ.unop ≫ φ)).trans
      (congrArg ψ.unop.unop.hom (coe_truncatedPointsEquiv_apply N A φ).symm)

/-- Under `truncatedPointsIso`, the reduction maps induce the inclusions of subfunctors. -/
private theorem yoneda_map_truncatedMap_comp (N : ℕ) :
    yoneda.map (truncatedMap R N).op ≫ (truncatedPointsIso (N + 1)).hom =
      (truncatedPointsIso N).hom ≫
        Subfunctor.homOfLe (monotone_powEqZeroSubfunctor R N.le_succ) := by
  ext A x
  refine Subtype.ext (Subtype.ext ?_)
  -- Both sides are the image of the class of `X` under `x`.
  exact (coe_truncatedPointsEquiv_apply (N + 1) A (x ≫ (truncatedMap R N).op)).trans <|
    (congrArg x.unop.hom (AdjoinRoot.algHomOfDvd_root (R := R) _ _ (pow_dvd_pow X N.le_succ))).trans
      (coe_truncatedPointsEquiv_apply N A x).symm

private instance isClosedImmersion_algSpec_truncatedMap (N : ℕ) :
    AlgebraicGeometry.IsClosedImmersion
      ((algSpec (CommRingCat.of R)).map (truncatedMap R N).op).left := by
  have h : Function.Surjective (truncatedMap R N).hom :=
    AdjoinRoot.map_surjective (f := RingHom.id R) Function.surjective_id
      (by simpa using pow_dvd_pow X N.le_succ)
  exact AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ h

private instance isProjectiveOver_algSpec_truncated (N : ℕ) :
    ((algSpec (CommRingCat.of R)).obj (op (truncated R N))).left.IsProjectiveOver R :=
  have : IsFinite (((algSpec (CommRingCat.of R)).obj (op (truncated R N))).left ↘
      Spec (.of R)) :=
    (IsFinite.SpecMap_iff _).mpr <| RingHom.finite_algebraMap.mpr (monic_X_pow N).finite_adjoinRoot
  .of_isFinite R

variable (R) in
/-- **The functor of nilpotent elements is an ind-projective ind-scheme**: `A ↦ nilradical A` is
the union of the functors of points of the finite `R`-schemes `Spec R[X]/(X ^ N)` along closed
immersions. -/
theorem isIndProjectiveIndScheme_nilpotentSubfunctor :
    (nilpotentSubfunctor R).toFunctor.IsIndProjectiveIndScheme :=
  Functor.isIndProjectiveIndScheme_of_iSup_eq_top
    (fun N ↦ monotone_powEqZeroSubfunctor R N.le_succ) (iSup_powEqZeroSubfunctor R)
    (X := fun N ↦ (algSpec (CommRingCat.of R)).obj (op (truncated R N)))
    (fun N ↦ (pointsFunctorAlgSpecIso R).app (op (truncated R N)) ≪≫ truncatedPointsIso N)
    (fun N ↦ (algSpec (CommRingCat.of R)).map (truncatedMap R N).op) fun N ↦ by
      simp only [Iso.trans_hom, Iso.app_hom, Category.assoc, ← yoneda_map_truncatedMap_comp]
      exact (pointsFunctorAlgSpecIso R).hom.naturality_assoc _ _

end TauCeti.FunctorOfPoints
