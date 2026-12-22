/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Component
public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Pointwise degree of relative Picard classes

For a quasi-compact and quasi-separated family, the degree of a relative Picard section at a
geometric point depends only on its image in the test scheme. This defines a degree function
on the underlying space, natural in the test scheme, whose constant sections are the degree
subfunctors of the relative Picard sheaf.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S) {T : (Over S)ᵒᵖ}

/-- The degree of a relative Picard section at an underlying point is computed at the geometric
point of the algebraic closure of its residue field. -/
def relativePicardFppfSheafDegree (σ : (relativePicardFppfSheaf f).obj.obj T)
    (t : T.unop.left) : ℤ :=
  relativePicardFppfSheafFiberDegree f (T.unop.left.fromSpecAlgebraicClosure t) σ

/-- The degree of the zero section is zero at every point. -/
@[simp]
theorem relativePicardFppfSheafDegree_zero (t : T.unop.left) :
    relativePicardFppfSheafDegree f (0 : (relativePicardFppfSheaf f).obj.obj T) t = 0 :=
  relativePicardFppfSheafFiberDegree_zero f (T.unop.left.fromSpecAlgebraicClosure t)

section Additive

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- Degree adds pointwise for sections of the relative Picard sheaf. -/
@[simp]
theorem relativePicardFppfSheafDegree_add (σ τ : (relativePicardFppfSheaf f).obj.obj T)
    (t : T.unop.left) :
    relativePicardFppfSheafDegree f (σ + τ) t =
      relativePicardFppfSheafDegree f σ t + relativePicardFppfSheafDegree f τ t :=
  relativePicardFppfSheafFiberDegree_add f (T.unop.left.fromSpecAlgebraicClosure t) σ τ

/-- The negative of a section has the opposite degree at each point. -/
@[simp]
theorem relativePicardFppfSheafDegree_neg (σ : (relativePicardFppfSheaf f).obj.obj T)
    (t : T.unop.left) :
    relativePicardFppfSheafDegree f (-σ) t = -relativePicardFppfSheafDegree f σ t :=
  relativePicardFppfSheafFiberDegree_neg f (T.unop.left.fromSpecAlgebraicClosure t) σ

/-- The degree of a difference of sections is the pointwise difference of their degrees. -/
@[simp]
theorem relativePicardFppfSheafDegree_sub (σ τ : (relativePicardFppfSheaf f).obj.obj T)
    (t : T.unop.left) :
    relativePicardFppfSheafDegree f (σ - τ) t =
      relativePicardFppfSheafDegree f σ t - relativePicardFppfSheafDegree f τ t :=
  relativePicardFppfSheafFiberDegree_sub f (T.unop.left.fromSpecAlgebraicClosure t) σ τ

end Additive

variable [QuasiCompact f] [QuasiSeparated f]

/-- Extending the field of a geometric point leaves the fibre degree unchanged. -/
@[simp]
theorem relativePicardFppfSheafFiberDegree_comp_specMap {K L : Type u}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    (α : CommRingCat.of K ⟶ CommRingCat.of L) (ξ : Spec (.of K) ⟶ T.unop.left)
    (σ : (relativePicardFppfSheaf f).obj.obj T) :
    relativePicardFppfSheafFiberDegree f (Spec.map α ≫ ξ) σ =
      relativePicardFppfSheafFiberDegree f ξ σ := by
  let g := ξ ≫ T.unop.hom
  let ψ : Over.mk g ⟶ T.unop := Over.homMk ξ
  obtain ⟨a, ha⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f g
    ((relativePicardFppfSheaf f).obj.map ψ.op σ)
  have h := relativePicardFppfSheafFiberDegree_eq_of_map_eq f (Spec.map α ≫ ξ) σ ψ
    (Spec.map α) rfl a ha
  rw [h, relativePicardFppfSheafFiberDegree_eq_of_restrict_eq f ξ σ a ha]
  simpa only [Category.comp_id] using
    relativePicardFiberDegree_comp f (T := op (Over.mk g)) (Spec.map α) (𝟙 _)
      (QuotientGroup.mk a)

/-- Geometric points with the same image give the same fibre degree. -/
theorem relativePicardFppfSheafFiberDegree_eq_of_image_eq {K L : Type u}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    (ξ : Spec (.of K) ⟶ T.unop.left) (η : Spec (.of L) ⟶ T.unop.left)
    (h : ξ default = η default)
    (σ : (relativePicardFppfSheaf f).obj.obj T) :
    relativePicardFppfSheafFiberDegree f ξ σ = relativePicardFppfSheafFiberDegree f η σ := by
  obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ h
  let ζ := (pullback ξ η).fromSpecAlgebraicClosure p
  let α := Spec.preimage (ζ ≫ pullback.fst ξ η)
  let β := Spec.preimage (ζ ≫ pullback.snd ξ η)
  have heq : Spec.map α ≫ ξ = Spec.map β ≫ η := by
    rw [Spec.map_preimage, Spec.map_preimage, Category.assoc, Category.assoc, pullback.condition]
  rw [← relativePicardFppfSheafFiberDegree_comp_specMap f α ξ σ,
    heq, relativePicardFppfSheafFiberDegree_comp_specMap f β η σ]

/-- The degree at the image of a geometric point is its fibre degree. -/
@[simp]
theorem relativePicardFppfSheafDegree_apply_geometricPoint {K : Type u} [Field K] [IsAlgClosed K]
    (ξ : Spec (.of K) ⟶ T.unop.left) (σ : (relativePicardFppfSheaf f).obj.obj T) :
    relativePicardFppfSheafDegree f σ (ξ default) =
      relativePicardFppfSheafFiberDegree f ξ σ := by
  unfold relativePicardFppfSheafDegree
  exact relativePicardFppfSheafFiberDegree_eq_of_image_eq f _ ξ
    (T.unop.left.fromSpecAlgebraicClosure_apply _ _) σ

/-- The degree of a section represented by a line bundle can be computed over any field
of definition of a point, including its residue field. -/
@[simp]
theorem relativePicardFppfSheafDegree_toFppfSheaf {K : Type u} [Field K]
    (ξ : Spec (.of K) ⟶ T.unop.left) (a : LineBundleClass (pullback T.unop.hom f)) :
    relativePicardFppfSheafDegree f
        ((relativePicardToFppfSheaf f).app T (relativePicardAddPresheafMk f T a))
        (ξ default) = relativePicardFiberDegree f ξ (QuotientGroup.mk a) := by
  let α := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have hx : (α ≫ ξ) default = ξ default := by
    rw [Scheme.Hom.comp_apply]
    exact congrArg ξ (Subsingleton.elim _ _)
  rw [← hx, relativePicardFppfSheafDegree_apply_geometricPoint,
    relativePicardFppfSheafFiberDegree_toFppfSheaf]
  exact relativePicardFiberDegree_comp f α ξ (QuotientGroup.mk a)

/-- Restricting a section pulls back its pointwise degree function. -/
@[simp]
theorem relativePicardFppfSheafDegree_map {T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (σ : (relativePicardFppfSheaf f).obj.obj T) (t : T'.unop.left) :
    relativePicardFppfSheafDegree f ((relativePicardFppfSheaf f).obj.map φ σ) t =
      relativePicardFppfSheafDegree f σ (φ.unop.left t) := by
  rw [relativePicardFppfSheafDegree, relativePicardFppfSheafFiberDegree_map,
    ← relativePicardFppfSheafDegree_apply_geometricPoint]
  rw [Scheme.Hom.comp_apply, Scheme.fromSpecAlgebraicClosure_apply]

/-- A function is the degree of a Picard section exactly when it agrees with fibre degree
on every line bundle representing a restriction of the section. The field of a test
point need not be algebraically closed. -/
theorem relativePicardFppfSheafDegree_eq_iff {T : Over S}
    (σ : (relativePicardFppfSheaf f).obj.obj (op T)) (d : T.left → ℤ) :
    relativePicardFppfSheafDegree f σ = d ↔
      ∀ (U : Over S) (g : U ⟶ T) (a : LineBundleClass (pullback U.hom f)),
        (relativePicardToFppfSheaf f).app (op U) (relativePicardAddPresheafMk f (op U) a) =
          (relativePicardFppfSheaf f).obj.map g.op σ →
        ∀ (K : Type u) [Field K] (ξ : Spec (.of K) ⟶ U.left) (p : Spec (.of K)),
          relativePicardFiberDegree f (T := op U) ξ (QuotientGroup.mk a) = d (g.left (ξ p)) := by
  constructor
  · rintro rfl U g a ha K _ ξ p
    rw [Subsingleton.elim p default, ← relativePicardFppfSheafDegree_toFppfSheaf f ξ a,
      ha, relativePicardFppfSheafDegree_map, Quiver.Hom.unop_op]
  · intro h
    funext t
    -- A geometric point above t already admits an actual representative.
    let ξ := T.left.fromSpecAlgebraicClosure t
    let g : Over.mk (ξ ≫ T.hom) ⟶ T := Over.homMk ξ
    obtain ⟨a, ha⟩ := exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed f (ξ ≫ T.hom)
      ((relativePicardFppfSheaf f).obj.map g.op σ)
    rw [← T.left.fromSpecAlgebraicClosure_apply t default,
      relativePicardFppfSheafDegree_apply_geometricPoint f ξ,
      relativePicardFppfSheafFiberDegree_eq_of_restrict_eq f ξ σ a ha]
    exact h _ g a ha _ (𝟙 _) default

omit [QuasiSeparated f] in
/-- Base change preserves the degree function on the underlying points of the test scheme. -/
@[simp]
theorem relativePicardFppfSheafDegree_baseChangeIso_hom_app {S' : Scheme.{u}} (g : S' ⟶ S)
    [IsSeparated f] {T' : (Over S')ᵒᵖ}
    (σ : (relativePicardFppfSheaf (pullback.fst g f)).obj.obj T') (t : T'.unop.left) :
    relativePicardFppfSheafDegree f (T := (Over.map g).op.obj T')
        ((relativePicardFppfSheafBaseChangeIso f g).hom.hom.app T' σ) t =
      relativePicardFppfSheafDegree (pullback.fst g f) σ t := by
  exact relativePicardFppfSheafFiberDegree_baseChangeIso_hom_app f g
    (T := T') (T'.unop.left.fromSpecAlgebraicClosure t) σ

/-- Membership in the degree-`d` subfunctor means that the pointwise degree is constantly `d`. -/
theorem mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq {d : ℤ}
    (σ : (relativePicardFppfSheaf f).obj.obj T) :
    σ ∈ (relativePicardDegreeFppfSubfunctor f d).obj T ↔
      ∀ t, relativePicardFppfSheafDegree f σ t = d := by
  rw [mem_relativePicardDegreeFppfSubfunctor_obj_iff]
  exact ⟨fun h t ↦ h _ _, fun h K _ _ ξ ↦
    (relativePicardFppfSheafDegree_apply_geometricPoint f ξ σ).symm.trans (h _)⟩

end

end TauCeti.AlgebraicGeometry
