/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Component
public import TauCeti.AlgebraicGeometry.Pullback.FirstProjection
public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Over

/-!
# Pointwise degree of relative Picard classes

For a quasi-compact and quasi-separated family, the degree of a relative Picard section at a
geometric point depends only on its image in the test scheme. This defines a degree function
on the underlying space, natural in the test scheme, whose constant sections are the degree
subfunctors of the relative Picard sheaf.

For a section represented by a line bundle, its pointwise degree is the Euler degree of
the representative restricted to the residue fibre, provided that fibre is quasi-compact
and quasi-separated. The degree can equivalently be computed at any field-valued point
above the residue point. This gives both the scheme and affine ideal residue-field comparisons.

For a coproduct representation whose summands classify sections of the corresponding degrees,
the pointwise degree is the index of the image summand. Membership in a degree subfunctor
is equivalent to factorization through that summand.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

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

/-- Base change preserves the degree function on the underlying points of the test scheme. -/
@[simp]
theorem relativePicardFppfSheafDegree_baseChangeIso_hom_app {S' : Scheme.{u}} (g : S' ⟶ S)
    {T' : (Over S')ᵒᵖ}
    (σ : (relativePicardFppfSheaf (pullback.fst g f)).obj.obj T') (t : T'.unop.left) :
    relativePicardFppfSheafDegree f (T := (Over.map g).op.obj T')
        ((relativePicardFppfSheafBaseChangeIso f g).hom.hom.app T' σ) t =
      relativePicardFppfSheafDegree (pullback.fst g f) σ t :=
  relativePicardFppfSheafFiberDegree_baseChangeIso_hom_app f g
    (T := T') (T'.unop.left.fromSpecAlgebraicClosure t) σ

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
    relativePicardFiberDegree_comp_of_quasiCompact_of_quasiSeparated f (T := op (Over.mk g))
      (Spec.map α) (𝟙 _) (QuotientGroup.mk a)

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

omit [QuasiCompact f] [QuasiSeparated f] in
/-- On a quasi-compact, quasi-separated residue fibre, the pointwise degree of a section
represented by a line bundle can be computed at any field-valued point above it. -/
theorem relativePicardFppfSheafDegree_toFppfSheaf_of_compactSpace_of_quasiSeparatedSpace
    {K : Type u} [Field K] (ξ : Spec (.of K) ⟶ T.unop.left)
    (t : T.unop.left) (hξ : ξ default = t)
    [CompactSpace ↥(pullback (pullback.fst T.unop.hom f) (T.unop.left.fromSpecResidueField t))]
    [QuasiSeparatedSpace ↥(pullback (pullback.fst T.unop.hom f)
      (T.unop.left.fromSpecResidueField t))]
    (a : LineBundleClass (pullback T.unop.hom f)) :
    relativePicardFppfSheafDegree f
        ((relativePicardToFppfSheaf f).app T (relativePicardAddPresheafMk f T a))
        t = relativePicardFiberDegree f ξ (QuotientGroup.mk a) := by
  subst t
  rw [relativePicardFppfSheafDegree, Scheme.fromSpecAlgebraicClosure_def,
    relativePicardFppfSheafFiberDegree_toFppfSheaf]
  exact (relativePicardFiberDegree_comp f _ _ _).trans
    (relativePicardFiberDegree_eq_fromSpecResidueField f ξ default _ rfl _).symm

/-- The degree of a section represented by a line bundle can be computed over any field
of definition of a point, including its residue field. -/
@[simp]
theorem relativePicardFppfSheafDegree_toFppfSheaf {K : Type u} [Field K]
    (ξ : Spec (.of K) ⟶ T.unop.left) (a : LineBundleClass (pullback T.unop.hom f)) :
    relativePicardFppfSheafDegree f
        ((relativePicardToFppfSheaf f).app T (relativePicardAddPresheafMk f T a))
        (ξ default) = relativePicardFiberDegree f ξ (QuotientGroup.mk a) := by
  have : QuasiSeparatedSpace ↥(pullback (pullback.fst T.unop.hom f)
      (T.unop.left.fromSpecResidueField (ξ default))) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd _ _)
  exact relativePicardFppfSheafDegree_toFppfSheaf_of_compactSpace_of_quasiSeparatedSpace
    f ξ _ rfl a

omit [QuasiCompact f] [QuasiSeparated f] in
/-- On a quasi-compact, quasi-separated selected residue fibre, the Euler degree of a
representative is the pointwise degree of its Picard section. -/
theorem eulerDegree_fiber_eq_relativePicardFppfSheafDegree {T : Over S}
    (L : InvertibleSheaf (pullback T.hom f)) (t : T.left)
    [hCompact : CompactSpace ((pullback.fst T.hom f).fiber t)]
    [hSep : QuasiSeparatedSpace ((pullback.fst T.hom f).fiber t)] :
    let π := pullback.fst T.hom f
    letI := π.fiberOverSpecResidueField t
    ((InvertibleSheaf.pullback (π.fiberι t)).obj L).eulerDegree (T.left.residueField t) =
      relativePicardFppfSheafDegree f (T := op T)
        ((relativePicardToFppfSheaf f).app (op T)
          (relativePicardAddPresheafMk f (op T) (LineBundleClass.mk L))) t := by
  -- The field-extension comparison is stated for the pullback along the residue point.
  rw [Scheme.Hom.fiber] at hCompact hSep
  let : (pullback (pullback.fst T.hom f) (T.left.fromSpecResidueField t)).Over
    (Spec (T.left.residueField t)) := ⟨pullback.snd _ _⟩
  -- Unfolding `fiber` and its projections in the goal leaves the dependent `Over` instance
  -- on the opaque fibre object, preventing the subsequent rewrite by `pullback_mk`.
  -- Use `change` to present the pullback object, first projection and its second-projection
  -- structure map together, so that the residue-field Euler degree has matching instances.
  change ((InvertibleSheaf.pullback
    (pullback.fst (pullback.fst T.hom f) (T.left.fromSpecResidueField t))).obj L).eulerDegree
    (T.left.residueField t) = _
  let ξ := T.left.fromSpecResidueField t
  have hξ : ξ default = t := T.left.fromSpecResidueField_apply t default
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk]
  have h := relativePicardFppfSheafDegree_toFppfSheaf_of_compactSpace_of_quasiSeparatedSpace
    f (T := op T) ξ t hξ (LineBundleClass.mk L)
  have he := relativePicardFiberDegree_mk_eq_eulerDegree_pullback f (T := T) ξ
    (LineBundleClass.mk L)
  exact he.symm.trans h.symm

omit [QuasiCompact f] [QuasiSeparated f] in
open scoped PullbackFirstProjection in
/-- On a quasi-compact, quasi-separated fibre over the ideal residue field of an affine test
scheme, the Euler degree of a representative is the pointwise degree of its Picard section. -/
theorem eulerDegree_residueFiber_eq_relativePicardFppfSheafDegree {R : Type u} [CommRing R]
    (a : Spec (.of R) ⟶ S) (L : InvertibleSheaf (pullback a f)) (p : PrimeSpectrum R)
    [hCompact : CompactSpace ↥(pullback (pullback.fst a f)
      (Spec.algebraMap R p.asIdeal.ResidueField))]
    [hSep : QuasiSeparatedSpace ↥(pullback (pullback.fst a f)
      (Spec.algebraMap R p.asIdeal.ResidueField))] :
    (L.residueFiber p).eulerDegree p.asIdeal.ResidueField =
      relativePicardFppfSheafDegree f (T := op (Over.mk a))
        ((relativePicardToFppfSheaf f).app (op (Over.mk a))
          (relativePicardAddPresheafMk f (op (Over.mk a)) (LineBundleClass.mk L))) p := by
  let t : Spec (.of R) := p
  let ξ := Spec.algebraMap R p.asIdeal.ResidueField
  let ψ := Spec.map (Scheme.Spec.residueFieldIso (.of R) p).inv
  have hψ : ψ ≫ ξ = (Spec (.of R)).fromSpecResidueField t :=
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p
  have hdefault : (default : Spec (.of p.asIdeal.ResidueField)) = IsLocalRing.closedPoint _ :=
    Subsingleton.elim _ _
  have hξ : ξ default = t := by
    rw [hdefault]
    exact Spec.map_algebraMap_residueField_closedPoint p
  let π := pullback.fst a f
  let q := pullback.mapSnd π ξ (ψ ≫ ξ) ψ rfl
  have : IsIso ψ := inferInstanceAs (IsIso (Spec.map (Scheme.Spec.residueFieldIso (.of R) p).inv))
  have : IsIso q := (isPullback_mapSnd_snd ψ ξ rfl π).isIso_fst_of_isIso
  let T := op (Over.mk a)
  have : CompactSpace ↥(pullback (pullback.fst T.unop.hom f)
      (T.unop.left.fromSpecResidueField t)) := by
    -- Expose the first projection and affine test scheme to use the residue-field isomorphism.
    change CompactSpace ↥(pullback π ((Spec (.of R)).fromSpecResidueField t))
    rw [← hψ]
    exact QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace ↥(pullback (pullback.fst T.unop.hom f)
      (T.unop.left.fromSpecResidueField t)) := by
    -- The scheme residue fibre is the same affine pullback as for compactness.
    change QuasiSeparatedSpace ↥(pullback π ((Spec (.of R)).fromSpecResidueField t))
    rw [← hψ]
    exact quasiSeparatedSpace_of_quasiSeparated q
  calc
    _ = relativePicardFiberDegree f (T := T) ξ (QuotientGroup.mk (LineBundleClass.mk L)) := by
      rw [relativePicardFiberDegree_mk_eq_eulerDegree_pullback f (T := Over.mk a)]
      simp only [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk,
        InvertibleSheaf.residueFiber_def]
      -- Both displayed family maps are the first projection of the same pullback.
      rfl
    _ = _ := (relativePicardFppfSheafDegree_toFppfSheaf_of_compactSpace_of_quasiSeparatedSpace
      f (T := T) ξ t hξ (LineBundleClass.mk L)).symm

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

/-- Membership in the degree-`d` subfunctor means that the pointwise degree is constantly `d`. -/
theorem mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq {d : ℤ}
    (σ : (relativePicardFppfSheaf f).obj.obj T) :
    σ ∈ (relativePicardDegreeFppfSubfunctor f d).obj T ↔
      ∀ t, relativePicardFppfSheafDegree f σ t = d := by
  rw [mem_relativePicardDegreeFppfSubfunctor_obj_iff]
  exact ⟨fun h t ↦ h _ _, fun h K _ _ ξ ↦
    (relativePicardFppfSheafDegree_apply_geometricPoint f ξ σ).symm.trans (h _)⟩

/-- Restriction along a surjective map of test schemes preserves and detects constant degree. -/
theorem relativePicardFppfSheaf_map_mem_relativePicardDegreeFppfSubfunctor_iff
    {U V : Over S} (i : U ⟶ V) [Surjective i.left] (d : ℤ)
    (a : (relativePicardFppfSheaf f).obj.obj (op V)) :
    (relativePicardFppfSheaf f).obj.map i.op a ∈
        (relativePicardDegreeFppfSubfunctor f d).obj (op U) ↔
      a ∈ (relativePicardDegreeFppfSubfunctor f d).obj (op V) := by
  simp only [mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq,
    relativePicardFppfSheafDegree_map, Quiver.Hom.unop_op]
  refine ⟨fun h t ↦ ?_, fun h u ↦ h (i.left u)⟩
  obtain ⟨u, rfl⟩ := i.left.surjective t
  exact h u

/-- If a section restricts to degree `n` on each summand `n`, the degree of its pullback
at a test point is the index of the summand containing the image of that point. -/
theorem relativePicardFppfSheafDegree_map_sigmaOver (Y : ℤ → Over S)
    (σ : (relativePicardFppfSheaf f).obj.obj (op (Scheme.sigmaOver Y)))
    (hσ : ∀ n, (relativePicardFppfSheaf f).obj.map (Scheme.sigmaOverι Y n).op σ ∈
      (relativePicardDegreeFppfSubfunctor f n).obj (op (Y n)))
    {U : Over S} (g : U ⟶ Scheme.sigmaOver Y) (x : U.left) :
    relativePicardFppfSheafDegree f ((relativePicardFppfSheaf f).obj.map g.op σ) x =
      sigmaIndex (fun n ↦ (Y n).left) (g.left x) := by
  rw [relativePicardFppfSheafDegree_map, Quiver.Hom.unop_op]
  obtain ⟨n, y, hy⟩ := sigmaι_jointly_surjective (fun n ↦ (Y n).left) (g.left x)
  have hdeg := (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f _).mp (hσ n) y
  rw [relativePicardFppfSheafDegree_map, Quiver.Hom.unop_op] at hdeg
  rw [← hy, sigmaIndex_ι]
  exact hdeg

section CoproductRepresentation

variable (Y : ℤ → Over S)
    (e : ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy
      (Scheme.sigmaOver Y))
    (he : ∀ n, e.homEquiv (Scheme.sigmaOverι Y n) ∈
      (relativePicardDegreeFppfSubfunctor f n).obj (op (Y n)))

include he in
/-- For a representation by a coproduct with the prescribed degrees on its summands, the
degree at a point is the index of the summand containing its image. -/
theorem relativePicardFppfSheafDegree_homEquiv_sigmaOver
    {T : Over S} (g : T ⟶ Scheme.sigmaOver Y) (x : T.left) :
    dsimp% only [Functor.comp_obj] (relativePicardFppfSheafDegree f (e.homEquiv g) x) =
      sigmaIndex (fun n ↦ (Y n).left) (g.left x) := by
  rw [e.homEquiv_eq]
  apply relativePicardFppfSheafDegree_map_sigmaOver f Y (e.homEquiv (𝟙 _)) _ g x
  intro n
  exact (e.homEquiv_eq (Scheme.sigmaOverι Y n)) ▸ he n

include he in
/-- A classifying map gives a section of degree `n` exactly when it factors through
the `n`th coprojection. -/
theorem homEquiv_mem_relativePicardDegreeFppfSubfunctor_iff_of_sigmaOver
    {T : Over S} (g : T ⟶ Scheme.sigmaOver Y) (n : ℤ) :
    e.homEquiv g ∈ (relativePicardDegreeFppfSubfunctor f n).obj (op T) ↔
      ∃ b : T ⟶ Y n, b ≫ Scheme.sigmaOverι Y n = g := by
  constructor
  · intro hg
    apply exists_comp_sigmaOverι_of_range_subset Y g n
    rintro _ ⟨x, rfl⟩
    have h := (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f _).mp hg x
    rw [relativePicardFppfSheafDegree_homEquiv_sigmaOver f Y e he] at h
    exact (mem_range_sigmaOverι_left_iff Y n _).mpr h
  · rintro ⟨b, rfl⟩
    rw [Functor.RepresentableBy.homEquiv_comp]
    exact (relativePicardDegreeFppfSubfunctor f n).map b.op (he n)

end CoproductRepresentation

/-- If pointwise degree is locally constant and the map hits sections of constant degree,
then it is locally surjective for the fppf topology. -/
theorem isLocallySurjective_of_isLocallyConstant_relativePicardFppfSheafDegree {Y : Over S}
    (φ : uliftYoneda.{u + 1}.obj Y ⟶ (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat)
    (hc : ∀ (T : Over S) (σ : (relativePicardFppfSheaf f).obj.obj (op T)),
      IsLocallyConstant (relativePicardFppfSheafDegree f σ))
    (hφ : ∀ (n : ℤ) (T : Over S)
      (σ : (relativePicardFppfSheaf f).obj.obj (op T)),
      σ ∈ (relativePicardDegreeFppfSubfunctor f n).obj (op T) →
        ∃ b : T ⟶ Y, φ.app (op T) ⟨b⟩ = σ) :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) φ := by
  constructor
  intro T σ
  let d : LocallyConstant T.left ℤ := ⟨_, hc T σ⟩
  let V (n : ℤ) : T.left.Opens := (d.fiberClopens n).toOpens
  let c := T.left.openCoverOfIsOpenCover V (IsOpenCover.mk d.iSup_toOpens_fiberClopens)
  let W (n : ℤ) : Over S := Over.mk ((V n).ι ≫ T.hom)
  let j (n : ℤ) : W n ⟶ T := Over.homMk (V n).ι
  have hcover : Sieve.ofArrows W j ∈ (Scheme.fppfTopology.over S) T := by
    apply (Scheme.fppfTopology.ofArrows_mem_over_iff W j).mpr
    exact Scheme.zariskiTopology_le_fppfTopology _ c.mem_grothendieckTopology
  refine (Scheme.fppfTopology.over S).superset_covering ?_ hcover
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨n⟩
  rw [Presheaf.imageSieve_apply]
  have hn : (relativePicardFppfSheaf f).obj.map (j n).op σ ∈
      (relativePicardDegreeFppfSubfunctor f n).obj (op (W n)) := by
    apply (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f _).mpr
    intro y
    rw [relativePicardFppfSheafDegree_map]
    exact LocallyConstant.mem_fiberClopens.mp y.property
  obtain ⟨b, hb⟩ := hφ n (W n) _ hn
  exact ⟨⟨b⟩, hb⟩

end

end TauCeti.AlgebraicGeometry
