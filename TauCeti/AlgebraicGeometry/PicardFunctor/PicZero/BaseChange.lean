/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Base change of the degree-zero Picard functor

Let `f : X ⟶ S` be a morphism of schemes and `g : S' ⟶ S` a morphism of bases, with base change
`f' : X' = S' ×_S X ⟶ S'`. The relative Picard presheaf of `f'` is the relative Picard presheaf
of `f` restricted to schemes over `S'` along `Over.map g`
(`TauCeti.AlgebraicGeometry.relativePicardPresheafBaseChangeIso`), by pullback along
`T ×_S X ≅ T ×_{S'} X'`. This file shows that the comparison preserves the degree of a class on
every field-valued fibre, and hence identifies the degree-zero parts.

For a point `ξ : Spec Ω ⟶ T` of a scheme `T` over `S'`, the fibres of `X'_T` and of `X_T` over
`ξ` are `Spec Ω ×_{S'} X'` and `Spec Ω ×_S X`, which are isomorphic over `Spec Ω`. The
Euler-characteristic degree is invariant under this isomorphism
(`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso`). So the comparison
preserves the fibre degree
(`relativePicardFiberDegree_relativePicardPresheafBaseChangeIso_hom_app`), and a class has degree
zero on every geometric fibre of `f'` exactly when its image has degree zero on every geometric
fibre of `f` (`relativePicardPresheafBaseChangeIso_hom_app_mem_iff`).

At any field-valued point of a test scheme, `relativePicardFiberDegree_mk_eq_eulerDegree_pullback`
computes the degree using the iterated pullback of the family and of the line-bundle class. At the
residue field of a point `t`, this is the Euler degree on the fibre over `t`
(`relativePicardFiberDegree_fromSpecResidueField_mk_eq_eulerDegree_fiber`).

Base change along a geometric point `Spec Ω ⟶ Spec L` of a point `g : Spec L ⟶ S` with values in a
field only extends the ground field of the fibre `X_L = Spec L ×_S X`. When `X_L` is
quasi-compact and quasi-separated, this does not change the Euler-characteristic degree of a line
bundle (`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback`). So the fibre degree of
a class on `X_L` at every geometric point is its degree over `L`
(`relativePicardFiberDegree_mk_eq_eulerDegree`), and the class has degree `d` on every geometric
fibre exactly when its degree over `L` is `d`
(`forall_relativePicardFiberDegree_mk_eq_iff_eulerDegree_eq`). Consequently, for `f`
quasi-compact and quasi-separated, the fibre degree of a section over any scheme `T` at a point
`Spec Ω ⟶ T` does not change when `Ω` is enlarged (`relativePicardFiberDegree_comp`), so it is
the fibre degree at the residue field of the image point
(`relativePicardFiberDegree_eq_fromSpecResidueField`): it is a function on the points of `T`,
natural in `T` (`relativePicardFiberDegree_fromSpecResidueField_map`).

For a smooth proper geometrically connected family of curves `f`, its base change `f'` is again
such a family, and the comparison restricts to a natural isomorphism of presheaves of commutative
groups `Pic⁰_{X'/S'} ≅ Pic⁰_{X/S} ∘ Over.map g`
(`relativePicardDegreeZeroFunctorBaseChangeIso`), compatible with the inclusions into the relative
Picard presheaves. As `Over.map g` is left adjoint to `Over.pullback g`, an `S`-scheme `P`
representing `Pic⁰_{X/S}` base changes to an `S'`-scheme `P ×_S S'` representing `Pic⁰_{X'/S'}`
(`relativePicardDegreeZeroFunctorBaseChangeRepresentableBy`). For a curve over a field `k` and a
field extension `K` of `k`, this says that the base change to `K` of a `k`-scheme representing
`Pic⁰` of the curve represents `Pic⁰` of the base-changed curve.

## Main declarations

* `TauCeti.AlgebraicGeometry.relativePicardFiberDegree_relativePicardPresheafBaseChangeIso_hom_app`:
  the base change comparison of relative Picard presheaves preserves fibre degrees;
* `TauCeti.AlgebraicGeometry.relativePicardPresheafBaseChangeIso_hom_app_mem_iff`: it preserves
  and reflects degree zero on every geometric fibre;
* `TauCeti.AlgebraicGeometry.relativePicardFiberDegree_mk_eq_eulerDegree`,
  `TauCeti.AlgebraicGeometry.forall_relativePicardFiberDegree_mk_eq_iff_eulerDegree_eq`: at a
  point of `Spec L`, the fibre degree of a class on `X_L` is its degree over `L`;
* `TauCeti.AlgebraicGeometry.relativePicardFiberDegree_comp`,
  `TauCeti.AlgebraicGeometry.relativePicardFiberDegree_comp_of_quasiCompact_of_quasiSeparated`,
  `TauCeti.AlgebraicGeometry.relativePicardFiberDegree_eq_fromSpecResidueField`: the fibre degree
  at a field-valued point only depends on its image point;
* `TauCeti.AlgebraicGeometry.relativePicardFiberDegree_fromSpecResidueField_map`: the fibre degree
  at the residue field of a point is natural in the scheme;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFunctorBaseChangeIso`: `Pic⁰` of the base
  change of a family of curves is `Pic⁰` of the family restricted along `Over.map g`;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFunctorBaseChangeIso_hom_comp_ι`: it is the
  restriction of `relativePicardPresheafBaseChangeIso`;
* `TauCeti.AlgebraicGeometry.relativePicardDegreeZeroFunctorBaseChangeRepresentableBy`,
  `TauCeti.AlgebraicGeometry.isRepresentable_relativePicardDegreeZeroFunctor_baseChange`: a
  representing scheme of `Pic⁰` base changes to a representing scheme.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 8.1.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Sections 9.2 and 9.5.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S S' X : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)

section FiberDegree

/-- **The base change comparison preserves fibre degrees.** For `f : X ⟶ S`, `g : S' ⟶ S`,
a scheme `T` over `S'` and a point `ξ : Spec Ω ⟶ T`, the degree on the
fibre over `ξ` of a section of `T ↦ Pic(T ×_{S'} X') / Pic(T)` is the degree on the fibre over
`ξ` of its image in `T ↦ Pic(T ×_S X) / Pic(T)` under `relativePicardPresheafBaseChangeIso`. -/
-- Not `@[simp]`: `simp` rewrites the object `(Over.map g).op.obj T` by `Functor.op_obj`, after
-- which this left-hand side no longer matches.
theorem relativePicardFiberDegree_relativePicardPresheafBaseChangeIso_hom_app
    {T : (Over S')ᵒᵖ} {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ T.unop.left)
    (c : (relativePicardPresheaf (pullback.fst g f)).obj T) :
    relativePicardFiberDegree f (T := (Over.map g).op.obj T) ξ
        ((relativePicardPresheafBaseChangeIso f g).hom.app T c) =
      relativePicardFiberDegree (pullback.fst g f) ξ c := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  rw [relativePicardPresheafBaseChangeIso_hom_app_mk, relativePicardFiberDegree_mk,
    relativePicardFiberDegree_mk]
  -- The two fibres `Spec Ω ×_S X` and `Spec Ω ×_{S'} X'` are isomorphic over `Spec Ω`.
  let e : pullback (ξ ≫ ((Over.map g).obj T.unop).hom) f ⟶
      pullback (ξ ≫ T.unop.hom) (pullback.fst g f) :=
    (pullback.congrHom (by simp) rfl).hom ≫
      (pullbackRightPullbackFstIso g f (ξ ≫ T.unop.hom)).inv
  have he₁ : e ≫ pullback.fst (ξ ≫ T.unop.hom) (pullback.fst g f) =
      pullback.fst (ξ ≫ ((Over.map g).obj T.unop).hom) f := by
    simp [e]
  -- The isomorphism is compatible with the maps from the fibres to `X_T` and `X'_T`.
  have he₂ : e ≫ pullback.map (ξ ≫ T.unop.hom) (pullback.fst g f) T.unop.hom (pullback.fst g f) ξ
        (𝟙 _) (𝟙 S') (by simp) (by simp) =
      pullback.map (ξ ≫ ((Over.map g).obj T.unop).hom) f ((Over.map g).obj T.unop).hom f ξ
          (𝟙 X) (𝟙 S) (by simp) (by simp) ≫
        (pullbackRightPullbackFstIso g f T.unop.hom).inv := by
    rw [Category.assoc]
    exact (fiberToBaseChange_comp_pullbackRightPullbackFstIso_inv f g ξ).symm
  let _ : (pullback (ξ ≫ ((Over.map g).obj T.unop).hom) f).Over (Spec (.of Ω)) :=
    ⟨pullback.fst _ _⟩
  let _ : (pullback (ξ ≫ T.unop.hom) (pullback.fst g f)).Over (Spec (.of Ω)) := ⟨pullback.fst _ _⟩
  have h := LineBundleClass.eulerDegree_pullback_of_isIso (k := Ω) e he₁
    (LineBundleClass.pullback (pullback.map (ξ ≫ T.unop.hom) (pullback.fst g f) T.unop.hom
      (pullback.fst g f) ξ (𝟙 _) (𝟙 S') (by simp) (by simp)) a)
  rw [LineBundleClass.pullback_comp, he₂] at h
  rw [LineBundleClass.pullback_comp]
  exact h

/-- **The base change comparison preserves and reflects `Pic⁰`.** A section of
`T ↦ Pic(T ×_{S'} X') / Pic(T)` has degree zero on every geometric fibre
exactly when its image in `T ↦ Pic(T ×_S X) / Pic(T)` under
`relativePicardPresheafBaseChangeIso` does. -/
theorem relativePicardPresheafBaseChangeIso_hom_app_mem_iff
    {T : (Over S')ᵒᵖ} {c : (relativePicardPresheaf (pullback.fst g f)).obj T} :
    (relativePicardPresheafBaseChangeIso f g).hom.app T c ∈
        (relativePicardDegreeZeroSubfunctor f).obj ((Over.map g).op.obj T) ↔
      c ∈ (relativePicardDegreeZeroSubfunctor (pullback.fst g f)).obj T := by
  refine (mem_relativePicardDegreeZeroSubfunctor_obj_iff f).trans
    (Iff.trans ?_ (mem_relativePicardDegreeZeroSubfunctor_obj_iff _).symm)
  refine forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun ξ ↦ ?_
  exact Iff.of_eq (congrArg (· = 0)
    (relativePicardFiberDegree_relativePicardPresheafBaseChangeIso_hom_app f g (T := T) ξ c))

end FiberDegree

section FieldPoint

/-- At the identity point of a field spectrum, the fibre degree is the Euler degree of
the line bundle on the fibre itself. No finiteness assumption on the fibre is needed. -/
theorem relativePicardFiberDegree_mk_id_eq_eulerDegree {K : Type u} [Field K]
    (g : Spec (.of K) ⟶ S) (a : LineBundleClass (pullback g f)) :
    relativePicardFiberDegree f (T := Opposite.op (Over.mk g)) (𝟙 _) (QuotientGroup.mk a) =
      letI : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
      LineBundleClass.eulerDegree K a := by
  rw [relativePicardFiberDegree_mk]
  let γ : pullback (𝟙 (Spec (.of K)) ≫ g) f ⟶ pullback g f :=
    fiberToBaseChange f (T := Over.mk g) (𝟙 _)
  have : IsIso γ := by
    dsimp only [γ]
    rw [fiberToBaseChange_id]
    infer_instance
  let : (pullback g f).Over (Spec (.of K)) := ⟨pullback.fst g f⟩
  let : (pullback (𝟙 (Spec (.of K)) ≫ g) f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  have hγ : γ ≫ pullback.fst g f = pullback.fst (𝟙 (Spec (.of K)) ≫ g) f :=
    (fiberToBaseChange_fst f (T := Over.mk g) (𝟙 _)).trans (Category.comp_id _)
  exact LineBundleClass.eulerDegree_pullback_of_isIso (k := K) γ hγ a

open LineBundleClass in
/-- At a rational section of the test, the relative fibre degree equals the Euler degree of
the restricted class on the original family. -/
theorem relativePicardFiberDegree_at_section_of_field {K : Type u} [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) {T : Over (Spec (.of K))}
    (s : Spec (.of K) ⟶ T.left) (hs : s ≫ T.hom = 𝟙 _)
    (c : LineBundleClass (pullback f T.hom)) :
    relativePicardFiberDegree f (T := op T) s
        (QuotientGroup.mk (pullback (pullbackSymmetry T.hom f).hom c)) =
      letI : Y.Over (Spec (.of K)) := ⟨f⟩
      eulerDegree K (pullback (baseChangeSection T.hom s hs (Over.mk f)) c) := by
  let φ : Over.mk (𝟙 (Spec (.of K))) ⟶ T := Over.homMk s hs
  let j := Limits.pullback.snd (𝟙 (Spec (.of K))) f
  have hj : j ≫ f = Limits.pullback.fst (𝟙 (Spec (.of K))) f := by
    simpa [j] using (Limits.pullback.condition (f := 𝟙 (Spec (.of K))) (g := f)).symm
  have h := baseChangeMap_id_comp_pullbackSymmetry_hom f φ
  let : Y.Over (Spec (.of K)) := ⟨f⟩
  let : (Limits.pullback (𝟙 (Spec (.of K))) f).Over (Spec (.of K)) := ⟨Limits.pullback.fst _ _⟩
  have hdeg := relativePicardFiberDegree_map f φ.op (𝟙 (Spec (.of K)))
    (QuotientGroup.mk (pullback (pullbackSymmetry T.hom f).hom c))
  rw [relativePicardPresheaf_map_mk, Quiver.Hom.unop_op, ← baseChangeMap_def] at hdeg
  rw [pullback_comp, h, ← pullback_comp, relativePicardFiberDegree_mk_id_eq_eulerDegree,
    eulerDegree_pullback_of_isIso (k := K) j hj] at hdeg
  have hφ : φ.left = s := rfl
  simpa only [Category.id_comp, hφ] using hdeg.symm

/-- At a field-valued point of a test scheme, the degree is the Euler degree of the line-bundle
class pulled back to the fibre of the family `T ×[S] X ⟶ T` over the test scheme. -/
theorem relativePicardFiberDegree_mk_eq_eulerDegree_pullback
    {T : Over S} {K : Type u} [Field K] (ξ : Spec (.of K) ⟶ T.left)
    (a : LineBundleClass (pullback T.hom f)) :
    relativePicardFiberDegree f (T := op T) ξ (QuotientGroup.mk a) =
      letI : (pullback (pullback.fst T.hom f) ξ).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
      LineBundleClass.eulerDegree K
        (LineBundleClass.pullback (pullback.fst (pullback.fst T.hom f) ξ) a) := by
  rw [relativePicardFiberDegree_mk]
  let : (pullback (ξ ≫ T.hom) f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  let : (pullback (pullback.fst T.hom f) ξ).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  have H : IsPullback (fiberToBaseChange f ξ) (pullback.fst (ξ ≫ T.hom) f)
      (pullback.fst T.hom f) ξ :=
    IsPullback.pullback_map_fst (Category.comp_id (ξ ≫ T.hom)) (IsPullback.id_vert f)
  have h := LineBundleClass.eulerDegree_pullback_of_isIso (k := K)
    H.isoPullback.inv H.isoPullback_inv_snd
    (LineBundleClass.pullback (fiberToBaseChange f ξ) a)
  rw [LineBundleClass.pullback_comp, H.isoPullback_inv_fst] at h
  exact h.symm

/-- At the residue field of a point `t` of a test scheme `T`, the degree of the class of a line
bundle `L` on `T ×[S] X` is the Euler degree of `L` on the fibre of `T ×[S] X ⟶ T` over `t`. -/
theorem relativePicardFiberDegree_fromSpecResidueField_mk_eq_eulerDegree_fiber {T : Over S}
    (L : InvertibleSheaf (pullback T.hom f)) (t : T.left) :
    relativePicardFiberDegree f (T := op T) (T.left.fromSpecResidueField t)
        (QuotientGroup.mk (LineBundleClass.mk L)) =
      letI := (pullback.fst T.hom f).fiberOverSpecResidueField t
      ((InvertibleSheaf.pullback ((pullback.fst T.hom f).fiberι t)).obj L).eulerDegree
        (T.left.residueField t) := by
  refine (relativePicardFiberDegree_mk_eq_eulerDegree_pullback f _ _).trans ?_
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
  -- The fibre over `t` is by definition the pullback along `T.left.fromSpecResidueField t`, with
  -- inclusion `pullback.fst` and structure morphism `pullback.snd`; the two sides differ only by
  -- the eta rule `CommRingCat.of κ(t) = κ(t)`.
  rfl

/-- **At a field-valued point, the fibre degree is the degree on the fibre.** For a point
`g : Spec L ⟶ S` whose fibre `X_L = Spec L ×_S X` is quasi-compact and quasi-separated, the degree
of a line-bundle class on `X_L` on the fibre over any point `Spec Ω ⟶ Spec L` is its
Euler-characteristic degree `LineBundleClass.eulerDegree` over `L`: extending the ground field
does not change it. -/
theorem relativePicardFiberDegree_mk_eq_eulerDegree {L : Type u} [Field L] (g : Spec (.of L) ⟶ S)
    [CompactSpace ↥(pullback g f)] [QuasiSeparatedSpace ↥(pullback g f)] {Ω : Type u} [Field Ω]
    (ξ : Spec (.of Ω) ⟶ Spec (.of L)) (a : LineBundleClass (pullback g f)) :
    relativePicardFiberDegree f (T := Opposite.op (Over.mk g)) ξ (QuotientGroup.mk a) =
      letI : (pullback g f).Over (Spec (.of L)) := ⟨pullback.fst g f⟩
      LineBundleClass.eulerDegree L a := by
  let _ : (pullback g f).Over (Spec (.of L)) := ⟨pullback.fst g f⟩
  let _ : (pullback (pullback.fst (Over.mk g).hom f) ξ).Over (Spec (.of Ω)) := ⟨pullback.snd _ _⟩
  -- Make `ξ` the morphism of spectra of a field extension `L → Ω`.
  let _ : Algebra L Ω := (Spec.preimage ξ).hom.toAlgebra
  have hξ : Spec.map (CommRingCat.ofHom (algebraMap L Ω)) = ξ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  have H : IsPullback (pullback.fst (pullback.fst g f) ξ)
      (pullback.snd (pullback.fst g f) ξ) (pullback.fst g f)
      (Spec.map (CommRingCat.ofHom (algebraMap L Ω))) := by
    rw [hξ]
    exact IsPullback.of_hasPullback _ _
  rw [relativePicardFiberDegree_mk_eq_eulerDegree_pullback f (T := Over.mk g) ξ a]
  exact LineBundleClass.eulerDegree_pullback H a

/-- **Degree `d` on every geometric fibre over a field-valued point.** For a point
`g : Spec L ⟶ S` whose fibre `X_L = Spec L ×_S X` is quasi-compact and quasi-separated, a
line-bundle class on `X_L` has degree `d` on the fibre over every geometric point of `Spec L`
exactly when its Euler-characteristic degree `LineBundleClass.eulerDegree` over `L` is `d`. The
field `L` need not be perfect or algebraically closed. -/
theorem forall_relativePicardFiberDegree_mk_eq_iff_eulerDegree_eq {L : Type u} [Field L]
    (g : Spec (.of L) ⟶ S) [CompactSpace ↥(pullback g f)] [QuasiSeparatedSpace ↥(pullback g f)]
    {d : ℤ} (a : LineBundleClass (pullback g f)) :
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ Spec (.of L)),
        relativePicardFiberDegree f (T := Opposite.op (Over.mk g)) ξ (QuotientGroup.mk a) = d) ↔
      letI : (pullback g f).Over (Spec (.of L)) := ⟨pullback.fst g f⟩
      LineBundleClass.eulerDegree L a = d :=
  ⟨fun h ↦ (relativePicardFiberDegree_mk_eq_eulerDegree f g _ a).symm.trans
    (h (AlgebraicClosure L) (Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure L))))),
    fun h _ _ _ ξ ↦ (relativePicardFiberDegree_mk_eq_eulerDegree f g ξ a).trans h⟩

variable [QuasiCompact f] [QuasiSeparated f]

omit [QuasiCompact f] [QuasiSeparated f] in
/-- **The fibre degree is unchanged by extending the field of a point.** For a point
`ξ : Spec K ⟶ T` with quasi-compact, quasi-separated fibre and any morphism
`ψ : Spec Ω ⟶ Spec K`, the degree of a section of `T ↦ Pic(X_T) / Pic(T)` on the fibre over
`ψ ≫ ξ` is its degree on the fibre over `ξ`. -/
@[simp]
theorem relativePicardFiberDegree_comp {T : (Over S)ᵒᵖ} {K Ω : Type u} [Field K] [Field Ω]
    (ψ : Spec (.of Ω) ⟶ Spec (.of K)) (ξ : Spec (.of K) ⟶ T.unop.left)
    [hCompact : CompactSpace ↥(pullback (pullback.fst T.unop.hom f) ξ)]
    [hSep : QuasiSeparatedSpace ↥(pullback (pullback.fst T.unop.hom f) ξ)]
    (c : (relativePicardPresheaf f).obj T) :
    relativePicardFiberDegree f (ψ ≫ ξ) c = relativePicardFiberDegree f ξ c := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  let : Algebra K Ω := (Spec.preimage ψ).hom.toAlgebra
  have hψ : Spec.algebraMap K Ω = ψ := by
    rw [Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  let π := pullback.fst T.unop.hom f
  let : (pullback π ξ).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let : (pullback π (ψ ≫ ξ)).Over (Spec (.of Ω)) := ⟨pullback.snd _ _⟩
  let q : pullback π (ψ ≫ ξ) ⟶ pullback π ξ :=
    pullback.mapSnd π ξ (ψ ≫ ξ) ψ rfl
  have hq : q ≫ pullback.fst π ξ = pullback.fst π (ψ ≫ ξ) :=
    pullback.mapSnd_fst _ _ _ _ _
  have H : IsPullback q (pullback.snd π (ψ ≫ ξ)) (pullback.snd π ξ)
      (Spec.algebraMap K Ω) := by
    rw [hψ]
    exact isPullback_mapSnd_snd ψ ξ rfl π
  have h := LineBundleClass.eulerDegree_pullback (k := K) (K := Ω) (X := pullback π ξ)
    (Y := pullback π (ψ ≫ ξ)) H (LineBundleClass.pullback (pullback.fst π ξ) a)
  rw [LineBundleClass.pullback_comp, hq] at h
  rw [relativePicardFiberDegree_mk_eq_eulerDegree_pullback f (T := T.unop) (ψ ≫ ξ) a,
    relativePicardFiberDegree_mk_eq_eulerDegree_pullback f (T := T.unop) ξ a]
  exact h

/-- If `f` is quasi-compact and quasi-separated, extension of the field of a point preserves
the relative Picard degree. These hypotheses ensure the required properties of the fibre. -/
@[simp]
theorem relativePicardFiberDegree_comp_of_quasiCompact_of_quasiSeparated
    {T : (Over S)ᵒᵖ} {K Ω : Type u} [Field K] [Field Ω]
    (ψ : Spec (.of Ω) ⟶ Spec (.of K)) (ξ : Spec (.of K) ⟶ T.unop.left)
    (c : (relativePicardPresheaf f).obj T) :
    relativePicardFiberDegree f (ψ ≫ ξ) c = relativePicardFiberDegree f ξ c := by
  have : QuasiSeparatedSpace ↥(pullback (pullback.fst T.unop.hom f) ξ) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd _ ξ)
  exact relativePicardFiberDegree_comp f ψ ξ c

omit [QuasiCompact f] [QuasiSeparated f] in
/-- **The fibre degree only depends on the image point.** If the residue fibre is quasi-compact
and quasi-separated, the degree of a section of `T ↦ Pic(X_T) / Pic(T)` on the fibre over a point
`ξ : Spec Ω ⟶ T` with values in a field is its degree on the fibre over the residue field of the
image of `ξ`. -/
theorem relativePicardFiberDegree_eq_fromSpecResidueField {T : (Over S)ᵒᵖ} {Ω : Type u}
    [Field Ω] (ξ : Spec (.of Ω) ⟶ T.unop.left) (p : Spec (.of Ω))
    (t : T.unop.left) (hξ : ξ p = t)
    [hCompact : CompactSpace ↥(pullback (pullback.fst T.unop.hom f)
      (T.unop.left.fromSpecResidueField t))]
    [hSep : QuasiSeparatedSpace ↥(pullback (pullback.fst T.unop.hom f)
      (T.unop.left.fromSpecResidueField t))]
    (c : (relativePicardPresheaf f).obj T) :
    relativePicardFiberDegree f ξ c =
      relativePicardFiberDegree f (T.unop.left.fromSpecResidueField t) c := by
  subst t
  have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω _ ξ
  have hp : p = IsLocalRing.closedPoint Ω := Subsingleton.elim _ _
  subst p
  calc relativePicardFiberDegree f ξ c
      = relativePicardFiberDegree f (Spec.map (T.unop.left.descResidueField
          (Scheme.stalkClosedPointTo ξ)) ≫ T.unop.left.fromSpecResidueField
            (ξ (IsLocalRing.closedPoint Ω))) c := by rw [h]
    _ = _ := relativePicardFiberDegree_comp f _
      (T.unop.left.fromSpecResidueField (ξ (IsLocalRing.closedPoint Ω))) c
      (hCompact := hCompact) (hSep := hSep)

omit [QuasiCompact f] [QuasiSeparated f] in
/-- A residue point sent along a scheme morphism computes degree at its image residue point. -/
@[simp]
theorem relativePicardFiberDegree_fromSpecResidueField_comp {T : (Over S)ᵒᵖ} {Y : Scheme.{u}}
    (g : Y ⟶ T.unop.left) (t : Y)
    [CompactSpace ↥(pullback (pullback.fst T.unop.hom f)
      (T.unop.left.fromSpecResidueField (g t)))]
    [QuasiSeparatedSpace ↥(pullback (pullback.fst T.unop.hom f)
      (T.unop.left.fromSpecResidueField (g t)))]
    (c : (relativePicardPresheaf f).obj T) :
    relativePicardFiberDegree f (Y.fromSpecResidueField t ≫ g) c =
      relativePicardFiberDegree f (T.unop.left.fromSpecResidueField (g t)) c := by
  obtain ⟨p⟩ : Nonempty (Spec (Y.residueField t)) := inferInstance
  have hp : (Y.fromSpecResidueField t ≫ g) p = g t := by simp
  exact relativePicardFiberDegree_eq_fromSpecResidueField f _ p _ hp c

omit [QuasiCompact f] [QuasiSeparated f] in
/-- **Naturality of the fibre degree at a point.** For `φ : T ⟶ T'` in `(Over S)ᵒᵖ` and a point
`t` of `T'`, the degree of the pulled-back section at `t` is the degree of the original section
at `φ.unop.left t`, provided the latter residue fibre is quasi-compact and quasi-separated. -/
@[simp]
theorem relativePicardFiberDegree_fromSpecResidueField_map {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (t : T'.unop.left)
    [CompactSpace ↥(pullback (pullback.fst T.unop.hom f)
      (T.unop.left.fromSpecResidueField (φ.unop.left t)))]
    [QuasiSeparatedSpace ↥(pullback (pullback.fst T.unop.hom f)
      (T.unop.left.fromSpecResidueField (φ.unop.left t)))]
    (c : (relativePicardPresheaf f).obj T) :
    relativePicardFiberDegree f (Scheme.fromSpecResidueField (no_index T'.unop.left) t)
        ((relativePicardPresheaf f).map φ c) =
      relativePicardFiberDegree f (T.unop.left.fromSpecResidueField (φ.unop.left t)) c :=
  (relativePicardFiberDegree_map f φ _ c).trans
    (relativePicardFiberDegree_fromSpecResidueField_comp f φ.unop.left t c)

/-- Naturality of the residue fibre degree for a quasi-compact, quasi-separated morphism. -/
@[simp↓]
theorem relativePicardFiberDegree_fromSpecResidueField_map_of_quasiCompact_of_quasiSeparated
    {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T') (t : T'.unop.left)
    (c : (relativePicardPresheaf f).obj T) :
    relativePicardFiberDegree f (Scheme.fromSpecResidueField (no_index T'.unop.left) t)
        ((relativePicardPresheaf f).map φ c) =
      relativePicardFiberDegree f (T.unop.left.fromSpecResidueField (φ.unop.left t)) c := by
  have : QuasiSeparatedSpace ↥(pullback (pullback.fst T.unop.hom f)
      (T.unop.left.fromSpecResidueField (φ.unop.left t))) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd _ _)
  exact relativePicardFiberDegree_fromSpecResidueField_map f φ t c

/-- Degree zero can be checked on any jointly surjective family of schemes over the base. -/
theorem mem_relativePicardDegreeZeroSubfunctor_of_jointlySurjective {T : (Over S)ᵒᵖ}
    {c : (relativePicardPresheaf f).obj T} {ι : Type*} (U : ι → Over S)
    (g : ∀ i, U i ⟶ T.unop)
    (hsurj : ∀ t : T.unop.left, ∃ (i : ι) (y : (U i).left), (g i).left y = t)
    (hzero : ∀ i, (relativePicardPresheaf f).map (g i).op c ∈
      (relativePicardDegreeZeroSubfunctor f).obj (Opposite.op (U i))) :
    c ∈ (relativePicardDegreeZeroSubfunctor f).obj T := by
  rw [mem_relativePicardDegreeZeroSubfunctor_obj_iff]
  intro Ω _ _ ξ
  let t := ξ (IsLocalRing.closedPoint Ω)
  obtain ⟨i, y, hy⟩ := hsurj t
  let Y := (U i).left
  let b := g i
  have hb := hzero i
  let K : Type u := Y.residueField y
  let j : Spec (.of (AlgebraicClosure K)) ⟶ Spec (Y.residueField y) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) (AlgebraicClosure K)))
  have hd := (mem_relativePicardDegreeZeroSubfunctor_obj_iff f).mp hb
    (AlgebraicClosure K) (j ≫ Y.fromSpecResidueField y)
  have hd' := (relativePicardFiberDegree_comp_of_quasiCompact_of_quasiSeparated f
    (T := Opposite.op (U i)) (Ω := AlgebraicClosure K) (K := Y.residueField y) j
    (Y.fromSpecResidueField y) ((relativePicardPresheaf f).map b.op c)).symm.trans hd
  have hd'' := (relativePicardFiberDegree_fromSpecResidueField_map_of_quasiCompact_of_quasiSeparated
    f b.op y c).symm.trans hd'
  have : QuasiSeparatedSpace ↥(pullback (pullback.fst T.unop.hom f)
      (T.unop.left.fromSpecResidueField (b.left y))) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd _ _)
  exact (relativePicardFiberDegree_eq_fromSpecResidueField f ξ (IsLocalRing.closedPoint Ω)
    (b.left y) hy.symm c).trans hd''

end FieldPoint

section Smooth

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- **Base change of the degree-zero Picard functor.** For a smooth proper geometrically connected
family of curves `f : X ⟶ S` and `g : S' ⟶ S`, the degree-zero Picard functor `Pic⁰_{X'/S'}` of
the base change `X' = S' ×_S X ⟶ S'` is `Pic⁰_{X/S}` restricted to schemes over `S'` along
`Over.map g`. The isomorphism is the restriction of `relativePicardPresheafBaseChangeIso`, that is
pullback along `T ×_S X ≅ T ×_{S'} X'`
(`relativePicardDegreeZeroFunctorBaseChangeIso_hom_comp_ι`). -/
def relativePicardDegreeZeroFunctorBaseChangeIso :
    relativePicardDegreeZeroFunctor (pullback.fst g f) ≅
      (Over.map g).op ⋙ relativePicardDegreeZeroFunctor f where
  hom := relativePicardDegreeZeroFunctor.lift f (H := (Over.map g).op)
    (relativePicardDegreeZeroFunctorι (pullback.fst g f) ≫
      (relativePicardPresheafBaseChangeIso f g).hom) fun _ c ↦
        (relativePicardPresheafBaseChangeIso_hom_app_mem_iff f g).mpr
          (relativePicardDegreeZeroFunctorι_app_mem _ c)
  inv := relativePicardDegreeZeroFunctor.lift (pullback.fst g f) (H := 𝟭 _)
    (Functor.whiskerLeft (Over.map g).op (relativePicardDegreeZeroFunctorι f) ≫
      (relativePicardPresheafBaseChangeIso f g).inv) fun T c ↦
        (relativePicardPresheafBaseChangeIso_hom_app_mem_iff f g).mp <| by
          -- Membership is transported across the inverse of the full base change comparison.
          change (relativePicardPresheafBaseChangeIso f g).hom.app T
              ((relativePicardPresheafBaseChangeIso f g).inv.app T
                ((relativePicardDegreeZeroFunctorι f).app _ c)) ∈ _
          rw [Iso.inv_hom_id_app_apply]
          exact relativePicardDegreeZeroFunctorι_app_mem f c
  hom_inv_id := by
    ext1
    simp
  inv_hom_id := by
    ext1
    simp

/-- The base change isomorphism of `Pic⁰` sends a section `c` of `Pic⁰_{X'/S'}` to the section of
`Pic⁰_{X/S}` whose underlying relative Picard class is the image of `c` under
`relativePicardPresheafBaseChangeIso`. -/
-- Not `@[simp]`: `simp` rewrites the functor composite in the implicit type arguments of the
-- left-hand side by `Functor.comp_obj`, so it is not in simp-normal form.
theorem relativePicardDegreeZeroFunctorι_app_relativePicardDegreeZeroFunctorBaseChangeIso_hom_app
    {T : (Over S')ᵒᵖ} (c : (relativePicardDegreeZeroFunctor (pullback.fst g f)).obj T) :
    (relativePicardDegreeZeroFunctorι f).app (.op ((Over.map g).obj T.unop))
        ((relativePicardDegreeZeroFunctorBaseChangeIso f g).hom.app T c) =
      (relativePicardPresheafBaseChangeIso f g).hom.app T
        ((relativePicardDegreeZeroFunctorι (pullback.fst g f)).app T c) :=
  relativePicardDegreeZeroFunctorι_app_lift_app f (H := (Over.map g).op) _ _ T c

/-- The inverse base change isomorphism of `Pic⁰` sends a section `c` of `Pic⁰_{X/S}` over the
`S`-scheme underlying `T` to the section of `Pic⁰_{X'/S'}` whose underlying relative Picard class
is the image of `c` under the inverse of `relativePicardPresheafBaseChangeIso`. -/
-- Not `@[simp]`: `simp` rewrites the functor composite in the implicit type arguments of the
-- left-hand side by `Functor.comp_obj`, so it is not in simp-normal form.
theorem relativePicardDegreeZeroFunctorι_app_relativePicardDegreeZeroFunctorBaseChangeIso_inv_app
    {T : (Over S')ᵒᵖ}
    (c : ((Over.map g).op ⋙ relativePicardDegreeZeroFunctor f).obj T) :
    (relativePicardDegreeZeroFunctorι (pullback.fst g f)).app T
        ((relativePicardDegreeZeroFunctorBaseChangeIso f g).inv.app T c) =
      (relativePicardPresheafBaseChangeIso f g).inv.app T
        ((relativePicardDegreeZeroFunctorι f).app (.op ((Over.map g).obj T.unop)) c) :=
  relativePicardDegreeZeroFunctorι_app_lift_app (pullback.fst g f) (H := 𝟭 _) _ _ T c

/-- The base change isomorphism of `Pic⁰` is the restriction of the base change isomorphism of
the relative Picard presheaves. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeZeroFunctorBaseChangeIso_hom_comp_ι :
    (relativePicardDegreeZeroFunctorBaseChangeIso f g).hom ≫
        Functor.whiskerLeft (Over.map g).op (relativePicardDegreeZeroFunctorι f) =
      relativePicardDegreeZeroFunctorι (pullback.fst g f) ≫
        (relativePicardPresheafBaseChangeIso f g).hom :=
  relativePicardDegreeZeroFunctor.lift_comp_ι f (H := (Over.map g).op) _ _

/-- The inverse base change isomorphism of `Pic⁰` is the restriction of the inverse base change
isomorphism of the relative Picard presheaves. -/
@[reassoc (attr := simp)]
theorem relativePicardDegreeZeroFunctorBaseChangeIso_inv_comp_ι :
    (relativePicardDegreeZeroFunctorBaseChangeIso f g).inv ≫
        relativePicardDegreeZeroFunctorι (pullback.fst g f) =
      Functor.whiskerLeft (Over.map g).op (relativePicardDegreeZeroFunctorι f) ≫
        (relativePicardPresheafBaseChangeIso f g).inv :=
  relativePicardDegreeZeroFunctor.lift_comp_ι' (pullback.fst g f) _ _

/-- **A representing scheme of `Pic⁰` base changes to a representing scheme.** For a smooth proper
geometrically connected family of curves `f : X ⟶ S`, if the `S`-scheme `P` represents
`Pic⁰_{X/S}`, then `P_{S'} = P ×_S S'` represents `Pic⁰_{X'/S'}` of the base change
`X' = S' ×_S X ⟶ S'`. -/
def relativePicardDegreeZeroFunctorBaseChangeRepresentableBy {P : Over S}
    (e : (relativePicardDegreeZeroFunctor f ⋙ forget CommGrpCat).RepresentableBy P) :
    (relativePicardDegreeZeroFunctor (pullback.fst g f) ⋙ forget CommGrpCat).RepresentableBy
      ((Over.pullback g).obj P) :=
  (Over.mapPullbackAdj g).representableByCompOfIso
    (relativePicardDegreeZeroFunctorBaseChangeIso f g) e

/-- If `Pic⁰_{X/S}` of a smooth proper geometrically connected family of curves is representable,
so is `Pic⁰` of its base change along any `g : S' ⟶ S`. -/
theorem isRepresentable_relativePicardDegreeZeroFunctor_baseChange
    [(relativePicardDegreeZeroFunctor f ⋙ forget CommGrpCat).IsRepresentable] :
    (relativePicardDegreeZeroFunctor (pullback.fst g f) ⋙ forget CommGrpCat).IsRepresentable :=
  (relativePicardDegreeZeroFunctorBaseChangeRepresentableBy f g
    (Functor.representableBy _)).isRepresentable

end Smooth

end

end TauCeti.AlgebraicGeometry
