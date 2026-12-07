/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.CategoryTheory.Subfunctor.Basic
public import TauCeti.RingTheory.Grassmannian.Chart.Locus
public import TauCeti.RingTheory.Grassmannian.Localization

/-!
# The Grassmannian as a functor on the affine site

Let `M` be a module over a commutative ring `R`. Mathlib's Grassmannian functor
`Module.Grassmannian.functor k` sends a commutative `R`-algebra `A` to the set
`G(k, A ⊗[R] M; A)` of submodules of `A ⊗[R] M` with finite projective quotient of rank `k`.
Read as a presheaf on the algebraic affine site `(CommAlgCat R)ᵒᵖ`, it has the three properties
asked of a scheme in the functor-of-points sense, and this file proves them using only commutative
algebra: it is a sheaf for the algebraic Zariski topology, its standard charts are open
subfunctors represented by algebras, and the charts cover it Zariski-locally. No finiteness
assumption on `M` is needed, and the sheaf property holds for `M` in any universe.

For `x : Fin k → M`, the chart at `x` consists over `A` of the points `N` for which the images of
the `1 ⊗ₜ x i` form a basis of `(A ⊗[R] M) ⧸ N` (`Module.Grassmannian.chartFunctor`). At a point
`N` over `A`, it is the affine open `D(chartLocus N (1 ⊗ₜ x))` cut out by the zeroth Fitting ideal
of the cokernel of `A^k → (A ⊗[R] M) ⧸ N`, and it is represented by the chart algebra
`Module.Grassmannian.ChartAlgebra R x`.

## Main results

* `Module.Grassmannian.isSheaf_functor`: the Grassmannian functor is a Zariski sheaf on the affine
  site. The gluing is `Module.Grassmannian.exists_map_eq_of_isLocalized_span`.
* `Module.Grassmannian.isOpenSubfunctor_chartFunctor`: each chart is an open subfunctor, at `N`
  the affine open `D(chartLocus N (1 ⊗ₜ x))`.
* `Module.Grassmannian.chartRepresentableBy`, `Module.Grassmannian.isRepresentable_chartFunctor`:
  each chart is represented by its chart algebra.
* `Module.Grassmannian.jointlySurjectiveZariski_chartFunctor`: the charts are Zariski-jointly
  surjective.
* `Module.Grassmannian.isLocallyRepresentable`: hence the Grassmannian is a FOP scheme.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.11.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R) and
  [Tag 089T](https://stacks.math.columbia.edu/tag/089T).
-/

public section

universe u v

open CategoryTheory Opposite TensorProduct _root_.CommAlgCat TauCeti.CommAlgCat
  TauCeti.FunctorOfPoints

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {k : ℕ}

/-! ### The sheaf property -/

section Sheaf

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- Points `xᵢ` of the Grassmannian over the localizations `A[1/fᵢ]` at a family generating the unit
ideal glue uniquely to a point over `A`, provided they are compatible in the sense of the sheaf
condition: any two maps `A[1/fᵢ] ⟶ B`, `A[1/fⱼ] ⟶ B` agreeing on `A` carry `xᵢ` and `xⱼ` to the
same point over `B`. -/
private theorem existsUnique_of_arrowsCompatible {A : CommAlgCat.{u} R} {n : ℕ} (f : Fin n → A)
    (hf : Ideal.span (Set.range f) = ⊤)
    (x : ∀ i, G(k, Localization.Away (f i) ⊗[R] M; Localization.Away (f i)))
    (hx : ∀ (i j : Fin n) (B : CommAlgCat.{u} R) (gi : of R (Localization.Away (f i)) ⟶ B)
      (gj : of R (Localization.Away (f j)) ⟶ B),
      principalLocalizationMap A (f i) ≫ gi = principalLocalizationMap A (f j) ≫ gj →
        map gi.hom (x i) = map gj.hom (x j)) :
    ∃! t : G(k, A ⊗[R] M; A), ∀ i, map (principalLocalizationMap A (f i)).hom t = x i := by
  -- Index the denominators by their values `r ∈ s`, choosing one index `ι r` for each value.
  set s := Set.range f
  choose ι hι using fun r : s ↦ r.property
  have (r : s) : IsLocalization.Away r.val (Localization.Away (f (ι r))) := by
    rw [← hι r]
    infer_instance
  -- Compatibility on `A[1/fᵢ] ⊗[A] A[1/fⱼ]` is the hypothesis of the gluing lemma.
  have hcompat (r r' : s) :
      map (Algebra.TensorProduct.includeLeft : Localization.Away (f (ι r)) →ₐ[R]
          Localization.Away (f (ι r)) ⊗[A] Localization.Away (f (ι r'))) (x (ι r)) =
        map ((Algebra.TensorProduct.includeRight : Localization.Away (f (ι r')) →ₐ[A]
          Localization.Away (f (ι r)) ⊗[A] Localization.Away (f (ι r'))).restrictScalars R)
          (x (ι r')) :=
    hx (ι r) (ι r') (of R (Localization.Away (f (ι r)) ⊗[A] Localization.Away (f (ι r'))))
      (ofHom _) (ofHom _) (by
        ext a
        simp only [_root_.CommAlgCat.hom_comp, hom_ofHom, AlgHom.comp_apply]
        rw [principalLocalizationMap_hom_apply, principalLocalizationMap_hom_apply]
        exact DFunLike.congr_fun Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap a)
  have hloc (g : A) : (principalLocalizationMap A g).hom =
      IsScalarTower.toAlgHom R A (Localization.Away g) :=
    AlgHom.ext (principalLocalizationMap_hom_apply A g)
  have huniq (t t' : G(k, A ⊗[R] M; A))
      (ht : ∀ i, map (principalLocalizationMap A (f i)).hom t = x i)
      (ht' : ∀ i, map (principalLocalizationMap A (f i)).hom t' = x i) : t = t' :=
    eq_of_isLocalized_span (B := fun r : s ↦ Localization.Away (f (ι r))) s hf fun r ↦ by
      rw [← hloc, ht, ht']
  obtain ⟨t, ht⟩ := exists_map_eq_of_isLocalized_span
    (B := fun r : s ↦ Localization.Away (f (ι r))) s (fun r ↦ x (ι r)) hf hcompat
  -- For every index `i`, the index `j` chosen for the value `f i` has the same localization, up
  -- to the map `awayLift`, so `t` restricts to `x i` as well as to `x j`.
  have ht' (i : Fin n) : map (principalLocalizationMap A (f i)).hom t = x i := by
    set j := ι ⟨f i, i, rfl⟩
    have he : IsUnit (principalLocalizationMap A (f i) (f j)) := by
      rw [hι ⟨f i, i, rfl⟩]
      exact isUnit_principalLocalizationMap_comp_apply (f i) (𝟙 _)
    have hje := principalLocalizationMap_awayLift (f j) (principalLocalizationMap A (f i)) he
    have h := hx i j _ (𝟙 _) (awayLift (f j) (principalLocalizationMap A (f i)) he)
      (by rw [Category.comp_id, hje])
    rw [_root_.CommAlgCat.hom_id, map_id] at h
    rw [h, ← ht ⟨f i, i, rfl⟩, ← hloc, ← map_comp, ← _root_.CommAlgCat.hom_comp, hje]
  exact ⟨t, ht', fun t'' ht'' ↦ huniq _ _ ht'' ht'⟩

variable (k) in
/-- **The Grassmannian is a Zariski sheaf.** The Grassmannian functor `A ↦ G(k, A ⊗[R] M; A)`,
read as a presheaf on the affine site `(CommAlgCat R)ᵒᵖ`, is a sheaf for the algebraic Zariski
topology: points over the localizations at a family generating the unit ideal that agree on the
overlaps glue uniquely. -/
theorem isSheaf_functor :
    Presheaf.IsSheaf (zariskiTopology R) (unopUnop _ ⋙ functor.{u, v, u} (R := R) (M := M) k) := by
  rw [isSheaf_iff_isSheaf_of_type, ← zariskiCoverage_toGrothendieck, Presieve.isSheaf_coverage]
  intro X S hS
  rw [zariskiCoverage_toPrecoverage] at hS
  obtain ⟨n, f, hf, rfl⟩ := mem_zariskiPrecoverage_iff.1 hS
  rw [principalLocalizationPresieve_eq_ofArrows, Presieve.isSheafFor_arrows_iff]
  intro x hx
  exact existsUnique_of_arrowsCompatible f hf x fun i j B gi gj h ↦
    hx i j (op B) gi.op gj.op congr($(h).op)

end Sheaf

/-! ### The charts -/

section Chart

variable {M : Type u} [AddCommGroup M] [Module R M]

variable (R) in
/-- **The charts of the Grassmannian are open subfunctors.** Over a point `N` of the Grassmannian
over `A`, the chart at `x : Fin k → M` is the affine open `D(chartLocus N (1 ⊗ₜ x))`. -/
theorem isOpenSubfunctor_chartFunctor (x : Fin k → M) :
    IsOpenSubfunctor ((chartFunctor.{u, u, u} R x).whiskerLeft (unopUnop _)) :=
  (isOpenSubfunctor_iff _).2 fun A (N : G(k, A ⊗[R] M; A)) ↦
    ⟨chartLocus N fun i ↦ (1 : A) ⊗ₜ[R] x i, fun _ φ ↦ by
      rw [Subfunctor.mem_whiskerLeft_obj_iff]
      exact (mem_chartFunctor_obj_iff x _ _).trans (map_mem_chart_iff φ.hom N x)⟩

variable (R) in
/-- The chart of the Grassmannian at `x : Fin k → M`, as a subfunctor of the presheaf on the affine
site, is represented by the chart algebra `ChartAlgebra R x`: maps `ChartAlgebra R x ⟶ A` of
test algebras are the points of the chart over `A`. -/
noncomputable def chartRepresentableBy (x : Fin k → M) :
    ((chartFunctor.{u, u, u} R x).whiskerLeft (unopUnop _)).toFunctor.RepresentableBy
      (op (of R (ChartAlgebra R x))) where
  homEquiv {X} := ((opEquiv X _).trans (chartCorepresentableBy x).homEquiv).trans
    (Set.equivOfEq (Subfunctor.whiskerLeft_obj (unopUnop _) (chartFunctor R x) (op X)).symm)
  homEquiv_comp f g :=
    Subtype.ext congr(($((chartCorepresentableBy x).homEquiv_comp f.unop g.unop)).val)

/-- The point of the chart over `A` attached to a map `ChartAlgebra R x ⟶ A` is the one given by
the corepresentation of the chart on `R`-algebras. -/
theorem coe_chartRepresentableBy_homEquiv_apply (x : Fin k → M) {X : (CommAlgCat.{u} R)ᵒᵖ}
    (g : X ⟶ op (of R (ChartAlgebra R x))) :
    ((chartRepresentableBy R x).homEquiv g).val =
      ((chartCorepresentableBy x).homEquiv g.unop).val :=
  (rfl)

variable (R) in
/-- The chart of the Grassmannian at `x : Fin k → M` is a representable subfunctor. -/
theorem isRepresentable_chartFunctor (x : Fin k → M) :
    ((chartFunctor.{u, u, u} R x).whiskerLeft (unopUnop _)).toFunctor.IsRepresentable :=
  (chartRepresentableBy R x).isRepresentable

variable (R M k) in
/-- **The charts cover the Grassmannian.** Every point of the Grassmannian over `A` lies in some
chart after restriction to each member of a principal-localization cover of `A`. -/
theorem jointlySurjectiveZariski_chartFunctor :
    JointlySurjectiveZariski
      fun x : Fin k → M ↦ (chartFunctor.{u, u, u} R x).whiskerLeft (unopUnop _) := by
  rw [jointlySurjectiveZariski_iff]
  intro A (N : G(k, A ⊗[R] M; A))
  -- The chart loci generate the unit ideal; take finitely many of their elements doing so.
  have hN := iSup_chartLocus_tmul_eq_top N
  rw [Submodule.iSup_eq_span, Ideal.span_eq_top_iff_finite] at hN
  obtain ⟨t, hts, ht⟩ := hN
  refine ⟨t.card, fun i ↦ (t.equivFin.symm i).val, ?_, fun i ↦ ?_⟩
  · convert ht
    ext a
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (t.equivFin.symm i).property,
      fun ha ↦ ⟨t.equivFin ⟨a, ha⟩, by simp⟩⟩
  · obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (hts (t.equivFin.symm i).property)
    refine ⟨x, ?_⟩
    rw [Subfunctor.mem_whiskerLeft_obj_iff]
    refine (mem_chartFunctor_obj_iff x _ _).2 <| (map_mem_chart_iff _ N x).2 <|
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx) ?_
    exact isUnit_principalLocalizationMap_comp_apply _ (𝟙 _)

end Chart

variable {M : Type u} [AddCommGroup M] [Module R M]

variable (R M k) in
/-- **The Grassmannian is a FOP scheme.** For every `R`-module `M`, the Grassmannian functor
`A ↦ G(k, A ⊗[R] M; A)` is a Zariski sheaf covered by its charts, which are open and
representable. -/
theorem isLocallyRepresentable :
    IsLocallyRepresentable (unopUnop (CommAlgCat.{u} R) ⋙ functor (R := R) (M := M) k) :=
  ⟨isSheaf_functor k, ⟨Fin k → M, _, isOpenSubfunctor_chartFunctor R,
    isRepresentable_chartFunctor R,
    jointlySurjectiveZariski_chartFunctor (R := R) (M := M) (k := k)⟩⟩

end Module.Grassmannian
