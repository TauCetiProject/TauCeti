/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Subdivision.Relative
public import Mathlib.AlgebraicTopology.SimplicialSet.NonsingularColimit

/-!
# Barycentric realization of the subdivision of a nonsingular simplicial set

A simplicial set `X` is nonsingular when each of its nondegenerate simplices is embedded,
and it is then the colimit of the standard simplices of its nondegenerate simplices along
their face inclusions (`SSet.isColimitCoconeN'`). Subdivision and realization preserve
this colimit, and the barycentric homeomorphisms of subdivided standard simplices commute
with injective simplex operators. They therefore glue to a homeomorphism
`SSet.sdRealizationHomeomorph X : |sd X| ≃ₜ |X|`, and the straight-line homotopies from
them to the realized last-vertex maps glue to a homotopy `SSet.sdRealizationHomotopy X`
from that homeomorphism to the realization of the last-vertex map `sd X ⟶ X`. Both are
compatible with monomorphisms of nonsingular simplicial sets, in particular with
subcomplex inclusions.

For a subcomplex `A` of `X`, precomposition with the realized last-vertex map is then a
bijection between homotopy classes of maps `|X| → T` that are constant on `|A|`, relative to
`|A|`, and homotopy classes of maps `|sd X| → T` that are constant on `|sd A|`, relative to
`|sd A|` (`SSet.Subcomplex.lastVertexRelativeHomotopyClassEquiv`). This extends the
comparison for a single standard simplex and its boundary in
`TauCeti.AlgebraicTopology.SimplicialSet.Realization.Subdivision.Relative` to the
subdivided simplicial sets that occur in iterated subdivision.

The gluing follows the treatment of nonsingular (polyhedral) simplicial sets in
J. F. Jardine, *Simplicial approximation*, Theory Appl. Categ. 12 (2004), and the
barycentre/last-vertex comparison there.
-/

public noncomputable section

universe u v

open CategoryTheory Limits Convexity
open scoped Simplicial

namespace SSet

/-- The barycentric comparison of a subdivided standard simplex, as an isomorphism of
realizations. -/
private def sdRealizationIsoStdSimplex (n : ℕ) :
    toTop.obj (sd.obj (Δ[n] : SSet.{u})) ≅ toTop.obj Δ[n] :=
  TopCat.isoOfHomeo ((TauCeti.SSet.stdSimplex.sdRealizationHomeomorph n).trans
    (SimplexCategory.toTopHomeo ⦋n⦌).symm)

private lemma sdRealizationIsoStdSimplex_hom_apply (n : ℕ)
    (z : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    (sdRealizationIsoStdSimplex n).hom z =
      (SimplexCategory.toTopHomeo ⦋n⦌).symm
        (TauCeti.SSet.stdSimplex.sdRealizationHomeomorph n z) := (rfl)

private lemma sdRealizationIsoStdSimplex_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) [Mono f] :
    toTop.map (sd.map (SSet.stdSimplex.map f)) ≫ (sdRealizationIsoStdSimplex.{u} m).hom =
      (sdRealizationIsoStdSimplex n).hom ≫ toTop.map (SSet.stdSimplex.map f) := by
  ext z
  simp only [TopCat.comp_app, sdRealizationIsoStdSimplex_hom_apply]
  rw [TauCeti.SSet.stdSimplex.sdRealizationHomeomorph_naturality f
    (SimplexCategory.mono_iff_injective.1 inferInstance),
    SimplexCategory.toTopHomeo_symm_naturality_apply]

/-- The barycentre/last-vertex homotopy of a standard simplex pushed forward along a
simplex, curried as a family of paths. -/
private def simplexPaths {X : SSet.{u}} {n : ℕ} (σ : Δ[n] ⟶ X) :
    C(toTop.obj (sd.obj (Δ[n] : SSet.{u})), C(unitInterval, toTop.obj X)) :=
  ContinuousMap.curry (((toTop.map σ).hom.comp
    ((ContinuousMap.ofClass (SimplexCategory.toTopHomeo ⦋n⦌).symm).comp
      (TauCeti.SSet.stdSimplex.sdRealizationHomotopy n).toContinuousMap)).comp
    ContinuousMap.prodSwap)

private lemma simplexPaths_apply {X : SSet.{u}} {n : ℕ} (σ : Δ[n] ⟶ X)
    (z : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) (τ : unitInterval) :
    simplexPaths σ z τ = toTop.map σ ((SimplexCategory.toTopHomeo ⦋n⦌).symm
      (TauCeti.SSet.stdSimplex.sdRealizationHomotopy n (τ, z))) := (rfl)

private lemma simplexPaths_naturality {X : SSet.{u}} {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) [Mono f]
    (σ : Δ[m] ⟶ X)
    (z : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    simplexPaths σ (toTop.map (sd.map (SSet.stdSimplex.map f)) z) =
      simplexPaths (SSet.stdSimplex.map f ≫ σ) z := by
  ext τ
  rw [simplexPaths_apply, simplexPaths_apply,
    TauCeti.SSet.stdSimplex.sdRealizationHomotopy_naturality f
      (SimplexCategory.mono_iff_injective.1 inferInstance),
    SimplexCategory.toTopHomeo_symm_naturality_apply, Functor.map_comp, TopCat.comp_app]

variable (X : SSet.{u}) [X.Nonsingular]

/-- The barycentric comparisons of the subdivided nondegenerate simplices of a
nonsingular simplicial set, as a natural isomorphism of diagrams. -/
private def sdRealizationNatIso :
    X.functorN' ⋙ sd ⋙ toTop ≅ X.functorN' ⋙ toTop :=
  NatIso.ofComponents (fun s ↦ sdRealizationIsoStdSimplex s.dim)
    (fun f ↦ sdRealizationIsoStdSimplex_naturality (N.monoOfLE (leOfHom f)))

/-- Subdivision and realization preserve the colimit of the nondegenerate simplices. -/
private def isColimitSd : IsColimit ((sd ⋙ toTop).mapCocone X.coconeN') :=
  isColimitOfPreserves (sd ⋙ toTop) X.isColimitCoconeN'

/-- Realization preserves the colimit of the nondegenerate simplices. -/
private def isColimitToTop : IsColimit (toTop.mapCocone X.coconeN') :=
  isColimitOfPreserves toTop X.isColimitCoconeN'

/-- The barycentric homeomorphism between the realization of the subdivision of a
nonsingular simplicial set and its realization. -/
def sdRealizationHomeomorph : toTop.obj (sd.obj X) ≃ₜ toTop.obj X :=
  TopCat.homeoOfIso ((isColimitSd X).coconePointsIsoOfNatIso (isColimitToTop X)
    (sdRealizationNatIso X))

variable {X}

private lemma sdRealizationHomeomorph_toTop_map_sd_map_simplex (s : X.N)
    (z : toTop.obj (sd.obj (Δ[s.dim] : SSet.{u}))) :
    X.sdRealizationHomeomorph (toTop.map (sd.map (yonedaEquiv.symm s.simplex)) z) =
      toTop.map (yonedaEquiv.symm s.simplex) ((SimplexCategory.toTopHomeo ⦋s.dim⦌).symm
        (TauCeti.SSet.stdSimplex.sdRealizationHomeomorph s.dim z)) :=
  ConcreteCategory.congr_hom ((isColimitSd X).comp_coconePointsIsoOfNatIso_hom
    (isColimitToTop X) (sdRealizationNatIso X) s) z

/-- On the subdivision of an embedded simplex, the barycentric homeomorphism is the
barycentric homeomorphism of the standard simplex, followed by the simplex. -/
@[simp]
theorem sdRealizationHomeomorph_toTop_map_sd_map {n : ℕ} (σ : Δ[n] ⟶ X) [Mono σ]
    (z : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    X.sdRealizationHomeomorph (toTop.map (sd.map σ) z) =
      toTop.map σ ((SimplexCategory.toTopHomeo ⦋n⦌).symm
        (TauCeti.SSet.stdSimplex.sdRealizationHomeomorph n z)) := by
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective σ
  exact sdRealizationHomeomorph_toTop_map_sd_map_simplex (N.mk x (mem_nonDegenerate_of_mono x)) z

/-- Two continuous maps out of the realization of the subdivision of a nonsingular
simplicial set agree once they agree on the subdivisions of its embedded simplices. -/
private lemma continuousMap_ext_sd {T : TopCat.{u}} {f g : C(toTop.obj (sd.obj X), T)}
    (h : ∀ {n : ℕ} (σ : Δ[n] ⟶ X) [Mono σ] (z : toTop.obj (sd.obj (Δ[n] : SSet.{u}))),
      f (toTop.map (sd.map σ) z) = g (toTop.map (sd.map σ) z)) :
    f = g := by
  have hfg : TopCat.ofHom f = TopCat.ofHom g := (isColimitSd X).hom_ext fun s ↦ by
    have := Nonsingular.mono' s.simplex s.nonDegenerate
    ext z
    exact h (yonedaEquiv.symm s.simplex) z
  exact congrArg TopCat.Hom.hom hfg

/-- The barycentre/last-vertex homotopies of the subdivided nondegenerate simplices,
curried, as a cocone with vertex the space of paths in the realization. -/
private def sdRealizationHomotopyCocone : Cocone (X.functorN' ⋙ sd ⋙ toTop) where
  pt := TopCat.of C(unitInterval, toTop.obj X)
  ι :=
    { app s := TopCat.ofHom (simplexPaths (yonedaEquiv.symm s.simplex))
      naturality {s t} f := by
        ext z : 1
        have h := simplexPaths_naturality (N.monoOfLE (leOfHom f))
          (yonedaEquiv.symm t.simplex) z
        rw [N.stdSimplex_map_monoOfLE_yonedaEquiv_symm_simplex] at h
        exact h }

variable (X) in
/-- The glued barycentre/last-vertex homotopies, as a family of paths. -/
private def sdRealizationHomotopyCurry :
    C(toTop.obj (sd.obj X), C(unitInterval, toTop.obj X)) :=
  ((isColimitSd X).desc sdRealizationHomotopyCocone).hom

private lemma sdRealizationHomotopyCurry_toTop_map_sd_map {n : ℕ} (σ : Δ[n] ⟶ X) [Mono σ]
    (z : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    sdRealizationHomotopyCurry X (toTop.map (sd.map σ) z) = simplexPaths σ z := by
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective σ
  exact ConcreteCategory.congr_hom ((isColimitSd X).fac sdRealizationHomotopyCocone
    (N.mk x (mem_nonDegenerate_of_mono x))) z

variable (X) in
/-- The barycentric homeomorphism of a nonsingular simplicial set is homotopic to the
realization of its last-vertex map. On each subdivided nondegenerate simplex the
homotopy is the straight-line homotopy of the standard simplex. -/
def sdRealizationHomotopy :
    (ContinuousMap.ofClass X.sdRealizationHomeomorph).Homotopy
      (toTop.map (TauCeti.SSet.lastVertex.app X)).hom where
  toContinuousMap := (ContinuousMap.uncurry (sdRealizationHomotopyCurry X)).comp
    ContinuousMap.prodSwap
  map_zero_left z := by
    have h := continuousMap_ext_sd (T := toTop.obj X)
      (f := ⟨fun z ↦ sdRealizationHomotopyCurry X z 0, by fun_prop⟩)
      (g := ContinuousMap.ofClass X.sdRealizationHomeomorph) fun σ _ z ↦ by
        simp [sdRealizationHomotopyCurry_toTop_map_sd_map, simplexPaths_apply,
          sdRealizationHomeomorph_toTop_map_sd_map]
    exact DFunLike.congr_fun h z
  map_one_left z := by
    have h := continuousMap_ext_sd (T := toTop.obj X)
      (f := ⟨fun z ↦ sdRealizationHomotopyCurry X z 1, by fun_prop⟩)
      (g := (toTop.map (TauCeti.SSet.lastVertex.app X)).hom) fun {n} σ _ z ↦ by
        have hσ := ConcreteCategory.congr_hom
          (congrArg toTop.map (TauCeti.SSet.lastVertex.naturality σ)) z
        simp only [Functor.id_obj, Functor.id_map, Functor.map_comp, TopCat.comp_app] at hσ
        simp [sdRealizationHomotopyCurry_toTop_map_sd_map, simplexPaths_apply,
          TauCeti.SSet.stdSimplex.lastVertexRealization_apply, hσ]
    exact DFunLike.congr_fun h z

/-- On the subdivision of an embedded simplex, the homotopy is the barycentre/last-vertex
homotopy of the standard simplex, followed by the simplex. -/
@[simp]
theorem sdRealizationHomotopy_toTop_map_sd_map {n : ℕ} (σ : Δ[n] ⟶ X) [Mono σ]
    (t : unitInterval) (z : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    X.sdRealizationHomotopy (t, toTop.map (sd.map σ) z) =
      toTop.map σ ((SimplexCategory.toTopHomeo ⦋n⦌).symm
        (TauCeti.SSet.stdSimplex.sdRealizationHomotopy n (t, z))) :=
  congrArg (fun φ : C(unitInterval, toTop.obj X) ↦ φ t)
    (sdRealizationHomotopyCurry_toTop_map_sd_map σ z)

section Naturality

variable {Y : SSet.{u}} [Y.Nonsingular] (f : X ⟶ Y) [Mono f]

/-- The barycentric homeomorphism commutes with monomorphisms of nonsingular simplicial
sets. -/
theorem sdRealizationHomeomorph_naturality (z : toTop.obj (sd.obj X)) :
    Y.sdRealizationHomeomorph (toTop.map (sd.map f) z) =
      toTop.map f (X.sdRealizationHomeomorph z) := by
  have h := continuousMap_ext_sd (T := toTop.obj Y)
    (f := (ContinuousMap.ofClass Y.sdRealizationHomeomorph).comp (toTop.map (sd.map f)).hom)
    (g := (toTop.map f).hom.comp (ContinuousMap.ofClass X.sdRealizationHomeomorph))
    fun σ _ z ↦ by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass]
      rw [← TopCat.comp_app, ← Functor.map_comp, ← Functor.map_comp,
        sdRealizationHomeomorph_toTop_map_sd_map, sdRealizationHomeomorph_toTop_map_sd_map,
        Functor.map_comp, TopCat.comp_app]
  exact DFunLike.congr_fun h z

/-- The barycentre/last-vertex homotopy commutes with monomorphisms of nonsingular
simplicial sets. -/
theorem sdRealizationHomotopy_naturality (t : unitInterval) (z : toTop.obj (sd.obj X)) :
    Y.sdRealizationHomotopy (t, toTop.map (sd.map f) z) =
      toTop.map f (X.sdRealizationHomotopy (t, z)) := by
  have h := continuousMap_ext_sd (T := toTop.obj Y)
    (f := ⟨fun z ↦ Y.sdRealizationHomotopy (t, toTop.map (sd.map f) z), by fun_prop⟩)
    (g := ⟨fun z ↦ toTop.map f (X.sdRealizationHomotopy (t, z)), by fun_prop⟩)
    fun σ _ z ↦ by
      simp only [ContinuousMap.coe_mk]
      rw [← TopCat.comp_app, ← Functor.map_comp, ← Functor.map_comp,
        sdRealizationHomotopy_toTop_map_sd_map, sdRealizationHomotopy_toTop_map_sd_map,
        Functor.map_comp, TopCat.comp_app]
  exact DFunLike.congr_fun h z

end Naturality

end SSet

namespace SSet.Subcomplex

variable {X : SSet.{u}} (A : X.Subcomplex)

/-- The realized last-vertex map sends the realized subdivided subcomplex into the
realized subcomplex. -/
theorem mapsTo_toTop_map_lastVertex :
    Set.MapsTo (toTop.map (TauCeti.SSet.lastVertex.app X))
      (Set.range (toTop.map (sd.map A.ι))) (Set.range (toTop.map A.ι)) := by
  rintro _ ⟨w, rfl⟩
  refine ⟨toTop.map (TauCeti.SSet.lastVertex.app A) w, ?_⟩
  have h := ConcreteCategory.congr_hom
    (congrArg toTop.map (TauCeti.SSet.lastVertex.naturality A.ι)) w
  simpa only [Functor.id_obj, Functor.id_map, Functor.map_comp, TopCat.comp_app] using h.symm

variable [X.Nonsingular]

/-- The barycentric homeomorphism carries the realization of a subdivided subcomplex
onto the realization of the subcomplex. -/
theorem sdRealizationHomeomorph_image :
    X.sdRealizationHomeomorph '' Set.range (toTop.map (sd.map A.ι)) =
      Set.range (toTop.map A.ι) := by
  rw [← Set.range_comp, show X.sdRealizationHomeomorph ∘ toTop.map (sd.map A.ι) =
      toTop.map A.ι ∘ (A : SSet).sdRealizationHomeomorph from
    funext (sdRealizationHomeomorph_naturality A.ι), Set.range_comp,
    (A : SSet).sdRealizationHomeomorph.surjective.range_eq, Set.image_univ]

/-- A point lies in the realization of a subdivided subcomplex exactly when its barycentric
image lies in the realization of the subcomplex. -/
theorem sdRealizationHomeomorph_preimage :
    X.sdRealizationHomeomorph ⁻¹' Set.range (toTop.map A.ι) =
      Set.range (toTop.map (sd.map A.ι)) := by
  rw [← sdRealizationHomeomorph_image, Homeomorph.preimage_image]

variable {T : Type v} [TopologicalSpace T] (b : T)

/-- Precomposition with the realized last-vertex map is a bijection between homotopy classes
of maps constant on the realization of a subcomplex, relative to that realization, and
homotopy classes of maps constant on the realization of the subdivided subcomplex, relative
to it. The inverse precomposes with the inverse barycentric homeomorphism. -/
def lastVertexRelativeHomotopyClassEquiv :
    Quot (fun g h : {g : C(toTop.obj X, T) //
        Set.EqOn g (fun _ ↦ b) (Set.range (toTop.map A.ι))} ↦
      g.val.HomotopicRel h.val (Set.range (toTop.map A.ι))) ≃
    Quot (fun F G : {F : C(toTop.obj (sd.obj X), T) //
        Set.EqOn F (fun _ ↦ b) (Set.range (toTop.map (sd.map A.ι)))} ↦
      F.val.HomotopicRel G.val (Set.range (toTop.map (sd.map A.ι)))) :=
  X.sdRealizationHomeomorph.homotopicRelQuotCongr (sdRealizationHomeomorph_preimage A)
    fun g ↦ by
      rw [← sdRealizationHomeomorph_image, ← Set.eqOn_comp_right_iff]
      simp only [ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, Function.comp_def]

/-- On representatives, the class bijection is precomposition with the realized last-vertex
map. -/
@[simp]
theorem lastVertexRelativeHomotopyClassEquiv_mk (g : C(toTop.obj X, T))
    (hg : Set.EqOn g (fun _ ↦ b) (Set.range (toTop.map A.ι))) :
    A.lastVertexRelativeHomotopyClassEquiv b (Quot.mk _ ⟨g, hg⟩) =
      Quot.mk _ ⟨g.comp (toTop.map (TauCeti.SSet.lastVertex.app X)).hom,
        hg.comp_right A.mapsTo_toTop_map_lastVertex⟩ := by
  rw [lastVertexRelativeHomotopyClassEquiv, Homeomorph.homotopicRelQuotCongr_mk]
  refine Quot.sound ⟨{ toHomotopy := (ContinuousMap.Homotopy.refl g).comp X.sdRealizationHomotopy
                       prop' := ?_ }⟩
  -- On the subdivided subcomplex both the homotopy and the barycentric homeomorphism land in
  -- the realized subcomplex, where `g` is constant.
  rintro t _ ⟨w, rfl⟩
  have h₁ : X.sdRealizationHomotopy (t, toTop.map (sd.map A.ι) w) ∈
      Set.range (toTop.map A.ι) := ⟨_, (sdRealizationHomotopy_naturality A.ι t w).symm⟩
  have h₂ : X.sdRealizationHomeomorph (toTop.map (sd.map A.ι) w) ∈
      Set.range (toTop.map A.ι) := ⟨_, (sdRealizationHomeomorph_naturality A.ι w).symm⟩
  exact (hg h₁).trans (hg h₂).symm

/-- The inverse class bijection precomposes a subdivided representative with the inverse
barycentric homeomorphism. -/
@[simp]
theorem lastVertexRelativeHomotopyClassEquiv_symm_mk (F : C(toTop.obj (sd.obj X), T))
    (hF : Set.EqOn F (fun _ ↦ b) (Set.range (toTop.map (sd.map A.ι)))) :
    (A.lastVertexRelativeHomotopyClassEquiv b).symm (Quot.mk _ ⟨F, hF⟩) =
      Quot.mk _ ⟨F.comp X.sdRealizationHomeomorph.symm.toContinuousMap, by
        rw [← sdRealizationHomeomorph_image, ← Set.eqOn_comp_right_iff]
        simpa only [ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, Function.comp_def,
          Homeomorph.symm_apply_apply] using hF⟩ := by
  rw [lastVertexRelativeHomotopyClassEquiv, Homeomorph.homotopicRelQuotCongr_symm_mk]

end SSet.Subcomplex
