/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Corepresentable
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.Seesaw
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Scheme.Basic
import TauCeti.RingTheory.Finiteness.Nakayama.Basic
import TauCeti.RingTheory.PicardGroup.FiberRank

/-!
# The triviality ideal of a line bundle over an affine base

Let `X` be proper and flat with geometrically integral fibres over a Noetherian ring `R`, with a
section `e`, and let `L` be a line bundle on `X` that is trivial along `e`. This file constructs an
ideal `I` of `R` such that the base change of `L` to an `R`-algebra `A` is trivial exactly when `I`
vanishes in `A`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_ideal_pullback_mk_eq_one_iff_le_ker`).
The algebra `A` is arbitrary; it may be nonreduced or non-Noetherian.

The global sections of the base changes of `L` are corepresented by a finite `R`-module `Q`: they
are `Hom_R(Q, A)` over `A`, naturally in `A`
(`TauCeti.AlgebraicGeometry.exists_finite_linearEquiv_cohomology_zero_pullback`). The arguments
below compare the two modules over one algebra `A` at a time and do not use the naturality. Let `Q'`
be the corresponding module for the dual of `L`. The ideal `I` is the sum of the annihilators of `Q`
and of `Q'`.

* If `L` becomes trivial over `A`, then `A` acts faithfully on its global sections, since
  `X ×_R A ⟶ Spec A` has a section. So the annihilator of `Q` vanishes in `A`, and likewise that
  of `Q'`.
* Conversely, let `A = R ⧸ I`, which is the universal case. At every point of `Spec A` both `L`
  and its dual have a nonzero section on the fibre by Nakayama's lemma, so `L` is trivial on the
  fibre, which is integral and proper. Hence the fibres of `A ⊗ Q` are one-dimensional. As the
  annihilator of `Q` vanishes in `A`, the module `A ⊗ Q` is invertible
  (`Module.Invertible.tensorProduct_of_annihilator_le_ker`). So the formation of the global
  sections of `L` over `A` commutes with base change, a trivialization of `L` along `e` extends to
  a global section, and this section trivializes `L`.

The last step is stated separately as a form of the seesaw principle over a possibly nonreduced
base (`InvertibleSheaf.mk_eq_one_of_fiberwise_trivial_of_faithfulSMul_cohomology_zero`).

## References

* D. Mumford, *Abelian Varieties*, §10.
* A. Grothendieck, *Éléments de géométrie algébrique* III, 7.7.6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

namespace InvertibleSheaf

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- If `X ⟶ Spec R` has a section, then `R` acts faithfully on the global sections of a trivial
line bundle on `X`. -/
theorem faithfulSMul_cohomology_zero_of_mk_eq_one (L : InvertibleSheaf X)
    (hL : LineBundleClass.mk L = 1) {e : Spec (.of R) ⟶ X}
    (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _) : FaithfulSMul R (Cohomology L.obj 0) := by
  obtain ⟨i⟩ := LineBundleClass.mk_eq_mk_iff.mp (hL.trans LineBundleClass.mk_trivial.symm)
  let : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (.op ⊤)).hom.toAlgebra
  have hinj : Function.Injective (baseRingToGlobalSections R X) := by
    refine (funext (baseRingToGlobalSections_apply R X) : _ = _ ∘ _) ▸ ?_
    exact (Scheme.Hom.leftInverse_appTop_of_comp_eq_id he).injective.comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).injective
  have : FaithfulSMul R Γ(X, ⊤) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rwa [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app_top])
  rw [← Module.annihilator_eq_bot, (cohomologyBaseLinearEquivOfIso R i 0 ≪≫ₗ
    trivialCohomologyZeroBaseLinearEquiv R X).annihilator_eq, Module.annihilator_eq_bot]
  infer_instance

end InvertibleSheaf

/-- If `A` acts faithfully on a module isomorphic to that of the linear maps `Q → A`, the
annihilator of `Q` vanishes in `A`. -/
private theorem annihilator_le_ker_of_linearEquiv {R A Q M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module A M] [FaithfulSMul A M]
    (E : (Q →ₗ[R] A) ≃ₗ[A] M) : Module.annihilator R Q ≤ RingHom.ker (algebraMap R A) := by
  have : FaithfulSMul A (Q →ₗ[R] A) := Module.annihilator_eq_bot.1 <|
    E.annihilator_eq.trans (Module.annihilator_eq_bot.2 inferInstance)
  exact Module.annihilator_le_ker_algebraMap

/-- If the sections of a trivial line bundle over a field `K` are the linear maps `Q → K`, then `Q`
has one-dimensional fibre at the corresponding point. -/
private theorem finrank_tensorProduct_eq_one_of_linearEquiv {A K : Type u} [CommRing A] [Field K]
    [Algebra A K] {Q : Type u} [AddCommGroup Q] [Module A Q] {Z : Scheme.{u}}
    [Z.Over (Spec (.of K))] [UniversallyClosed (Z ↘ Spec (.of K))]
    [GeometricallyIntegral (Z ↘ Spec (.of K))] (N : InvertibleSheaf Z)
    (hN : LineBundleClass.mk N = 1) (E : (Q →ₗ[A] K) ≃ₗ[K] Cohomology N.obj 0) :
    Module.finrank K (K ⊗[A] Q) = 1 := by
  rw [← Subspace.dual_finrank_eq, ← N.finrank_cohomology_zero_eq_one_of_mk_eq_one K hN]
  exact ((LinearMap.liftBaseChangeEquiv K).symm ≪≫ₗ E).finrank_eq

/-- The pullback of a line bundle, with underlying sheaf the pullback of sheaves of modules. -/
private noncomputable abbrev pullbackBundle {X Y : Scheme.{u}} (g : Y ⟶ X)
    (L : InvertibleSheaf X) : InvertibleSheaf Y :=
  ⟨(Scheme.Modules.pullback g).obj L.obj, inferInstance⟩

/-- The class of `pullbackBundle g L` is the pullback of the class of `L`. -/
private theorem mk_pullbackBundle {X Y : Scheme.{u}} (g : Y ⟶ X) (L : InvertibleSheaf X) :
    LineBundleClass.mk (pullbackBundle g L) =
      LineBundleClass.pullback g (LineBundleClass.mk L) := by
  rw [LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(eqToIso (InvertibleSheaf.pullback_obj_obj g L)).symm⟩

/-- For each `R`-algebra `A` separately, the global sections of the base change of `L` to `A` are
isomorphic to `Hom_R(Q, A)`. This pointwise comparison does not ask for naturality in `A`, which the
proofs below do not use; the corepresentability of the functor of sections, with naturality, is
`exists_finite_linearEquiv_cohomology_zero_pullback`. -/
private abbrev PointwiseCorepresents (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (L : InvertibleSheaf X) (Q : Type u) [AddCommGroup Q] [Module R Q] :
    Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))] (g : Y ⟶ X),
    IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) →
    Nonempty ((Q →ₗ[R] A) ≃ₗ[A] Cohomology (pullbackBundle g L).obj 0)

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [GeometricallyIntegral (X ↘ Spec (.of R))]

/-- Let `L` and `L'` be inverse line bundles whose sections over each algebra `A` are the linear
maps to `A` from finite modules `Q` and `Q'`. Over a field-valued point at which the annihilators of
`Q` and `Q'` vanish, both have a nonzero section, so `L` is trivial. -/
private theorem pullback_mk_eq_one_of_annihilator_le_ker_of_field {L L' : InvertibleSheaf X}
    (hLL' : LineBundleClass.mk L * LineBundleClass.mk L' = 1) {Q Q' : Type u} [AddCommGroup Q]
    [Module R Q] [Module.Finite R Q] [AddCommGroup Q'] [Module R Q'] [Module.Finite R Q']
    (hQ : PointwiseCorepresents R L Q) (hQ' : PointwiseCorepresents R L' Q') {K : Type u}
    [Field K] [Algebra R K] (hK : Module.annihilator R Q ≤ RingHom.ker (algebraMap R K))
    (hK' : Module.annihilator R Q' ≤ RingHom.ker (algebraMap R K)) {Z : Scheme.{u}} {g : Z ⟶ X}
    {q : Z ⟶ Spec (.of K)} (H : IsPullback g q (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :
    LineBundleClass.pullback g (LineBundleClass.mk L) = 1 := by
  let : Z.Over (Spec (.of K)) := ⟨q⟩
  have : IsProper (Z ↘ Spec (.of K)) := MorphismProperty.of_isPullback H ‹_›
  have : GeometricallyIntegral (Z ↘ Spec (.of K)) := MorphismProperty.of_isPullback H ‹_›
  have : IsIntegral Z := GeometricallyIntegral.isIntegral_of_subsingleton (Z ↘ Spec (.of K))
  -- By Nakayama's lemma, a module whose annihilator vanishes in `K` has a nonzero form over `K`.
  have key {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P] {N : InvertibleSheaf X}
      (hP : PointwiseCorepresents R N P)
      (hN : Module.annihilator R P ≤ RingHom.ker (algebraMap R K)) :
      ∃ s : Γ((pullbackBundle g N).obj, ⊤), s ≠ 0 := by
    have : Nontrivial (K ⊗[R] P) := by
      by_contra! h
      obtain ⟨r, hr, hrP⟩ := Module.exists_algebraMap_ne_zero_and_smul_eq_zero (F := K) h
      exact hr (hN (Module.mem_annihilator.2 hrP))
    obtain ⟨E⟩ := hP K Z g H
    have := ((LinearMap.liftBaseChangeEquiv K).symm ≪≫ₗ E ≪≫ₗ
      cohomologyZeroBaseLinearEquiv K Z _).symm.toEquiv.nontrivial
    exact exists_ne 0
  rw [← mk_pullbackBundle]
  refine (InvertibleSheaf.mk_eq_one_iff_exists_ne_zero_of_isField
    (Z.isField_globalSections_of_isReduced_of_connectedSpace K) ?_).2 ⟨key hQ hK, key hQ' hK'⟩
  rw [mk_pullbackBundle, mk_pullbackBundle, ← LineBundleClass.pullback_mul, hLL',
    LineBundleClass.pullback_one]

variable [IsNoetherianRing R] [Flat (X ↘ Spec (.of R))]

omit [GeometricallyIntegral (X ↘ Spec (.of R))] in
/-- The global sections of the base changes of `L` are `Hom_R(Q, A)` for a finite module `Q`, and
their formation commutes with base change if `Q` is projective. -/
private theorem exists_pointwiseCorepresents (L : InvertibleSheaf X) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module R Q), Module.Finite R Q ∧
      Nonempty ((Q →ₗ[R] R) ≃ₗ[R] Cohomology L.obj 0) ∧ PointwiseCorepresents R L Q ∧
      (Module.Projective R Q → ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u})
        [Y.Over (Spec (.of A))] (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (.of A))
          (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R A)))),
        Function.Bijective (cohomologyBaseChange H.toCommSq L.obj 0)) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  obtain ⟨Q, _, _, E, e, hfin, -, hQ⟩ := exists_finite_linearEquiv_cohomology_zero_pullback L.obj
    (fun x ↦ L.obj.flat_stalk_over_base R x) (L.obj.finite_cohomology_of_isProper R)
  exact ⟨Q, _, _, hfin, ⟨E⟩, fun A _ _ Y _ g H ↦ ⟨e A Y g H⟩,
    fun h A _ _ Y _ g H ↦ (hQ A Y g H).2 h⟩

omit [IsNoetherianRing R] [Flat (X ↘ Spec (.of R))] in
/-- If the sections of `L` over each algebra `A` are the linear maps `Q → A`, then `Q` has
one-dimensional fibre at every field-valued point over which `L` is trivial. -/
private theorem finrank_residueField_eq_one {L : InvertibleSheaf X} {Q : Type u}
    [AddCommGroup Q] [Module R Q] (hQ : PointwiseCorepresents R L Q) {K : Type u}
    [Field K] [Algebra R K] {Z : Scheme.{u}} {g : Z ⟶ X} {q : Z ⟶ Spec (.of K)}
    (H : IsPullback g q (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (hL : LineBundleClass.pullback g (LineBundleClass.mk L) = 1) :
    Module.finrank K (K ⊗[R] Q) = 1 := by
  let : Z.Over (Spec (.of K)) := ⟨q⟩
  have : IsProper (Z ↘ Spec (.of K)) := MorphismProperty.of_isPullback H ‹_›
  have : GeometricallyIntegral (Z ↘ Spec (.of K)) := MorphismProperty.of_isPullback H ‹_›
  obtain ⟨E⟩ := hQ K Z g H
  exact finrank_tensorProduct_eq_one_of_linearEquiv _ ((mk_pullbackBundle g L).trans hL) E

/-- **Triviality from fibres and the annihilator of the sections.** On a proper, flat, geometrically
integral family over a Noetherian affine base, possibly nonreduced, a line bundle trivial on each
fibre and along a section of the family is trivial if the base ring acts faithfully on its global
sections. -/
theorem InvertibleSheaf.mk_eq_one_of_fiberwise_trivial_of_faithfulSMul_cohomology_zero
    (L : InvertibleSheaf X) [FaithfulSMul R (Cohomology L.obj 0)] {e : Spec (.of R) ⟶ X}
    (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (hL : ∀ p, LineBundleClass.pullback ((X ↘ Spec (.of R)).fiberι p) (LineBundleClass.mk L) = 1)
    (heL : LineBundleClass.pullback e (LineBundleClass.mk L) = 1) :
    LineBundleClass.mk L = 1 := by
  obtain ⟨Q, _, _, _, ⟨E⟩, hQ, hbij⟩ := exists_pointwiseCorepresents (R := R) L
  -- The module `Q` is faithful, with one-dimensional fibres, hence invertible.
  have : FaithfulSMul R Q :=
    Module.annihilator_eq_bot.1 (eq_bot_iff.2 (annihilator_le_ker_of_linearEquiv E))
  have : Module.Invertible R Q := .of_faithfulSMul_of_finrank_residueField_le_one fun m _ ↦
    (finrank_residueField_eq_one hQ (IsPullback.of_hasPullback _ _)
      ((LineBundleClass.mk L).pullback_eq_one_of_fiberwise_trivial _ hL _)).le
  exact L.mk_eq_one_of_fiberwise_trivial_of_surjective_cohomologyBaseChange he hL heL fun p ↦
    (hbij inferInstance _ _ _ (IsPullback.of_hasPullback _ _)).surjective

omit [IsNoetherianRing R] in
/-- Let `L` and `L'` be inverse line bundles whose sections over each algebra are the linear maps to
it from finite modules `Q` and `Q'`. If the annihilators of `Q` and `Q'` vanish in a Noetherian
`R`-algebra `A`, then the base change of `L` to `A` is trivial. -/
private theorem pullback_mk_eq_one_of_annihilator_le_ker {L L' : InvertibleSheaf X}
    (hLL' : LineBundleClass.mk L * LineBundleClass.mk L' = 1) {Q Q' : Type u} [AddCommGroup Q]
    [Module R Q] [Module.Finite R Q] [AddCommGroup Q'] [Module R Q'] [Module.Finite R Q']
    (hQ : PointwiseCorepresents R L Q) (hQ' : PointwiseCorepresents R L' Q') {A : Type u}
    [CommRing A] [IsNoetherianRing A] [Algebra R A]
    (hA : Module.annihilator R Q ≤ RingHom.ker (algebraMap R A))
    (hA' : Module.annihilator R Q' ≤ RingHom.ker (algebraMap R A)) {Y : Scheme.{u}} {g : Y ⟶ X}
    {q : Y ⟶ Spec (.of A)} (H : IsPullback g q (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))) {e : Spec (.of A) ⟶ Y} (he : e ≫ q = 𝟙 _)
    (heL : LineBundleClass.pullback (e ≫ g) (LineBundleClass.mk L) = 1) :
    LineBundleClass.pullback g (LineBundleClass.mk L) = 1 := by
  let : Y.Over (Spec (.of A)) := ⟨q⟩
  have : IsProper (Y ↘ Spec (.of A)) := MorphismProperty.of_isPullback H ‹_›
  have : Flat (Y ↘ Spec (.of A)) := MorphismProperty.of_isPullback H ‹_›
  have : GeometricallyIntegral (Y ↘ Spec (.of A)) := MorphismProperty.of_isPullback H ‹_›
  -- The class is trivial over the residue fields of `A`, seen as `R`-algebras.
  let r (p : PrimeSpectrum A) : Spec (.of p.asIdeal.ResidueField) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A p.asIdeal.ResidueField))
  have H' (p : PrimeSpectrum A) : IsPullback (pullback.fst q (r p) ≫ g) (pullback.snd q (r p))
      (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) := by
    rw [IsScalarTower.algebraMap_eq R A, CommRingCat.ofHom_comp, Spec.map_comp]
    exact (IsPullback.of_hasPullback q (r p)).paste_horiz H
  have hker {J : Ideal R} (h : J ≤ RingHom.ker (algebraMap R A)) (p : PrimeSpectrum A) :
      J ≤ RingHom.ker (algebraMap R p.asIdeal.ResidueField) := fun x hx ↦ by
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply R A, RingHom.mem_ker.1 (h hx), map_zero]
  have hK (p : PrimeSpectrum A) : LineBundleClass.pullback (pullback.fst q (r p) ≫ g)
      (LineBundleClass.mk L) = 1 :=
    pullback_mk_eq_one_of_annihilator_le_ker_of_field hLL' hQ hQ' (hker hA p) (hker hA' p) (H' p)
  have : Module.Invertible A (A ⊗[R] Q) :=
    .tensorProduct_of_annihilator_le_ker hA fun m _ ↦
      (finrank_residueField_eq_one hQ (H' ⟨m, inferInstance⟩) (hK ⟨m, inferInstance⟩)).le
  obtain ⟨E⟩ := hQ A Y g H
  have : FaithfulSMul A (Cohomology (pullbackBundle g L).obj 0) := by
    rw [← Module.annihilator_eq_bot,
      ← ((LinearMap.liftBaseChangeEquiv A).symm ≪≫ₗ E).annihilator_eq, Module.annihilator_eq_bot]
    infer_instance
  rw [← mk_pullbackBundle]
  refine InvertibleSheaf.mk_eq_one_of_fiberwise_trivial_of_faithfulSMul_cohomology_zero _ he
    (fun p ↦ ?_) (by rwa [mk_pullbackBundle, LineBundleClass.pullback_comp])
  -- The points of `Spec (.of A)` are by definition the elements of `PrimeSpectrum A`.
  have key := (LineBundleClass.mk (pullbackBundle g L)).pullback_eq_one_iff_pullback_fiberι_eq_one
    (Y ↘ Spec (.of A)) (IsPullback.of_hasPullback q (r p))
  rw [show r p (IsLocalRing.closedPoint _) = p from Spec.map_algebraMap_residueField_closedPoint p]
    at key
  exact key.1 (by rw [mk_pullbackBundle, LineBundleClass.pullback_comp, hK p])

/-- **The triviality ideal of a line bundle.** Let `X` be proper, flat and geometrically integral
over a Noetherian ring `R`, with a section `e`, and `L` a line bundle on `X` trivial along `e`.
There is an ideal `I` of `R` such that, for every ring homomorphism `φ : R → A`, the base change of
`L` to `X ×_R A` is trivial if and only if `φ` kills `I`. -/
theorem InvertibleSheaf.exists_ideal_pullback_mk_eq_one_iff_le_ker (L : InvertibleSheaf X)
    {e : Spec (.of R) ⟶ X} (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (heL : LineBundleClass.pullback e (LineBundleClass.mk L) = 1) :
    ∃ I : Ideal R, ∀ {A : Type u} [CommRing A] {φ : R →+* A} {Y : Scheme.{u}} {g : Y ⟶ X}
      {q : Y ⟶ Spec (.of A)},
      IsPullback g q (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom φ)) →
        (LineBundleClass.pullback g (LineBundleClass.mk L) = 1 ↔ I ≤ RingHom.ker φ) := by
  let L' := InvertibleSheaf.dual L
  have hLL' : LineBundleClass.mk L * LineBundleClass.mk L' = 1 := by
    rw [← LineBundleClass.inv_mk, mul_inv_cancel]
  obtain ⟨Q, _, _, _, -, hQ, -⟩ := exists_pointwiseCorepresents (R := R) L
  obtain ⟨Q', _, _, _, -, hQ', -⟩ := exists_pointwiseCorepresents (R := R) L'
  refine ⟨Module.annihilator R Q ⊔ Module.annihilator R Q', fun {A _ φ Y g q} H ↦ ?_⟩
  let := φ.toAlgebra
  -- The section `e` induces a section of every base change.
  have hsec {B : Type u} [CommRing B] {ψ : R →+* B} {Z : Scheme.{u}} {g' : Z ⟶ X}
      {q' : Z ⟶ Spec (.of B)}
      (H' : IsPullback g' q' (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom ψ))) :
      ∃ e' : Spec (.of B) ⟶ Z, e' ≫ q' = 𝟙 _ ∧
        LineBundleClass.pullback (e' ≫ g') (LineBundleClass.mk L) = 1 :=
    ⟨H'.lift (Spec.map (CommRingCat.ofHom ψ) ≫ e) (𝟙 _) (by simp [he]), H'.lift_snd _ _ _, by
      rw [H'.lift_fst, ← LineBundleClass.pullback_comp, heL, LineBundleClass.pullback_one]⟩
  constructor
  · intro h
    obtain ⟨e', he', -⟩ := hsec H
    let : Y.Over (Spec (.of A)) := ⟨q⟩
    obtain ⟨E⟩ := hQ A Y g H
    obtain ⟨E'⟩ := hQ' A Y g H
    have := (pullbackBundle g L).faithfulSMul_cohomology_zero_of_mk_eq_one
      ((mk_pullbackBundle g L).trans h) he'
    have := (pullbackBundle g L').faithfulSMul_cohomology_zero_of_mk_eq_one (by
      rw [mk_pullbackBundle, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, h,
        inv_one]) he'
    exact sup_le (annihilator_le_ker_of_linearEquiv E) (annihilator_le_ker_of_linearEquiv E')
  · intro h
    -- It suffices to treat the closed subscheme of the ideal, through which `Spec A` factors.
    let I := Module.annihilator R Q ⊔ Module.annihilator R Q'
    let π := Ideal.Quotient.mk I
    let t := Spec.map (CommRingCat.ofHom π)
    obtain ⟨e', he', heL'⟩ := hsec (IsPullback.of_hasPullback (X ↘ Spec (.of R)) t)
    have hI : LineBundleClass.pullback (Limits.pullback.fst (X ↘ Spec (.of R)) t)
        (LineBundleClass.mk L) = 1 :=
      pullback_mk_eq_one_of_annihilator_le_ker (A := R ⧸ I) hLL' hQ hQ'
        (le_sup_left.trans I.mk_ker.ge) (le_sup_right.trans I.mk_ker.ge)
        (IsPullback.of_hasPullback _ t) he' heL'
    let ψ : R ⧸ I →+* A := Ideal.Quotient.lift I φ fun a ha ↦ h ha
    have hw : g ≫ (X ↘ Spec (.of R)) = (q ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ t := by
      rw [H.w, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show ψ.comp π = φ from Ideal.Quotient.lift_comp_mk _ _ _]
    rw [← Limits.pullback.lift_fst _ _ hw, ← LineBundleClass.pullback_comp, hI,
      LineBundleClass.pullback_one]

end

end TauCeti.AlgebraicGeometry
