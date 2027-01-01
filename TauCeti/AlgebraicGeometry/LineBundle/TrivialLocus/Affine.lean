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
import TauCeti.Algebra.Algebra.Hom.Ker
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Corepresentable
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.LineBundle.AlongSection
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.Seesaw
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.RingTheory.Finiteness.Nakayama.Basic
import TauCeti.RingTheory.Ideal.Annihilator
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

If `L` has no nonzero section on the fibres on which it is not trivial, then `Q'` is not needed: `I`
is the annihilator of `Q` (`InvertibleSheaf.pullback_mk_eq_one_iff_annihilator_le_ker`).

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

/-- Let `N` be a trivial line bundle on a universally closed and geometrically integral scheme over
a field `K`. If its global sections are the linear maps `Q → K`, then `Q` has one-dimensional fibre
at the corresponding point. -/
theorem InvertibleSheaf.finrank_tensorProduct_eq_one_of_mk_eq_one {A K : Type u} [CommRing A]
    [Field K] [Algebra A K] {Q : Type u} [AddCommGroup Q] [Module A Q] {Z : Scheme.{u}}
    [Z.Over (Spec (.of K))] [UniversallyClosed (Z ↘ Spec (.of K))]
    [GeometricallyIntegral (Z ↘ Spec (.of K))] (N : InvertibleSheaf Z)
    (hN : LineBundleClass.mk N = 1) (E : (Q →ₗ[A] K) ≃ₗ[K] Cohomology N.obj 0) :
    Module.finrank K (K ⊗[A] Q) = 1 := by
  rw [← Subspace.dual_finrank_eq, ← N.finrank_cohomology_zero_eq_one_of_mk_eq_one K hN]
  exact ((LinearMap.liftBaseChangeEquiv K).symm ≪≫ₗ E).finrank_eq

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
    Nonempty ((Q →ₗ[R] A) ≃ₗ[A] Cohomology ((InvertibleSheaf.pullback g).obj L).obj 0)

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
      ∃ s : Γ(((InvertibleSheaf.pullback g).obj N).obj, ⊤), s ≠ 0 := by
    have : Nontrivial (K ⊗[R] P) := by
      by_contra! h
      obtain ⟨r, hr, hrP⟩ := Module.exists_algebraMap_ne_zero_and_smul_eq_zero (F := K) h
      exact hr (hN (Module.mem_annihilator.2 hrP))
    obtain ⟨E⟩ := hP K Z g H
    have := ((LinearMap.liftBaseChangeEquiv K).symm ≪≫ₗ E ≪≫ₗ
      cohomologyZeroBaseLinearEquiv K Z _).symm.toEquiv.nontrivial
    exact exists_ne 0
  rw [LineBundleClass.pullback_mk]
  refine (InvertibleSheaf.mk_eq_one_iff_exists_ne_zero_of_isField
    (Z.isField_globalSections_of_isReduced_of_connectedSpace K) ?_).2 ⟨key hQ hK, key hQ' hK'⟩
  rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mul,
    hLL', LineBundleClass.pullback_one]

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
  exact InvertibleSheaf.finrank_tensorProduct_eq_one_of_mk_eq_one _
    ((LineBundleClass.pullback_mk g L).symm.trans hL) E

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
    Module.annihilator_eq_bot.1 <| eq_bot_iff.2 <| by
      simpa only [FaithfulSMul.ker_algebraMap_eq_bot] using E.annihilator_le_ker_algebraMap
  have : Module.Invertible R Q := .of_faithfulSMul_of_finrank_residueField_le_one fun m _ ↦
    (finrank_residueField_eq_one hQ (IsPullback.of_hasPullback _ _)
      ((LineBundleClass.mk L).pullback_eq_one_of_fiberwise_trivial _ hL _)).le
  exact L.mk_eq_one_of_fiberwise_trivial_of_surjective_cohomologyBaseChange he hL heL fun p ↦
    (hbij inferInstance _ _ _ (IsPullback.of_hasPullback _ _)).surjective

omit [IsNoetherianRing R] in
/-- Let `L` be a line bundle whose sections over each algebra are the linear maps to it from a
finite module `Q`. If the annihilator of `Q` vanishes in a Noetherian `R`-algebra `A`, and the base
changes of `L` to all fields over `A` are trivial, then the base change of `L` to `A` is trivial. -/
private theorem pullback_mk_eq_one_of_annihilator_le_ker {L : InvertibleSheaf X}
    {Q : Type u} [AddCommGroup Q] [Module R Q] [Module.Finite R Q]
    (hQ : PointwiseCorepresents R L Q) {A : Type u} [CommRing A] [IsNoetherianRing A] [Algebra R A]
    (hA : Module.annihilator R Q ≤ RingHom.ker (algebraMap R A))
    (hK : ∀ (K : Type u) [Field K] [Algebra R K] [Algebra A K] [IsScalarTower R A K]
      (Z : Scheme.{u}) (g : Z ⟶ X) (q : Z ⟶ Spec (.of K)), IsPullback g q (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) →
      LineBundleClass.pullback g (LineBundleClass.mk L) = 1)
    {Y : Scheme.{u}} {g : Y ⟶ X}
    {q : Y ⟶ Spec (.of A)} (H : IsPullback g q (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))) {e : Spec (.of A) ⟶ Y} (he : e ≫ q = 𝟙 _)
    (heL : LineBundleClass.pullback e (LineBundleClass.pullback g (LineBundleClass.mk L)) = 1) :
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
  have hK' (p : PrimeSpectrum A) := hK p.asIdeal.ResidueField _ _ _ (H' p)
  have : Module.Invertible A (A ⊗[R] Q) :=
    .tensorProduct_of_annihilator_le_ker hA fun m _ ↦
      (finrank_residueField_eq_one hQ (H' ⟨m, inferInstance⟩) (hK' ⟨m, inferInstance⟩)).le
  obtain ⟨E⟩ := hQ A Y g H
  have : FaithfulSMul A (Cohomology ((InvertibleSheaf.pullback g).obj L).obj 0) := by
    rw [← Module.annihilator_eq_bot,
      ← ((LinearMap.liftBaseChangeEquiv A).symm ≪≫ₗ E).annihilator_eq, Module.annihilator_eq_bot]
    infer_instance
  rw [LineBundleClass.pullback_mk]
  refine InvertibleSheaf.mk_eq_one_of_fiberwise_trivial_of_faithfulSMul_cohomology_zero _ he
    (fun p ↦ ?_) (by rwa [← LineBundleClass.pullback_mk])
  -- The points of `Spec (.of A)` are by definition the elements of `PrimeSpectrum A`.
  have key := (LineBundleClass.pullback g
    (LineBundleClass.mk L)).pullback_eq_one_iff_pullback_fiberι_eq_one
      (Y ↘ Spec (.of A)) (IsPullback.of_hasPullback q (r p))
  rw [show r p (IsLocalRing.closedPoint _) = p from Spec.map_algebraMap_residueField_closedPoint p]
    at key
  rw [← LineBundleClass.pullback_mk]
  exact key.1 (by rw [LineBundleClass.pullback_comp, hK' p])

omit [IsProper (X ↘ Spec (.of R))] [GeometricallyIntegral (X ↘ Spec (.of R))]
  [IsNoetherianRing R] [Flat (X ↘ Spec (.of R))] in
/-- If the base change of `L` to `A` is trivial, then `A` acts faithfully on its sections, so the
annihilator of a module `Q` corepresenting them vanishes in `A`. -/
private theorem annihilator_le_ker_of_pullback_mk_eq_one {L : InvertibleSheaf X}
    {e : Spec (.of R) ⟶ X} (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _) {Q : Type u} [AddCommGroup Q]
    [Module R Q] (hQ : PointwiseCorepresents R L Q) {A : Type u} [CommRing A] [Algebra R A]
    {Y : Scheme.{u}} {g : Y ⟶ X} {q : Y ⟶ Spec (.of A)} (H : IsPullback g q (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (h : LineBundleClass.pullback g (LineBundleClass.mk L) = 1) :
    Module.annihilator R Q ≤ RingHom.ker (algebraMap R A) := by
  let : Y.Over (Spec (.of A)) := ⟨q⟩
  -- The structure morphism `q` has a section, so it is scheme-theoretically dominant.
  let e' : Spec (.of A) ⟶ Y :=
    H.lift (Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ e) (𝟙 _) (by simp [he])
  have : IsSchemeTheoreticallyDominant (e' ≫ (Y ↘ Spec (.of A))) :=
    (H.lift_snd _ _ _ : e' ≫ (Y ↘ Spec (.of A)) = 𝟙 _) ▸ inferInstance
  have : IsSchemeTheoreticallyDominant (Y ↘ Spec (.of A)) := .of_comp e' _
  obtain ⟨E⟩ := hQ A Y g H
  have := ((InvertibleSheaf.pullback g).obj L).faithfulSMul_cohomology_zero_of_mk_eq_one (R := A)
    ((LineBundleClass.pullback_mk g L).symm.trans h)
  exact E.annihilator_le_ker_algebraMap

omit [IsProper (X ↘ Spec (.of R))] [GeometricallyIntegral (X ↘ Spec (.of R))]
  [IsNoetherianRing R] [Flat (X ↘ Spec (.of R))] in
/-- If `L` is trivial over the closed subscheme of `Spec R` defined by an ideal `I`, then its base
change to every ring in which `I` vanishes is trivial. The triviality over the closed subscheme may
be proved using a section along which `L` is trivial. -/
private theorem pullback_mk_eq_one_of_le_ker (L : InvertibleSheaf X)
    {e : Spec (.of R) ⟶ X} (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (heL : LineBundleClass.pullback e (LineBundleClass.mk L) = 1) {I : Ideal R}
    (hI : ∀ {Y : Scheme.{u}} {g : Y ⟶ X} {q : Y ⟶ Spec (.of (R ⧸ I))},
      IsPullback g q (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I)))) →
      ∀ e' : Spec (.of (R ⧸ I)) ⟶ Y, e' ≫ q = 𝟙 _ →
        LineBundleClass.pullback e' (LineBundleClass.pullback g (LineBundleClass.mk L)) = 1 →
        LineBundleClass.pullback g (LineBundleClass.mk L) = 1)
    {A : Type u} [CommRing A] {φ : R →+* A} (h : I ≤ RingHom.ker φ) {Y : Scheme.{u}} {g : Y ⟶ X}
    {q : Y ⟶ Spec (.of A)}
    (H : IsPullback g q (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom φ))) :
    LineBundleClass.pullback g (LineBundleClass.mk L) = 1 := by
  let π := Ideal.Quotient.mk I
  let t := Spec.map (CommRingCat.ofHom π)
  obtain ⟨e', he', heL'⟩ := LineBundleClass.exists_comp_eq_id_pullback_eq_one_of_isPullback he heL
    (IsPullback.of_hasPullback (X ↘ Spec (.of R)) t)
  let ψ : R ⧸ I →+* A := Ideal.Quotient.lift I φ fun a ha ↦ h ha
  have hw : g ≫ (X ↘ Spec (.of R)) = (q ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ t := by
    rw [H.w, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show ψ.comp π = φ from Ideal.Quotient.lift_comp_mk _ _ _]
  exact LineBundleClass.pullback_eq_one_of_comp_eq (hI (.of_hasPullback _ t) e' he' heL') hw

/-- **The triviality ideal of a line bundle without sections on the nontrivial fibres.** Let `X` be
proper, flat and geometrically integral over a Noetherian ring `R`, with a section `e`, and `L` a
line bundle on `X` trivial along `e`, whose sections over each `R`-algebra `A` are the linear maps
`Q → A` from a finite module `Q`. If `L` has no nonzero section on the field-valued fibres on which
it is not trivial, then its base change to an `R`-algebra is trivial if and only if the annihilator
of `Q` vanishes there. In general the module of the dual of `L` is needed too, as in
`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_ideal_pullback_mk_eq_one_iff_le_ker`. -/
theorem InvertibleSheaf.pullback_mk_eq_one_iff_annihilator_le_ker (L : InvertibleSheaf X)
    {e : Spec (.of R) ⟶ X} (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (heL : LineBundleClass.pullback e (LineBundleClass.mk L) = 1) {Q : Type u} [AddCommGroup Q]
    [Module R Q] [Module.Finite R Q]
    (hQ : ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
      (g : Y ⟶ X), IsPullback g (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) →
      Nonempty ((Q →ₗ[R] A) ≃ₗ[A] Cohomology ((InvertibleSheaf.pullback g).obj L).obj 0))
    (hL : ∀ (K : Type u) [Field K] [Algebra R K] (Z : Scheme.{u}) [Z.Over (Spec (.of K))]
      (g : Z ⟶ X), IsPullback g (Z ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) →
      LineBundleClass.pullback g (LineBundleClass.mk L) ≠ 1 →
      Subsingleton (Cohomology ((InvertibleSheaf.pullback g).obj L).obj 0))
    {A : Type u} [CommRing A] {φ : R →+* A} {Y : Scheme.{u}} {g : Y ⟶ X} {q : Y ⟶ Spec (.of A)}
    (H : IsPullback g q (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom φ))) :
    LineBundleClass.pullback g (LineBundleClass.mk L) = 1 ↔
      Module.annihilator R Q ≤ RingHom.ker φ := by
  let := φ.toAlgebra
  refine ⟨annihilator_le_ker_of_pullback_mk_eq_one he hQ H, fun h ↦ ?_⟩
  -- It suffices to treat the closed subscheme of the ideal, through which `Spec A` factors.
  refine pullback_mk_eq_one_of_le_ker L he heL (fun H' _ he' heL' ↦ ?_) h H
  refine pullback_mk_eq_one_of_annihilator_le_ker hQ (Ideal.mk_ker.ge)
    (fun K _ _ _ _ Z g' q' HK ↦ ?_) H' he' heL'
  let : Z.Over (Spec (.of K)) := ⟨q'⟩
  by_contra hne
  have := hL K Z g' HK hne
  obtain ⟨E⟩ := hQ K Z g' HK
  have := ((LinearMap.liftBaseChangeEquiv K).symm ≪≫ₗ E).toEquiv.subsingleton
  have := (Module.subsingleton_dual_iff K).1 this
  obtain ⟨r, hr, hrP⟩ := Module.exists_algebraMap_ne_zero_and_smul_eq_zero (F := K) (M := Q) this
  exact hr (RingHom.mem_ker.1 ((Ideal.mk_ker.ge.trans (IsScalarTower.toAlgHom R
    (R ⧸ Module.annihilator R Q) K).ker_algebraMap_le_ker_algebraMap)
      (Module.mem_annihilator.2 hrP)))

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
  constructor
  · intro h
    refine sup_le (annihilator_le_ker_of_pullback_mk_eq_one he hQ H h)
      (annihilator_le_ker_of_pullback_mk_eq_one he hQ' H ?_)
    rw [← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, h, inv_one]
  · intro h
    -- It suffices to treat the closed subscheme of the ideal, through which `Spec A` factors.
    refine pullback_mk_eq_one_of_le_ker L he heL (fun H' _ he' heL' ↦ ?_) h H
    refine pullback_mk_eq_one_of_annihilator_le_ker hQ (le_sup_left.trans Ideal.mk_ker.ge)
      (fun K _ _ _ _ Z g' q' HK ↦ ?_) H' he' heL'
    have hker : Module.annihilator R Q ⊔ Module.annihilator R Q' ≤
        RingHom.ker (algebraMap R K) :=
      Ideal.mk_ker.ge.trans (IsScalarTower.toAlgHom R (R ⧸ (Module.annihilator R Q ⊔
        Module.annihilator R Q')) K).ker_algebraMap_le_ker_algebraMap
    exact pullback_mk_eq_one_of_annihilator_le_ker_of_field hLL' hQ hQ' (le_sup_left.trans hker)
      (le_sup_right.trans hker) HK

end

end TauCeti.AlgebraicGeometry
