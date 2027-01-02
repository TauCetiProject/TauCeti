/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus.ClosedSubscheme
public import Mathlib.RingTheory.Depth.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Cohomology.KrullDimension
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.AlongSection
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus.Affine
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Pullback.FirstProjection
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.Depth
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.LinearAlgebra.TensorProduct.Cyclic
import TauCeti.RingTheory.Finiteness.Nakayama.Basic
import TauCeti.RingTheory.Flat.Fiber.Acyclicity

/-!
# Flatness of the triviality locus of a line bundle

Let `π : X ⟶ Y` be proper and flat with geometrically integral fibres, with a section `e`, and `L` a
line bundle on `X` trivial along `e`. The triviality locus of `L` is the closed subscheme `Z` of `Y`
over which `L` becomes trivial (`TauCeti.AlgebraicGeometry.LineBundleClass.trivialLocus`). Let
`f : Y ⟶ S` be flat, with `Y` locally Noetherian. This file gives a criterion for `Z` to be *flat
over `S`*
(`TauCeti.AlgebraicGeometry.LineBundleClass.flat_subschemeι_trivialLocus_comp`):

* `Z ⟶ S` is locally quasi-finite;
* at every point `z` of `Z`, the dimension of the fibre of `π` over `z` is at most the depth of the
  local ring at `z` of the fibre of `f`;
* on the fibres of `π` on which `L` is not trivial, `L` has no cohomology in any degree; only the
  fibres over the points that specialize to a point of `Z` matter.

For a proper flat group scheme `G` over `S` with geometrically integral fibres, this applies with
`π` the first projection `G ×_S G ⟶ G` and `f` the structure morphism `G ⟶ S`, whose fibres over
corresponding points have the same dimension, and with `L` one of the line bundles whose
restrictions to the fibres `{a} × G` are translation-invariant: such a line bundle on an abelian
variety has no cohomology unless it is trivial. The local quasi-finiteness of `Z` over `S` remains a
hypothesis. For the kernel `K(M)` of the homomorphism attached to a relatively ample line bundle `M`
on `G`, it holds since `K(M)` is finite over `S`, so `K(M)` is flat over `S`
(`TauCeti.GroupScheme.flat_pairingKernelScheme_of_isRelativelyAmple`).

The proof is local. Let `A → R` be the local homomorphism `𝒪_{S,f(y)} → 𝒪_{Y,y}` at a point `y` of
`Z`, and `I` the ideal of `Z` in `R`. By the third condition `I` is the annihilator of the finite
module `Q` with `Hom_R(Q, B) = H⁰(X_B, L_B)` for all `R`-algebras `B`, and `Q ≅ R ⧸ I` as the fibre
of `Q` at `y` is a line. By the first condition, the fibre of `L` is nontrivial at every other point
of the closed fibre `Spec R ⧸ 𝔪_A R`, so the complex that computes the cohomology of `L` has no
homology in positive degrees at these points. The flatness of `Q` over `A` is then an application of
the acyclicity lemma of Peskine and Szpiro
(`CochainComplex.exists_finite_flat_linearEquiv_homology_zero`).

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.flat_quotient_of_pullback_mk_eq_one_iff_le_ker`:
  the statement over a local ring, for the triviality ideal.
* `TauCeti.AlgebraicGeometry.LineBundleClass.flat_subschemeι_trivialLocus_comp`: the statement for
  the triviality locus.

## References

* D. Mumford, *Abelian Varieties*, §10 and §13.
* C. Peskine and L. Szpiro, *Dimension projective finie et cohomologie locale*,
  Publ. Math. IHÉS 42 (1973), Chapitre I, Lemme 1.8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct IsLocalRing
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

section Local

variable {A R : Type u} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R]
  [IsNoetherianRing R] [Algebra A R] [IsLocalHom (algebraMap A R)] [Module.Flat A R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [GeometricallyIntegral (X ↘ Spec (.of R))]
  [Flat (X ↘ Spec (.of R))]

omit [GeometricallyIntegral (X ↘ Spec (.of R))] in
/-- Under the hypotheses of `flat_quotient_of_pullback_mk_eq_one_iff_le_ker` on the fibres, the
sections of `L` over each `R`-algebra `B` are the linear maps `Q → B` from a finite `R`-module `Q`
which is flat over `A`. -/
private theorem exists_finite_flat_linearEquiv_cohomology_zero (L : InvertibleSheaf X) {d : ℕ}
    (hd : d ≤ depth (ModuleCat.of R (R ⧸ (maximalIdeal A).map (algebraMap A R))))
    (hdim : ∀ (K : Type u) [Field K] [Algebra R K] (Z : Scheme.{u}) [Z.Over (Spec (.of K))]
      (g : Z ⟶ X), IsPullback g (Z ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) →
      RingHom.ker (algebraMap R K) = maximalIdeal R → topologicalKrullDim Z ≤ d)
    (hL : ∀ (K : Type u) [Field K] [Algebra R K] (Z : Scheme.{u}) [Z.Over (Spec (.of K))]
      (g : Z ⟶ X), IsPullback g (Z ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) →
      LineBundleClass.pullback g (LineBundleClass.mk L) ≠ 1 →
      ∀ n, Subsingleton (Cohomology ((InvertibleSheaf.pullback g).obj L).obj n))
    (hiso : ∀ (K : Type u) [Field K] [Algebra R K] (Z : Scheme.{u}) [Z.Over (Spec (.of K))]
      (g : Z ⟶ X), IsPullback g (Z ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) →
      LineBundleClass.pullback g (LineBundleClass.mk L) = 1 →
      (maximalIdeal A).map (algebraMap A R) ≤ RingHom.ker (algebraMap R K) →
      RingHom.ker (algebraMap R K) = maximalIdeal R) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module A Q),
      IsScalarTower A R Q ∧ Module.Finite R Q ∧ Module.Flat A Q ∧
      ∀ (B : Type u) [CommRing B] [Algebra R B] (Y : Scheme.{u}) [Y.Over (Spec (.of B))]
        (g : Y ⟶ X), IsPullback g (Y ↘ Spec (.of B)) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R B))) →
        Nonempty ((Q →ₗ[R] B) ≃ₗ[B] Cohomology ((InvertibleSheaf.pullback g).obj L).obj 0) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  have hX (K : Type u) [CommRing K] [Algebra R K] : ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of K)))
      (g : Z ⟶ X), IsPullback g (Z ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    ⟨_, PullbackFirstProjection.over _ _, _, (IsPullback.of_hasPullback _ _).flip⟩
  obtain ⟨ι, _, _, U, hU, hcover⟩ := X.exists_finite_linearOrder_cover_isAffineOpen_inf
  obtain ⟨P, -, _, _, hP, -, -, hPY⟩ := exists_finite_projective_complex_cohomology_pullback U L.obj
    hU hcover (fun x ↦ L.obj.flat_stalk_over_base R x) (L.obj.finite_cohomology_of_isProper R)
  have (i : ℤ) : Module.Finite R (P.X i) := (hP i).1
  have (i : ℤ) : Module.Projective R (P.X i) := (hP i).2
  obtain ⟨Q, _, _, _, _, _, _, hQ⟩ := P.exists_finite_flat_linearEquiv_homology_zero (A := A)
    (c := Nat.card ι - 1) hd (fun i hi ↦ by
      obtain ⟨Z, _, g, H⟩ := hX (maximalIdeal R).ResidueField
      lift i to ℕ using by lia
      obtain ⟨E⟩ := hPY _ Z g H i
      have : IsProper (Z ↘ Spec (.of (maximalIdeal R).ResidueField)) :=
        MorphismProperty.of_isPullback H ‹_›
      have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace
        (Z ↘ Spec (.of (maximalIdeal R).ResidueField))
      have : QuasiSeparatedSpace Z := (quasiSeparated_iff_quasiSeparatedSpace
        (Z ↘ Spec (.of (maximalIdeal R).ResidueField))).1 inferInstance
      have := subsingleton_cohomology_of_topologicalKrullDim_lt
        ((Scheme.Modules.pullback g).obj L.obj) (q := i)
        ((hdim _ Z g H (Ideal.ker_algebraMap_residueField _)).trans_lt (by exact_mod_cast hi))
      exact E.toEquiv.subsingleton)
    (fun k _ _ hk hk' i hi ↦ by
      obtain ⟨Z, _, g, H⟩ := hX k
      lift i to ℕ using by lia
      obtain ⟨E⟩ := hPY _ Z g H i
      have := hL _ Z g H (fun h ↦ hk' (hiso _ Z g H h hk)) i
      rw [InvertibleSheaf.pullback_obj_obj] at this
      exact E.toEquiv.subsingleton)
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun B _ _ Y _ g H ↦ ?_⟩
  obtain ⟨E⟩ := hQ B
  obtain ⟨E'⟩ := hPY B Y g H 0
  exact ⟨E.trans E'⟩

/-- **Flatness of the quotient by the triviality ideal over a local base.** Let `A → R` be a flat
local homomorphism of local rings with `R` Noetherian and closed fibre `F = R ⧸ 𝔪_A R`, and `X`
proper, flat and geometrically integral over `R`, with a section `e`, and `L` a line bundle on `X`.
Let `I` be the triviality ideal of `L`: the base change of `L` to an `R`-algebra `B` is trivial if
and only if `I` vanishes in `B`. Then `R ⧸ I` is flat over `A` if

* the closed fibre of `X` has dimension at most the depth of `F`;
* `L` has no cohomology on the field-valued fibres on which it is not trivial;
* there is no point of `Spec F` other than the closed point of `Spec R` over which `L` is
  trivial. -/
theorem InvertibleSheaf.flat_quotient_of_pullback_mk_eq_one_iff_le_ker (L : InvertibleSheaf X)
    {e : Spec (.of R) ⟶ X} (he : e ≫ (X ↘ Spec (.of R)) = 𝟙 _) {d : ℕ}
    (hd : d ≤ depth (ModuleCat.of R (R ⧸ (maximalIdeal A).map (algebraMap A R))))
    (hdim : ∀ (K : Type u) [Field K] [Algebra R K] (Z : Scheme.{u}) [Z.Over (Spec (.of K))]
      (g : Z ⟶ X), IsPullback g (Z ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) →
      RingHom.ker (algebraMap R K) = maximalIdeal R → topologicalKrullDim Z ≤ d)
    (hL : ∀ (K : Type u) [Field K] [Algebra R K] (Z : Scheme.{u}) [Z.Over (Spec (.of K))]
      (g : Z ⟶ X), IsPullback g (Z ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) →
      LineBundleClass.pullback g (LineBundleClass.mk L) ≠ 1 →
      ∀ n, Subsingleton (Cohomology ((InvertibleSheaf.pullback g).obj L).obj n))
    (hiso : ∀ (K : Type u) [Field K] [Algebra R K] (Z : Scheme.{u}) [Z.Over (Spec (.of K))]
      (g : Z ⟶ X), IsPullback g (Z ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) →
      LineBundleClass.pullback g (LineBundleClass.mk L) = 1 →
      (maximalIdeal A).map (algebraMap A R) ≤ RingHom.ker (algebraMap R K) →
      RingHom.ker (algebraMap R K) = maximalIdeal R)
    {I : Ideal R} (hI : ∀ {B : Type u} [CommRing B] {φ : R →+* B} {Y : Scheme.{u}} {g : Y ⟶ X}
      {q : Y ⟶ Spec (.of B)}, IsPullback g q (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom φ)) →
        (LineBundleClass.pullback g (LineBundleClass.mk L) = 1 ↔ I ≤ RingHom.ker φ)) :
    Module.Flat A (R ⧸ I) := by
  -- The class is trivial on the closed fibre, unless `I` is the unit ideal.
  rcases eq_or_ne I ⊤ with rfl | hne
  · have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.2 rfl
    infer_instance
  obtain ⟨Q, _, _, _, _, _, _, hQ⟩ :=
    exists_finite_flat_linearEquiv_cohomology_zero L hd hdim hL hiso
  have key {B : Type u} [CommRing B] {φ : R →+* B} {Y : Scheme.{u}} {g : Y ⟶ X}
      {q : Y ⟶ Spec (.of B)} (H : IsPullback g q (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom φ))) :=
    -- Every line bundle on the local scheme `Spec R` is trivial, so `L` is trivial along `e`.
    L.pullback_mk_eq_one_iff_annihilator_le_ker he (Subsingleton.elim _ _) hQ
      (fun K _ _ Z _ g H h ↦ hL K Z g H h 0) H
  have hX (K : Type u) [CommRing K] [Algebra R K] : ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of K)))
      (g : Z ⟶ X), IsPullback g (Z ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
    ⟨_, PullbackFirstProjection.over _ _, _, (IsPullback.of_hasPullback _ _).flip⟩
  have hIQ : I = Module.annihilator R Q := by
    refine le_antisymm ?_ ?_
    · obtain ⟨Z, _, g, H⟩ := hX (R ⧸ Module.annihilator R Q)
      simpa [Ideal.mk_ker] using (hI H).1 ((key H).2 Ideal.mk_ker.ge)
    · obtain ⟨Z, _, g, H⟩ := hX (R ⧸ I)
      simpa [Ideal.mk_ker] using (key H).1 ((hI H).2 Ideal.mk_ker.ge)
  obtain ⟨Z, _, g, H⟩ := hX (ResidueField R)
  have h1 : LineBundleClass.pullback g (LineBundleClass.mk L) = 1 :=
    (hI H).2 ((le_maximalIdeal hne).trans (ker_residue (R := R)).ge)
  obtain ⟨E⟩ := hQ _ Z g H
  have : IsProper (Z ↘ Spec (.of (ResidueField R))) := MorphismProperty.of_isPullback H ‹_›
  have : GeometricallyIntegral (Z ↘ Spec (.of (ResidueField R))) :=
    MorphismProperty.of_isPullback H ‹_›
  -- So the fibre of `Q` at the closed point is a line, and `Q` is isomorphic to `R ⧸ I`.
  obtain ⟨v, r, hr, hv⟩ := Module.exists_smul_mem_span_range_of_finrank_le (R := R)
    (InvertibleSheaf.finrank_tensorProduct_eq_one_of_mk_eq_one (ResidueField R) _
      ((LineBundleClass.pullback_mk g L).symm.trans h1) E).le
  obtain ⟨E₁, -⟩ := exists_linearEquiv_tmul_eq_one_of_smul_mem_span_singleton (S := R ⧸ I)
    (v := v 0) (hIQ.ge.trans Ideal.mk_ker.ge)
    ((isUnit_of_map_unit (residue R) r (isUnit_iff_ne_zero.2 hr)).map (algebraMap R (R ⧸ I)))
    (by simpa [Set.range_unique] using hv)
  have hIQ' : I • (⊤ : Submodule R Q) = ⊥ := by
    rw [hIQ, ← Submodule.annihilator_top, Submodule.annihilator_smul]
  let E₂ : (R ⧸ I) ≃ₗ[R] Q := (E₁.symm.restrictScalars R).trans
    ((quotTensorEquivQuotSMul Q I).trans (Submodule.quotEquivOfEqBot _ hIQ'))
  exact .of_linearEquiv (E₂.restrictScalars A)

end Local

end TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- The prime ideal of the closed point of a local ring is the maximal ideal. -/
private theorem asIdeal_closedPoint (R : Type u) [CommRing R] [IsLocalRing R] :
    (closedPoint R).asIdeal = maximalIdeal R := by
  rw [closedPoint]

variable {X Y S : Scheme.{u}} {π : X ⟶ Y} [IsProper π] [Flat π] [GeometricallyIntegral π]
  {f : Y ⟶ S}

variable [Flat f] [IsLocallyNoetherian Y]

omit [Flat f] in
/-- Base change to an algebra `B` over the local ring of `Y` at `y` makes `L` trivial exactly when
the stalk at `y` of the ideal of the triviality locus vanishes in `B`. -/
private theorem pullback_pullback_eq_one_iff_stalkIdeal_le_ker {e : Y ⟶ X} (he : e ≫ π = 𝟙 Y)
    {L : LineBundleClass X} (heL : pullback e L = 1) {y : Y} {X' : Scheme.{u}} {g' : X' ⟶ X}
    {q' : X' ⟶ Spec (Y.presheaf.stalk y)} (H : IsPullback g' q' π (Y.fromSpecStalk y))
    {B : Type u} [CommRing B] {φ : Y.presheaf.stalk y →+* B} {W : Scheme.{u}} {g : W ⟶ X'}
    {q : W ⟶ Spec (.of B)} (Hg : IsPullback g q q' (Spec.map (CommRingCat.ofHom φ))) :
    pullback g (pullback g' L) = 1 ↔ (L.trivialLocus π).stalkIdeal y ≤ RingHom.ker φ := by
  rw [pullback_comp, ← trivialLocus_le_ker_iff_of_isPullback he _ heL (Hg.paste_horiz H),
    ← Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.le_map_iff_comap_le,
    ← Scheme.IdealSheafData.equivOfIsAffine.symm_apply_apply (Scheme.IdealSheafData.comap _ _),
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply, Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.ideal_comap_fromSpecStalk_top]
  exact Ideal.ofIdealTop_le_ker_Spec_map_iff _ (CommRingCat.ofHom φ)

omit [Flat f] in
/-- If the triviality locus is locally quasi-finite over `S`, then the closed point of the local
scheme of `Y` at `y` is the only point in the closed fibre over `S` at which `L` can be trivial. -/
private theorem ker_algebraMap_eq_maximalIdeal_of_pullback_eq_one {e : Y ⟶ X} (he : e ≫ π = 𝟙 Y)
    {L : LineBundleClass X} (heL : pullback e L = 1)
    [LocallyQuasiFinite ((L.trivialLocus π).subschemeι ≫ f)] {y : Y} {K : Type u} [Field K]
    [Algebra (Y.presheaf.stalk y) K] {W : Scheme.{u}} {g : W ⟶ X} {q : W ⟶ Spec (.of K)}
    (H : IsPullback g q π (Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) K)) ≫
      Y.fromSpecStalk y)) (h1 : pullback g L = 1)
    (hK : (maximalIdeal (S.presheaf.stalk (f y))).map (f.stalkMap y).hom ≤
      RingHom.ker (algebraMap (Y.presheaf.stalk y) K)) :
    RingHom.ker (algebraMap (Y.presheaf.stalk y) K) = maximalIdeal (Y.presheaf.stalk y) := by
  let pt : Spec (Y.presheaf.stalk y) := ⟨RingHom.ker (algebraMap _ K), RingHom.ker_isPrime _⟩
  have hpt : (Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) K)) ≫
      Y.fromSpecStalk y) (closedPoint K) = Y.fromSpecStalk y pt :=
    congrArg (Y.fromSpecStalk y) (Spec.map_algebraMap_closedPoint _ K)
  rw [pullback_eq_one_iff_pullback_fiberι_eq_one _ _ H, ← mem_support_trivialLocus_iff he _ heL,
    hpt] at h1
  have hpA : Spec.map (f.stalkMap y) pt = closedPoint (S.presheaf.stalk (f y)) :=
    PrimeSpectrum.ext <| by
      rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal, asIdeal_closedPoint]
      exact le_antisymm (le_maximalIdeal (Ideal.comap_ne_top _ (RingHom.ker_ne_top _)))
        (Ideal.map_le_iff_le_comap.1 hK)
  exact (congrArg PrimeSpectrum.asIdeal (Scheme.Hom.eq_closedPoint_of_fromSpecStalk_mem_range
    (Scheme.IdealSheafData.subschemeι _) f
    (Scheme.IdealSheafData.range_subschemeι _ |>.superset h1) hpA)).trans (asIdeal_closedPoint _)

/-- The local form of `flat_subschemeι_trivialLocus_comp` at a point `y` of `Y`, for the stalk at
`y` of the ideal of the triviality locus. -/
private theorem flat_quotient_stalkIdeal_comp_stalkMap {e : Y ⟶ X} (he : e ≫ π = 𝟙 Y)
    (L : InvertibleSheaf X) (heL : pullback e (mk L) = 1)
    [LocallyQuasiFinite (((mk L).trivialLocus π).subschemeι ≫ f)]
    {y : Y} (hL : ∀ y' : Y, y' ⤳ y → pullback (π.fiberι y') (mk L) ≠ 1 → ∀ n,
      Subsingleton (Cohomology ((Scheme.Modules.pullback (π.fiberι y')).obj L.obj) n))
    (hdim : topologicalKrullDim (π.fiber y) ≤ ((depth (ModuleCat.of (Y.presheaf.stalk y)
      (Y.presheaf.stalk y ⧸ (maximalIdeal (S.presheaf.stalk (f y))).map (f.stalkMap y).hom)) :
        ℕ∞) : WithBot ℕ∞)) :
    ((Ideal.Quotient.mk (((mk L).trivialLocus π).stalkIdeal y)).comp (f.stalkMap y).hom).Flat := by
  let A := S.presheaf.stalk (f y)
  let R := Y.presheaf.stalk y
  let : Algebra A R := (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap A R) := inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.Flat A R := by
    rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact Flat.stalkMap f y
  let t : Spec (.of R) ⟶ Y := Y.fromSpecStalk y
  let X' := Limits.pullback π t
  let g' : X' ⟶ X := Limits.pullback.fst π t
  let : X'.Over (Spec (.of R)) := ⟨Limits.pullback.snd π t⟩
  have H : IsPullback g' (X' ↘ Spec (.of R)) π t := .of_hasPullback π t
  have : IsProper (X' ↘ Spec (.of R)) := MorphismProperty.of_isPullback H ‹_›
  have : Flat (X' ↘ Spec (.of R)) := MorphismProperty.of_isPullback H ‹_›
  have : GeometricallyIntegral (X' ↘ Spec (.of R)) := MorphismProperty.of_isPullback H ‹_›
  obtain ⟨e', he', -⟩ := exists_comp_eq_id_pullback_eq_one_of_isPullback he heL H
  have hL' : pullback g' (mk L) = mk ((InvertibleSheaf.pullback g').obj L) := pullback_mk _ _
  obtain ⟨d, hd⟩ :=
    (π.fiberToSpecResidueField y).exists_topologicalKrullDim_eq_natCast (k := Y.residueField y)
  have hd' : (d : ℕ∞) ≤ _ :=
    WithBot.coe_le_coe.1 ((WithBot.coe_natCast d).trans_le (hd.ge.trans hdim))
  -- The image in `Y` of a point of `Spec R` with values in a field.
  have hty : t (closedPoint R) = y := Scheme.fromSpecStalk_closedPoint
  let pt (K : Type u) [Field K] [Algebra R K] : Spec (.of R) :=
    ⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩
  have hpt (K : Type u) [Field K] [Algebra R K] :
      (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ t) (closedPoint K) = t (pt K) :=
    congrArg t (Spec.map_algebraMap_closedPoint R K)
  rw [← RingHom.algebraMap_toAlgebra (f.stalkMap y).hom, ← Ideal.Quotient.algebraMap_eq,
    ← IsScalarTower.algebraMap_eq A R (R ⧸ _), RingHom.flat_algebraMap_iff]
  refine InvertibleSheaf.flat_quotient_of_pullback_mk_eq_one_iff_le_ker
    ((InvertibleSheaf.pullback g').obj L) he' hd' ?_ ?_ ?_
    (hL' ▸ pullback_pullback_eq_one_iff_stalkIdeal_le_ker he heL H)
  · intro K _ _ W _ g Hg hK
    -- The image of `Spec K` in `Y` is `y`, so `W` is a base change of the fibre over `y`.
    refine (topologicalKrullDim_fiber_of_subsingleton (W ↘ Spec (.of K)) (closedPoint K)).ge.trans
      ((topologicalKrullDim_fiber_of_isPullback (Hg.paste_horiz H) _).trans_le ?_)
    rw [hpt K, show pt K = closedPoint R from
      PrimeSpectrum.ext (hK.trans (asIdeal_closedPoint R).symm), hty, hd]
  · intro K _ _ W _ g Hg hne n
    rw [← hL', pullback_comp, Ne,
      pullback_eq_one_iff_pullback_fiberι_eq_one _ _ (Hg.paste_horiz H)] at hne
    have hspec := ((specializes_closedPoint (pt K)).map t.continuous).trans (specializes_of_eq hty)
    have := ((Hg.paste_horiz H).subsingleton_cohomology_fiber_iff_of_field L.obj n
      (closedPoint K)).1 (hL _ ((specializes_of_eq (hpt K)).trans hspec) hne n)
    rw [InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj, ← Functor.comp_obj]
    exact (subsingleton_cohomology_congr ((Scheme.Modules.pullbackComp _ _).app L.obj) n).2 this
  · intro K _ _ W _ g Hg h1 hK
    rw [← hL', pullback_comp] at h1
    exact ker_algebraMap_eq_maximalIdeal_of_pullback_eq_one he heL (Hg.paste_horiz H) h1 hK

/-- **Flatness of the triviality locus.** Let `π : X ⟶ Y` be proper, flat and geometrically integral
with a section `e`, and `L` a line bundle on `X` trivial along `e`. Let `f : Y ⟶ S` be flat, with
`Y` locally Noetherian. Then the triviality locus of `L`, a closed subscheme of `Y`, is flat over
`S` if

* it is locally quasi-finite over `S`;
* at each of its points, the fibre of `π` has dimension at most the depth of the local ring of the
  fibre of `f`;
* `L` has no cohomology on the fibres of `π` on which it is not trivial, over the points of `Y` that
  specialize to a point of the locus. -/
theorem flat_subschemeι_trivialLocus_comp {e : Y ⟶ X} (he : e ≫ π = 𝟙 Y) (L : InvertibleSheaf X)
    (heL : pullback e (mk L) = 1)
    [LocallyQuasiFinite (((mk L).trivialLocus π).subschemeι ≫ f)]
    (hdim : ∀ (s : S) (z : f.fiber s), f.fiberι s z ∈ ((mk L).trivialLocus π).support →
      topologicalKrullDim (π.fiber (f.fiberι s z)) ≤ ((depth (ModuleCat.of
        ((f.fiber s).presheaf.stalk z) ((f.fiber s).presheaf.stalk z)) : ℕ∞) : WithBot ℕ∞))
    (hL : ∀ ⦃y z : Y⦄, y ⤳ z → z ∈ ((mk L).trivialLocus π).support →
      pullback (π.fiberι y) (mk L) ≠ 1 → ∀ n,
        Subsingleton (Cohomology ((Scheme.Modules.pullback (π.fiberι y)).obj L.obj) n)) :
    Flat (((mk L).trivialLocus π).subschemeι ≫ f) := by
  set Z := (mk L).trivialLocus π
  refine Flat.of_stalkMap _ fun w ↦ ?_
  have hy : Z.subschemeι w ∈ Z.support := Z.range_subschemeι.subset ⟨w, rfl⟩
  have hflat := flat_quotient_stalkIdeal_comp_stalkMap (f := f) he L heL (fun _ h ↦ hL h hy) (by
    have h := hdim _ (f.asFiber (Z.subschemeι w)) (by rwa [f.fiberι_asFiber])
    have : IsNoetherianRing ((f.fiber _).presheaf.stalk (f.asFiber (Z.subschemeι w))) :=
      isNoetherianRing_of_surjective _ _ _ ((f.fiberι _).stalkMap_surjective _)
    rwa [f.depth_stalk_fiber, f.fiberι_asFiber] at h)
  -- The local ring of `Z` at `w` is the quotient of that of `Y` by the stalk ideal.
  have hmk : (Z.stalkQuotientStalkIdealEquiv w).toRingHom.comp (Ideal.Quotient.mk _) =
      (Z.subschemeι.stalkMap w).hom := by ext; simp
  have hflat' := hflat.comp (.of_bijective (f := (Z.stalkQuotientStalkIdealEquiv w).toRingHom)
    (Z.stalkQuotientStalkIdealEquiv w).bijective)
  rwa [← RingHom.comp_assoc, hmk, ← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp] at hflat'

end TauCeti.AlgebraicGeometry.LineBundleClass
