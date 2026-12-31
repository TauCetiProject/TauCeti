/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Coordinate.Map
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction

/-!
# Polynomial chart points of the projective line

Evaluating one affine coordinate gives a point in a standard chart over any commutative ring.
On the overlap, reciprocal coordinates give the same point. The evaluation maps are natural
in the target ring and under extension of coefficients. The universal evaluations identify
the base-change squares of the polynomial charts. Every chart point with coefficient map the
identity is a section of `ℙ¹_R ⟶ Spec R` (`polynomialPoint_id_comp_over`); the origins of the
two charts give sections of the projective line and of its base changes. An endomorphism of
`ℙ¹_S` over `Spec S` that fixes the universal point of the second chart of the special fibre
fixes the special fibre.
Over a domain `R`, identifying `k(ℙ¹_R)` with `R(X)` turns the generic point into the universal
point `X` of the first chart (`SpecMap_functionFieldEquiv_fromSpecStalk`).
Over a nontrivial ring, two distinct chart points show that `ℙ¹_R ⟶ Spec R` is not an
isomorphism (`not_isIso_projToSpec`), so no scheme isomorphic over the base to the projective line
on the dual of `R²` is the base (`not_isIso_of_nonempty_iso_projectiveLine`).
-/

public section

open CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open TauCeti.SymmetricAlgebra

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry Polynomial

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

local notation "𝒜" => homogeneousSubmodule R (Fin 2 → R)

section Coordinates

variable {A : Type u} [CommSemiring A]

/-- The homogeneous coordinates obtained by evaluating the dehomogenized symmetric algebra. -/
noncomputable def pointCoordinates (f : R →+* A) (i : Fin 2) (a : A) :
    _root_.SymmetricAlgebra R (Fin 2 → R) →+* A :=
  (Polynomial.eval₂RingHom f a).comp (dehomogenize R i).toRingHom

/-- Evaluation of homogeneous coordinates sends scalar constants through the coefficient map. -/
@[simp]
lemma pointCoordinates_algebraMap (f : R →+* A) (i : Fin 2) (a : A) (r : R) :
    pointCoordinates R f i a
      (algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R)) r) = f r := by
  simp [pointCoordinates]

/-- The normalized coordinate has value one. -/
@[simp]
lemma pointCoordinates_coord_self (f : R →+* A) (i : Fin 2) (a : A) :
    pointCoordinates R f i a (coord R i) = 1 := by
  simp [pointCoordinates]

/-- The other homogeneous coordinate has the prescribed value. -/
@[simp]
lemma pointCoordinates_coord_rev (f : R →+* A) (i : Fin 2) (a : A) :
    pointCoordinates R f i a (coord R i.rev) = a := by
  simp [pointCoordinates]

/-- In the chart `D₊(Xᵢ)`, the linear form `m` takes the value `mᵢ + m_{rev i} a` at the point
whose `i`-th coordinate is `1` and other coordinate is `a`. -/
@[simp]
lemma pointCoordinates_ι (f : R →+* A) (i : Fin 2) (a : A) (m : Fin 2 → R) :
    pointCoordinates R f i a (_root_.SymmetricAlgebra.ι R (Fin 2 → R) m) =
      f (m i) + f (m i.rev) * a := by
  rw [ι_eq_smul_coord_add_smul_coord R i]
  simp only [Algebra.smul_def, map_add, map_mul, pointCoordinates_algebraMap,
    pointCoordinates_coord_self, pointCoordinates_coord_rev, mul_one]

/-- Normalized homogeneous coordinates map the irrelevant ideal to the unit ideal. -/
lemma pointCoordinates_irrelevant (f : R →+* A) (i : Fin 2) (a : A) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (pointCoordinates R f i a) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  simpa only [pointCoordinates_coord_self] using
    Ideal.mem_map_of_mem (pointCoordinates R f i a)
      (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos (coord_mem R i))

/-- Evaluated homogeneous coordinates commute with coefficient extension. -/
lemma pointCoordinates_comp_coefficientMap (f : S →+* A) (i : Fin 2) (a : A) :
    (pointCoordinates S f i a).comp (coefficientMap R S).toRingHom =
      pointCoordinates R (f.comp (algebraMap R S)) i a := by
  ext r
  · simp [pointCoordinates, coefficientMap_algebraMap]
  · simp only [RingHom.comp_apply, GradedRingHom.coe_toRingHom]
    rw [coefficientMap_ι,
      ι_eq_smul_coord_add_smul_coord S i,
      ι_eq_smul_coord_add_smul_coord R i]
    simp [pointCoordinates, Algebra.smul_def]

end Coordinates

variable {A : Type u} [CommRing A]

/-- The point with normalized coordinate `a` in the chart `D₊(Xᵢ)`, over the coefficient map `f`. -/
noncomputable def polynomialPoint (f : R →+* A) (i : Fin 2) (a : A) :
    Spec (.of A) ⟶ projectiveLine R :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f a)) ≫ polynomialChartι R i

/-- A polynomial chart point is obtained by evaluation followed by the polynomial chart. -/
lemma polynomialPoint_def (f : R →+* A) (i : Fin 2) (a : A) :
    polynomialPoint R f i a =
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom f a)) ≫ polynomialChartι R i := (rfl)

/-- The point with normalized coordinate `a` in a polynomial chart determines `a`. -/
lemma polynomialPoint_injective (f : R →+* A) (i : Fin 2) :
    Function.Injective (polynomialPoint R f i) := fun a b h ↦ by
  rw [polynomialPoint_def, polynomialPoint_def, cancel_mono] at h
  simpa using congr(($(Spec.map_injective h)).hom Polynomial.X)

/-- Two points of the same polynomial chart agree exactly when their coordinates do. -/
@[simp]
lemma polynomialPoint_inj (f : R →+* A) (i : Fin 2) {a b : A} :
    polynomialPoint R f i a = polynomialPoint R f i b ↔ a = b :=
  (polynomialPoint_injective R f i).eq_iff

/-- A polynomial chart point is the corresponding homogeneous-localization lift. -/
lemma polynomialPoint_eq_awayLift (f : R →+* A) (i : Fin 2) (a : A) :
    polynomialPoint R f i a =
      Spec.map (CommRingCat.ofHom (Away.lift 𝒜 (pointCoordinates R f i a)
        (by rw [pointCoordinates_coord_self]; exact isUnit_one))) ≫ awayι R i := by
  unfold polynomialPoint
  rw [polynomialChartι_def, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  -- Spec.map has reduced to a CommRingCat morphism. The chart-lift identity is an
  -- equality of the underlying ring homomorphisms, so expose those applications here.
  change (Polynomial.eval₂RingHom f a).comp (awayEquivPolynomial R i).toRingHom = _
  rw [awayEquivPolynomial_eq_lift, RingHom.comp_homogeneousLocalizationAwayLift]
  rfl

/-- On the overlap, reciprocal coordinates describe the same polynomial chart point. -/
theorem polynomialPoint_rev_of_mul_eq_one (f : R →+* A) (i : Fin 2)
    {a b : A} (hab : a * b = 1) :
    polynomialPoint R f i a = polynomialPoint R f i.rev b := by
  let φ := pointCoordinates R f i a
  have hself : φ (coord R i) = 1 := pointCoordinates_coord_self R f i a
  have hrev : φ (coord R i.rev) = a := pointCoordinates_coord_rev R f i a
  have hi : IsUnit (φ (coord R i)) := by
    rw [hself]
    exact isUnit_one
  have hj : IsUnit (φ (coord R i.rev)) := by
    rw [hrev]
    exact IsUnit.of_mul_eq_one b hab
  let e := awayEquivPolynomial R i.rev
  have h : (Away.lift 𝒜 φ hj).comp e.symm.toRingHom = Polynomial.eval₂RingHom f b := by
    apply Polynomial.ringHom_ext
    · intro r
      have hC : e.symm.toRingHom (C r) = algebraMap R _ r := by
        rw [← Polynomial.algebraMap_eq]
        exact e.symm.commutes r
      simp only [RingHom.comp_apply, hC, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
      exact (Away.lift_algebraMap φ hj (algebraMap R (𝒜 0) r)).trans (by simp [φ])
    · have hX : e.symm.toRingHom X = (awayEquivPolynomial R i.rev).symm X := rfl
      simp only [RingHom.comp_apply, hX, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [awayEquivPolynomial_symm_X, Away.lift_mk, Fin.rev_rev, pointCoordinates_coord_self,
        one_mul, pow_one]
      have hu : (↑hj.unit : A) * b = 1 := by
        rw [IsUnit.unit_spec, hrev]
        exact hab
      exact Units.inv_eq_of_mul_eq_one_right (u := hj.unit) hu
  have hinv : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
    RingHom.ext e.symm_apply_apply
  have hmap : Away.lift 𝒜 φ hj = (Polynomial.eval₂RingHom f b).comp
      (awayEquivPolynomial R i.rev).toRingEquiv.toRingHom := by
    simpa only [RingHom.comp_assoc, hinv, RingHom.comp_id] using
      congrArg (fun g : R[X] →+* A ↦ g.comp e.toRingHom) h
  calc
    _ = Spec.map (CommRingCat.ofHom (Away.lift 𝒜 φ hj)) ≫ awayι R i.rev := by
      rw [polynomialPoint_eq_awayLift R f i a]
      exact Proj.SpecMap_awayLift_awayι_eq φ (coord_mem R i) one_pos
        (coord_mem R i.rev) one_pos hi hj
    _ = _ := by
      rw [polynomialPoint_def, polynomialChartι_def, RingEquiv.toCommRingCatIso_hom,
        ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g) ≫ awayι R i.rev) hmap

/-- The point with homogeneous coordinates `[1 : 1]` is independent of the chart. -/
theorem polynomialPoint_one_eq (f : R →+* A) (i j : Fin 2) :
    polynomialPoint R f i 1 = polynomialPoint R f j 1 := by
  have h : polynomialPoint R f 0 1 = polynomialPoint R f 1 1 := by
    have hrev : (0 : Fin 2).rev = 1 := by decide
    simpa only [hrev] using polynomialPoint_rev_of_mul_eq_one R f 0 (one_mul 1)
  fin_cases i <;> fin_cases j
  · rfl
  · exact h
  · exact h.symm
  · rfl

/-- The canonical chart for the point with homogeneous coordinates `[1 : 1]` is chart zero. -/
@[simp]
theorem polynomialPoint_one (f : R →+* A) (i : Fin 2) :
    polynomialPoint R f i 1 = polynomialPoint R f 0 1 :=
  polynomialPoint_one_eq R f i 0

/-- A polynomial chart point is the morphism defined by its global homogeneous coordinates. -/
lemma polynomialPoint_eq_fromGlobalSections (f : R →+* A) (i : Fin 2) (a : A) :
    polynomialPoint R f i a =
      Proj.fromOfGlobalSections 𝒜
        ((Scheme.ΓSpecIso (.of A)).inv.hom.comp (pointCoordinates R f i a))
        (by rw [← Ideal.map_map, pointCoordinates_irrelevant, Ideal.map_top]) := by
  rw [Proj.fromOfGlobalSections_Spec_eq_awayLift _
    (pointCoordinates_irrelevant R f i a) one_pos (coord_mem R i)
    (by rw [pointCoordinates_coord_self]; exact isUnit_one)]
  exact polynomialPoint_eq_awayLift R f i a

/-- A polynomial chart point lies over its coefficient map. -/
@[reassoc]
lemma polynomialPoint_over (f : R →+* A) (i : Fin 2) (a : A) :
    polynomialPoint R f i a ≫ (projectiveLine R ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom f) := by
  rw [polynomialPoint, Category.assoc, polynomialChartι_over, ← Spec.map_comp]
  congr 1
  ext r
  simp

/-- The point with coordinate `a ∈ R` in an affine chart of the projective line over `R` is a
section of the structure morphism `ℙ¹_R ⟶ Spec R`; over a field it is a rational point. -/
@[reassoc (attr := simp)]
lemma polynomialPoint_id_comp_over (i : Fin 2) (a : R) :
    polynomialPoint R (RingHom.id R) i a ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _ := by
  rw [polynomialPoint_over, CommRingCat.ofHom_id, Spec.map_id]

/-- **The projective line is not the base.** Over a nontrivial ring `R`, the structure morphism
`ℙ¹_R ⟶ Spec R` is not an isomorphism: the chart points `0` and `1` are two distinct sections. -/
theorem not_isIso_projToSpec [Nontrivial R] : ¬ IsIso (projToSpec R (Fin 2 → R)) := fun _ ↦ by
  have h : polynomialPoint R (RingHom.id R) 0 0 = polynomialPoint R (RingHom.id R) 0 1 := by
    rw [← cancel_mono (projToSpec R (Fin 2 → R)), ← over_eq_projToSpec, polynomialPoint_over,
      polynomialPoint_over]
  exact zero_ne_one ((polynomialPoint_injective R (RingHom.id R) 0) h)

/-- A scheme isomorphic over the base to the projective line is not the base point.
This holds over every nontrivial commutative ring, and no action or homogeneity assumptions
on the scheme are needed. -/
theorem not_isIso_of_nonempty_iso_projectiveLine [Nontrivial R]
    {Y : Over (Spec (CommRingCat.of R))}
    (h : Nonempty (Y ≅ Over.mk (projToSpec R (Module.Dual R (Fin 2 → R))))) :
    ¬ IsIso Y.hom := by
  intro hiso
  obtain ⟨e⟩ := h
  have hline : IsIso (projToSpec R (Module.Dual R (Fin 2 → R))) := by
    -- Expose the structure map of the over-category object to use the triangle identity.
    change IsIso (Over.mk (projToSpec R (Module.Dual R (Fin 2 → R)))).hom
    rw [← Over.w e.inv]
    infer_instance
  -- Transport along the identification of `R²` with its dual.
  apply not_isIso_projToSpec R
  rw [← (Iso.inv_comp_eq _).mpr (Proj.symmetricAlgebraMapIso_hom_projToSpec R
    (Pi.basisFun R (Fin 2)).toDualEquiv).symm]
  infer_instance

/-- Polynomial chart points are natural under a homomorphism of target rings. -/
@[reassoc]
lemma SpecMap_polynomialPoint {B : Type u} [CommRing B] (f : R →+* A)
    (g : A →+* B) (i : Fin 2) (a : A) :
    Spec.map (CommRingCat.ofHom g) ≫ polynomialPoint R f i a =
      polynomialPoint R (g.comp f) i (g a) := by
  rw [polynomialPoint, polynomialPoint, ← Spec.map_comp_assoc]
  congr 2
  ext r <;> simp

/-- Native polynomial chart points commute with base change. -/
lemma polynomialPoint_comp_baseChangeProjection (f : S →+* A) (i : Fin 2) (a : A) :
    polynomialPoint S f i a ≫ baseChangeProjection R S =
      polynomialPoint R (f.comp (algebraMap R S)) i a := by
  rw [baseChangeProjection_eq_map, polynomialPoint_eq_fromGlobalSections,
    Proj.fromOfGlobalSections_map]
  simp only [RingHom.comp_assoc, pointCoordinates_comp_coefficientMap]
  exact (polynomialPoint_eq_fromGlobalSections R _ i a).symm

/-- The polynomial chart point with universal affine coordinate is the chart inclusion. -/
@[simp]
lemma polynomialPoint_X (i : Fin 2) :
    polynomialPoint R Polynomial.C i Polynomial.X = polynomialChartι R i := by
  have h : Polynomial.eval₂RingHom (Polynomial.C : R →+* R[X]) Polynomial.X =
      RingHom.id R[X] := by ext <;> simp
  simp [polynomialPoint, h]

/-- The polynomial charts commute with base change: the chart `D₊(Xᵢ)` of `ℙ¹_S` lies over the
chart `D₊(Xᵢ)` of `ℙ¹_R`, through extension of coefficients `R[X] → S[X]`. -/
@[reassoc]
lemma polynomialChartι_comp_baseChangeProjection (i : Fin 2) :
    polynomialChartι S i ≫ baseChangeProjection R S =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R S))) ≫
        polynomialChartι R i := by
  have h : Polynomial.eval₂RingHom (Polynomial.C.comp (algebraMap R S)) Polynomial.X =
      Polynomial.mapRingHom (algebraMap R S) := by ext <;> simp
  rw [← polynomialPoint_X, polynomialPoint_comp_baseChangeProjection, polynomialPoint_def, h]

/-- **Base change of a polynomial chart**: for an `R`-algebra `S`, the chart `D₊(Xᵢ)` of `ℙ¹_S`
is the preimage of the chart `D₊(Xᵢ)` of `ℙ¹_R` under the projection `ℙ¹_S ⟶ ℙ¹_R`, that is,
`Spec S[X] = Spec R[X] ×_{ℙ¹_R} ℙ¹_S`. -/
lemma isPullback_polynomialChartι_baseChangeProjection (i : Fin 2) :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R S))))
      (polynomialChartι S i) (polynomialChartι R i) (baseChangeProjection R S) := by
  refine IsPullback.of_bot ?_ (polynomialChartι_comp_baseChangeProjection R S i).symm
    (isPullback_baseChangeProjection R S)
  rw [polynomialChartι_over, polynomialChartι_over]
  exact isPullback_SpecMap_polynomial R S

/-- The normalized zero point in the second chart is the native infinity section. -/
@[simp]
lemma polynomialPoint_zero :
    polynomialPoint R (RingHom.id R) 1 0 = infinitySection R := by
  rw [infinitySection_def, polynomialPoint]
  have h : Polynomial.eval₂RingHom (RingHom.id R) (0 : R) = Polynomial.evalRingHom 0 := by
    ext <;> simp
  rw [h]

/-- A polynomial chart point lies in its own chart. -/
@[simp↓]
lemma polynomialPoint_mem_range_polynomialChartι (f : R →+* A) (i : Fin 2) (a : A)
    (x : Spec (.of A)) : polynomialPoint R f i a x ∈ Set.range (polynomialChartι R i) := by
  rw [polynomialPoint_def, Scheme.Hom.comp_apply]
  exact ⟨_, rfl⟩

/-- The point with normalized coordinate `a` in the chart `D₊(Xᵢ)` lies, at `x`, in the other
chart `D₊(Xⱼ)` exactly when `a` does not vanish at `x`. -/
@[simp↓]
lemma polynomialPoint_mem_range_polynomialChartι_iff_of_ne (f : R →+* A) {i j : Fin 2}
    (hij : i ≠ j) (a : A) (x : Spec (.of A)) :
    polynomialPoint R f i a x ∈ Set.range (polynomialChartι R j) ↔ a ∉ x.asIdeal := by
  obtain rfl : j = i.rev := by revert i j; decide
  -- `comap_asIdeal` is instantiated explicitly because `x` is a point of `Spec`, whose carrier
  -- is only definitionally `PrimeSpectrum`, so the bare pattern does not match.
  rw [polynomialPoint_def, Scheme.Hom.comp_apply, polynomialChartι_mem_range_iff, Spec.map_apply,
    CommRingCat.hom_ofHom, PrimeSpectrum.comap_asIdeal (eval₂RingHom f a) x, Ideal.mem_comap,
    coe_eval₂RingHom, eval₂_X]


/-- **An endomorphism fixing the universal point of the special fibre fixes the special fibre.**
Let `ρ : S → R` be a retraction of `R → S` and `j : ℙ¹_R ⟶ ℙ¹_S` a morphism over `Spec ρ` that is a
section of the projection `ℙ¹_S ⟶ ℙ¹_R`, the inclusion of the fibre over `Spec ρ`. An endomorphism
`g` of `ℙ¹_S` over `Spec S` that fixes the point `t = X` of the second chart with coefficients
`C ∘ ρ : S → R[X]` satisfies `j ≫ g = j`. -/
lemma comp_eq_self_of_polynomialPoint_comp_eq {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (ρ : S →+* R) (hρ : ρ.comp (algebraMap R S) = RingHom.id R)
    (j : projectiveLine R ⟶ projectiveLine S) (hj : j ≫ baseChangeProjection R S = 𝟙 _)
    (hj' : j ≫ (projectiveLine S ↘ Spec (.of S)) =
      (projectiveLine R ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom ρ))
    (g : projectiveLine S ⟶ projectiveLine S)
    (hg : g ≫ (projectiveLine S ↘ Spec (.of S)) = projectiveLine S ↘ Spec (.of S))
    (hgX : polynomialPoint S (Polynomial.C.comp ρ) 1 Polynomial.X ≫ g =
      polynomialPoint S (Polynomial.C.comp ρ) 1 Polynomial.X) :
    j ≫ g = j := by
  -- On the second chart, `j` is the point `t = X` with coefficients `C ∘ ρ`.
  have key : polynomialChartι R 1 ≫ j = polynomialPoint S (Polynomial.C.comp ρ) 1 Polynomial.X := by
    apply (isPullback_baseChangeProjection R S).hom_ext
    · rw [Category.assoc, hj, Category.comp_id, polynomialPoint_comp_baseChangeProjection,
        RingHom.comp_assoc, hρ, RingHom.comp_id, polynomialPoint_X]
    · rw [Category.assoc, hj', polynomialPoint_over, polynomialChartι_over_assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, Polynomial.algebraMap_eq]
  apply ext_of_isSchemeTheoreticallyDominant (polynomialChartι R 1)
    (projectiveLine S ↘ Spec (.of S))
  · rw [Category.assoc, hg]
  · rw [reassoc_of% key, hgX, key]

section FunctionField

variable [IsDomain R]

/-- Identifying `k(ℙ¹_R)` with `R(X)` identifies the generic-point morphism `Spec k(ℙ¹_R) ⟶ ℙ¹_R`
with the universal affine point `X` on the first polynomial chart. -/
theorem SpecMap_functionFieldEquiv_fromSpecStalk :
    Spec.map (CommRingCat.ofHom (functionFieldEquiv R).toRingHom) ≫
        (projectiveLine R).fromSpecStalk (genericPoint (projectiveLine R)) =
      polynomialPoint R (algebraMap R (RatFunc R)) 0 RatFunc.X := by
  let hU := isAffineOpen_image_awayι_top R 0
  have hmem : genericPoint (projectiveLine R) ∈ awayι R 0 ''ᵁ ⊤ :=
    TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _
  have hring : (projectiveLine R).germToFunctionField (awayι R 0 ''ᵁ ⊤) ≫
      CommRingCat.ofHom (functionFieldEquiv R).toRingHom =
      CommRingCat.ofHom (chartSectionsEquiv R 0).toRingHom ≫
        CommRingCat.ofHom (algebraMap R[X] (RatFunc R)) :=
    CommRingCat.hom_ext <| RingHom.ext fun a ↦ functionFieldEquiv_germToFunctionField R a
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hmem, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc]
  -- `IsAffineOpen.fromSpecStalk` produces the germ into the stalk at the generic point, whose
  -- composite with `functionFieldEquiv` is typed through `k(ℙ¹_R)`; `germToFunctionField` is the
  -- reducible abbreviation for that germ, so `change` only retypes the middle object.
  change Spec.map ((projectiveLine R).germToFunctionField (awayι R 0 ''ᵁ ⊤) ≫
      CommRingCat.ofHom (functionFieldEquiv R).toRingHom) ≫ hU.fromSpec = _
  rw [hring, Spec.map_comp_assoc, SpecMap_chartSectionsEquiv_fromSpec R 0, ← polynomialPoint_X,
    SpecMap_polynomialPoint, RatFunc.algebraMap_comp_C, ← RatFunc.algebraMap_eq_C,
    RatFunc.algebraMap_X]

end FunctionField

section ChartOrigin

open MonoidalCategory CartesianMonoidalCategory

variable {X : Scheme.{u}} [X.Over (Spec (.of R))]

local notation "f" => (X ↘ Spec (CommRingCat.of R))
local notation "p" => (projectiveLine R ↘ Spec (CommRingCat.of R))
local notation "Y" => Limits.pullback p f
local notation "p₁" => (pullback.fst p f)
local notation "p₂" => (pullback.snd p f)

/-- The section of the projective line at the origin of the `i`th chart. -/
noncomputable def chartOrigin (i : Fin 2) :
    𝟙_ (Over (Spec (.of R))) ⟶ projectiveLine.toOver R :=
  Over.homMk (projectiveLine.polynomialPoint R (RingHom.id R) i 0) (by
    -- The two over-category structure maps are the projective-line projection and the identity.
    exact projectiveLine.polynomialPoint_id_comp_over R i 0)

/-- The underlying scheme map of a coordinate parameter is its polynomial chart point. -/
@[simp]
theorem chartOrigin_left (i : Fin 2) :
    (chartOrigin R i).left = projectiveLine.polynomialPoint R (RingHom.id R) i 0 :=
  (rfl)

/-- The inclusion of the fibre over the origin of the `i`th projective-line chart. -/
noncomputable def chartOriginBaseChangeSection (i : Fin 2) : X ⟶ Y :=
  pullback.lift (f ≫ projectiveLine.polynomialPoint R (RingHom.id R) i 0) (𝟙 X) (by
    rw [Category.assoc, projectiveLine.polynomialPoint_over]
    simp)

/-- The base projection of the coordinate fiber inclusion is the identity. -/
@[reassoc (attr := simp)]
theorem chartOriginBaseChangeSection_snd (i : Fin 2) :
    chartOriginBaseChangeSection (X := X) R i ≫ p₂ = 𝟙 X :=
  pullback.lift_snd _ _ _

/-- The projective-line projection of the coordinate fiber inclusion is the chosen chart point. -/
@[reassoc (attr := simp)]
theorem chartOriginBaseChangeSection_fst (i : Fin 2) :
    chartOriginBaseChangeSection (X := X) R i ≫ p₁ =
      f ≫ projectiveLine.polynomialPoint R (RingHom.id R) i 0 :=
  pullback.lift_fst _ _ _

/-- Pulling back the chart origin gives the base-change section after the unit projection. -/
theorem pullback_map_chartOrigin_left (i : Fin 2) :
    ((Over.pullback f).map (chartOrigin R i)).left =
      pullback.snd (𝟙 _) f ≫ chartOriginBaseChangeSection (X := X) R i := by
  refine (Over.pullback_map_left f (k := chartOrigin R i) _).trans ?_
  dsimp only [Over.tensorUnit_hom]
  apply (IsPullback.of_hasPullback p f).hom_ext
  · refine (pullback.lift_fst _ _ _).trans ?_
    simp only [chartOrigin_left, Category.assoc, chartOriginBaseChangeSection_fst]
    rw [← pullback.condition_assoc, Category.id_comp]
  · refine (pullback.lift_snd _ _ _).trans ?_
    simp only [Category.assoc, chartOriginBaseChangeSection_snd, Category.comp_id]

end ChartOrigin

end TauCeti.AlgebraicGeometry.projectiveLine
