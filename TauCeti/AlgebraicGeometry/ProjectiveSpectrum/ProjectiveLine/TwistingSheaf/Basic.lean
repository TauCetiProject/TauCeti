/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates

/-!
# Twisting sheaves on the projective line

Coefficient extension preserves twists and their standard chart generators.
On chart overlaps the transition formulas specialize the graded identities to the
homogeneous coordinates of the projective line.

The degree-one twist is an invertible sheaf over any commutative coefficient ring.
Its homogeneous coordinates are global sections, with nonvanishing loci the standard charts.
At field-valued points these sections share a common generator, and at chart origins only
the corresponding coordinate survives.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MonoidalCategory Opposite
open Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

section CoefficientExtension

variable (R : Type u) [CommRing R]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "P" => projectiveLine R
local notation "D" i => Proj.basicOpen 𝒜 (coord R i)

/-- Extension of the coefficient ring on the projective line preserves twists. -/
noncomputable def pullbackBaseChangeProjectionTwistingSheafIso
    (S : Type u) [CommRing S] [Algebra R S] (m : ℤ) :
    (pullback (baseChangeProjection R S)).obj (Proj.twistingSheaf 𝒜 m) ≅
      Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)) m :=
  (pullbackCongr (baseChangeProjection_eq_map R S)).app _ ≪≫
    Proj.pullbackTwistingSheafIso (coefficientMap R S) (coefficientMap_irrelevant R S)
      (coord R) (coord_mem R) (iSup_basicOpen_coord_eq_top R) m

variable (S : Type u) [CommRing S] [Algebra R S]

local notation "ℬ" => SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)
local notation "F" => Proj.map (coefficientMap R S) (coefficientMap_irrelevant R S)

/-- The base-change projection pulls a standard chart back to its extended chart. -/
@[simp]
theorem baseChangeProjection_preimage_basicOpen_coord (i : Fin 2) :
    (baseChangeProjection R S) ⁻¹ᵁ (D i) = Proj.basicOpen ℬ (coord S i) := by
  rw [baseChangeProjection_eq_map, Proj.map_preimage_basicOpen, coefficientMap_coord]

private theorem generator_under_pullbackCongr (m : ℤ) (i : Fin 2)
    (f : projectiveLine S ⟶ projectiveLine R) (h : f = F) :
    ((pullbackCongr h).app _ ≪≫
      Proj.pullbackTwistingSheafIso (coefficientMap R S) (coefficientMap_irrelevant R S)
        (coord R) (coord_mem R) (iSup_basicOpen_coord_eq_top R) m).hom.app (f ⁻¹ᵁ D i)
      (f.pullbackSections (Proj.twistingSheaf 𝒜 m) (D i)
        (Proj.twistingSheaf.chartGenerator m (coord R i) (coord_mem R i) (D i) le_rfl)) =
      Proj.twistingSheaf.chartGenerator m (coord S i) (coord_mem S i) (f ⁻¹ᵁ D i)
        (by rw [h, Proj.map_preimage_basicOpen, coefficientMap_coord]) := by
  subst f
  rw [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Iso.app_hom]
  rw [← Scheme.Hom.pullbackSectionsLE_self]
  rw [Scheme.Hom.pullbackSectionsLE_congr, Scheme.Hom.pullbackSectionsLE_self,
    Proj.pullbackTwistingSheafIso_hom, Proj.pullbackTwistingSheafMap_app_pullbackSections]
  simpa only [coefficientMap_coord R S i] using
    Proj.twistingSheaf.comap_chartGenerator (coefficientMap R S) (coefficientMap_irrelevant R S)
      m (coord_mem R i) le_rfl Set.Subset.rfl

/-- The coefficient-extension isomorphism sends each pulled-back chart generator to the
corresponding generator over the extended coefficients. -/
@[simp]
theorem pullbackBaseChangeProjectionTwistingSheafIso_hom_app_generator (m : ℤ) (i : Fin 2) :
    (pullbackBaseChangeProjectionTwistingSheafIso R S m).hom.app
      ((baseChangeProjection R S) ⁻¹ᵁ D i)
      ((baseChangeProjection R S).pullbackSections (Proj.twistingSheaf 𝒜 m) (D i)
        (Proj.twistingSheaf.chartGenerator m (coord R i) (coord_mem R i) (D i) le_rfl)) =
      Proj.twistingSheaf.chartGenerator m (coord S i) (coord_mem S i)
        ((baseChangeProjection R S) ⁻¹ᵁ D i)
        (baseChangeProjection_preimage_basicOpen_coord R S i).le := by
  rw [pullbackBaseChangeProjectionTwistingSheafIso]
  exact generator_under_pullbackCongr R S m i _ (baseChangeProjection_eq_map R S)

/-- On the overlap, the generator at the other coordinate equals the chosen generator times
the `n`th power of the restricted affine coordinate. -/
theorem chartGenerator_transition (n : ℕ) (i : Fin 2) (V : (P).Opens)
    (hi : V ≤ D i) (hj : V ≤ D i.rev) :
    Proj.twistingSheaf.chartGenerator (n : ℤ) (coord R i.rev) (coord_mem R i.rev) V hj =
      ((P).presheaf.map (homOfLE hi).op (affineCoordinate R i)) ^ n •
        Proj.twistingSheaf.chartGenerator (n : ℤ) (coord R i) (coord_mem R i) V hi := by
  rw [affineCoordinate_def, awayEquivPolynomial_symm_X]
  exact Proj.twistingSheaf.chartGenerator_transition n (coord_mem R i) (coord_mem R i.rev) V hi hj

/-- On the overlap, the degree `-n` generator at coordinate `i` equals the other generator times
the `n`th power of the restricted affine coordinate. -/
theorem chartGenerator_neg_transition (n : ℕ) (i : Fin 2) (V : (P).Opens)
    (hi : V ≤ D i) (hj : V ≤ D i.rev) :
    Proj.twistingSheaf.chartGenerator (-(n : ℤ)) (coord R i) (coord_mem R i) V hi =
      ((P).presheaf.map (homOfLE hi).op (affineCoordinate R i)) ^ n •
        Proj.twistingSheaf.chartGenerator (-(n : ℤ)) (coord R i.rev) (coord_mem R i.rev) V hj := by
  rw [affineCoordinate_def, awayEquivPolynomial_symm_X]
  exact Proj.twistingSheaf.chartGenerator_neg_transition n
    (coord_mem R i) (coord_mem R i.rev) V hi hj

end CoefficientExtension

noncomputable section

section CoordinateSections

variable (R : Type u) [CommRing R]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

/-- The degree-one twisting line bundle on the projective line. -/
def twistingLineBundleOne : InvertibleSheaf (projectiveLine R) :=
  ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩

/-- The underlying module of the degree-one twisting line bundle. -/
@[simp]
theorem twistingLineBundleOne_obj : (twistingLineBundleOne R).obj = Proj.twistingSheaf 𝒜 1 :=
  (rfl)

/-- A homogeneous coordinate as a global section of the degree-one twist. -/
def coordinateSection (i : Fin 2) : Γ((twistingLineBundleOne R).obj, ⊤) :=
  Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨coord R i, coord_mem R i⟩

/-- The coordinate section is the homogeneous coordinate in the usual twisting sheaf. -/
theorem coordinateSection_def (i : Fin 2) :
    (eqToHom (twistingLineBundleOne_obj R)).app ⊤ (coordinateSection R i) =
      Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨coord R i, coord_mem R i⟩ :=
  (rfl)

/-- A coordinate section generates the twisting line on its standard open. -/
@[simp]
theorem nonvanishingLocus_coordinateSection (i : Fin 2) :
    Scheme.Modules.nonvanishingLocus (twistingLineBundleOne R).obj (coordinateSection R i) =
      Proj.basicOpen 𝒜 (coord R i) := by
  exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
    (fun j : ULift.{u} (Fin 2) ↦ coord R j.down) (fun j ↦ coord_mem R j.down)
    (by simpa only [iSup_ulift] using iSup_basicOpen_coord_eq_top R)
    1 ⟨coord R i, coord_mem R i⟩

/-- At a field-valued point, the two coordinate sections are multiples of a common
nonzero section, and at least one coefficient is nonzero. -/
theorem exists_pullbackSections_coordinateSection_eq_smul {K : Type u} [Field K]
    (a : Spec (.of K) ⟶ projectiveLine R) :
    ∃ (t : Γ((Scheme.Modules.pullback a).obj (twistingLineBundleOne R).obj, ⊤))
      (c : Fin 2 → K), t ≠ 0 ∧ (∃ i, c i ≠ 0) ∧ ∀ j,
      a.pullbackSections (twistingLineBundleOne R).obj ⊤ (coordinateSection R j) =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv (c j) • t := by
  obtain ⟨w, hw⟩ := a.exists_isHomogeneousCoordinates_of_isLocalRing (twistingLineBundleOne R)
    (coordinateSection R)
  obtain ⟨i, hi⟩ := hw.exists_isUnit_of_isLocalRing (by
    simp_rw [nonvanishingLocus_coordinateSection]
    exact iSup_basicOpen_coord_eq_top R)
  obtain ⟨Φ, hΦ, hΦw⟩ := Scheme.Hom.isHomogeneousCoordinates_iff.mp hw
  obtain ⟨e, he⟩ := Scheme.Hom.isSectionLift_iff.mp hΦ
  let eΓ := Scheme.ΓSpecIso (.of K)
  -- Sections of the monoidal unit are definitionally sections of the structure sheaf.
  let one : Γ(𝟙_ (Spec (.of K)).Modules, ⊤) := (1 : Γ(Spec (.of K), ⊤))
  let t := e.inv.app ⊤ one
  refine ⟨t, fun j ↦ eΓ.hom (w j), ?_, ⟨i, (hi.map eΓ.hom.hom).ne_zero⟩, ?_⟩
  · intro ht
    have h : e.hom.app ⊤ t = one := CategoryTheory.Iso.modules_inv_hom_id_app_apply e _ _
    rw [ht, map_zero] at h
    have hne : (0 : Γ(Spec (.of K), ⊤)) ≠ 1 := zero_ne_one
    exact hne h
  · intro j
    have hp : e.inv.app ⊤ (w j) =
        a.pullbackSections ((twistingLineBundleOne R)).obj ⊤ (coordinateSection R j) := by
      rw [← hΦw j, he, Scheme.Hom.pullbackSectionsLE_top]
      exact CategoryTheory.Iso.modules_hom_inv_id_app_apply e _ _
    have hΓ : eΓ.inv (eΓ.hom (w j)) = w j := by simp
    have hunit : (w j) • one = w j :=
      (Scheme.Modules.unit_smul_eq_mul (Spec (.of K)) ⊤ (w j) one).trans (mul_one (w j))
    have hlin : e.inv.app ⊤ (w j • one) = w j • t :=
      (e.inv.val.app (op ⊤)).hom.map_smul (w j) one
    rw [← hp, hΓ, ← hlin, hunit]

end CoordinateSections

section FieldCoordinateSections

variable (k : Type u) [Field k]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)

/-- At the origin of the `i`th chart, exactly the `i`th coordinate section survives. -/
@[simp↓] -- Match the coordinate pullback before simplifying its dependent open argument.
theorem polynomialPoint_zero_pullbackSections_coordinateSection_eq_zero_iff (i j : Fin 2) :
    (polynomialPoint k (RingHom.id k) i 0).pullbackSections (twistingLineBundleOne k).obj ⊤
      (coordinateSection k j) = 0 ↔ i ≠ j := by
  let g := polynomialPoint k (RingHom.id k) i 0
  let L := (twistingLineBundleOne k).obj
  have : SheafOfModules.isInvertible (projectiveLine k) L :=
    (twistingLineBundleOne k).property
  have : SheafOfModules.isInvertible (Spec (.of k)) ((Scheme.Modules.pullback g).obj L) :=
    ((InvertibleSheaf.pullback g).obj (twistingLineBundleOne k)).property
  rw [← Scheme.Modules.nonvanishingLocus_eq_bot_iff, g.nonvanishingLocus_pullbackSections,
    nonvanishingLocus_coordinateSection k j, ← opensRange_polynomialChartι k j]
  constructor
  · rintro h rfl
    let x : Spec (.of k) := ⟨⊥, Ideal.isPrime_bot⟩
    have hx : x ∈ g ⁻¹ᵁ (polynomialChartι k i).opensRange :=
      (g.mem_preimage).mpr (by
        rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange]
        exact polynomialPoint_mem_range_polynomialChartι k (RingHom.id k) i 0 x)
    simp only [h, TopologicalSpace.Opens.mem_bot] at hx
  · intro h
    apply bot_unique
    intro x hx
    have hx' := (g.mem_preimage).mp hx
    rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange] at hx'
    exact ((polynomialPoint_mem_range_polynomialChartι_iff_of_ne k (RingHom.id k) h 0 x).mp
      hx' (Ideal.zero_mem _)).elim

end FieldCoordinateSections

end

end TauCeti.AlgebraicGeometry.projectiveLine
