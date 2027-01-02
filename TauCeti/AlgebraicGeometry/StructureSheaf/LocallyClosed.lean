/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.StructureSheaf
public import TauCeti.RingTheory.Spectrum.Prime.BasicCondition
import TauCeti.AlgebraicGeometry.StructureSheaf
import TauCeti.RingTheory.Spectrum.Prime.RingHom
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Regular functions on locally closed subsets of a prime spectrum

Let `A` be a commutative ring and `S ⊆ Spec A` a locally closed subset. Write `a` for the
vanishing ideal of `S`, so `Spec (A ⧸ a)` is the reduced closure of `S`. Because `S` is open in
its closure, its preimage in `Spec (A ⧸ a)` is an open subset `locallyClosedOpen hS`, and the
ring of regular functions on `S` (with its reduced structure) is the ring of sections
`RegularFunctions hS` of the structure sheaf of `Spec (A ⧸ a)` over this open set.

This file develops the basic functoriality and gluing API of `RegularFunctions`:

* `RegularFunctions.map`: the canonical map `A →+* RegularFunctions hS`.
* `RegularFunctions.restrict`: restriction to a locally closed subset `T ⊆ S`.
* `RegularFunctions.eval`: evaluation along any ring map `φ : A →+* B` killing the vanishing ideal
  of `S` whose spectrum lands in `S`, specializing to basic charts (`toCoordinateRing`),
  residue fields (`toResidueField`), and field-valued points in arbitrary universes (`toField`).
* `RegularFunctions.isReduced`: `RegularFunctions hS` is always reduced.
* `RegularFunctions.eq_of_forall_toCoordinateRing_eq`,
  `RegularFunctions.eq_of_forall_toResidueField_eq`, and
  `RegularFunctions.existsUnique_toCoordinateRing_eq`: identity tests and gluing from compatible
  elements on basic charts covering `S`.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace PrimeSpectrum AlgebraicGeometry
open _root_.TauCeti

namespace TauCeti.AlgebraicGeometry.StructureSheaf

variable {A : Type u} [CommRing A] {S T U : Set (PrimeSpectrum A)}

/-- The open subset of the reduced closure `Spec (A ⧸ I(S))` corresponding to a locally closed
subset `S ⊆ Spec A`. -/
def locallyClosedOpen (hS : IsLocallyClosed S) :
    Opens (PrimeSpectrum.Top (A ⧸ vanishingIdeal S)) where
  carrier := comap (Ideal.Quotient.mk (vanishingIdeal S)) ⁻¹' S
  is_open' := by
    have heq : comap (Ideal.Quotient.mk (vanishingIdeal S)) ⁻¹' S =
        comap (Ideal.Quotient.mk (vanishingIdeal S)) ⁻¹' coborder S := by
      ext x
      have hx : comap (Ideal.Quotient.mk (vanishingIdeal S)) x ∈ closure S := by
        rw [← zeroLocus_vanishingIdeal_eq_closure, ← range_comap_quotientMk_eq_zeroLocus]
        exact ⟨x, rfl⟩
      exact ⟨fun h ↦ by simpa [coborder] using fun _ ↦ h,
        fun h ↦ by by_contra hns; exact h ⟨hx, hns⟩⟩
    rw [heq]
    exact hS.isOpen_coborder.preimage (continuous_comap _)

@[simp]
theorem mem_locallyClosedOpen (hS : IsLocallyClosed S)
    {x : PrimeSpectrum (A ⧸ vanishingIdeal S)} :
    x ∈ locallyClosedOpen hS ↔ comap (Ideal.Quotient.mk (vanishingIdeal S)) x ∈ S :=
  (Iff.rfl)

/-- The ring of regular functions on a locally closed subset `S ⊆ Spec A` endowed with the
reduced structure on the open subset of its closure `Spec (A ⧸ I(S))`. -/
abbrev RegularFunctions {S : Set (PrimeSpectrum A)} (hS : IsLocallyClosed S) : Type u :=
  (Spec.structureSheaf (A ⧸ vanishingIdeal S)).obj.obj (op (locallyClosedOpen hS))

namespace RegularFunctions

private theorem comap_algebraMap {R B : Type u} [CommRing R] [CommRing B] (f : R →+* B)
    (U : Opens (PrimeSpectrum.Top R)) (V : Opens (PrimeSpectrum.Top B))
    (hUV : V.carrier ⊆ comap f ⁻¹' U.carrier) (r : R) :
    _root_.AlgebraicGeometry.StructureSheaf.comap f U V hUV (algebraMap R _ r) =
      algebraMap B _ (f r) := by
  apply Subtype.ext
  funext p
  rw [_root_.AlgebraicGeometry.StructureSheaf.comap_apply]
  exact Localization.localRingHom_to_map _ _ f rfl r

private theorem comap_comp' {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    (f : R →+* B) (g : B →+* C) (U : Opens (PrimeSpectrum.Top R))
    (V : Opens (PrimeSpectrum.Top B)) (W : Opens (PrimeSpectrum.Top C))
    (hUV : V.carrier ⊆ comap f ⁻¹' U.carrier) (hVW : W.carrier ⊆ comap g ⁻¹' V.carrier) :
    (_root_.AlgebraicGeometry.StructureSheaf.comap g V W hVW).comp
        (_root_.AlgebraicGeometry.StructureSheaf.comap f U V hUV) =
      _root_.AlgebraicGeometry.StructureSheaf.comap (g.comp f) U W
        (fun _ hp ↦ hUV (hVW hp)) :=
  (_root_.AlgebraicGeometry.StructureSheaf.comap_comp f g U V W hUV hVW).symm

private theorem globalSectionsIso_inv_algebraMap {B : Type u} [CommRing B] (b : B) :
    (_root_.AlgebraicGeometry.StructureSheaf.globalSectionsIso (CommRingCat.of B)).inv.hom
      (algebraMap B ((Spec.structureSheaf B).obj.obj (op ⊤)) b) = b := by
  have h := congrArg (fun g : CommRingCat.of B ⟶ CommRingCat.of B ↦ g.hom b)
    (_root_.AlgebraicGeometry.StructureSheaf.globalSectionsIso (CommRingCat.of B)).hom_inv_id
  rw [CommRingCat.hom_comp, RingHom.comp_apply,
    _root_.AlgebraicGeometry.StructureSheaf.globalSectionsIso_hom] at h
  exact h

private theorem algebraMap_globalSectionsIso_inv {B : Type u} [CommRing B]
    (s : (Spec.structureSheaf B).obj.obj (op ⊤)) :
    algebraMap B ((Spec.structureSheaf B).obj.obj (op ⊤))
      ((_root_.AlgebraicGeometry.StructureSheaf.globalSectionsIso (CommRingCat.of B)).inv.hom s) =
      s := by
  have h := congrArg (fun g : (Spec.structureSheaf B).obj.obj (op ⊤) ⟶
      (Spec.structureSheaf B).obj.obj (op ⊤) ↦ g.hom s)
    (_root_.AlgebraicGeometry.StructureSheaf.globalSectionsIso (CommRingCat.of B)).inv_hom_id
  rw [CommRingCat.hom_comp, RingHom.comp_apply,
    _root_.AlgebraicGeometry.StructureSheaf.globalSectionsIso_hom] at h
  exact h

private theorem comp_globalSectionsIso_inv {B C : Type u} [CommRing B] [CommRing C]
    (ψ : B →+* C) :
    ψ.comp (_root_.AlgebraicGeometry.StructureSheaf.globalSectionsIso (CommRingCat.of B)).inv.hom =
      (_root_.AlgebraicGeometry.StructureSheaf.globalSectionsIso (CommRingCat.of C)).inv.hom.comp
        (_root_.AlgebraicGeometry.StructureSheaf.comap ψ ⊤ ⊤ fun _ _ ↦ Set.mem_univ _) := by
  apply RingHom.ext
  intro s
  have hs := algebraMap_globalSectionsIso_inv s
  set b := (_root_.AlgebraicGeometry.StructureSheaf.globalSectionsIso (CommRingCat.of B)).inv.hom s
  have h1 : _root_.AlgebraicGeometry.StructureSheaf.comap ψ ⊤ ⊤ (fun _ _ ↦ Set.mem_univ _) s =
      algebraMap C ((Spec.structureSheaf C).obj.obj (op ⊤)) (ψ b) := by
    rw [← hs]
    exact comap_algebraMap ψ ⊤ ⊤ _ b
  rw [RingHom.comp_apply, RingHom.comp_apply, h1, globalSectionsIso_inv_algebraMap]

private theorem preimage_locallyClosedOpen_subset (hT : IsLocallyClosed T) (hS : IsLocallyClosed S)
    (hTS : T ⊆ S) :
    (locallyClosedOpen hT).carrier ⊆
      comap (Ideal.Quotient.factor (vanishingIdeal_anti_mono hTS)) ⁻¹'
        (locallyClosedOpen hS).carrier := by
  intro x hx
  change comap (Ideal.Quotient.mk (vanishingIdeal S))
    (comap (Ideal.Quotient.factor (vanishingIdeal_anti_mono hTS)) x) ∈ S
  rw [← comap_comp_apply, Ideal.Quotient.factor_comp_mk]
  exact hTS hx

/-- The canonical ring map from `A` to the regular functions on `S`. -/
noncomputable def map (hS : IsLocallyClosed S) : A →+* RegularFunctions hS :=
  (algebraMap (A ⧸ vanishingIdeal S) (RegularFunctions hS)).comp
    (Ideal.Quotient.mk (vanishingIdeal S))

theorem map_def (hS : IsLocallyClosed S) :
    map hS = (algebraMap (A ⧸ vanishingIdeal S) (RegularFunctions hS)).comp
      (Ideal.Quotient.mk (vanishingIdeal S)) :=
  (rfl)

/-- Restriction of regular functions from `S` to a locally closed subset `T ⊆ S`. -/
noncomputable def restrict (hT : IsLocallyClosed T) (hS : IsLocallyClosed S) (hTS : T ⊆ S) :
    RegularFunctions hS →+* RegularFunctions hT :=
  _root_.AlgebraicGeometry.StructureSheaf.comap
    (Ideal.Quotient.factor (vanishingIdeal_anti_mono hTS))
    (locallyClosedOpen hS) (locallyClosedOpen hT) (preimage_locallyClosedOpen_subset hT hS hTS)

@[simp]
theorem restrict_id (hS : IsLocallyClosed S) :
    restrict hS hS Set.Subset.rfl = RingHom.id _ := by
  have hid : Ideal.Quotient.factor (vanishingIdeal_anti_mono (Set.Subset.refl S)) = RingHom.id _ :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)
  rw [restrict, _root_.AlgebraicGeometry.StructureSheaf.comap_congr hid _ _ _
    (fun p hp ↦ by rwa [PrimeSpectrum.comap_id])]
  exact _root_.AlgebraicGeometry.StructureSheaf.comap_id' _

theorem restrict_comp (hU : IsLocallyClosed U) (hT : IsLocallyClosed T) (hS : IsLocallyClosed S)
    (hUT : U ⊆ T) (hTS : T ⊆ S) :
    (restrict hU hT hUT).comp (restrict hT hS hTS) = restrict hU hS (hUT.trans hTS) := by
  dsimp only [restrict]
  rw [comap_comp']
  have hcomp :
      (Ideal.Quotient.factor (vanishingIdeal_anti_mono hUT)).comp
        (Ideal.Quotient.factor (vanishingIdeal_anti_mono hTS)) =
      Ideal.Quotient.factor (vanishingIdeal_anti_mono (hUT.trans hTS)) :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)
  exact _root_.AlgebraicGeometry.StructureSheaf.comap_congr hcomp _ _ _ _

@[simp]
theorem restrict_comp_map (hT : IsLocallyClosed T) (hS : IsLocallyClosed S) (hTS : T ⊆ S) :
    (restrict hT hS hTS).comp (map hS) = map hT := by
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, map, restrict, comap_algebraMap, Ideal.Quotient.factor_mk]

/-- Evaluate regular functions on `S` along a ring homomorphism `φ : A →+* B` that kills the
vanishing ideal of `S` and sends `Spec B` into `S`. -/
noncomputable def eval (hS : IsLocallyClosed S) {B : Type u} [CommRing B] (φ : A →+* B)
    (hφ : vanishingIdeal S ≤ RingHom.ker φ) (hmem : Set.range (comap φ) ⊆ S) :
    RegularFunctions hS →+* B :=
  (_root_.AlgebraicGeometry.StructureSheaf.globalSectionsIso (CommRingCat.of B)).inv.hom.comp
    (_root_.AlgebraicGeometry.StructureSheaf.comap
      (Ideal.Quotient.lift (vanishingIdeal S) φ fun _ hx ↦ RingHom.mem_ker.1 (hφ hx))
      (locallyClosedOpen hS) ⊤ fun p _ ↦ by
        change comap (Ideal.Quotient.mk (vanishingIdeal S))
          (comap (Ideal.Quotient.lift (vanishingIdeal S) φ _) p) ∈ S
        rw [← comap_comp_apply, Ideal.Quotient.lift_comp_mk]
        exact hmem ⟨p, rfl⟩)

@[simp]
theorem eval_comp_map (hS : IsLocallyClosed S) {B : Type u} [CommRing B] (φ : A →+* B)
    (hφ : vanishingIdeal S ≤ RingHom.ker φ) (hmem : Set.range (comap φ) ⊆ S) :
    (eval hS φ hφ hmem).comp (map hS) = φ := by
  apply RingHom.ext
  intro a
  dsimp only [RingHom.comp_apply, eval, map]
  have h1 := comap_algebraMap
    (Ideal.Quotient.lift (vanishingIdeal S) φ fun _ hx ↦ RingHom.mem_ker.1 (hφ hx))
    (locallyClosedOpen hS) ⊤
    (fun p _ ↦ by
      change comap (Ideal.Quotient.mk (vanishingIdeal S))
        (comap (Ideal.Quotient.lift (vanishingIdeal S) φ _) p) ∈ S
      rw [← comap_comp_apply, Ideal.Quotient.lift_comp_mk]
      exact hmem ⟨p, rfl⟩)
    (Ideal.Quotient.mk (vanishingIdeal S) a)
  rw [h1, Ideal.Quotient.lift_mk, globalSectionsIso_inv_algebraMap]

theorem eval_comp_restrict (hT : IsLocallyClosed T) (hS : IsLocallyClosed S) (hTS : T ⊆ S)
    {B : Type u} [CommRing B] (φ : A →+* B)
    (hφT : vanishingIdeal T ≤ RingHom.ker φ) (hmemT : Set.range (comap φ) ⊆ T) :
    (eval hT φ hφT hmemT).comp (restrict hT hS hTS) =
      eval hS φ ((vanishingIdeal_anti_mono hTS).trans hφT) (hmemT.trans hTS) := by
  dsimp only [eval, restrict]
  rw [RingHom.comp_assoc]
  have hcomp :
      (Ideal.Quotient.lift (vanishingIdeal T) φ fun _ hx ↦ RingHom.mem_ker.1 (hφT hx)).comp
        (Ideal.Quotient.factor (vanishingIdeal_anti_mono hTS)) =
      Ideal.Quotient.lift (vanishingIdeal S) φ fun _ hx ↦
        RingHom.mem_ker.1 (hφT (vanishingIdeal_anti_mono hTS hx)) :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)
  exact congrArg _ ((comap_comp' _ _ _ _ _ _ _).trans
    (_root_.AlgebraicGeometry.StructureSheaf.comap_congr hcomp _ _ _ _))

theorem comp_eval (hS : IsLocallyClosed S) {B C : Type u} [CommRing B] [CommRing C]
    (φ : A →+* B) (hφ : vanishingIdeal S ≤ RingHom.ker φ) (hmem : Set.range (comap φ) ⊆ S)
    (ψ : B →+* C) :
    ψ.comp (eval hS φ hφ hmem) =
      eval hS (ψ.comp φ) (fun _ hx ↦ by
          rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.1 (hφ hx), map_zero])
        (by
          rintro _ ⟨q, rfl⟩
          rw [comap_comp_apply]
          exact hmem ⟨comap ψ q, rfl⟩) := by
  dsimp only [eval]
  rw [← RingHom.comp_assoc, comp_globalSectionsIso_inv, RingHom.comp_assoc]
  have hcomp :
      ψ.comp (Ideal.Quotient.lift (vanishingIdeal S) φ fun _ hx ↦ RingHom.mem_ker.1 (hφ hx)) =
      Ideal.Quotient.lift (vanishingIdeal S) (ψ.comp φ) fun _ hx ↦ by
        rw [RingHom.comp_apply, RingHom.mem_ker.1 (hφ hx), map_zero] :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)
  exact congrArg _ ((comap_comp' _ _ _ _ _ _ _).trans
    (_root_.AlgebraicGeometry.StructureSheaf.comap_congr hcomp _ _ _ _))

/-- Restrict regular functions on `S` to a basic chart `c` contained in `S` whose equations
contain the vanishing ideal of `S`. -/
noncomputable def toCoordinateRing (hS : IsLocallyClosed S) (c : BasicCondition A)
    (hc : vanishingIdeal S ≤ c.equations) (hsub : c.carrier ⊆ S) :
    RegularFunctions hS →+* c.coordinateRing :=
  eval hS c.coefficientMap
    (fun _ hx ↦ RingHom.mem_ker.2 (c.coefficientMap_eq_zero_of_mem (hc hx)))
    (by rwa [c.range_comap_coefficientMap])

@[simp]
theorem toCoordinateRing_comp_map (hS : IsLocallyClosed S) (c : BasicCondition A)
    (hc : vanishingIdeal S ≤ c.equations) (hsub : c.carrier ⊆ S) :
    (toCoordinateRing hS c hc hsub).comp (map hS) = c.coefficientMap :=
  eval_comp_map _ _ _ _

theorem toCoordinateRing_comp_restrict (hT : IsLocallyClosed T) (hS : IsLocallyClosed S)
    (hTS : T ⊆ S) (c : BasicCondition A)
    (hc : vanishingIdeal T ≤ c.equations) (hsub : c.carrier ⊆ T) :
    (toCoordinateRing hT c hc hsub).comp (restrict hT hS hTS) =
      toCoordinateRing hS c ((vanishingIdeal_anti_mono hTS).trans hc) (hsub.trans hTS) :=
  eval_comp_restrict _ _ _ _ _ _

/-- Evaluate regular functions on `S` at the residue field of a point `p ∈ S`. -/
noncomputable def toResidueField (hS : IsLocallyClosed S) (p : PrimeSpectrum A) (hp : p ∈ S) :
    RegularFunctions hS →+* p.asIdeal.ResidueField :=
  eval hS (algebraMap A p.asIdeal.ResidueField)
    (fun _ hx ↦ Ideal.algebraMap_residueField_eq_zero.2 ((mem_vanishingIdeal S _).1 hx p hp))
    (by
      rintro _ ⟨q, rfl⟩
      have he : comap (algebraMap A p.asIdeal.ResidueField) q = p :=
        PrimeSpectrum.ext ((comap_asIdeal_eq_ker _ q).trans (Ideal.ker_algebraMap_residueField _))
      rwa [he])

@[simp]
theorem toResidueField_comp_map (hS : IsLocallyClosed S) (p : PrimeSpectrum A) (hp : p ∈ S) :
    (toResidueField hS p hp).comp (map hS) = algebraMap A p.asIdeal.ResidueField :=
  eval_comp_map _ _ _ _

theorem toResidueField_comp_restrict (hT : IsLocallyClosed T) (hS : IsLocallyClosed S)
    (hTS : T ⊆ S) (p : PrimeSpectrum A) (hp : p ∈ T) :
    (toResidueField hT p hp).comp (restrict hT hS hTS) = toResidueField hS p (hTS hp) :=
  eval_comp_restrict _ _ _ _ _ _

theorem toResidueField_comp_toCoordinateRing (hS : IsLocallyClosed S) (c : BasicCondition A)
    (hc : vanishingIdeal S ≤ c.equations) (hsub : c.carrier ⊆ S)
    (p : PrimeSpectrum A) (hpc : p ∈ c.carrier) :
    (c.toResidueField p hpc).comp (toCoordinateRing hS c hc hsub) =
      toResidueField hS p (hsub hpc) := by
  rw [toCoordinateRing, comp_eval]
  congr 1
  exact RingHom.ext (c.toResidueField_coefficientMap p hpc)

/-- Evaluate regular functions on `S` along a ring homomorphism `φ : A →+* K` to a field in any
universe whose kernel lies in `S`. -/
noncomputable def toField (hS : IsLocallyClosed S) {K : Type*} [Field K] (φ : A →+* K)
    (hp : (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum A) ∈ S) :
    RegularFunctions hS →+* K :=
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  (Ideal.ResidueField.lift (RingHom.ker φ) φ le_rfl
    fun _ ha ↦ isUnit_iff_ne_zero.2 ha).comp
    (toResidueField hS ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ hp)

@[simp]
theorem toField_comp_map (hS : IsLocallyClosed S) {K : Type*} [Field K] (φ : A →+* K)
    (hp : (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum A) ∈ S) :
    (toField hS φ hp).comp (map hS) = φ := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  rw [toField, RingHom.comp_assoc, toResidueField_comp_map]
  exact RingHom.ext (Ideal.ResidueField.lift_algebraMap _ φ le_rfl
    fun _ ha ↦ isUnit_iff_ne_zero.2 ha)

theorem toField_comp_restrict (hT : IsLocallyClosed T) (hS : IsLocallyClosed S) (hTS : T ⊆ S)
    {K : Type*} [Field K] (φ : A →+* K)
    (hp : (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum A) ∈ T) :
    (toField hT φ hp).comp (restrict hT hS hTS) = toField hS φ (hTS hp) := by
  rw [toField, toField, RingHom.comp_assoc, toResidueField_comp_restrict]

private theorem basicOpen_le_locallyClosedOpen (hS : IsLocallyClosed S) {s : A}
    (hsub : (⟨vanishingIdeal S, s⟩ : BasicCondition A).carrier ⊆ S) :
    basicOpen (Ideal.Quotient.mk (vanishingIdeal S) s) ≤ locallyClosedOpen hS := by
  intro x hx
  refine hsub (BasicCondition.mem_carrier.2 ⟨fun a ha ↦ ?_, hx⟩)
  exact Ideal.mem_comap.2 (by simp [Ideal.Quotient.eq_zero_iff_mem.2 ha])

private noncomputable def basicOpenAlgEquiv (S : Set (PrimeSpectrum A)) (s : A) :
    ((Spec.structureSheaf (A ⧸ vanishingIdeal S)).obj.obj
      (op (basicOpen (Ideal.Quotient.mk (vanishingIdeal S) s)))) ≃ₐ[A ⧸ vanishingIdeal S]
      (⟨vanishingIdeal S, s⟩ : BasicCondition A).coordinateRing :=
  IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk (vanishingIdeal S) s)) _ _

private theorem basicOpenAlgEquiv_comp_map (hS : IsLocallyClosed S) {s : A}
    (hsub : (⟨vanishingIdeal S, s⟩ : BasicCondition A).carrier ⊆ S) :
    (basicOpenAlgEquiv S s).toRingHom.comp
        ((Spec.structureSheaf (A ⧸ vanishingIdeal S)).obj.map
          (homOfLE (basicOpen_le_locallyClosedOpen hS hsub)).op).hom =
      toCoordinateRing hS ⟨vanishingIdeal S, s⟩ le_rfl hsub := by
  let a := vanishingIdeal S
  let sbar := Ideal.Quotient.mk a s
  let c : BasicCondition A := ⟨a, s⟩
  have hpre : (⊤ : Opens (PrimeSpectrum.Top c.coordinateRing)).carrier ⊆
      comap (algebraMap (A ⧸ a) c.coordinateRing) ⁻¹' (basicOpen sbar).carrier := fun p _ ↦ by
    change sbar ∉ (comap (algebraMap (A ⧸ a) c.coordinateRing) p).asIdeal
    intro hs
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hs
      (IsLocalization.Away.algebraMap_isUnit sbar))
  have hlift : Ideal.Quotient.lift a c.coefficientMap
        (fun _ hx ↦ c.coefficientMap_eq_zero_of_mem hx) =
      algebraMap (A ⧸ a) c.coordinateRing :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.lift_mk, c.coefficientMap_apply]; rfl)
  have heq :
      (basicOpenAlgEquiv S s).toRingHom =
      (_root_.AlgebraicGeometry.StructureSheaf.globalSectionsIso
        (CommRingCat.of c.coordinateRing)).inv.hom.comp
        (_root_.AlgebraicGeometry.StructureSheaf.comap (algebraMap (A ⧸ a) c.coordinateRing)
          (basicOpen sbar) ⊤ hpre) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers sbar)
    apply RingHom.ext
    intro r
    change (basicOpenAlgEquiv S s) (algebraMap (A ⧸ a) _ r) =
      (_root_.AlgebraicGeometry.StructureSheaf.globalSectionsIso
        (CommRingCat.of c.coordinateRing)).inv.hom
        (_root_.AlgebraicGeometry.StructureSheaf.comap (algebraMap (A ⧸ a) c.coordinateRing)
          (basicOpen sbar) ⊤ hpre (algebraMap (A ⧸ a) _ r))
    rw [AlgEquiv.commutes, comap_algebraMap, globalSectionsIso_inv_algebraMap]
  dsimp only [toCoordinateRing, eval]
  rw [heq, RingHom.comp_assoc, _root_.AlgebraicGeometry.StructureSheaf.comap_comp_map]
  congr 1
  exact _root_.AlgebraicGeometry.StructureSheaf.comap_congr hlift.symm _ _ _ _

/-- Two regular functions on `S` agree if they agree on a family of basic charts covering `S`. -/
theorem eq_of_forall_toCoordinateRing_eq (hS : IsLocallyClosed S) {ι : Type*} {s : ι → A}
    (hsub : ∀ i, (⟨vanishingIdeal S, s i⟩ : BasicCondition A).carrier ⊆ S)
    (hcov : S ⊆ ⋃ i, (⟨vanishingIdeal S, s i⟩ : BasicCondition A).carrier)
    {f g : RegularFunctions hS}
    (h : ∀ i, toCoordinateRing hS ⟨vanishingIdeal S, s i⟩ le_rfl (hsub i) f =
      toCoordinateRing hS ⟨vanishingIdeal S, s i⟩ le_rfl (hsub i) g) :
    f = g := by
  refine (Spec.structureSheaf (A ⧸ vanishingIdeal S)).eq_of_locally_eq'
    (fun i ↦ basicOpen (Ideal.Quotient.mk (vanishingIdeal S) (s i)))
    (locallyClosedOpen hS)
    (fun i ↦ homOfLE (basicOpen_le_locallyClosedOpen hS (hsub i)))
    (fun x hx ↦ ?_) f g fun i ↦ (basicOpenAlgEquiv S (s i)).injective ?_
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hx)
    exact Opens.mem_iSup.2 ⟨i, (BasicCondition.mem_carrier.1 hi).2⟩
  · have hi := congrArg (fun k ↦ k f) (basicOpenAlgEquiv_comp_map hS (hsub i))
    have hj := congrArg (fun k ↦ k g) (basicOpenAlgEquiv_comp_map hS (hsub i))
    exact hi.trans ((h i).trans hj.symm)

/-- Two regular functions on `S` agree if they agree in the residue field of every point of `S`. -/
theorem eq_of_forall_toResidueField_eq (hS : IsLocallyClosed S) {f g : RegularFunctions hS}
    (h : ∀ p, (hp : p ∈ S) → toResidueField hS p hp f = toResidueField hS p hp g) :
    f = g := by
  let ι := {s : A // (⟨vanishingIdeal S, s⟩ : BasicCondition A).carrier ⊆ S}
  refine eq_of_forall_toCoordinateRing_eq hS (s := fun i : ι ↦ i.val) (fun i ↦ i.property) ?_
    fun i ↦ ?_
  · intro p hp
    obtain ⟨U, hU, hsub⟩ := isLocallyClosedAt_iff_exists_inter_closure_subset.1
      (isLocallyClosed_iff_isLocallyClosedAt.1 hS p hp)
    obtain ⟨_, ⟨s, rfl⟩, hps, hs⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.1 hU
    have he := (⟨vanishingIdeal S, s⟩ : BasicCondition A).carrier_eq_closure_inter_basicOpen
      (S := S) rfl
    have hc : (⟨vanishingIdeal S, s⟩ : BasicCondition A).carrier ⊆ S := by
      rw [he, Set.inter_comm]
      exact (Set.inter_subset_inter_left _ hs).trans hsub
    exact Set.mem_iUnion.2 ⟨⟨s, hc⟩, he.symm ▸ ⟨subset_closure hp, hps⟩⟩
  · rw [← sub_eq_zero, ← map_sub]
    refine (⟨vanishingIdeal S, i.val⟩ : BasicCondition A).eq_zero_of_forall_toResidueField_eq_zero
      rfl fun p hpS hpc ↦ ?_
    have hcomp := congrArg (fun k ↦ k (f - g))
      (toResidueField_comp_toCoordinateRing hS ⟨vanishingIdeal S, i.val⟩ le_rfl i.property p hpc)
    simpa only [RingHom.comp_apply, map_sub, h p hpS, sub_self] using hcomp

private theorem basicOpenAlgEquiv_map_eq_lift {R : Type u} [CommRing R] {x y : R}
    (hle : basicOpen y ≤ basicOpen x) (g : Localization.Away x →+* Localization.Away y)
    (hg : ∀ r, g (algebraMap R _ r) = algebraMap R _ r) (z : Localization.Away x) :
    IsLocalization.algEquiv (Submonoid.powers y)
        ((Spec.structureSheaf R).obj.obj (op (basicOpen y))) (Localization.Away y)
      (((Spec.structureSheaf R).obj.map (homOfLE hle).op).hom
        ((IsLocalization.algEquiv (Submonoid.powers x)
          ((Spec.structureSheaf R).obj.obj (op (basicOpen x))) (Localization.Away x)).symm z)) =
      g z := by
  let ex := IsLocalization.algEquiv (Submonoid.powers x)
    ((Spec.structureSheaf R).obj.obj (op (basicOpen x))) (Localization.Away x)
  let ey := IsLocalization.algEquiv (Submonoid.powers y)
    ((Spec.structureSheaf R).obj.obj (op (basicOpen y))) (Localization.Away y)
  have heq : ey.toRingHom.comp
      (((Spec.structureSheaf R).obj.map (homOfLE hle).op).hom.comp ex.symm.toRingHom) = g := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    apply RingHom.ext
    intro r
    dsimp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hg]
    exact (congrArg (fun w ↦ ey (((Spec.structureSheaf R).obj.map (homOfLE hle).op).hom w))
      (ex.symm.commutes r)).trans (ey.commutes r)
  exact congrArg (fun k ↦ k z) heq

private theorem isCompatible_basicOpenAlgEquiv_symm {ι : Type*} {s : ι → A}
    (x : ∀ i, (⟨vanishingIdeal S, s i⟩ : BasicCondition A).coordinateRing)
    (hcompat : ∀ i j,
      IsLocalization.Away.awayToAwayRight
          (P := Localization.Away (Ideal.Quotient.mk (vanishingIdeal S) (s i) *
            Ideal.Quotient.mk (vanishingIdeal S) (s j)))
          (Ideal.Quotient.mk (vanishingIdeal S) (s i))
          (Ideal.Quotient.mk (vanishingIdeal S) (s j)) (x i) =
        IsLocalization.Away.awayToAwayLeft
          (P := Localization.Away (Ideal.Quotient.mk (vanishingIdeal S) (s i) *
            Ideal.Quotient.mk (vanishingIdeal S) (s j)))
          (Ideal.Quotient.mk (vanishingIdeal S) (s j))
          (Ideal.Quotient.mk (vanishingIdeal S) (s i)) (x j)) :
    TopCat.Presheaf.IsCompatible (Spec.structureSheaf (A ⧸ vanishingIdeal S)).obj
      (fun i ↦ basicOpen (Ideal.Quotient.mk (vanishingIdeal S) (s i)))
      (fun i ↦ (basicOpenAlgEquiv S (s i)).symm (x i)) := by
  intro i j
  let a := vanishingIdeal S
  let si := Ideal.Quotient.mk a (s i)
  let sj := Ideal.Quotient.mk a (s j)
  have hle_l : basicOpen (si * sj) ≤ basicOpen si := by rw [basicOpen_mul]; exact inf_le_left
  have hle_r : basicOpen (si * sj) ≤ basicOpen sj := by rw [basicOpen_mul]; exact inf_le_right
  have hinf : basicOpen si ⊓ basicOpen sj = basicOpen (si * sj) := (basicOpen_mul _ _).symm
  have hfl : (eqToHom hinf.symm ≫
      homOfLE (inf_le_left : basicOpen si ⊓ basicOpen sj ≤ basicOpen si)) =
      homOfLE hle_l := Subsingleton.elim _ _
  have hfr : (eqToHom hinf.symm ≫
      homOfLE (inf_le_right : basicOpen si ⊓ basicOpen sj ≤ basicOpen sj)) =
      homOfLE hle_r := Subsingleton.elim _ _
  apply (asIso ((Spec.structureSheaf (A ⧸ a)).obj.map (eqToHom hinf.symm).op)
    ).commRingCatIsoToRingEquiv.injective
  let eij := IsLocalization.algEquiv (Submonoid.powers (si * sj))
    ((Spec.structureSheaf (A ⧸ a)).obj.obj (op (basicOpen (si * sj))))
    (Localization.Away (si * sj))
  apply eij.injective
  have hmap_l :
      ((Spec.structureSheaf (A ⧸ a)).obj.map (eqToHom hinf.symm).op).hom
        (((Spec.structureSheaf (A ⧸ a)).obj.map
          (homOfLE (inf_le_left : basicOpen si ⊓ basicOpen sj ≤ basicOpen si)).op).hom
          ((basicOpenAlgEquiv S (s i)).symm (x i))) =
      ((Spec.structureSheaf (A ⧸ a)).obj.map (homOfLE hle_l).op).hom
        ((basicOpenAlgEquiv S (s i)).symm (x i)) := by
    rw [← hfl, op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply]
  have hmap_r :
      ((Spec.structureSheaf (A ⧸ a)).obj.map (eqToHom hinf.symm).op).hom
        (((Spec.structureSheaf (A ⧸ a)).obj.map
          (homOfLE (inf_le_right : basicOpen si ⊓ basicOpen sj ≤ basicOpen sj)).op).hom
          ((basicOpenAlgEquiv S (s j)).symm (x j))) =
      ((Spec.structureSheaf (A ⧸ a)).obj.map (homOfLE hle_r).op).hom
        ((basicOpenAlgEquiv S (s j)).symm (x j)) := by
    rw [← hfr, op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply]
  exact (congrArg eij hmap_l).trans <|
    (basicOpenAlgEquiv_map_eq_lift hle_l
      (IsLocalization.Away.awayToAwayRight si sj)
      (IsLocalization.Away.awayToAwayRight_eq si sj) (x i)).trans <|
    (hcompat i j).trans <|
    (basicOpenAlgEquiv_map_eq_lift hle_r
      (IsLocalization.Away.awayToAwayLeft sj si)
      (IsLocalization.Away.awayToAwayLeft_eq sj si) (x j)).symm.trans
      (congrArg eij hmap_r).symm

/-- Compatible elements on the coordinate rings of a basic-chart cover of `S` glue to a unique
regular function on `S`. -/
theorem existsUnique_toCoordinateRing_eq (hS : IsLocallyClosed S) {ι : Type*} {s : ι → A}
    (hsub : ∀ i, (⟨vanishingIdeal S, s i⟩ : BasicCondition A).carrier ⊆ S)
    (hcov : S ⊆ ⋃ i, (⟨vanishingIdeal S, s i⟩ : BasicCondition A).carrier)
    (x : ∀ i, (⟨vanishingIdeal S, s i⟩ : BasicCondition A).coordinateRing)
    (hcompat : ∀ i j,
      IsLocalization.Away.awayToAwayRight
          (P := Localization.Away (Ideal.Quotient.mk (vanishingIdeal S) (s i) *
            Ideal.Quotient.mk (vanishingIdeal S) (s j)))
          (Ideal.Quotient.mk (vanishingIdeal S) (s i))
          (Ideal.Quotient.mk (vanishingIdeal S) (s j)) (x i) =
        IsLocalization.Away.awayToAwayLeft
          (P := Localization.Away (Ideal.Quotient.mk (vanishingIdeal S) (s i) *
            Ideal.Quotient.mk (vanishingIdeal S) (s j)))
          (Ideal.Quotient.mk (vanishingIdeal S) (s j))
          (Ideal.Quotient.mk (vanishingIdeal S) (s i)) (x j)) :
    ∃! f : RegularFunctions hS,
      ∀ i, toCoordinateRing hS ⟨vanishingIdeal S, s i⟩ le_rfl (hsub i) f = x i := by
  let a := vanishingIdeal S
  have hcover : locallyClosedOpen hS ≤ ⨆ i, basicOpen (Ideal.Quotient.mk a (s i)) :=
    fun p hp ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hp)
      exact Opens.mem_iSup.2 ⟨i, (BasicCondition.mem_carrier.1 hi).2⟩
  obtain ⟨f, hf, huniq⟩ := (Spec.structureSheaf (A ⧸ a)).existsUnique_gluing'
    (fun i ↦ basicOpen (Ideal.Quotient.mk a (s i)))
    (locallyClosedOpen hS) (fun i ↦ homOfLE (basicOpen_le_locallyClosedOpen hS (hsub i)))
    hcover (fun i ↦ (basicOpenAlgEquiv S (s i)).symm (x i))
    (isCompatible_basicOpenAlgEquiv_symm x hcompat)
  refine ⟨f, fun i ↦ ?_, fun g hg ↦ huniq g fun i ↦ ?_⟩
  · have hres := congrArg (basicOpenAlgEquiv S (s i)) (hf i)
    have heq := congrArg (fun k ↦ k f) (basicOpenAlgEquiv_comp_map hS (hsub i))
    exact heq.symm.trans (hres.trans (AlgEquiv.apply_symm_apply _ _))
  · apply (basicOpenAlgEquiv S (s i)).injective
    have heq := congrArg (fun k ↦ k g) (basicOpenAlgEquiv_comp_map hS (hsub i))
    exact heq.trans ((hg i).trans (AlgEquiv.apply_symm_apply _ _).symm)

/-- The ring of regular functions on `S` is zero exactly when `S` is empty. -/
theorem subsingleton_iff (hS : IsLocallyClosed S) :
    Subsingleton (RegularFunctions hS) ↔ S = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_, fun h ↦ ?_⟩
  · exact not_nontrivial _ (toResidueField hS p hp).domain_nontrivial
  · refine ⟨fun f g ↦ Subtype.ext <| funext fun x ↦ ?_⟩
    exact absurd (h ▸ x.property : comap (Ideal.Quotient.mk (vanishingIdeal S)) x.val ∈ (∅ : Set _))
      (Set.notMem_empty _)

/-- The ring of regular functions on `S` is nontrivial exactly when `S` is nonempty. -/
theorem nontrivial_iff (hS : IsLocallyClosed S) :
    Nontrivial (RegularFunctions hS) ↔ S.Nonempty := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff, ← Set.ne_empty_iff_nonempty]

/-- The ring of regular functions on a locally closed subset with its reduced structure is
reduced. -/
instance isReduced (hS : IsLocallyClosed S) : IsReduced (RegularFunctions hS) :=
  ⟨fun f ⟨n, hn⟩ ↦ eq_of_forall_toResidueField_eq hS fun p hp ↦ by
    have hpow : (toResidueField hS p hp f) ^ n = 0 := by rw [← map_pow, hn, map_zero]
    rw [map_zero]
    exact eq_zero_of_pow_eq_zero hpow⟩

end RegularFunctions

end TauCeti.AlgebraicGeometry.StructureSheaf
