/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.Dynamics.PeriodicPts.Preperiodic
public import TauCeti.Dynamics.RationalMap.Action
public import TauCeti.LinearAlgebra.Projectivization.BaseChange

/-!
# Base change of rational maps of the projective line

Applying a field embedding to the coefficients of a homogeneous lift induces an injective
monoid homomorphism on rational maps. The degree is preserved, and evaluation commutes with
the coordinate map on projective points. Thus the original dynamics agree with the extended
dynamics on points coming from the smaller field. In particular such a point is preperiodic for the
extended map exactly when it is preperiodic for the original one.

Over an algebraic extension, each rational map descends to some finite intermediate extension.
Over an algebraic extension of `ℚ` this gives a number field of definition, as used in the
proof of Theorem 3.22 of Silverman's *The Arithmetic of Dynamical Systems* (2007), §3.4.
-/

public section

open MvPolynomial
open scoped LinearAlgebra.Projectivization Polynomial

namespace TauCeti.RationalMap

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- Extend a rational map along a field embedding by extending the coefficients of its
homogeneous lift. This operation preserves identity and composition. -/
noncomputable def map (σ : K →+* L) : RationalMap K →* RationalMap L where
  toFun := lift (fun _ F ↦ mk (F.map σ)) fun _ c F ↦ by
    rw [HomogeneousLift.map_smul, mk_smul]
  map_one' := by
    rw [← mk_id, lift_mk, HomogeneousLift.map_homogeneousLiftId, mk_id]
  map_mul' f g := by
    induction f with
    | mk d F =>
      induction g with
      | mk e G =>
        rw [← mk_comp, lift_mk, HomogeneousLift.map_comp, mk_comp, lift_mk, lift_mk]

/-- The extended map is represented by the coefficientwise extension of any lift. -/
@[simp]
theorem map_mk (σ : K →+* L) {d : ℕ} (F : HomogeneousLift K d) :
    map σ (mk F) = mk (F.map σ) :=
  lift_mk _ _ F

/-- Extending along the identity field homomorphism preserves the map. -/
@[simp]
theorem map_id (f : RationalMap K) : map (RingHom.id K) f = f := by
  induction f with
  | mk d F => rw [map_mk, HomogeneousLift.map_id]

/-- Successive base changes agree with base change along the composite embedding. -/
@[simp]
theorem map_map (σ : K →+* L) (τ : L →+* M) (f : RationalMap K) :
    map τ (map σ f) = map (τ.comp σ) f := by
  induction f with
  | mk d F => simp

/-- Base change preserves the degree, including for constant maps. -/
@[simp]
theorem degree_map (σ : K →+* L) (f : RationalMap K) : (map σ f).degree = f.degree := by
  induction f with
  | mk d F => simp

/-- A polynomial map extends by applying the field embedding to the polynomial. -/
@[simp]
theorem map_ofPolynomial (σ : K →+* L) (p : K[X]) :
    map σ (ofPolynomial p) = ofPolynomial (p.map σ) := by
  rw [← mk_ofPolynomial, map_mk, ← mk_ofPolynomial]
  apply mk_eq_mk_of_forms_eq
  funext i
  fin_cases i <;>
    simp [HomogeneousLift.forms_ofPolynomial, Polynomial.toTupleMvPolynomial_zero_eq,
      Polynomial.toTupleMvPolynomial_one_eq, Polynomial.natDegree_map_eq_of_injective σ.injective,
      Polynomial.homogenize_map]

/-- Distinct rational maps stay distinct after any extension of the field. -/
theorem map_injective (σ : K →+* L) : Function.Injective (map σ) := by
  intro f g h
  induction f with | mk d F => induction g with | mk e G =>
  have hd := congrArg degree h
  simp only [degree_map, degree_mk] at hd
  subst e
  have hmap : mk (F.map σ) = mk (G.map σ) := by simpa only [map_mk] using h
  obtain ⟨c, hc⟩ := mk_eq_mk_iff.mp hmap
  -- Compare the two lifts as projective points in the space of coefficient tuples.
  let coeffs (H : HomogeneousLift K d) (j : Fin 2 × (Fin 2 →₀ ℕ)) :=
    (H.forms j.1).coeff j.2
  have coeffs_ne_zero (H : HomogeneousLift K d) : coeffs H ≠ 0 := by
    intro hz
    apply H.forms_ne_zero
    funext i
    exact MvPolynomial.ext _ _ fun m ↦ by simpa [coeffs] using congrFun hz (i, m)
  have hproj :
      σ.mapProjective (Projectivization.mk K (coeffs G) (coeffs_ne_zero G)) =
        σ.mapProjective (Projectivization.mk K (coeffs F) (coeffs_ne_zero F)) := by
    rw [RingHom.mapProjective_mk, RingHom.mapProjective_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨c, funext fun j ↦ ?_⟩
    simpa [coeffs, Units.smul_def, smul_eq_C_mul, coeff_C_mul, coeff_map] using
      congrArg (fun H : HomogeneousLift L d ↦ (H.forms j.1).coeff j.2) hc
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp
    (σ.mapProjective_injective hproj)
  apply mk_eq_mk_iff.mpr
  refine ⟨a, HomogeneousLift.forms_injective (funext fun i ↦ MvPolynomial.ext _ _ fun m ↦ ?_)⟩
  simpa [coeffs, Units.smul_def, smul_eq_C_mul, coeff_C_mul] using congrFun ha (i, m)

/-- Extending a point and evaluating the extended map gives the extension of its image. -/
@[simp]
theorem toEnd_map_mapProjective (σ : K →+* L) (f : RationalMap K) (P : ℙ K (Fin 2 → K)) :
    toEnd (map σ f) (σ.mapProjective P) = σ.mapProjective (toEnd f P) := by
  induction f with
  | mk d F =>
    induction P using Projectivization.ind with
    | h x hx => simp

/-- Extension of projective points is a semiconjugacy for extension of rational maps. -/
theorem semiconj_mapProjective (σ : K →+* L) (f : RationalMap K) :
    Function.Semiconj σ.mapProjective (toEnd f) (toEnd (map σ f)) :=
  fun P ↦ (toEnd_map_mapProjective σ f P).symm

/-- Extending the field of coefficients neither creates nor destroys preperiodicity: `σ P` is
preperiodic for the base change of `f` along `σ` if and only if `P` is preperiodic for `f`. -/
@[simp]
theorem isPreperiodicPt_map_mapProjective_iff (σ : K →+* L) {f : RationalMap K}
    {P : ℙ K (Fin 2 → K)} :
    Function.IsPreperiodicPt (toEnd (map σ f)) (σ.mapProjective P) ↔
      Function.IsPreperiodicPt (toEnd f) P :=
  (semiconj_mapProjective σ f).isPreperiodicPt_iff σ.mapProjective_injective

/-- A rational map over an algebraic extension is the base change of a rational map over some
finite intermediate extension. -/
theorem exists_finiteDimensional_map_eq [Algebra K L] [Algebra.IsAlgebraic K L]
    (f : RationalMap L) :
    ∃ (E : IntermediateField K L) (_ : FiniteDimensional K E) (g : RationalMap E),
      map E.subtype g = f := by
  classical
  induction f with | mk d F =>
  let s := Finset.univ.biUnion fun i ↦ (F.forms i).coeffs
  let E := IntermediateField.adjoin K (s : Set L)
  let incl : E →+* L := E.subtype
  have hE : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have hforms (i : Fin 2) : F.forms i ∈ Set.range (MvPolynomial.map incl) :=
    mem_range_map_iff_coeffs_subset.mpr fun a ha ↦ by
      have has : a ∈ s := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩
      exact ⟨⟨a, IntermediateField.subset_adjoin K _ has⟩, rfl⟩
  choose forms hforms using hforms
  let G : HomogeneousLift E d :=
    { forms := forms
      isHomogeneous_forms := fun i ↦ .of_map incl.injective (by
        rw [hforms i]
        exact F.isHomogeneous_forms i)
      forms_ne_zero := fun hz ↦ F.forms_ne_zero (by
        funext i
        rw [← hforms i, congrFun hz i]
        simp)
      binaryResultant_forms_ne_zero := fun hz ↦ F.binaryResultant_forms_ne_zero (by
        rw [← hforms 0, ← hforms 1, binaryResultant_map incl, hz, _root_.map_zero]) }
  refine ⟨E, hE, mk G, ?_⟩
  rw [map_mk]
  apply mk_eq_mk_of_forms_eq
  exact funext fun i ↦ (HomogeneousLift.forms_map _ G i).trans (hforms i)

end TauCeti.RationalMap
