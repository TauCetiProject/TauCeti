/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.RepresentationTheory.RelativeNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Poincaré maps from periods

An integral against a source coefficient on a measured period space gives a conjugate-linear
functional on the test forms. Riesz representation on the finite-dimensional space of forms
constructs the Poincaré map; `InnerProductSpace.Core.poincareMap` is the same map for an inner
product that is not an instance, such as the Petersson product on forms normed by the supremum.

To pair the image of the Poincaré map against a form at a different level, sum the translates of
that test form over the relative cosets. This does not require the intersection of the levels to be
normal.

This is the Riesz construction and finite-level unfolding of `New.Data.poincareAt` and
`New.Data.integral_mul_poincareAt` in `grh/src/New/UpperBound/Objects/PoincareMap.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
See also Godement, *Série de Poincaré et Spitzenformen* (1957/58), exposé 10, §4,
for Poincaré series and their pairing with automorphic forms.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
variable {S : Type*} [AddCommMonoid S] [Module ℂ S]

section Construction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

local instance instCompleteSpacePoincareMap : CompleteSpace V :=
  FiniteDimensional.completeSpace ℂ V

/-- The linear functional obtained by conjugating the defining period in the test variable. -/
private noncomputable def poincarePeriodDual (e : V →ₗ[ℂ] (Y → ℂ)) (w : Y → ℂ)
    (h : ∀ v, Integrable (fun y ↦ w y * conj (e v y)) μ) : StrongDual ℂ V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ conj (∫ y, w y * conj (e v y) ∂μ)
      map_add' := fun u v ↦ by
        simp only [map_add, Pi.add_apply, mul_add, integral_add (h u) (h v)]
      map_smul' := fun c v ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
          mul_left_comm (w _) (conj c), integral_const_mul, RingHomCompTriple.comp_apply] }

private theorem poincarePeriodDual_apply (e : V →ₗ[ℂ] (Y → ℂ)) (w : Y → ℂ)
    (h : ∀ v, Integrable (fun y ↦ w y * conj (e v y)) μ) (v : V) :
    poincarePeriodDual e w h v = conj (∫ y, w y * conj (e v y) ∂μ) := (rfl)

/-- The Poincaré map of an integrable period pairing. Here `W s` is the source coefficient
on the period space, and `e v` is the restriction of the test form to that space (typically
restriction along the period orbit followed by a fixed right translate). -/
noncomputable def poincareMapOfPeriod (e : V →ₗ[ℂ] (Y → ℂ)) (W : S →ₗ[ℂ] (Y → ℂ))
    (h : ∀ s v, Integrable (fun y ↦ W s y * conj (e v y)) μ) : S →ₗ[ℂ] V :=
  { toFun := fun s ↦ (InnerProductSpace.toDual ℂ V).symm (poincarePeriodDual e (W s) (h s))
    map_add' := fun s t ↦ by
      apply (InnerProductSpace.toDual ℂ V).injective
      ext v
      simp only [map_add, LinearIsometryEquiv.apply_symm_apply, add_apply,
        poincarePeriodDual_apply, Pi.add_apply, add_mul, integral_add (h s v) (h t v)]
    map_smul' := fun c s ↦ by
      apply (InnerProductSpace.toDual ℂ V).injective
      ext v
      simp only [map_smulₛₗ, LinearIsometryEquiv.apply_symm_apply, smul_apply,
        poincarePeriodDual_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
        map_mul, RingHom.id_apply] }

/-- Pairing the Poincaré image against a test form recovers the period, with conjugation in
the test form and not in the source coefficient. -/
@[simp] theorem inner_poincareMapOfPeriod (e : V →ₗ[ℂ] (Y → ℂ)) (W : S →ₗ[ℂ] (Y → ℂ))
    (h : ∀ s v, Integrable (fun y ↦ W s y * conj (e v y)) μ) (s : S) (v : V) :
    ⟪v, poincareMapOfPeriod e W h s⟫_ℂ = ∫ y, W s y * conj (e v y) ∂μ := by
  rw [← inner_conj_symm]
  simp only [poincareMapOfPeriod, LinearMap.coe_mk, AddHom.coe_mk,
    InnerProductSpace.toDual_symm_apply, poincarePeriodDual_apply, starRingEnd_self_apply]

/-- The period identities determine the Poincaré map uniquely. -/
theorem eq_poincareMapOfPeriod_iff (e : V →ₗ[ℂ] (Y → ℂ)) (W : S →ₗ[ℂ] (Y → ℂ))
    (h : ∀ s v, Integrable (fun y ↦ W s y * conj (e v y)) μ) (P : S →ₗ[ℂ] V) :
    P = poincareMapOfPeriod e W h ↔ ∀ s v, ⟪v, P s⟫_ℂ = ∫ y, W s y * conj (e v y) ∂μ := by
  constructor
  · rintro rfl s v
    simp
  · intro hP
    exact LinearMap.ext fun s ↦ ext_inner_left ℂ fun v ↦ by simpa using hP s v

/-- Scaling all source coefficients scales the Poincaré map by the same scalar. -/
theorem poincareMapOfPeriod_smul (e : V →ₗ[ℂ] (Y → ℂ)) (W : S →ₗ[ℂ] (Y → ℂ))
    (h : ∀ s v, Integrable (fun y ↦ W s y * conj (e v y)) μ) (c : ℂ) :
    poincareMapOfPeriod (μ := μ) e (c • W)
        (fun s v ↦ by simpa only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
          using (h s v).const_mul c) =
      c • poincareMapOfPeriod e W h := by
  symm
  refine (eq_poincareMapOfPeriod_iff ..).mpr fun s v ↦ ?_
  simp only [LinearMap.smul_apply, inner_smul_right, inner_poincareMapOfPeriod, Pi.smul_apply,
    smul_eq_mul, mul_assoc, integral_const_mul]

end Construction

end TauCeti

namespace InnerProductSpace.Core

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
variable {S : Type*} [AddCommMonoid S] [Module ℂ S]
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

/-- The Poincaré map of an integrable period pairing for a chosen inner product `H` on the
finite-dimensional space `F` of test forms. This is `TauCeti.poincareMapOfPeriod` for a space whose
inner product is not an instance, for instance because `F` already carries another norm. -/
noncomputable def poincareMap (H : InnerProductSpace.Core ℂ F) (e : F →ₗ[ℂ] (Y → ℂ))
    (W : S →ₗ[ℂ] (Y → ℂ)) (h : ∀ s v, Integrable (fun y ↦ W s y * conj (e v y)) μ) :
    S →ₗ[ℂ] F :=
  letI := H.toNormedAddCommGroup
  letI : InnerProductSpace ℂ F := .ofCore H.toCore
  TauCeti.poincareMapOfPeriod e W h

/-- Pairing the Poincaré image against a test form in the chosen inner product recovers the
period. -/
@[simp] theorem inner_poincareMap (H : InnerProductSpace.Core ℂ F) (e : F →ₗ[ℂ] (Y → ℂ))
    (W : S →ₗ[ℂ] (Y → ℂ)) (h : ∀ s v, Integrable (fun y ↦ W s y * conj (e v y)) μ) (s : S)
    (v : F) : H.inner v (H.poincareMap e W h s) = ∫ y, W s y * conj (e v y) ∂μ :=
  letI := H.toNormedAddCommGroup
  letI : InnerProductSpace ℂ F := .ofCore H.toCore
  TauCeti.inner_poincareMapOfPeriod e W h s v

/-- The period identities in the chosen inner product determine the Poincaré map uniquely. -/
theorem eq_poincareMap_iff (H : InnerProductSpace.Core ℂ F) (e : F →ₗ[ℂ] (Y → ℂ))
    (W : S →ₗ[ℂ] (Y → ℂ)) (h : ∀ s v, Integrable (fun y ↦ W s y * conj (e v y)) μ)
    (P : S →ₗ[ℂ] F) :
    P = H.poincareMap e W h ↔ ∀ s v, H.inner v (P s) = ∫ y, W s y * conj (e v y) ∂μ :=
  letI := H.toNormedAddCommGroup
  letI : InnerProductSpace ℂ F := .ofCore H.toCore
  TauCeti.eq_poincareMapOfPeriod_iff e W h P

end InnerProductSpace.Core

namespace Representation

open TauCeti

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
variable {S : Type*} [AddCommMonoid S] [Module ℂ S]

/-- Pair the Poincaré image at level `K` with a test form fixed by a finite-index subgroup
`H ≤ K`. Multiplying by the index gives the sum of the periods of the translates of the test
form, over any representatives of `K / H`. In the automorphic application `K` is the
principal level, `H` is its intersection with the test form's level, and the representation
acts by right translation with respect to the Petersson product. -/
theorem index_mul_inner_poincareMapOfPeriod_eq_sum {K V : Type*} [Group K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : Representation ℂ K V)
    [FiniteDimensional ℂ ρ.invariants]
    (hρ : ∀ k x y, ⟪ρ k x, ρ k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (e : V →ₗ[ℂ] (Y → ℂ)) (W : S →ₗ[ℂ] (Y → ℂ))
    (h : ∀ s (z : ρ.invariants), Integrable
      (fun y ↦ W s y * conj ((e.comp ρ.invariants.subtype) z y)) μ)
    (H : Subgroup K) [Fintype (K ⧸ H)] (r : K ⧸ H → K)
    (hr : ∀ q, (r q : K ⧸ H) = q) (s : S) (v : Representation.invariants (ρ.comp H.subtype))
    (hv : ∀ q, Integrable (fun y ↦ W s y * conj (e (ρ (r q) v) y)) μ) :
    (H.index : ℂ) * ⟪(v : V), (poincareMapOfPeriod (e.comp ρ.invariants.subtype) W h s : V)⟫_ℂ =
      ∑ q, ∫ y, W s y * conj (e (ρ (r q) v) y) ∂μ := by
  let P := poincareMapOfPeriod (e.comp ρ.invariants.subtype) W h s
  let z := ρ.relNormInvariants H v
  have hz : (z : V) = ∑ q, ρ (r q) v := by
    rw [Representation.coe_relNormInvariants, Representation.relNorm_apply]
    exact Finset.sum_congr rfl fun q _ ↦ ρ.apply_eq_apply_of_quotientGroup_mk_eq
      ((Representation.mem_invariants _ _).mp v.property) (q.out_eq.trans (hr q).symm)
  -- Take the period of the relative norm and expand the same pairing in both spaces.
  have hperiod : ⟪z, P⟫_ℂ = ∫ y, W s y * conj (e (z : V) y) ∂μ := by
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using
      inner_poincareMapOfPeriod (e.comp ρ.invariants.subtype) W h s z
  rw [ρ.invariants.coe_inner, hz, sum_inner] at hperiod
  have hterm (q : K ⧸ H) : ⟪ρ (r q) v, (P : V)⟫_ℂ = ⟪(v : V), (P : V)⟫_ℂ := by
    simpa only [(Representation.mem_invariants _ _).mp P.property (r q)] using
      hρ (r q) v (P : V)
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at hperiod
  rw [hperiod]
  simp only [map_sum, Finset.sum_apply, Finset.mul_sum]
  exact integral_finsetSum _ (fun q _ ↦ hv q)

end Representation
