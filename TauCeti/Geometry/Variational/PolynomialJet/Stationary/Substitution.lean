/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Stationary.Basic
public import TauCeti.Geometry.Variational.PolynomialJet.Substitution
import Mathlib.RingTheory.Ideal.Maps

/-!
# Stationarity under differential substitutions

The Euler chain rule for polynomial jets pulls a solution back along a differential
substitution. For the converse it suffices to recover the original field at the
section in question and recover the density as a jet expression. Two mutually inverse
differential substitutions satisfy both conditions at every field.
-/

public section

namespace TauCeti.PolynomialJet

open MvPolynomial

variable {R ι α β B : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [CommSemiring B] [Algebra R B]
  {δ : ι → Derivation R B B} {hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j)}
  {x : ι → B} {f : α → B} {L : PolynomialJet R ι β}
  {ψ : β → PolynomialJet R ι α}

/-- A one-sided inverse on jet coordinates induces a left inverse on actual fields.
In particular a noninjective map on fields cannot admit a differential left inverse. -/
theorem leftInverse_fieldEval_of_substitution
    (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    {χ : α → PolynomialJet R ι β} (hχψ : ∀ a, substitution ψ (χ a) = X (Sum.inr (a, 0))) :
    Function.LeftInverse (fun g a ↦ fieldEval δ hδ x g (χ a))
      (fun f b ↦ fieldEval δ hδ x f (ψ b)) := by
  intro f
  funext a
  dsimp only
  rw [← fieldEval_substitution _ _ _ _ hx, hχψ]
  simp

/-- A solution at the transformed field solves the pulled-back Euler equations.
There may be infinitely many field labels. -/
protected theorem IsStationary.substitution
    (h : IsStationary δ hδ x (fun b ↦ fieldEval δ hδ x f (ψ b)) L)
    (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0) :
    IsStationary δ hδ x f (substitution ψ L) := by
  rw [isStationary_iff] at h ⊢
  intro a
  rw [euler_substitution]
  refine finsum_induction (fun q ↦ fieldEval δ hδ x f q = 0) (map_zero _)
    (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero]) ?_
  intro b
  let I := RingHom.ker (fieldEval δ hδ x f).toRingHom
  have hmem (q) : q ∈ I ↔ fieldEval δ hδ x f q = 0 := by simp [I]
  have hI (i : ι) : Set.MapsTo (totalDeriv i) (I : Set (PolynomialJet R ι α)) I := by
    intro q hq
    apply (hmem _).2
    rw [← apply_fieldEval _ _ _ _ i (fun j ↦ by by_cases e : i = j <;> simp [hx, e]),
      (hmem q).1 hq, map_zero]
  apply (hmem _).1
  apply (mapsTo_linearizationTranspose_iff I a).mpr hI (ψ b)
  apply (hmem _).2
  rw [fieldEval_substitution _ _ _ _ hx, h b]

/-- For a fixed density and field, it suffices for the reverse substitution to recover
that density identically and that field along its own image. -/
theorem IsStationary.of_substitution (h : IsStationary δ hδ x f (substitution ψ L))
    (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (χ : α → PolynomialJet R ι β)
    (hf : ∀ a, fieldEval δ hδ x f (substitution ψ (χ a)) = f a)
    (hL : substitution χ (substitution ψ L) = L) :
    IsStationary δ hδ x (fun b ↦ fieldEval δ hδ x f (ψ b)) L := by
  rw [← hL]
  have hfield : (fun a ↦ fieldEval δ hδ x
      (fun b ↦ fieldEval δ hδ x f (ψ b)) (χ a)) = f := by
    funext a
    rw [← fieldEval_substitution _ _ _ _ hx, hf]
  refine IsStationary.substitution (ψ := χ) ?_ hx
  rw [hfield]
  exact h

/-- Mutually inverse differential substitutions identify the stationary equations at
corresponding fields. The inverse identities are only needed on undifferentiated fields. -/
theorem isStationary_substitution_iff (hx : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (χ : α → PolynomialJet R ι β)
    (hχψ : ∀ a, substitution ψ (χ a) = X (Sum.inr (a, 0)))
    (hψχ : ∀ b, substitution χ (ψ b) = X (Sum.inr (b, 0))) :
    IsStationary δ hδ x f (substitution ψ L) ↔
      IsStationary δ hδ x (fun b ↦ fieldEval δ hδ x f (ψ b)) L := by
  refine ⟨fun h ↦ h.of_substitution hx χ ?_ ?_, fun h ↦ h.substitution hx⟩
  · intro a
    simp [hχψ]
  · rw [substitution_substitution, funext hψχ, substitution_X, AlgHom.id_apply]

end TauCeti.PolynomialJet
