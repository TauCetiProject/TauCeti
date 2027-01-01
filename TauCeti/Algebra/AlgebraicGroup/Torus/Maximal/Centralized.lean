/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Centralizer.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.Dimension
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# Maximal tori among those centralized by a group of points

Let `G` be an affine group of finite type over a field `k`, and let `Γ` be a subgroup of `G(k)`.
This file studies the tori of `G` that are maximal among the tori centralized by `Γ`, in other words
the maximal tori of the centralizer of `Γ` in `G`.

That `Γ` centralizes a torus `S` is a condition on `S` as a group scheme. Over a finite field it can
be stronger than the condition that `Γ` commutes with the rational points of `S`, which is the one
tested by `TauCeti.HopfIdeal.IsMaximalTorusIn` for the centralizer of `Γ` in `G(k)`.

## Main definitions

* `TauCeti.HopfIdeal.IsMaximalTorusCentralizedBy`: maximality among the tori centralized by `Γ`.

## Main results

* `TauCeti.HopfIdeal.isMaximalTorusCentralizedBy_bot_iff`: for trivial `Γ` these are the maximal
  tori of `G`.
* `TauCeti.HopfIdeal.isMaximalTorusCentralizedBy_map_conj_conjugate_iff`: invariance under
  conjugation.
* `TauCeti.HopfIdeal.exists_isMaximalTorusCentralizedBy_le` and
  `TauCeti.HopfIdeal.exists_isMaximalTorusCentralizedBy`: each torus centralized by `Γ` lies in a
  maximal one, and maximal ones exist.

## References

* R. W. Richardson, *Conjugacy classes of n-tuples in Lie algebras and algebraic groups*, Duke Math.
  J. 57 (1988), §16.
-/

public section

open WithConv

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The closed subgroup defined by `I` is a torus, `Γ` centralizes it, and it is maximal with these
two properties. Hopf ideals reverse inclusions, so maximality of the torus is minimality of `I`. -/
def IsMaximalTorusCentralizedBy (Γ : Subgroup (WithConv (H →ₐ[k] k))) (I : HopfIdeal k H) : Prop :=
  Minimal (fun J : HopfIdeal k H ↦
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) ∧
      Γ ≤ J.centralizerPoints) I

variable {Γ : Subgroup (WithConv (H →ₐ[k] k))} {I J : HopfIdeal k H}

/-- The definition of a maximal torus among those centralized by `Γ`, with the conditions
separated. -/
theorem isMaximalTorusCentralizedBy_iff :
    IsMaximalTorusCentralizedBy Γ I ↔
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) ∧
      Γ ≤ I.centralizerPoints ∧
      ∀ J : HopfIdeal k H, torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) →
        Γ ≤ J.centralizerPoints → J ≤ I → I ≤ J :=
  ⟨fun h ↦ ⟨h.prop.1, h.prop.2, fun _ hJ hΓ ↦ h.le_of_le ⟨hJ, hΓ⟩⟩,
    fun h ↦ ⟨⟨h.1, h.2.1⟩, fun J hJ ↦ h.2.2 J hJ.1 hJ.2⟩⟩

namespace IsMaximalTorusCentralizedBy

/-- A maximal torus among those centralized by `Γ` is a torus. -/
theorem torus (h : IsMaximalTorusCentralizedBy Γ I) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) :=
  h.prop.1

/-- A maximal torus among those centralized by `Γ` is centralized by `Γ`. -/
theorem le_centralizerPoints (h : IsMaximalTorusCentralizedBy Γ I) : Γ ≤ I.centralizerPoints :=
  h.prop.2

/-- A torus that is centralized by `Γ` and contains a maximal one is contained in it. -/
theorem le_of_le (h : IsMaximalTorusCentralizedBy Γ I)
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hΓ : Γ ≤ J.centralizerPoints) (hJI : J ≤ I) : I ≤ J :=
  Minimal.le_of_le h ⟨hJ, hΓ⟩ hJI

end IsMaximalTorusCentralizedBy

/-- The maximal tori among those centralized by the trivial subgroup are the maximal tori of `G`. -/
@[simp]
theorem isMaximalTorusCentralizedBy_bot_iff :
    IsMaximalTorusCentralizedBy ⊥ I ↔ IsMaximalTorus k H.obj I := by
  simp only [isMaximalTorusCentralizedBy_iff, isMaximalTorus_iff, bot_le, true_and, forall_const]

/-- **Conjugation by `g` maps the maximal tori among those centralized by `Γ` to the maximal tori
among those centralized by `g Γ g⁻¹`.** -/
@[simp]
theorem isMaximalTorusCentralizedBy_map_conj_conjugate_iff (g : WithConv (H →ₐ[k] k)) :
    IsMaximalTorusCentralizedBy
        (Γ.map (MulAut.conj g : WithConv (H →ₐ[k] k) →* WithConv (H →ₐ[k] k))) (I.conjugate g) ↔
      IsMaximalTorusCentralizedBy Γ I := by
  have htorus (J : HopfIdeal k H) :
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H (J.conjugate g)) ↔
        torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) :=
    (torusCommHopfAlgProperty k).prop_iff_of_iso (J.quotientConjugationIso (J.conjugate g) g rfl)
  have hΓ (J : HopfIdeal k H) :
      Γ.map (MulAut.conj g : WithConv (H →ₐ[k] k) →* WithConv (H →ₐ[k] k)) ≤
        (J.conjugate g).centralizerPoints ↔ Γ ≤ J.centralizerPoints :=
    Subgroup.map_le_iff_le_comap.trans <|
      forall₂_congr fun _ _ ↦ conj_mem_centralizerPoints_conjugate_iff
  have hsurj : Function.Surjective fun J : HopfIdeal k H ↦ J.conjugate g :=
    fun J ↦ ⟨_, conjugate_conjugate_inv J g⟩
  rw [isMaximalTorusCentralizedBy_iff, isMaximalTorusCentralizedBy_iff, hsurj.forall]
  simp only [htorus, hΓ, conjugate_le_conjugate_iff]

/-- **Each torus centralized by `Γ` lies in a maximal one.** Hopf ideals reverse inclusions, so the
torus defined by `J` contains the torus defined by `I`. -/
theorem exists_isMaximalTorusCentralizedBy_le
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hΓ : Γ ≤ I.centralizerPoints) :
    ∃ J : HopfIdeal k H, J ≤ I ∧ IsMaximalTorusCentralizedBy Γ J := by
  obtain ⟨J, ⟨hJ, hJΓ, hJI⟩, hJmin⟩ := exists_minimal_of_smooth_of_connected
    (fun J : HopfIdeal k H ↦
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) ∧
        Γ ≤ J.centralizerPoints ∧ J ≤ I)
    (fun h ↦ h.1.smooth k _) (fun h ↦ (h.1.geometricallyConnected k _).connectedSpace)
    ⟨I, hI, hΓ, le_rfl⟩
  exact ⟨J, hJI, isMaximalTorusCentralizedBy_iff.mpr
    ⟨hJ, hJΓ, fun _ hK hKΓ hKJ ↦ hJmin ⟨hK, hKΓ, hKJ.trans hJI⟩ hKJ⟩⟩

variable (Γ) in
/-- **There is a maximal torus among those centralized by `Γ`.** It may be trivial. -/
theorem exists_isMaximalTorusCentralizedBy :
    ∃ I : HopfIdeal k H, IsMaximalTorusCentralizedBy Γ I :=
  have ⟨J, _, hJ⟩ := exists_isMaximalTorusCentralizedBy_le (Γ := Γ)
    (torusCommHopfAlgProperty_quotient_augmentation H) (by simp)
  ⟨J, hJ⟩

end TauCeti.HopfIdeal
