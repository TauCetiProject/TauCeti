/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.RingTheory.Huber.Padic.Field
public import TauCeti.RingTheory.Huber.Restricted.Noetherian

import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.RingTheory.Huber.OpenIdeal

/-!
# Morphisms to `Spa(ℚ_p, ℤ_p)` and `Spa(ℤ_p, ℤ_p)`

This file sets up the affinoid pre-adic spaces `Spa(ℚ_p, ℤ_p)` and `Spa(ℤ_p, ℤ_p)`, for the pairs of
definition `(ℤ_p, (p))` of `ℚ_p` and of `ℤ_p`, and the morphism `Spa(ℚ_p, ℤ_p) → Spa(ℤ_p, ℤ_p)`
induced by the inclusion `ℤ_p → ℚ_p`. In both cases the plus ring is the power-bounded subring,
which is `ℤ_p` (`TauCeti.Huber.isPowerBounded_iff_norm_le_one`,
`TauCeti.Huber.powerBoundedSubring_eq_top`). The space `Spa(ℚ_p, ℤ_p)` is an adic space, since
`ℚ_p` is a strongly noetherian Tate ring. Up to the canonical isomorphism changing the pair of
definition (`TauCeti.AdicSpace.ofPairIsoOfPresentation`) it is `AdicSpace.ofNormedField ℚ_[p]`;
the pair of definition is fixed here so that the global-sections maps
`TauCeti.ValuationSpectrum.presentationLimitAppTop` of morphisms into it apply.

Morphisms into these spaces from a sheafy pre-adic space `X` are unique. Such a morphism is
determined by its global-sections map out of `ℚ_p`, respectively `ℤ_p`
(`TauCeti.ValuationSpectrum.presentationLimitAppTop_injective`), which is a continuous ring
homomorphism into the Hausdorff ring `𝒪_X(X)`; and `ℚ` is dense in `ℚ_p`, `ℤ` in `ℤ_p`. Hence a
morphism `X → Spa(ℤ_p, ℤ_p)` factors through `Spa(ℚ_p, ℤ_p)` as soon as `X` has some morphism to
`Spa(ℚ_p, ℤ_p)`, and then uniquely; and over `Spa(ℚ_p, ℤ_p)` the prime `p` is a unit in `𝒪_X(X)`.

## Main definitions

* `TauCeti.PreAdicSpace.spaPadic`: the pre-adic space `Spa(ℚ_p, ℤ_p)`.
* `TauCeti.PreAdicSpace.spaPadicInt`: the pre-adic space `Spa(ℤ_p, ℤ_p)`.
* `TauCeti.PreAdicSpace.spaPadicToSpaPadicInt`: the morphism `Spa(ℚ_p, ℤ_p) → Spa(ℤ_p, ℤ_p)`.

## Main results

* `TauCeti.PreAdicSpace.isAdic_spaPadic`: `Spa(ℚ_p, ℤ_p)` is an adic space.
* `TauCeti.PreAdicSpace.presentationLimitHomRingHom_spaPadicToSpaPadicInt`: the global-sections
  map of `Spa(ℚ_p, ℤ_p) → Spa(ℤ_p, ℤ_p)` is the inclusion `ℤ_p → ℚ_p`.
* `TauCeti.PreAdicSpace.subsingleton_hom_spaPadic`,
  `TauCeti.PreAdicSpace.subsingleton_hom_spaPadicInt`: a sheafy pre-adic space has at most one
  morphism to `Spa(ℚ_p, ℤ_p)`, and at most one to `Spa(ℤ_p, ℤ_p)`.
* `TauCeti.PreAdicSpace.existsUnique_comp_spaPadicToSpaPadicInt_eq`: over `Spa(ℚ_p, ℤ_p)`, every
  morphism to `Spa(ℤ_p, ℤ_p)` factors uniquely through `Spa(ℚ_p, ℤ_p)`.
* `TauCeti.PreAdicSpace.isUnit_natCast_of_hom_spaPadic`: over `Spa(ℚ_p, ℤ_p)`, `p` is a unit in
  the ring of global sections.
* `TauCeti.PreAdicSpace.isTopologicallyNilpotent_natCast_of_hom_spaPadicInt`: over
  `Spa(ℤ_p, ℤ_p)`, `p` is topologically nilpotent in the ring of global sections.
* `TauCeti.PreAdicSpace.isEmpty_hom_spaPadic_of_ne`: a pre-adic space with nontrivial global
  sections in which `p` is topologically nilpotent has no morphism to `Spa(ℚ_ℓ, ℤ_ℓ)` for `ℓ ≠ p`.
* `TauCeti.PreAdicSpace.isEmpty_hom_spaPadic_spaPadicInt_of_ne`: for distinct primes `ℓ` and
  `p`, there is no morphism from `Spa(ℚ_ℓ, ℤ_ℓ)` to `Spa(ℤ_p, ℤ_p)`.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), 513–551, §2.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

namespace TauCeti.PreAdicSpace

open Huber ValuationSpectrum

variable (p : ℕ) [Fact p.Prime]

-- The bodies are exposed: the spaces must unfold to presentation-limit pre-adic spaces for the
-- global-sections maps of morphisms into them to typecheck.
@[expose] public section SpaPadicDef

/-- **The pre-adic space `Spa(ℚ_p, ℤ_p)`**, presented by the pair of definition `(ℤ_p, (p))` of
`ℚ_p`, with the power-bounded subring `ℤ_p` as plus ring. It is an adic space
(`isAdic_spaPadic`). -/
noncomputable abbrev spaPadic : PreAdicSpace.{0} :=
  presentationLimitPreAdicSpace (Padic.pairOfDefinition (p := p)) (powerBoundedSubring ℚ_[p])
    (fun _ ha ↦ mem_powerBoundedSubring.mp ha) Padic.pairOfDefinition.le_powerBoundedSubring

/-- **The pre-adic space `Spa(ℤ_p, ℤ_p)`**, presented by the pair of definition `(ℤ_p, (p))` of
`ℤ_p`, with the power-bounded subring, which is all of `ℤ_p`, as plus ring. -/
noncomputable abbrev spaPadicInt : PreAdicSpace.{0} :=
  presentationLimitPreAdicSpace
    (PairOfDefinition.adic (maximalIdeal ℤ_[p]) PadicInt.isAdic_maximalIdeal
      (IsNoetherian.noetherian _))
    (powerBoundedSubring ℤ_[p]) (fun _ ha ↦ mem_powerBoundedSubring.mp ha)
    (PairOfDefinition.le_powerBoundedSubring _)

end SpaPadicDef

/-- The structure presheaf of `Spa(ℚ_p, ℤ_p)` is a sheaf, as `ℚ_p` is a strongly noetherian Tate
ring. -/
theorem isSheaf_presentationLimitPresheaf_padic :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa (powerBoundedSubring ℚ_[p])))
      (presentationLimitPresheaf (Padic.pairOfDefinition (p := p)) (powerBoundedSubring ℚ_[p])) :=
  isSheaf_presentationLimitPresheaf_of_isStronglyNoetherian _
    Padic.pairOfDefinition.le_powerBoundedSubring fun _ ha ↦ mem_powerBoundedSubring.mp ha

/-- **`Spa(ℚ_p, ℤ_p)` is an adic space.** -/
theorem isAdic_spaPadic : isAdic (spaPadic p) :=
  isAdic_presentationLimitPreAdicSpace _ _ _ _ (isSheaf_presentationLimitPresheaf_padic p)

/-- **The morphism `Spa(ℚ_p, ℤ_p) → Spa(ℤ_p, ℤ_p)`** induced by the inclusion `ℤ_p → ℚ_p`, which
is continuous and carries `ℤ_p` into the power-bounded elements of `ℚ_p`. -/
noncomputable def spaPadicToSpaPadicInt : spaPadic p ⟶ spaPadicInt p :=
  presentationLimitPreAdicSpaceComap
    (P := PairOfDefinition.adic (maximalIdeal ℤ_[p]) PadicInt.isAdic_maximalIdeal
      (IsNoetherian.noetherian _))
    (Aplus := powerBoundedSubring ℤ_[p]) (P' := Padic.pairOfDefinition)
    (Bplus := powerBoundedSubring ℚ_[p]) (algebraMap ℤ_[p] ℚ_[p])
    PadicInt.isOpenEmbedding_coe.continuous
    (fun x _ ↦ mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr x.norm_le_one))
    (fun _ ha ↦ mem_powerBoundedSubring.mp ha) (fun _ ha ↦ mem_powerBoundedSubring.mp ha)
    (PairOfDefinition.le_powerBoundedSubring _) Padic.pairOfDefinition.le_powerBoundedSubring
    (isSheaf_presentationLimitPresheaf_padic p)

/-- **The global-sections map of `Spa(ℚ_p, ℤ_p) → Spa(ℤ_p, ℤ_p)`** is the inclusion
`ℤ_p → ℚ_p`. -/
@[simp]
theorem presentationLimitHomRingHom_spaPadicToSpaPadicInt :
    presentationLimitHomRingHom _ _ _ _ _ _ _ _ (spaPadicToSpaPadicInt p) =
      algebraMap ℤ_[p] ℚ_[p] :=
  presentationLimitHomRingHom_presentationLimitPreAdicSpaceComap ..

variable {p} {X : PreAdicSpace.{0}}

/-- **Morphisms to `Spa(ℚ_p, ℤ_p)` are unique**: a sheafy pre-adic space `X` has at most one
morphism to `Spa(ℚ_p, ℤ_p)`. Its global-sections map `ℚ_p → 𝒪_X(X)` determines it and is a
continuous ring homomorphism into a Hausdorff ring, so it is determined on the dense subfield
`ℚ`, where every ring homomorphism agrees. -/
theorem subsingleton_hom_spaPadic (hX : isSheafy X) : Subsingleton (X ⟶ spaPadic p) :=
  ⟨fun f g ↦ presentationLimitPreAdicSpace_hom_ext_of_denseRange _ _ _ _
    (Padic.denseRange_ratCast p) hX <| RingHom.congr_fun <|
      RingHom.ext_rat ((presentationLimitAppTop _ _ _ _ f).comp (Rat.castHom ℚ_[p]))
        ((presentationLimitAppTop _ _ _ _ g).comp (Rat.castHom ℚ_[p]))⟩

/-- **Morphisms to `Spa(ℤ_p, ℤ_p)` are unique**: a sheafy pre-adic space `X` has at most one
morphism to `Spa(ℤ_p, ℤ_p)`, since `ℤ` is dense in `ℤ_p`. -/
theorem subsingleton_hom_spaPadicInt (hX : isSheafy X) : Subsingleton (X ⟶ spaPadicInt p) :=
  subsingleton_hom_presentationLimitPreAdicSpace_of_denseRange_intCast _ _ _ _
    PadicInt.denseRange_intCast hX

/-- **The factorisation through `Spa(ℚ_p, ℤ_p)`**: if a sheafy pre-adic space `X` has a morphism
to `Spa(ℚ_p, ℤ_p)`, then every morphism `X → Spa(ℤ_p, ℤ_p)` factors uniquely through
`Spa(ℚ_p, ℤ_p) → Spa(ℤ_p, ℤ_p)`. -/
theorem existsUnique_comp_spaPadicToSpaPadicInt_eq (hX : isSheafy X)
    (g : X ⟶ spaPadic p) (f : X ⟶ spaPadicInt p) :
    ∃! g' : X ⟶ spaPadic p, g' ≫ spaPadicToSpaPadicInt p = f :=
  ⟨g, (subsingleton_hom_spaPadicInt hX).elim _ _,
    fun _ _ ↦ (subsingleton_hom_spaPadic hX).elim _ _⟩

/-- **`p` is invertible over `Spa(ℚ_p, ℤ_p)`**: if a pre-adic space `X` has a morphism to
`Spa(ℚ_p, ℤ_p)`, then `p` is a unit in the ring `𝒪_X(X)` of global sections, as the image of `p`
under the global-sections map `ℚ_p → 𝒪_X(X)`. -/
theorem isUnit_natCast_of_hom_spaPadic (f : X ⟶ spaPadic p) :
    IsUnit (p : (X.toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj) := by
  have hp : IsUnit (p : ℚ_[p]) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  simpa using hp.map (presentationLimitAppTop _ _ _ _ f)

/-- If a pre-adic space `X` has a morphism to `Spa(ℤ_p, ℤ_p)`, then `p` is topologically
nilpotent in the ring of global sections of `X`. -/
theorem isTopologicallyNilpotent_natCast_of_hom_spaPadicInt (f : X ⟶ spaPadicInt p) :
    IsTopologicallyNilpotent (p : (X.toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj) := by
  have hp : IsTopologicallyNilpotent (p : ℤ_[p]) :=
    Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr dvd_rfl
  simpa using hp.map (continuous_presentationLimitAppTop _ _ _ _ f)

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A pre-adic space with nontrivial global sections in which `p` is topologically nilpotent
has no morphism to `Spa(ℚ_ℓ, ℤ_ℓ)` for a prime `ℓ ≠ p`. -/
theorem isEmpty_hom_spaPadic_of_ne (h : ℓ ≠ p)
    [Nontrivial (X.toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj]
    (hp : IsTopologicallyNilpotent (p : (X.toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj)) :
    IsEmpty (X ⟶ spaPadic ℓ) := by
  refine ⟨fun f ↦ ?_⟩
  have he : ‖(p : ℚ_[ℓ])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes Fact.out Fact.out).mpr h)
  have hb : IsPowerBounded (p : ℚ_[ℓ])⁻¹ := by
    rw [isPowerBounded_iff_norm_le_one, norm_inv, he, inv_one]
  have hb' := hb.map_of_isTateRing
    (continuous_presentationLimitAppTop _ _ _ _ f).continuousAt
  have hn := hb'.isTopologicallyNilpotent_mul hp
  rw [← map_natCast (presentationLimitAppTop _ _ _ _ f) p, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), map_one] at hn
  exact not_isTopologicallyNilpotent_one _ hn

/-- For distinct primes `ℓ` and `p`, there is no morphism from `Spa(ℚ_ℓ, ℤ_ℓ)` to
`Spa(ℤ_p, ℤ_p)`. -/
theorem isEmpty_hom_spaPadic_spaPadicInt_of_ne (h : ℓ ≠ p) :
    IsEmpty (spaPadic ℓ ⟶ spaPadicInt p) := by
  let _ := (presentationLimitPreAdicSpaceTopIso (Padic.pairOfDefinition (p := ℓ))
    (powerBoundedSubring ℚ_[ℓ]) (fun _ ha ↦ mem_powerBoundedSubring.mp ha)
    Padic.pairOfDefinition.le_powerBoundedSubring).hom.val.domain_nontrivial
  exact ⟨fun f ↦ (isEmpty_hom_spaPadic_of_ne h
    (isTopologicallyNilpotent_natCast_of_hom_spaPadicInt f)).false (𝟙 _)⟩

end TauCeti.PreAdicSpace

