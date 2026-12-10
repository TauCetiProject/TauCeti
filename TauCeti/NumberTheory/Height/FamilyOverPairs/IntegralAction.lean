/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import Mathlib.RepresentationTheory.Intertwining
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients

/-!
# Prime-adic integrality under monoid-algebra actions

A monoid-algebra action preserves local integrality through an intertwiner if its coefficients
are algebraic integers and the target integral submodule is stable. In particular, an equivariant
theta lift can act on a translate by a group-order-scaled projection without losing prime-adic
integrality. The scalar used to normalize the lift need not itself be integral: it is the
*normalized lift* that must be integral.

This is the integrality argument in `New.Data.goodProjTranslate_mem_integralForms` in
`grh/src/New/UpperBound/Size/ArchimedeanSize.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open TauCeti

/-- The group order times a coefficient of a central idempotent of `ℂ[G]` is integral at every
finite place. -/
theorem TauCeti.PrimePadicIso.card_mul_coeff_mem_integers {G : Type*} [Group G]
    (ι : PrimePadicIso) {e : MonoidAlgebra ℂ G} (he : IsIdempotentElem e)
    (hc : e ∈ Subring.center (MonoidAlgebra ℂ G)) (g : G) :
    (Nat.card G : ℂ) * e.coeff g ∈ ι.integers := by
  rw [PrimePadicIso.mem_integers]
  apply IsUltrametricDist.norm_le_one_of_isIntegral (fun z n _ ↦ norm_pow z n)
  exact (he.isIntegral_card_mul_coeff hc g).map ι.iso.toRingHom.toIntAlgHom

namespace Representation.IntertwiningMap

/-- Suppose the coefficients of `a` on its support are algebraic integers and the local integral
submodule `L` is stable under the target action. If `c • T v` lies in `L`, then so does the lift
of `c` times the action of `a` on any translate of `v`. For a projection `e` on a finite group,
take `a = |G| • e` when this scaling makes the coefficients algebraic integers. -/
theorem apply_smul_asAlgebraHom_mem_of_isIntegral_coeff {G V W : Type*} [Monoid G]
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (T : IntertwiningMap ρ σ)
    (ι : PrimePadicIso) (L : Submodule ι.integers W) {a : MonoidAlgebra ℂ G}
    (ha : ∀ g ∈ a.coeff.support, IsIntegral ℤ (a.coeff g))
    (hL : ∀ g : G, Set.MapsTo (σ g) L L) {c : ℂ} {v : V} (hv : c • T v ∈ L) (s : G) :
    T (c • ρ.asAlgebraHom a (ρ s v)) ∈ L := by
  rw [map_smul, T.apply_asAlgebraHom, T.isIntertwining]
  rw [← map_smul, ← map_smul]
  refine σ.asAlgebraHom_mem_of_coeff_mem (S := ι.integers.toSubsemiring) L ?_ ?_
  · intro g hg
    exact PrimePadicIso.mem_integers.mpr <|
      IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
        ((ha g hg).map ι.iso.toRingHom.toIntAlgHom)
  · intro g _
    exact hL g (hL s hv)

end Representation.IntertwiningMap
