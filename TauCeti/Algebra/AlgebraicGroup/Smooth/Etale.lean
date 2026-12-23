/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Kaehler
import Mathlib.Algebra.Category.Ring.Epi
import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.Regularity
import TauCeti.RingTheory.Etale.KaehlerRank
import TauCeti.RingTheory.Unramified.Epi

/-!
# Differentials of smooth affine groups and étale epimorphisms

The Kähler differentials of a smooth Hopf algebra over a field have rank its dimension. An
epimorphism of algebras between smooth Hopf algebras of the same dimension over a field is
therefore étale: it is unramified, so the map on differentials is a surjection between free modules
of the same rank. The map need not respect the comultiplications.

## Main results

* `TauCeti.HopfAlgebra.finrank_kaehlerDifferential_eq_ringKrullDim`: the rank of `Ω[H⁄k]` is the
  dimension of `H`, for a smooth Hopf algebra `H` over a field `k`.
* `AlgHom.etale_of_epi_of_ringKrullDim_eq`: an epimorphism of algebras between smooth Hopf algebras
  of the same dimension over a field is étale.
-/

public section

open CategoryTheory

open scoped KaehlerDifferential

universe u

namespace TauCeti.HopfAlgebra

/-- The rank of the Kähler differentials of a smooth Hopf algebra over a field is the dimension of
the Hopf algebra. -/
theorem finrank_kaehlerDifferential_eq_ringKrullDim (k H : Type*) [Field k] [CommRing H]
    [_root_.HopfAlgebra k H] [Algebra.Smooth k H] :
    (Module.finrank H Ω[H⁄k] : WithBot ℕ∞) = ringKrullDim H := by
  have : Nontrivial H := Bialgebra.nontrivial (A := H) k
  rw [(kaehlerDifferentialEquivTensorCotangentSpace k H).finrank_eq,
    Module.finrank_baseChange, ← Derivation.finrank_eq_finrank_cotangentSpace]
  exact smooth_iff_finrank_lie_eq_ringKrullDim.mp ‹_›

end TauCeti.HopfAlgebra

namespace AlgHom

open TauCeti

/-- An epimorphism of algebras between smooth Hopf algebras of the same dimension over a field is
étale. It need not respect the comultiplications. -/
theorem etale_of_epi_of_ringKrullDim_eq {k : Type*} {H B : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [HopfAlgebra k B] [Algebra.Smooth k H] [Algebra.Smooth k B]
    (f : H →ₐ[k] B) [hf : Epi (CommRingCat.ofHom f.toRingHom)]
    (hdim : ringKrullDim H = ringKrullDim B) : f.toRingHom.Etale := by
  algebraize [f.toRingHom]
  have : IsScalarTower k H B := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : Algebra.IsEpi H B := CommRingCat.epi_iff_epi.mp hf
  have hrank : Module.finrank H Ω[H⁄k] = Module.finrank B Ω[B⁄k] := by
    have h : (Module.finrank H Ω[H⁄k] : WithBot ℕ∞) = Module.finrank B Ω[B⁄k] := by
      rw [HopfAlgebra.finrank_kaehlerDifferential_eq_ringKrullDim k H,
        HopfAlgebra.finrank_kaehlerDifferential_eq_ringKrullDim k B, hdim]
    exact_mod_cast h
  have : Algebra.FormallyEtale H B :=
    formallyEtale_of_formallyUnramified_of_finrank_le (R := k) hrank.le
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have : Algebra.FiniteType H B := .of_restrictScalars_finiteType k H B
  exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp ‹_›⟩

end AlgHom
