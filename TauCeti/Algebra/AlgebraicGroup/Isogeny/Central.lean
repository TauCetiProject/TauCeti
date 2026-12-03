/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.FiniteEtale
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import Mathlib.RingTheory.Unramified.Field

/-!
# Connected affine isogenies with reduced kernel are central

Over any field, an isogeny from a geometrically connected affine group is central when its
kernel is reduced. The kernel is finite and normal, and a finite reduced group scheme over a
field is étale. The finite normal-subgroup centrality theorem therefore applies over imperfect
fields as well.

For a coordinate morphism `f : H ⟶ K`, the source group is `Spec K`, so the connectedness
assumption is on `K`. In characteristic zero, Cartier's theorem gives the required reducedness.

## References

* J. S. Milne, *Algebraic Groups* (2017), Remark 12.39(a) and Chapter 3 (Cartier's theorem).
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u v

section GeometricallyReducedKernel

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{v} k} {f : H ⟶ K}

/-- An isogeny from a geometrically connected affine group with geometrically reduced kernel
is central. The connectedness assumption is on `K` because coordinate arrows reverse group-scheme
arrows. -/
theorem IsIsogeny.isCentralIsogeny_of_isGeometricallyReduced_kernel (hf : IsIsogeny f)
    (hK : geometricallyConnectedCommHopfAlgProperty k K)
    [Algebra.IsGeometricallyReduced k (K ⧸ (kernelHopfIdeal f).toIdeal)] :
    IsCentralIsogeny f := by
  let _ := moduleFinite_quotient_kernelHopfIdeal hf.finite
  apply (isCentralIsogeny_iff f).mpr
  exact ⟨hf.finite, hf.faithfullyFlat,
    (isNormal_kernelHopfIdeal f).isCentral_of_finite_of_isGeometricallyReduced hK⟩

/-- A reduced kernel suffices for centrality of an isogeny from a geometrically connected
affine group over an arbitrary field. -/
theorem IsIsogeny.isCentralIsogeny_of_reduced_kernel (hf : IsIsogeny f)
    (hK : geometricallyConnectedCommHopfAlgProperty k K)
    [IsReduced (K ⧸ (kernelHopfIdeal f).toIdeal)] :
    IsCentralIsogeny f := by
  let _ := moduleFinite_quotient_kernelHopfIdeal hf.finite
  exact (isCentralIsogeny_iff f).mpr ⟨hf.finite, hf.faithfullyFlat,
    (isNormal_kernelHopfIdeal f).isCentral_of_finite_of_reduced hK⟩

end GeometricallyReducedKernel

section CharZero

variable {k : Type u} [Field k] [CharZero k] {H K : _root_.CommHopfAlgCat.{v} k} {f : H ⟶ K}

/-- In characteristic zero, every isogeny from a geometrically connected affine group is
central. Cartier's theorem makes its finite kernel geometrically reduced. -/
theorem IsIsogeny.isCentralIsogeny_of_charZero (hf : IsIsogeny f)
    (hK : geometricallyConnectedCommHopfAlgProperty k K) : IsCentralIsogeny f := by
  have := hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero
  have := Algebra.FormallyUnramified.isReduced_of_field k (K ⧸ (kernelHopfIdeal f).toIdeal)
  exact hf.isCentralIsogeny_of_reduced_kernel hK

end CharZero

end TauCeti.CommHopfAlgCat
