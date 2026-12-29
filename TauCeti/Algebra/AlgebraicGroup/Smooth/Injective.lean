/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero

/-!
# Smoothness of dominant homomorphisms in characteristic zero

A schematically dominant homomorphism from a finite-type affine group is smooth. Faithful
flatness reduces the criterion to Cartier's smoothness theorem for the kernel.
-/

public section

open CategoryTheory TauCeti

namespace CommHopfAlgCat.Hom

universe u

variable {k : Type u} [Field k] [CharZero k] {H K : _root_.CommHopfAlgCat.{u} k}

/-- A schematically dominant homomorphism from a finite-type affine group over a field of
characteristic zero is smooth. The target is automatically of finite type. -/
theorem smooth_of_injective_of_charZero [Algebra.FiniteType k K] (f : H ⟶ K)
    (hf : Function.Injective f.hom) :
    f.hom.toAlgHom.toRingHom.Smooth := by
  have hflat := (CommHopfAlgCat.Hom.faithfullyFlat_iff_injective f).mpr hf
  apply (_root_.CommHopfAlgCat.smooth_iff_algebraSmooth_quotient_kernelHopfIdeal f hflat).mpr
  exact (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_charZero k
      (_root_.CommHopfAlgCat.quotient K (TauCeti.CommHopfAlgCat.kernelHopfIdeal f)))

end CommHopfAlgCat.Hom
