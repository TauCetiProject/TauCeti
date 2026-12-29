/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Data.ENat.Lattice
import TauCeti.Topology.KrullDimension.Basic

/-!
# Ample classes and the dimension of nonvanishing loci

The affine nonvanishing loci `X_s` of global sections `s` of positive powers of an ample class cover
the scheme `X`, so the dimension of `X` is the supremum of their dimensions. In particular one of
them has dimension at least `d` as soon as `X` does.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_le_ringKrullDim_nonvanishingLocus`: on
  a scheme of dimension at least `d`, some positive power of an ample class has a global section
  whose nonvanishing locus is affine of dimension at least `d`.
-/

public section

open TopologicalSpace AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}}

/-- **An ample class has affine nonvanishing loci of full dimension.** If `a` is ample on a scheme
of dimension at least `d`, some positive power `aᵐ` is the class of a line bundle `L` with a global
section `s` whose nonvanishing locus `X_s` is affine, with ring of functions of Krull dimension at
least `d`. -/
theorem IsAmple.exists_le_ringKrullDim_nonvanishingLocus {a : LineBundleClass X} (ha : a.IsAmple)
    {d : ℕ} (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    ∃ m : ℕ, 0 < m ∧ ∃ (L : InvertibleSheaf X) (_ : LineBundleClass.mk L = a ^ m) (s : Γ(L.obj, ⊤)),
      IsAffineOpen (L.obj.nonvanishingLocus s) ∧
        (d : WithBot ℕ∞) ≤ ringKrullDim Γ(X, L.obj.nonvanishingLocus s) := by
  choose m hm L hL s hx hs using ha.exists_isAffineOpen_nonvanishingLocus
  -- The affine nonvanishing loci cover `X`, so their dimensions have supremum `dim X`.
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun x ↦ (hs x).fromSpec)
    (fun x ↦ (hs x).fromSpec.isOpenEmbedding)
    fun x ↦ ⟨x, (hs x).range_fromSpec.symm ▸ hx x⟩] at hd
  simp only [topologicalKrullDim_Spec] at hd
  obtain ⟨x, hx⟩ := ENat.WithBot.natCast_le_iSup_iff.mp hd
  exact ⟨m x, hm x, L x, hL x, s x, hs x, hx⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
