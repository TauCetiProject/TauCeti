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
import TauCeti.Topology.KrullDimension.Basic

/-!
# Ample classes and the dimension of nonvanishing loci

Finitely many affine nonvanishing loci `X_s` of global sections `s` of positive powers of an ample
class cover the scheme `X`, so the dimension of `X` is the maximum of their dimensions. In
particular one of them has the same dimension as `X`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_ringKrullDim_nonvanishingLocus_eq`: some
  positive power of an ample class has a global section whose nonvanishing locus is affine of the
  same dimension as the scheme.
-/

public section

open TopologicalSpace AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}}

/-- **An ample class has an affine nonvanishing locus of full dimension.** If `a` is ample on `X`,
some positive power `aᵐ` is the class of a line bundle `L` with a global section `s` whose
nonvanishing locus `X_s` is affine, with ring of functions of Krull dimension `dim X`. The scheme
may be empty or of infinite dimension. -/
theorem IsAmple.exists_ringKrullDim_nonvanishingLocus_eq {a : LineBundleClass X} (ha : a.IsAmple) :
    ∃ m : ℕ, 0 < m ∧ ∃ (L : InvertibleSheaf X) (_ : LineBundleClass.mk L = a ^ m) (s : Γ(L.obj, ⊤)),
      IsAffineOpen (L.obj.nonvanishingLocus s) ∧
        ringKrullDim Γ(X, L.obj.nonvanishingLocus s) = topologicalKrullDim X := by
  rcases isEmpty_or_nonempty X with hX | hX
  · obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective a
    refine ⟨1, one_pos, L, by rw [hL, pow_one], 0, ?_⟩
    rw [Scheme.Modules.nonvanishingLocus_zero, topologicalKrullDim_eq_bot_iff.mpr hX]
    exact ⟨isAffineOpen_bot X, ringKrullDim_eq_bot_of_subsingleton⟩
  obtain ⟨S, hS, h⟩ := ha.exists_finset_isAffineOpen_nonvanishingLocus
  -- The finitely many members of `S` cover `X`, so the maximum of their dimensions is `dim X`.
  have hcover (x : X) : ∃ U : S, x ∈ U.val := by
    obtain ⟨U, hU, hx⟩ := Opens.mem_sSup.mp (hS ▸ Opens.mem_top x)
    exact ⟨⟨U, hU⟩, hx⟩
  have haff (U : S) : IsAffineOpen U.val := (h U.val U.property).1
  have : Nonempty S := (hcover hX.some).nonempty
  have hdim := TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding
    (fun U ↦ (haff U).fromSpec) (fun U ↦ (haff U).fromSpec.isOpenEmbedding)
    fun x ↦ (hcover x).imp fun U hx ↦ (haff U).range_fromSpec.symm ▸ hx
  simp only [topologicalKrullDim_Spec] at hdim
  obtain ⟨U, hU⟩ := exists_eq_ciSup_of_finite (f := fun U : S ↦ ringKrullDim Γ(X, U.val))
  obtain ⟨hUa, m, hm, L, hL, s, hs⟩ := h U.val U.property
  exact ⟨m, hm, L, hL, s, hs ▸ hUa, by rw [hs, hU, hdim]⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
