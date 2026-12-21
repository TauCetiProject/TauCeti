/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Smooth

/-!
# The conormal sequence of a short exact sequence of affine groups

For a morphism `p : O(Q) ⟶ O(G)` of commutative Hopf algebras, the scheme-theoretic kernel of
`G → Q` is cut out by the kernel Hopf ideal `O(G) · p(O(Q)⁺)`. Its conormal space at the identity,
the image of this ideal in `ω_G = (ker ε)/(ker ε)²`, is the image of the cotangent map
`ω_Q → ω_G`. Consequently a short exact sequence `1 → N → G → Q → 1` of affine groups gives a
right exact sequence of cotangent spaces at the identity

`ω_Q → ω_G → ω_N → 0`

over an arbitrary commutative base ring. Faithful flatness of `G → Q` is not used. The first map
is not injective in general: for `1 → μ_p → μ_{p²} → μ_p → 1` over `𝔽_p` it is zero, while
`ω_{μ_p} ≅ 𝔽_p`. It is injective when the kernel `N` is smooth, for instance étale, since
`G → Q` is then smooth, so that the sequence `0 → ω_Q → ω_G → ω_N → 0` is exact.

This is the cotangent-space form of `TauCeti.CommHopfAlgCat.kernelLieEquiv`, which identifies the
Lie algebra of the kernel with the kernel of the differential. Over a general base ring the
cotangent statement is the stronger one, since dualizing loses torsion: for a finite flat group
over a domain whose fraction field has characteristic zero, such as the ring of integers `O_K` of
Fargues's theory, the generic fibre is étale, so `ω_G` is a torsion module and its `R`-dual
vanishes. Over a domain of characteristic `p` this fails: `ω_{μ_p}` is free of rank one.

## Main results

* `CommHopfAlgCat.Hom.conormalSubspace_kernelHopfIdeal`: the conormal space of the kernel is
  the image of `ω_Q → ω_G`.
* `TauCeti.CommHopfAlgCat.IsShortExact.exact_cotangentSpaceMap`: exactness of
  `ω_Q → ω_G → ω_N` for a short exact sequence; the second map is surjective by
  `TauCeti.Bialgebra.cotangentSpaceMap_surjective`.
* `TauCeti.CommHopfAlgCat.IsShortExact.injective_cotangentSpaceMap_of_smooth`: injectivity of
  `ω_Q → ω_G` when the kernel is smooth.

## References

* L. Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*,
  J. reine angew. Math. 645 (2010), 1–39, §2.
* J. S. Milne, *Algebraic Groups* (2017), §5.c (exact sequences) and Proposition 4.1 (kernels).
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {Q G N : _root_.CommHopfAlgCat.{v} R}

/-- The conormal space at the identity of the kernel of `G → Q`, cut out by the kernel Hopf ideal
of `p : O(Q) ⟶ O(G)`, is the image of the cotangent map `ω_Q → ω_G`. -/
theorem _root_.CommHopfAlgCat.Hom.conormalSubspace_kernelHopfIdeal (p : Q ⟶ G) :
    HopfIdeal.conormalSubspace (kernelHopfIdeal p) =
      LinearMap.range (Bialgebra.cotangentSpaceMap p.hom) := by
  rw [p.hom.range_cotangentSpaceMap]
  ext x
  rw [HopfIdeal.mem_conormalSubspace_iff, Submodule.mem_map, kernelHopfIdeal_toIdeal,
    HopfIdeal.augmentation_toIdeal]
  simp only [Submodule.restrictScalars_mem]

/-- **Right exactness of the conormal sequence.** For a short exact sequence
`1 → N → G → Q → 1` of affine groups, with coordinate morphisms `p : O(Q) ⟶ O(G)` and
`i : O(G) ⟶ O(N)`, the cotangent spaces at the identity form an exact sequence
`ω_Q → ω_G → ω_N`. The second map is surjective (`TauCeti.Bialgebra.cotangentSpaceMap_surjective`
applied to `IsShortExact.surjective`), while the first need not be injective. -/
theorem IsShortExact.exact_cotangentSpaceMap {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i) :
    Function.Exact (Bialgebra.cotangentSpaceMap p.hom) (Bialgebra.cotangentSpaceMap i.hom) :=
  Bialgebra.exact_cotangentSpaceMap h.surjective
    (h.ker_eq.trans (by rw [kernelHopfIdeal_toIdeal, HopfIdeal.augmentation_toIdeal]))

/-- **Left exactness of the conormal sequence for a smooth kernel.** For a short exact sequence
`1 → N → G → Q → 1` of affine groups with `N` smooth over the base, for instance étale, the
cotangent map `ω_Q → ω_G` is injective. With `IsShortExact.exact_cotangentSpaceMap`, the conormal
sequence `0 → ω_Q → ω_G → ω_N → 0` is then exact. -/
theorem IsShortExact.injective_cotangentSpaceMap_of_smooth {p : Q ⟶ G} {i : G ⟶ N}
    (h : IsShortExact p i) [Algebra.Smooth R N] :
    Function.Injective (Bialgebra.cotangentSpaceMap p.hom) := by
  -- The kernel of `G → Q` is `N`, so `G → Q` is smooth, in particular formally smooth.
  have : Algebra.Smooth R (G ⧸ (kernelHopfIdeal p).toIdeal) :=
    Algebra.Smooth.of_equiv (_root_.CommHopfAlgCat.ofIso h.kernelIso).toAlgEquiv.symm
  have hp := (_root_.CommHopfAlgCat.smooth_iff_algebraSmooth_quotient_kernelHopfIdeal p
    h.faithfullyFlat).mpr this
  let := p.hom.toAlgHom.toRingHom.toAlgebra
  have : Algebra.Smooth Q G := hp
  exact p.hom.cotangentSpaceMap_injective_of_formallySmooth
    (inferInstanceAs (Algebra.FormallySmooth Q G))

end TauCeti.CommHopfAlgCat
