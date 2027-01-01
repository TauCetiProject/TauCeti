/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Exact
import TauCeti.Algebra.AlgebraicGroup.Connected.GaloisCohomology
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.RingTheory.Smooth.AdicCompletion

/-!
# Points of an extension of group schemes over a complete local ring

Let `1 → N → G → Q → 1` be a short exact sequence of affine group schemes over a commutative ring
`k`, with `N` smooth, and let `O` be a local `k`-algebra which is complete for its maximal ideal,
with residue field `κ`. Then `G → Q` is smooth, so an `O`-point of `Q` lifts to `G` as soon as its
reduction in `Q(κ)` lifts to `G(κ)`. Hence `G(O) → Q(O)` is surjective if `H¹(κ, N)` is trivial. By
Lang's theorem this holds if `κ` is finite and the fibre of `N` over `κ` is connected.

None of the groups need be commutative, and `G` and `Q` need not be smooth.

## Main results

* `BialgHom.mapDomain_surjective_of_surjective_residueField`: for a smooth homomorphism `G → Q`,
  surjectivity of `G(κ) → Q(κ)` implies surjectivity of `G(O) → Q(O)`.
* `TauCeti.CommHopfAlgCat.IsShortExact.mapDomain_surjective_of_subsingleton_galoisH1_residueField`:
  `G(O) → Q(O)` is surjective if `H¹(κ, N)` is trivial.
* `TauCeti.CommHopfAlgCat.IsShortExact.mapDomain_surjective_of_finite_residueField`: `G(O) → Q(O)`
  is surjective if `κ` is finite and `N` has connected fibre over `κ`.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
* J. S. Milne, *Introduction to Shimura varieties*, Lemma 5.21(b).
-/

public section

open CategoryTheory IsLocalRing WithConv
open scoped TensorProduct

/-- **Integral points lift along a smooth homomorphism if their reductions do.** Let `G → Q` be a
homomorphism of affine group schemes over `k` with smooth coordinate map `p`, and let `O` be a local
`k`-algebra complete for its maximal ideal, with residue field `κ`. If `G(κ) → Q(κ)` is surjective,
then so is `G(O) → Q(O)`. -/
theorem BialgHom.mapDomain_surjective_of_surjective_residueField {k Q G : Type*} [CommRing k]
    [CommRing Q] [CommRing G] [Bialgebra k Q] [Bialgebra k G] {p : Q →ₐc[k] G}
    (hp : (p : Q →ₐ[k] G).toRingHom.FormallySmooth) (O : Type*) [CommRing O] [IsLocalRing O]
    [Algebra k O] [IsAdicComplete (maximalIdeal O) O]
    (h : Function.Surjective (BialgHom.mapDomain (A := ResidueField O) p)) :
    Function.Surjective (BialgHom.mapDomain (A := O) p) := by
  intro x
  algebraize [(p : Q →ₐ[k] G).toRingHom]
  have halg (q : Q) : algebraMap Q G q = p q := rfl
  let π : O →ₐ[k] ResidueField O := IsScalarTower.toAlgHom k O (ResidueField O)
  have : IsAdicComplete (RingHom.ker (π : O →+* ResidueField O)) O := by
    rwa [show RingHom.ker (π : O →+* ResidueField O) = maximalIdeal O from ker_residue]
  obtain ⟨g, hg⟩ := h (toConv (π.comp x.ofConv))
  obtain ⟨y, hy, -⟩ := Algebra.FormallySmooth.exists_algHom_lift_of_isAdicComplete (R := Q)
    (π := π) residue_surjective (φ := x.ofConv) (g := g.ofConv) <| AlgHom.ext fun q ↦ by
      simpa [halg] using congr(($hg).ofConv q)
  exact ⟨toConv y, WithConv.ofConv_injective <| AlgHom.ext fun q ↦ by
    simpa [halg] using congr($hy q)⟩

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u w

variable {k : Type u} [CommRing k] {Q G N : _root_.CommHopfAlgCat.{w} k} {p : Q ⟶ G} {i : G ⟶ N}
  [Algebra.Smooth k N] (O : Type w) [CommRing O] [IsLocalRing O] [Algebra k O]
  [IsAdicComplete (maximalIdeal O) O]

/-- **Lifting points over a complete local ring.** Let `1 → N → G → Q → 1` be a short exact sequence
of affine group schemes over a commutative ring `k`, with `N` smooth, and let `O` be a local
`k`-algebra complete for its maximal ideal, with residue field `κ`. If `H¹(κ, N)` is trivial, then
`G(O) → Q(O)` is surjective. -/
theorem mapDomain_surjective_of_subsingleton_galoisH1_residueField (h : IsShortExact p i)
    [Subsingleton (GaloisH1 (ResidueField O) (ResidueField O ⊗[k] N))] :
    Function.Surjective (BialgHom.mapDomain (A := O) p.hom) :=
  BialgHom.mapDomain_surjective_of_surjective_residueField
    (h.smooth_iff_algebraSmooth.mpr inferInstance).formallySmooth O
    (h.mapDomain_surjective_of_subsingleton_galoisH1_baseChange (ResidueField O))

/-- **Lifting points over a complete local ring with finite residue field.** Let
`1 → N → G → Q → 1` be a short exact sequence of affine group schemes over a commutative ring `k`,
with `N` smooth, and let `O` be a local `k`-algebra complete for its maximal ideal, with finite
residue field `κ`. If the fibre of `N` over `κ` is connected, then `G(O) → Q(O)` is surjective. -/
theorem mapDomain_surjective_of_finite_residueField (h : IsShortExact p i)
    [Finite (ResidueField O)]
    (hN : geometricallyConnectedCommHopfAlgProperty (ResidueField O)
      (TauCeti.CommHopfAlgCat.baseChange (K := ResidueField O) N)) :
    Function.Surjective (BialgHom.mapDomain (A := O) p.hom) :=
  have : Subsingleton (GaloisH1 (ResidueField O) (ResidueField O ⊗[k] N)) :=
    hN.subsingleton_galoisH1_of_finite
  h.mapDomain_surjective_of_subsingleton_galoisH1_residueField O

end TauCeti.CommHopfAlgCat.IsShortExact
