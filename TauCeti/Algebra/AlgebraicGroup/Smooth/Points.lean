/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.RingTheory.Smooth.AdicCompletion

/-!
# Points of formally smooth affine monoids

Let `G = Spec H` be a formally smooth affine monoid over a commutative ring `R`. The points of `G`
lift along each surjective homomorphism of `R`-algebras whose kernel is nilpotent. This is the
infinitesimal lifting property of `H`, stated for the homomorphism `G(A) → G(B)` of monoids of
points.

Relative to a formally smooth homomorphism `G → Q`, and for a surjection `O → B` with `O` complete
for its kernel, an `O`-point of `Q` lifts to `G` as soon as its image in `Q(B)` does.

## Main results

* `AlgHom.mapValue_surjective_of_formallySmooth`: the homomorphism `G(A) → G(B)` is surjective.
* `BialgHom.exists_mapDomain_eq_and_mapValue_eq`: for a formally smooth homomorphism `G → Q` and a
  surjection `O → B` with `O` complete for its kernel, a point of `Q(O)` lifts to `G(O)` if its
  image in `Q(B)` lifts to `G(B)`, and the lift can be chosen over a given point of `G(B)`.
* `BialgHom.mapDomain_surjective_of_surjective_residueField`: for a formally smooth homomorphism
  `G → Q` and a complete local ring `O` with residue field `κ`, surjectivity of `G(κ) → Q(κ)`
  implies surjectivity of `G(O) → Q(O)`.
-/

public section

variable {R H A B : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [Algebra.FormallySmooth R H]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Let `φ : A → B` be a surjective homomorphism of `R`-algebras with a nilpotent kernel. If `H` is
formally smooth over `R`, then each `B`-point of `H` lifts to an `A`-point. -/
theorem AlgHom.mapValue_surjective_of_formallySmooth {φ : A →ₐ[R] B} (hφ : Function.Surjective φ)
    (hker : IsNilpotent (RingHom.ker (φ : A →+* B))) :
    Function.Surjective (AlgHom.mapValue (H := H) φ) :=
  AlgHom.mapValue_surjective fun x ↦ ⟨Algebra.FormallySmooth.liftOfSurjective x φ hφ hker,
    Algebra.FormallySmooth.comp_liftOfSurjective x φ hφ hker⟩

open WithConv in
/-- **Points lift along a smooth homomorphism if their reductions do.** Let `G → Q` be a
homomorphism of affine monoids over `k` with formally smooth coordinate map `p`, and let `π : O → B`
be a surjective homomorphism of `k`-algebras such that `O` is complete for the kernel of `π`. If the
image in `Q(B)` of a point `x` of `Q(O)` lifts to a point `g` of `G(B)`, then `x` lifts to a point
of `G(O)` with image `g` in `G(B)`. -/
theorem BialgHom.exists_mapDomain_eq_and_mapValue_eq {k Q G O B : Type*} [CommSemiring k]
    [CommRing Q] [CommRing G] [Bialgebra k Q] [Bialgebra k G] {p : Q →ₐc[k] G}
    (hp : (p : Q →ₐ[k] G).toRingHom.FormallySmooth) [CommRing O] [Algebra k O] [CommRing B]
    [Algebra k B] {π : O →ₐ[k] B} (hπ : Function.Surjective π)
    [IsAdicComplete (RingHom.ker (π : O →+* B)) O] {x : WithConv (Q →ₐ[k] O)}
    {g : WithConv (G →ₐ[k] B)} (hg : BialgHom.mapDomain p g = AlgHom.mapValue π x) :
    ∃ y : WithConv (G →ₐ[k] O), BialgHom.mapDomain p y = x ∧ AlgHom.mapValue π y = g := by
  algebraize [(p : Q →ₐ[k] G).toRingHom]
  have halg (q : Q) : algebraMap Q G q = p q := by simp [RingHom.algebraMap_toAlgebra]
  obtain ⟨y, hy, hπy⟩ := Algebra.FormallySmooth.exists_algHom_lift_of_isAdicComplete (R := Q)
    hπ (φ := x.ofConv) (g := g.ofConv) <| AlgHom.ext fun q ↦ by
      simpa [halg] using congr(($hg).ofConv q)
  exact ⟨toConv y, ofConv_injective <| AlgHom.ext fun q ↦ by simpa [halg] using congr($hy q),
    ofConv_injective <| by simpa using hπy⟩

open IsLocalRing in
/-- **Integral points lift along a smooth homomorphism if their reductions do.** Let `G → Q` be a
homomorphism of affine monoids over `k` with formally smooth coordinate map `p`, and let `O` be a
local `k`-algebra complete for its maximal ideal, with residue field `κ`. If `G(κ) → Q(κ)` is
surjective, then so is `G(O) → Q(O)`. -/
theorem BialgHom.mapDomain_surjective_of_surjective_residueField {k Q G : Type*} [CommRing k]
    [CommRing Q] [CommRing G] [Bialgebra k Q] [Bialgebra k G] {p : Q →ₐc[k] G}
    (hp : (p : Q →ₐ[k] G).toRingHom.FormallySmooth) (O : Type*) [CommRing O] [IsLocalRing O]
    [Algebra k O] [IsAdicComplete (maximalIdeal O) O]
    (h : Function.Surjective (BialgHom.mapDomain (A := ResidueField O) p)) :
    Function.Surjective (BialgHom.mapDomain (A := O) p) := by
  intro x
  let π : O →ₐ[k] ResidueField O := IsScalarTower.toAlgHom k O (ResidueField O)
  have hπ : (π : O →+* ResidueField O) = residue O := by
    rw [IsScalarTower.coe_toAlgHom, ResidueField.algebraMap_eq]
  have : IsAdicComplete (RingHom.ker (π : O →+* ResidueField O)) O := by
    rwa [hπ, ker_residue]
  obtain ⟨g, hg⟩ := h (AlgHom.mapValue π x)
  obtain ⟨y, hy, -⟩ :=
    BialgHom.exists_mapDomain_eq_and_mapValue_eq hp (π := π) residue_surjective hg
  exact ⟨y, hy⟩
