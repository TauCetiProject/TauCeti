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

Relative to a smooth homomorphism `G → Q`, and for a local ring `O` complete for its maximal ideal,
an `O`-point of `Q` lifts to `G` as soon as its reduction does.

## Main results

* `AlgHom.mapValue_surjective_of_formallySmooth`: the homomorphism `G(A) → G(B)` is surjective.
* `BialgHom.mapDomain_surjective_of_surjective_residueField`: for a smooth homomorphism `G → Q` and
  a complete local ring `O` with residue field `κ`, surjectivity of `G(κ) → Q(κ)` implies
  surjectivity of `G(O) → Q(O)`.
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

open IsLocalRing WithConv in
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
  have halg (q : Q) : algebraMap Q G q = p q := by simp [RingHom.algebraMap_toAlgebra]
  let π : O →ₐ[k] ResidueField O := IsScalarTower.toAlgHom k O (ResidueField O)
  have hπ : (π : O →+* ResidueField O) = residue O := by
    rw [IsScalarTower.coe_toAlgHom, ResidueField.algebraMap_eq]
  have : IsAdicComplete (RingHom.ker (π : O →+* ResidueField O)) O := by
    rwa [hπ, ker_residue]
  obtain ⟨g, hg⟩ := h (toConv (π.comp x.ofConv))
  obtain ⟨y, hy, -⟩ := Algebra.FormallySmooth.exists_algHom_lift_of_isAdicComplete (R := Q)
    (π := π) residue_surjective (φ := x.ofConv) (g := g.ofConv) <| AlgHom.ext fun q ↦ by
      simpa [halg] using congr(($hg).ofConv q)
  exact ⟨toConv y, WithConv.ofConv_injective <| AlgHom.ext fun q ↦ by
    simpa [halg] using congr($hy q)⟩
