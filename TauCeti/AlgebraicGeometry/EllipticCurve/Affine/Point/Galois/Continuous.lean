/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ZMod
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Determinant
public import TauCeti.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.NumberTheory.GaloisRepresentation.Odd
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Continuity
import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# The mod `n` Galois representation of an elliptic curve as a continuous representation

Let `W` be an elliptic curve over a field `F` and `n` a nonzero natural number. The absolute Galois
group `G_F = Gal(F^alg / F)` acts on the `ZMod n`-module `E[n] = E(F^alg)[n]` by
`WeierstrassCurve.torsionGaloisRepresentation`. Give `E[n]` its `ZMod n`-module topology, which is
discrete since `E[n]` is finite. The coordinates of an `n`-torsion point are algebraic over `F`, so
each of them is fixed by an open subgroup of `G_F`, and the action is jointly continuous for the
Krull topology. This packages the residual representation of `W` as a continuous representation
`WeierstrassCurve.torsionContinuousRep W n : ContinuousRep G_F (ZMod n) E[n]`, to which the
general theory of continuous Galois representations (determinants, oddness, absolute
irreducibility, extension of scalars to an algebraic closure of `ZMod p`) applies.

The topology on `E[n]` is an instance argument together with `IsModuleTopology (ZMod n) E[n]`, as
for `TauCeti.ContinuousRep.baseChange`; `moduleTopology (ZMod n) E[n]` supplies one, and it is the
topology under which extension of scalars applies. The kernel of the action is open
(`WeierstrassCurve.isOpen_ker_torsionContinuousRep`), so the representation factors through
the Galois group of a finite extension of `F`, the field cut out by `E[n]`.

When `n` is invertible in `F`, the determinant of the representation is the cyclotomic character
mod `n` (`WeierstrassCurve.det_torsionContinuousRep`), by the Galois equivariance of the Weil
pairing. Since a complex conjugation inverts every root of unity, the representation is odd at
every real place of `F` (`WeierstrassCurve.isOdd_torsionContinuousRep`): `det ρ(c) = -1`. By
Serre's criterion, for an odd prime `p` and a field with a real place, `E[p]` is therefore
absolutely irreducible as soon as it is irreducible
(`WeierstrassCurve.isAbsolutelyIrreducible_torsionContinuousRep`). Over a totally real field this
is the oddness of the residual representations of elliptic curves that their modularity requires.

## Main definitions

* `WeierstrassCurve.torsionContinuousRep`: the representation of `G_F` on `E(F^alg)[n]`.

## Main results

* `WeierstrassCurve.isOpen_ker_torsionGaloisRepresentation`: for `n ≠ 0`, the kernel of the action
  on `E(K)[n]` is open in the Krull topology.
* `WeierstrassCurve.isOpen_ker_torsionContinuousRep`: for `n ≠ 0`, the kernel of the continuous
  representation is open in `G_F`.
* `WeierstrassCurve.det_torsionContinuousRep`: the determinant is the cyclotomic character mod
  `n`.
* `WeierstrassCurve.isOdd_torsionContinuousRep`: the representation is odd.
* `WeierstrassCurve.isAbsolutelyIrreducible_torsionContinuousRep`: for an odd prime `p` and a field
  with a real place, an irreducible `E[p]` is absolutely irreducible.

## References

* H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, §2.2, Proposition 2.8(a) and
  the discussion of oddness following it.
* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Invent.
  Math. 15 (1972), 259–331, §5.2.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.
-/

public section

open scoped WeierstrassCurve

open NumberField NumberField.InfinitePlace TauCeti TauCeti.ContinuousRep

namespace WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

/-! ### The kernel of the action on torsion -/

section Kernel

variable {K : Type*} [Field K] [DecidableEq K] [Algebra F K]

/-- For `n ≠ 0`, the orbit map `σ ↦ σ • P` of a point `P ∈ E(K)[n]` is locally constant, since the
coordinates of `P` are algebraic over `F`. -/
private theorem isLocallyConstant_torsionGaloisRepresentation_apply {n : ℕ} (hn : n ≠ 0)
    (P : AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ)) :
    IsLocallyConstant fun σ : K ≃ₐ[F] K ↦ W.torsionGaloisRepresentation K n σ P := by
  refine IsLocallyConstant.desc _ Subtype.val ?_ Subtype.val_injective
  simp only [Function.comp_def, coe_torsionGaloisRepresentation_apply]
  exact W.isLocallyConstant_map_of_zsmul_eq_zero (Int.natCast_ne_zero.2 hn)
    ((natCast_zsmul _ _).trans (AddSubgroup.torsionBy.nsmul_iff.mp P.property))

/-- **The kernel of the Galois action on `E(K)[n]` is open**: for every extension `K` of `F` and
`n ≠ 0`, the automorphisms of `K / F` fixing `E(K)[n]` pointwise form an open subgroup for the
Krull topology. -/
theorem isOpen_ker_torsionGaloisRepresentation {n : ℕ} (hn : n ≠ 0) :
    IsOpen ((W.torsionGaloisRepresentation K n).ker : Set (K ≃ₐ[F] K)) := by
  have : NeZero n := ⟨hn⟩
  -- `E(K)[n]` is finite, and each of its points is fixed by an open subgroup.
  have : (W.torsionGaloisRepresentation K n).IsSmooth :=
    (Representation.isSmooth_iff _).2 fun P ↦ by
      simpa only [Representation.coe_stabilizer] using
        (W.isLocallyConstant_torsionGaloisRepresentation_apply hn P).isOpen_fiber P
  exact Representation.IsSmooth.isOpen_ker

end Kernel

/-! ### The continuous representation -/

variable (n : ℕ) [DecidableEq (AlgebraicClosure F)]
  [TopologicalSpace (AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (n : ℤ))]
  [IsModuleTopology (ZMod n)
    (AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (n : ℤ))]

/-- **The mod `n` Galois representation of an elliptic curve**, as a continuous representation of
the absolute Galois group `G_F` on the `ZMod n`-module `E(F^alg)[n]` with its module topology, for
`n ≠ 0`. Its underlying representation is `WeierstrassCurve.torsionGaloisRepresentation`. -/
noncomputable def torsionContinuousRep [NeZero n] :
    ContinuousRep (Field.absoluteGaloisGroup F) (ZMod n)
      (AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (n : ℤ)) :=
  -- Each orbit is locally constant. `G_F` is by definition `Gal(F^alg / F)` with the Krull
  -- topology, so the lemma, stated for `AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F`, applies.
  .ofOrbit (W.torsionGaloisRepresentation (AlgebraicClosure F) n) fun P ↦
    (W.isLocallyConstant_torsionGaloisRepresentation_apply (NeZero.ne n) P).continuous

/-- The underlying representation is `WeierstrassCurve.torsionGaloisRepresentation`. -/
@[simp]
theorem toRepresentation_torsionContinuousRep [NeZero n] :
    (W.torsionContinuousRep n).toRepresentation =
      W.torsionGaloisRepresentation (AlgebraicClosure F) n :=
  toRepresentation_ofOrbit _ _

/-- **The kernel of the mod `n` representation is open** in `G_F`. -/
theorem isOpen_ker_torsionContinuousRep [NeZero n] :
    IsOpen ((W.torsionContinuousRep n).toRepresentation.ker :
      Set (Field.absoluteGaloisGroup F)) := by
  rw [toRepresentation_torsionContinuousRep]
  -- `G_F` is by definition `Gal(F^alg / F)` with the Krull topology.
  exact W.isOpen_ker_torsionGaloisRepresentation (NeZero.ne n)

/-- `σ ∈ G_F` acts on `E[n]` by `WeierstrassCurve.torsionGaloisRepresentation`. -/
theorem torsionContinuousRep_apply [NeZero n] (σ : Field.absoluteGaloisGroup F)
    (P : AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (n : ℤ)) :
    W.torsionContinuousRep n σ P = W.torsionGaloisRepresentation (AlgebraicClosure F) n σ P := by
  rw [← coe_toRepresentation, toRepresentation_torsionContinuousRep]
  -- The two sides differ only in reading `σ` in `G_F` or in `Gal(F^alg / F)`, its definition.
  rfl

/-- **The representation acts on coordinates**: `σ ∈ G_F` sends an `n`-torsion point `P` to the
point obtained by applying `σ` to the coordinates of `P`. -/
@[simp]
theorem coe_torsionContinuousRep_apply [NeZero n] (σ : Field.absoluteGaloisGroup F)
    (P : AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (n : ℤ)) :
    (W.torsionContinuousRep n σ P : (W⁄(AlgebraicClosure F)).toAffine.Point) =
      Affine.Point.map (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F).toAlgHom
        (P : (W⁄(AlgebraicClosure F)).toAffine.Point) := by
  rw [torsionContinuousRep_apply]
  -- `G_F` is by definition `Gal(F^alg / F)`, so `σ` is an `F`-automorphism of `F^alg`.
  exact coe_torsionGaloisRepresentation_apply σ P

/-- **The determinant of the mod `n` representation is the cyclotomic character mod `n`**, for `n`
invertible in `F`, by the Galois equivariance of the Weil pairing. -/
@[simp]
theorem det_torsionContinuousRep [NeZero n] [NeZero (n : F)] :
    (W.torsionContinuousRep n).det = localModularCyclotomicCharacter F n := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) n
  ext σ
  rw [coe_det_apply_eq_linearMap_det, ← coe_toRepresentation,
    toRepresentation_torsionContinuousRep]
  -- `G_F` is by definition `Gal(F^alg / F)`, so the determinant formula applies to `σ`.
  refine (W.det_torsionGaloisRepresentation hζ σ).trans ?_
  rw [hζ.autToPow_eq_modularCyclotomicCharacter n F σ, localModularCyclotomicCharacter_apply]

/-- **The mod `n` representation of an elliptic curve is odd**, for `n` invertible in `F`: a complex
conjugation `c` at a real place inverts the `n`-th roots of unity, so `det ρ(c) = χ_n(c) = -1`. -/
theorem isOdd_torsionContinuousRep [NeZero n] [NeZero (n : F)] :
    (W.torsionContinuousRep n).IsOdd :=
  isOdd_iff.2 fun _ _ ↦ isOddAt_iff.2 fun _ hc ↦ by
    rw [det_torsionContinuousRep, hc.localModularCyclotomicCharacter_eq_neg_one n]

/-- **Irreducible `E[p]` is absolutely irreducible over a field with a real place.** For an odd
prime `p = n` and a real place of `F`, complex conjugation acts on `E[p]` with determinant `-1`,
so if `E[p]` is irreducible it is absolutely irreducible (Serre's criterion
`TauCeti.ContinuousRep.isAbsolutelyIrreducible_of_isOddAt`). -/
theorem isAbsolutelyIrreducible_torsionContinuousRep [Fact n.Prime] (hn : n ≠ 2)
    {v : InfinitePlace F} (hv : v.IsReal)
    (hirr : (W.torsionGaloisRepresentation (AlgebraicClosure F) n).IsIrreducible) :
    (W.torsionContinuousRep n).IsAbsolutelyIrreducible := by
  -- A field with an infinite place has characteristic zero, so `n` is invertible in `F`.
  have : CharZero F := v.embedding.charZero
  have : NeZero (n : F) := ⟨Nat.cast_ne_zero.2 (NeZero.ne n)⟩
  refine isAbsolutelyIrreducible_of_isOddAt (finrank_torsionBy _ (Fact.out : n.Prime).ne_one
    (NeZero.ne _)) ?_ ?_ hv (isOdd_iff.1 (W.isOdd_torsionContinuousRep n) v hv)
  · exact Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  · rw [toRepresentation_torsionContinuousRep]
    -- `G_F` is by definition `Gal(F^alg / F)`, the group in `hirr`.
    exact hirr

end WeierstrassCurve
