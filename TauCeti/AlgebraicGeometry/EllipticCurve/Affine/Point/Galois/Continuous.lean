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

/-!
# The mod `n` Galois representation of an elliptic curve as a continuous representation

Let `W` be an elliptic curve over a field `F` and `n` a natural number invertible in `F`. The
absolute Galois group `G_F = Gal(F^alg / F)` acts on the `ZMod n`-module `E[n] = E(F^alg)[n]` by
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
(`WeierstrassCurve.isOpen_ker_torsionGaloisRepresentation`), so the representation factors through
the Galois group of a finite extension of `F`, the field cut out by `E[n]`.

The determinant of the representation is the cyclotomic character mod `n`
(`WeierstrassCurve.det_torsionContinuousRep`), by the Galois equivariance of the Weil pairing.
Since a complex conjugation inverts every root of unity, the representation is odd at every real
place of `F` (`WeierstrassCurve.isOdd_torsionContinuousRep`): `det ρ(c) = -1`. By Serre's
criterion, for an odd prime `p` invertible in a field with a real place, `E[p]` is therefore
absolutely irreducible as soon as it is irreducible
(`WeierstrassCurve.isAbsolutelyIrreducible_torsionContinuousRep`). Over a totally real field this
is the oddness of the residual representations of elliptic curves that their modularity requires.

## Main definitions

* `WeierstrassCurve.torsionContinuousRep`: the representation of `G_F` on `E(F^alg)[n]`.

## Main results

* `WeierstrassCurve.isOpen_ker_torsionGaloisRepresentation`: for `n ≠ 0`, the kernel of the action
  on `E(K)[n]` is open in the Krull topology.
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

/-- **The field cut out by `E[n]` is finite over `F`**: for every extension `K` of `F` and `n ≠ 0`,
the automorphisms of `K / F` fixing `E(K)[n]` form an open subgroup for the Krull topology. Indeed
`E(K)[n]` is finite, and each of its points is fixed by an open subgroup since its coordinates are
algebraic over `F`. -/
theorem isOpen_ker_torsionGaloisRepresentation {n : ℕ} (hn : n ≠ 0) :
    IsOpen ((W.torsionGaloisRepresentation K n).ker : Set (K ≃ₐ[F] K)) := by
  replace hn : ((n : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hn
  have : Finite (AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ)) := (W⁄K).finite_torsionBy hn
  -- The kernel is the finite intersection of the stabilizers of the `n`-torsion points.
  have hker : ((W.torsionGaloisRepresentation K n).ker : Set (K ≃ₐ[F] K)) =
      ⋂ P : AddSubgroup.torsionBy (W⁄K).toAffine.Point (n : ℤ),
        (fun σ : K ≃ₐ[F] K ↦ Affine.Point.map σ.toAlgHom (P : (W⁄K).toAffine.Point)) ⁻¹'
          {(P : (W⁄K).toAffine.Point)} := by
    ext σ
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, torsionGaloisRepresentation_eq_one_iff]
    exact ⟨fun h P ↦ h P (AddSubgroup.torsionBy.nsmul_iff.mp P.property),
      fun h P hP ↦ h ⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩⟩
  rw [hker]
  exact isOpen_iInter_of_finite fun P ↦
    (W.isLocallyConstant_map_of_zsmul_eq_zero hn P.property).isOpen_fiber _

end Kernel

/-! ### The continuous representation -/

variable (n : ℕ) [NeZero (n : F)] [DecidableEq (AlgebraicClosure F)]
  [TopologicalSpace (AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (n : ℤ))]
  [IsModuleTopology (ZMod n)
    (AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (n : ℤ))]

/-- **The mod `n` Galois representation of an elliptic curve**, as a continuous representation of
the absolute Galois group `G_F` on the `ZMod n`-module `E(F^alg)[n]` with its module topology, for
`n` invertible in `F`. Its underlying representation is
`WeierstrassCurve.torsionGaloisRepresentation`. -/
noncomputable def torsionContinuousRep : ContinuousRep (Field.absoluteGaloisGroup F) (ZMod n)
    (AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (n : ℤ)) where
  toRepresentation := W.torsionGaloisRepresentation (AlgebraicClosure F) n
  continuous_action := by
    have := IsModuleTopology.toContinuousAdd (ZMod n)
      (AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (n : ℤ))
    have := IsModuleTopology.toContinuousSMul (ZMod n)
      (AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (n : ℤ))
    refine (IsModuleTopology.continuous_linearMap_apply_iff _).2 fun P ↦ ?_
    -- Each orbit is locally constant, since the coordinates of `P` are algebraic over `F`.
    refine (IsLocallyConstant.desc _ Subtype.val ?_ Subtype.val_injective).continuous
    exact (congrArg IsLocallyConstant
      (funext fun σ ↦ coe_torsionGaloisRepresentation_apply σ P)).mpr
      (W.isLocallyConstant_map_of_zsmul_eq_zero (K := AlgebraicClosure F)
        (Int.natCast_ne_zero.2 (NeZero.of_neZero_natCast F).out) P.property)

/-- The underlying representation is `WeierstrassCurve.torsionGaloisRepresentation`. -/
@[simp]
theorem toRepresentation_torsionContinuousRep :
    (W.torsionContinuousRep n).toRepresentation =
      W.torsionGaloisRepresentation (AlgebraicClosure F) n :=
  (rfl)

/-- `σ ∈ G_F` acts on `E[n]` by `WeierstrassCurve.torsionGaloisRepresentation`. -/
theorem torsionContinuousRep_apply (σ : Field.absoluteGaloisGroup F)
    (P : AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (n : ℤ)) :
    W.torsionContinuousRep n σ P = W.torsionGaloisRepresentation (AlgebraicClosure F) n σ P :=
  (rfl)

/-- **The representation acts on coordinates**: `σ ∈ G_F` sends an `n`-torsion point `P` to the
point obtained by applying `σ` to the coordinates of `P`. -/
@[simp]
theorem coe_torsionContinuousRep_apply (σ : Field.absoluteGaloisGroup F)
    (P : AddSubgroup.torsionBy (W⁄(AlgebraicClosure F)).toAffine.Point (n : ℤ)) :
    (W.torsionContinuousRep n σ P : (W⁄(AlgebraicClosure F)).toAffine.Point) =
      Affine.Point.map (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F).toAlgHom
        (P : (W⁄(AlgebraicClosure F)).toAffine.Point) :=
  coe_torsionGaloisRepresentation_apply σ P

/-- **The determinant of the mod `n` representation is the cyclotomic character mod `n`**, by the
Galois equivariance of the Weil pairing. -/
@[simp]
theorem det_torsionContinuousRep :
    (W.torsionContinuousRep n).det = localModularCyclotomicCharacter F n := by
  have : NeZero n := .of_neZero_natCast F
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) n
  ext σ
  rw [coe_det_apply_eq_linearMap_det, ← coe_toRepresentation,
    toRepresentation_torsionContinuousRep]
  refine (W.det_torsionGaloisRepresentation hζ σ).trans ?_
  rw [hζ.autToPow_eq_modularCyclotomicCharacter n F σ, localModularCyclotomicCharacter_apply]

/-- **The mod `n` representation of an elliptic curve is odd**: a complex conjugation `c` at a
real place inverts the `n`-th roots of unity, so `det ρ(c) = χ_n(c) = -1`. -/
theorem isOdd_torsionContinuousRep : (W.torsionContinuousRep n).IsOdd :=
  isOdd_iff.2 fun _ _ ↦ isOddAt_iff.2 fun _ hc ↦ by
    rw [det_torsionContinuousRep, hc.localModularCyclotomicCharacter_eq_neg_one n]

/-- **Irreducible `E[p]` is absolutely irreducible over a field with a real place.** For an odd
prime `p = n` invertible in `F` and a real place of `F`, complex conjugation acts on `E[p]` with
determinant `-1`, so if `E[p]` is irreducible it is absolutely irreducible (Serre's criterion
`TauCeti.ContinuousRep.isAbsolutelyIrreducible_of_isOddAt`). -/
theorem isAbsolutelyIrreducible_torsionContinuousRep [Fact n.Prime] (hn : n ≠ 2)
    {v : InfinitePlace F} (hv : v.IsReal)
    (hirr : (W.torsionGaloisRepresentation (AlgebraicClosure F) n).IsIrreducible) :
    (W.torsionContinuousRep n).IsAbsolutelyIrreducible := by
  refine isAbsolutelyIrreducible_of_isOddAt (finrank_torsionBy _ (Fact.out : n.Prime).ne_one
    (NeZero.ne _)) ?_ hirr hv (isOdd_iff.1 (W.isOdd_torsionContinuousRep n) v hv)
  exact Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])

end WeierstrassCurve
