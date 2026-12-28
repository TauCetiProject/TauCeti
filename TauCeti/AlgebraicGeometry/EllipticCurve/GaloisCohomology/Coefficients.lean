/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Surjective
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact
public import TauCeti.Topology.Algebra.GroupAction.ForcedDiscrete
public import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
-- Proof-only: finiteness of the torsion of an elliptic curve.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
-- Proof-only: Galois descent for points, applied to the separable closure.
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent

-- Non-public: the nonvanishing of `m` in `Kˢ` is used only inside proofs.
import TauCeti.Algebra.Algebra.NatCast
-- Proof-only: a `ZMod 2`-module of cardinality four is a Klein four-group.
import TauCeti.Algebra.Group.ElementaryTwoQuotient.KleinFour

/-!
# The Galois coefficient modules of an elliptic curve

Let `W` be a Weierstrass curve over a field `K`, `Kˢ` a separable closure of `K` and
`G_K = AbsoluteGaloisGroup K`. The Galois cohomology of an elliptic curve takes its coefficients
in two discrete `G_K`-modules, fixed here once and for all:

```text
W.PointCoeff = E(Kˢ),      W.TorsionCoeff m = E(Kˢ)[m],
```

with `G_K` acting on the coordinates of points. The first is a type synonym of
`TauCeti.ForcedDiscrete` applied to the points of the base change `W⁄Kˢ`, so it carries the
**discrete** topology imposed by that wrapper rather than by an instance on the point type
itself. Both modules are discrete `G_K`-modules in the sense continuous cohomology
asks for: the stabilizer of a point is open, because its coordinates lie in `Kˢ`, which is
algebraic over `K` (`WeierstrassCurve.PointCoeff.instContinuousSMul`).

For `W` elliptic and `m` invertible in `K`, multiplication by `m` gives the **Kummer sequence** of
`W`,

```text
0 ⟶ E(Kˢ)[m] ⟶ E(Kˢ) ⟶ E(Kˢ) ⟶ 0,
```

as a `TauCeti.ContCohomology.DiscreteShortExact` (`WeierstrassCurve.kummerShortExact`), so that the
long exact sequence of continuous cohomology applies to it verbatim. Exactness on the right is the
divisibility of `E(Kˢ)` (`WeierstrassCurve.Affine.nsmul_surjective`), which is where invertibility
of `m` enters.

Finally `WeierstrassCurve.basePointEquivInvariants` identifies `H⁰(G_K, E(Kˢ))` with `E(K)`. The
two are different Lean types, so what is supplied is the canonical isomorphism, induced by the
inclusion `K → Kˢ`. It rests on the fixed field of `G_K` being `K`, which is why the separable
closure and not an algebraic closure is used: over an imperfect `K` the points of `E` fixed by the
automorphisms of an algebraic closure are the points over the perfect closure of `K`.

## Main definitions

* `WeierstrassCurve.PointCoeff`: the points of `W` over `Kˢ`, as a discrete `G_K`-module.
* `WeierstrassCurve.pointCoeffEquiv`: its identification with the points of `W⁄Kˢ`.
* `WeierstrassCurve.TorsionCoeff`: the `m`-torsion of `W.PointCoeff`, a discrete `G_K`-module.
* `WeierstrassCurve.torsionCoeffIncl`: the equivariant inclusion `E(Kˢ)[m] → E(Kˢ)`.
* `WeierstrassCurve.kummerShortExact`: the Kummer sequence `0 → E[m] → E → E → 0` of `W`, for `W`
  elliptic and `m` invertible in `K`.
* `WeierstrassCurve.basePointCoeff`: the inclusion `E(K) → E(Kˢ)`, the transport of points along
  `K → Kˢ` (`WeierstrassCurve.basePointCoeff_eq_pointCoeffEquiv_mapAlong`).
* `WeierstrassCurve.basePointEquivInvariants`: the isomorphism `E(K) ≅ H⁰(G_K, E(Kˢ))`.
* `WeierstrassCurve.baseTorsionCoeff`: the inclusion `E(K)[m] → E(Kˢ)[m]`.
* `WeierstrassCurve.baseTorsionEquivInvariants`: the isomorphism `E(K)[m] ≅ H⁰(G_K, E(Kˢ)[m])`.

## Main results

* `WeierstrassCurve.PointCoeff.instContinuousSMul`,
  `WeierstrassCurve.TorsionCoeff.instContinuousSMul`: the coefficients are discrete modules.
* `WeierstrassCurve.finite_torsionCoeff`: `E(Kˢ)[m]` is finite for `W` elliptic and `m ≠ 0`.
* `WeierstrassCurve.pointGaloisAction_apply_eq_smul`: the action is
  `WeierstrassCurve.pointGaloisAction`, and
  `WeierstrassCurve.torsionByCongr_pointCoeffEquiv_symm_smul` its torsion counterpart
  `WeierstrassCurve.torsionGaloisAction`.
* `WeierstrassCurve.Affine.Point.map_map_separableClosure_val`: an automorphism of `K^{alg}` acts
  on the points of `E(Kˢ)` through its restriction to `Kˢ`.
* `WeierstrassCurve.natCard_torsionCoeff`: `E(Kˢ)[m]` has `m²` points for `W` elliptic and `m`
  invertible in `K`.
* `WeierstrassCurve.natCard_quotient_torsionCoeff`: so its quotient by a subgroup of order `m`
  has order `m`.
* `WeierstrassCurve.isAddKleinFour_torsionCoeff_two`: `E(Kˢ)[2]` is a Klein four-group for `W`
  elliptic and `2` invertible in `K`.
* `WeierstrassCurve.cast_pointCoeff_smul`, `WeierstrassCurve.cast_torsionCoeff_smul`: transport of
  the coefficients along an equality of curves, such as `(W⁄L)⁄M = W⁄M`, is `G_K`-equivariant.
* `WeierstrassCurve.mem_H0_pointCoeff_iff`: a point of `E(Kˢ)` fixed by `G_K` comes from `E(K)`,
  and `WeierstrassCurve.exists_baseTorsionCoeff_eq_of_forall_smul_eq` its torsion counterpart.

## Implementation notes

The construction follows the multiplicative coefficient modules of
`TauCeti/FieldTheory/GaloisCohomology/Coefficients.lean`: `WeierstrassCurve.PointCoeff`,
`WeierstrassCurve.kummerShortExact` and `WeierstrassCurve.basePointEquivInvariants` play the roles
of `TauCeti.UnitsCoeff`, `TauCeti.kummerShortExact` and `TauCeti.baseUnitsEquivInvariants` there.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VIII.2 and X.4.
-/

public section

noncomputable section

namespace WeierstrassCurve

open TauCeti TauCeti.ContCohomology

variable {K : Type*} [Field K] (W : WeierstrassCurve K)

/-! ### The points over the separable closure -/

/-- **The points of `W` over a separable closure `Kˢ` of `K`**, as the coefficient module of the
Galois cohomology of `W`. It is a type synonym for `ForcedDiscrete (W⁄Kˢ).toAffine.Point`, so that
the discrete topology is the one imposed by `TauCeti.ForcedDiscrete`, and the action of `G_K` lives
on it and not on the point type. -/
def PointCoeff : Type _ := ForcedDiscrete (W⁄(SeparableClosure K)).toAffine.Point

open scoped Classical in
instance : AddCommGroup W.PointCoeff :=
  inferInstanceAs (AddCommGroup (ForcedDiscrete (W⁄(SeparableClosure K)).toAffine.Point))

instance : TopologicalSpace W.PointCoeff :=
  inferInstanceAs (TopologicalSpace (ForcedDiscrete (W⁄(SeparableClosure K)).toAffine.Point))

instance : DiscreteTopology W.PointCoeff :=
  inferInstanceAs (DiscreteTopology (ForcedDiscrete (W⁄(SeparableClosure K)).toAffine.Point))

open scoped Classical in
/-- The identification of `W.PointCoeff` with the points of `W` over `Kˢ`. -/
def pointCoeffEquiv : (W⁄(SeparableClosure K)).toAffine.Point ≃+ W.PointCoeff :=
  ForcedDiscrete.addEquiv _

/-! ### The Galois action -/

open scoped Classical in
/-- **`G_K` acts on `E(Kˢ)`** through the coordinates, by Mathlib's point map along each
automorphism. -/
instance : SMul (AbsoluteGaloisGroup K) W.PointCoeff where
  smul σ P := W.pointCoeffEquiv (Affine.Point.map σ.toAlgHom (W.pointCoeffEquiv.symm P))

open scoped Classical in
/-- **The Galois action on `E(Kˢ)` is the point map** along the automorphism. -/
@[simp]
theorem pointCoeffEquiv_symm_smul (σ : AbsoluteGaloisGroup K) (P : W.PointCoeff) :
    W.pointCoeffEquiv.symm (σ • P) = Affine.Point.map σ.toAlgHom (W.pointCoeffEquiv.symm P) :=
  (rfl)

open scoped Classical in
/-- The Galois action on a point of `W⁄Kˢ`, read in `W.PointCoeff`. -/
@[simp]
theorem smul_pointCoeffEquiv (σ : AbsoluteGaloisGroup K)
    (P : (W⁄(SeparableClosure K)).toAffine.Point) :
    σ • W.pointCoeffEquiv P = W.pointCoeffEquiv (Affine.Point.map σ.toAlgHom P) :=
  (rfl)

open scoped Classical in
instance : DistribMulAction (AbsoluteGaloisGroup K) W.PointCoeff where
  one_smul P := by
    obtain ⟨P, rfl⟩ := W.pointCoeffEquiv.surjective P
    rw [smul_pointCoeffEquiv]
    congr 1
    -- The identity automorphism keeps both coordinates, by definition of the point map.
    rcases P with _ | ⟨x, y, h⟩ <;> rfl
  mul_smul σ τ P := by
    obtain ⟨P, rfl⟩ := W.pointCoeffEquiv.surjective P
    rw [smul_pointCoeffEquiv, smul_pointCoeffEquiv, smul_pointCoeffEquiv, Affine.Point.map_map]
    rfl
  smul_zero σ := by
    rw [← W.pointCoeffEquiv.map_zero, smul_pointCoeffEquiv, map_zero]
  smul_add σ P Q := by
    obtain ⟨P, rfl⟩ := W.pointCoeffEquiv.surjective P
    obtain ⟨Q, rfl⟩ := W.pointCoeffEquiv.surjective Q
    rw [← map_add, smul_pointCoeffEquiv, smul_pointCoeffEquiv, smul_pointCoeffEquiv, map_add,
      map_add]

open scoped Classical in
/-- **The action is `WeierstrassCurve.pointGaloisAction`**, read in `W.PointCoeff`. -/
theorem pointGaloisAction_apply_eq_smul (σ : AbsoluteGaloisGroup K)
    (P : (W⁄(SeparableClosure K)).toAffine.Point) :
    Multiplicative.toAdd (W.pointGaloisAction σ) P =
      W.pointCoeffEquiv.symm (σ • W.pointCoeffEquiv P) := by
  rw [pointGaloisAction_apply, pointCoeffEquiv_symm_smul, AddEquiv.symm_apply_apply]

open scoped Classical in
variable {W} in
/-- **Restriction to `Kˢ` commutes with the point map into `K^{alg}`.** An automorphism `σ` of
`K^{alg}` acts on the image in `E(K^{alg})` of a point of `E(Kˢ)` as its restriction to `Kˢ` acts
on that point. -/
theorem Affine.Point.map_map_separableClosure_val (σ : Gal(AlgebraicClosure K/K))
    (Q : (W⁄(SeparableClosure K)).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (Affine.Point.map (separableClosure K (AlgebraicClosure K)).val Q) =
      Affine.Point.map (separableClosure K (AlgebraicClosure K)).val
        (Affine.Point.map (absoluteGaloisGroupRestrictEquiv K σ).toAlgHom Q) := by
  have h : σ.toAlgHom.comp (separableClosure K (AlgebraicClosure K)).val =
      (separableClosure K (AlgebraicClosure K)).val.comp
        (absoluteGaloisGroupRestrictEquiv K σ).toAlgHom :=
    AlgHom.ext fun x ↦ (coe_absoluteGaloisGroupRestrictEquiv_apply K σ x).symm
  rw [Affine.Point.map_map, h, ← Affine.Point.map_map]

open scoped Classical in
/-- **`E(Kˢ)` is a discrete `G_K`-module**: the stabilizer of an affine point contains the
stabilizers of its two coordinates, which are open because `Kˢ` is algebraic over `K`. -/
instance PointCoeff.instContinuousSMul :
    ContinuousSMul (AbsoluteGaloisGroup K) W.PointCoeff := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun P => ?_
  obtain ⟨P, rfl⟩ := W.pointCoeffEquiv.surjective P
  rcases P with _ | ⟨x, y, h⟩
  · convert isOpen_univ
    ext σ
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_univ, iff_true]
    rw [← Affine.Point.zero_def, map_zero, smul_zero]
  · refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer _ x ⊓ MulAction.stabilizer _ y)
      (fun σ hσ => ?_) ?_
    · rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff] at hσ
      rw [MulAction.mem_stabilizer_iff, smul_pointCoeffEquiv, Affine.Point.map_some]
      congr 1
      simp only [Affine.Point.some.injEq]
      exact ⟨hσ.1, hσ.2⟩
    · rw [Subgroup.coe_inf]
      exact (stabilizer_isOpen_of_isIntegral x).inter (stabilizer_isOpen_of_isIntegral y)

/-! ### The `m`-torsion -/

/-- **The `m`-torsion `E(Kˢ)[m]` of `W`**, as a coefficient module of the Galois cohomology of
`W`. Its topology is the subspace topology, which is discrete. -/
abbrev TorsionCoeff (m : ℕ) : Type _ := AddSubgroup.torsionBy W.PointCoeff m

variable {W} in
/-- The Galois action commutes with multiplication by `m`, so it preserves `E(Kˢ)[m]`. -/
theorem smul_mem_torsionCoeff {m : ℕ} (σ : AbsoluteGaloisGroup K) {P : W.PointCoeff}
    (hP : P ∈ AddSubgroup.torsionBy W.PointCoeff m) :
    σ • P ∈ AddSubgroup.torsionBy W.PointCoeff m := by
  rw [AddSubgroup.torsionBy.nsmul_iff] at hP ⊢
  rw [← smul_comm, hP, smul_zero]

instance (m : ℕ) : DistribMulAction (AbsoluteGaloisGroup K) (W.TorsionCoeff m) :=
  (AddSubgroup.torsionBy W.PointCoeff m).restrictDistribMulAction fun σ _ => smul_mem_torsionCoeff σ

/-- The Galois action on `E(Kˢ)[m]` is the action on `E(Kˢ)`. -/
@[simp]
theorem coe_smul_torsionCoeff {m : ℕ} (σ : AbsoluteGaloisGroup K) (P : W.TorsionCoeff m) :
    ((σ • P : W.TorsionCoeff m) : W.PointCoeff) = σ • (P : W.PointCoeff) :=
  AddSubgroup.restrictDistribMulAction_coe_smul _ (fun σ _ => smul_mem_torsionCoeff σ) σ P

/-- **`E(Kˢ)[m]` is a discrete `G_K`-module**: the restriction of the continuous action on
`E(Kˢ)` to a stable subgroup is continuous. -/
instance TorsionCoeff.instContinuousSMul (m : ℕ) :
    ContinuousSMul (AbsoluteGaloisGroup K) (W.TorsionCoeff m) :=
  AddSubgroup.restrictDistribMulAction_continuousSMul _ fun σ _ => smul_mem_torsionCoeff σ

open scoped Classical in
/-- **The action on `E(Kˢ)[m]` is `WeierstrassCurve.torsionGaloisAction`**, read through the
identification `WeierstrassCurve.pointCoeffEquiv` of `E(Kˢ)` with the points of `W⁄Kˢ`. -/
theorem torsionByCongr_pointCoeffEquiv_symm_smul {m : ℕ} (σ : AbsoluteGaloisGroup K)
    (P : W.TorsionCoeff m) :
    (AddEquiv.torsionByCongr W.pointCoeffEquiv m).symm (σ • P) =
      Multiplicative.toAdd (W.torsionGaloisAction m σ)
        ((AddEquiv.torsionByCongr W.pointCoeffEquiv m).symm P) := by
  apply Subtype.ext
  rw [torsionGaloisAction_apply_coe, pointGaloisAction_apply]
  simp

open scoped Classical in
/-- For `W` elliptic and `m ≠ 0`, the `m`-torsion `E(Kˢ)[m]` of `W` over the separable closure is
finite. -/
instance finite_torsionCoeff [W.IsElliptic] (m : ℕ) [NeZero m] : Finite (W.TorsionCoeff m) :=
  have := (W⁄(SeparableClosure K)).finite_torsionBy (Int.natCast_ne_zero.2 (NeZero.ne m))
  .of_equiv _ (AddEquiv.torsionByCongr W.pointCoeffEquiv m).toEquiv

/-- The inclusion `E(Kˢ)[m] → E(Kˢ)`, as a `G_K`-equivariant homomorphism. -/
def torsionCoeffIncl (m : ℕ) : W.TorsionCoeff m →+[AbsoluteGaloisGroup K] W.PointCoeff where
  toFun := Subtype.val
  map_smul' _ _ := (rfl)
  map_zero' := (rfl)
  map_add' _ _ := (rfl)

@[simp]
theorem torsionCoeffIncl_apply {m : ℕ} (P : W.TorsionCoeff m) :
    W.torsionCoeffIncl m P = (P : W.PointCoeff) :=
  (rfl)

open scoped Classical in
/-- **`E(Kˢ)[m]` has `m²` points** when `W` is elliptic and `m` is invertible in `K`. -/
theorem natCard_torsionCoeff [W.IsElliptic] {m : ℕ} (hm : IsUnit (m : K)) :
    Nat.card (W.TorsionCoeff m) = m ^ 2 := by
  have hm' : (((m : ℕ) : ℤ) : SeparableClosure K) ≠ 0 := by
    rw [Int.cast_natCast]
    exact hm.natCast_ne_zero_of_algebra
  rw [Nat.card_congr (AddEquiv.torsionByCongr W.pointCoeffEquiv.symm _).toEquiv]
  -- `W.PointCoeff` carries the group law for one choice of decidable equality on `Kˢ`, and
  -- `natCard_torsionBy` is stated for another; the two choices agree.
  have hI : (fun a b ↦ Subtype.instDecidableEq a b : DecidableEq (SeparableClosure K)) =
      fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rw [hI, WeierstrassCurve.natCard_torsionBy (W.baseChange (SeparableClosure K)) hm',
    Int.natAbs_natCast]

/-- **The quotient of `E(Kˢ)[n]` by a subgroup of order `n` has order `n`**, for `W` elliptic and
`n` invertible in `K`, since `E(Kˢ)[n]` has `n²` points. -/
theorem natCard_quotient_torsionCoeff [W.IsElliptic] {n : ℕ} (C : AddSubgroup (W.TorsionCoeff n))
    (hn : IsUnit (n : K)) (hCn : Nat.card C = n) : Nat.card (W.TorsionCoeff n ⧸ C) = n := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
  have h := C.card_eq_card_quotient_mul_card_addSubgroup
  rw [W.natCard_torsionCoeff hn, hCn, sq] at h
  exact (Nat.eq_of_mul_eq_mul_right hn0 h).symm

/-- **`E(Kˢ)[2]` is a Klein four-group** when `W` is elliptic and `2` is invertible in `K`: it has
`2² = 4` points, each killed by `2`. -/
theorem isAddKleinFour_torsionCoeff_two [W.IsElliptic] (h2 : IsUnit ((2 : ℕ) : K)) :
    IsAddKleinFour (W.TorsionCoeff 2) :=
  letI := AddSubgroup.torsionBy.zmodModule (A := W.PointCoeff) (n := 2)
  TauCeti.isAddKleinFour_of_natCard_eq_four (natCard_torsionCoeff W h2)

/-! ### Transport along an equality of curves -/

section Cast

variable {V V' : WeierstrassCurve K} (h : V = V')

/-- Transport of `E(Kˢ)` along an equality of Weierstrass curves is `G_K`-equivariant. -/
theorem cast_pointCoeff_smul (σ : AbsoluteGaloisGroup K) (P : V.PointCoeff) :
    AddEquiv.cast (M := PointCoeff) h (σ • P) = σ • AddEquiv.cast (M := PointCoeff) h P := by
  subst h
  rfl

open scoped Classical in
/-- Transport of `E(Kˢ)` along an equality of Weierstrass curves keeps the coordinates of an affine
point. -/
theorem cast_pointCoeffEquiv_some {x y : SeparableClosure K}
    (hns : (V⁄(SeparableClosure K)).toAffine.Nonsingular x y) :
    AddEquiv.cast (M := PointCoeff) h (V.pointCoeffEquiv (.some x y hns)) =
      V'.pointCoeffEquiv (.some x y (h ▸ hns)) := by
  subst h
  rfl

/-- Transport of `E(Kˢ)[m]` along an equality of Weierstrass curves is the transport of the
underlying point of `E(Kˢ)`. -/
theorem coe_cast_torsionCoeff {m : ℕ} (P : V.TorsionCoeff m) :
    ((AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.TorsionCoeff m) h P :
        V'.TorsionCoeff m) : V'.PointCoeff) =
      AddEquiv.cast (M := PointCoeff) h (P : V.PointCoeff) := by
  subst h
  rfl

/-- Transport of `E(Kˢ)[m]` along an equality of Weierstrass curves is `G_K`-equivariant. -/
theorem cast_torsionCoeff_smul {m : ℕ} (σ : AbsoluteGaloisGroup K) (P : V.TorsionCoeff m) :
    AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.TorsionCoeff m) h (σ • P) =
      σ • AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.TorsionCoeff m) h P := by
  subst h
  rfl

end Cast

/-! ### The Kummer sequence -/

/-- **The Kummer sequence** `0 → E(Kˢ)[m] → E(Kˢ) → E(Kˢ) → 0` of `W`, for `W` elliptic and `m`
invertible in `K`. Exactness on the right is the divisibility of `E(Kˢ)` by `m`. -/
def kummerShortExact [W.IsElliptic] (m : ℕ) (hm : IsUnit (m : K)) :
    DiscreteShortExact (AbsoluteGaloisGroup K) (W.TorsionCoeff m) W.PointCoeff W.PointCoeff where
  incl := (AddSubgroup.torsionBy W.PointCoeff m).subtype
  proj := nsmulAddMonoidHom m
  incl_equivariant _ _ := (rfl)
  proj_equivariant σ P := smul_comm m σ P
  incl_injective := Subtype.val_injective
  proj_surjective P := by
    classical
    obtain ⟨Q, hQ⟩ := Affine.nsmul_surjective (W⁄(SeparableClosure K)).toAffine
      hm.natCast_ne_zero_of_algebra
      (W.pointCoeffEquiv.symm P)
    refine ⟨W.pointCoeffEquiv Q, ?_⟩
    rw [nsmulAddMonoidHom_apply, ← map_nsmul]
    exact (congrArg W.pointCoeffEquiv hQ).trans (W.pointCoeffEquiv.apply_symm_apply P)
  exact P := by
    rw [nsmulAddMonoidHom_apply, ← AddSubgroup.torsionBy.nsmul_iff]
    exact ⟨fun hP => ⟨⟨P, hP⟩, rfl⟩, fun ⟨Q, hQ⟩ => hQ ▸ Q.property⟩

@[simp]
theorem kummerShortExact_incl [W.IsElliptic] (m : ℕ) (hm : IsUnit (m : K)) :
    (W.kummerShortExact m hm).incl = (AddSubgroup.torsionBy W.PointCoeff m).subtype :=
  (rfl)

@[simp]
theorem kummerShortExact_proj [W.IsElliptic] (m : ℕ) (hm : IsUnit (m : K)) :
    (W.kummerShortExact m hm).proj = nsmulAddMonoidHom m :=
  (rfl)

/-- The equivariant inclusion of the Kummer sequence is `WeierstrassCurve.torsionCoeffIncl`. -/
@[simp]
theorem kummerShortExact_inclDistribMulActionHom [W.IsElliptic] (m : ℕ) (hm : IsUnit (m : K)) :
    (W.kummerShortExact m hm).inclDistribMulActionHom = W.torsionCoeffIncl m := by
  ext P
  rw [DiscreteShortExact.inclDistribMulActionHom_apply, kummerShortExact_incl,
    torsionCoeffIncl_apply, AddSubgroup.coe_subtype]

/-! ### The invariants of `E(Kˢ)` -/

variable [DecidableEq K]

open scoped Classical in
/-- **The inclusion `E(K) → E(Kˢ)`**, induced by the inclusion of `K` into `Kˢ`. -/
def basePointCoeff : W.toAffine.Point →+ W.PointCoeff :=
  W.pointCoeffEquiv.toAddMonoidHom.comp <|
    (Affine.Point.map (W' := W.toAffine) (Algebra.ofId K (SeparableClosure K))).comp
      (Affine.Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom

open scoped Classical in
/-- The inclusion `E(K) → E(Kˢ)` keeps the coordinates of an affine point. -/
@[simp]
theorem basePointCoeff_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    W.basePointCoeff (.some x y h) =
      W.pointCoeffEquiv (.some (algebraMap K (SeparableClosure K) x)
        (algebraMap K (SeparableClosure K) y)
        ((W.toAffine.baseChange_nonsingular (Algebra.ofId K (SeparableClosure K)).injective
          x y).2 h)) := by
  simp only [basePointCoeff, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    Affine.Point.equivBaseChangeSelf_some, Affine.Point.map_some]
  rfl

open scoped Classical in
/-- **The inclusion `E(K) → E(Kˢ)` is the transport of points along `algebraMap K Kˢ`**
(`WeierstrassCurve.Affine.Point.mapAlong`), read in `W.PointCoeff`. -/
theorem basePointCoeff_eq_pointCoeffEquiv_mapAlong (P : W.toAffine.Point) :
    W.basePointCoeff P = W.pointCoeffEquiv (P.mapAlong (algebraMap K (SeparableClosure K))
      (algebraMap K (SeparableClosure K)).injective) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, Affine.Point.mapAlong_zero]
    exact (map_zero W.pointCoeffEquiv).symm
  -- `W⁄Kˢ` and `W.map (algebraMap K Kˢ)` are identified only at default transparency, so the
  -- affine case is closed by `exact` rather than by rewriting
  · exact (W.basePointCoeff_some h).trans
      (congrArg W.pointCoeffEquiv (Affine.Point.mapAlong_some _ _ h).symm)

open scoped Classical in
/-- **The inclusion `E(K) → E(Kˢ)` is the base change of points along `K → Kˢ`**
(`WeierstrassCurve.Affine.Point.baseChange`), after reading `E(K)` as the points of `W⁄K`
(`WeierstrassCurve.Affine.Point.equivBaseChangeSelf`), in `W.PointCoeff`. -/
theorem basePointCoeff_eq_pointCoeffEquiv_baseChange (P : W.toAffine.Point) :
    W.basePointCoeff P = W.pointCoeffEquiv (Affine.Point.baseChange K (SeparableClosure K)
      (Affine.Point.equivBaseChangeSelf W.toAffine P)) := by
  rw [basePointCoeff, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]

/-- The inclusion `E(K) → E(Kˢ)` is injective. -/
theorem basePointCoeff_injective : Function.Injective W.basePointCoeff := by
  classical
  exact W.pointCoeffEquiv.injective.comp <| (Affine.Point.map_injective _).comp
    (Affine.Point.equivBaseChangeSelf W.toAffine).injective

/-- **A point of `E(K)` is fixed by `G_K`** after mapping into `E(Kˢ)`. -/
theorem smul_basePointCoeff (σ : AbsoluteGaloisGroup K) (P : W.toAffine.Point) :
    σ • W.basePointCoeff P = W.basePointCoeff P := by
  classical
  rw [basePointCoeff, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, smul_pointCoeffEquiv,
    AddMonoidHom.comp_apply, Affine.Point.map_map]
  rw [Subsingleton.elim (σ.toAlgHom.comp (Algebra.ofId K (SeparableClosure K)))
    (Algebra.ofId K (SeparableClosure K))]

/-- **The inclusion `E(K)[m] → E(Kˢ)[m]`**, the restriction of `WeierstrassCurve.basePointCoeff`
to the `m`-torsion. -/
def baseTorsionCoeff (m : ℕ) :
    AddSubgroup.torsionBy W.toAffine.Point m →+ W.TorsionCoeff m :=
  (W.basePointCoeff.comp (AddSubgroup.torsionBy W.toAffine.Point m).subtype).codRestrict _
    fun T => by
      rw [AddSubgroup.torsionBy.nsmul_iff, AddMonoidHom.comp_apply, ← map_nsmul,
        AddSubgroup.coe_subtype, AddSubgroup.torsionBy.nsmul_iff.1 T.property, map_zero]

@[simp]
theorem coe_baseTorsionCoeff {m : ℕ} (T : AddSubgroup.torsionBy W.toAffine.Point m) :
    (W.baseTorsionCoeff m T : W.PointCoeff) = W.basePointCoeff T :=
  (rfl)

open scoped Classical in
/-- The inclusion of rational torsion agrees with transport along the base-field embedding. -/
theorem torsionByCongr_symm_baseTorsionCoeff (m : ℕ)
    (P : AddSubgroup.torsionBy W.toAffine.Point m) :
    (AddEquiv.torsionByCongr W.pointCoeffEquiv m).symm (W.baseTorsionCoeff m P) =
      W.torsionMapAlong (algebraMap K (SeparableClosure K)) m P := by
  apply Subtype.ext
  simp only [AddEquiv.torsionByCongr_symm_apply_coe, WeierstrassCurve.coe_baseTorsionCoeff,
    WeierstrassCurve.coe_torsionMapAlong_apply,
    WeierstrassCurve.basePointCoeff_eq_pointCoeffEquiv_mapAlong]
  -- `mapAlong` targets `W.map`, whereas the coefficient equivalence uses `W⁄Kˢ`.
  exact W.pointCoeffEquiv.symm_apply_apply _

/-- **A point of `E(K)[m]` is fixed by `G_K`** after mapping into `E(Kˢ)[m]`. -/
@[simp]
theorem smul_baseTorsionCoeff {m : ℕ} (σ : AbsoluteGaloisGroup K)
    (T : AddSubgroup.torsionBy W.toAffine.Point m) :
    σ • W.baseTorsionCoeff m T = W.baseTorsionCoeff m T :=
  Subtype.ext (by rw [coe_smul_torsionCoeff, coe_baseTorsionCoeff, smul_basePointCoeff])

/-- The inclusion `E(K)[m] → E(Kˢ)[m]` is injective. -/
theorem baseTorsionCoeff_injective (m : ℕ) : Function.Injective (W.baseTorsionCoeff m) :=
  fun _ _ h => Subtype.ext (W.basePointCoeff_injective (congrArg Subtype.val h))

/-- **A point of `E(Kˢ)` fixed by the whole Galois group comes from `E(K)`.** This is Galois
descent for points, `WeierstrassCurve.Affine.Point.mem_range_baseChange_iff_fixed`, for the
separable closure. -/
theorem mem_H0_pointCoeff_iff {P : W.PointCoeff} :
    P ∈ H0 (AbsoluteGaloisGroup K) W.PointCoeff ↔
      ∃ Q : W.toAffine.Point, W.basePointCoeff Q = P := by
  classical
  obtain ⟨P, rfl⟩ := W.pointCoeffEquiv.surjective P
  simp only [FixedPoints.mem_addSubgroup, smul_pointCoeffEquiv,
    basePointCoeff_eq_pointCoeffEquiv_baseChange, W.pointCoeffEquiv.injective.eq_iff,
    ← Affine.Point.mem_range_baseChange_iff_fixed, Set.mem_range]
  exact (Affine.Point.equivBaseChangeSelf W.toAffine).surjective.exists

/-- **A point of `E(Kˢ)[m]` fixed by the whole Galois group comes from `E(K)[m]`**, the torsion
counterpart of `WeierstrassCurve.mem_H0_pointCoeff_iff`. -/
theorem exists_baseTorsionCoeff_eq_of_forall_smul_eq {m : ℕ} {Q : W.TorsionCoeff m}
    (h : ∀ σ : AbsoluteGaloisGroup K, σ • Q = Q) :
    ∃ T : AddSubgroup.torsionBy W.toAffine.Point m, W.baseTorsionCoeff m T = Q := by
  obtain ⟨T, hT⟩ := W.mem_H0_pointCoeff_iff.1 <| (FixedPoints.mem_addSubgroup _ _ _).2
    fun σ => by simpa using congrArg Subtype.val (h σ)
  refine ⟨⟨T, AddSubgroup.torsionBy.nsmul_iff.2 (W.basePointCoeff_injective ?_)⟩,
    Subtype.ext (by rw [coe_baseTorsionCoeff, hT])⟩
  rw [map_nsmul, hT, map_zero, AddSubgroup.torsionBy.nsmul_iff.1 Q.property]

/-- **The invariants of `E(Kˢ)` are the points of `E(K)`**, that is `H⁰(G_K, E(Kˢ)) ≅ E(K)`. The
two sides are different Lean types, so this canonical isomorphism, and not an equality, is what a
cohomological construction starting from `E(K)` goes through, the Kummer map among them. -/
def basePointEquivInvariants : W.toAffine.Point ≃+ H0 (AbsoluteGaloisGroup K) W.PointCoeff :=
  AddEquiv.ofBijective
    (W.basePointCoeff.codRestrict _ fun P => W.mem_H0_pointCoeff_iff.2 ⟨P, rfl⟩)
    ⟨fun P Q h => W.basePointCoeff_injective (congrArg Subtype.val h), fun P => by
      obtain ⟨Q, hQ⟩ := W.mem_H0_pointCoeff_iff.1 P.property
      exact ⟨Q, Subtype.ext hQ⟩⟩

@[simp]
theorem coe_basePointEquivInvariants (P : W.toAffine.Point) :
    (W.basePointEquivInvariants P : W.PointCoeff) = W.basePointCoeff P :=
  (rfl)

/-- **The invariants of `E(Kˢ)[m]` are the points of `E(K)[m]`**: `E(K)[m] ≃+ H⁰(G_K, E(Kˢ)[m])`. -/
def baseTorsionEquivInvariants (m : ℕ) :
    AddSubgroup.torsionBy W.toAffine.Point m ≃+ H0 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) :=
  AddEquiv.ofBijective
    ((W.baseTorsionCoeff m).codRestrict _ fun T =>
      (FixedPoints.mem_addSubgroup _ _ _).2 fun σ => W.smul_baseTorsionCoeff σ T)
    ⟨fun _ _ h => W.baseTorsionCoeff_injective m (congrArg Subtype.val h), fun Q => by
      obtain ⟨T, hT⟩ := W.exists_baseTorsionCoeff_eq_of_forall_smul_eq
        ((FixedPoints.mem_addSubgroup _ _ _).1 Q.property)
      exact ⟨T, Subtype.ext hT⟩⟩

@[simp]
theorem coe_baseTorsionEquivInvariants (m : ℕ) (T : AddSubgroup.torsionBy W.toAffine.Point m) :
    (W.baseTorsionEquivInvariants m T : W.TorsionCoeff m) = W.baseTorsionCoeff m T :=
  (rfl)

end WeierstrassCurve
