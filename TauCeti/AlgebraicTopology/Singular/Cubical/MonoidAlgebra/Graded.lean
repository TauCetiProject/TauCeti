/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Basic
public import Mathlib.Algebra.DirectSum.Algebra

/-!
# The graded algebra of normalized cubical chains of a topological monoid

For a topological monoid `G`, the Pontryagin product of
`TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Basic` makes the family
`n ↦ C^□_n(G; R)` of normalized cubical chains a graded `R`-algebra, in the sense of Mathlib's
`DirectSum.GAlgebra`: the product of a `p`-chain and a `q`-chain is a `(p + q)`-chain, the unit
is the `0`-cube at `1`, and the scalars act through `r ↦ r • 1`.  The strict associativity and
unit laws hold up to the reindexings of `NormalizedCubicalChain.cast`, which are the equalities of
graded components `HEq` required by `GradedMonoid.GMonoid`.

Hence `⨁ n : ℕ, C^□_n(G; R)` is an `R`-algebra, `TauCeti.normalizedCubicalChainAlgebra G R`, in
which the product of homogeneous elements is their Pontryagin product (`DirectSum.of_mul_of` and
`NormalizedCubicalChain.gMul_mul`), with unit the `0`-cube at `1`
(`NormalizedCubicalChain.gOne_one`).

## Main definitions

* `TauCeti.cubicalChainLof G R n`: the inclusion of the `n`-chains, with `cubicalChainLof_mul` and
  `cubicalChainLof_one`.
* `TauCeti.cubicalChainPoint G R g`: the point chain `[g]`, with `cubicalChainPoint_one` and
  `cubicalChainPoint_mul`.
* `TauCeti.normalizedCubicalChainAlgebra G R`: the graded algebra `⨁ n, C^□_n(G; R)`.
* `TauCeti.NormalizedCubicalChain.gMonoid`, `.gRing`, `.gAlgebra`: the graded structures.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
-/

public section

noncomputable section

open DirectSum

namespace TauCeti

namespace NormalizedCubicalChain

variable {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] {R : Type*} [CommRing R]

variable (G R) in
/-- The unit of the graded structure. -/
instance gOne : GradedMonoid.GOne fun n : ℕ ↦ NormalizedCubicalChain G R n where
  one := one G R

variable (G R) in
/-- The multiplication of the graded structure. -/
instance gMul : GradedMonoid.GMul fun n : ℕ ↦ NormalizedCubicalChain G R n where
  mul := fun {p q} a b ↦ mul G R p q a b

omit [ContinuousMul G] in
/-- The unit of the graded structure is the `0`-cube at `1`. -/
@[simp]
theorem gOne_one : (GradedMonoid.GOne.one : NormalizedCubicalChain G R 0) = one G R :=
  (rfl)

/-- The multiplication of the graded structure is the Pontryagin product. -/
@[simp]
theorem gMul_mul {p q : ℕ} (a : NormalizedCubicalChain G R p) (b : NormalizedCubicalChain G R q) :
    GradedMonoid.GMul.mul a b = mul G R p q a b :=
  (rfl)

variable (G R) in
/-- The Pontryagin product makes the normalized cubical chains a graded monoid. -/
instance gMonoid : GradedMonoid.GMonoid fun n : ℕ ↦ NormalizedCubicalChain G R n where
  one_mul := fun ⟨n, b⟩ ↦
    Sigma.ext (Nat.zero_add n) (heq_of_cast_eq (Nat.zero_add n) (one_mul b))
  mul_one := fun ⟨n, a⟩ ↦
    Sigma.ext (Nat.add_zero n) (heq_of_cast_eq (Nat.add_zero n) (mul_one a))
  mul_assoc := fun ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩ ↦
    Sigma.ext (Nat.add_assoc p q r) (heq_of_cast_eq (Nat.add_assoc p q r) (mul_assoc a b c))

variable (G R) in
/-- The Pontryagin product makes the normalized cubical chains a graded ring. -/
instance gRing : DirectSum.GRing fun n : ℕ ↦ NormalizedCubicalChain G R n where
  mul_zero := fun {_ _} a ↦ map_zero (mul G R _ _ a)
  zero_mul := fun {_ _} b ↦ LinearMap.map_zero₂ (mul G R _ _) b
  mul_add := fun {_ _} a b c ↦ map_add (mul G R _ _ a) b c
  add_mul := fun {_ _} a b c ↦ LinearMap.map_add₂ (mul G R _ _) a b c
  natCast := fun n ↦ n • one G R
  natCast_zero := zero_nsmul _
  natCast_succ := fun n ↦ succ_nsmul _ n
  intCast := fun n ↦ n • one G R
  intCast_ofNat := fun n ↦ natCast_zsmul _ n
  intCast_negSucc_ofNat := fun n ↦ negSucc_zsmul _ n

theorem mul_zero_smul_one {q : ℕ} (r : R) (b : NormalizedCubicalChain G R q) :
    cast R (Nat.zero_add q) (mul G R 0 q (r • one G R) b) = r • b := by
  rw [LinearMap.map_smul₂, map_smul, one_mul]

theorem mul_smul_one_zero {p : ℕ} (r : R) (a : NormalizedCubicalChain G R p) :
    cast R (Nat.add_zero p) (mul G R p 0 a (r • one G R)) = r • a := by
  rw [map_smul, map_smul, mul_one]

variable (G R) in
/-- The graded semiring structure underlying `gRing`. -/
instance gSemiring : DirectSum.GSemiring fun n : ℕ ↦ NormalizedCubicalChain G R n :=
  (gRing G R).toGSemiring

variable (G R) in
/-- The graded nonunital nonassociative semiring structure underlying `gRing`. -/
instance gNonUnitalNonAssocSemiring :
    DirectSum.GNonUnitalNonAssocSemiring fun n : ℕ ↦ NormalizedCubicalChain G R n :=
  (gRing G R).toGSemiring.toGNonUnitalNonAssocSemiring

variable (G R) in
/-- Scalar multiples of the unit make the normalized cubical chains a graded `R`-algebra. -/
instance gAlgebra : DirectSum.GAlgebra R fun n : ℕ ↦ NormalizedCubicalChain G R n where
  toFun := (LinearMap.toSpanSingleton R _ (one G R)).toAddMonoidHom
  map_one := one_smul R (one G R)
  map_mul r s := by
    refine congrArg (GradedMonoid.mk 0) ?_
    simp only [gMul_mul, LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
    have h1 : mul G R 0 0 (one G R) (one G R) = one G R := mul_one_eq_self (one G R)
    rw [LinearMap.map_smul₂, map_smul, h1, mul_smul]
  commutes r := fun ⟨n, b⟩ ↦
    Sigma.ext ((Nat.zero_add n).trans (Nat.add_zero n).symm)
      ((heq_of_cast_eq (Nat.zero_add n) (mul_zero_smul_one r b)).trans
        (heq_of_cast_eq (Nat.add_zero n) (mul_smul_one_zero r b)).symm)
  smul_def r := fun ⟨n, b⟩ ↦
    Sigma.ext (Nat.zero_add n).symm
      (heq_of_cast_eq (Nat.zero_add n) (mul_zero_smul_one r b)).symm

end NormalizedCubicalChain

section Space

variable (G : Type*) [TopologicalSpace G] (R : Type*) [CommRing R]

/-- The direct sum `⨁ n, C^□_n(G; R)` of the normalized cubical chains of a space.  When `G` is a
topological monoid it is the **graded algebra of normalized cubical chains**, with the Pontryagin
product. -/
abbrev normalizedCubicalChainAlgebra : Type _ := ⨁ n : ℕ, NormalizedCubicalChain G R n

/-- The additive group structure of the direct sum of the normalized cubical chains.  It is
supplied explicitly because instance search does not find the additive group structures of the
summands under the binder. -/
instance : AddCommGroup (normalizedCubicalChainAlgebra G R) :=
  @DirectSum.instAddCommGroup ℕ (fun n ↦ NormalizedCubicalChain G R n) fun _ ↦ inferInstance

/-- The inclusion of the chains of dimension `n` into the direct sum. -/
abbrev cubicalChainLof (n : ℕ) :
    NormalizedCubicalChain G R n →ₗ[R] normalizedCubicalChainAlgebra G R :=
  DirectSum.lof R ℕ (fun n ↦ NormalizedCubicalChain G R n) n

/-- Reindexing a chain does not change its image in the direct sum. -/
theorem cubicalChainLof_cast {n m : ℕ} (h : n = m) (x : NormalizedCubicalChain G R n) :
    cubicalChainLof G R m (NormalizedCubicalChain.cast R h x) = cubicalChainLof G R n x := by
  subst h
  rw [NormalizedCubicalChain.cast_rfl]

/-- The **point chain** `[g]` of a point `g`: the `0`-chain of the singular point at `g`, in
`⨁ n, C^□_n(G; R)`. -/
def cubicalChainPoint (g : G) : normalizedCubicalChainAlgebra G R :=
  cubicalChainLof G R 0 (NormalizedCubicalChain.ofCube G R (SingularCube.point g))

variable {G R} in
/-- Unfold `TauCeti.cubicalChainPoint`. -/
theorem cubicalChainPoint_def (g : G) :
    cubicalChainPoint G R g =
      cubicalChainLof G R 0 (NormalizedCubicalChain.ofCube G R (SingularCube.point g)) :=
  (rfl)

end Space

variable (G : Type*) [Monoid G] [TopologicalSpace G] [ContinuousMul G] (R : Type*) [CommRing R]

/-- The ring structure of the graded algebra of normalized cubical chains. -/
instance : Ring (normalizedCubicalChainAlgebra G R) :=
  DirectSum.ring (fun n : ℕ ↦ NormalizedCubicalChain G R n)

/-- Scalars of `R` pass out of the left factor of a product. Instance search does not identify the
module scalar action of the direct sum with the scalar action of `DirectSum.instAlgebra`, so this
is not found from `IsScalarTower.right`; it is `Algebra.smul_mul_assoc`. -/
instance :
    IsScalarTower R (normalizedCubicalChainAlgebra G R) (normalizedCubicalChainAlgebra G R) :=
  ⟨fun r p q ↦ Algebra.smul_mul_assoc r p q⟩

/-- Scalars of `R` pass out of the right factor of a product. As for the `IsScalarTower` instance,
this is not found from `Algebra.to_smulCommClass`; it is `Algebra.mul_smul_comm`. -/
instance :
    SMulCommClass R (normalizedCubicalChainAlgebra G R) (normalizedCubicalChainAlgebra G R) :=
  ⟨fun r p q ↦ (Algebra.mul_smul_comm r p q).symm⟩

/-- The product of homogeneous chains in the graded algebra is their Pontryagin product. -/
theorem cubicalChainLof_mul {p q : ℕ} (a : NormalizedCubicalChain G R p)
    (b : NormalizedCubicalChain G R q) :
    cubicalChainLof G R p a * cubicalChainLof G R q b =
      cubicalChainLof G R (p + q) (NormalizedCubicalChain.mul G R p q a b) := by
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of,
    NormalizedCubicalChain.gMul_mul]

variable {G R} in
/-- The component of dimension `j + p` of the product of an element of the algebra of cubical
chains with a chain `y` of dimension `p` is the Pontryagin product of its component of dimension
`j` with `y`. -/
@[simp]
theorem mul_cubicalChainLof_apply_add (z : normalizedCubicalChainAlgebra G R) {p : ℕ}
    (y : NormalizedCubicalChain G R p) (j : ℕ) :
    (z * cubicalChainLof G R p y) (j + p) = NormalizedCubicalChain.mul G R j p (z j) y := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of n c =>
    have hm := cubicalChainLof_mul (G := G) (R := R) c y
    simp only [DirectSum.lof_eq_of] at hm
    simp only [DirectSum.lof_eq_of, hm]
    rcases eq_or_ne j n with rfl | hjn
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega : j + p ≠ n + p), DirectSum.of_eq_of_ne _ _ _ hjn,
        map_zero, LinearMap.zero_apply]
  | add z z' hz hz' => simp [add_mul, hz, hz']

omit [ContinuousMul G] in
/-- The `0`-chain of the unit is the unit of the graded algebra. -/
theorem cubicalChainLof_one : cubicalChainLof G R 0 (NormalizedCubicalChain.one G R) = 1 := by
  rw [← NormalizedCubicalChain.gOne_one, DirectSum.lof_eq_of, DirectSum.one_def]

variable {G R}

omit [ContinuousMul G] in
/-- The point chain of the unit is the unit of the graded algebra. -/
@[simp]
theorem cubicalChainPoint_one : cubicalChainPoint G R 1 = 1 := by
  rw [cubicalChainPoint_def, ← NormalizedCubicalChain.one_def, cubicalChainLof_one]

/-- The point chain of a product is the Pontryagin product of the point chains:
`[g * h] = [g] * [h]`. -/
@[simp]
theorem cubicalChainPoint_mul (g h : G) :
    cubicalChainPoint G R (g * h) = cubicalChainPoint G R g * cubicalChainPoint G R h := by
  rw [cubicalChainPoint_def, cubicalChainPoint_def, cubicalChainPoint_def, cubicalChainLof_mul,
    NormalizedCubicalChain.mul_ofCube, SingularCube.crossProduct_point_point,
    SingularCube.comp_point, mulMap_apply]

end TauCeti

end
