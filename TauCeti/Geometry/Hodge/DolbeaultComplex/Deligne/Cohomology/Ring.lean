/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Ring
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Associativity
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Cohomology.Basic
import TauCeti.LinearAlgebra.Quotient.Lift

/-!
# The Deligne cohomology ring of a real Dolbeault algebra

Burgos's product `x • y` on the Deligne complexes `D(A, p)` of a real Dolbeault algebra `A`
(`TauCeti.Hodge.DolbeaultAlgebra.deligneMul`) satisfies the graded Leibniz rule, so it induces a
real-bilinear product

`Hⁿ(A, p) × Hᵐ(A, q) → Hⁿ⁺ᵐ(A, p + q)`

on Deligne cohomology, `[x] [y] = [x • y]`. The product of the complexes is associative only up to
the homotopy `TauCeti.Hodge.DolbeaultAlgebra.deligneMulAssocHomotopy`; on cohomology it is
associative. It is graded commutative for the degree, `b a = (-1) ^ (n m) a b`, and the twist
contributes no sign. So the direct sum `⨁ Hⁿ(A, p)` over all twists and degrees is a graded
commutative ring, graded by `(p, n) ∈ ℤ × ℤ`. It has no unit in general. If `A` has a
multiplicative identity `e`, then `e` has type `(0, 0)`, it is a cocycle of `D⁰(A, 0)`, and its
class is the unit.

A morphism of real Dolbeault complexes which is multiplicative induces a ring homomorphism on
Deligne cohomology, functorially, and it preserves the units if it preserves the identities. For the
logarithmic Dolbeault algebra of a smooth complex variety this is the ring structure of real
Deligne–Beilinson cohomology.

The laws are stated in the graded monoid of the groups `Hⁿ(A, p)`, since the two sides of each lie
in groups whose twists and degrees, such as `p + q + r` and `p + (q + r)`, are equal only
propositionally.

## Main definitions

* `TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyMul`: the product on Deligne cohomology.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyNonUnitalRing`: the Deligne cohomology ring of a
  real Dolbeault algebra, without unit.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyGRing`: the graded ring structure for an algebra
  with a multiplicative identity.
* `TauCeti.Hodge.DolbeaultComplex.Hom.deligneCohomologyNonUnitalRingHom`: the non-unital ring
  homomorphism induced by a multiplicative morphism.

## Main results

* `TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyMul_deligneCohomologyClass`: the product of the
  classes of two cocycles is the class of their product.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyMul_assoc` and
  `TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyMul_comm`: associativity and graded
  commutativity.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyMul_unit_left` and
  `TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyMul_unit_right`: the class of a multiplicative
  identity is a two-sided unit.
* `TauCeti.Hodge.DolbeaultComplex.Hom.homologyMap_deligneCohomologyMul`: the product is natural for
  multiplicative morphisms.

## References

* J. I. Burgos Gil, *Arithmetic Chow rings and Deligne–Beilinson cohomology*, J. Algebraic Geom.
  6 (1997), 335–377.
* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), Definition 5.14 and Proposition 5.15.
* J. I. Burgos Gil, E. Feliu, [*Higher arithmetic Chow groups*](https://arxiv.org/abs/0907.5169),
  Proposition 1.26.
-/

public section

open CategoryTheory
open scoped DirectSum

namespace TauCeti.Hodge

universe u

namespace DolbeaultAlgebra

variable {A : Type u} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {𝒜 : ℤ × ℤ → Submodule ℂ A} [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
  {X : DolbeaultAlgebra 𝒜}

/-! ### Products of cocycles -/

/-- The product of two cocycles of the Deligne complexes is a cocycle. -/
theorem deligneMul_mem_deligneCocycles {p q n m : ℤ} {x y : A} (hx : x ∈ X.deligneCocycles p n)
    (hy : y ∈ X.deligneCocycles q m) :
    X.deligneMul p q n m x y ∈ X.deligneCocycles (p + q) (n + m) := by
  rw [DolbeaultComplex.mem_deligneCocycles] at hx hy ⊢
  exact ⟨deligneMul_mem hx.1 hy.1, by simp [deligneDiff_deligneMul hx.1 hy.1, hx.2, hy.2]⟩

/-- The product of a coboundary `d_D x` and a cocycle `y` is the coboundary `d_D (x • y)`. -/
theorem deligneMul_deligneDiff_left {p q n m : ℤ} {x y : A} (hx : x ∈ X.delignePiece p n)
    (hy : y ∈ X.deligneCocycles q m) :
    X.deligneMul p q (n + 1) m (X.deligneDiff p n x) y =
      X.deligneDiff (p + q) (n + m) (X.deligneMul p q n m x y) := by
  rw [DolbeaultComplex.mem_deligneCocycles] at hy
  simp [deligneDiff_deligneMul hx hy.1, hy.2]

/-- The product of a cocycle `x` of degree `n` and a coboundary `d_D y` is the coboundary
`d_D ((-1) ^ n x • y)`. -/
theorem deligneMul_deligneDiff_right {p q n m : ℤ} {x y : A} (hx : x ∈ X.deligneCocycles p n)
    (hy : y ∈ X.delignePiece q m) :
    X.deligneMul p q n (m + 1) x (X.deligneDiff q m y) =
      X.deligneDiff (p + q) (n + m) (n.negOnePow • X.deligneMul p q n m x y) := by
  rw [DolbeaultComplex.mem_deligneCocycles] at hx
  rw [map_zsmul_unit, deligneDiff_deligneMul hx.1 hy, hx.2]
  simp [smul_smul]

variable (X)

/-- The class of the product of two cocycles, as a bilinear map on the cocycles. -/
private noncomputable def deligneCocyclesMul (p q n m : ℤ) :
    X.deligneCocycles p n →ₗ[ℝ] X.deligneCocycles q m →ₗ[ℝ]
      X.deligneCohomology (p + q) (n + m) :=
  LinearMap.mk₂ ℝ (fun x y ↦ X.deligneCohomologyClass (p + q) (n + m)
      ⟨X.deligneMul p q n m x y, deligneMul_mem_deligneCocycles x.property y.property⟩)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)

private theorem ker_deligneCohomologyClass_le_ker (p q n m : ℤ) :
    LinearMap.ker (X.deligneCohomologyClass p n) ≤
      LinearMap.ker (X.deligneCocyclesMul p q n m) := by
  intro x hx
  obtain ⟨w, hw, hwx⟩ := (DolbeaultComplex.deligneCohomologyClass_eq_zero_iff
    (sub_add_cancel n 1) x).1 hx
  refine LinearMap.ext fun y ↦ (DolbeaultComplex.deligneCohomologyClass_eq_zero_iff
    (by ring) _).2 ⟨_, deligneMul_mem hw (DolbeaultComplex.mem_deligneCocycles.1 y.property).1, ?_⟩
  rw [← deligneMul_deligneDiff_left hw y.property, hwx, sub_add_cancel]

private theorem ker_deligneCohomologyClass_le_ker_flip (p q n m : ℤ) :
    LinearMap.ker (X.deligneCohomologyClass q m) ≤
      LinearMap.ker (X.deligneCocyclesMul p q n m).flip := by
  intro y hy
  obtain ⟨w, hw, hwy⟩ := (DolbeaultComplex.deligneCohomologyClass_eq_zero_iff
    (sub_add_cancel m 1) y).1 hy
  refine LinearMap.ext fun x ↦ (DolbeaultComplex.deligneCohomologyClass_eq_zero_iff
    (by ring) _).2 ⟨_, Submodule.smul_of_tower_mem _ n.negOnePow (deligneMul_mem
      (DolbeaultComplex.mem_deligneCocycles.1 x.property).1 hw), ?_⟩
  rw [← deligneMul_deligneDiff_right x.property hw, hwy, sub_add_cancel]

/-! ### The product on cohomology -/

/-- **The product on Deligne cohomology** `Hⁿ(A, p) × Hᵐ(A, q) → Hⁿ⁺ᵐ(A, p + q)` of a real Dolbeault
algebra, induced by Burgos's product of the Deligne complexes: the product of the classes of two
cocycles is the class of their product
(`TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyMul_deligneCohomologyClass`). -/
noncomputable def deligneCohomologyMul (p q n m : ℤ) :
    X.deligneCohomology p n →ₗ[ℝ] X.deligneCohomology q m →ₗ[ℝ]
      X.deligneCohomology (p + q) (n + m) :=
  LinearMap.liftOfSurjective₂ (X.deligneCohomologyClass p n)
    (DolbeaultComplex.deligneCohomologyClass_surjective p n) (X.deligneCohomologyClass q m)
    (DolbeaultComplex.deligneCohomologyClass_surjective q m) (X.deligneCocyclesMul p q n m)
    (X.ker_deligneCohomologyClass_le_ker p q n m) (X.ker_deligneCohomologyClass_le_ker_flip p q n m)

/-- The product of the classes of two cocycles is the class of their product. -/
@[simp]
theorem deligneCohomologyMul_deligneCohomologyClass (p q n m : ℤ) (x : X.deligneCocycles p n)
    (y : X.deligneCocycles q m) :
    X.deligneCohomologyMul p q n m (X.deligneCohomologyClass p n x)
        (X.deligneCohomologyClass q m y) =
      X.deligneCohomologyClass (p + q) (n + m)
        ⟨X.deligneMul p q n m x y, deligneMul_mem_deligneCocycles x.property y.property⟩ := by
  rw [deligneCohomologyMul, LinearMap.liftOfSurjective₂_apply, deligneCocyclesMul,
    LinearMap.mk₂_apply]

/-- **Associativity on Deligne cohomology**: `(a b) c = a (b c)`, as elements of the graded monoid
of the groups `Hⁿ(A, p)`. -/
theorem deligneCohomologyMul_assoc {p q r n m k : ℤ} (a : X.deligneCohomology p n)
    (b : X.deligneCohomology q m) (c : X.deligneCohomology r k) :
    GradedMonoid.mk (A := fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2) (p + q + r, n + m + k)
        (X.deligneCohomologyMul (p + q) r (n + m) k (X.deligneCohomologyMul p q n m a b) c) =
      GradedMonoid.mk (p + (q + r), n + (m + k))
        (X.deligneCohomologyMul p (q + r) n (m + k) a (X.deligneCohomologyMul q r m k b c)) := by
  obtain ⟨x, rfl⟩ := DolbeaultComplex.deligneCohomologyClass_surjective p n a
  obtain ⟨y, rfl⟩ := DolbeaultComplex.deligneCohomologyClass_surjective q m b
  obtain ⟨z, rfl⟩ := DolbeaultComplex.deligneCohomologyClass_surjective r k c
  obtain ⟨hx, hx'⟩ := DolbeaultComplex.mem_deligneCocycles.1 x.property
  obtain ⟨hy, hy'⟩ := DolbeaultComplex.mem_deligneCocycles.1 y.property
  obtain ⟨hz, hz'⟩ := DolbeaultComplex.mem_deligneCocycles.1 z.property
  simp only [deligneCohomologyMul_deligneCohomologyClass]
  refine DolbeaultComplex.gradedMonoid_mk_deligneCohomologyClass_eq (add_assoc p q r)
    (add_assoc n m k) (deligneMulAssocHomotopy_mem hx hy hz) ?_
  rw [← deligneDiff_deligneMulAssocHomotopy_add hx hy hz, hx', hy', hz']
  simp

/-- **Graded commutativity on Deligne cohomology**: `b a = (-1) ^ (n m) a b` for `a ∈ Hⁿ(A, p)` and
`b ∈ Hᵐ(A, q)`, as elements of the graded monoid of the groups `Hⁿ(A, p)`. -/
theorem deligneCohomologyMul_comm {p q n m : ℤ} (a : X.deligneCohomology p n)
    (b : X.deligneCohomology q m) :
    GradedMonoid.mk (A := fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2) (q + p, m + n)
        (X.deligneCohomologyMul q p m n b a) =
      GradedMonoid.mk (p + q, n + m)
        ((n * m).negOnePow • X.deligneCohomologyMul p q n m a b) := by
  obtain ⟨x, rfl⟩ := DolbeaultComplex.deligneCohomologyClass_surjective p n a
  obtain ⟨y, rfl⟩ := DolbeaultComplex.deligneCohomologyClass_surjective q m b
  rw [deligneCohomologyMul_deligneCohomologyClass, deligneCohomologyMul_deligneCohomologyClass,
    ← map_zsmul_unit]
  exact DolbeaultComplex.gradedMonoid_mk_deligneCohomologyClass_congr (add_comm q p) (add_comm m n)
    (deligneMul_comm (DolbeaultComplex.mem_deligneCocycles.1 x.property).1
      (DolbeaultComplex.mem_deligneCocycles.1 y.property).1)

/-! ### The Deligne cohomology ring -/

/-- The graded multiplication on the groups `Hⁿ(A, p)`, indexed by the twist and the degree. -/
noncomputable instance deligneCohomologyGNonUnitalNonAssocSemiring :
    DirectSum.GNonUnitalNonAssocSemiring
      (fun i : ℤ × ℤ ↦ X.toDolbeaultComplex.deligneCohomology i.1 i.2) where
  mul {i j} a b := X.deligneCohomologyMul i.1 j.1 i.2 j.2 a b
  mul_zero _ := map_zero _
  zero_mul _ := LinearMap.map_zero₂ _ _
  mul_add _ := map_add _
  add_mul := LinearMap.map_add₂ _

/-- The product of homogeneous elements of the Deligne cohomology ring is
`TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyMul`. -/
@[simp]
theorem deligneCohomology_gMul {i j : ℤ × ℤ} (a : X.deligneCohomology i.1 i.2)
    (b : X.deligneCohomology j.1 j.2) :
    GradedMonoid.GMul.mul (A := fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2) a b =
      X.deligneCohomologyMul i.1 j.1 i.2 j.2 a b :=
  (rfl)

/-- **The Deligne cohomology ring** `⨁ Hⁿ(A, p)` of a real Dolbeault algebra, over all twists `p`
and degrees `n`. It has a unit when `A` has one
(`TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyGRing`). -/
noncomputable instance deligneCohomologyNonUnitalRing :
    NonUnitalRing (⨁ i : ℤ × ℤ, X.toDolbeaultComplex.deligneCohomology i.1 i.2) where
  __ := DirectSum.nonAssocRing _
  mul_assoc := TauCeti.DirectSum.mul_assoc_of_gradedMonoid_mk X.deligneCohomologyMul_assoc

/-- The Deligne cohomology ring is graded commutative: homogeneous elements of degrees `n` and `m`
commute up to the sign `(-1) ^ (n m)`, whatever their twists. -/
theorem of_mul_of_deligneCohomology_comm {i j : ℤ × ℤ} (a : X.deligneCohomology i.1 i.2)
    (b : X.deligneCohomology j.1 j.2) :
    DirectSum.of (fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2) j b * DirectSum.of _ i a =
      (i.2 * j.2).negOnePow • (DirectSum.of _ i a * DirectSum.of _ j b) := by
  rw [DirectSum.of_mul_of, DirectSum.of_mul_of, ← map_zsmul_unit]
  exact DirectSum.of_eq_of_gradedMonoid_eq (X.deligneCohomologyMul_comm a b)

section Unit

variable {X} {e : A} (hl : ∀ a, e * a = a)

include hl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A left multiplicative identity `e` is a cocycle of degree `0` of the Deligne complex
`D(A, 0)`. -/
theorem mem_deligneCocycles_zero_zero : e ∈ X.deligneCocycles 0 0 :=
  have he := X.mem_zero_zero_of_mul_eq hl
  DolbeaultComplex.mem_deligneCocycles.2
    ⟨X.mem_delignePiece_zero_zero he (X.conj_eq_of_mul_eq he hl),
      X.deligneDiff_eq_zero_of_mul_eq he hl⟩

/-- The class of a left multiplicative identity is a left unit for the product on
Deligne cohomology. -/
theorem deligneCohomologyMul_unit_left {p n : ℤ} (a : X.deligneCohomology p n) :
    GradedMonoid.mk (A := fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2) (0 + p, 0 + n)
        (X.deligneCohomologyMul 0 p 0 n
          (X.deligneCohomologyClass 0 0 ⟨e, mem_deligneCocycles_zero_zero hl⟩) a) =
      GradedMonoid.mk (p, n) a := by
  obtain ⟨x, rfl⟩ := DolbeaultComplex.deligneCohomologyClass_surjective p n a
  rw [deligneCohomologyMul_deligneCohomologyClass]
  exact DolbeaultComplex.gradedMonoid_mk_deligneCohomologyClass_congr (zero_add p) (zero_add n)
    (X.deligneMul_eq_right_of_mul_eq (X.mem_zero_zero_of_mul_eq hl) hl
      (DolbeaultComplex.mem_deligneCocycles.1 x.property).1)

/-- The class of a left multiplicative identity is a right unit for the product on
Deligne cohomology. -/
theorem deligneCohomologyMul_unit_right {p n : ℤ} (a : X.deligneCohomology p n) :
    GradedMonoid.mk (A := fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2) (p + 0, n + 0)
        (X.deligneCohomologyMul p 0 n 0 a
          (X.deligneCohomologyClass 0 0 ⟨e, mem_deligneCocycles_zero_zero hl⟩)) =
      GradedMonoid.mk (p, n) a := by
  obtain ⟨x, rfl⟩ := DolbeaultComplex.deligneCohomologyClass_surjective p n a
  rw [deligneCohomologyMul_deligneCohomologyClass]
  exact DolbeaultComplex.gradedMonoid_mk_deligneCohomologyClass_congr (add_zero p) (add_zero n)
    (X.deligneMul_eq_left_of_mul_eq (X.mem_zero_zero_of_mul_eq hl) hl
      (DolbeaultComplex.mem_deligneCocycles.1 x.property).1)

/-- **The unital Deligne cohomology ring.** If a real Dolbeault algebra `A` has a multiplicative
identity `e`, its Deligne cohomology is a graded ring whose unit is the class of `e`. Through
`DirectSum.ring` this makes `⨁ Hⁿ(A, p)` a ring, extending
`TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyNonUnitalRing`. It is not an instance, since the
identity is not recorded in the structure of `A`. -/
@[expose, instance_reducible]
noncomputable def deligneCohomologyGRing :
    DirectSum.GRing (fun i : ℤ × ℤ ↦ X.toDolbeaultComplex.deligneCohomology i.1 i.2) :=
  TauCeti.DirectSum.gRingOfOne
    (X.deligneCohomologyClass 0 0 ⟨e, mem_deligneCocycles_zero_zero hl⟩)
    (deligneCohomologyMul_unit_left hl) (deligneCohomologyMul_unit_right hl)
    X.deligneCohomologyMul_assoc

/-- The product of homogeneous elements of the unital Deligne cohomology ring is
`TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyMul`, as in the non-unital ring. -/
-- Not `@[simp]`: `deligneCohomology_gMul` applies up to unfolding of instances.
theorem deligneCohomologyGRing_gMul {i j : ℤ × ℤ} (a : X.deligneCohomology i.1 i.2)
    (b : X.deligneCohomology j.1 j.2) :
    (deligneCohomologyGRing (X := X) hl).toGMul.mul a b =
      X.deligneCohomologyMul i.1 j.1 i.2 j.2 a b :=
  (TauCeti.DirectSum.gRingOfOne_gMul (A := fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2) _ a b).trans
    (X.deligneCohomology_gMul a b)

/-- The unit of the graded ring structure on Deligne cohomology is the class of the identity of
`A`. -/
@[simp]
theorem deligneCohomologyGRing_gOne :
    letI := deligneCohomologyGRing (X := X) hl
    GradedMonoid.GOne.one (A := fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2) =
      X.deligneCohomologyClass 0 0 ⟨e, mem_deligneCocycles_zero_zero hl⟩ :=
  TauCeti.DirectSum.gRingOfOne_gOne _

/-- The unit of the Deligne cohomology ring is the class of the identity of `A`. -/
theorem deligneCohomology_one_def :
    letI := deligneCohomologyGRing (X := X) hl
    (1 : ⨁ i : ℤ × ℤ, X.deligneCohomology i.1 i.2) =
      DirectSum.of (fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2) (0, 0)
        (X.deligneCohomologyClass 0 0 ⟨e, mem_deligneCocycles_zero_zero hl⟩) :=
  letI := deligneCohomologyGRing (X := X) hl
  DirectSum.one_def _

end Unit

end DolbeaultAlgebra

/-! ### Naturality -/

namespace DolbeaultComplex.Hom

open DolbeaultAlgebra HomologicalComplex

variable {A : Type u} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {𝒜 : ℤ × ℤ → Submodule ℂ A} [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
  {X : DolbeaultAlgebra 𝒜}
  {B : Type u} [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  {ℬ : ℤ × ℤ → Submodule ℂ B} [DirectSum.Decomposition ℬ] [SetLike.GradedMul ℬ]
  {Y : DolbeaultAlgebra ℬ}
  (f : DolbeaultComplex.Hom X.toDolbeaultComplex Y.toDolbeaultComplex)
  (hf : ∀ a b, f (a * b) = f a * f b)

include hf in
/-- The map on Deligne cohomology induced by a multiplicative morphism of real Dolbeault complexes
preserves products. -/
theorem homologyMap_deligneCohomologyMul {p q n m : ℤ} (a : X.deligneCohomology p n)
    (b : X.deligneCohomology q m) :
    homologyMap (deligneMap f (p + q)) (n + m) (X.deligneCohomologyMul p q n m a b) =
      Y.deligneCohomologyMul p q n m (homologyMap (deligneMap f p) n a)
        (homologyMap (deligneMap f q) m b) := by
  obtain ⟨x, rfl⟩ := deligneCohomologyClass_surjective p n a
  obtain ⟨y, rfl⟩ := deligneCohomologyClass_surjective q m b
  simp [f.map_deligneMul hf]

/-- **The non-unital ring homomorphism on Deligne cohomology** induced by a multiplicative morphism
of real Dolbeault complexes. It preserves the units if the morphism preserves the identities
(`TauCeti.Hodge.DolbeaultComplex.Hom.deligneCohomologyNonUnitalRingHom_one`). -/
noncomputable def deligneCohomologyNonUnitalRingHom :
    (⨁ i : ℤ × ℤ, X.toDolbeaultComplex.deligneCohomology i.1 i.2) →ₙ+*
      ⨁ i : ℤ × ℤ, Y.toDolbeaultComplex.deligneCohomology i.1 i.2 where
  __ := DirectSum.map fun i ↦ (homologyMap (deligneMap f i.1) i.2).hom.toAddMonoidHom
  map_mul' := TauCeti.DirectSum.map_mul_of_forall_gMul _
    fun a b ↦ f.homologyMap_deligneCohomologyMul hf a b

/-- The ring homomorphism induced by `f` is the map induced by `f` in each twist and degree. -/
@[simp]
theorem deligneCohomologyNonUnitalRingHom_of (i : ℤ × ℤ) (a : X.deligneCohomology i.1 i.2) :
    f.deligneCohomologyNonUnitalRingHom hf
        (DirectSum.of (fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2) i a) =
      DirectSum.of (fun i : ℤ × ℤ ↦ Y.deligneCohomology i.1 i.2) i
        (homologyMap (deligneMap f i.1) i.2 a) :=
  DirectSum.map_of (fun i ↦ (homologyMap (deligneMap f i.1) i.2).hom.toAddMonoidHom) i a

/-- The component in twist `i.1` and degree `i.2` of the image of `x` under the ring homomorphism
induced by `f` is the image of that component of `x`. -/
@[simp]
theorem deligneCohomologyNonUnitalRingHom_apply
    (x : ⨁ i : ℤ × ℤ, X.toDolbeaultComplex.deligneCohomology i.1 i.2) (i : ℤ × ℤ) :
    f.deligneCohomologyNonUnitalRingHom hf x i = homologyMap (deligneMap f i.1) i.2 (x i) :=
  DirectSum.map_apply (α := fun i : ℤ × ℤ ↦ X.deligneCohomology i.1 i.2)
    (β := fun i : ℤ × ℤ ↦ Y.deligneCohomology i.1 i.2)
    (fun i ↦ (homologyMap (deligneMap f i.1) i.2).hom.toAddMonoidHom) i x

/-- The identity induces the identity of the Deligne cohomology ring. -/
@[simp]
theorem deligneCohomologyNonUnitalRingHom_id :
    (Hom.id X.toDolbeaultComplex).deligneCohomologyNonUnitalRingHom (fun _ _ ↦ by simp) =
      NonUnitalRingHom.id (⨁ i : ℤ × ℤ, X.toDolbeaultComplex.deligneCohomology i.1 i.2) := by
  refine NonUnitalRingHom.toAddMonoidHom_injective (DirectSum.addHom_ext fun i a ↦ ?_)
  simp

/-- The ring homomorphism induced by a composite is the composite of the induced ones. -/
theorem deligneCohomologyNonUnitalRingHom_comp {C : Type u} [NonUnitalRing C] [Module ℂ C]
    [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] {𝒞 : ℤ × ℤ → Submodule ℂ C}
    [DirectSum.Decomposition 𝒞] [SetLike.GradedMul 𝒞] {Z : DolbeaultAlgebra 𝒞}
    (g : DolbeaultComplex.Hom Y.toDolbeaultComplex Z.toDolbeaultComplex)
    (hg : ∀ a b, g (a * b) = g a * g b) :
    (g.comp f).deligneCohomologyNonUnitalRingHom (fun a b ↦ by simp [hf, hg]) =
      (g.deligneCohomologyNonUnitalRingHom hg).comp (f.deligneCohomologyNonUnitalRingHom hf) := by
  refine NonUnitalRingHom.toAddMonoidHom_injective (DirectSum.addHom_ext fun i a ↦ ?_)
  simp [homologyMap_comp]

/-- The ring homomorphism induced by a multiplicative morphism which sends the identity `e` of `A`
to the identity `e'` of `B` preserves the units of the Deligne cohomology rings. -/
theorem deligneCohomologyNonUnitalRingHom_one {e : A} (hl : ∀ a, e * a = a) {e' : B}
    (hl' : ∀ b, e' * b = b) (hfe : f e = e') :
    letI := deligneCohomologyGRing (X := X) hl
    letI := deligneCohomologyGRing (X := Y) hl'
    f.deligneCohomologyNonUnitalRingHom hf 1 = 1 := by
  subst hfe
  rw [deligneCohomology_one_def, deligneCohomology_one_def, deligneCohomologyNonUnitalRingHom_of,
    homologyMap_deligneMap_deligneCohomologyClass]

end DolbeaultComplex.Hom

end TauCeti.Hodge
