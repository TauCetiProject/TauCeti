/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Chains
import TauCeti.Data.Nat.Choose.Basic

/-!
# Reversing the coordinates of singular cubes

The **reversal** of a singular `n`-cube `c : Iⁿ → X` is the cube `x ↦ c (x ∘ Fin.rev)`, which reads
the coordinates of `Iⁿ` in the opposite order (`TauCeti.SingularCube.reverse`). It is an involution,
natural in `X`, it carries the faces in the coordinate `i` to the faces in the coordinate
`Fin.rev i`, and it preserves degenerate cubes.

On the cubical boundary `∂ c = Σᵢ (-1) ^ i (face i 0 c - face i 1 c)` the reindexing `i ↦ Fin.rev i`
of the coordinates of an `(n + 1)`-cube changes the sign `(-1) ^ i` into `(-1) ^ (n - i)`, so the
reversal commutes with the boundary up to the sign `(-1) ^ n`. The sign `(-1) ^ (n choose 2)` of the
reversal permutation of `n` letters absorbs it, since `(n + 1 choose 2) = (n choose 2) + n`. So the
**signed reversal** `c ↦ (-1) ^ (n choose 2) • reverse c` descends to a chain map of normalized
cubical chains (`TauCeti.NormalizedCubicalChain.reverse`,
`TauCeti.NormalizedCubicalChain.boundary_reverse`), which is an involution and natural in `X`.

Reversing the coordinates of a cross product `c × d` of a `p`-cube and a `q`-cube gives the cross
product `reverse d × reverse c`, read in `X × Y` through the exchange of the factors
(`TauCeti.SingularCube.reverse_crossProduct`): the last `q` coordinates of `I^(p + q)` reversed
are the first `q` coordinates of the reversed cube. Since
`(p + q choose 2) = (p choose 2) + (q choose 2) + p * q`, the signed reversal turns the cross
product of chains into the reversed cross product with the Koszul sign `(-1) ^ (p * q)`
(`TauCeti.NormalizedCubicalChain.reverse_crossProduct`). This is the strict, sign-exact form of the
anti-multiplicativity used for the chains on a topological monoid with an anti-homomorphism, such
as the reversal of Moore loops
(`TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Reverse`). Without reversing the
coordinates, `c × d` and `d × c` differ by a permutation of the coordinates of the cube, which is
not a sign times the identity on cubical chains.

## Main definitions

* `TauCeti.SingularCube.reverse`: the cube with its coordinates read in the opposite order.
* `TauCeti.NormalizedCubicalChain.reverse`: the signed reversal of normalized cubical chains.

## Main results

* `TauCeti.SingularCube.face_reverse`: the faces of a reversed cube are the reversed faces in the
  reversed coordinate.
* `TauCeti.SingularCube.reverse_crossProduct`: the reversal of `c × d` is `reverse d × reverse c`
  with the factors exchanged.
* `TauCeti.NormalizedCubicalChain.boundary_reverse`: the signed reversal is a chain map.
* `TauCeti.NormalizedCubicalChain.reverse_reverse`: it is an involution.
* `TauCeti.NormalizedCubicalChain.map_reverse`: it is natural in the space.
* `TauCeti.NormalizedCubicalChain.reverse_crossProduct`: it reverses cross products with the
  Koszul sign.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and VII.
-/

public section

noncomputable section

open unitInterval

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace SingularCube

/-- The **reversal** of a singular `n`-cube: the cube `x ↦ c (x ∘ Fin.rev)`, reading the
coordinates of `Iⁿ` in the opposite order. -/
def reverse {n : ℕ} (c : SingularCube X n) : SingularCube X n :=
  c.comp ⟨fun x ↦ x ∘ Fin.rev, by fun_prop⟩

@[simp]
theorem reverse_apply {n : ℕ} (c : SingularCube X n) (x : Fin n → I) :
    reverse c x = c (x ∘ Fin.rev) :=
  (rfl)

/-- Reversing the coordinates twice gives the original cube. -/
@[simp]
theorem reverse_reverse {n : ℕ} (c : SingularCube X n) : reverse (reverse c) = c := by
  ext x
  simp [Function.comp_assoc, Fin.rev_involutive.comp_self]

/-- The reversal commutes with composition by a continuous map. -/
@[simp]
theorem reverse_comp {n : ℕ} (f : C(X, Y)) (c : SingularCube X n) :
    reverse (f.comp c) = f.comp (reverse c) :=
  (rfl)

/-- A `0`-cube is its own reversal. -/
@[simp]
theorem reverse_zero (c : SingularCube X 0) : reverse c = c := by
  ext x
  exact congrArg c (Subsingleton.elim _ _)

/-- **The faces of a reversed cube** in the coordinate `i` are the reversed faces of the cube in
the coordinate `Fin.rev i`. -/
theorem face_reverse {n : ℕ} (i : Fin (n + 1)) (t : I) (c : SingularCube X (n + 1)) :
    face i t (reverse c) = reverse (face i.rev t c) := by
  ext x
  simp [Fin.insertNth_comp_rev]

/-- A reversed cube does not depend on its coordinate `i` exactly when the cube does not depend on
its coordinate `Fin.rev i`. -/
@[simp]
theorem isDegenerateAt_reverse_iff {n : ℕ} (c : SingularCube X n) (i : Fin n) :
    IsDegenerateAt (reverse c) i ↔ IsDegenerateAt c i.rev := by
  have hupd (x : Fin n → I) (j : Fin n) (t : I) :
      Function.update x j t ∘ Fin.rev = Function.update (x ∘ Fin.rev) j.rev t := by
    rw [← Function.update_comp_eq_of_injective _ Fin.rev_injective, Fin.rev_rev]
  simp only [isDegenerateAt_iff, reverse_apply]
  refine ⟨fun h x t ↦ ?_, fun h x t ↦ ?_⟩
  · simpa [hupd, Function.comp_assoc, Fin.rev_involutive.comp_self] using h (x ∘ Fin.rev) t
  · rw [hupd, h]

/-- The reversal of a cube is degenerate exactly when the cube is. -/
@[simp]
theorem isDegenerate_reverse_iff {n : ℕ} (c : SingularCube X n) :
    IsDegenerate (reverse c) ↔ IsDegenerate c := by
  simp only [isDegenerate_iff, isDegenerateAt_reverse_iff]
  exact Fin.revPerm.exists_congr_left.trans (by simp)

/-- Reversed, the first `p` coordinates of `I^(p + q)` are the last `p` coordinates of
`I^(q + p)`, each reversed. -/
private theorem rev_castAdd_eq_cast_natAdd {p q : ℕ} (i : Fin p) :
    Fin.rev (Fin.castAdd q i) = Fin.cast (Nat.add_comm q p) (Fin.natAdd q i.rev) := by
  ext
  simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_cast, Fin.val_natAdd]
  omega

/-- Reversed, the last `q` coordinates of `I^(p + q)` are the first `q` coordinates of
`I^(q + p)`, each reversed. -/
private theorem rev_natAdd_eq_cast_castAdd {p q : ℕ} (j : Fin q) :
    Fin.rev (Fin.natAdd p j) = Fin.cast (Nat.add_comm q p) (Fin.castAdd p j.rev) := by
  ext
  simp only [Fin.val_rev, Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd]
  omega

/-- **The reversal of a cross product** `c × d` of a `p`-cube and a `q`-cube is the cross product
`reverse d × reverse c`, read in `X × Y` through the exchange of the factors and in `I^(p + q)`
through the reindexing `q + p = p + q`. -/
theorem reverse_crossProduct {p q : ℕ} (c : SingularCube X p) (d : SingularCube Y q) :
    reverse (crossProduct c d) =
      (Homeomorph.prodComm Y X).toContinuousMap.comp
        (cast (Nat.add_comm q p) (crossProduct (reverse d) (reverse c))) := by
  ext x <;>
  simp only [reverse_apply, crossProduct_apply, ContinuousMap.comp_apply, cast_apply,
    Homeomorph.coe_toContinuousMap, Homeomorph.coe_prodComm, Prod.fst_swap, Prod.snd_swap,
    Function.comp_def, rev_castAdd_eq_cast_natAdd, rev_natAdd_eq_cast_castAdd]

end SingularCube

namespace NormalizedCubicalChain

open SingularCube

variable (R : Type*) [Ring R]

variable (X) in
/-- The **signed reversal** of normalized cubical `n`-chains: a cube `c` goes to
`(-1) ^ (n choose 2) • reverse c`, the sign of the reversal of the `n` coordinates. -/
def reverse (n : ℕ) : NormalizedCubicalChain X R n →ₗ[R] NormalizedCubicalChain X R n :=
  desc (fun c ↦ (-1 : R) ^ n.choose 2 • ofCube X R (SingularCube.reverse c)) fun c hc ↦ by
    rw [ofCube_eq_zero R ((isDegenerate_reverse_iff c).2 hc), smul_zero]

/-- The signed reversal of the class of a cube. -/
@[simp]
theorem reverse_ofCube {n : ℕ} (c : SingularCube X n) :
    reverse X R n (ofCube X R c) = (-1 : R) ^ n.choose 2 • ofCube X R (SingularCube.reverse c) :=
  desc_ofCube _ _ c

/-- The signed reversal is the identity on `0`-chains. -/
@[simp]
theorem reverse_zero : reverse X R 0 = LinearMap.id :=
  linearMap_ext fun c ↦ by simp

/-- **The signed reversal is an involution.** -/
@[simp]
theorem reverse_reverse {n : ℕ} (a : NormalizedCubicalChain X R n) :
    reverse X R n (reverse X R n a) = a := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, ha]
  | ofCube c =>
    rw [reverse_ofCube, map_smul, reverse_ofCube, SingularCube.reverse_reverse, smul_smul,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- **The signed reversal is natural** in the space. -/
theorem map_reverse (f : C(X, Y)) {n : ℕ} (a : NormalizedCubicalChain X R n) :
    map R f n (reverse X R n a) = reverse Y R n (map R f n a) := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, map_smul, map_smul, ha]
  | ofCube c => simp

/-- The sign of the reversal of `n + 1` coordinates, reindexed along `i ↦ Fin.rev i`, is the sign
of the reversal of `n` coordinates times the sign of the face in the coordinate `i`. -/
private theorem neg_one_pow_choose_mul_neg_one_pow_rev {n : ℕ} (i : Fin (n + 1)) :
    (-1 : R) ^ (n + 1).choose 2 * (-1 : R) ^ (i.rev : ℕ) =
      (-1 : R) ^ (i : ℕ) * (-1) ^ n.choose 2 := by
  have h : (n + 1).choose 2 = n + n.choose 2 := by simpa using Nat.choose_succ_succ' n 1
  rw [← pow_add, ← pow_add, h, Fin.val_rev]
  refine (neg_one_pow_eq_pow_mod_two _).trans
    ((congrArg _ ?_).trans (neg_one_pow_eq_pow_mod_two _).symm)
  omega

/-- **The signed reversal is a chain map**: it commutes with the boundary. -/
theorem boundary_reverse {n : ℕ} (a : NormalizedCubicalChain X R (n + 1)) :
    boundary X R n (reverse X R (n + 1) a) = reverse X R n (boundary X R n a) := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, map_smul, map_smul, ha]
  | ofCube c =>
    -- Reindex the faces of `reverse c` along `i ↦ Fin.rev i` and compare the signs.
    rw [reverse_ofCube, map_smul, boundary_ofCube, boundary_ofCube, map_sum, Finset.smul_sum,
      ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.revPerm_apply, face_reverse, face_reverse, Fin.rev_rev, map_smul, map_sub,
      reverse_ofCube, reverse_ofCube, ← smul_sub, smul_smul, smul_smul,
      neg_one_pow_choose_mul_neg_one_pow_rev]

/-- **The signed reversal reverses cross products** with the Koszul sign: for a `p`-chain `a` and a
`q`-chain `b`, the reversal of `a × b` is `(-1) ^ (p * q)` times the cross product
`reverse b × reverse a`, read in `X × Y` through the exchange of the factors. -/
theorem reverse_crossProduct {R : Type*} [CommRing R] {p q : ℕ}
    (a : NormalizedCubicalChain X R p) (b : NormalizedCubicalChain Y R q) :
    reverse (X × Y) R (p + q) (crossProduct X Y R p q a b) =
      (-1 : R) ^ (p * q) • map R (Homeomorph.prodComm Y X).toContinuousMap (p + q)
        (cast R (Nat.add_comm q p)
          (crossProduct Y X R q p (reverse Y R q b) (reverse X R p a))) := by
  have hsign : (-1 : R) ^ (p + q).choose 2 =
      (-1 : R) ^ (p * q) * ((-1) ^ p.choose 2 * (-1) ^ q.choose 2) := by
    rw [Nat.add_choose_two, add_comm, pow_add, pow_add]
  induction a using induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha', smul_add]
  | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_comm r]
  | ofCube c =>
    induction b using induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb', smul_add]
    | smul r b hb => simp only [map_smul, LinearMap.smul_apply, hb, smul_comm r]
    | ofCube d =>
      simp only [crossProduct_ofCube, reverse_ofCube, map_smul, LinearMap.smul_apply,
        cast_ofCube, map_ofCube, SingularCube.reverse_crossProduct, smul_smul, hsign]

end NormalizedCubicalChain

end TauCeti

end
