/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Antitranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.AbelianizedStabilizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.RegularCharacter
public import TauCeti.LinearAlgebra.Pi.NegFunLeft
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# The reversal involution of an upper-unitriangular group

For a commutative ring `R` and `m : ℕ`, write `U = Uₘ(R)` for the upper-unitriangular `m × m`
matrices, indexed by `Fin m`, and let `P` be the permutation matrix of the reversal `i ↦ m - 1 - i`
(`Fin.rev`). The **reversal**

```text
τ(g) = (P g⁻¹ P⁻¹)ᵀ,    τ(g)ᵢⱼ = (g⁻¹)_{rev j, rev i},
```

is an automorphism of `U`: inverse transpose is an automorphism of `GLₘ(R)` carrying upper to
lower triangular matrices, and conjugation by `P` carries them back. It is an involution, it sends
the transvection `e_ij(t)` to `e_{rev j, rev i}(-t)`, and it maps each term `U^r` of the
superdiagonal filtration onto itself, since the distance `j - i` of a position from the diagonal is
preserved by `(i, j) ↦ (rev j, rev i)`. Unlike the pinned graph automorphism
`TauCeti.typeAGraphAutomorphism`, which conjugates by a signed reversal, `τ` keeps no signs on the
reversal and negates the parameter of every transvection.

Take `m = n + 1`, so that `U ⧸ U^2 ≅ Rⁿ` is the adjacent quotient `A` and `U^2 ⧸ U^4` the
abelianized stabilizer `B` with coordinates at the positions of distance two and three
(`TauCeti.UpperUnitriangularGroup.StabilizerPosition`). Since an element and its inverse have
opposite coordinates in these abelian quotients, `τ` induces on them the linear involutions

```text
τ(a)ᵢ = -a_{rev i},    τ(b)_{ij} = -b_{rev j, rev i},
```

and these are compatible with the action of `A` on `B`: `τ(a • b) = τ(a) • τ(b)`. On the conjugacy
classes of `U^2` the compatibility holds as well, with one subtlety: the sparse lift of `τ(a)` is in
general not `τ` of the sparse lift of `a` (in `U₃(R)`, `τ` of the sparse lift with both adjacent
entries one has `(0, 2)` entry one), but the two differ by an element of `U^2`, so conjugating by
them gives conjugate elements of `U^2`. Thus `τ` carries the conjugacy classes of `U^2` fixed by
`a` to those fixed by `τ(a)`, which exchanges the two ends of the matrix in arguments about fixed
conjugacy classes.

## Main declarations

* `TauCeti.UpperUnitriangularGroup.reversal`: the automorphism `τ` of `Uₘ(R)`, with entries
  `TauCeti.UpperUnitriangularGroup.coe_reversal_apply`, so that `τ(g)` is the antitranspose of
  `g⁻¹` (`TauCeti.UpperUnitriangularGroup.coe_reversal_eq_antitranspose`,
  `TauCeti.UpperUnitriangularGroup.antitranspose_coe`) and the conjugate of `(g⁻¹)ᵀ` by `P`
  (`TauCeti.UpperUnitriangularGroup.coe_reversal_eq_permutationGL_mul_mul_inv`); it is an involution
  (`TauCeti.UpperUnitriangularGroup.reversal_reversal`).
* `TauCeti.UpperUnitriangularGroup.reversal_transvection`: `τ(e_ij(t)) = e_{rev j, rev i}(-t)`.
* `TauCeti.UpperUnitriangularGroup.map_reversal_superdiagonalSubgroup`: `τ` maps `U^r` onto
  itself, and `TauCeti.UpperUnitriangularGroup.superdiagonalReversal` is its restriction.
* `TauCeti.UpperUnitriangularGroup.adjacentReversal` and
  `TauCeti.UpperUnitriangularGroup.adjacentHom_reversal`: the involution induced on `A`.
* `TauCeti.UpperUnitriangularGroup.adjacentChar_reversal`: the effect of `τ` on the characters
  `u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)`, and `TauCeti.UpperUnitriangularGroup.adjacentChar_one_reversal`: if all
  `aᵢ` are one, it replaces `ψ` by its inverse.
* `TauCeti.UpperUnitriangularGroup.stabilizerReversal` and
  `TauCeti.UpperUnitriangularGroup.stabilizerHom_superdiagonalReversal`: the involution induced on
  `B`. Both are negated pullbacks along an involution of the coordinates
  (`LinearEquiv.negFunLeft`).
* `TauCeti.UpperUnitriangularGroup.stabilizerReversal_stabilizerRep`: `τ(a • b) = τ(a) • τ(b)`.
* `TauCeti.UpperUnitriangularGroup.isConj_superdiagonalReversal_conjNormal` and
  `TauCeti.UpperUnitriangularGroup.isConj_conjNormal_sparseLift_adjacentReversal`: compatibility on
  conjugacy classes of `U^2`, and the transfer of fixed conjugacy classes.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), Remark 4.11, p. 15.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.UpperUnitriangularGroup

variable {R : Type*} {m n : ℕ}

/-! ### The reversal on `Uₘ(R)` -/

section CommRing

variable [CommRing R]

/-- The reversed inverse transpose of an upper-unitriangular matrix is upper unitriangular: its
`(i, j)` entry is the `(rev j, rev i)` entry of `g⁻¹`. -/
private theorem reindexGL_inverseTranspose_mem {g : GL (Fin m) R}
    (hg : g ∈ upperUnitriangularGroup (Fin m) R) :
    Fin.revPerm.reindexGL R (inverseTranspose g) ∈ upperUnitriangularGroup (Fin m) R := by
  have hinv := mem_iff.1 ((upperUnitriangularGroup (Fin m) R).inv_mem hg)
  rw [mem_iff]
  convert hinv.antitranspose
  ext i j
  simp [Fin.revPerm_symm]

/-- The reversed inverse transpose is an involution of `GLₘ(R)`: inverse transpose commutes with
reindexing, and both are involutions. -/
private theorem reindexGL_inverseTranspose_reindexGL_inverseTranspose (g : GL (Fin m) R) :
    Fin.revPerm.reindexGL R (inverseTranspose (Fin.revPerm.reindexGL R (inverseTranspose g))) =
      g := by
  rw [inverseTranspose_reindexGL, inverseTranspose_inverseTranspose]
  simpa only [Fin.revPerm_symm] using Equiv.reindexGL_symm_apply_reindexGL Fin.revPerm R g

variable (R m) in
/-- **The reversal involution** `τ(g) = (P g⁻¹ P⁻¹)ᵀ` of the upper-unitriangular group `Uₘ(R)`,
for `P` the permutation matrix of the reversal `Fin.rev` of the indices. Its `(i, j)` entry is the
`(rev j, rev i)` entry of `g⁻¹` (`TauCeti.UpperUnitriangularGroup.coe_reversal_apply`). -/
def reversal : upperUnitriangularGroup (Fin m) R ≃* upperUnitriangularGroup (Fin m) R :=
  Subgroup.congrOfMapEq (inverseTranspose.trans (Fin.revPerm.reindexGL R)) <|
    Subgroup.map_equiv_eq_of_forall_mem_iff _ fun g ↦
      ⟨fun hg ↦ reindexGL_inverseTranspose_reindexGL_inverseTranspose g ▸
        reindexGL_inverseTranspose_mem hg, reindexGL_inverseTranspose_mem⟩

/-- The reversal of `g`, as an element of `GLₘ(R)`, is the inverse transpose of `g` reindexed
along the reversal of the indices. -/
theorem coe_reversal (g : upperUnitriangularGroup (Fin m) R) :
    (reversal R m g : GL (Fin m) R) =
      Fin.revPerm.reindexGL R (inverseTranspose (g : GL (Fin m) R)) :=
  Subgroup.coe_congrOfMapEq_apply _ _ g

/-- The reversal of `g` is the conjugate of the inverse transpose of `g` by the permutation matrix
of the reversal of the indices. -/
theorem coe_reversal_eq_permutationGL_mul_mul_inv (g : upperUnitriangularGroup (Fin m) R) :
    (reversal R m g : GL (Fin m) R) =
      permutationGL Fin.revPerm * inverseTranspose (g : GL (Fin m) R) *
        (permutationGL Fin.revPerm)⁻¹ := by
  rw [coe_reversal, permutationGL_mul_mul_inv]

/-- The `(i, j)` entry of the reversal of `g` is the `(rev j, rev i)` entry of `g⁻¹`. -/
@[simp]
theorem coe_reversal_apply (g : upperUnitriangularGroup (Fin m) R) (i j : Fin m) :
    ((reversal R m g : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) i j =
      (((g : GL (Fin m) R)⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) j.rev i.rev := by
  simp [coe_reversal, Fin.revPerm_symm]

/-- The matrix of the reversal of `g` is the antitranspose of the matrix of `g⁻¹`, its reflection
in the antidiagonal. -/
theorem coe_reversal_eq_antitranspose (g : upperUnitriangularGroup (Fin m) R) :
    ((reversal R m g : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) =
      (((g : GL (Fin m) R)⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R).antitranspose := by
  ext i j
  rw [coe_reversal_apply, antitranspose_apply]

/-- On an upper-unitriangular matrix `u`, the antitranspose is the reversal of `u⁻¹`. -/
theorem antitranspose_coe (u : upperUnitriangularGroup (Fin m) R) :
    GeneralLinearGroup.antitranspose (u : GL (Fin m) R) = reversal R m u⁻¹ :=
  Units.ext (by
    rw [coe_reversal_eq_antitranspose, Subgroup.coe_inv, inv_inv,
      GeneralLinearGroup.coe_antitranspose])

/-- The reversal is an involution. -/
@[simp]
theorem reversal_reversal (g : upperUnitriangularGroup (Fin m) R) :
    reversal R m (reversal R m g) = g :=
  Subtype.ext (by
    rw [coe_reversal, coe_reversal, reindexGL_inverseTranspose_reindexGL_inverseTranspose])

/-- The reversal is its own inverse automorphism. -/
@[simp]
theorem reversal_symm : (reversal R m).symm = reversal R m :=
  MulEquiv.ext fun g ↦ by rw [MulEquiv.symm_apply_eq, reversal_reversal]

/-- The reversal of the transvection `e_ij(t)` is `e_{rev j, rev i}(-t)`. -/
@[simp]
theorem reversal_transvection {i j : Fin m} (hij : i < j) (t : R) :
    reversal R m (transvection hij t) = transvection (Fin.rev_lt_rev.2 hij) (-t) :=
  Subtype.ext (by
    rw [coe_reversal, coe_transvection, inverseTranspose_transvectionUnit,
      Equiv.reindexGL_transvectionUnit, coe_transvection]
    exact transvectionUnit_congr _ _ (Fin.revPerm_apply _) (Fin.revPerm_apply _) _)

/-- The reversal preserves each term `U^r` of the superdiagonal filtration. It is a pre-simp
lemma, firing before membership is unfolded into entries by
`TauCeti.UpperUnitriangularGroup.mem_superdiagonalSubgroup_iff`. -/
@[simp↓]
theorem reversal_mem_superdiagonalSubgroup_iff {r : ℕ} {g : upperUnitriangularGroup (Fin m) R} :
    reversal R m g ∈ superdiagonalSubgroup (R := R) r ↔ g ∈ superdiagonalSubgroup (R := R) r := by
  suffices h : ∀ g : upperUnitriangularGroup (Fin m) R, g ∈ superdiagonalSubgroup (R := R) r →
      reversal R m g ∈ superdiagonalSubgroup (R := R) r from
    ⟨fun hg ↦ reversal_reversal g ▸ h _ hg, h g⟩
  intro g hg
  have hinv := (mem_superdiagonalSubgroup_iff r _).1 ((superdiagonalSubgroup r).inv_mem hg)
  rw [mem_superdiagonalSubgroup_iff]
  intro i j hij
  have := hinv j.rev i.rev (by simp only [Fin.val_rev]; omega)
  rw [coe_reversal_apply, ← Subgroup.coe_inv, this, ← antitranspose_apply 1 i j,
    Matrix.antitranspose_one]

/-- The reversal maps each term `U^r` of the superdiagonal filtration onto itself. -/
theorem map_reversal_superdiagonalSubgroup (r : ℕ) :
    (superdiagonalSubgroup (R := R) (n := m) r).map
        (reversal R m : upperUnitriangularGroup (Fin m) R →* upperUnitriangularGroup (Fin m) R) =
      superdiagonalSubgroup r :=
  Subgroup.map_equiv_eq_of_forall_mem_iff (reversal R m) fun _ ↦
    reversal_mem_superdiagonalSubgroup_iff

variable (R m) in
/-- The restriction of the reversal to the term `U^r` of the superdiagonal filtration. -/
def superdiagonalReversal (r : ℕ) :
    superdiagonalSubgroup (R := R) (n := m) r ≃* superdiagonalSubgroup (R := R) (n := m) r :=
  Subgroup.congrOfMapEq (reversal R m) (map_reversal_superdiagonalSubgroup r)

/-- The restricted reversal is the reversal of `Uₘ(R)`. -/
@[simp]
theorem coe_superdiagonalReversal (r : ℕ) (Q : superdiagonalSubgroup (R := R) (n := m) r) :
    (superdiagonalReversal R m r Q : upperUnitriangularGroup (Fin m) R) =
      reversal R m (Q : upperUnitriangularGroup (Fin m) R) :=
  Subgroup.coe_congrOfMapEq_apply _ _ Q

/-- The restricted reversal is an involution. -/
@[simp]
theorem superdiagonalReversal_superdiagonalReversal (r : ℕ)
    (Q : superdiagonalSubgroup (R := R) (n := m) r) :
    superdiagonalReversal R m r (superdiagonalReversal R m r Q) = Q :=
  Subtype.ext (by rw [coe_superdiagonalReversal, coe_superdiagonalReversal, reversal_reversal])

/-- The restricted reversal is its own inverse automorphism. -/
@[simp]
theorem superdiagonalReversal_symm (r : ℕ) :
    (superdiagonalReversal R m r).symm = superdiagonalReversal R m r :=
  MulEquiv.ext fun Q ↦ by
    rw [MulEquiv.symm_apply_eq, superdiagonalReversal_superdiagonalReversal]

end CommRing

/-! ### The induced involutions of the adjacent quotient and the abelianized stabilizer -/

section Ring

variable [Ring R]

variable (R n) in
/-- The involution `τ(a)ᵢ = -a_{rev i}` of the adjacent quotient `A = Rⁿ` induced by the reversal
(`TauCeti.UpperUnitriangularGroup.adjacentHom_reversal`). -/
def adjacentReversal : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.negFunLeft R R Fin.rev_involutive

/-- The `i`-th coordinate of `τ(a)` is `-a_{rev i}`. -/
@[simp]
theorem adjacentReversal_apply (a : Fin n → R) (i : Fin n) :
    adjacentReversal R n a i = -a i.rev :=
  LinearEquiv.negFunLeft_apply _ a i

/-- The involution of the adjacent quotient sends the basis vector `c eᵢ` to `-c e_{rev i}`. -/
@[simp]
theorem adjacentReversal_single (i : Fin n) (c : R) :
    adjacentReversal R n (Pi.single i c) = Pi.single i.rev (-c) :=
  LinearEquiv.negFunLeft_single _ i c

/-- The involution of the adjacent quotient is an involution. -/
@[simp]
theorem adjacentReversal_adjacentReversal (a : Fin n → R) :
    adjacentReversal R n (adjacentReversal R n a) = a :=
  LinearEquiv.negFunLeft_negFunLeft _ a

/-- The involution of the adjacent quotient is its own inverse. -/
@[simp]
theorem adjacentReversal_symm : (adjacentReversal R n).symm = adjacentReversal R n :=
  LinearEquiv.negFunLeft_symm _

/-- The reversal `(i, j) ↦ (rev j, rev i)` of a position of distance two or three, which preserves
the distance. -/
def StabilizerPosition.rev (p : StabilizerPosition n) : StabilizerPosition n :=
  ⟨(p.val.2.rev, p.val.1.rev), by
    have := p.property
    have := p.val.2.isLt
    simp only [Fin.val_rev]
    omega⟩

/-- The reversed position of `(i, j)` is `(rev j, rev i)`. -/
@[simp]
theorem StabilizerPosition.val_rev (p : StabilizerPosition n) :
    p.rev.val = (p.val.2.rev, p.val.1.rev) :=
  (rfl)

/-- Reversing a position twice gives back the position. -/
@[simp]
theorem StabilizerPosition.rev_rev (p : StabilizerPosition n) : p.rev.rev = p :=
  Subtype.ext (by simp)

variable (R n) in
/-- The involution `τ(b)_{ij} = -b_{rev j, rev i}` of the coordinates of the abelianized stabilizer
`B = U^2 ⧸ U^4` induced by the reversal
(`TauCeti.UpperUnitriangularGroup.stabilizerHom_superdiagonalReversal`). -/
def stabilizerReversal : (StabilizerPosition n → R) ≃ₗ[R] (StabilizerPosition n → R) :=
  LinearEquiv.negFunLeft R R StabilizerPosition.rev_rev

/-- The coordinate of `τ(b)` at `(i, j)` is `-b_{rev j, rev i}`. -/
@[simp]
theorem stabilizerReversal_apply (b : StabilizerPosition n → R) (p : StabilizerPosition n) :
    stabilizerReversal R n b p = -b p.rev :=
  LinearEquiv.negFunLeft_apply _ b p

/-- The involution of the abelianized stabilizer sends the basis vector `c e_{ij}` to
`-c e_{rev j, rev i}`. -/
@[simp]
theorem stabilizerReversal_single (p : StabilizerPosition n) (c : R) :
    stabilizerReversal R n (Pi.single p c) = Pi.single p.rev (-c) :=
  LinearEquiv.negFunLeft_single _ p c

/-- The involution of the abelianized stabilizer is an involution. -/
@[simp]
theorem stabilizerReversal_stabilizerReversal (b : StabilizerPosition n → R) :
    stabilizerReversal R n (stabilizerReversal R n b) = b :=
  LinearEquiv.negFunLeft_negFunLeft _ b

/-- The involution of the abelianized stabilizer is its own inverse. -/
@[simp]
theorem stabilizerReversal_symm : (stabilizerReversal R n).symm = stabilizerReversal R n :=
  LinearEquiv.negFunLeft_symm _

end Ring

/-! ### Compatibility with the adjacent quotient and the abelianized stabilizer -/

section CommRing

variable [CommRing R]

/-- The adjacent entries of the reversal of `g` are those of `g`, reversed and negated. -/
@[simp]
theorem adjacentHom_reversal (g : upperUnitriangularGroup (Fin (n + 1)) R) :
    adjacentHom R n (reversal R (n + 1) g) =
      Multiplicative.ofAdd (adjacentReversal R n (adjacentHom R n g).toAdd) := by
  refine Multiplicative.toAdd.injective (funext fun i ↦ ?_)
  rw [toAdd_adjacentHom_apply, coe_reversal_apply, Fin.rev_succ, Fin.rev_castSucc, toAdd_ofAdd,
    adjacentReversal_apply, ← Subgroup.coe_inv, ← toAdd_adjacentHom_apply, map_inv, toAdd_inv,
    Pi.neg_apply]

/-- The character with coefficients `a`, evaluated at the reversal of `g`, is the character with the
reversed coefficients, evaluated at `g⁻¹`. -/
theorem adjacentChar_reversal {M : Type*} [Monoid M] (ψ : AddChar R M) (a : Fin n → R)
    (g : upperUnitriangularGroup (Fin (n + 1)) R) :
    adjacentChar ψ a (reversal R (n + 1) g) = adjacentChar ψ (a ∘ Fin.rev) g⁻¹ := by
  rw [adjacentChar_apply, adjacentChar_apply]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp [Fin.rev_succ, Fin.rev_castSucc]

/-- The character `u ↦ ψ (∑ᵢ uᵢ,ᵢ₊₁)`, evaluated at the reversal of `g`, is the character of the
inverse of `ψ`, evaluated at `g`. -/
theorem adjacentChar_one_reversal {M : Type*} [CommMonoid M] (ψ : AddChar R M)
    (g : upperUnitriangularGroup (Fin (n + 1)) R) :
    adjacentChar ψ 1 (reversal R (n + 1) g) = adjacentChar ψ⁻¹ 1 g := by
  rw [adjacentChar_reversal, Pi.one_comp, adjacentChar_apply_inv]

/-- The coordinates of the reversal of `Q ∈ U^2` in the abelianized stabilizer are those of `Q`,
reversed and negated. -/
@[simp]
theorem stabilizerHom_superdiagonalReversal (Q : superdiagonalSubgroup (R := R) (n := n + 1) 2) :
    stabilizerHom R n (superdiagonalReversal R (n + 1) 2 Q) =
      Multiplicative.ofAdd (stabilizerReversal R n (stabilizerHom R n Q).toAdd) := by
  refine Multiplicative.toAdd.injective (funext fun p ↦ ?_)
  -- The coordinates of `Q⁻¹` are the negatives of those of `Q`.
  have hinv := congrFun (congrArg Multiplicative.toAdd (map_inv (stabilizerHom R n) Q)) p.rev
  simp only [toAdd_inv, Pi.neg_apply, toAdd_stabilizerHom_apply, StabilizerPosition.val_rev,
    Subgroup.coe_inv] at hinv
  rw [toAdd_stabilizerHom_apply, coe_superdiagonalReversal, coe_reversal_apply, toAdd_ofAdd,
    stabilizerReversal_apply, hinv, toAdd_stabilizerHom_apply, StabilizerPosition.val_rev]

/-- The reversal commutes with conjugation: `τ(g Q g⁻¹) = τ(g) τ(Q) τ(g)⁻¹` for `Q ∈ U^r`. -/
@[simp]
theorem superdiagonalReversal_conjNormal {r : ℕ} (g : upperUnitriangularGroup (Fin m) R)
    (Q : superdiagonalSubgroup (R := R) (n := m) r) :
    superdiagonalReversal R m r (MulAut.conjNormal g Q) =
      MulAut.conjNormal (reversal R m g) (superdiagonalReversal R m r Q) :=
  Subtype.ext (by simp only [coe_superdiagonalReversal, MulAut.conjNormal_apply, map_mul, map_inv])

/-- **The reversal is compatible with the action of `A` on `B`:** `τ(a • b) = τ(a) • τ(b)`. -/
theorem stabilizerReversal_stabilizerRep (a : Multiplicative (Fin n → R))
    (b : StabilizerPosition n → R) :
    stabilizerReversal R n (stabilizerRep R n a b) =
      stabilizerRep R n (Multiplicative.ofAdd (adjacentReversal R n a.toAdd))
        (stabilizerReversal R n b) := by
  -- Realise `a • b` as the coordinates of a conjugate `S Q S⁻¹` and apply the reversal to it.
  have key := congrArg Multiplicative.toAdd (stabilizerHom_superdiagonalReversal
    (MulAut.conjNormal (sparseLift R a.toAdd) (stabilizerLift R b)))
  rw [superdiagonalReversal_conjNormal, stabilizerHom_conjNormal, stabilizerHom_conjNormal,
    adjacentHom_reversal, stabilizerHom_superdiagonalReversal, adjacentHom_sparseLift,
    stabilizerHom_stabilizerLift] at key
  simp only [toAdd_ofAdd, ofAdd_toAdd] at key
  exact key.symm

/-! ### Conjugacy classes of `U^2` -/

/-- **The reversal is compatible with the action of `A` on the conjugacy classes of `U^2`.** For
`g ∈ U` and `Q ∈ U^2`, the reversal of `g Q g⁻¹` is conjugate in `U^2` to the conjugate of `τ(Q)`
by the sparse lift of `τ(a)`, for `a` the adjacent entries of `g`. The sparse lift of `τ(a)` is in
general not `τ(g)`, but the two differ by an element of `U^2`. -/
theorem isConj_superdiagonalReversal_conjNormal (g : upperUnitriangularGroup (Fin (n + 1)) R)
    (Q : superdiagonalSubgroup (R := R) (n := n + 1) 2) :
    IsConj (superdiagonalReversal R (n + 1) 2 (MulAut.conjNormal g Q))
      (MulAut.conjNormal (sparseLift R (adjacentReversal R n (adjacentHom R n g).toAdd))
        (superdiagonalReversal R (n + 1) 2 Q)) := by
  rw [superdiagonalReversal_conjNormal]
  -- `h⁻¹ τ(g)`, for `h` the sparse lift, has trivial adjacent entries, so lies in `U^2`.
  refine MulAut.isConj_conjNormal_of_inv_mul_mem ?_ _
  rw [← ker_adjacentHom, MonoidHom.mem_ker, map_mul, map_inv, adjacentHom_reversal,
    adjacentHom_sparseLift, inv_mul_cancel]

/-- **The reversal carries fixed conjugacy classes to fixed conjugacy classes.** If conjugation by
the sparse lift of `a` fixes the conjugacy class of `Q` in `U^2`, then conjugation by the sparse
lift of `τ(a)` fixes the conjugacy class of `τ(Q)`. -/
theorem isConj_conjNormal_sparseLift_adjacentReversal {a : Fin n → R}
    {Q : superdiagonalSubgroup (R := R) (n := n + 1) 2}
    (hQ : IsConj (MulAut.conjNormal (sparseLift R a) Q) Q) :
    IsConj (MulAut.conjNormal (sparseLift R (adjacentReversal R n a))
      (superdiagonalReversal R (n + 1) 2 Q)) (superdiagonalReversal R (n + 1) 2 Q) := by
  have h := isConj_superdiagonalReversal_conjNormal (sparseLift R a) Q
  rw [adjacentHom_sparseLift, toAdd_ofAdd] at h
  exact h.symm.trans ((superdiagonalReversal R (n + 1) 2).toMonoidHom.map_isConj hQ)

end CommRing

end TauCeti.UpperUnitriangularGroup
