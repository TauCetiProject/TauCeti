/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Units in relative `K₁`, and ideals in the Jacobson radical

For a two-sided ideal `I` of a ring `R`, write `U(R, I)` for the group of units `u` with
`u ≡ 1 mod I`, the principal unit group `Ideal.principalUnitGroup` of `I`; it is the kernel of the
reduction `Rˣ → (R ⧸ I)ˣ` (`Ideal.principalUnitGroup_eq_ker_unitsMap`). The invertible `1 × 1`
matrix `(u)` of `u ∈ U(R, I)` is congruent to the identity modulo `I`, which gives the
homomorphism

  `U(R, I) →* K₁(R, I)`, `u ↦ [(u)]`,

lifting `TauCeti.AlgebraicK1.ofUnits` along the forgetful map `K₁(R, I) → K₁(R)`.

When `I` lies in the Jacobson radical of `R`, this homomorphism is surjective. Indeed, an invertible
matrix `g` congruent to the identity modulo `I` has a corner entry `a ≡ 1 mod I`, a unit since `I`
lies in the Jacobson radical. The rest of the first row and column has entries in `I`, so it is
cleared by relative elementary matrices of `E_∞(R, I)`, which leaves the block diagonal matrix of
`(a)` and of the Schur complement of `a`, again congruent to the identity. Conjugation in `GL_∞(R)`
fixes the classes of `K₁(R, I)` by the relative Whitehead lemma, so this block diagonal matrix has
the class `[(a)]` times the class of the Schur complement, and induction on the size concludes.
Over a commutative ring, the relative determinant then identifies `K₁(R, I)` with `U(R, I)`.

## Main definitions

* `TauCeti.idealAlgebraicK1.ofUnits`: the homomorphism `U(R, I) →* K₁(R, I)`, `u ↦ [(u)]`.

## Main results

* `TauCeti.StableGeneralLinearGroup.of_scalar_mem_congruenceSubgroup_iff`: the `1 × 1` matrix `(u)`
  lies in `GL_∞(R, I)` exactly when `u ≡ 1 mod I`.
* `TauCeti.idealAlgebraicK1.toAlgebraicK1_ofUnits`: `[(u)] ∈ K₁(R, I)` maps to `[(u)] ∈ K₁(R)`.
* `TauCeti.idealAlgebraicK1.map_ofUnits`: `u ↦ [(u)]` is natural in morphisms of pairs.
* `TauCeti.idealAlgebraicK1.ofUnits_surjective_of_le_jacobson`: if `I` lies in the Jacobson
  radical, every class of `K₁(R, I)` is the class `[(u)]` of a unit `u ≡ 1 mod I`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Lemma 2.4.
-/

public section

noncomputable section

open Matrix TwoSidedIdeal

namespace TauCeti

variable {R S : Type*} [Ring R] [Ring S]

namespace StableGeneralLinearGroup

variable {I : TwoSidedIdeal R}

/-- The `1 × 1` matrix `(u)` of a unit `u` lies in `GL_∞(R, I)` exactly when `u ≡ 1 mod I`. -/
theorem of_scalar_mem_congruenceSubgroup_iff {u : Rˣ} :
    of R 1 (GeneralLinearGroup.scalar (Fin 1) u) ∈ congruenceSubgroup I ↔
      u ∈ I.asIdeal.principalUnitGroup := by
  rw [of_mem_congruenceSubgroup_iff, Ideal.mem_principalUnitGroup, mem_asIdeal]
  simp [Fin.forall_fin_one]

/-! ### Classes modulo `E_∞(R, I)` -/

/-- Conjugation in `GL_∞(R)` fixes the class modulo `E_∞(R, I)` of an element of `GL_∞(R, I)`. -/
private theorem mk'_mul_mul_inv {g : StableGeneralLinearGroup R} (hg : g ∈ congruenceSubgroup I)
    (h : StableGeneralLinearGroup R) :
    QuotientGroup.mk' (relativeElementarySubgroup I) (h * g * h⁻¹) =
      QuotientGroup.mk' (relativeElementarySubgroup I) g := by
  -- `(h g h⁻¹)⁻¹ g` is the inverse of the commutator of `g⁻¹ ∈ GL_∞(R, I)` and `h`.
  have hc := inv_mem (commutatorElement_mem_relativeElementarySubgroup (inv_mem hg) h)
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  simpa only [commutatorElement_def, _root_.mul_inv_rev, inv_inv, mul_assoc] using hc

/-- Relabelling the indices does not change the class modulo `E_∞(R, I)` of an element of
`GL_∞(R, I)`. -/
private theorem mk'_of_reindexGL {m n : ℕ} (e : Fin m ≃ Fin n) {w : GL (Fin m) R}
    (hw : of R m w ∈ congruenceSubgroup I) :
    QuotientGroup.mk' (relativeElementarySubgroup I) (of R n (e.reindexGL R w)) =
      QuotientGroup.mk' (relativeElementarySubgroup I) (of R m w) := by
  obtain rfl : m = n := by simpa using Fintype.card_congr e
  rw [← permutationGL_mul_mul_inv, map_mul (of R m), map_mul (of R m), map_inv (of R m),
    mk'_mul_mul_inv hw]

/-- Modulo `E_∞(R, I)`, the block sum `u ⊞ v` is the product of `u` and `v` when `v` lies in
`GL_∞(R, I)`. -/
private theorem mk'_of_blockSumGL {m n : ℕ} (u : GL (Fin m) R) {v : GL (Fin n) R}
    (hv : of R n v ∈ congruenceSubgroup I) :
    QuotientGroup.mk' (relativeElementarySubgroup I) (of R (m + n) (blockSumGL R (u, v))) =
      QuotientGroup.mk' (relativeElementarySubgroup I) (of R m u) *
        QuotientGroup.mk' (relativeElementarySubgroup I) (of R n v) := by
  have hv' : of R (n + m) (stabilizeGL R (Nat.le_add_right n m) v) ∈ congruenceSubgroup I := by
    rwa [of_stabilizeGL]
  rw [← Prod.fst_mul_snd (u, v), map_mul, map_mul, map_mul, blockSumGL_one_right,
    blockSumGL_one_left, of_stabilizeGL, mk'_of_reindexGL _ hv', of_stabilizeGL]

/-! ### Row reduction modulo an ideal in the Jacobson radical -/

/-- An invertible matrix indexed by `Fin 1 ⊕ Fin n` and congruent to the identity modulo an
ideal in the Jacobson radical is the block matrix `fromBlocks (a) Y Z W` of a unit
`a ≡ 1 mod I`. -/
private theorem exists_coe_eq_fromBlocks (hI : I.asIdeal ≤ Ring.jacobson R) {n : ℕ}
    {g : GL (Fin 1 ⊕ Fin n) R}
    (hg : ∀ i j, (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R) i j -
      (1 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R) i j ∈ I) :
    ∃ a ∈ I.asIdeal.principalUnitGroup, (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R) =
      fromBlocks (GeneralLinearGroup.scalar (Fin 1) a : Matrix (Fin 1) (Fin 1) R)
        (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R).toBlocks₁₂
        (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R).toBlocks₂₁
        (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R).toBlocks₂₂ := by
  have ha : (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R) (.inl 0) (.inl 0) - 1 ∈ I := by
    simpa using hg (.inl 0) (.inl 0)
  -- The corner entry is `1 + (a - 1)` with `a - 1` in the Jacobson radical, hence a unit.
  have hunit := (Ring.isUnit_add_iff_of_mem_jacobson (a := 1) (hI (mem_asIdeal.2 ha))).2 isUnit_one
  rw [add_sub_cancel] at hunit
  refine ⟨hunit.unit, by simpa using ha, ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R)]
  congr 1
  ext i j
  simp [Subsingleton.elim i 0, Subsingleton.elim j 0, toBlocks₁₁]

/-- **One step of row reduction.** An invertible matrix indexed by `Fin 1 ⊕ Fin n` and congruent
to the identity modulo an ideal `I` in the Jacobson radical is, modulo `E_∞(R, I)`, the product of
the `1 × 1` matrix `(a)` of its corner entry `a ≡ 1 mod I` and of the Schur complement of `a`, an
invertible matrix of size `n` congruent to the identity. -/
private theorem exists_mk'_ofEquiv_eq_mul (hI : I.asIdeal ≤ Ring.jacobson R) {n : ℕ}
    {g : GL (Fin 1 ⊕ Fin n) R}
    (hg : ∀ i j, (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R) i j -
      (1 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R) i j ∈ I) :
    ∃ a ∈ I.asIdeal.principalUnitGroup, ∃ v : GL (Fin n) R, of R n v ∈ congruenceSubgroup I ∧
      QuotientGroup.mk' (relativeElementarySubgroup I) (ofEquiv R finSumFinEquiv g) =
        QuotientGroup.mk' (relativeElementarySubgroup I)
            (of R 1 (GeneralLinearGroup.scalar (Fin 1) a)) *
          QuotientGroup.mk' (relativeElementarySubgroup I) (of R n v) := by
  obtain ⟨a, ha, hga⟩ := exists_coe_eq_fromBlocks hI hg
  set G := (g : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R)
  set u := GeneralLinearGroup.scalar (Fin 1) a
  have hY (i j) : G.toBlocks₁₂ i j ∈ I.asIdeal := by
    simpa [G, toBlocks₁₂] using hg (.inl i) (.inr j)
  have hZ (i j) : G.toBlocks₂₁ i j ∈ I.asIdeal := by
    simpa [G, toBlocks₂₁] using hg (.inr i) (.inl j)
  have hW (i j) : G.toBlocks₂₂ i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I := by
    simpa [G, toBlocks₂₂, Matrix.one_apply] using hg (.inr i) (.inr j)
  -- The Schur complement `v = W - Z u⁻¹ Y` of the corner is invertible and congruent to `1`.
  have hv := GeneralLinearGroup.isUnit_sub_mul_mul_of_coe_eq_fromBlocks hga
  have hvI : of R n hv.unit ∈ congruenceSubgroup I := of_mem_congruenceSubgroup_iff.2 fun i j ↦ by
    rw [IsUnit.unit_spec, Matrix.sub_apply, sub_right_comm]
    exact sub_mem (hW i j)
      (mem_asIdeal.1 (Matrix.mul_apply_mem_right (Matrix.mul_apply_mem_right hZ _) _ i j))
  refine ⟨a, ha, hv.unit, hvI, ?_⟩
  -- The off-diagonal blocks of Gaussian elimination have entries in `I`.
  have hL := ofEquiv_lowerBlockGL_mem_relativeElementarySubgroup finSumFinEquiv fun i j ↦
    mem_asIdeal.1 (Matrix.mul_apply_mem_right hZ (↑u⁻¹ : Matrix (Fin 1) (Fin 1) R) i j)
  have hU := ofEquiv_upperBlockGL_mem_relativeElementarySubgroup finSumFinEquiv fun i j ↦
    mem_asIdeal.1 (Matrix.mul_apply_mem_left hY (↑u⁻¹ : Matrix (Fin 1) (Fin 1) R) i j)
  rw [← QuotientGroup.ker_mk' (relativeElementarySubgroup I), MonoidHom.mem_ker] at hL hU
  rw [GeneralLinearGroup.eq_lowerBlockGL_mul_fromBlocksGL_mul_upperBlockGL hga hv.unit_spec,
    map_mul (ofEquiv R _), map_mul (ofEquiv R _), map_mul, map_mul, hL, hU, one_mul, mul_one,
    ofEquiv_apply]
  -- `fromBlocksGL (u, v)` relabelled along `Fin 1 ⊕ Fin n ≃ Fin (1 + n)` is the block sum `u ⊞ v`.
  have hblock :
      finSumFinEquiv.reindexGL R (fromBlocksGL (u, hv.unit)) = blockSumGL R (u, hv.unit) :=
    Units.ext (by simp [coe_blockSumGL, reindex_apply])
  rw [hblock]
  exact mk'_of_blockSumGL u hvI

/-- **Row reduction modulo an ideal in the Jacobson radical.** Modulo `E_∞(R, I)`, every
invertible matrix congruent to the identity modulo an ideal `I` in the Jacobson radical is the
`1 × 1` matrix `(a)` of a unit `a ≡ 1 mod I`. -/
private theorem exists_mk'_of_eq (hI : I.asIdeal ≤ Ring.jacobson R) :
    ∀ (n : ℕ) (g : GL (Fin n) R), of R n g ∈ congruenceSubgroup I →
      ∃ a ∈ I.asIdeal.principalUnitGroup,
        QuotientGroup.mk' (relativeElementarySubgroup I) (of R n g) =
          QuotientGroup.mk' (relativeElementarySubgroup I)
            (of R 1 (GeneralLinearGroup.scalar (Fin 1) a))
  | 0, g, _ => ⟨1, one_mem _, by simp [Subsingleton.elim g 1]⟩
  | n + 1, g, hg => by
    -- Relabel the indices with the corner first, along `Fin 1 ⊕ Fin n ≃ Fin (1 + n)`.
    set g' := finSumFinEquiv.symm.reindexGL R ((finCongr (add_comm n 1)).reindexGL R g)
    have hgg' : ofEquiv R finSumFinEquiv g' =
        of R (1 + n) ((finCongr (add_comm n 1)).reindexGL R g) := by
      simp [g', ofEquiv_apply]
    have hg' : ofEquiv R finSumFinEquiv g' ∈ congruenceSubgroup I := by
      rw [hgg', ← ofEquiv_apply]
      exact (ofEquiv_mem_congruenceSubgroup_iff _).2 (of_mem_congruenceSubgroup_iff.1 hg)
    obtain ⟨a, ha, v, hv, hav⟩ :=
      exists_mk'_ofEquiv_eq_mul hI ((ofEquiv_mem_congruenceSubgroup_iff _).1 hg')
    obtain ⟨b, hb, hvb⟩ := exists_mk'_of_eq hI n v hv
    refine ⟨a * b, mul_mem ha hb, ?_⟩
    rw [← mk'_of_reindexGL (finCongr (add_comm n 1)) hg, ← hgg', hav, hvb]
    simp only [map_mul]

end StableGeneralLinearGroup

open StableGeneralLinearGroup

/-! ### The units of relative `K₁` -/

namespace idealAlgebraicK1

variable (I : TwoSidedIdeal R)

/-- The class `[(u)] ∈ K₁(R, I)` of the invertible `1 × 1` matrix `(u)` of a unit `u ≡ 1 mod I`:
the homomorphism `U(R, I) →* K₁(R, I)`. -/
def ofUnits : I.asIdeal.principalUnitGroup →* idealAlgebraicK1 I :=
  (mk I).comp <| ((of R 1).comp ((GeneralLinearGroup.scalar (Fin 1)).comp
    I.asIdeal.principalUnitGroup.subtype)).codRestrict _ fun u ↦
      of_scalar_mem_congruenceSubgroup_iff.2 u.property

variable {I}

/-- `ofUnits` sends `u ∈ U(R, I)` to the class of the `1 × 1` matrix `(u)`. -/
theorem ofUnits_apply (u : I.asIdeal.principalUnitGroup) :
    ofUnits I u = mk I ⟨of R 1 (GeneralLinearGroup.scalar (Fin 1) u),
      of_scalar_mem_congruenceSubgroup_iff.2 u.property⟩ :=
  (rfl)

/-- Under the forgetful map `K₁(R, I) → K₁(R)`, the class `[(u)]` of `u ∈ U(R, I)` goes to the
class `[(u)]` of the unit `u`. -/
@[simp]
theorem toAlgebraicK1_ofUnits (u : I.asIdeal.principalUnitGroup) :
    toAlgebraicK1 I (ofUnits I u) = AlgebraicK1.ofUnits R u := by
  rw [ofUnits_apply, toAlgebraicK1_mk, AlgebraicK1.ofUnits_apply, AlgebraicK1.mk_apply]

/-- The homomorphism `u ↦ [(u)]` is natural in morphisms of pairs `(R, I) → (S, J)`. -/
@[simp]
theorem map_ofUnits {J : TwoSidedIdeal S} (f : R →+* S) (h : I ≤ J.comap f)
    (u : I.asIdeal.principalUnitGroup) :
    map f h (ofUnits I u) = ofUnits J (Ideal.principalUnitGroupMap f
      (fun x hx ↦ by simpa using (mem_comap f).1 (h (mem_asIdeal.1 hx))) u) := by
  simp only [ofUnits_apply, map_mk]
  refine congrArg (mk J) (Subtype.ext ?_)
  simp only [map_of]
  congr 1
  ext i j
  simp [Subsingleton.elim i j]

/-- **Relative `K₁` of an ideal in the Jacobson radical comes from units.** If the two-sided
ideal `I` lies in the Jacobson radical of `R`, every class of `K₁(R, I)` is the class `[(u)]` of
the `1 × 1` matrix of a unit `u ≡ 1 mod I`. -/
theorem ofUnits_surjective_of_le_jacobson (hI : I.asIdeal ≤ Ring.jacobson R) :
    Function.Surjective (ofUnits I) := by
  intro x
  obtain ⟨n, g, hg, rfl⟩ := exists_mk_of x
  obtain ⟨a, ha, hga⟩ := exists_mk'_of_eq hI n g hg
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hga
  exact ⟨⟨a, ha⟩, by rw [ofUnits_apply]; exact (mk_eq_mk_iff.2 hga).symm⟩

end idealAlgebraicK1

end TauCeti
