/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.MilnorBoundary
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Prod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AlgebraicK1
public import TauCeti.RingTheory.MilnorSquare.Idempotent

/-!
# The Milnor boundary at the projective K₀ of a pullback

For a pullback `D = A₁ ×_Q A₂` with one surjective leg, the sequence

```text
K₁(Q) ──δ──▶ K₀(D) ──(K₀(p₁), K₀(p₂))──▶ K₀(A₁) × K₀(A₂)
```

is exact at `K₀(D)` (`RingHom.ker_prod_map_eq_range_milnorBoundary`).

The matrix formula `RingHom.milnorBoundary_mkOfFintype_eq_sub` expresses the boundary as
`[E] - [1]`, where `E` is the Milnor idempotent for any pair of local bases whose transition
is block diagonal with first block `u`. A lift of `diag(u,u⁻¹)` along either leg supplies
such bases. Conversely, write a class in the kernel as `[p] - [1]`. Add a common free summand
to make the images of `p` equivalent to identity matrices over both endpoints, then pad by
zeros to make those equivalences conjugacies. The two conjugating matrices recover `E`
and the first block of their transition gives the desired preimage.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, §§2–3.
* C. A. Weibel, *The K-book*, Chapter II, §2.9 and Chapter III, Theorem 2.6.
-/

public section

noncomputable section

open Matrix TauCeti TauCeti.IdempotentMonoid

namespace RingHom

universe w w₁ w₂ z

section Formula

variable {A₁ : Type w₁} {A₂ : Type w₂} {Q : Type z} [Ring A₁] [Ring A₂] [Ring Q]
  {π₁ : A₁ →+* Q} {π₂ : A₂ →+* Q} (h : Function.Surjective π₁ ∨ Function.Surjective π₂)
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {X : GL (n ⊕ m) A₁} {Y : GL (n ⊕ m) A₂} {u : GL n Q} {v : GL m Q}

/-- **Matrix formula for the Milnor boundary.** If `π₁(X) = π₂(Y) diag(u,v)`, then the
boundary of `[u]` is the class of the Milnor idempotent minus the free class of size `n`.
In particular, with `Y = 1`, any invertible lift of `diag(u,v)` along `π₁` gives the same
class, independently of the lift and the complementary block `v`. The free class is also
represented by `diag(1,0)` by `TauCeti.IdempotentMonoid.mk_fromBlocks_zero_right`. -/
theorem milnorBoundary_mkOfFintype_eq_sub
    (hXY : Units.map π₁.mapMatrix.toMonoidHom X =
      Units.map π₂.mapMatrix.toMonoidHom Y * fromBlocksGL (u, v)) :
    milnorBoundary π₁ π₂ h (Additive.ofMul (AlgebraicK1.mkOfFintype Q n u)) =
      toKZero _ (IdempotentMonoid.mk
        (milnorIdempotent π₁ π₂ hXY) (isIdempotentElem_milnorIdempotent hXY)) -
        toKZero _ (IdempotentMonoid.mk (1 : Matrix n n (π₁.pullback π₂)) .one) := by
  rw [AlgebraicK1.mkOfFintype_apply, milnorBoundary_mk, ← kZeroEquiv_of, ← kZeroEquiv_of]
  congr 1
  · symm
    refine kZeroEquiv_of_mk _ _ ?_
    rw [patchedFiniteProjective_obj]
    exact (patchedSubgroupReindexEquiv π₁ π₂ (Fintype.equivFin n) u).symm.trans
      (patchedSubgroupEquivRangeMilnorIdempotent hXY)
  · rw [← kZeroEquiv_of_mk_one]
    congr 2
    exact mk_eq_mk (by simpa using
      (idempotentEquivalent_submatrix (IsIdempotentElem.one (M := Matrix n n (π₁.pullback π₂)))
        (Fintype.equivFin n).symm).symm)

end Formula

section Exact

variable {A₁ A₂ : Type w} {Q : Type z} [Ring A₁] [Ring A₂] [Ring Q]
  {π₁ : A₁ →+* Q} {π₂ : A₂ →+* Q} (h : Function.Surjective π₁ ∨ Function.Surjective π₂)

private theorem prod_map_milnorBoundary_of_transition
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {X : GL (n ⊕ m) A₁} {Y : GL (n ⊕ m) A₂} {u : GL n Q} {v : GL m Q}
    (hXY : Units.map π₁.mapMatrix.toMonoidHom X =
      Units.map π₂.mapMatrix.toMonoidHom Y * fromBlocksGL (u, v)) :
    ((KZero.map (π₁.pullbackFst π₂)).prod (KZero.map (π₁.pullbackSnd π₂)))
      (milnorBoundary π₁ π₂ h (Additive.ofMul (AlgebraicK1.mkOfFintype Q n u))) = 0 := by
  rw [milnorBoundary_mkOfFintype_eq_sub h hXY, AddMonoidHom.prod_apply]
  apply Prod.ext <;>
    simp only [Prod.fst_zero, Prod.snd_zero, map_sub, ← kZeroEquiv_of,
      KZero.map_kZeroEquiv_of_mk, sub_eq_zero] <;>
    congr 2 <;>
    rw [mk_eq_mk_iff] <;>
    simp only [milnorIdempotent_map_fst, milnorIdempotent_map_snd,
      Matrix.map_one _ (map_zero _) (map_one _)] <;>
    exact (idempotentEquivalent_conj
      (IsIdempotentElem.one.fromBlocks_zero₁₂_zero₂₁ .zero) _).symm.trans
        (IsIdempotentElem.one.idempotentEquivalent_fromBlocks_zero_right m)

/-- A boundary class restricts to zero over both endpoints of the Milnor square. -/
theorem prod_map_milnorBoundary (x : Additive (AlgebraicK1 Q)) :
    ((KZero.map (π₁.pullbackFst π₂)).prod (KZero.map (π₁.pullbackSnd π₂)))
      (milnorBoundary π₁ π₂ h x) = 0 := by
  obtain ⟨x, rfl⟩ := Additive.ofMul.surjective x
  obtain ⟨k, u, rfl⟩ := AlgebraicK1.exists_mk x
  rw [← AlgebraicK1.mkOfFintype_fin]
  rcases h with h₁ | h₂
  · obtain ⟨X, -, hX⟩ :=
      π₁.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq_fromBlocksGL_inv h₁ u
    exact prod_map_milnorBoundary_of_transition (.inl h₁) (X := X) (Y := 1) (v := u⁻¹)
      (by rw [map_one, one_mul, hX])
  · obtain ⟨Y, -, hY⟩ :=
      π₂.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq_fromBlocksGL_inv h₂ u
    exact prod_map_milnorBoundary_of_transition (.inr h₂) (X := 1) (Y := Y⁻¹) (v := u⁻¹)
      (by rw [map_one, map_inv, hY, inv_mul_cancel])

/-- An idempotent whose endpoint images are both equivalent to the identity of size `n`
comes from a transition matrix of that size, after subtracting the free class. -/
private theorem sub_mem_range_milnorBoundary_of_idempotentEquivalent
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {p : Matrix m m (π₁.pullback π₂)} (hp : IsIdempotentElem p)
    (h₁ : IdempotentEquivalent (p.map (π₁.pullbackFst π₂)) (1 : Matrix n n A₁))
    (h₂ : IdempotentEquivalent (p.map (π₁.pullbackSnd π₂)) (1 : Matrix n n A₂)) :
    toKZero _ (IdempotentMonoid.mk p hp) -
      toKZero _ (IdempotentMonoid.mk (1 : Matrix n n (π₁.pullback π₂)) .one) ∈
        (milnorBoundary π₁ π₂ h).range := by
  classical
  obtain ⟨X, hX⟩ := h₁.symm.exists_units_conj_fromBlocks_zero
  obtain ⟨Y, hY⟩ := h₂.symm.exists_units_conj_fromBlocks_zero
  have hc : (p.map (π₁.pullbackFst π₂)).map π₁ = (p.map (π₁.pullbackSnd π₂)).map π₂ :=
    Matrix.ext fun i j ↦ (p i j).property
  obtain ⟨u, v, hXY⟩ := (map_conj_fromBlocks_one_zero_eq_iff π₁ π₂ X Y).1
    (by rw [hX, hY, fromBlocks_map, fromBlocks_map, hc]; simp)
  have he : milnorIdempotent π₁ π₂ hXY =
      fromBlocks (0 : Matrix n n (π₁.pullback π₂)) 0 0 p := by
    apply (π₁.pullbackMatrixEquiv π₂).injective
    apply Subtype.ext
    simp only [coe_pullbackMatrixEquiv_apply, mapMatrix_apply, milnorIdempotent_map_fst,
      milnorIdempotent_map_snd, hX, hY, fromBlocks_map, Matrix.map_zero _ (map_zero _)]
  refine ⟨Additive.ofMul (AlgebraicK1.mkOfFintype Q n u), ?_⟩
  rw [milnorBoundary_mkOfFintype_eq_sub h hXY, mk_congr_matrix _
    (IsIdempotentElem.zero.fromBlocks_zero₁₂_zero₂₁ hp) he, mk_fromBlocks_zero_left]

/-- **Mayer–Vietoris exactness at the pullback.** A projective `K₀` class over `A₁ ×_Q A₂`
vanishes over both endpoints if and only if it is the boundary of a class in `K₁(Q)`. -/
theorem ker_prod_map_eq_range_milnorBoundary :
    ((KZero.map (π₁.pullbackFst π₂)).prod (KZero.map (π₁.pullbackSnd π₂))).ker =
      (milnorBoundary π₁ π₂ h).range := by
  ext x
  rw [AddMonoidHom.mem_ker]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · -- Stabilizing over the product ring gives a single free summand for both endpoints.
    have hprod : KZero.map (π₁.pullback π₂).subtype x = 0 := by
      apply (KZero.prodEquiv A₁ A₂).injective
      rw [map_zero]
      refine Eq.trans ?_ hx
      rw [AddMonoidHom.prod_apply]
      apply Prod.ext
      · rw [KZero.prodEquiv_apply_fst, KZero.map_map]
      · rw [KZero.prodEquiv_apply_snd, KZero.map_map]
    obtain ⟨n, p, hp, m, rfl⟩ := exists_kZeroEquiv_sub_nsmul_eq x
    rw [← kZeroEquiv_of_mk_one] at hprod ⊢
    rw [map_sub, KZero.map_kZeroEquiv_of_mk, KZero.map_kZeroEquiv_of_mk,
      kZeroEquiv_sub_kZeroEquiv_eq_zero_iff] at hprod
    obtain ⟨k, hk⟩ := hprod
    let q := fromBlocks p 0 0 (1 : Matrix (Fin k) (Fin k) (π₁.pullback π₂))
    have hq : IsIdempotentElem q := hp.fromBlocks_zero₁₂_zero₂₁ .one
    have hpair : IdempotentEquivalent (q.map (π₁.pullback π₂).subtype)
        (1 : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) (A₁ × A₂)) := by
      simpa [q, fromBlocks_map] using hk
    obtain ⟨h₁, h₂⟩ := idempotentEquivalent_prod_iff.mp hpair
    rw [Matrix.map_one _ rfl rfl] at h₁ h₂
    have hm := sub_mem_range_milnorBoundary_of_idempotentEquivalent h hq h₁ h₂
    simp only [q, ← fromBlocks_one, ← kZeroEquiv_of] at hm
    rw [kZeroEquiv_of_mk_fromBlocks_one hp, kZeroEquiv_of_mk_fromBlocks_one .one,
      add_sub_add_right_eq_sub] at hm
    exact hm
  · rintro ⟨y, rfl⟩
    exact prod_map_milnorBoundary h y

end Exact

end RingHom
