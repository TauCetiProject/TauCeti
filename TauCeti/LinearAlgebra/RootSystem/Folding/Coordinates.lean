/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Folding.EvenTypeA
public import TauCeti.LinearAlgebra.ZeroSum
public import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# Classical coordinates for the type-A orbit-sum fold

For a numbered base of type `Aₘ`, the simple roots are carried to the adjacent coordinate
vectors `eᵢ - eᵢ₊₁` by a linear equivalence with the sum-zero hyperplane. This equivalence
preserves coroot evaluations in the dot-product normalization and carries the reversal of
the simple chain to negated coordinate reversal. In even rank `m = 2n` the short fold axes
become `eᵢ - e_{2n-i}`, and the existing interval description of the orbit sums gives the
classical type-B roots in these actual coordinates.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, plates I and II.
-/

public section

namespace RootPairing.Base

open TauCeti Finset Module

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)
  [P.IsRootSystem] {m : ℕ} (e : Fin m ≃ b.support)

/-- The coordinate equivalence taking the numbered simple roots to adjacent coordinate
differences in the sum-zero hyperplane. -/
noncomputable def typeAWeightEquiv : M ≃ₗ[R] singleParityCheckCode R (Fin (m + 1)) :=
  b.toWeightBasis.equiv (zeroSumBasis (R := R) m) e.symm

@[simp]
theorem coe_typeAWeightEquiv_root (i : Fin m) :
    (b.typeAWeightEquiv e (P.root (e i)) : Fin (m + 1) → R) = zeroSumSimpleRoot m i := by
  rw [← b.toWeightBasis_apply (e i), typeAWeightEquiv, Basis.equiv_apply, e.symm_apply_apply,
    coe_zeroSumBasis_apply]

variable {b e} {σ : P.Aut}

/-- The automorphism reversing the numbered simple chain acts as negated coordinate reversal
on the sum-zero hyperplane. -/
theorem typeAWeightEquiv_weightMap_of_rev (hrev : ∀ i, σ.indexEquiv (e i) = e i.rev)
    (x : M) (j : Fin (m + 1)) :
    (b.typeAWeightEquiv e (σ.weightMap x) : Fin (m + 1) → R) j =
      -(b.typeAWeightEquiv e x : Fin (m + 1) → R) j.rev := by
  let f := (singleParityCheckCode R (Fin (m + 1))).subtype.comp (b.typeAWeightEquiv e).toLinearMap
  have h : (LinearMap.proj j).comp (f.comp σ.weightMap) = -((LinearMap.proj j.rev).comp f) := by
    apply b.toWeightBasis.ext
    intro i
    obtain ⟨k, rfl⟩ := e.surjective i
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.proj_apply,
      toWeightBasis_apply, f, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
      Hom.root_weightMap_apply, hrev, coe_typeAWeightEquiv_root, zeroSumSimpleRoot_apply,
      Fin.rev_castSucc, Fin.rev_succ, Fin.rev_eq_iff]
    ring
  exact LinearMap.congr_fun h x

/-- Fixed weights for the reversal have precisely the antisymmetric classical coordinates. -/
theorem mem_fixedSubmodule_iff_typeAWeightEquiv (hrev : ∀ i, σ.indexEquiv (e i) = e i.rev)
    (x : M) : x ∈ LinearMap.fixedSubmodule σ.weightMap ↔
      ∀ j, (b.typeAWeightEquiv e x : Fin (m + 1) → R) j =
        -(b.typeAWeightEquiv e x : Fin (m + 1) → R) j.rev := by
  rw [LinearMap.mem_fixedSubmodule_iff]
  constructor
  · intro hx j
    simpa only [hx] using typeAWeightEquiv_weightMap_of_rev hrev x j
  · intro hx
    apply (b.typeAWeightEquiv e).injective
    apply Subtype.ext
    funext j
    rw [typeAWeightEquiv_weightMap_of_rev hrev, ← hx]

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced] [IsDomain R] [CharZero R]
  (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.A m i j)

/-- The positive root labelled by the interval `(a, c)` has the classical coordinates
`e_a - e_c`. -/
theorem coe_typeAWeightEquiv_root_typeAPosRootEquiv (p : PositiveInterval (m + 1)) :
    (b.typeAWeightEquiv e (P.root (typeAPosRootEquiv he p)) : Fin (m + 1) → R) =
      Pi.single p.val.1 1 - Pi.single p.val.2 1 := by
  rw [root_typeAPosRootEquiv, map_sum, Submodule.coe_sum]
  simp only [apply_ite, map_zero, coe_typeAWeightEquiv_root, Submodule.coe_zero]
  exact sum_ite_zeroSumSimpleRoot m p.property.le

include he in
/-- The root set in classical coordinates consists of all differences of distinct coordinate
vectors, including both signs. -/
theorem range_typeAWeightEquiv_root :
    Set.range (fun i ↦ (b.typeAWeightEquiv e (P.root i) : Fin (m + 1) → R)) =
      {x | ∃ a c : Fin (m + 1), a ≠ c ∧ x = Pi.single a 1 - Pi.single c 1} := by
  have hpos (i : posRootsFinset P b) :=
    coe_typeAWeightEquiv_root_typeAPosRootEquiv he ((typeAPosRootEquiv he).symm i)
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ posRootsFinset P b
    · let p := (typeAPosRootEquiv he).symm ⟨i, hi⟩
      exact ⟨p.val.1, p.val.2, p.property.ne, by simpa [p] using hpos ⟨i, hi⟩⟩
    · have hneg : P.reflectionPerm i i ∈ posRootsFinset P b := by
        rw [mem_posRootsFinset, mem_posRoots] at hi ⊢
        exact (isPos_reflectionPerm_self_iff_mem_negRoots P b i).mpr ((mem_negRoots P b i).mpr hi)
      let p := (typeAPosRootEquiv he).symm ⟨P.reflectionPerm i i, hneg⟩
      refine ⟨p.val.2, p.val.1, p.property.ne', ?_⟩
      have h := hpos ⟨P.reflectionPerm i i, hneg⟩
      rw [Equiv.apply_symm_apply, root_reflectionPerm_self, map_neg, Submodule.coe_neg] at h
      rw [← neg_sub, ← h, neg_neg]
  · rintro ⟨a, c, hne, rfl⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, coe_typeAWeightEquiv_root_typeAPosRootEquiv he ⟨(a, c), h⟩⟩
    · refine ⟨P.reflectionPerm (typeAPosRootEquiv he ⟨(c, a), h⟩)
        (typeAPosRootEquiv he ⟨(c, a), h⟩), ?_⟩
      rw [root_reflectionPerm_self, map_neg, Submodule.coe_neg,
        coe_typeAWeightEquiv_root_typeAPosRootEquiv he, neg_sub]

include he in
/-- The dot product in classical coordinates gives the normalized simply-laced form on the
root space. -/
theorem typeAWeightEquiv_dotProduct (hsl : b.cartanMatrix.IsSimplyLaced) (x y : M) :
    (b.typeAWeightEquiv e x : Fin (m + 1) → R) ⬝ᵥ (b.typeAWeightEquiv e y : Fin (m + 1) → R) =
      (b.simplyLacedForm hsl).form x y := by
  let f := (singleParityCheckCode R (Fin (m + 1))).subtype.comp (b.typeAWeightEquiv e).toLinearMap
  have h : LinearMap.BilinForm.comp (dotProductBilin R R) f f = (b.simplyLacedForm hsl).form := by
    apply LinearMap.BilinForm.ext_basis b.toWeightBasis
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [LinearMap.BilinForm.comp_apply, dotProductBilin_apply_apply, f, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, Submodule.subtype_apply, toWeightBasis_apply,
      coe_typeAWeightEquiv_root,
      zeroSumSimpleRoot_dotProduct_zeroSumSimpleRoot, simplyLacedForm_apply_root,
      root_coroot'_eq_pairing]
    rw [← b.algebraMap_cartanMatrixIn_apply ℤ, ← Base.cartanMatrix, he, algebraMap_int_eq]
    rfl
  exact LinearMap.congr_fun₂ h x y

include he in
/-- The coordinate equivalence also transports every coroot functional to dot product with its
root vector. Thus transporting the pairing along this map and its dual yields the classical
root pairing on the sum-zero hyperplane. -/
theorem typeAWeightEquiv_coroot' (i : ι) (x : M) :
    (b.typeAWeightEquiv e x : Fin (m + 1) → R) ⬝ᵥ
      (b.typeAWeightEquiv e (P.root i) : Fin (m + 1) → R) = P.coroot' i x := by
  have hsl : b.cartanMatrix.IsSimplyLaced := by
    intro i j hij
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [he]
    exact CartanMatrix.isSimplyLaced_A m (fun h ↦ hij (congrArg e h))
  rw [typeAWeightEquiv_dotProduct he hsl, simplyLacedForm_apply_root]

include he in
/-- In the root pairing transported onto the sum-zero hyperplane and its dual, the coroots
are dot products against the corresponding root vectors. The based equivalence is the native
`RootPairing.equivMapDual` with the coordinate map as its weight equivalence. -/
theorem coroot_mapDual_typeAWeightEquiv (i : ι)
    (x : singleParityCheckCode R (Fin (m + 1))) :
    (P.mapDual (_root_.Equiv.refl ι) (b.typeAWeightEquiv e)).coroot i x =
      (x : Fin (m + 1) → R) ⬝ᵥ (b.typeAWeightEquiv e (P.root i) : Fin (m + 1) → R) := by
  obtain ⟨y, rfl⟩ := (b.typeAWeightEquiv e).surjective x
  rw [mapDual_coroot_apply, _root_.Equiv.refl_symm, _root_.Equiv.refl_apply,
    LinearEquiv.symm_apply_apply, typeAWeightEquiv_coroot' he]

end RootPairing.Base

namespace RootPairing.Base

open TauCeti Finset

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsRootSystem]
  {b : P.Base} {σ : P.Aut} {n : ℕ} (e : Fin (2 * n) ≃ b.support)

/-- The short axis of the even type-A fold in the sum-zero hyperplane is the difference of
coordinate vectors at opposite letters. -/
theorem coe_typeAWeightEquiv_typeAFoldAxis (i : Fin n) :
    (b.typeAWeightEquiv e (b.typeAFoldAxis e i) : Fin (2 * n + 1) → R) =
      Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)) 1 -
        Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)).rev 1 := by
  rw [typeAFoldAxis_eq_sum, map_sum, Submodule.coe_sum]
  simp only [apply_ite, map_zero, coe_typeAWeightEquiv_root, Submodule.coe_zero]
  let a : Fin (2 * n + 1) := i.castLE (by omega)
  have ha : a ≤ a.rev := by simp [a, Fin.le_def, Fin.val_rev]; omega
  simpa only [a, Fin.val_castLE, Fin.val_rev, Nat.succ_sub_succ_eq_sub] using
    sum_ite_zeroSumSimpleRoot (R := R) (2 * n) ha

/-- The simple orbit sums in classical coordinates are consecutive differences of the short axes,
with the last axis itself as the last simple root. -/
theorem coe_typeAWeightEquiv_orbitSum_simple [Finite ι]
    (hrev : ∀ i, σ.indexEquiv (e i) = e i.rev) (i : Fin n) :
    let f (j : Fin n) : Fin (2 * n + 1) → R :=
      Pi.single (j.castLE (by omega : n ≤ 2 * n + 1)) 1 -
        Pi.single (j.castLE (by omega : n ≤ 2 * n + 1)).rev 1
    (b.typeAWeightEquiv e (P.orbitSum σ (e (i.castLE (by omega)))) : Fin (2 * n + 1) → R) =
      if h : i.val + 1 < n then f i - f ⟨i.val + 1, h⟩ else f i := by
  dsimp only
  rw [orbitSum_simple_of_evenTypeA hrev]
  split <;> simp only [map_sub, Submodule.coe_sub, coe_typeAWeightEquiv_typeAFoldAxis]

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced] [IsDomain R] [CharZero R]
  (hrev : ∀ i, σ.indexEquiv (e i) = e i.rev)
  (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.A (2 * n) i j)

include hrev he in
/-- The positive orbit sums in classical coordinates are exactly the short axes `fᵢ`, and
`fᵢ ± fⱼ` for `i < j`. Each displayed vector has a positive root lift. -/
theorem exists_isPos_orbitSum_eq_iff_typeAWeightEquiv {x : M} :
    (∃ r, b.IsPos r ∧ P.orbitSum σ r = x) ↔
      let f (i : Fin n) : Fin (2 * n + 1) → R :=
        Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)) 1 -
          Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)).rev 1
      ∃ i, (b.typeAWeightEquiv e x : Fin (2 * n + 1) → R) = f i ∨ ∃ j, i < j ∧
        ((b.typeAWeightEquiv e x : Fin (2 * n + 1) → R) = f i - f j ∨
          (b.typeAWeightEquiv e x : Fin (2 * n + 1) → R) = f i + f j) := by
  let E := (singleParityCheckCode R (Fin (2 * n + 1))).subtype.comp
    (b.typeAWeightEquiv e).toLinearMap
  have hE : Function.Injective E := Subtype.val_injective.comp (b.typeAWeightEquiv e).injective
  have haxis (i : Fin n) : E (b.typeAFoldAxis e i) =
      Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)) 1 -
        Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)).rev 1 :=
    coe_typeAWeightEquiv_typeAFoldAxis e i
  have hcoe (v : M) : (b.typeAWeightEquiv e v : Fin (2 * n + 1) → R) = E v := rfl
  dsimp only
  rw [Base.exists_isPos_orbitSum_eq_iff_of_evenTypeA hrev he]
  simp only [hcoe, ← haxis, ← map_sub E, ← map_add E, hE.eq_iff]

include hrev he in
/-- In classical coordinates on the hyperplane of `2n + 1` letters, the distinct orbit sums
under reversal are precisely the vectors `±fᵢ`, `±(fᵢ - fⱼ)` and `±(fᵢ + fⱼ)` for `i < j`, where
`fᵢ = eᵢ - e_{2n-i}`. -/
theorem mem_foldedIndices_iff_typeAWeightEquiv {x : M} :
    x ∈ P.foldedIndices σ ↔
      let f (i : Fin n) : Fin (2 * n + 1) → R :=
        Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)) 1 -
        Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)).rev 1
      ∃ y, ((b.typeAWeightEquiv e x : Fin (2 * n + 1) → R) = y ∨
        (b.typeAWeightEquiv e x : Fin (2 * n + 1) → R) = -y) ∧
        ∃ i, y = f i ∨ ∃ j, i < j ∧ (y = f i - f j ∨ y = f i + f j) := by
  let E := (singleParityCheckCode R (Fin (2 * n + 1))).subtype.comp
    (b.typeAWeightEquiv e).toLinearMap
  have hE : Function.Injective E := Subtype.val_injective.comp (b.typeAWeightEquiv e).injective
  have haxis (i : Fin n) : E (b.typeAFoldAxis e i) =
      Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)) 1 -
        Pi.single (i.castLE (by omega : n ≤ 2 * n + 1)).rev 1 :=
    coe_typeAWeightEquiv_typeAFoldAxis e i
  have hcoe (v : M) : (b.typeAWeightEquiv e v : Fin (2 * n + 1) → R) = E v := rfl
  have hsign (v : M) : E x = E v ∨ E x = -E v ↔ x = v ∨ x = -v := by
    rw [← map_neg, hE.eq_iff, hE.eq_iff]
  dsimp only
  rw [RootPairing.mem_foldedIndices_iff_of_evenTypeA hrev he]
  simp only [hcoe, ← haxis, ← map_sub E, ← map_add E]
  constructor
  · rintro ⟨y, hxy, i, rfl | ⟨j, hij, rfl | rfl⟩⟩
    · exact ⟨_, (hsign _).mpr hxy, i, Or.inl rfl⟩
    · exact ⟨_, (hsign _).mpr hxy, i, Or.inr ⟨j, hij, Or.inl rfl⟩⟩
    · exact ⟨_, (hsign _).mpr hxy, i, Or.inr ⟨j, hij, Or.inr rfl⟩⟩
  · rintro ⟨y, hxy, i, rfl | ⟨j, hij, rfl | rfl⟩⟩
    · exact ⟨_, (hsign _).mp hxy, i, Or.inl rfl⟩
    · exact ⟨_, (hsign _).mp hxy, i, Or.inr ⟨j, hij, Or.inl rfl⟩⟩
    · exact ⟨_, (hsign _).mp hxy, i, Or.inr ⟨j, hij, Or.inr rfl⟩⟩

end RootPairing.Base
