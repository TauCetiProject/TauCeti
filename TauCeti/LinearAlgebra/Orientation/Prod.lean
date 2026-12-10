/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Basis
public import TauCeti.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Determinant.Prod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.LinearAlgebra.Ray

/-!
# Products of linear orientations

The canonical product orientation places the first factor before the second. Its construction
uses relative basis signs and actual product-basis determinants, including empty factor bases.
It is compatible with scaling either factor by a unit and with recasting the index types of the
factors (`Orientation.prod_units_smul_left`, `Orientation.prod_reindex_finCongr`, and their
one-sided versions), and it determines each factor given the other (`Orientation.prod_inj_left`,
`Orientation.prod_inj_right`). Two products agree exactly when their first factors agree if and
only if their second factors do (`Orientation.prod_eq_prod_iff`), since reversing both factors
preserves the product. A zero-dimensional factor contributes only its sign relative to the
empty basis: the product is the other factor carried into `E × F`
(`Orientation.reindex_prod_of_left_eq_zero`, `Orientation.reindex_prod_of_right_eq_zero`).

Lower and upper triangular shears preserve every orientation of a finite-dimensional product over
an ordered field (`Orientation.map_skewProd_refl`, `Orientation.map_shear`).

Exchanging factors of dimensions `m` and `n` multiplies a product orientation by `(-1) ^ (m * n)`
(`Orientation.map_prodComm_prod`): the exchange moves each of the `m` basis vectors of the first
factor past each of the `n` basis vectors of the second.

Reassociating `(E × F) × G` as `E × (F × G)` carries the product orientation `(o × o') × o''` to
`o × (o' × o'')` (`Orientation.map_prodAssoc_prod`, inverse form
`Orientation.map_prodAssoc_symm_prod`): both list the bases of the three factors in the same order.
Moving the first factor of `E × (F × G)` past the second, to `F × (E × G)`, multiplies the product
orientation by `(-1) ^ (m * n)` (`Orientation.map_prodAssoc_symm_trans_prodComm_prod`), and so
exchanging the middle factors of `(E × F) × (G × H)` multiplies the product orientation by
`(-1) ^ (n * p)`, where `n` and `p` are the dimensions of `F` and `G`
(`Orientation.map_prodProdProdComm_prod`).
-/

public section
noncomputable section

open Module

namespace Orientation

variable {R E F : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  {m n : ℕ}

private def prodOfBases (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (b : Basis (Fin m) R E) (c : Basis (Fin n) R F) :
    Orientation R (E × F) (Fin (m + n)) :=
  let a := (signBasis o b : R) * (signBasis p c : R)
  rayOfNeZero R (a • ((b.prod c).reindex finSumFinEquiv).det) (by
    apply smul_ne_zero
    · exact mul_ne_zero (by exact_mod_cast (signBasis o b).ne_zero)
        (by exact_mod_cast (signBasis p c).ne_zero)
    · exact Basis.det_ne_zero _)

private theorem prodOfBases_eq (o : Orientation R E (Fin m))
    (p : Orientation R F (Fin n)) (b b' : Basis (Fin m) R E)
    (c c' : Basis (Fin n) R F) : prodOfBases o p b c = prodOfBases o p b' c' := by
  unfold prodOfBases
  rw [ray_eq_iff]
  let B := (b.prod c).reindex finSumFinEquiv
  let B' := (b'.prod c').reindex finSumFinEquiv
  have hdet : B.det B' = b.det b' * c.det c' := by
    rw [Basis.det_reindex]
    have he : (B' : Fin (m + n) → E × F) ∘ finSumFinEquiv = b'.prod c' := by
      funext i
      -- The reindexed basis is B'; display its application to use the reindex equation.
      change ((b'.prod c').reindex finSumFinEquiv) (finSumFinEquiv i) = _
      rw [Basis.reindex_apply, Equiv.symm_apply_apply]
    rw [he]
    exact Basis.det_prod b b' c c'
  -- Unfold the two local product bases inside their determinant rays.
  change SameRay R (_ • B.det) (_ • B'.det)
  rw [B.det.eq_smul_basis_det B', smul_smul, hdet]
  apply sameRay_smul_smul_of_mul_nonneg
  have hpos := mul_pos (signBasis_mul_det_mul_pos o b b') (signBasis_mul_det_mul_pos p c c')
  convert hpos.le using 1; ring

variable [Module.Free R E] [Module.Finite R E]
  [Module.Free R F] [Module.Finite R F]

/-- The canonical product of actual linear orientations, with the first factor before the second.
Both signs of each factor are retained, including in dimension zero. -/
def prod (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) :
    Orientation R (E × F) (Fin (m + n)) :=
  prodOfBases o p (Module.finBasisOfFinrankEq R E hm) (Module.finBasisOfFinrankEq R F hn)

/-- The canonical product can be computed in any two factor bases using their relative signs. -/
theorem prod_eq_rayOfNeZero (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n)
    (b : Basis (Fin m) R E) (c : Basis (Fin n) R F) :
    prod o p hm hn =
      rayOfNeZero R (((signBasis o b : R) * (signBasis p c : R)) •
        ((b.prod c).reindex finSumFinEquiv).det) (by
          apply smul_ne_zero
          · exact mul_ne_zero (by exact_mod_cast (signBasis o b).ne_zero)
              (by exact_mod_cast (signBasis p c).ne_zero)
          · exact Basis.det_ne_zero _) := by
  exact prodOfBases_eq o p _ b _ c

/-- The product of two basis orientations is the orientation of their ordered product basis. -/
@[simp]
theorem prod_basis_orientation (b : Basis (Fin m) R E) (c : Basis (Fin n) R F)
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) :
    prod b.orientation c.orientation hm hn =
      ((b.prod c).reindex finSumFinEquiv).orientation := by
  rw [prod_eq_rayOfNeZero _ _ hm hn b c]
  simp only [signBasis_orientation, Units.val_one, Int.cast_one, mul_one, one_smul]
  -- A basis orientation is by definition the ray of its nonzero determinant form.
  rfl

omit [Module.Free R E] [Module.Finite R E] in
/-- The product of the standard orientations of two copies of `R`, those of
`Basis.singleton (Fin 1) R`, is the orientation of the standard basis `((1, 0), (0, 1))` of
`R × R`. -/
theorem prod_singleton_orientation :
    prod (Basis.singleton (Fin 1) R).orientation (Basis.singleton (Fin 1) R).orientation
        (finrank_self R) (finrank_self R) = (Basis.finTwoProd R).orientation := by
  rw [prod_basis_orientation]
  congr 1
  -- The ordered product of the two standard bases of `R` is the standard basis of `R × R`.
  refine Basis.eq_of_apply_eq (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 :=
      finSumFinEquiv_symm_apply_castAdd 0
    rw [Basis.finTwoProd_zero]
    simp [Basis.prod_apply, h0]
  · have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 :=
      finSumFinEquiv_symm_apply_natAdd 0
    rw [Basis.finTwoProd_one]
    simp [Basis.prod_apply, h1]

/-- Reversing the first factor reverses the product orientation, including dimension zero. -/
@[simp]
theorem prod_neg_left (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) :
    prod (-o) p hm hn = -prod o p hm hn := by
  let b := Module.finBasisOfFinrankEq R E hm
  let c := Module.finBasisOfFinrankEq R F hn
  rw [prod_eq_rayOfNeZero _ _ hm hn b c, prod_eq_rayOfNeZero _ _ hm hn b c]
  simp only [signBasis_neg, Units.val_neg, Int.cast_neg, neg_mul, neg_rayOfNeZero]
  congr 1
  module

/-- Reversing the second factor reverses the product orientation, including dimension zero. -/
@[simp]
theorem prod_neg_right (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) :
    prod o (-p) hm hn = -prod o p hm hn := by
  let b := Module.finBasisOfFinrankEq R E hm
  let c := Module.finBasisOfFinrankEq R F hn
  rw [prod_eq_rayOfNeZero _ _ hm hn b c, prod_eq_rayOfNeZero _ _ hm hn b c]
  simp only [signBasis_neg, Units.val_neg, Int.cast_neg, mul_neg, neg_rayOfNeZero]
  congr 1
  module

/-- Reversing the first factor of a product orientation negates its transport along any linear
equivalence. -/
theorem map_prod_neg_left {N : Type*} [AddCommGroup N] [Module R N]
    (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) (e : (E × F) ≃ₗ[R] N) :
    (prod (-o) p hm hn).map (Fin (m + n)) e = -((prod o p hm hn).map (Fin (m + n)) e) := by
  rw [prod_neg_left, Orientation.map_neg]

/-- Reversing the second factor of a product orientation negates its transport along any linear
equivalence. -/
theorem map_prod_neg_right {N : Type*} [AddCommGroup N] [Module R N]
    (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) (e : (E × F) ≃ₗ[R] N) :
    (prod o (-p) hm hn).map (Fin (m + n)) e = -((prod o p hm hn).map (Fin (m + n)) e) := by
  rw [prod_neg_right, Orientation.map_neg]

/-- Simultaneous reversal of both factors preserves the product orientation. -/
theorem prod_neg_neg (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) :
    prod (-o) (-p) hm hn = prod o p hm hn := by
  rw [prod_neg_left, prod_neg_right]
  exact neg_neg (prod o p hm hn)

/-- The product orientation determines its first factor. -/
@[simp]
theorem prod_inj_left {o o' : Orientation R E (Fin m)} (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) :
    prod o p hm hn = prod o' p hm hn ↔ o = o' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  -- Both factors are `±` the orientation of one basis, and `prod` reverses with the factor.
  obtain ⟨b⟩ : Nonempty (Basis (Fin m) R E) := ⟨Module.finBasisOfFinrankEq R E hm⟩
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl <;>
    rcases b.orientation_eq_or_eq_neg o' with rfl | rfl <;>
    simp_all [prod_neg_left, Module.Ray.ne_neg_self, (Module.Ray.ne_neg_self _).symm]

/-- The product orientation determines its second factor. -/
@[simp]
theorem prod_inj_right (o : Orientation R E (Fin m)) {p p' : Orientation R F (Fin n)}
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) :
    prod o p hm hn = prod o p' hm hn ↔ p = p' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  -- Both factors are `±` the orientation of one basis, and `prod` reverses with the factor.
  obtain ⟨c⟩ : Nonempty (Basis (Fin n) R F) := ⟨Module.finBasisOfFinrankEq R F hn⟩
  rcases c.orientation_eq_or_eq_neg p with rfl | rfl <;>
    rcases c.orientation_eq_or_eq_neg p' with rfl | rfl <;>
    simp_all [prod_neg_right, Module.Ray.ne_neg_self, (Module.Ray.ne_neg_self _).symm]

/-- Two product orientations agree exactly when their first factors agree if and only if their
second factors do: changing one factor reverses the product, changing both preserves it. -/
theorem prod_eq_prod_iff {o o' : Orientation R E (Fin m)} {p p' : Orientation R F (Fin n)}
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) :
    prod o p hm hn = prod o' p' hm hn ↔ (o = o' ↔ p = p') := by
  -- Both pairs of factors are `±` the orientations of a pair of bases.
  obtain ⟨b⟩ : Nonempty (Basis (Fin m) R E) := ⟨Module.finBasisOfFinrankEq R E hm⟩
  obtain ⟨c⟩ : Nonempty (Basis (Fin n) R F) := ⟨Module.finBasisOfFinrankEq R F hn⟩
  have hb := Module.Ray.ne_neg_self b.orientation
  have hc := Module.Ray.ne_neg_self c.orientation
  have hneg (x : Orientation R (E × F) (Fin (m + n))) : - -x = x := neg_neg x
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl <;>
    rcases b.orientation_eq_or_eq_neg o' with rfl | rfl <;>
    rcases c.orientation_eq_or_eq_neg p with rfl | rfl <;>
    rcases c.orientation_eq_or_eq_neg p' with rfl | rfl <;>
    simp [hneg, hb, hc, hb.symm, hc.symm, (Module.Ray.ne_neg_self _).symm, Module.Ray.ne_neg_self]

/-- Scaling the first factor by a unit scales the product orientation. -/
@[simp]
theorem prod_units_smul_left (u : Rˣ) (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) :
    prod (u • o) p hm hn = u • prod o p hm hn :=
  Module.Ray.units_smul_of_map_neg (F := (prod · p hm hn)) (prod_neg_left · p hm hn) u o

/-- Scaling the second factor by a unit scales the product orientation. -/
@[simp]
theorem prod_units_smul_right (u : Rˣ) (o : Orientation R E (Fin m))
    (p : Orientation R F (Fin n)) (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) :
    prod o (u • p) hm hn = u • prod o p hm hn :=
  Module.Ray.units_smul_of_map_neg (F := (prod o · hm hn)) (prod_neg_right o · hm hn) u p

/-- Recasting the index types of the factors along equalities `m = m'` and `n = n'` recasts the
index type of the product orientation along `m + n = m' + n'`. -/
theorem prod_reindex_finCongr {m' n' : ℕ} (o : Orientation R E (Fin m))
    (p : Orientation R F (Fin n)) (h : m = m') (h' : n = n') (hm : Module.finrank R E = m')
    (hn : Module.finrank R F = n') :
    prod (reindex R E (finCongr h) o) (reindex R F (finCongr h') p) hm hn =
      reindex R (E × F) (finCongr (by rw [h, h']))
        (prod o p (hm.trans h.symm) (hn.trans h'.symm)) := by
  subst h h'
  simp only [finCongr_refl, reindex_refl, Equiv.refl_apply]

/-- Recasting the index type of the first factor recasts that of the product. -/
theorem prod_reindex_finCongr_left {m' : ℕ} (e : m = m') (o : Orientation R E (Fin m))
    (p : Orientation R F (Fin n)) (hm : Module.finrank R E = m') (hn : Module.finrank R F = n) :
    prod (reindex R E (finCongr e) o) p hm hn =
      reindex R (E × F) (finCongr (congrArg (· + n) e)) (prod o p (hm.trans e.symm) hn) := by
  subst e
  simp only [finCongr_refl, reindex_refl, Equiv.refl_apply]

/-- Recasting the index type of the second factor recasts that of the product. -/
theorem prod_reindex_finCongr_right {n' : ℕ} (e : n = n') (o : Orientation R E (Fin m))
    (p : Orientation R F (Fin n)) (hm : Module.finrank R E = m) (hn : Module.finrank R F = n') :
    prod o (reindex R F (finCongr e) p) hm hn =
      reindex R (E × F) (finCongr (congrArg (m + ·) e)) (prod o p hm (hn.trans e.symm)) := by
  subst e
  simp only [finCongr_refl, reindex_refl, Equiv.refl_apply]

/-- **A zero-dimensional first factor.** If a linear equivalence `e : F ≃ E × F` acts as
`w ↦ (0, w)`, so that the first factor `E` is zero, the product orientation of `o` and `p`,
reindexed by the dimension `k` of `F`, is the orientation `p` of `F`, reindexed likewise and
carried into `E × F` by `e`, scaled by the sign of `o` relative to the empty basis of `E`. -/
theorem reindex_prod_of_left_eq_zero {k : ℕ} (o : Orientation R E (Fin m))
    (p : Orientation R F (Fin n)) (hm : Module.finrank R E = m) (hn : Module.finrank R F = n)
    (hk : m + n = k) (hnk : n = k) (e : F ≃ₗ[R] E × F) (he : ∀ w, e w = (0, w)) :
    reindex R (E × F) (finCongr hk) (prod o p hm hn) =
      Units.map (Int.castRingHom R).toMonoidHom (signBasis o (Module.finBasisOfFinrankEq R E hm)) •
        Orientation.map (Fin k) e (reindex R F (finCongr hnk) p) := by
  -- The first factor is zero, since `(x, 0) = e w = (0, w)` for `w = e⁻¹ (x, 0)`.
  have : Subsingleton E := ⟨fun x y ↦ by
    have hx := congrArg Prod.fst ((he _).symm.trans (e.apply_symm_apply (x, 0)))
    have hy := congrArg Prod.fst ((he _).symm.trans (e.apply_symm_apply (y, 0)))
    exact hx.symm.trans hy⟩
  obtain rfl : m = 0 := hm.symm.trans Module.finrank_zero_of_subsingleton
  subst hk
  let b := Module.finBasisOfFinrankEq R E hm
  let c := Module.finBasisOfFinrankEq R F hn
  -- For the orientation of the empty basis `b`, the product basis of `b` and `c` is `c` carried
  -- into `E × F` by `e`; the case of `-c.orientation` follows by negating both sides.
  have key : ∀ p' : Orientation R F (Fin n),
      reindex R (E × F) (finCongr rfl) (prod b.orientation p' hm hn) =
        Orientation.map (Fin (0 + n)) e (reindex R F (finCongr hnk) p') := by
    have hbase : reindex R (E × F) (finCongr rfl) (prod b.orientation c.orientation hm hn) =
        Orientation.map (Fin (0 + n)) e (reindex R F (finCongr hnk) c.orientation) := by
      rw [prod_basis_orientation, ← Basis.orientation_reindex, ← Basis.orientation_reindex,
        ← Basis.orientation_map]
      congr 1
      refine Basis.eq_of_apply_eq fun k ↦ Fin.addCases (fun i ↦ i.elim0) (fun j ↦ ?_) k
      have hj : (Fin.cast hnk.symm (Fin.natAdd 0 j) : Fin n) = j := Fin.ext (by simp)
      simp only [Basis.reindex_apply, Basis.map_apply, finCongr_symm, finCongr_apply,
        Fin.cast_eq_self, finSumFinEquiv_symm_apply_natAdd]
      rw [hj, he]
      exact Prod.ext (Basis.prod_apply_inr_fst _ _ _) (Basis.prod_apply_inr_snd _ _ _)
    intro p'
    rcases c.orientation_eq_or_eq_neg p' with rfl | rfl
    · exact hbase
    · rw [prod_neg_right, Orientation.reindex_neg, hbase, Orientation.reindex_neg,
        Orientation.map_neg]
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl
  · rw [key, signBasis_orientation, map_one, one_smul]
  · rw [prod_neg_left, Orientation.reindex_neg, key, signBasis_neg, signBasis_orientation,
      intCast_units_smul_eq_ite, ite_eq_right (by decide)]

/-- The relative sign in a product basis is the product of the two relative factor signs. -/
theorem signBasis_prod (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n)
    (b : Basis (Fin m) R E) (c : Basis (Fin n) R F) :
    signBasis (prod o p hm hn) ((b.prod c).reindex finSumFinEquiv) =
      signBasis o b * signBasis p c := by
  rcases b.orientation_eq_or_eq_neg o with ho | ho <;>
    rcases c.orientation_eq_or_eq_neg p with hp | hp <;> subst o <;> subst p <;> simp

/-- Exchanging the factors multiplies a product orientation by `(-1) ^ (m * n)`, where `m` and `n`
are the dimensions of the factors. The index types are identified through `n + m = m + n`. -/
theorem map_prodComm_prod (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) :
    Orientation.map (Fin (m + n)) (LinearEquiv.prodComm R E F) (prod o p hm hn) =
      (-1 : Rˣ) ^ (m * n) •
        Orientation.reindex R (F × E) (finCongr (add_comm n m)) (prod p o hn hm) := by
  let b := Module.finBasisOfFinrankEq R E hm
  let c := Module.finBasisOfFinrankEq R F hn
  -- The exchange carries the product basis of `b` and `c` to that of `c` and `b`, read through
  -- the permutation of `Fin (m + n)` exchanging the first `m` and the last `n` indices.
  have he : ((b.prod c).reindex finSumFinEquiv).map (LinearEquiv.prodComm R E F) =
      (((c.prod b).reindex finSumFinEquiv).reindex (finCongr (add_comm n m))).reindex
        (finAddFlip.trans (finCongr (add_comm n m)) : Equiv.Perm (Fin (m + n))).symm := by
    refine Basis.eq_of_apply_eq fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
      simp [Basis.prod_apply]
  have hbase : Orientation.map (Fin (m + n)) (LinearEquiv.prodComm R E F)
      (prod b.orientation c.orientation hm hn) =
      (-1 : Rˣ) ^ (m * n) • Orientation.reindex R (F × E) (finCongr (add_comm n m))
        (prod c.orientation b.orientation hn hm) := by
    -- The sign of the block swap, in the form `simp` produces from the reindexing in `he`.
    have hsign : Equiv.Perm.sign
        ((finCongr (add_comm m n)).trans (finAddFlip : Fin (m + n) ≃ Fin (n + m)).symm) =
        (-1) ^ (m * n) := by
      rw [← Equiv.Perm.sign_symm]
      simpa using TauCeti.sign_finAddFlip_trans_finCongr m n
    -- Convert both products to basis orientations, then read off the sign of the block swap.
    rw [prod_basis_orientation, prod_basis_orientation, ← Basis.orientation_map, he]
    simp [Basis.orientation_reindex, reindex_perm, hsign]
  rcases b.orientation_eq_or_eq_neg o with ho | ho <;>
    rcases c.orientation_eq_or_eq_neg p with hp | hp <;> subst o <;> subst p <;>
    simp only [prod_neg_left, prod_neg_right, Orientation.map_neg, Orientation.reindex_neg,
      Module.Ray.units_smul_neg, hbase]

/-- If the product `m * n` of the dimensions of the factors is even, exchanging the factors
carries the product orientation of `o` and `p` to that of `p` and `o`. -/
theorem map_prodComm_prod_of_even (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n) (h : Even (m * n)) :
    Orientation.map (Fin (m + n)) (LinearEquiv.prodComm R E F) (prod o p hm hn) =
      Orientation.reindex R (F × E) (finCongr (add_comm n m)) (prod p o hn hm) := by
  rw [map_prodComm_prod, h.neg_one_pow, one_smul]

/-- **A zero-dimensional second factor.** If a linear equivalence `e : E ≃ E × F` acts as
`v ↦ (v, 0)`, so that the second factor `F` is zero, the product orientation of `o` and `p`,
reindexed by the dimension `k` of `E`, is the orientation `o` of `E`, reindexed likewise and
carried into `E × F` by `e`, scaled by the sign of `p` relative to the empty basis of `F`. -/
theorem reindex_prod_of_right_eq_zero {k : ℕ} (o : Orientation R E (Fin m))
    (p : Orientation R F (Fin n)) (hm : Module.finrank R E = m) (hn : Module.finrank R F = n)
    (hk : m + n = k) (hmk : m = k) (e : E ≃ₗ[R] E × F) (he : ∀ v, e v = (v, 0)) :
    reindex R (E × F) (finCongr hk) (prod o p hm hn) =
      Units.map (Int.castRingHom R).toMonoidHom (signBasis p (Module.finBasisOfFinrankEq R F hn)) •
        Orientation.map (Fin k) e (reindex R E (finCongr hmk) o) := by
  obtain rfl : n = 0 := by omega
  -- Followed by the exchange of the factors, `e` acts as `v ↦ (0, v)`; exchange them back.
  have h := congrArg (Orientation.map (Fin k) (LinearEquiv.prodComm R F E))
    (reindex_prod_of_left_eq_zero p o hn hm ((add_comm 0 m).trans hk) hmk
      (e.trans (LinearEquiv.prodComm R E F)) fun v ↦ by simp [he])
  have hee : (e.trans (LinearEquiv.prodComm R E F)).trans (LinearEquiv.prodComm R F E) = e :=
    LinearEquiv.ext fun v ↦ by simp
  rwa [map_reindex, map_prodComm_prod_of_even p o hn hm (by simp),
    reindex_finCongr_reindex_finCongr, map_units_smul, ← map_trans, hee] at h

variable {E' F' : Type*} [AddCommGroup E'] [Module R E'] [AddCommGroup F'] [Module R F']
  [Module.Free R E'] [Module.Finite R E']
  [Module.Free R F'] [Module.Finite R F']

/-- Transporting a product orientation is the product of the transported factor orientations. -/
theorem map_prod (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (hm : Module.finrank R E = m) (hn : Module.finrank R F = n)
    (f : E ≃ₗ[R] E') (g : F ≃ₗ[R] F') :
    Orientation.map (Fin (m + n)) (f.prodCongr g) (prod o p hm hn) =
      prod (Orientation.map (Fin m) f o) (Orientation.map (Fin n) g p)
        (f.finrank_eq.symm.trans hm) (g.finrank_eq.symm.trans hn) := by
  let b := Module.finBasisOfFinrankEq R E hm
  let c := Module.finBasisOfFinrankEq R F hn
  have hb : Orientation.map (Fin m) f b.orientation = (b.map f).orientation :=
    (b.orientation_map f).symm
  have hc : Orientation.map (Fin n) g c.orientation = (c.map g).orientation :=
    (c.orientation_map g).symm
  have he : (((b.prod c).reindex finSumFinEquiv).map (f.prodCongr g)) =
      (((b.map f).prod (c.map g)).reindex finSumFinEquiv) := by
    apply DFunLike.ext
    intro i
    rw [Basis.map_apply, Basis.reindex_apply, Basis.reindex_apply]
    rcases finSumFinEquiv.symm i with j | j <;> simp [Basis.prod_apply]
  have hbase : Orientation.map (Fin (m + n)) (f.prodCongr g)
      (prod b.orientation c.orientation hm hn) =
      prod (Orientation.map (Fin m) f b.orientation) (Orientation.map (Fin n) g c.orientation)
        (f.finrank_eq.symm.trans hm) (g.finrank_eq.symm.trans hn) := by
    rw [prod_basis_orientation, hb, hc, prod_basis_orientation, ← Basis.orientation_map, he]
  rcases b.orientation_eq_or_eq_neg o with ho | ho
  · rcases c.orientation_eq_or_eq_neg p with hp | hp
    · subst o
      subst p
      exact hbase
    · subst o
      subst p
      simpa only [prod_neg_right, Orientation.map_neg] using congrArg Neg.neg hbase
  · rcases c.orientation_eq_or_eq_neg p with hp | hp
    · subst o
      subst p
      simpa only [prod_neg_left, Orientation.map_neg] using congrArg Neg.neg hbase
    · subst o
      subst p
      simpa only [prod_neg_left, prod_neg_right, Orientation.map_neg] using
        congrArg (fun x ↦ - -x) hbase

variable {G : Type*} [AddCommGroup G] [Module R G] [Module.Free R G] [Module.Finite R G] {p : ℕ}

/-- **Associativity of product orientations.** Reassociating `(E × F) × G` as `E × (F × G)`
carries the product orientation `(o × o') × o''` to `o × (o' × o'')`. The index types are
identified through `m + n + p = m + (n + p)`. -/
theorem map_prodAssoc_prod (o : Orientation R E (Fin m)) (o' : Orientation R F (Fin n))
    (o'' : Orientation R G (Fin p)) (hm : Module.finrank R E = m)
    (hn : Module.finrank R F = n) (hp : Module.finrank R G = p) :
    Orientation.map (Fin (m + n + p)) (LinearEquiv.prodAssoc R E F G)
        (prod (prod o o' hm hn) o'' (by rw [Module.finrank_prod, hm, hn]) hp) =
      Orientation.reindex R (E × F × G) (finCongr (add_assoc m n p).symm)
        (prod o (prod o' o'' hn hp) hm (by rw [Module.finrank_prod, hn, hp])) := by
  let b := Module.finBasisOfFinrankEq R E hm
  let c := Module.finBasisOfFinrankEq R F hn
  let d := Module.finBasisOfFinrankEq R G hp
  have hbase : Orientation.map (Fin (m + n + p)) (LinearEquiv.prodAssoc R E F G)
      (prod (prod b.orientation c.orientation hm hn) d.orientation
        (by rw [Module.finrank_prod, hm, hn]) hp) =
      Orientation.reindex R (E × F × G) (finCongr (add_assoc m n p).symm)
        (prod b.orientation (prod c.orientation d.orientation hn hp) hm
          (by rw [Module.finrank_prod, hn, hp])) := by
    rw [prod_basis_orientation, prod_basis_orientation, prod_basis_orientation,
      prod_basis_orientation, ← Basis.orientation_map, Basis.map_prodAssoc_prod,
      Basis.orientation_reindex]
  rcases b.orientation_eq_or_eq_neg o with ho | ho <;>
    rcases c.orientation_eq_or_eq_neg o' with ho' | ho' <;>
    rcases d.orientation_eq_or_eq_neg o'' with ho'' | ho'' <;> subst o <;> subst o' <;>
    subst o'' <;>
    simp only [prod_neg_left, prod_neg_right, Orientation.map_neg, Orientation.reindex_neg, hbase]

/-- Reassociating `E × (F × G)` as `(E × F) × G` carries the product orientation
`o × (o' × o'')` to `(o × o') × o''`, the inverse form of `Orientation.map_prodAssoc_prod`. -/
theorem map_prodAssoc_symm_prod (o : Orientation R E (Fin m)) (o' : Orientation R F (Fin n))
    (o'' : Orientation R G (Fin p)) (hm : Module.finrank R E = m)
    (hn : Module.finrank R F = n) (hp : Module.finrank R G = p) :
    Orientation.map (Fin (m + (n + p))) (LinearEquiv.prodAssoc R E F G).symm
        (prod o (prod o' o'' hn hp) hm (by rw [Module.finrank_prod, hn, hp])) =
      Orientation.reindex R ((E × F) × G) (finCongr (add_assoc m n p))
        (prod (prod o o' hm hn) o'' (by rw [Module.finrank_prod, hm, hn]) hp) := by
  rw [← (Orientation.map _ (LinearEquiv.prodAssoc R E F G)).injective.eq_iff, ← map_symm,
    Equiv.apply_symm_apply, map_reindex, map_prodAssoc_prod, reindex_finCongr_reindex_finCongr,
    finCongr_refl, reindex_refl, Equiv.refl_apply]

/-- Moving the first factor of `E × (F × G)` past the second, through `(E × F) × G`, multiplies the
product orientation `o × (o' × o'')` by `(-1) ^ (m * n)`, where `m` and `n` are the dimensions of
`E` and `F`. The index types are identified through `n + (m + p) = m + (n + p)`. -/
theorem map_prodAssoc_symm_trans_prodComm_prod (o : Orientation R E (Fin m))
    (o' : Orientation R F (Fin n)) (o'' : Orientation R G (Fin p)) (hm : Module.finrank R E = m)
    (hn : Module.finrank R F = n) (hp : Module.finrank R G = p) :
    Orientation.map (Fin (m + (n + p)))
        (((LinearEquiv.prodAssoc R E F G).symm.trans
          ((LinearEquiv.prodComm R E F).prodCongr (LinearEquiv.refl R G))).trans
          (LinearEquiv.prodAssoc R F E G))
        (prod o (prod o' o'' hn hp) hm (by rw [Module.finrank_prod, hn, hp])) =
      (-1 : Rˣ) ^ (m * n) • Orientation.reindex R (F × E × G) (finCongr (by omega))
        (prod o' (prod o o'' hm hp) hn (by rw [Module.finrank_prod, hm, hp])) := by
  rw [map_trans, map_trans, map_prodAssoc_symm_prod, map_reindex, map_prod, map_prodComm_prod,
    map_refl, Equiv.refl_apply, prod_units_smul_left, prod_reindex_finCongr_left, map_reindex,
    map_units_smul, map_reindex, map_prodAssoc_prod]
  simp only [reindex_units_smul, reindex_finCongr_reindex_finCongr]

variable {H : Type*} [AddCommGroup H] [Module R H] [Module.Free R H] [Module.Finite R H] {q : ℕ}

/-- **Exchanging the middle factors.** Exchanging the middle factors of `(E × F) × (G × H)` carries
the product orientation `(o₁ × o₂) × (o₃ × o₄)` to `(-1) ^ (n * p)` times `(o₁ × o₃) × (o₂ × o₄)`,
where `n` and `p` are the dimensions of `F` and `G`. The index types are identified through
`m + p + (n + q) = m + n + (p + q)`. -/
theorem map_prodProdProdComm_prod (o₁ : Orientation R E (Fin m)) (o₂ : Orientation R F (Fin n))
    (o₃ : Orientation R G (Fin p)) (o₄ : Orientation R H (Fin q)) (hm : Module.finrank R E = m)
    (hn : Module.finrank R F = n) (hp : Module.finrank R G = p) (hq : Module.finrank R H = q) :
    Orientation.map (Fin (m + n + (p + q))) (LinearEquiv.prodProdProdComm R E F G H)
        (prod (prod o₁ o₂ hm hn) (prod o₃ o₄ hp hq) (by rw [Module.finrank_prod, hm, hn])
          (by rw [Module.finrank_prod, hp, hq])) =
      (-1 : Rˣ) ^ (n * p) • Orientation.reindex R ((E × G) × F × H) (finCongr (by omega))
        (prod (prod o₁ o₃ hm hp) (prod o₂ o₄ hn hq) (by rw [Module.finrank_prod, hm, hp])
          (by rw [Module.finrank_prod, hn, hq])) := by
  -- Through reassociations, the exchange moves `F` past `G` in `F × (G × H)`.
  have he : LinearEquiv.prodProdProdComm R E F G H = (LinearEquiv.prodAssoc R E F (G × H)).trans
      (((LinearEquiv.refl R E).prodCongr (((LinearEquiv.prodAssoc R F G H).symm.trans
        ((LinearEquiv.prodComm R F G).prodCongr (LinearEquiv.refl R H))).trans
          (LinearEquiv.prodAssoc R G F H))).trans (LinearEquiv.prodAssoc R E G (F × H)).symm) :=
    LinearEquiv.ext fun _ ↦ rfl
  rw [he, map_trans, map_trans, map_prodAssoc_prod, map_reindex, map_prod, map_refl,
    Equiv.refl_apply, map_prodAssoc_symm_trans_prodComm_prod, prod_units_smul_right,
    prod_reindex_finCongr_right, reindex_units_smul, reindex_finCongr_reindex_finCongr,
    map_units_smul, map_reindex, map_prodAssoc_symm_prod, reindex_finCongr_reindex_finCongr]

section Field

/-- A lower triangular shear preserves every orientation of the product, including empty factors.
-/
theorem map_skewProd_refl {K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {ι : Type*} [Fintype ι]
    (f : V →ₗ[K] W) (o : Orientation K (V × W) ι)
    (h : Fintype.card ι = finrank K (V × W)) :
    Orientation.map ι ((LinearEquiv.refl K V).skewProd (LinearEquiv.refl K W) f) o = o :=
  (Orientation.map_eq_iff_det_pos _ _ h).2 (by
    rw [← LinearEquiv.coe_det, LinearEquiv.det_skewProd]
    simp)

/-- An upper triangular shear `(v, w) ↦ (v + f w, w)` preserves every orientation of the product,
including empty factors. -/
theorem map_shear {K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {ι : Type*} [Fintype ι]
    (f : W →ₗ[K] V) (o : Orientation K (V × W) ι)
    (h : Fintype.card ι = finrank K (V × W)) :
    Orientation.map ι f.shear o = o :=
  (Orientation.map_eq_iff_det_pos _ _ h).2 (by rw [LinearMap.det_coe_shear]; exact one_pos)

end Field

end Orientation
