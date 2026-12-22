/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FixedSubmodule
import TauCeti.Algebra.Ring.Parity
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.Data.Multiset.Filter
import TauCeti.LinearAlgebra.Charpoly.FixedSubmodule
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.LinearAlgebra.Matrix.Charpoly.DetSign

/-!
# Determinants of finite-order maps

A finite-order endomorphism fixing a hyperplane pointwise and having determinant one is
the identity when its order is invertible in the field. The invertibility hypothesis
excludes modular transvections.

This is the linear-algebra input for faithfulness of the determinant character of a
hyperplane's pointwise stabilizer in a finite linear group.

Over the reals, the determinant of a finite-order map is determined by the parity of
the codimension of its fixed space. We use `Matrix.sign_det_aeval` to compute the sign
from the real characteristic roots with multiplicity.

## References

* R. Kane, *Reflection Groups and Invariant Theory*, Springer (2001), §18.
-/

public section

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A finite-order endomorphism fixing a hyperplane pointwise and having determinant one
is the identity, provided its order is invertible in the field. -/
theorem eq_one_of_det_eq_one_of_pow_eq_one (f : V →ₗ[K] V) (W : Submodule K V)
    (hW : Module.finrank K (V ⧸ W) = 1) (hfix : ∀ x ∈ W, f x = x)
    (hdet : f.det = 1) {n : ℕ} (hn : (n : K) ≠ 0) (hpow : f ^ n = 1) : f = 1 := by
  have hstable : W ≤ W.comap f := fun x hx ↦ by
    simpa only [Submodule.mem_comap, hfix x hx] using hx
  have hrestrict : f.restrict hstable = 1 := by
    ext x
    exact hfix x x.property
  obtain ⟨c, hc, -⟩ :=
    (W.mapQ W f hstable).existsUnique_eq_smul_id_of_finrank_eq_one hW
  have hc1 : c = 1 := by
    simpa [hrestrict, hc, det_smul, hW] using
      (f.det_eq_det_mul_det W hstable).symm.trans hdet
  have hquot : W.mapQ W f hstable = LinearMap.id := by simpa [hc1] using hc
  have hdiff (x : V) : (f - 1) x ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).1
    have hx := congrArg (fun q ↦ q (Submodule.Quotient.mk x)) hquot
    rw [Submodule.mapQ_apply, LinearMap.id_apply] at hx
    simpa only [LinearMap.sub_apply, one_apply_eq_self, Submodule.Quotient.mk_sub]
      using sub_eq_zero.2 hx
  have hsq : (f - 1) ^ 2 = 0 := by
    ext x
    simpa [sq, mul_apply_eq_comp, sub_eq_zero] using hfix ((f - 1) x) (hdiff x)
  have hunit : IsUnit (n : Module.End K V) := by
    rw [← map_natCast (algebraMap K (Module.End K V))]
    exact hn.isUnit.map _
  exact sub_eq_zero.1 (TauCeti.eq_zero_of_one_add_pow_eq_one_of_sq_eq_zero hsq hunit
    (by simpa using hpow))

open Module Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The determinant of a finite-order real endomorphism is `-1` raised to the
codimension of its fixed subspace. -/
theorem det_eq_neg_one_zpow_of_pow_eq_one {f : V →ₗ[ℝ] V} {n : ℕ} (hn : n ≠ 0)
    (hf : f ^ n = 1) :
    f.det = (-1 : ℝ) ^ ((finrank ℝ V : ℤ) - finrank ℝ f.fixedSubmodule) := by
  have habs : |f.det| = 1 := by
    apply (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn).mp
    rw [← abs_pow, ← map_pow, hf, map_one, abs_one]
  -- Evaluate at -X so that precisely the fixed directions contribute a minus sign.
  let c := finBasis ℝ V
  have hsign : SignType.sign ((-1 : ℝ) ^ finrank ℝ V * f.det) =
      (-1) ^ finrank ℝ f.fixedSubmodule := by
    have hd : (aeval (toMatrix c c f) (-X : ℝ[X])).det =
        (-1 : ℝ) ^ finrank ℝ V * f.det := by
      simp [Matrix.det_neg, det_toMatrix]
    have hne : f.det ≠ 0 := abs_ne_zero.mp (habs.trans_ne one_ne_zero)
    have hs := End.isSemisimple_of_pow_eq_one (Nat.cast_ne_zero.mpr hn) hf
    rw [← hd, Matrix.sign_det_aeval _ _ (by rw [hd]; simp [hne]), charpoly_toMatrix]
    have hroot (x : ℝ) (hx : x ∈ f.charpoly.roots) :
        SignType.sign ((-X : ℝ[X]).eval x) = if 1 = x then -1 else 1 := by
      have hxpow := End.pow_eq_one_of_isRoot_charpoly hf (isRoot_of_mem_roots hx)
      rcases (pow_eq_one_iff_of_ne_zero hn).mp hxpow with rfl | ⟨rfl, -⟩ <;> norm_num
    rw [Multiset.map_congr rfl hroot, Multiset.prod_map_ite_one,
      ← Multiset.count_eq_card_filter_eq, count_roots,
      hs.isFinitelySemisimple.rootMultiplicity_one_charpoly]
  have heq := sign_mul_abs ((-1 : ℝ) ^ finrank ℝ V * f.det)
  rw [hsign, abs_mul, habs] at heq
  simp only [SignType.coe_pow, SignType.coe_neg, SignType.coe_one, abs_pow, abs_neg, abs_one,
    one_pow, mul_one] at heq
  rw [zpow_natCast_sub_natCast₀ (by simp), div_eq_mul_inv,
    TauCeti.inv_neg_one_pow, heq, TauCeti.neg_one_pow_mul_neg_one_pow_mul]

end LinearMap
