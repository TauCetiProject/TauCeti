/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Orientation
import TauCeti.LinearAlgebra.Dimension.CardEqFinrank
import TauCeti.LinearAlgebra.Ray

/-!
# Transporting orientations along linear equivalences

Orientation transport commutes with composition, and determinants characterize when transported
rays agree. Integral unit signs retain or reverse orientations; signed Jacobians determine their
compatibility under linear equivalences.

## Main definitions

* `LinearEquiv.mapOrientation`: the orientation `f_* ω` of `N` carried by a linear equivalence
  `f : M ≃ₗ[R] N` from an orientation `ω` of `M`, both indexed by `Fin` of the dimension.

## Main results

* `Orientation.map_trans`: transport along a composite is the composite of the transports.
* `Orientation.map_symm_map`, `Orientation.map_map_symm`: transport along a linear equivalence
  and back along its inverse is the identity.
* `Orientation.eq_iff_eq_of_map_eq`: two equations between orientations are equivalent when a pair
  of linear equivalences carries their sides to the same orientations.
* `Orientation.map_reindex`: transport along a linear equivalence commutes with reindexing.
* `Orientation.reindex_trans`: reindexing along a composite is the composite of the reindexings.
* `Orientation.reindex_finCongr_reindex_finCongr` and
  `Orientation.reindex_finCongr_eq_iff`: two successive casts of the index type compose, and
  reindexing along a cast moves across an equality.
* `Orientation.map_units_smul`, `Orientation.reindex_units_smul`: transport and reindexing commute
  with scaling by units.
* `LinearEquiv.mapOrientation_refl`, `LinearEquiv.mapOrientation_trans`,
  `LinearEquiv.mapOrientation_symm`, `LinearEquiv.mapOrientation_neg`: the transport `f_* ω` is
  functorial and commutes with reversal.
* `Orientation.map_eq_map_iff_det_mul_pos`: `f` and `g` transport `x` to the same orientation
  if and only if `0 < det f * det g`.
* `Orientation.map_eq_map_iff_det_pos`: two linear equivalences `S` and `T` transport `x` to the
  same orientation if and only if `S.trans T.symm` has positive determinant.
* `Orientation.map_eq_det_inv_smul_of_card_eq_finrank`,
  `Orientation.map_eq_iff_det_pos_of_card_eq_finrank`,
  `Orientation.eq_or_eq_neg_of_card_eq_finrank`, and
  `Orientation.ne_iff_eq_neg_of_card_eq_finrank`: the finite-dimensional facts about orientation
  transport and equality, valid without finite-dimensionality (the index type is then empty).
* `Orientation.nonempty_of_card_eq_finrank`: a finite-dimensional space has an orientation indexed
  by any type of its dimension.
* `Orientation.map_smulOfNeZero_of_pos`: scaling by a positive scalar fixes every orientation.
* `Orientation.intCast_units_smul_eq_ite`: an integer unit acts by retention or reversal.
* `Orientation.intCast_units_smul_injective`: the two signs give distinct orientations.
* `Orientation.reindex_perm`: reindexing along a permutation multiplies by its sign.
* `Orientation.map_units_smul_eq_iff_det_mul_pos`: the signed-Jacobian compatibility criterion.
* `Orientation.map_units_smul_eq_units_smul_map_iff_det_mul_pos`: the same criterion between two
  spaces, relative to a reference linear equivalence.
* `Orientation.map_linearEquiv_neg`: transport along the negation of an `n`-dimensional space
  multiplies an orientation by `(-1) ^ n`.
* `Orientation.intCast_units_smul_ite_eq`: the relative sign reconstructs an orientation.
* `Orientation.neg_neg_one_pow_smul_eq_iff`: the sign `-(-1) ^ n` relating two orientations,
  unfolded by the parity of `n`.
* `Orientation.exists_eq_neg_one_pow_smul`: every orientation is a signed copy `(-1) ^ i • y` of
  any other orientation `y`.
* `Orientation.ite_eq_neg_eq_neg_ite`, `Orientation.ite_neg_eq_eq_neg_ite`: reversing either
  orientation reverses the sign comparing them.
* `Orientation.ite_map_mul_ite_map_trans`: the signs comparing transported orientations multiply
  along a composite.
-/

public section

open Module

section CommSemiring

variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
  {M N P : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P] {ι : Type*}

/-- Transporting an orientation along a composite of linear equivalences is the same as
transporting it along each in turn. -/
@[simp]
theorem Orientation.map_trans (e : M ≃ₗ[R] N) (f : N ≃ₗ[R] P) (x : Orientation R M ι) :
    Orientation.map ι (e.trans f) x = Orientation.map ι f (Orientation.map ι e x) := by
  induction x using Module.Ray.ind with | h v hv => rfl

/-- Transporting an orientation along a linear equivalence and then back along its inverse gives
the original orientation. -/
@[simp]
theorem Orientation.map_symm_map (e : M ≃ₗ[R] N) (x : Orientation R M ι) :
    Orientation.map ι e.symm (Orientation.map ι e x) = x :=
  (Orientation.map ι e).symm_apply_apply x

/-- Transporting an orientation along the inverse of a linear equivalence and then back along the
equivalence gives the original orientation. -/
@[simp]
theorem Orientation.map_map_symm (e : M ≃ₗ[R] N) (x : Orientation R N ι) :
    Orientation.map ι e (Orientation.map ι e.symm x) = x :=
  (Orientation.map ι e).apply_symm_apply x

/-- Two equations between orientations are equivalent when both sides of each are carried to
the same orientations by a pair of linear equivalences. -/
theorem Orientation.eq_iff_eq_of_map_eq {M' : Type*} [AddCommMonoid M'] [Module R M']
    {a b : Orientation R M ι} {a' b' : Orientation R M' ι} (e : M ≃ₗ[R] N) (e' : M' ≃ₗ[R] N)
    (ha : Orientation.map ι e a = Orientation.map ι e' a')
    (hb : Orientation.map ι e b = Orientation.map ι e' b') : a = b ↔ a' = b' := by
  rw [← (Orientation.map ι e).injective.eq_iff, ha, hb, (Orientation.map ι e').injective.eq_iff]

/-- Transporting an orientation along a linear equivalence commutes with reindexing its index
type. -/
theorem Orientation.map_reindex {ι' : Type*} (e : M ≃ₗ[R] N) (f : ι ≃ ι')
    (x : Orientation R M ι) :
    Orientation.map ι' e (Orientation.reindex R M f x) =
      Orientation.reindex R N f (Orientation.map ι e x) := by
  induction x using Module.Ray.ind with | h v hv =>
    simp only [map_apply, reindex_apply]
    congr 1

/-- Reindexing an orientation along a composite of equivalences is the same as reindexing it along
each in turn. -/
theorem Orientation.reindex_trans {ι' ι'' : Type*} (e : ι ≃ ι') (e' : ι' ≃ ι'')
    (x : Orientation R M ι) :
    Orientation.reindex R M (e.trans e') x =
      Orientation.reindex R M e' (Orientation.reindex R M e x) := by
  induction x using Module.Ray.ind with | h v hv =>
    simp only [reindex_apply, AlternatingMap.domDomCongr_trans]

/-- Reindexing along two casts `Fin m ≃ Fin n ≃ Fin k` is reindexing along their composite cast. -/
@[simp]
theorem Orientation.reindex_finCongr_reindex_finCongr {m n k : ℕ} (h : m = n) (h' : n = k)
    (x : Orientation R M (Fin m)) :
    Orientation.reindex R M (finCongr h') (Orientation.reindex R M (finCongr h) x) =
      Orientation.reindex R M (finCongr (h.trans h')) x := by
  subst h h'
  simp [finCongr_refl, Orientation.reindex_refl]

/-- Reindexing along `finCongr h` moves between the two sides of an equality via `h.symm`. -/
theorem Orientation.reindex_finCongr_eq_iff {m n : ℕ} (h : m = n)
    (x : Orientation R M (Fin m)) (y : Orientation R M (Fin n)) :
    Orientation.reindex R M (finCongr h) x = y ↔
      x = Orientation.reindex R M (finCongr h.symm) y := by
  subst h
  simp [finCongr_refl, Orientation.reindex_refl]

/-- Transporting an orientation along a linear equivalence commutes with scaling by a unit. -/
@[simp]
theorem Orientation.map_units_smul (e : M ≃ₗ[R] N) (u : Rˣ) (x : Orientation R M ι) :
    Orientation.map ι e (u • x) = u • Orientation.map ι e x :=
  Module.Ray.map_units_smul _ u x

/-- Reindexing an orientation commutes with scaling by a unit. -/
@[simp]
theorem Orientation.reindex_units_smul {ι' : Type*} (e : ι ≃ ι') (u : Rˣ)
    (x : Orientation R M ι) :
    Orientation.reindex R M e (u • x) = u • Orientation.reindex R M e x :=
  Module.Ray.map_units_smul _ u x

/-- **The orientation `f_* ω` carried by a linear equivalence `f : M ≃ₗ[R] N`**: the image of an
orientation `ω` of `M` under `f` (`Orientation.map`), with its `dim N` vectors indexed by
`Fin (dim N)` through `dim M = dim N`. -/
noncomputable def LinearEquiv.mapOrientation (f : M ≃ₗ[R] N) :
    Orientation R M (Fin (finrank R M)) ≃ Orientation R N (Fin (finrank R N)) :=
  (Orientation.map _ f).trans (Orientation.reindex R N (finCongr f.finrank_eq))

/-- The orientation `f_* ω` is the image `Orientation.map` of `ω` under `f`, reindexed along
`Fin (dim M) ≃ Fin (dim N)`. -/
theorem LinearEquiv.mapOrientation_apply (f : M ≃ₗ[R] N)
    (ω : Orientation R M (Fin (finrank R M))) :
    f.mapOrientation ω = Orientation.reindex R N (finCongr f.finrank_eq) (ω.map _ f) :=
  (rfl)

/-- The identity carries every orientation to itself. -/
@[simp]
theorem LinearEquiv.mapOrientation_refl (ω : Orientation R M (Fin (finrank R M))) :
    (LinearEquiv.refl R M).mapOrientation ω = ω := by
  simp [mapOrientation_apply, Orientation.map_refl, Orientation.reindex_refl]

/-- Transporting along a composite is transporting along each factor. -/
@[simp]
theorem LinearEquiv.mapOrientation_trans (f : M ≃ₗ[R] N) (g : N ≃ₗ[R] P)
    (ω : Orientation R M (Fin (finrank R M))) :
    (f.trans g).mapOrientation ω = g.mapOrientation (f.mapOrientation ω) := by
  rw [mapOrientation_apply, mapOrientation_apply, mapOrientation_apply, Orientation.map_trans,
    Orientation.map_reindex, Orientation.reindex_finCongr_reindex_finCongr]

/-- Transporting along the inverse of a linear equivalence is the inverse transport. -/
@[simp]
theorem LinearEquiv.mapOrientation_symm (f : M ≃ₗ[R] N) :
    f.symm.mapOrientation = f.mapOrientation.symm := by
  ext ω
  rw [Equiv.eq_symm_apply, ← mapOrientation_trans, LinearEquiv.symm_trans_self,
    mapOrientation_refl]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
  {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*}

/-- Integral unit signs act on orientations by retaining or reversing the ray. -/
theorem Orientation.intCast_units_smul_eq_ite (u : ℤˣ) (o : Orientation R M ι) :
    (Units.map (Int.castRingHom R).toMonoidHom u) • o = if u = 1 then o else -o := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Module.Ray.neg_units_smul]

/-- Distinct integral unit signs induce distinct orientations. -/
theorem Orientation.intCast_units_smul_injective [IsDomain R] (o : Orientation R M ι) :
    Function.Injective (fun u : ℤˣ ↦ (Units.map (Int.castRingHom R).toMonoidHom u) • o) := by
  intro u v huv
  simp only [intCast_units_smul_eq_ite] at huv
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp_all [Module.Ray.ne_neg_self, (Module.Ray.ne_neg_self o).symm]

/-- Reindexing an orientation along a permutation of its index type multiplies it by the sign of
the permutation. -/
theorem Orientation.reindex_perm [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (o : Orientation R M ι) :
    Orientation.reindex R M σ o =
      Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign σ) • o := by
  induction o using Module.Ray.ind with | h v hv =>
    simp only [Orientation.reindex_apply, AlternatingMap.domDomCongr_perm, smul_rayOfNeZero,
      Units.smul_def, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, eq_intCast,
      Int.cast_smul_eq_zsmul]

/-- Transporting the opposite orientation gives the opposite orientation. -/
@[simp]
theorem LinearEquiv.mapOrientation_neg {N : Type*} [AddCommGroup N] [Module R N] (f : M ≃ₗ[R] N)
    (ω : Orientation R M (Fin (finrank R M))) :
    f.mapOrientation (-ω) = -f.mapOrientation ω := by
  rw [mapOrientation_apply, mapOrientation_apply, Orientation.map_neg, Orientation.reindex_neg]

/-- The sign `-(-1) ^ n` relating two orientations, unfolded by the parity of `n`. -/
theorem Orientation.neg_neg_one_pow_smul_eq_iff {n : ℕ} (X Y : Orientation R M ι) :
    -((-1 : Rˣ) ^ n • X) = Y ↔ X = if Even n then -Y else Y := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, one_smul]
    simp only [hn, ↓reduceIte]
    exact neg_eq_iff_eq_neg (G := Orientation R M ι)
  · rw [hn.neg_one_pow, Module.Ray.units_smul_of_neg _ (by simp)]
    simp only [Nat.not_even_iff_odd.mpr hn, ↓reduceIte]
    -- `rw [neg_neg]` fails: the negation on `Module.Ray` is not syntactically `InvolutiveNeg.neg`.
    exact Iff.of_eq (congrArg (· = Y) (neg_neg X))

end CommRing

section Field

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*} [Fintype ι]

/-- When the index type has cardinality equal to the `finrank`, a linear self-equivalence
transports an orientation to its multiple by the inverse determinant. Unlike
`Orientation.map_eq_det_inv_smul`, this needs no finite-dimensionality: otherwise `ι` is empty and
the determinant is `1`. -/
theorem Orientation.map_eq_det_inv_smul_of_card_eq_finrank (x : Orientation R M ι)
    (f : M ≃ₗ[R] M) (h : Fintype.card ι = finrank R M) :
    Orientation.map ι f x = (LinearEquiv.det f)⁻¹ • x := by
  by_cases hfd : FiniteDimensional R M
  · exact map_eq_det_inv_smul x f h
  · have := Module.isEmpty_of_card_eq_finrank_of_not_finite h hfd
    have hdet : LinearEquiv.det f = 1 :=
      Units.ext (by rw [LinearEquiv.coe_det]; exact LinearMap.det_eq_one_of_not_module_finite hfd _)
    rw [map_of_isEmpty, hdet, inv_one, one_smul]

/-- The determinant criterion for a linear self-equivalence to fix an orientation, without
finite-dimensionality: see `Orientation.map_eq_iff_det_pos`. -/
theorem Orientation.map_eq_iff_det_pos_of_card_eq_finrank (x : Orientation R M ι)
    (f : M ≃ₗ[R] M) (h : Fintype.card ι = finrank R M) :
    Orientation.map ι f x = x ↔ 0 < LinearMap.det (f : M →ₗ[R] M) := by
  rw [map_eq_det_inv_smul_of_card_eq_finrank x f h, units_inv_smul, units_smul_eq_self_iff,
    LinearEquiv.coe_det]

omit [Fintype ι] in
/-- Scaling by a positive scalar fixes every orientation. -/
theorem Orientation.map_smulOfNeZero_of_pos [Finite ι] (x : Orientation R M ι) {a : R}
    (ha : 0 < a) : Orientation.map ι (LinearEquiv.smulOfNeZero R M a ha.ne') x = x := by
  have := Fintype.ofFinite ι
  induction x using Module.Ray.ind with | h v hv =>
  rw [Orientation.map_apply, ray_eq_iff]
  -- Composing with `a⁻¹ • id` multiplies `v` by `a⁻¹ ^ card ι > 0`.
  have hv' : v.compLinearMap (LinearEquiv.smulOfNeZero R M a ha.ne').symm.toLinearMap =
      a⁻¹ ^ Fintype.card ι • v := by
    ext m
    simpa [Units.smul_def] using v.toMultilinearMap.map_smul_univ (fun _ ↦ a⁻¹) m
  rw [hv']
  exact SameRay.sameRay_pos_smul_left v (by positivity)

/-- If the index type has cardinality equal to the dimension, any two orientations are equal or
negations. Unlike `Orientation.eq_or_eq_neg`, this needs no `FiniteDimensional` hypothesis: a
nonempty index type forces positive `finrank`, hence finite dimension, and otherwise
there are only the two orientations of the zero-dimensional case. -/
theorem Orientation.eq_or_eq_neg_of_card_eq_finrank (x₁ x₂ : Orientation R M ι)
    (h : Fintype.card ι = finrank R M) : x₁ = x₂ ∨ x₁ = -x₂ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · -- the two orientations of the empty index type are `±positiveOrientation`
    rcases Orientation.eq_or_eq_neg_of_isEmpty x₁ with rfl | rfl <;>
      rcases Orientation.eq_or_eq_neg_of_isEmpty x₂ with rfl | rfl <;> simp [Module.Ray.neg_neg]
  · have : FiniteDimensional R M := Module.finite_of_finrank_pos (h ▸ Fintype.card_pos)
    exact Orientation.eq_or_eq_neg x₁ x₂ (Nat.card_eq_fintype_card.trans h)

/-- If the index type has cardinality equal to the dimension, an orientation equals the negation of
another orientation if and only if they are not equal. Unlike `Orientation.ne_iff_eq_neg`, this
needs no `FiniteDimensional` hypothesis. -/
theorem Orientation.ne_iff_eq_neg_of_card_eq_finrank (x₁ x₂ : Orientation R M ι)
    (h : Fintype.card ι = finrank R M) : x₁ ≠ x₂ ↔ x₁ = -x₂ :=
  ⟨fun hn ↦ (eq_or_eq_neg_of_card_eq_finrank x₁ x₂ h).resolve_left hn, fun he ↦
    he.symm ▸ (Module.Ray.ne_neg_self x₂).symm⟩

/-- A finite-dimensional space has an orientation indexed by any type of its dimension. -/
theorem Orientation.nonempty_of_card_eq_finrank [FiniteDimensional R M]
    (h : Fintype.card ι = finrank R M) : Nonempty (Orientation R M ι) := by
  classical
  exact ⟨((Module.finBasisOfFinrankEq R M h.symm).reindex (Fintype.equivFin ι).symm).orientation⟩

/-- When the index type has cardinality equal to the `finrank`, two linear equivalences `S` and `T`
transport an orientation to the same orientation if and only if `S.trans T.symm` has positive
determinant. No finite-dimensionality is needed. -/
theorem Orientation.map_eq_map_iff_det_pos {N : Type*} [AddCommGroup N] [Module R N]
    (x : Orientation R M ι) (S T : M ≃ₗ[R] N) (h : Fintype.card ι = finrank R M) :
    Orientation.map ι S x = Orientation.map ι T x ↔
      0 < LinearMap.det ((S.trans T.symm : M ≃ₗ[R] M) : M →ₗ[R] M) := by
  rw [← map_eq_iff_det_pos_of_card_eq_finrank x _ h, map_trans, ← map_symm, Equiv.symm_apply_eq]

/-- When the index type has cardinality equal to the `finrank`, two self-equivalences transport an
orientation to the same orientation if and only if their determinants have the same sign. No
finite-dimensionality is needed: otherwise `ι` is empty and both determinants are `1`. -/
theorem Orientation.map_eq_map_iff_det_mul_pos (x : Orientation R M ι)
    (f g : M ≃ₗ[R] M) (h : Fintype.card ι = finrank R M) :
    Orientation.map ι f x = Orientation.map ι g x ↔
      0 < LinearMap.det (f : M →ₗ[R] M) * LinearMap.det (g : M →ₗ[R] M) := by
  have hdet : LinearMap.det (f.trans g.symm : M →ₗ[R] M) =
      LinearMap.det (f : M →ₗ[R] M) / LinearMap.det (g : M →ₗ[R] M) := by
    simp [← LinearEquiv.coe_det, LinearEquiv.det_trans, LinearEquiv.det_symm,
      div_eq_mul_inv, mul_comm]
  rw [map_eq_map_iff_det_pos x f g h, hdet]
  exact div_pos_iff.trans mul_pos_iff.symm

/-- The signed Jacobian criterion for transporting orientations with arbitrary unit scalars. -/
theorem Orientation.map_units_smul_eq_iff_det_mul_pos
    (o : Orientation R M ι) (A : M ≃ₗ[R] M) (u v : Rˣ)
    (hι : Fintype.card ι = finrank R M) :
    Orientation.map ι A (u • o) = v • o ↔
      0 < (u : R) * (v : R) * LinearMap.det A.toLinearMap := by
  rw [map_eq_det_inv_smul_of_card_eq_finrank _ _ hι, ← inv_smul_eq_iff, ← mul_smul,
    ← mul_smul, units_smul_eq_self_iff]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, LinearEquiv.coe_det]
  have h := (div_pos_iff.trans mul_pos_iff.symm :
    0 < (u : R) / ((v : R) * LinearMap.det A.toLinearMap) ↔
      0 < (u : R) * ((v : R) * LinearMap.det A.toLinearMap))
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using h

/-- The signed Jacobian criterion for transporting orientations between two spaces: a linear
equivalence `A : M ≃ N` carries `u • o` to `v • C o`, where `C : M ≃ N` is a reference
equivalence, exactly when `u v det (C⁻¹ ∘ A)` is positive. -/
theorem Orientation.map_units_smul_eq_units_smul_map_iff_det_mul_pos
    {N : Type*} [AddCommGroup N] [Module R N] (o : Orientation R M ι) (A C : M ≃ₗ[R] N)
    (u v : Rˣ) (hι : Fintype.card ι = finrank R M) :
    Orientation.map ι A (u • o) = v • Orientation.map ι C o ↔
      0 < (u : R) * (v : R) * LinearMap.det (A.trans C.symm).toLinearMap := by
  rw [← map_units_smul_eq_iff_det_mul_pos o _ u v hι, ← map_units_smul, map_trans, ← map_symm,
    Equiv.symm_apply_eq]

/-- Transport along the negation of a space of dimension `n` multiplies an orientation by
`(-1) ^ n`. -/
theorem Orientation.map_linearEquiv_neg (x : Orientation R M ι)
    (h : Fintype.card ι = finrank R M) :
    Orientation.map ι (LinearEquiv.neg R) x = (-1 : Rˣ) ^ finrank R M • x := by
  rw [map_eq_det_inv_smul_of_card_eq_finrank _ _ h]
  congr 1
  have hneg : ((LinearEquiv.neg R : M ≃ₗ[R] M) : M →ₗ[R] M) = (-1 : R) • LinearMap.id := by
    ext; simp
  have hdet : LinearEquiv.det (LinearEquiv.neg R : M ≃ₗ[R] M) = (-1 : Rˣ) ^ finrank R M := by
    ext
    rw [LinearEquiv.coe_det, hneg, LinearMap.det_smul]
    simp
  rw [hdet, ← inv_pow, inv_neg_one]

open Classical in
/-- The sign distinguishing two orientations reconstructs the second from the first when
the index type has the dimension of the space. -/
theorem Orientation.intCast_units_smul_ite_eq
    (model o : Orientation R M ι) (hι : Fintype.card ι = finrank R M) :
    (Units.map (Int.castRingHom R).toMonoidHom (if o = model then 1 else -1)) • model = o := by
  rcases eq_or_eq_neg_of_card_eq_finrank o model hι with h | h <;>
    simp [h, (Module.Ray.ne_neg_self model).symm]

/-- Every orientation is a signed copy `(-1) ^ i • y` of any other orientation `y`, when the index
type has the dimension of the space. -/
theorem Orientation.exists_eq_neg_one_pow_smul (x y : Orientation R M ι)
    (h : Fintype.card ι = finrank R M) : ∃ i : ℕ, x = (-1 : Rˣ) ^ i • y := by
  rcases eq_or_eq_neg_of_card_eq_finrank x y h with rfl | rfl
  · exact ⟨0, by rw [pow_zero, one_smul]⟩
  · exact ⟨1, by rw [pow_one, Module.Ray.neg_units_smul, one_smul]⟩

open Classical in
/-- Comparing an orientation with the opposite of a reference orientation reverses the sign of the
comparison, when the index type has the dimension of the space. -/
theorem Orientation.ite_eq_neg_eq_neg_ite {o τ : Orientation R M ι}
    (h : Fintype.card ι = finrank R M) :
    (if o = -τ then (1 : ℤ) else -1) = -(if o = τ then 1 else -1) := by
  rcases eq_or_eq_neg_of_card_eq_finrank o τ h with rfl | rfl
  · rw [ite_eq_right (Module.Ray.ne_neg_self o), ite_eq_left rfl]
  · rw [ite_eq_left rfl, ite_eq_right (Module.Ray.ne_neg_self τ).symm, neg_neg]

open Classical in
/-- Reversing an orientation reverses the sign of its comparison with a reference orientation, when
the index type has the dimension of the space. -/
theorem Orientation.ite_neg_eq_eq_neg_ite {o τ : Orientation R M ι}
    (h : Fintype.card ι = finrank R M) :
    (if -o = τ then (1 : ℤ) else -1) = -(if o = τ then 1 else -1) := by
  rcases eq_or_eq_neg_of_card_eq_finrank o τ h with rfl | rfl
  · rw [ite_eq_right (Module.Ray.ne_neg_self o).symm, ite_eq_left rfl]
  · rw [ite_eq_left (neg_neg τ), ite_eq_right (Module.Ray.ne_neg_self τ).symm, neg_neg]

open Classical in
/-- **Signs of orientations along a composite.** If `F` carries `o` to `oT` up to the sign
`[F o = oT]`, then the sign `[(A ∘ F) o = τ]` is that sign times `[A oT = τ]`. -/
theorem Orientation.ite_map_mul_ite_map_trans {T W : Type*} [AddCommGroup T] [Module R T]
    [AddCommGroup W] [Module R W] (F : M ≃ₗ[R] T) (A : T ≃ₗ[R] W) (o : Orientation R M ι)
    {oT : Orientation R T ι} {τ : Orientation R W ι} (hT : Fintype.card ι = finrank R T)
    (hW : Fintype.card ι = finrank R W) :
    (if Orientation.map ι F o = oT then (1 : ℤ) else -1) *
        (if Orientation.map ι (F.trans A) o = τ then 1 else -1) =
      if Orientation.map ι A oT = τ then 1 else -1 := by
  rw [map_trans]
  rcases eq_or_eq_neg_of_card_eq_finrank (Orientation.map ι F o) oT hT with h | h
  · simp only [h, ite_eq_left, one_mul]
  · rw [h, Orientation.map_neg, ite_eq_right (Module.Ray.ne_neg_self oT).symm,
      ite_neg_eq_eq_neg_ite hW, neg_one_mul, neg_neg]

end Field
