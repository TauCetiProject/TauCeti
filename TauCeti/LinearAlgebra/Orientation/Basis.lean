/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.LinearAlgebra.Alternating.ConsCons
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# The sign of a basis relative to an orientation

The relative sign takes values in the integer units and compensates the sign of a change of
basis. It is unchanged when the orientation and the basis are transported along the same linear
equivalence (`Orientation.signBasis_map`). Empty index types are included, so both
zero-dimensional orientations retain their sign. Two orientations are equal exactly when they
agree on whether they are the orientation of a fixed basis
(`Module.Basis.eq_iff_eq_orientation_iff`), and opposite when they disagree on it
(`Module.Basis.eq_neg_of_eq_orientation_iff`). In a line, the basis `(-v)` gives the orientation
opposite to that of `(v)` (`TauCeti.orientation_basisSingleton_neg`), so a nonzero vector or its
opposite is positive for any orientation (`TauCeti.exists_basis_orientation_eq_or_neg`), and two
one-vector bases define the same orientation exactly when their vectors lie on the same ray
(`Module.Basis.orientation_eq_iff_sameRay`). If a module has a basis indexed by a nonempty type,
every orientation is that of one of its bases (`Orientation.exists_basis_orientation_eq`). Over
`ℤ`, bases with the same orientation have the same determinant form
(`Module.Basis.det_eq_of_orientation_eq`), the change of basis being a positive unit. A basis
`(t)` of the line `R` itself gives `u` times the standard orientation exactly when `u t > 0`
(`Module.Basis.orientation_eq_units_smul_singleton_iff`), so an isomorphism `A` of a line with `R`
carries the orientation of `(v)` to the standard one exactly when `A v > 0`, and to its opposite
exactly when `A v < 0` (`TauCeti.map_orientation_basisSingleton_eq_iff`,
`TauCeti.map_orientation_basisSingleton_eq_neg_iff`). Moving the vector at position `i` of a
basis indexed by `Fin (n + 1)` to the front, or the first vector to position `i`, multiplies its
orientation by `(-1) ^ i` (`Module.Basis.orientation_reindex_cycleRange`,
`Module.Basis.orientation_reindex_cycleRange_symm`). Replacing its first two vectors by linear
combinations of them preserves the orientation exactly when the determinant of the coefficients is
positive (`Module.Basis.orientation_eq_iff_of_cons_cons`). A basis read in its own coordinates
carries its orientation to that of the standard basis of the coordinate space
(`Module.Basis.orientation_map_equivFun`). An orientation test that holds for one basis transports
to a basis whose orientation differs from it by a unit
(`Module.Basis.orientation_eq_units_smul_iff`).
-/

public section
noncomputable section

namespace Module.Basis

variable {R E ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [Fintype ι] [DecidableEq ι]

/-- Two bases have opposite orientations exactly when their change-of-basis determinant is
negative. -/
theorem orientation_eq_neg_iff_det_neg (b c : Basis ι R E) :
    b.orientation = -c.orientation ↔ b.det c < 0 := by
  rw [← c.orientation_ne_iff_eq_neg, ne_eq, b.orientation_eq_iff_det_pos,
    not_lt, le_iff_lt_or_eq]
  simp only [(b.isUnit_det c).ne_zero, or_false]

/-- Two bases of a `ℤ`-module with the same orientation have the same determinant form: the change
of basis has positive unit determinant, which is `1` in `ℤ`. -/
theorem det_eq_of_orientation_eq {N : Type*} [AddCommGroup N] [Module ℤ N] {b c : Basis ι ℤ N}
    (h : b.orientation = c.orientation) : c.det = b.det := by
  refine det_eq_det_of_det_eq_one ?_
  rcases Int.isUnit_iff.1 (b.isUnit_det c) with h1 | h1
  · exact h1
  · have := (b.orientation_eq_iff_det_pos c).1 h
    omega

/-- Two orientations are equal exactly when they agree on whether they are the orientation of a
fixed basis `e`, since every orientation is that of `e` or its opposite. -/
theorem eq_iff_eq_orientation_iff (e : Basis ι R E) (x y : Orientation R E ι) :
    x = y ↔ (x = e.orientation ↔ y = e.orientation) := by
  refine ⟨fun h ↦ h ▸ Iff.rfl, fun h ↦ ?_⟩
  rcases e.orientation_eq_or_eq_neg x with hx | hx
  · rw [hx, h.1 hx]
  · rcases e.orientation_eq_or_eq_neg y with hy | hy
    · exact absurd (h.2 hy) (hx ▸ (Module.Ray.ne_neg_self _).symm)
    · rw [hx, hy]

/-- Two orientations are opposite when one is the orientation of a fixed basis `e` exactly when a
proposition `p` holds, and the other exactly when `p` fails. -/
theorem eq_neg_of_eq_orientation_iff (e : Basis ι R E) {x y : Orientation R E ι} {p : Prop}
    (hx : x = e.orientation ↔ p) (hy : y = e.orientation ↔ ¬p) : x = -y := by
  rcases e.orientation_eq_or_eq_neg x with h | h
  · rw [h, (e.orientation_ne_iff_eq_neg y).1 fun h' ↦ hy.1 h' (hx.1 h), neg_neg e.orientation]
  · rw [h, hy.2 fun hp ↦ Module.Ray.ne_neg_self e.orientation (h ▸ hx.2 hp).symm]

section Unique

variable [Unique ι]

/-- **Orientations of a line.** For an index type with a single element, two bases define the same
orientation exactly when their vectors lie on the same ray. -/
theorem orientation_eq_iff_sameRay (b b' : Basis ι R E) :
    b.orientation = b'.orientation ↔ SameRay R (b default) (b' default) := by
  have := b.isTorsionFree
  rw [b.orientation_eq_iff_det_pos, ← b.det_unique_smul b',
    sameRay_smul_right_iff_of_ne (b.ne_zero default) (b.isUnit_det b').ne_zero]

end Unique

/-- Moving the vector at position `i` of a basis to the front multiplies its orientation by
`(-1) ^ i`. -/
theorem orientation_reindex_cycleRange {n : ℕ} (B : Basis (Fin (n + 1)) R E) (i : Fin (n + 1)) :
    (B.reindex i.cycleRange).orientation = (-1 : Rˣ) ^ (i : ℕ) • B.orientation := by
  rw [Basis.orientation_reindex, Orientation.reindex_perm, Fin.sign_cycleRange]
  simp

/-- Moving the first vector of a basis to position `i` multiplies its orientation by
`(-1) ^ i`. -/
theorem orientation_reindex_cycleRange_symm {n : ℕ} (B : Basis (Fin (n + 1)) R E)
    (i : Fin (n + 1)) :
    (B.reindex i.cycleRange.symm).orientation = (-1 : Rˣ) ^ (i : ℕ) • B.orientation := by
  rw [Basis.orientation_reindex, Orientation.reindex_perm, Equiv.Perm.sign_symm,
    Fin.sign_cycleRange]
  simp

/-- Replacing the first two vectors `x, y` of a basis by `α x + β y, γ x + δ y` preserves its
orientation exactly when the determinant `α δ - β γ` is positive. -/
theorem orientation_eq_iff_of_cons_cons {n : ℕ} (b c : Basis (Fin (n + 2)) R E) {x y : E}
    {s : Fin n → E} {α β γ δ : R} (hb : ⇑b = Fin.cons x (Fin.cons y s))
    (hc : ⇑c = Fin.cons (α • x + β • y) (Fin.cons (γ • x + δ • y) s)) :
    b.orientation = c.orientation ↔ β * γ < α * δ := by
  rw [b.orientation_eq_iff_det_pos, hc, AlternatingMap.map_cons_cons_add_smul, ← hb, b.det_self,
    smul_eq_mul, mul_one, sub_pos]

/-- A basis, read in its own coordinates, carries its orientation to the orientation of the
standard basis of the coordinate space. -/
theorem orientation_map_equivFun (b : Basis ι R E) :
    b.orientation.map ι b.equivFun = (Pi.basisFun R ι).orientation := by
  rw [← b.orientation_map]
  congr 1
  refine Basis.eq_of_apply_eq fun i ↦ ?_
  ext j
  simp [Pi.single_apply, eq_comm]

/-- **Transporting an orientation test along a unit.** Let `b'` and `B'` be bases of modules over
an ordered commutative ring, with `b'` oriented for `oV` exactly when `B'` is oriented for `oW`,
and let the orientation of `B'` be `u` times that of `C`. Then `b'` is oriented for `u • oV`
exactly when `C` is oriented for `oW`. -/
theorem orientation_eq_units_smul_iff {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {V W ι ι' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {b' : Module.Basis ι R V} {oV : Orientation R V ι}
    {B' C : Module.Basis ι' R W} {oW : Orientation R W ι'} (u : Rˣ)
    (hspec : b'.orientation = oV ↔ B'.orientation = oW)
    (h : B'.orientation = u • C.orientation) :
    b'.orientation = u • oV ↔ C.orientation = oW := by
  rcases lt_or_gt_of_ne u.ne_zero with hu | hu
  · rw [Module.Ray.units_smul_of_neg u hu] at h ⊢
    -- `b'` is oriented for `-oV` exactly when it is not oriented for `oV`, that is, when `B'` is
    -- not oriented for `oW`. As `B'` is oriented for `-[C]`, this means `C` is oriented for `oW`.
    rw [eq_comm, neg_eq_iff_eq_neg (G := Orientation R V ι), ← b'.orientation_ne_iff_eq_neg,
      ne_comm, ne_eq, hspec, h, @eq_comm _ (-C.orientation), ← C.orientation_ne_iff_eq_neg,
      not_not, eq_comm]
  · rw [Module.Ray.units_smul_of_pos u hu] at h ⊢
    exact hspec.trans (Eq.congr_left h)

end Module.Basis

namespace Orientation

section CommRing

variable {R E ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [Fintype ι] [DecidableEq ι]

/-- The sign of a basis relative to a model orientation, including empty index types. -/
def signBasis (o : Orientation R E ι) (b : Module.Basis ι R E) : ℤˣ := by
  classical
  exact if o = b.orientation then 1 else -1

/-- If a module has a basis indexed by a nonempty type `ι`, then every orientation is the
orientation of one of its bases, obtained by `Module.Basis.adjustToOrientation`. -/
theorem exists_basis_orientation_eq [Nonempty ι] (o : Orientation R E ι)
    (h : Nonempty (Module.Basis ι R E)) : ∃ e : Module.Basis ι R E, e.orientation = o :=
  ⟨h.some.adjustToOrientation o, h.some.orientation_adjustToOrientation o⟩

/-- A basis giving the chosen orientation has positive relative sign. -/
@[simp]
theorem signBasis_orientation (b : Module.Basis ι R E) : signBasis b.orientation b = 1 := by
  simp [signBasis]

/-- Transporting both the orientation and the basis along a linear equivalence preserves their
relative sign. -/
@[simp]
theorem signBasis_map {F : Type*} [AddCommGroup F] [Module R F] (o : Orientation R E ι)
    (b : Module.Basis ι R E) (e : E ≃ₗ[R] F) :
    signBasis (Orientation.map ι e o) (b.map e) = signBasis o b := by
  unfold signBasis
  congr 1
  rw [eq_iff_iff, ← (Orientation.map ι e).injective.eq_iff]
  -- The two orientations of `b.map e` may carry different `DecidableEq` instances.
  convert Iff.rfl using 2
  simp [Module.Basis.orientation_map]

/-- Reversing the orientation reverses the relative basis sign. -/
@[simp]
theorem signBasis_neg (o : Orientation R E ι) (b : Module.Basis ι R E) :
    signBasis (-o) b = -signBasis o b := by
  rcases b.orientation_eq_or_eq_neg o with h | h
  · subst o
    simp [signBasis, (Module.Ray.ne_neg_self b.orientation).symm]
  · subst o
    rw [neg_neg b.orientation]
    simp [signBasis, (Module.Ray.ne_neg_self b.orientation).symm]

/-- The relative basis sign squares to one in the scalar ring. -/
theorem signBasis_cast_mul_self (o : Orientation R E ι) (b : Module.Basis ι R E) :
    (signBasis o b : R) * signBasis o b = 1 := by
  exact_mod_cast Int.isUnit_mul_self (signBasis o b).isUnit

/-- The relative sign depends on the basis only through its orientation. -/
theorem signBasis_eq_of_orientation_eq (o : Orientation R E ι) (b b' : Module.Basis ι R E)
    (h : b'.orientation = b.orientation) : signBasis o b' = signBasis o b := by
  simp only [signBasis]
  rw [h]

/-- Reversing the basis orientation reverses its relative sign. -/
theorem signBasis_eq_neg_of_orientation_eq_neg (o : Orientation R E ι)
    (b b' : Module.Basis ι R E) (h : b'.orientation = -b.orientation) :
    signBasis o b' = -signBasis o b := by
  rcases b.orientation_eq_or_eq_neg o with ho | ho <;>
    subst o <;> simp [signBasis, h, Module.Ray.ne_neg_self b.orientation,
      (Module.Ray.ne_neg_self b.orientation).symm]

/-- Reindexing an orientation and a basis along the same equivalence preserves their relative
sign. -/
@[simp]
theorem signBasis_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (o : Orientation R E ι)
    (b : Module.Basis ι R E) (e : ι ≃ ι') :
    signBasis (Orientation.reindex R E e o) (b.reindex e) = signBasis o b := by
  unfold signBasis
  rw [b.orientation_reindex e]
  split_ifs <;> simp_all

/-- The basis signs compensate the change-of-basis determinant to give a positive product. -/
theorem signBasis_mul_det_mul_pos (o : Orientation R E ι)
    (b b' : Module.Basis ι R E) :
    0 < (signBasis o b : R) * b.det b' * (signBasis o b' : R) := by
  have hsign := signBasis_cast_mul_self o b
  rcases lt_or_gt_of_ne (b.isUnit_det b').ne_zero with hneg | hpos
  · have h := (b.orientation_ne_iff_eq_neg b'.orientation).mp fun h ↦
      (not_lt_of_gt hneg) ((b.orientation_eq_iff_det_pos b').mp h.symm)
    rw [signBasis_eq_neg_of_orientation_eq_neg o b b' h, Units.val_neg, Int.cast_neg,
      mul_neg, mul_right_comm (signBasis o b : R) (b.det b') _, hsign, one_mul]
    exact neg_pos.mpr hneg
  · have h : b.orientation = b'.orientation := (b.orientation_eq_iff_det_pos b').mpr hpos
    rw [signBasis_eq_of_orientation_eq o b b' h.symm,
      mul_right_comm (signBasis o b : R) (b.det b') _, hsign, one_mul]
    exact hpos

/-- A top-degree alternating form evaluated on a basis and weighted by that basis's sign relative
to the orientation of a reference basis is its value on the reference basis times the absolute
change-of-basis determinant. In particular, a form that is nonnegative (positive) on the bases of
one orientation has nonnegative (positive) signed value on every basis. -/
theorem _root_.AlternatingMap.signBasis_mul_apply_eq_abs_det_mul (f : E [⋀^ι]→ₗ[R] R)
    (b₀ b : Module.Basis ι R E) :
    (signBasis b₀.orientation b : R) * f b = |b₀.det b| * f b₀ := by
  have hpos := signBasis_mul_det_mul_pos b₀.orientation b₀ b
  rw [signBasis_orientation, Units.val_one, Int.cast_one, one_mul] at hpos
  have hf : f b = f b₀ * b₀.det b := by
    simpa only [_root_.smul_apply, smul_eq_mul] using
      congrArg (fun g : E [⋀^ι]→ₗ[R] R ↦ g b) (f.eq_smul_basis_det b₀)
  have habs : |b₀.det b| = b₀.det b * (signBasis b₀.orientation b : R) := by
    rw [← abs_of_pos hpos, abs_mul]
    rcases Int.units_eq_one_or (signBasis b₀.orientation b) with h | h <;> simp [h]
  rw [habs, hf]
  ring

/-- A top-degree alternating form positive on a basis `b₀` is positive on every basis with the
orientation of `b₀`: the two values differ by the positive change-of-basis determinant. -/
theorem _root_.AlternatingMap.apply_pos_of_orientation_eq (f : E [⋀^ι]→ₗ[R] R)
    {b₀ b : Module.Basis ι R E} (hb : b.orientation = b₀.orientation) (h : 0 < f b₀) :
    0 < f b := by
  have key := f.signBasis_mul_apply_eq_abs_det_mul b₀ b
  rw [← hb, signBasis_orientation, Units.val_one, Int.cast_one, one_mul] at key
  rw [key]
  exact mul_pos (abs_pos.2 (b₀.isUnit_det b).ne_zero) h

end CommRing

section Field

variable {R E ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [Fintype ι] [DecidableEq ι]

/-- The relative basis sign compensates exactly for the signed determinant ratio. -/
theorem signBasis_mul_det_div_abs (o : Orientation R E ι) (b b' : Module.Basis ι R E) :
    (signBasis o b' : R) * (b.det b' / |b.det b'|) = (signBasis o b : R) := by
  have hp := signBasis_mul_det_mul_pos o b b'
  have hu (u : ℤˣ) : |(u : R)| = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have ha : |b.det b'| = (signBasis o b : R) * b.det b' * (signBasis o b' : R) := by
    rw [← abs_of_pos hp, abs_mul, abs_mul, hu, hu, one_mul, mul_one]
  have hs := signBasis_cast_mul_self o b
  rw [ha]
  field_simp [hp.ne']
  simpa only [pow_two, div_self (b.isUnit_det b').ne_zero] using hs.symm

end Field

end Orientation

/-- If a linear equivalence sends a signed model orientation to a basis orientation, its
Jacobian multiplied by the two relative signs is positive. -/
theorem Orientation.signBasis_mul_units_mul_det_pos
    {R E ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup E] [Module R E] [Fintype ι] [DecidableEq ι]
    (o : Orientation R E ι) (b : Module.Basis ι R E) (A : E ≃ₗ[R] E) (u : ℤˣ)
    (h : Orientation.map ι A ((Units.map (Int.castRingHom R).toMonoidHom u) • o) =
      b.orientation) :
    0 < (Orientation.signBasis o b : R) * (u : R) * A.toLinearMap.det := by
  classical
  have := Module.Finite.of_basis b
  have hb : (Units.map (Int.castRingHom R).toMonoidHom (signBasis o b)) • o =
      b.orientation := by
    simpa only [signBasis, eq_comm] using
      Orientation.intCast_units_smul_ite_eq o b.orientation (Module.finrank_eq_card_basis b).symm
  rw [← hb] at h
  have hp := (Orientation.map_units_smul_eq_iff_det_mul_pos o A _ _
    (Module.finrank_eq_card_basis b).symm).mp h
  -- Units.map along the integer cast has the same underlying scalar as the integer-unit cast.
  change 0 < (u : R) * (signBasis o b : R) * A.toLinearMap.det at hp
  simpa only [mul_comm] using hp

/-- In a line, the basis `(-v)` gives the orientation opposite to that of the basis `(v)`. -/
@[simp]
theorem TauCeti.orientation_basisSingleton_neg {R V ι : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup V] [Module R V] [Unique ι] [Fintype ι] [DecidableEq ι]
    (hV : Module.finrank R V = 1) {v : V} (hv : -v ≠ 0) :
    (FiniteDimensional.basisSingleton ι hV (-v) hv).orientation =
      -(FiniteDimensional.basisSingleton ι hV v (neg_ne_zero.1 hv)).orientation := by
  -- The basis `(-v)` is the basis `(v)` with its vector multiplied by the unit `-1`.
  convert Module.Basis.orientation_neg_single
    (FiniteDimensional.basisSingleton ι hV v (neg_ne_zero.1 hv)) default using 2
  refine Module.Basis.eq_of_apply_eq fun i ↦ ?_
  rw [Module.Basis.unitsSMul_apply, Unique.eq_default i, Function.update_self]
  simp [FiniteDimensional.basisSingleton_apply]

/-- In a line, a nonzero vector `w` or its opposite is the vector of a one-vector basis of any
given orientation. -/
theorem TauCeti.exists_basis_orientation_eq_or_neg {R V ι : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup V] [Module R V] [Unique ι] [Fintype ι] [DecidableEq ι]
    (hV : Module.finrank R V = 1) (o : Orientation R V ι) {w : V} (hw : w ≠ 0) :
    (∃ β : Module.Basis ι R V, β default = w ∧ β.orientation = o) ∨
      ∃ β : Module.Basis ι R V, β default = -w ∧ β.orientation = o := by
  let β := FiniteDimensional.basisSingleton ι hV w hw
  rcases β.orientation_eq_or_eq_neg o with h | h
  · exact .inl ⟨β, FiniteDimensional.basisSingleton_apply .., h.symm⟩
  · refine .inr ⟨FiniteDimensional.basisSingleton ι hV (-w) (neg_ne_zero.2 hw),
      FiniteDimensional.basisSingleton_apply .., ?_⟩
    rw [orientation_basisSingleton_neg, h]

/-- In a line, the basis `(c • v)` for a positive scalar `c` gives the same orientation as the
basis `(v)`. -/
@[simp]
theorem TauCeti.orientation_basisSingleton_smul_of_pos {R V ι : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup V] [Module R V] [Unique ι] [Fintype ι] [DecidableEq ι]
    (hV : Module.finrank R V = 1) {c : R} (hc : 0 < c) {v : V} (hv : c • v ≠ 0) :
    (FiniteDimensional.basisSingleton ι hV (c • v) hv).orientation =
      (FiniteDimensional.basisSingleton ι hV v (right_ne_zero_of_smul hv)).orientation := by
  -- The basis `(c • v)` is the basis `(v)` rescaled by the positive unit `c`.
  have hβ : FiniteDimensional.basisSingleton ι hV (c • v) hv =
      (FiniteDimensional.basisSingleton ι hV v (right_ne_zero_of_smul hv)).isUnitSMul
        (w := fun _ ↦ c) fun _ ↦ hc.ne'.isUnit :=
    Module.Basis.eq_of_apply_eq fun i ↦ by
      simp only [FiniteDimensional.basisSingleton_apply, Module.Basis.isUnitSMul_apply]
  rw [hβ, Module.Basis.isUnitSMul, Module.Basis.orientation_unitsSMul, Fintype.prod_unique]
  exact Module.Ray.units_smul_of_pos _ (by simpa using hc) _

/-- **Orientations of the line `R`.** A basis `(t)` of `R` gives `u` times the orientation of the
standard basis `(1)` exactly when `u t > 0`. -/
theorem Module.Basis.orientation_eq_units_smul_singleton_iff {R ι : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [Unique ι] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R R) (u : Rˣ) :
    b.orientation = u • (Module.Basis.singleton ι R).orientation ↔
      0 < (u : R) * b default := by
  -- The basis `(t)` is the standard basis `(1)` rescaled by the unit `t`.
  have ht : b default ≠ 0 := b.ne_zero default
  have hb : b = (Module.Basis.singleton ι R).unitsSMul fun _ ↦ Units.mk0 _ ht :=
    Module.Basis.eq_of_apply_eq fun i ↦ by
      simp [Unique.eq_default i, Module.Basis.unitsSMul_apply, Module.Basis.singleton_apply]
  -- So its orientation is `t⁻¹` times the standard one, which is `u` times it iff `u t > 0`.
  conv_lhs => rw [hb, Module.Basis.orientation_unitsSMul, Fintype.prod_unique, inv_smul_eq_iff,
    smul_smul, eq_comm, units_smul_eq_self_iff]
  simp [mul_comm]

/-- An isomorphism `A` of a line with `R` carries the orientation of the basis `(v)` to the standard
orientation exactly when `A v` is positive. -/
theorem TauCeti.map_orientation_basisSingleton_eq_iff {R V ι : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup V] [Module R V] [Unique ι] [Fintype ι] [DecidableEq ι]
    (hV : Module.finrank R V = 1) {v : V} (hv : v ≠ 0) (A : V ≃ₗ[R] R) :
    Orientation.map ι A (FiniteDimensional.basisSingleton ι hV v hv).orientation =
      (Module.Basis.singleton ι R).orientation ↔ 0 < A v := by
  rw [← Module.Basis.orientation_map]
  simpa using ((FiniteDimensional.basisSingleton ι hV v hv).map
    A).orientation_eq_units_smul_singleton_iff 1

/-- An isomorphism `A` of a line with `R` carries the orientation of the basis `(v)` to the opposite
of the standard orientation exactly when `A v` is negative. -/
theorem TauCeti.map_orientation_basisSingleton_eq_neg_iff {R V ι : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup V] [Module R V] [Unique ι] [Fintype ι] [DecidableEq ι]
    (hV : Module.finrank R V = 1) {v : V} (hv : v ≠ 0) (A : V ≃ₗ[R] R) :
    Orientation.map ι A (FiniteDimensional.basisSingleton ι hV v hv).orientation =
      -(Module.Basis.singleton ι R).orientation ↔ A v < 0 := by
  rw [← Module.Basis.orientation_map]
  simpa [Module.Ray.neg_units_smul] using ((FiniteDimensional.basisSingleton ι hV v hv).map
    A).orientation_eq_units_smul_singleton_iff (-1)
