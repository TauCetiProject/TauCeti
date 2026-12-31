/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.OrthogonalGroup
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# The isometry group of an integral lattice

The self-isometries of an integral lattice `L` form a group `O(L) = Isometry L L` under
composition, with `f * g` the isometry `g` followed by `f`, as for `LinearEquiv.automorphismGroup`.
Restricting a self-isometry to the carrier is a group homomorphism into the automorphism group of
the carrier, and composing with the determinant gives the **determinant** of a self-isometry, a
unit of `ℤ`, hence `±1`. Its kernel is the **special isometry group** `SO(L)`, a subgroup of
index at most two. Negation is a self-isometry of every lattice, the element `-1` of `O(L)`, and
its determinant is `(-1) ^ rank L`; so `SO(L)` is a proper subgroup in odd rank.

A self-isometry is the same as a rational isometry of the ambient form which, together with its
inverse, preserves the carrier; `toIsometryGroup` and `ofIsometryGroup` pass between the two. The
self-isometries acting trivially on the finite quotient `L / d L` form the principal congruence
subgroup of level `d`, which has finite index for `d ≠ 0`; at level two it contains negation.
Conjugation by an isometry `L ≅ M` identifies `O(L)` with `O(M)`, preserving determinants. In rank
at most one `SO(L)` is trivial, and in rank one `O(L) = {±1}`.

## Main definitions

* The `Group` instance on `Isometry L L`: composition, identity and inversion of self-isometries.
* `TauCeti.IntegralLattice.Isometry.carrierEquivHom`: restriction to the carrier as a group
  homomorphism `O(L) →* (L ≃ₗ[ℤ] L)`.
* `TauCeti.IntegralLattice.Isometry.det`: the determinant `O(L) →* ℤˣ`.
* `TauCeti.IntegralLattice.specialOrthogonalGroup`: the subgroup `SO(L)` of determinant one.
* `TauCeti.IntegralLattice.Isometry.neg`: negation, the element `-1` of `O(L)`.
* `TauCeti.IntegralLattice.Isometry.unitsSMul`: multiplication by a unit `u` of `ℤ`, so the
  identity for `u = 1` and negation for `u = -1`.
* `TauCeti.IntegralLattice.specialOrthogonalGroup.toSpecialLinearGroup`: restriction to the
  carrier as a group homomorphism from `SO(L)` to the special linear group of the carrier.
* `TauCeti.IntegralLattice.specialOrthogonalGroup.toMatrix`: the matrix of a proper isometry in a
  finite carrier basis, as a group homomorphism into `Matrix.SpecialLinearGroup ι ℤ`.
* `TauCeti.IntegralLattice.Isometry.toIsometryGroup`: a self-isometry as an element of the isometry
  group of the rational form, with partial inverse
  `TauCeti.IntegralLattice.Isometry.ofIsometryGroup`.
* `TauCeti.IntegralLattice.Isometry.toOrthogonalGroup`: a self-isometry as an element of the
  orthogonal group of the rational norm form.
* `TauCeti.IntegralLattice.Isometry.reductionHom`: the action of `O(L)` on `L / d L`, and
  `TauCeti.IntegralLattice.Isometry.congruenceSubgroup`: its kernel.
* `TauCeti.IntegralLattice.Isometry.conjMulEquiv`: conjugation by an isometry `L ≅ M`, as a group
  isomorphism `O(L) ≃* O(M)`.

## Main results

* `TauCeti.IntegralLattice.Isometry.carrierEquivHom_injective`: a self-isometry is determined by
  its restriction to the carrier.
* `TauCeti.IntegralLattice.Isometry.orientation_map_eq_iff` and
  `TauCeti.IntegralLattice.Isometry.orientation_map_eq_neg_iff`: the determinant detects whether
  a self-isometry preserves or reverses the orientation of any finite carrier basis.
* `TauCeti.IntegralLattice.index_specialOrthogonalGroup_le_two`: `SO(L)` has index at most two.
* `TauCeti.IntegralLattice.Isometry.det_neg`: the determinant of negation is `(-1) ^ rank L`.
* `TauCeti.IntegralLattice.specialOrthogonalGroup.toMatrix_injective`: a proper isometry is
  determined by its matrix in a finite carrier basis.
* `TauCeti.IntegralLattice.Isometry.mem_congruenceSubgroup_iff`: an isometry lies in the
  congruence subgroup of level `d` when it moves every lattice vector by `d` times a lattice
  vector, and `TauCeti.IntegralLattice.Isometry.finiteIndex_congruenceSubgroup`: for `d ≠ 0` this
  subgroup has finite index.
* `TauCeti.IntegralLattice.Isometry.neg_mem_congruenceSubgroup_two`: negation acts trivially on
  `L / 2 L`.
* `TauCeti.IntegralLattice.Isometry.mem_range_toIsometryGroup_iff`: a rational isometry comes from
  a self-isometry exactly when it preserves membership in the carrier.
* `TauCeti.IntegralLattice.Isometry.natCard_isometry_eq`: isometric lattices have isometry groups
  of the same order.
* `TauCeti.IntegralLattice.Isometry.det_conjMulEquiv` and
  `TauCeti.IntegralLattice.Isometry.natCard_specialOrthogonalGroup_eq`: conjugation preserves the
  determinant, so isometric lattices have special isometry groups of the same order.
* `TauCeti.IntegralLattice.natCard_isometry_of_finrank_eq_one`: in rank one `O(L)` has order two.

## References

* W. Ebeling, *Lattices and Codes*, Chapter 1
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 3, §4
-/

public section

namespace TauCeti

namespace IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

namespace Isometry

/-- The self-isometries of an integral lattice form a group under composition: `f * g` is `g`
followed by `f`, the identity is `refl` and the inverse is `symm`, as for
`LinearEquiv.automorphismGroup`. -/
instance : Group (Isometry L L) where
  mul f g := g.trans f
  one := refl L
  inv f := f.symm
  mul_assoc a b c := (trans_assoc c b a).symm
  one_mul f := trans_refl f
  mul_one f := refl_trans f
  inv_mul_cancel f := self_trans_symm f

theorem one_def : (1 : Isometry L L) = refl L := (rfl)

@[simp] theorem carrierEquiv_one_apply (x : L) : (1 : Isometry L L).carrierEquiv x = x := by
  rw [one_def, carrierEquiv_refl, LinearEquiv.refl_apply]

theorem mul_def (f g : Isometry L L) : f * g = g.trans f := (rfl)

@[simp]
theorem carrierEquiv_mul_apply (f g : Isometry L L) (x : L) :
    (f * g).carrierEquiv x = f.carrierEquiv (g.carrierEquiv x) := by
  rw [mul_def, carrierEquiv_trans, LinearEquiv.trans_apply]

/-- Products preserve the property of moving every vector by an element of `P`. -/
theorem carrierEquiv_mul_sub_mem {P : Submodule ℤ L} {f g : Isometry L L}
    (hf : ∀ x, f.carrierEquiv x - x ∈ P) (hg : ∀ x, g.carrierEquiv x - x ∈ P) (x : L) :
    (f * g).carrierEquiv x - x ∈ P := by
  rw [carrierEquiv_mul_apply, ← sub_add_sub_cancel _ (g.carrierEquiv x) x]
  exact P.add_mem (hf _) (hg x)

/-- The submonoid of isometries acting trivially modulo a submodule. -/
def trivialMod (P : Submodule ℤ L) : Submonoid (Isometry L L) where
  carrier := {f | ∀ x, f.carrierEquiv x - x ∈ P}
  one_mem' := fun x ↦ by simp
  mul_mem' := fun hf hg ↦ carrierEquiv_mul_sub_mem hf hg

@[simp] theorem mem_trivialMod {P : Submodule ℤ L} {f : Isometry L L} :
    f ∈ trivialMod P ↔ ∀ x, f.carrierEquiv x - x ∈ P := Iff.rfl

/-- A product moves each vector into the same coset if each factor does. -/
theorem carrierEquiv_prod_sub_mem {P : Submodule ℤ L} {l : List (Isometry L L)}
    (h : ∀ f ∈ l, ∀ x, f.carrierEquiv x - x ∈ P) (x : L) :
    l.prod.carrierEquiv x - x ∈ P :=
  mem_trivialMod.mp ((trivialMod P).list_prod_mem fun f hf ↦ mem_trivialMod.mpr (h f hf)) x

/-- Powers preserve the property of moving every vector by an element of `P`. -/
theorem carrierEquiv_pow_sub_mem {P : Submodule ℤ L} {f : Isometry L L}
    (hf : ∀ x, f.carrierEquiv x - x ∈ P) (m : ℕ) (x : L) :
    (f ^ m).carrierEquiv x - x ∈ P :=
  mem_trivialMod.mp ((trivialMod P).pow_mem (mem_trivialMod.mpr hf) m) x

/-- A product fixes a vector fixed by every factor. -/
theorem carrierEquiv_prod_apply_of_forall_eq {l : List (Isometry L L)} {x : L}
    (h : ∀ f ∈ l, f.carrierEquiv x = x) : l.prod.carrierEquiv x = x := by
  induction l with
  | nil => simp
  | cons f l ih =>
    rw [List.prod_cons, carrierEquiv_mul_apply, ih (fun g hg ↦ h g (List.mem_cons_of_mem _ hg))]
    exact h f List.mem_cons_self

/-- Powers preserve a fixed vector. -/
theorem carrierEquiv_pow_apply_of_eq {f : Isometry L L} {x : L}
    (h : f.carrierEquiv x = x) (m : ℕ) : (f ^ m).carrierEquiv x = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, carrierEquiv_mul_apply, h, ih]

theorem inv_def (f : Isometry L L) : f⁻¹ = f.symm := (rfl)

/-- The rational linear equivalence underlying a product `f * g` of self-isometries is the
equivalence underlying `g` followed by the one underlying `f`. This is not a simp lemma: the
simp normal form of a product applied to a vector is `f (g x)`, as in `mul_apply`. -/
theorem toLinearEquiv_mul (f g : Isometry L L) :
    ((f * g : Isometry L L) : V ≃ₗ[ℚ] V) = (g : V ≃ₗ[ℚ] V).trans (f : V ≃ₗ[ℚ] V) := by
  rw [mul_def, toLinearEquiv_trans]

/-- The rational linear equivalence underlying the inverse of a self-isometry is the inverse of
the underlying equivalence. This is not a simp lemma: the simp normal form of the inverse
applied to a vector is `f.symm x`, as in `inv_apply`. -/
theorem toLinearEquiv_inv (f : Isometry L L) :
    ((f⁻¹ : Isometry L L) : V ≃ₗ[ℚ] V) = (f : V ≃ₗ[ℚ] V).symm := by
  rw [inv_def, toLinearEquiv_symm]

@[simp]
theorem one_apply (x : V) : (1 : Isometry L L) x = x := refl_apply L x

@[simp]
theorem mul_apply (f g : Isometry L L) (x : V) : (f * g) x = f (g x) := trans_apply g f x

@[simp]
theorem inv_apply (f : Isometry L L) (x : V) : f⁻¹ x = f.symm x := (rfl)

/-- Restriction of a self-isometry to the carrier, as a group homomorphism from `O(L)` to the
automorphism group of the carrier. -/
def carrierEquivHom (L : IntegralLattice V) : Isometry L L →* (L ≃ₗ[ℤ] L) where
  toFun e := e.carrierEquiv
  map_one' := carrierEquiv_refl L
  map_mul' f g := by rw [mul_def, carrierEquiv_trans, LinearEquiv.mul_eq_trans]

@[simp]
theorem carrierEquivHom_apply (e : Isometry L L) : carrierEquivHom L e = e.carrierEquiv := (rfl)

/-- The inverse isometry restricts to the inverse linear equivalence of the carrier. -/
@[simp]
theorem carrierEquiv_inv (g : Isometry L L) : g⁻¹.carrierEquiv = g.carrierEquiv.symm := by
  rw [inv_def, carrierEquiv_symm]

/-- A self-isometry is determined by its restriction to the carrier. -/
theorem carrierEquivHom_injective (L : IntegralLattice V) :
    Function.Injective (carrierEquivHom L) :=
  carrierEquiv_injective

/-- The determinant of a self-isometry of an integral lattice: the determinant of its restriction
to the carrier, a unit of `ℤ`. -/
noncomputable def det (L : IntegralLattice V) : Isometry L L →* ℤˣ :=
  LinearEquiv.det.comp (carrierEquivHom L)

theorem det_apply (e : Isometry L L) : det L e = LinearEquiv.det e.carrierEquiv := (rfl)

@[simp]
theorem coe_det (e : Isometry L L) :
    (det L e : ℤ) = LinearMap.det (e.carrierEquiv : L →ₗ[ℤ] L) :=
  LinearEquiv.coe_det e.carrierEquiv

/-- The determinant of a self-isometry is `1` or `-1`. -/
theorem det_eq_one_or_neg_one (e : Isometry L L) : det L e = 1 ∨ det L e = -1 :=
  Int.units_eq_one_or (det L e)

/-- A self-isometry preserves a finite carrier basis orientation exactly when its determinant
is one. -/
theorem orientation_map_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ L) (e : Isometry L L) :
    (b.map e.carrierEquiv).orientation = b.orientation ↔ det L e = 1 := by
  rw [Module.Basis.orientation_comp_linearEquiv_eq_iff_det_pos, ← coe_det]
  rcases det_eq_one_or_neg_one e with h | h <;> simp [h]

/-- A self-isometry reverses a finite carrier basis orientation exactly when its determinant
is minus one. -/
theorem orientation_map_eq_neg_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ L) (e : Isometry L L) :
    (b.map e.carrierEquiv).orientation = -b.orientation ↔ det L e = -1 := by
  rw [Module.Basis.orientation_comp_linearEquiv_eq_neg_iff_det_neg, ← coe_det]
  rcases det_eq_one_or_neg_one e with h | h <;> simp [h]

/-- Negation is a self-isometry of every integral lattice: the element `-1` of `O(L)`. -/
def neg (L : IntegralLattice V) : Isometry L L where
  toIsometryEquiv :=
    { toLinearEquiv := LinearEquiv.neg ℚ
      map_app' x y := by simp }
  map_carrier := by
    have h : ((LinearEquiv.neg ℚ : V ≃ₗ[ℚ] V).restrictScalars ℤ).toLinearMap =
        -(LinearMap.id : V →ₗ[ℤ] V) := by
      ext x
      simp
    rw [h, Submodule.map_neg, Submodule.map_id]

@[simp]
theorem neg_apply (L : IntegralLattice V) (x : V) : neg L x = -x := (rfl)

/-- Negation is distinct from the identity isometry in a nontrivial ambient space. -/
theorem neg_ne_refl (L : IntegralLattice V) [Nontrivial V] : neg L ≠ refl L := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  intro h
  have he : -x = x := by
    simpa only [neg_apply, refl_apply] using congrArg (fun e : Isometry L L ↦ e x) h
  have hz : (2 : ℚ) • x = 0 := by
    rwa [two_smul, ← neg_eq_iff_add_eq_zero]
  exact hx ((smul_eq_zero.mp hz).resolve_left two_ne_zero)

/-- Negation restricts to negation of the carrier. -/
@[simp]
theorem carrierEquiv_neg (L : IntegralLattice V) : (neg L).carrierEquiv = LinearEquiv.neg ℤ := by
  ext x
  simp

/-- Negation is an involution of `O(L)`. -/
@[simp]
theorem neg_mul_neg (L : IntegralLattice V) : neg L * neg L = 1 := by
  ext x
  simp

/-- Negation has order `2` in `O(L)` when the ambient space is nontrivial. -/
@[simp]
theorem orderOf_neg (L : IntegralLattice V) [Nontrivial V] : orderOf (neg L) = 2 :=
  orderOf_eq_prime (by rw [sq, neg_mul_neg]) (neg_ne_refl L)

/-- Negation generates a normal subgroup of the full lattice isometry group. -/
instance instNormalZpowersNeg (L : IntegralLattice V) : (Subgroup.zpowers (neg L)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr
    (Subgroup.mem_center_iff.mpr fun e ↦ Isometry.ext fun x ↦ by simp))

/-- The subgroup generated by negation consists of identity and negation. -/
@[simp]
theorem mem_zpowers_neg_iff {e : Isometry L L} :
    e ∈ Subgroup.zpowers (neg L) ↔ e = 1 ∨ e = neg L :=
  Subgroup.mem_zpowers_iff_of_sq_eq_one (by rw [sq, neg_mul_neg])

/-- Negation becomes trivial in the quotient by the subgroup it generates. -/
@[simp]
theorem mk_neg_eq_one (L : IntegralLattice V) :
    ((neg L : Isometry L L) : Isometry L L ⧸ Subgroup.zpowers (neg L)) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)

/-- The isometry group of a lattice in a nontrivial space has twice as many elements as its
quotient by negation. -/
theorem two_mul_natCard_quotient_zpowers_neg (L : IntegralLattice V) [Nontrivial V] :
    2 * Nat.card (Isometry L L ⧸ Subgroup.zpowers (neg L)) = Nat.card (Isometry L L) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (neg L)),
    Nat.card_zpowers, orderOf_neg, mul_comm]

/-- The determinant of negation is `(-1) ^ rank L`. -/
@[simp]
theorem det_neg (L : IntegralLattice V) : det L (neg L) = (-1) ^ Module.finrank ℤ L := by
  apply Units.ext
  rw [coe_det, carrierEquiv_neg, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have h : ((LinearEquiv.neg ℤ : L ≃ₗ[ℤ] L) : L →ₗ[ℤ] L) = (-1 : ℤ) • LinearMap.id := by
    ext x
    simp
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- Multiplication by a unit `u` of `ℤ`, that is by `±1`, is a self-isometry of every integral
lattice. -/
def unitsSMul (u : ℤˣ) (L : IntegralLattice V) : Isometry L L where
  toIsometryEquiv :=
    { toFun x := (u : ℤ) • x
      invFun x := (u : ℤ) • x
      map_add' := smul_add _
      map_smul' c x := smul_comm _ c x
      left_inv x := by simp [smul_smul]
      right_inv x := by simp [smul_smul]
      map_app' x y := by
        simp only [map_zsmul, LinearMap.smul_apply, smul_smul, ← Units.val_mul,
          Int.units_mul_self, Units.val_one, one_smul] }
  map_carrier := by
    ext x
    simp only [Submodule.mem_map]
    refine ⟨?_, fun hx ↦ ⟨(u : ℤ) • x, zsmul_mem hx _, by simp [smul_smul]⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact zsmul_mem hy _

@[simp]
theorem unitsSMul_apply (u : ℤˣ) (L : IntegralLattice V) (x : V) :
    unitsSMul u L x = (u : ℤ) • x := (rfl)

/-- Multiplication by the unit `1` is the identity of `O(L)`. -/
@[simp]
theorem unitsSMul_one (L : IntegralLattice V) : unitsSMul 1 L = 1 := by
  ext x
  simp

/-- Multiplication by the unit `-1` is negation. -/
@[simp]
theorem unitsSMul_neg_one (L : IntegralLattice V) : unitsSMul (-1) L = neg L := by
  ext x
  simp

/-- Multiplication by a product of units is the product in `O(L)` of the multiplications. -/
theorem unitsSMul_mul (u v : ℤˣ) (L : IntegralLattice V) :
    unitsSMul (u * v) L = unitsSMul u L * unitsSMul v L := by
  ext x
  simp [mul_smul]

/-- Multiplication by a unit of `ℤ` is an involution, since `u * u = 1`. -/
@[simp]
theorem symm_unitsSMul (u : ℤˣ) (L : IntegralLattice V) :
    (unitsSMul u L).symm = unitsSMul u L := by
  rw [← inv_def, inv_eq_iff_mul_eq_one, ← unitsSMul_mul, Int.units_mul_self, unitsSMul_one]

end Isometry

section

variable (δ : L)

/-- The integral isometries fixing a specified lattice vector. -/
def vectorStabilizer : Subgroup (Isometry L L) :=
  (MulAction.stabilizer (L ≃ₗ[ℤ] L) δ).comap (Isometry.carrierEquivHom L)

/-- An isometry belongs to the stabilizer exactly when it fixes the vector. -/
@[simp] theorem mem_vectorStabilizer_iff (g : Isometry L L) :
    g ∈ vectorStabilizer δ ↔ g.carrierEquiv δ = δ := by
  rw [vectorStabilizer, Subgroup.mem_comap, MulAction.mem_stabilizer_iff,
    Isometry.carrierEquivHom_apply, LinearEquiv.smul_def]

/-- Every element of the stabilizer fixes the specified vector. -/
@[simp] theorem vectorStabilizer_carrierEquiv_self (g : vectorStabilizer δ) :
    g.val.carrierEquiv δ = δ :=
  (mem_vectorStabilizer_iff δ g.val).mp g.property

end

/-- The special isometry group `SO(L)`: the subgroup of the isometry group `O(L) = Isometry L L`
of self-isometries of determinant one. -/
noncomputable def specialOrthogonalGroup (L : IntegralLattice V) : Subgroup (Isometry L L) :=
  (Isometry.det L).ker

@[simp]
theorem mem_specialOrthogonalGroup_iff {e : Isometry L L} :
    e ∈ specialOrthogonalGroup L ↔ Isometry.det L e = 1 :=
  MonoidHom.mem_ker

/-- `SO(L)` has index at most two in `O(L)`, the determinant taking values in `ℤˣ = {±1}`. -/
theorem index_specialOrthogonalGroup_le_two (L : IntegralLattice V) :
    (specialOrthogonalGroup L).index ≤ 2 := by
  rw [specialOrthogonalGroup, Subgroup.index_ker]
  calc Nat.card (Isometry.det L).range ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective _
        Subtype.val_injective
    _ = 2 := Nat.card_eq_fintype_card.trans Fintype.card_units_int

/-- The determinant-one subgroup has finite index, even when the isometry group is infinite. -/
instance (L : IntegralLattice V) : (specialOrthogonalGroup L).FiniteIndex :=
  Subgroup.finiteIndex_ker (Isometry.det L)

/-- The index of the special orthogonal group is one or two. -/
theorem index_specialOrthogonalGroup_eq_one_or_two (L : IntegralLattice V) :
    (specialOrthogonalGroup L).index = 1 ∨ (specialOrthogonalGroup L).index = 2 := by
  have h := index_specialOrthogonalGroup_le_two L
  have h₀ := (inferInstance : (specialOrthogonalGroup L).FiniteIndex).index_ne_zero
  omega

/-- The special orthogonal group has index two exactly when an improper isometry exists. -/
theorem index_specialOrthogonalGroup_eq_two_iff (L : IntegralLattice V) :
    (specialOrthogonalGroup L).index = 2 ↔ ∃ e : Isometry L L, Isometry.det L e = -1 := by
  constructor
  · intro h
    by_contra! hn
    have ht : specialOrthogonalGroup L = ⊤ := by
      apply top_unique
      intro e _
      exact mem_specialOrthogonalGroup_iff.mpr
        ((Isometry.det_eq_one_or_neg_one e).resolve_right (hn e))
    have h₁ := (Subgroup.index_eq_one.mpr ht)
    omega
  · rintro ⟨e, he⟩
    rcases index_specialOrthogonalGroup_eq_one_or_two L with h | h
    · have hm : e ∈ specialOrthogonalGroup L := by
        rw [Subgroup.index_eq_one.mp h]
        trivial
      have : (1 : ℤˣ) = -1 := (mem_specialOrthogonalGroup_iff.mp hm).symm.trans he
      have := congrArg Units.val this
      norm_num at this
    · exact h

/-- Negation lies in `SO(L)` exactly when the rank of `L` is even. -/
theorem neg_mem_specialOrthogonalGroup_iff (L : IntegralLattice V) :
    Isometry.neg L ∈ specialOrthogonalGroup L ↔ Even (Module.finrank ℤ L) := by
  rw [mem_specialOrthogonalGroup_iff, Isometry.det_neg, neg_one_pow_eq_one_iff_even]
  exact fun h ↦ by simpa using congrArg Units.val h

namespace specialOrthogonalGroup

/-- Restriction of a proper isometry to the carrier, as a group homomorphism from `SO(L)` to the
special linear group of the carrier. -/
def toSpecialLinearGroup (L : IntegralLattice V) :
    specialOrthogonalGroup L →* _root_.SpecialLinearGroup ℤ L where
  toFun g := ⟨(g : Isometry L L).carrierEquiv,
    (Isometry.det_apply _).symm.trans (mem_specialOrthogonalGroup_iff.mp g.prop)⟩
  map_one' := Subtype.ext (by simpa using map_one (Isometry.carrierEquivHom L))
  map_mul' g h :=
    Subtype.ext (by simpa using map_mul (Isometry.carrierEquivHom L) (g : Isometry L L) h)

@[simp]
theorem coe_toSpecialLinearGroup_apply (g : specialOrthogonalGroup L) :
    (toSpecialLinearGroup L g : L ≃ₗ[ℤ] L) = (g : Isometry L L).carrierEquiv := (rfl)

/-- A proper isometry is determined by its restriction to the carrier. -/
theorem toSpecialLinearGroup_injective (L : IntegralLattice V) :
    Function.Injective (toSpecialLinearGroup L) := fun _ _ h ↦
  Subtype.ext (Isometry.carrierEquiv_injective (congrArg Subtype.val h))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a proper isometry in a finite carrier basis `b`, as a group homomorphism from
`SO(L)` to `Matrix.SpecialLinearGroup ι ℤ`. -/
noncomputable def toMatrix (b : Module.Basis ι ℤ L) :
    specialOrthogonalGroup L →* Matrix.SpecialLinearGroup ι ℤ :=
  (Matrix.SpecialLinearGroup.toLin_equiv b).symm.toMonoidHom.comp (toSpecialLinearGroup L)

@[simp]
theorem coe_toMatrix_apply (b : Module.Basis ι ℤ L) (g : specialOrthogonalGroup L) :
    ((toMatrix b g : Matrix.SpecialLinearGroup ι ℤ) : Matrix ι ι ℤ) =
      LinearMap.toMatrix b b ((g : Isometry L L).carrierEquiv : L →ₗ[ℤ] L) :=
  Matrix.SpecialLinearGroup.toLin_equiv.symm_toLinearMap_eq b _

/-- A proper isometry is determined by its matrix in a finite carrier basis. -/
theorem toMatrix_injective (b : Module.Basis ι ℤ L) : Function.Injective (toMatrix b) :=
  (Matrix.SpecialLinearGroup.toLin_equiv b).symm.injective.comp (toSpecialLinearGroup_injective L)

end specialOrthogonalGroup

/-- In rank at most one `SO(L)` is trivial, since the determinant kernel of a free module of
rank at most one is trivial. -/
theorem specialOrthogonalGroup_eq_bot_of_finrank_le_one (h : Module.finrank ℤ L ≤ 1) :
    specialOrthogonalGroup L = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ Isometry.carrierEquivHom_injective L ?_
  have hk : g.carrierEquiv ∈ (LinearEquiv.det (R := ℤ) (M := L)).ker := by
    rw [MonoidHom.mem_ker, ← Isometry.det_apply]
    exact mem_specialOrthogonalGroup_iff.mp hg
  rw [LinearEquiv.det_ker_eq_bot_of_finrank_le_one h, Subgroup.mem_bot] at hk
  rw [map_one, Isometry.carrierEquivHom_apply, hk]

/-- In rank one the isometry group is `{±1}`, of order two. -/
theorem natCard_isometry_of_finrank_eq_one (h : Module.finrank ℤ L = 1) :
    Nat.card (Isometry L L) = 2 := by
  have hi : (specialOrthogonalGroup L).index = 2 :=
    (index_specialOrthogonalGroup_eq_two_iff L).mpr ⟨Isometry.neg L, by
      rw [Isometry.det_neg, h, pow_one]⟩
  rw [← (specialOrthogonalGroup L).card_mul_index, hi,
    specialOrthogonalGroup_eq_bot_of_finrank_le_one h.le, Subgroup.card_bot, one_mul]

namespace Isometry

open LinearMap (BilinForm)
open TauCeti.BilinForm
open scoped Pointwise

/-! ### Rational isometries preserving the carrier -/

/-- A self-isometry of a lattice, as an element of the isometry group of its rational form. -/
noncomputable def toIsometryGroup (L : IntegralLattice V) :
    Isometry L L →* L.form.isometryGroup where
  toFun g := (L.form.isometryGroupEquivIsometryEquiv).symm g.toIsometryEquiv
  map_one' := Subtype.ext (LinearEquiv.ext fun x ↦ by simp)
  map_mul' g h := Subtype.ext (LinearEquiv.ext fun x ↦ by simp)

@[simp]
theorem toIsometryGroup_apply (g : Isometry L L) (x : V) :
    (toIsometryGroup L g : V ≃ₗ[ℚ] V) x = g x := by
  simp [toIsometryGroup]

theorem toIsometryGroup_injective (L : IntegralLattice V) :
    Function.Injective (toIsometryGroup L) := fun g h hgh ↦
  Isometry.ext fun x ↦ by simpa using LinearEquiv.congr_fun (congrArg Subtype.val hgh) x

/-- A self-isometry of `L`, as an element of the orthogonal group of the rational norm form
`L.norm`: the isometry group of the rational form, identified with that orthogonal group by
`TauCeti.IntegralLattice.orthogonalGroup_norm`. -/
noncomputable def toOrthogonalGroup (L : IntegralLattice V) :
    Isometry L L →* QuadraticMap.orthogonalGroup L.norm :=
  (MulEquiv.subgroupCongr (orthogonalGroup_norm L).symm).toMonoidHom.comp (toIsometryGroup L)

@[simp]
theorem toOrthogonalGroup_apply (g : Isometry L L) (x : V) :
    (toOrthogonalGroup L g : V ≃ₗ[ℚ] V) x = g x := by
  simp [toOrthogonalGroup]

theorem toOrthogonalGroup_injective (L : IntegralLattice V) :
    Function.Injective (toOrthogonalGroup L) := fun g h hgh ↦
  Isometry.ext fun x ↦ by
    simpa using LinearEquiv.congr_fun (congrArg Subtype.val hgh) x

/-- A rational isometry of `L` which, together with its inverse, maps the carrier into itself is an
isometry of `L`. -/
noncomputable def ofIsometryGroup (G : L.form.isometryGroup)
    (h : ∀ x ∈ L.carrier, (G : V ≃ₗ[ℚ] V) x ∈ L.carrier)
    (h' : ∀ x ∈ L.carrier, (G : V ≃ₗ[ℚ] V).symm x ∈ L.carrier) : Isometry L L where
  toIsometryEquiv := L.form.isometryGroupEquivIsometryEquiv G
  map_carrier := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      simpa using h x hx
    · intro x hx
      exact ⟨_, h' x hx, by simp⟩

@[simp]
theorem ofIsometryGroup_apply (G : L.form.isometryGroup) (h h') (x : V) :
    ofIsometryGroup G h h' x = (G : V ≃ₗ[ℚ] V) x := by
  simp [ofIsometryGroup, ← Isometry.coe_toIsometryEquiv]

@[simp]
theorem toIsometryGroup_ofIsometryGroup (G : L.form.isometryGroup) (h h') :
    toIsometryGroup L (ofIsometryGroup G h h') = G :=
  Subtype.ext (LinearEquiv.ext fun x ↦ by simp)

@[simp]
theorem ofIsometryGroup_toIsometryGroup (g : Isometry L L) (h h') :
    ofIsometryGroup (toIsometryGroup L g) h h' = g :=
  Isometry.ext fun x ↦ by simp

/-- A rational isometry of `L` comes from a self-isometry of `L` exactly when it preserves
membership in the carrier. -/
theorem mem_range_toIsometryGroup_iff {G : L.form.isometryGroup} :
    G ∈ (toIsometryGroup L).range ↔ ∀ x, (G : V ≃ₗ[ℚ] V) x ∈ L.carrier ↔ x ∈ L.carrier := by
  refine ⟨?_, fun h ↦ ⟨ofIsometryGroup G (fun x hx ↦ (h x).mpr hx) fun x hx ↦ (h _).mp ?_,
    toIsometryGroup_ofIsometryGroup G _ _⟩⟩
  · rintro ⟨g, rfl⟩ x
    simp
  · rwa [LinearEquiv.apply_symm_apply]

/-- A subgroup of rational isometries of `L` each mapping the carrier into itself consists of
self-isometries of `L`. -/
theorem le_range_toIsometryGroup {H : Subgroup (L.form.isometryGroup)}
    (hH : ∀ G ∈ H, ∀ x ∈ L.carrier, (G : V ≃ₗ[ℚ] V) x ∈ L.carrier) :
    H ≤ (toIsometryGroup L).range := fun G hG ↦
  mem_range_toIsometryGroup_iff.mpr fun x ↦ ⟨fun hx ↦ by
    simpa using hH _ (inv_mem hG) _ hx, hH G hG x⟩

/-! ### Congruence subgroups -/

/-- The action of a self-isometry of `L` on the quotient `L / d L` of its carrier. -/
noncomputable def reductionHom (L : IntegralLattice V) (d : ℤ) :
    Isometry L L →* Module.End ℤ (QuotSMulTop d L) where
  toFun g := QuotSMulTop.map d (g.carrierEquiv : L →ₗ[ℤ] L)
  map_one' := by
    rw [one_def, carrierEquiv_refl]
    exact QuotSMulTop.map_id d L
  map_mul' g h := by
    rw [mul_def, carrierEquiv_trans, LinearEquiv.coe_trans, QuotSMulTop.map_comp,
      Module.End.mul_eq_comp]

/-- A self-isometry acts on `L / d L` as the reduction modulo `d` of its carrier map. -/
theorem reductionHom_apply (d : ℤ) (g : Isometry L L) :
    reductionHom L d g = QuotSMulTop.map d (g.carrierEquiv : L →ₗ[ℤ] L) :=
  (rfl)

@[simp]
theorem reductionHom_apply_mk (d : ℤ) (g : Isometry L L) (x : L) :
    reductionHom L d g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g.carrierEquiv x) :=
  QuotSMulTop.map_apply_mk ..

/-- The principal congruence subgroup of level `d`: the self-isometries of `L` acting trivially
on `L / d L`. -/
noncomputable def congruenceSubgroup (L : IntegralLattice V) (d : ℤ) : Subgroup (Isometry L L) :=
  (reductionHom L d).ker

/-- The congruence subgroup of level `d` is the kernel of the action on `L / d L`. -/
@[simp]
theorem ker_reductionHom (L : IntegralLattice V) (d : ℤ) :
    (reductionHom L d).ker = congruenceSubgroup L d :=
  (rfl)

/-- An isometry lies in the congruence subgroup of level `d` exactly when it moves every lattice
vector by `d` times a lattice vector. -/
theorem mem_congruenceSubgroup_iff {d : ℤ} {g : Isometry L L} :
    g ∈ congruenceSubgroup L d ↔ ∀ x : L, ∃ y : L, g.carrierEquiv x - x = d • y := by
  rw [congruenceSubgroup, MonoidHom.mem_ker]
  refine ⟨fun hg x ↦ ?_, fun hg ↦ Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_)⟩
  · have h := LinearMap.congr_fun hg (Submodule.Quotient.mk x)
    rw [one_apply_eq_self, reductionHom_apply_mk, Submodule.Quotient.eq,
      Submodule.mem_smul_pointwise_iff_exists] at h
    obtain ⟨y, -, hy⟩ := h
    exact ⟨y, hy.symm⟩
  · obtain ⟨y, hy⟩ := hg x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, one_apply_eq_self,
      reductionHom_apply_mk, Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨y, Submodule.mem_top, hy.symm⟩

/-- The congruence subgroups of levels `-d` and `d` coincide. -/
@[simp]
theorem congruenceSubgroup_neg (L : IntegralLattice V) (d : ℤ) :
    congruenceSubgroup L (-d) = congruenceSubgroup L d := by
  ext g
  simp only [mem_congruenceSubgroup_iff]
  exact forall_congr' fun x ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨-y, by rw [hy, neg_smul, smul_neg]⟩,
    fun ⟨y, hy⟩ ↦ ⟨-y, by rw [hy, neg_smul_neg]⟩⟩

/-- Negation acts trivially on `L / 2 L`, since `-x - x = 2 • (-x)`. -/
theorem neg_mem_congruenceSubgroup_two (L : IntegralLattice V) :
    neg L ∈ congruenceSubgroup L 2 :=
  mem_congruenceSubgroup_iff.mpr fun x ↦ ⟨-x, by
    rw [carrierEquiv_neg, LinearEquiv.neg_apply, smul_neg, two_zsmul, neg_add]
    abel⟩

/-- The subgroup `{±1}` generated by negation lies in the congruence subgroup of level two. -/
theorem zpowers_neg_le_congruenceSubgroup_two (L : IntegralLattice V) :
    Subgroup.zpowers (neg L) ≤ congruenceSubgroup L 2 :=
  Subgroup.zpowers_le.mpr (neg_mem_congruenceSubgroup_two L)

/-- For a positive level `d`, the congruence subgroup of level `d` has finite index in `O(L)`. -/
instance (L : IntegralLattice V) (d : ℕ) [NeZero d] : (congruenceSubgroup L d).FiniteIndex := by
  have : Finite (Module.End ℤ (QuotSMulTop (d : ℤ) L)) :=
    Finite.of_injective _ DFunLike.coe_injective
  rw [congruenceSubgroup, ← MonoidHom.ker_toHomUnits]
  infer_instance

/-- For `d ≠ 0`, the congruence subgroup of level `d` has finite index in `O(L)`. -/
theorem finiteIndex_congruenceSubgroup (L : IntegralLattice V) {d : ℤ} (hd : d ≠ 0) :
    (congruenceSubgroup L d).FiniteIndex := by
  have : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.mpr hd⟩
  rcases Int.natAbs_eq d with h | h <;> rw [h]
  · infer_instance
  · rw [congruenceSubgroup_neg]
    infer_instance

/-! ### Conjugation -/

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {M : IntegralLattice W}

/-- Conjugation by an isometry `e : L ≅ M` identifies the isometry groups `O(L)` and `O(M)`:
a self-isometry `g` of `L` goes to `e ∘ g ∘ e⁻¹`. -/
def conjMulEquiv (e : Isometry L M) : Isometry L L ≃* Isometry M M where
  toFun g := (e.symm.trans g).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv g := Isometry.ext fun x ↦ by simp [trans_apply, symm_apply_apply]
  right_inv g := Isometry.ext fun x ↦ by simp [trans_apply, apply_symm_apply]
  map_mul' f g := Isometry.ext fun x ↦ by simp [mul_apply, trans_apply, symm_apply_apply]

@[simp]
theorem conjMulEquiv_apply (e : Isometry L M) (g : Isometry L L) (y : W) :
    e.conjMulEquiv g y = e (g (e.symm y)) := by
  simp [conjMulEquiv, trans_apply]

@[simp]
theorem conjMulEquiv_symm_apply (e : Isometry L M) (g : Isometry M M) (x : V) :
    e.conjMulEquiv.symm g x = e.symm (g (e x)) := by
  simp [conjMulEquiv, trans_apply]

/-- Conjugation by an isometry preserves the determinant. -/
@[simp]
theorem det_conjMulEquiv (e : Isometry L M) (g : Isometry L L) :
    det M (e.conjMulEquiv g) = det L g := by
  have h : (e.conjMulEquiv g).carrierEquiv =
      (e.carrierEquiv.symm.trans g.carrierEquiv).trans e.carrierEquiv := by
    ext x
    simp [coe_carrierEquiv_apply, coe_carrierEquiv_symm_apply]
  rw [det_apply, det_apply, h, LinearEquiv.det_conj]

/-- Isometric lattices have isometry groups of the same cardinality. -/
theorem natCard_isometry_eq (e : Isometry L M) :
    Nat.card (Isometry L L) = Nat.card (Isometry M M) :=
  Nat.card_congr e.conjMulEquiv.toEquiv

/-- Isometric lattices have special isometry groups of the same cardinality. -/
theorem natCard_specialOrthogonalGroup_eq (e : Isometry L M) :
    Nat.card (specialOrthogonalGroup L) = Nat.card (specialOrthogonalGroup M) :=
  Nat.card_congr <| e.conjMulEquiv.toEquiv.subtypeEquiv fun g ↦ by
    simp [mem_specialOrthogonalGroup_iff]

end Isometry

end IntegralLattice

end TauCeti
