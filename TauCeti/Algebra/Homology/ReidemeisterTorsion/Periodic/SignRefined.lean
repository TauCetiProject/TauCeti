/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.Basic
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Basic
import TauCeti.Algebra.Homology.ModuleCat.Finrank
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Algebra.Ring.Parity
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# The sign-refined torsion of a based two-periodic complex

Let `C` be a two-periodic complex of vector spaces over a field `F`, with ordered bases `c`, and
write `r₀` and `r₁` for the ranks of its differentials `C₀ → C₁` and `C₁ → C₀`. The torsion
`τ(C) = HomologicalComplex.parityTorsion c` is multiplicative on direct sums only up to a sign:
`τ(C₁ ⊞ C₃) = (-1) ^ (r₀(C₃) r₁(C₁) + r₁(C₃) r₀(C₁)) · τ(C₁) · τ(C₃)`
(`HomologicalComplex.parityTorsion_biprod`). The **sign-refined torsion**

`τ'(C) = (-1) ^ (r₀ r₁) · τ(C)`

(`HomologicalComplex.signRefinedParityTorsion`) removes this sign. The ranks of the differentials
of a direct sum are the sums of the ranks (`HomologicalComplex.finrank_range_biprod_d`), so the
exponent `r₀ r₁` of `C₁ ⊞ C₃` is `r₀(C₁) r₁(C₁) + r₀(C₃) r₁(C₃)` plus the exponent of the sign
above, up to an even number, and `τ'(C₁ ⊞ C₃) = τ'(C₁) · τ'(C₃)`
(`HomologicalComplex.signRefinedParityTorsion_biprod`). The same sign governs the cancellation of
a pair of generators joined by a differential: in a complex `C` obtained from
`D` by adding a pair `z⁺ → z⁻` with coefficient `a`, the torsions satisfy
`τ(C) = (-1) ^ q · a · τ(D)` or `(-1) ^ q · a⁻¹ · τ(D)`, where `q` is the rank of the other
differential of `D` (`HomologicalComplex.parityTorsion_eq_of_cancel_zero_one`,
`HomologicalComplex.parityTorsion_eq_of_cancel_one_zero`), and the sign-refined torsions differ by
`a` or `a⁻¹` exactly. Over a finite product of fields the sign `(-1) ^ q` depends on the field
component, so only the sign-refined torsion satisfies the birth–death identities of Floer–Novikov
torsion without a componentwise sign; these identities are proved in
`TauCeti.Algebra.Homology.ReidemeisterTorsion.Cancellation`.

The sign-refined torsion keeps the normalizations of the torsion. It vanishes exactly when `C` is
not acyclic (`HomologicalComplex.signRefinedParityTorsion_eq_zero_iff`). When one of the two
differentials vanishes it is the torsion itself: the zero complex has sign-refined torsion `1`
(`HomologicalComplex.signRefinedParityTorsion_eq_one`), and the elementary complex `F → F` given
by multiplication by `a` from the odd to the even space has sign-refined torsion `a⁻¹`
(`HomologicalComplex.signRefinedParityTorsion_of_d_zero_one`). Since the ranks do not depend on
the bases, it changes under a change of bases by the same determinants as the torsion
(`HomologicalComplex.signRefinedParityTorsion_eq_mul_det`), it is invariant under isomorphisms of
based complexes (`HomologicalComplex.signRefinedParityTorsion_map`), and it is natural under scalar
extension (`HomologicalComplex.map_signRefinedParityTorsion`). Shifting by an even integer does not
change it (`HomologicalComplex.signRefinedParityTorsion_shift_of_even`). Shifting by an odd integer
exchanges the even and odd terms, hence the two ranks, and keeps the product `r₀ r₁`: as for the
torsion, the result is `(-1) ^ n₀ · τ'(C)⁻¹`
(`HomologicalComplex.signRefinedParityTorsion_shift_of_odd`).

Over a reduced Artinian ring `Q`, the finite product of its residue fields, the componentwise
sign-refined torsion of a based complex over a commutative ring `A` along `f : A →+* Q`
(`HomologicalComplex.componentwiseSignRefinedParityTorsion`) is the element of `Q` whose component
in each residue field `Q ⧸ m` is the sign-refined torsion of the coordinate base change of `C`
along `A → Q → Q ⧸ m`, as for the componentwise torsion
`HomologicalComplex.componentwiseParityTorsion`. It differs from the componentwise torsion by an
element `ε` with `ε * ε = 1`, a sign in each component
(`HomologicalComplex.exists_componentwiseSignRefinedParityTorsion_eq_mul`), and has the same
zero pattern, normalization, field case, naturality, basis-change formula and invariance under
isomorphisms, and the same behaviour under shifts
(`HomologicalComplex.componentwiseSignRefinedParityTorsion_shift_of_even`,
`HomologicalComplex.componentwiseSignRefinedParityTorsion_shift_of_odd`). Hence an identity between
componentwise sign-refined torsions up to a sign of `ℤ` gives the same identity between
componentwise torsions up to such an element `ε`
(`HomologicalComplex.exists_componentwiseParityTorsion_eq_mul_of_signRefined`).

Modulo signs and deck monomials, as a `TauCeti.TorsionClass`, the componentwise sign-refined torsion
does not depend on bases chosen up to signed deck monomials, nor on their order
(`TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_eq_of_mk_det_eq_one`,
`TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_reindex`), and an odd shift takes
the componentwise inverse of its class
(`TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_shift_of_odd`). These are not
consequences of the corresponding statements for the torsion: a class only absorbs a sign common to
all field components, while `(-1) ^ (r₀ r₁)` may differ from one component to the next.

## Main definitions

* `HomologicalComplex.signRefinedParityTorsion`: the sign-refined torsion of a based two-periodic
  complex over a field.
* `HomologicalComplex.componentwiseSignRefinedParityTorsion`: the componentwise sign-refined torsion
  in a reduced Artinian ring.

## Main results

* `HomologicalComplex.signRefinedParityTorsion_eq_zero_iff`: the sign-refined torsion vanishes
  exactly when the complex is not acyclic.
* `HomologicalComplex.signRefinedParityTorsion_of_d_zero_one`,
  `HomologicalComplex.signRefinedParityTorsion_of_d_one_zero`,
  `HomologicalComplex.signRefinedParityTorsion_eq_one`: the two-term and zero complexes.
* `HomologicalComplex.signRefinedParityTorsion_eq_mul_det`,
  `HomologicalComplex.signRefinedParityTorsion_reindex`: the basis-change formula, and its case of
  reordered bases.
* `HomologicalComplex.signRefinedParityTorsion_map`: invariance under isomorphisms of based
  complexes.
* `HomologicalComplex.signRefinedParityTorsion_shift_of_even`,
  `HomologicalComplex.signRefinedParityTorsion_shift_of_odd`: the sign-refined torsion of a shift.
* `HomologicalComplex.signRefinedParityTorsion_biprod`: the sign-refined torsion is multiplicative
  on direct sums, with no sign.
* `HomologicalComplex.map_signRefinedParityTorsion`: scalar extension along a homomorphism of
  fields.
* `HomologicalComplex.mk_componentwiseSignRefinedParityTorsion`,
  `HomologicalComplex.isUnit_componentwiseSignRefinedParityTorsion_iff`,
  `HomologicalComplex.componentwiseSignRefinedParityTorsion_eq_zero_iff`,
  `HomologicalComplex.componentwiseSignRefinedParityTorsion_id`,
  `HomologicalComplex.map_componentwiseSignRefinedParityTorsion`,
  `HomologicalComplex.componentwiseSignRefinedParityTorsion_eq_mul_det`: the components, zero
  pattern, field case, naturality and basis-change formula of the componentwise sign-refined
  torsion.
* `HomologicalComplex.exists_componentwiseSignRefinedParityTorsion_eq_mul`,
  `HomologicalComplex.exists_componentwiseParityTorsion_eq_mul_of_signRefined`: the componentwise
  sign-refined torsion is the componentwise torsion up to a componentwise sign.
* `HomologicalComplex.componentwiseSignRefinedParityTorsion_eq_of_toMatrix_eq`,
  `HomologicalComplex.componentwiseSignRefinedParityTorsion_reindex`,
  `HomologicalComplex.componentwiseSignRefinedParityTorsion_map`: invariance under a change of
  coefficient ring preserving the matrices, reordering of the bases, and isomorphisms.
* `HomologicalComplex.componentwiseSignRefinedParityTorsion_shift_of_even`,
  `HomologicalComplex.componentwiseSignRefinedParityTorsion_shift_of_odd`: the componentwise
  sign-refined torsion of a shift.
* `TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_eq_of_mk_det_eq_one`,
  `TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_reindex`,
  `TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_shift_of_odd`: classes under base
  changes and odd shifts.

## References

* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §I.3 and §I.18 (the sign
  of the multiplicativity of torsion, and sign-refined torsions).
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, §3 (the birth–death identities of torsion).
-/

public section

noncomputable section

open CategoryTheory Module

namespace HomologicalComplex

section Field

/-! ### The sign-refined torsion over a field -/

variable {F : Type*} [Field F] (C : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2)))
  {n : ZMod 2 → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i))

/-- The sign-refined torsion of a based two-periodic complex of vector spaces: the torsion
`HomologicalComplex.parityTorsion c` multiplied by `(-1) ^ (r₀ r₁)`, where `r₀` and `r₁` are the
ranks of the even-to-odd and odd-to-even differentials. It is `0` exactly when `C` is not
acyclic. -/
def signRefinedParityTorsion : F :=
  (-1) ^ (finrank F (LinearMap.range (C.d 0 1).hom) * finrank F (LinearMap.range (C.d 1 0).hom)) *
    C.parityTorsion c

theorem signRefinedParityTorsion_def :
    C.signRefinedParityTorsion c = (-1) ^ (finrank F (LinearMap.range (C.d 0 1).hom) *
      finrank F (LinearMap.range (C.d 1 0).hom)) * C.parityTorsion c :=
  (rfl)

variable {C c}

/-- The sign-refined torsion of a two-periodic complex vanishes exactly when the complex is not
acyclic. -/
@[simp]
theorem signRefinedParityTorsion_eq_zero_iff : C.signRefinedParityTorsion c = 0 ↔ ¬C.Acyclic := by
  simp [signRefinedParityTorsion_def]

/-- The sign-refined torsion of a two-periodic complex that is not acyclic is `0`. -/
@[simp]
theorem signRefinedParityTorsion_of_not_acyclic (h : ¬C.Acyclic) :
    C.signRefinedParityTorsion c = 0 :=
  signRefinedParityTorsion_eq_zero_iff.2 h

/-- The sign-refined torsion of an acyclic two-periodic complex is nonzero. -/
theorem signRefinedParityTorsion_ne_zero (h : C.Acyclic) : C.signRefinedParityTorsion c ≠ 0 :=
  fun h₀ ↦ signRefinedParityTorsion_eq_zero_iff.1 h₀ h

/-- A based two-periodic complex whose even and odd bases have different sizes is not acyclic, so
its sign-refined torsion is `0`. -/
theorem signRefinedParityTorsion_eq_zero_of_ne (h : n 0 ≠ n 1) :
    C.signRefinedParityTorsion c = 0 := by
  rw [signRefinedParityTorsion_def, parityTorsion_eq_zero_of_ne h, mul_zero]

/-- A two-periodic complex one of whose two differentials vanishes has sign-refined torsion equal
to its torsion. -/
theorem signRefinedParityTorsion_eq_parityTorsion (hd : C.d 0 1 = 0 ∨ C.d 1 0 = 0) :
    C.signRefinedParityTorsion c = C.parityTorsion c := by
  have h : finrank F (LinearMap.range (C.d 0 1).hom) * finrank F (LinearMap.range (C.d 1 0).hom) =
      0 := by
    rcases hd with hd | hd <;>
      rw [hd, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot] <;> simp
  rw [signRefinedParityTorsion_def, h, pow_zero, one_mul]

/-- The sign-refined torsion of a two-periodic complex whose even-to-odd differential vanishes and
whose two spaces have the same dimension is the inverse of the determinant of the odd-to-even
differential in the bases `c`. For instance multiplication by `a` on `F` from the odd to the even
degree has sign-refined torsion `a⁻¹`. -/
theorem signRefinedParityTorsion_of_d_zero_one (hd : C.d 0 1 = 0) (hn : n 0 = n 1) :
    C.signRefinedParityTorsion c =
      ((c 0).det fun l ↦ (C.d 1 0).hom (c 1 (Fin.cast hn l)))⁻¹ := by
  rw [signRefinedParityTorsion_eq_parityTorsion (.inl hd), parityTorsion_of_d_zero_one hd]

/-- The sign-refined torsion of a two-periodic complex whose odd-to-even differential vanishes and
whose two spaces have the same dimension is the determinant of the even-to-odd differential in the
bases `c`. -/
theorem signRefinedParityTorsion_of_d_one_zero (hd : C.d 1 0 = 0) (hn : n 1 = n 0) :
    C.signRefinedParityTorsion c = (c 1).det fun l ↦ (C.d 0 1).hom (c 0 (Fin.cast hn l)) := by
  rw [signRefinedParityTorsion_eq_parityTorsion (.inr hd), parityTorsion_of_d_one_zero hd]

/-- The zero two-periodic complex, with the empty bases, has sign-refined torsion `1`. -/
theorem signRefinedParityTorsion_eq_one (h₀ : n 0 = 0) (h₁ : n 1 = 0) :
    C.signRefinedParityTorsion c = 1 := by
  have : Module.Finite F (C.X 1) := .of_basis (c 1)
  have h : finrank F (LinearMap.range (C.d 1 0).hom) = 0 := by
    simpa [finrank_eq_card_basis (c 1), h₁] using LinearMap.finrank_range_le (C.d 1 0).hom
  rw [signRefinedParityTorsion_def, h, mul_zero, pow_zero, one_mul, parityTorsion_eq_one h₀ h₁]

variable (c) in
/-- The basis-change formula for the sign-refined torsion: replacing the bases `c i` of `C` by
`c' i` multiplies the sign-refined torsion by `[c'₀ / c₀] · [c'₁ / c₁]⁻¹`, where `[c'ᵢ / cᵢ]` is the
determinant of `c' i` with respect to `c i`. -/
theorem signRefinedParityTorsion_eq_mul_det (c' : ∀ i, Basis (Fin (n i)) F (C.X i)) :
    C.signRefinedParityTorsion c' =
      C.signRefinedParityTorsion c * ((c 0).det (c' 0) * ((c 1).det (c' 1))⁻¹) := by
  rw [signRefinedParityTorsion_def, signRefinedParityTorsion_def, parityTorsion_eq_mul_det c,
    mul_assoc]

variable (c) in
/-- Reordering the bases `c i` of `C` by permutations `σ i` multiplies the sign-refined torsion by
the product of the signs of `σ 0` and `σ 1`. -/
theorem signRefinedParityTorsion_reindex (σ : ∀ i, Equiv.Perm (Fin (n i))) :
    C.signRefinedParityTorsion (fun i ↦ (c i).reindex (σ i)) =
      C.signRefinedParityTorsion c *
        (((Equiv.Perm.sign (σ 0) : ℤ) : F) * ((Equiv.Perm.sign (σ 1) : ℤ) : F)) := by
  rw [signRefinedParityTorsion_def, signRefinedParityTorsion_def, parityTorsion_reindex c,
    mul_assoc]

variable (c) in
/-- **The sign-refined torsion of an even shift.** Shifting a based two-periodic complex by an even
integer `k`, with the bases `c (i + k)` of its terms `C⟦k⟧ᵢ = Cᵢ₊ₖ`, does not change its
sign-refined torsion. -/
theorem signRefinedParityTorsion_shift_of_even {k : ℤ} (hk : Even k) :
    (C⟦k⟧).signRefinedParityTorsion (fun i ↦ c (i + k)) = C.signRefinedParityTorsion c := by
  have hk' : (k : ZMod 2) = 0 := ZMod.intCast_eq_zero_iff_even.2 hk
  rw [signRefinedParityTorsion_def, signRefinedParityTorsion_def, parityTorsion_shift_of_even c hk,
    finrank_range_shift_d k (i' := 0) (j' := 1) (by rw [hk', add_zero]) (by rw [hk', add_zero]),
    finrank_range_shift_d k (i' := 1) (j' := 0) (by rw [hk', add_zero]) (by rw [hk', add_zero])]

variable (c) in
/-- **The sign-refined torsion of an odd shift.** Shifting a based two-periodic complex by an odd
integer `k` exchanges its even and odd terms, and so the ranks `r₀` and `r₁` of its differentials,
which keeps the sign `(-1) ^ (r₀ r₁)`. As for the torsion
(`HomologicalComplex.parityTorsion_shift_of_odd`), its sign-refined torsion becomes
`(-1) ^ n₀ · τ'(C, c)⁻¹`, where `n₀` is the dimension of `C₀`. Both sides are `0` when `C` is not
acyclic. -/
theorem signRefinedParityTorsion_shift_of_odd {k : ℤ} (hk : Odd k) :
    (C⟦k⟧).signRefinedParityTorsion (fun i ↦ c (i + k)) =
      (-1) ^ n 0 * (C.signRefinedParityTorsion c)⁻¹ := by
  have hk' : (k : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.2 hk
  rw [signRefinedParityTorsion_def, signRefinedParityTorsion_def, parityTorsion_shift_of_odd c hk,
    finrank_range_shift_d k (i' := 1) (j' := 0) (by rw [hk', zero_add])
      (by rw [hk', CharTwo.add_self_eq_zero]),
    finrank_range_shift_d k (i' := 0) (j' := 1) (by rw [hk', CharTwo.add_self_eq_zero])
      (by rw [hk', zero_add]),
    mul_inv, ← inv_pow, inv_neg, inv_one, mul_comm (finrank F (LinearMap.range (C.d 1 0).hom))]
  ring

/-- **Scalar extension of the sign-refined torsion.** Let `φ : F →+* K` be a homomorphism of
fields, and let `D` be a two-periodic complex of vector spaces over `K` with bases `e i` in which
the matrices of the differentials are the images under `φ` of the matrices of the differentials of
`C` in the bases `c i`. Then the sign-refined torsion of `D` is the image under `φ` of that of
`C`. -/
theorem map_signRefinedParityTorsion {K : Type*} [Field K] (φ : F →+* K)
    {D : HomologicalComplex (ModuleCat K) (ComplexShape.up (ZMod 2))}
    {e : ∀ i, Basis (Fin (n i)) K (D.X i)}
    (hd : ∀ i j, LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      (LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map φ) :
    φ (C.signRefinedParityTorsion c) = D.signRefinedParityTorsion e := by
  rw [signRefinedParityTorsion_def, signRefinedParityTorsion_def, map_mul, map_pow, map_neg,
    map_one, map_parityTorsion φ hd, finrank_range_d_eq_of_toMatrix_eq φ (hd 0 1),
    finrank_range_d_eq_of_toMatrix_eq φ (hd 1 0)]

variable (c) in
/-- The sign-refined torsion is invariant under isomorphisms of based two-periodic complexes:
transporting the bases `c i` of `C` along an isomorphism `e : C ≅ D` gives bases of `D` for which
`D` has the same sign-refined torsion as `C`. -/
theorem signRefinedParityTorsion_map
    {D : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))} (e : C ≅ D) :
    D.signRefinedParityTorsion (fun i ↦ (c i).map (Hom.isoApp e i).toLinearEquiv) =
      C.signRefinedParityTorsion c := by
  -- In the transported bases the differentials of `D` have the matrices of those of `C`.
  exact (map_signRefinedParityTorsion (RingHom.id F) fun i j ↦ by
    rw [toMatrix_map_isoApp_d, RingHom.coe_id, Matrix.map_id]).symm

section Biprod

open CategoryTheory.Limits

variable {n₁ n₃ : ZMod 2 → ℕ} {C₁ C₃ : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}

/-- **The sign-refined torsion is multiplicative on direct sums.** The biproduct `C₁ ⊞ C₃` of two
based two-periodic complexes, based in each degree by the basis of `C₁` followed by the basis of
`C₃`, has sign-refined torsion `τ'(C₁ ⊞ C₃) = τ'(C₁) · τ'(C₃)`, with no sign, unlike the torsion
(`HomologicalComplex.parityTorsion_biprod`). -/
theorem signRefinedParityTorsion_biprod (c₁ : ∀ i, Basis (Fin (n₁ i)) F (C₁.X i))
    (c₃ : ∀ i, Basis (Fin (n₃ i)) F (C₃.X i)) :
    (C₁ ⊞ C₃).signRefinedParityTorsion
        (fun i ↦ (biprodXBasis (c₁ i) (c₃ i)).reindex finSumFinEquiv) =
      C₁.signRefinedParityTorsion c₁ * C₃.signRefinedParityTorsion c₃ := by
  have (i : ZMod 2) : Module.Finite F (C₁.X i) := .of_basis (c₁ i)
  have (i : ZMod 2) : Module.Finite F (C₃.X i) := .of_basis (c₃ i)
  rw [signRefinedParityTorsion_def, signRefinedParityTorsion_def, signRefinedParityTorsion_def,
    parityTorsion_biprod, finrank_range_biprod_d, finrank_range_biprod_d]
  -- The exponent of the biproduct is that of the two summands plus twice the exponent of the sign
  -- of `parityTorsion_biprod`.
  set a₁ := finrank F (LinearMap.range (C₁.d 0 1).hom)
  set b₁ := finrank F (LinearMap.range (C₁.d 1 0).hom)
  set a₃ := finrank F (LinearMap.range (C₃.d 0 1).hom)
  set b₃ := finrank F (LinearMap.range (C₃.d 1 0).hom)
  have h : (a₁ + a₃) * (b₁ + b₃) + (a₃ * b₁ + b₃ * a₁) =
      a₁ * b₁ + a₃ * b₃ + 2 * (a₃ * b₁ + b₃ * a₁) := by ring
  rw [← mul_assoc, ← pow_add, h, TauCeti.neg_one_pow_add_two_mul, pow_add]
  ring

end Biprod

end Field

section Componentwise

/-! ### The componentwise sign-refined torsion over a finite product of fields -/

attribute [local instance] Ideal.Quotient.field

variable {A : Type*} [CommRing A] {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  (C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))) {n : ZMod 2 → ℕ}
  (c : ∀ i, Basis (Fin (n i)) A (C.X i)) (f : A →+* Q)

/-- The componentwise sign-refined torsion of a based two-periodic complex `C` over `A` along a
ring homomorphism `f : A →+* Q` into a reduced Artinian ring: the element of `Q` whose component in
each residue field `Q ⧸ m` is the sign-refined torsion of the coordinate base change of `C` along
`A → Q → Q ⧸ m`. A component is `0` exactly when that base change is not acyclic. -/
def componentwiseSignRefinedParityTorsion : Q :=
  (IsArtinianRing.equivPi Q).symm fun m ↦
    (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).signRefinedParityTorsion
      (C.matrixBaseChangeBasis c _)

/-- The component of the componentwise sign-refined torsion in the residue field `Q ⧸ m` is the
sign-refined torsion of the coordinate base change of `C` along `A → Q → Q ⧸ m`. -/
@[simp]
theorem mk_componentwiseSignRefinedParityTorsion (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal (C.componentwiseSignRefinedParityTorsion c f) =
      (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).signRefinedParityTorsion
        (C.matrixBaseChangeBasis c _) :=
  IsArtinianRing.mk_equivPi_symm _ m

variable {C c f}

/-- The componentwise sign-refined torsion is characterized by its components. -/
theorem eq_componentwiseSignRefinedParityTorsion_iff {x : Q} :
    x = C.componentwiseSignRefinedParityTorsion c f ↔ ∀ m : MaximalSpectrum Q,
      Ideal.Quotient.mk m.asIdeal x =
        (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).signRefinedParityTorsion
          (C.matrixBaseChangeBasis c _) :=
  IsArtinianRing.eq_equivPi_symm_iff

/-- The component of the componentwise sign-refined torsion in `Q ⧸ m` vanishes exactly when the
coordinate base change of `C` along `A → Q → Q ⧸ m` is not acyclic. -/
theorem mk_componentwiseSignRefinedParityTorsion_eq_zero_iff (m : MaximalSpectrum Q) :
    Ideal.Quotient.mk m.asIdeal (C.componentwiseSignRefinedParityTorsion c f) = 0 ↔
      ¬(C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).Acyclic := by
  rw [mk_componentwiseSignRefinedParityTorsion, signRefinedParityTorsion_eq_zero_iff]

/-- The componentwise sign-refined torsion is a unit exactly when the coordinate base change of `C`
to every residue field of `Q` is acyclic. -/
theorem isUnit_componentwiseSignRefinedParityTorsion_iff :
    IsUnit (C.componentwiseSignRefinedParityTorsion c f) ↔ ∀ m : MaximalSpectrum Q,
      (C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).Acyclic := by
  rw [componentwiseSignRefinedParityTorsion, IsArtinianRing.isUnit_equivPi_symm_iff]
  exact forall_congr' fun m ↦ signRefinedParityTorsion_eq_zero_iff.not_left

/-- The componentwise sign-refined torsion is `0` exactly when the coordinate base change of `C` to
no residue field of `Q` is acyclic. -/
theorem componentwiseSignRefinedParityTorsion_eq_zero_iff :
    C.componentwiseSignRefinedParityTorsion c f = 0 ↔ ∀ m : MaximalSpectrum Q,
      ¬(C.matrixBaseChange c ((Ideal.Quotient.mk m.asIdeal).comp f)).Acyclic := by
  rw [componentwiseSignRefinedParityTorsion, IsArtinianRing.equivPi_symm_eq_zero_iff]
  exact forall_congr' fun m ↦ signRefinedParityTorsion_eq_zero_iff

/-- The zero two-periodic complex, with the empty bases, has componentwise sign-refined torsion
`1`. -/
theorem componentwiseSignRefinedParityTorsion_eq_one (h₀ : n 0 = 0) (h₁ : n 1 = 0) :
    C.componentwiseSignRefinedParityTorsion c f = 1 :=
  (eq_componentwiseSignRefinedParityTorsion_iff.2 fun _ ↦ by
    rw [map_one, signRefinedParityTorsion_eq_one h₀ h₁]).symm

/-- A based two-periodic complex whose even and odd bases have different sizes has componentwise
sign-refined torsion `0`: no coordinate base change to a field is acyclic. -/
theorem componentwiseSignRefinedParityTorsion_eq_zero_of_ne (h : n 0 ≠ n 1) :
    C.componentwiseSignRefinedParityTorsion c f = 0 :=
  componentwiseSignRefinedParityTorsion_eq_zero_iff.2 fun _ ↦
    signRefinedParityTorsion_eq_zero_iff.1
      (signRefinedParityTorsion_eq_zero_of_ne (c := C.matrixBaseChangeBasis c _) h)

/-- **The componentwise sign-refined torsion is a componentwise sign times the componentwise
torsion.** There is `ε : Q` with `ε * ε = 1`, so that `ε` is `±1` in each residue field of `Q`,
with `τ'(C) = ε · τ(C)`. In each residue field where the base change of `C` is acyclic, this forces
`ε` to be `(-1) ^ (r₀ r₁)` for the ranks `r₀`, `r₁` of the differentials of the base change there;
in the other residue fields both torsions vanish and `ε` is unconstrained there. -/
theorem exists_componentwiseSignRefinedParityTorsion_eq_mul :
    ∃ ε : Q, ε * ε = 1 ∧
      C.componentwiseSignRefinedParityTorsion c f = ε * C.componentwiseParityTorsion c f :=
  IsArtinianRing.exists_mul_self_eq_one_and_eq_mul _ fun m ↦ by
    rw [mk_componentwiseSignRefinedParityTorsion, mk_componentwiseParityTorsion,
      signRefinedParityTorsion_def]

/-- A sign-refined torsion identity up to a global sign gives the torsion identity up to an
element `ε` with `ε * ε = 1`: if `τ'(C) = ±x · τ'(C')` for based two-periodic complexes `C` and
`C'`, then `τ(C) = ε · x · τ(C')`, since each sign-refined torsion is such an element times the
torsion. -/
theorem exists_componentwiseParityTorsion_eq_mul_of_signRefined
    {C' : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))} {n' : ZMod 2 → ℕ}
    {c' : ∀ i, Basis (Fin (n' i)) A (C'.X i)} {x : Q}
    (h : ∃ s : ℤˣ, C.componentwiseSignRefinedParityTorsion c f =
      ((s : ℤ) : Q) * x * C'.componentwiseSignRefinedParityTorsion c' f) :
    ∃ ε : Q, ε * ε = 1 ∧
      C.componentwiseParityTorsion c f = ε * x * C'.componentwiseParityTorsion c' f := by
  obtain ⟨s, h⟩ := h
  obtain ⟨ε, hε, hC⟩ := exists_componentwiseSignRefinedParityTorsion_eq_mul (C := C) (c := c)
    (f := f)
  obtain ⟨ε', hε', hC'⟩ := exists_componentwiseSignRefinedParityTorsion_eq_mul (C := C')
    (c := c') (f := f)
  rw [hC, hC'] at h
  refine ⟨ε * s * ε', ?_, ?_⟩
  · linear_combination ((s : ℤ) : Q) * ((s : ℤ) : Q) * ε' * ε' * hε +
      ε' * ε' * Int.cast_units_mul_self (R := Q) s + hε'
  · linear_combination ε * h - C.componentwiseParityTorsion c f * hε

/-- In a field `F`, the componentwise sign-refined torsion along `f : A →+* F` is the sign-refined
torsion of the coordinate base change of `C` along `f`. -/
theorem componentwiseSignRefinedParityTorsion_eq_signRefinedParityTorsion_matrixBaseChange
    {F : Type*} [Field F] (f : A →+* F) :
    C.componentwiseSignRefinedParityTorsion c f =
      (C.matrixBaseChange c f).signRefinedParityTorsion (C.matrixBaseChangeBasis c f) :=
  (eq_componentwiseSignRefinedParityTorsion_iff.2 fun m ↦
    map_signRefinedParityTorsion (Ideal.Quotient.mk m.asIdeal) fun i j ↦ by
      rw [toMatrix_matrixBaseChange_d, toMatrix_matrixBaseChange_d, Matrix.map_map,
        RingHom.coe_comp]).symm

/-- Over a field `F`, the componentwise sign-refined torsion along the identity is the
sign-refined torsion of the based complex. -/
@[simp]
theorem componentwiseSignRefinedParityTorsion_id {F : Type*} [Field F]
    {C : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}
    {c : ∀ i, Basis (Fin (n i)) F (C.X i)} :
    C.componentwiseSignRefinedParityTorsion c (RingHom.id F) = C.signRefinedParityTorsion c :=
  (eq_componentwiseSignRefinedParityTorsion_iff.2 fun m ↦
    map_signRefinedParityTorsion (Ideal.Quotient.mk m.asIdeal) fun i j ↦ by
      rw [toMatrix_matrixBaseChange_d, RingHom.comp_id]).symm

/-- **Naturality of the componentwise sign-refined torsion.** A ring homomorphism `g : Q →+* Q'`
between reduced Artinian rings sends the componentwise sign-refined torsion along `f` to the
componentwise sign-refined torsion along `g ∘ f`. -/
theorem map_componentwiseSignRefinedParityTorsion {Q' : Type*} [CommRing Q'] [IsArtinianRing Q']
    [IsReduced Q'] (g : Q →+* Q') :
    g (C.componentwiseSignRefinedParityTorsion c f) =
      C.componentwiseSignRefinedParityTorsion c (g.comp f) :=
  eq_componentwiseSignRefinedParityTorsion_iff.2 fun m' ↦ by
    obtain ⟨p, ψ, hψ⟩ := IsArtinianRing.exists_quotient_ringHom_mk_comp g m'
    rw [hψ, mk_componentwiseSignRefinedParityTorsion,
      show (Ideal.Quotient.mk m'.asIdeal).comp (g.comp f) =
        ψ.comp ((Ideal.Quotient.mk p.asIdeal).comp f) from RingHom.ext fun x ↦ hψ (f x)]
    exact map_signRefinedParityTorsion ψ fun i j ↦ by
      rw [toMatrix_matrixBaseChange_d, toMatrix_matrixBaseChange_d, Matrix.map_map,
        RingHom.coe_comp]

/-- The componentwise sign-refined torsion is invariant under a change of coefficient ring of the
complex which preserves the matrices of the differentials: if the differentials of a based
two-periodic complex `(C', c')` over `A'` have the images under `h : A →+* A'` of the matrices of
the differentials of `C`, then the componentwise sign-refined torsion of `C'` along `f'` is the
componentwise sign-refined torsion of `C` along `f' ∘ h`. -/
theorem componentwiseSignRefinedParityTorsion_eq_of_toMatrix_eq {A' : Type*} [CommRing A']
    {C' : HomologicalComplex (ModuleCat A') (ComplexShape.up (ZMod 2))}
    {c' : ∀ i, Basis (Fin (n i)) A' (C'.X i)} (h : A →+* A')
    (hd : ∀ i j, LinearMap.toMatrix (c' i) (c' j) (C'.d i j).hom =
      (LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map h)
    (f' : A' →+* Q) :
    C'.componentwiseSignRefinedParityTorsion c' f' =
      C.componentwiseSignRefinedParityTorsion c (f'.comp h) :=
  eq_componentwiseSignRefinedParityTorsion_iff.2 fun m ↦ by
    rw [mk_componentwiseSignRefinedParityTorsion]
    -- Both coordinate base changes have the same differential matrices, so their sign-refined
    -- torsions agree by scalar extension along the identity.
    exact (map_signRefinedParityTorsion (RingHom.id _) fun i j ↦ by
      simp [hd, Matrix.map_map, Function.comp_assoc]).symm

variable (c) in
/-- The basis-change formula for the componentwise sign-refined torsion: replacing the bases
`c i` of `C` by `c' i` multiplies it by `f [c'₀ / c₀] · f [c₁ / c'₁]`, where `[c'ᵢ / cᵢ]` is the
determinant of `c' i` with respect to `c i`. -/
theorem componentwiseSignRefinedParityTorsion_eq_mul_det (c' : ∀ i, Basis (Fin (n i)) A (C.X i)) :
    C.componentwiseSignRefinedParityTorsion c' f = C.componentwiseSignRefinedParityTorsion c f *
      (f ((c 0).det (c' 0)) * f ((c' 1).det (c 1))) :=
  (eq_componentwiseSignRefinedParityTorsion_iff.2 fun m ↦ by
    rw [map_mul, map_mul, mk_componentwiseSignRefinedParityTorsion, signRefinedParityTorsion_def,
      signRefinedParityTorsion_def, parityTorsion_matrixBaseChange_eq_mul_det _ c c',
      finrank_range_matrixBaseChange_d_eq _ c c', finrank_range_matrixBaseChange_d_eq _ c c',
      RingHom.comp_apply, RingHom.comp_apply, mul_assoc]).symm

/-- Reordering the bases `c i` of a two-periodic complex by permutations `σ i` multiplies the
componentwise sign-refined torsion by the product of the signs of `σ 0` and `σ 1`. -/
theorem componentwiseSignRefinedParityTorsion_reindex (σ : ∀ i, Equiv.Perm (Fin (n i))) :
    C.componentwiseSignRefinedParityTorsion (fun i ↦ (c i).reindex (σ i)) f =
      C.componentwiseSignRefinedParityTorsion c f *
        (((Equiv.Perm.sign (σ 0) * Equiv.Perm.sign (σ 1) : ℤˣ) : ℤ) : Q) := by
  rw [componentwiseSignRefinedParityTorsion_eq_mul_det (c := c), Basis.det_reindex_self,
    Basis.reindex_det_self, map_intCast, map_intCast, Units.val_mul, Int.cast_mul]

/-- Enumerating bases `b i` of a two-periodic complex by bijections `σ i` instead of `σ' i`
multiplies the componentwise sign-refined torsion by the product of the signs of the permutations
`(σ' i).symm.trans (σ i)` of `Fin (n i)`, for `i = 0, 1`. -/
theorem componentwiseSignRefinedParityTorsion_reindex_eq_reindex_mul_sign {κ : ZMod 2 → Type*}
    (b : ∀ i, Basis (κ i) A (C.X i)) (σ σ' : ∀ i, κ i ≃ Fin (n i)) :
    C.componentwiseSignRefinedParityTorsion (fun i ↦ (b i).reindex (σ i)) f =
      C.componentwiseSignRefinedParityTorsion (fun i ↦ (b i).reindex (σ' i)) f *
        (((Equiv.Perm.sign ((σ' 0).symm.trans (σ 0)) *
          Equiv.Perm.sign ((σ' 1).symm.trans (σ 1)) : ℤˣ) : ℤ) : Q) := by
  have h := componentwiseSignRefinedParityTorsion_reindex (c := fun i ↦ (b i).reindex (σ' i))
    (f := f) fun i ↦ (σ' i).symm.trans (σ i)
  simp only [Basis.reindex_reindex, ← Equiv.trans_assoc, Equiv.self_trans_symm,
    Equiv.refl_trans] at h
  exact h

/-- **Invariance of the componentwise sign-refined torsion under isomorphisms of based
complexes.** Transporting the bases `c i` of a two-periodic complex `C` along an isomorphism
`e : C ≅ D` gives bases of `D` in which `D` has the componentwise sign-refined torsion of `C`. -/
theorem componentwiseSignRefinedParityTorsion_map
    {D : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))} (e : C ≅ D) :
    D.componentwiseSignRefinedParityTorsion (fun i ↦ (c i).map (Hom.isoApp e i).toLinearEquiv) f =
      C.componentwiseSignRefinedParityTorsion c f := by
  rw [componentwiseSignRefinedParityTorsion_eq_of_toMatrix_eq (c := c) (RingHom.id A)
    (fun i j ↦ by rw [toMatrix_map_isoApp_d, RingHom.coe_id, Matrix.map_id]) f, RingHom.comp_id]

/-- The coordinate base change of the shift `C⟦k⟧` along `φ : A →+* K` has the sign-refined torsion
of the shift of the coordinate base change of `C`: both have the matrices of `C`, multiplied by
`(-1) ^ k`, with `φ` applied to every entry. -/
private theorem signRefinedParityTorsion_matrixBaseChange_shift {K : Type*} [Field K]
    (φ : A →+* K) (k : ℤ) :
    ((C⟦k⟧).matrixBaseChange (fun i ↦ c (i + k)) φ).signRefinedParityTorsion
        ((C⟦k⟧).matrixBaseChangeBasis (fun i ↦ c (i + k)) φ) =
      ((C.matrixBaseChange c φ)⟦k⟧).signRefinedParityTorsion
        (fun i ↦ C.matrixBaseChangeBasis c φ (i + k)) :=
  (map_signRefinedParityTorsion (RingHom.id K) fun i j ↦ by
    rw [toMatrix_matrixBaseChange_shift_d, RingHom.coe_id, Matrix.map_id]).symm

/-- **The componentwise sign-refined torsion of an even shift.** Shifting a based two-periodic
complex by an even integer `k`, with the bases `c (i + k)` of `C⟦k⟧ᵢ = Cᵢ₊ₖ`, does not change its
componentwise sign-refined torsion. -/
theorem componentwiseSignRefinedParityTorsion_shift_of_even {k : ℤ} (hk : Even k) (f : A →+* Q) :
    (C⟦k⟧).componentwiseSignRefinedParityTorsion (fun i ↦ c (i + k)) f =
      C.componentwiseSignRefinedParityTorsion c f :=
  (eq_componentwiseSignRefinedParityTorsion_iff.2 fun m ↦ by
    rw [mk_componentwiseSignRefinedParityTorsion, signRefinedParityTorsion_matrixBaseChange_shift,
      signRefinedParityTorsion_shift_of_even _ hk]).symm

/-- **The componentwise sign-refined torsion of an odd shift.** Shifting a based two-periodic
complex by an odd integer `k` exchanges its even and odd terms. Its componentwise sign-refined
torsion is `(-1) ^ n₀` times the componentwise inverse of the componentwise sign-refined torsion of
`C`, where `n₀` is the rank of the even term of `C`: each component on which `C` is acyclic is
inverted up to that sign, and the others stay `0`. -/
theorem componentwiseSignRefinedParityTorsion_shift_of_odd {k : ℤ} (hk : Odd k) (f : A →+* Q) :
    (C⟦k⟧).componentwiseSignRefinedParityTorsion (fun i ↦ c (i + k)) f =
      (-1) ^ n 0 * IsArtinianRing.componentwiseInv (C.componentwiseSignRefinedParityTorsion c f) :=
  (eq_componentwiseSignRefinedParityTorsion_iff.2 fun m ↦ by
    simp only [map_mul, map_pow, map_neg, map_one, IsArtinianRing.mk_componentwiseInv,
      mk_componentwiseSignRefinedParityTorsion]
    rw [signRefinedParityTorsion_matrixBaseChange_shift, signRefinedParityTorsion_shift_of_odd _ hk]
    ).symm

end Componentwise

end HomologicalComplex

namespace TauCeti.TorsionClass

/-! ### Sign-refined torsion classes modulo signs and deck monomials -/

open HomologicalComplex

variable {G A Q : Type*} [Group G] [CommRing A] [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  {m : G →* Aˣ} {m' : G →* Qˣ} {f : A →+* Q}
  {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))} {n : ZMod 2 → ℕ}

/-- **Sign-refined torsion classes do not depend on bases chosen up to signed deck monomials.** If
the determinant of each `c' i` with respect to `c i` is a signed deck monomial of `A`, then the
componentwise sign-refined torsions of a based two-periodic complex in the bases `c` and `c'` have
the same class modulo the signed deck monomials of `Q`, for a ring homomorphism `f : A →+* Q`
sending deck monomials to deck monomials. -/
theorem mk_componentwiseSignRefinedParityTorsion_eq_of_mk_det_eq_one
    {c c' : ∀ i, Basis (Fin (n i)) A (C.X i)} (hf : ∀ g, Units.map f (m g) = m' g)
    (h : ∀ i, mk m ((c i).det (c' i)) = 1) :
    mk m' (C.componentwiseSignRefinedParityTorsion c' f) =
      mk m' (C.componentwiseSignRefinedParityTorsion c f) := by
  -- The inverse change of bases has trivial class as well.
  have h₁ : mk m ((c' 1).det (c 1)) = 1 := by
    rw [← (c 1).det_inv (c' 1), mk_coe_eq_one_iff]
    exact inv_mem ((mk_coe_eq_one_iff m _).1 (h 1))
  rw [componentwiseSignRefinedParityTorsion_eq_mul_det (c := c) c', map_mul, map_mul,
    ← map_mk f hf, ← map_mk f hf, h 0, h₁, map_one, mul_one, mul_one]

/-- **Reordering bases.** Reordering the bases of a based two-periodic complex by permutations
`π i` does not change the class of its componentwise sign-refined torsion modulo signed deck
monomials: the sign-refined torsion only changes by the signs of the permutations. -/
theorem mk_componentwiseSignRefinedParityTorsion_reindex (c : ∀ i, Basis (Fin (n i)) A (C.X i))
    (π : ∀ i, Equiv.Perm (Fin (n i))) (f : A →+* Q) :
    mk m' (C.componentwiseSignRefinedParityTorsion (fun i ↦ (c i).reindex (π i)) f) =
      mk m' (C.componentwiseSignRefinedParityTorsion c f) := by
  rw [componentwiseSignRefinedParityTorsion_reindex, map_mul, mk_intCast_units, mul_one]

/-- **Sign-refined torsion classes of an odd shift.** Modulo signed deck monomials, the
componentwise sign-refined torsion of the shift of a based two-periodic complex by an odd integer is
the componentwise inverse of the componentwise sign-refined torsion of the complex: the sign
`(-1) ^ n₀` of `HomologicalComplex.componentwiseSignRefinedParityTorsion_shift_of_odd` disappears
in the class. -/
theorem mk_componentwiseSignRefinedParityTorsion_shift_of_odd
    {c : ∀ i, Basis (Fin (n i)) A (C.X i)} {k : ℤ} (hk : Odd k) (f : A →+* Q) :
    mk m' ((C⟦k⟧).componentwiseSignRefinedParityTorsion (fun i ↦ c (i + k)) f) =
      componentwiseInv m' (mk m' (C.componentwiseSignRefinedParityTorsion c f)) := by
  simp [componentwiseSignRefinedParityTorsion_shift_of_odd hk]

end TauCeti.TorsionClass
