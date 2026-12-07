/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.GradedMatrix
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.SignRefined

/-!
# Sign-refined torsion classes of two-periodic complexes

The sign-refined torsion `τ'(C) = (-1) ^ (r₀ r₁) · τ(C)` of a based two-periodic complex
(`HomologicalComplex.signRefinedParityTorsion`), with `r₀` and `r₁` the ranks of the two
differentials, and its componentwise form over a reduced Artinian ring
(`HomologicalComplex.componentwiseSignRefinedParityTorsion`) depend on the bases only through
their determinants, as the torsion does, since the ranks do not depend on the bases. This file
reads them modulo signs and the deck monomials `m' : G →* Qˣ`, as a `TauCeti.TorsionClass m'`, and
proves for them the invariance statements known for the torsion. The class only absorbs a sign
common to all field components of `Q`, while the factor `(-1) ^ (r₀ r₁)` may differ from one
component to the next, so these are not consequences of the statements for the torsion.

* **Shifts.** Shifting by an even integer does not change the componentwise sign-refined torsion
  (`HomologicalComplex.componentwiseSignRefinedParityTorsion_shift_of_even`). Shifting by an odd
  integer exchanges the even and odd terms, hence the two ranks, and the product `r₀ r₁` does not
  change: as for the torsion, the result is `(-1) ^ n₀` times the componentwise inverse
  (`HomologicalComplex.signRefinedParityTorsion_shift_of_odd`,
  `HomologicalComplex.componentwiseSignRefinedParityTorsion_shift_of_odd`), and modulo signed deck
  monomials the componentwise inverse of the class
  (`TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_shift_of_odd`).
* **Bases.** Bases changed by determinants that are signed deck monomials, for instance reordered,
  give the same class
  (`TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_eq_of_mk_det_eq_one`,
  `TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_reindex`).

For a graded matrix `D` over `A`, with parities `e`, the **sign-refined torsion class**
`TauCeti.gradedMatrixSignRefinedTorsionClass e D f m'` is the class of the componentwise
sign-refined torsion of `TauCeti.gradedMatrixComplex e D` along `f : A →+* Q`. As for the torsion
class `TauCeti.gradedMatrixTorsionClass`, it does not depend on the order of the generators
(`TauCeti.gradedMatrixSignRefinedTorsionClass_eq_mk`,
`TauCeti.gradedMatrixSignRefinedTorsionClass_submatrix`) and does not change when the generators
are rescaled by units of trivial class
(`TauCeti.gradedMatrixSignRefinedTorsionClass_eq_of_apply_eq_mul_mul`), in particular when their
orientations are reversed (`TauCeti.gradedMatrixSignRefinedTorsionClass_orientationChange`) or `D`
is negated (`TauCeti.gradedMatrixSignRefinedTorsionClass_neg`). Exchanging the parities takes the
componentwise inverse of the class (`TauCeti.gradedMatrixSignRefinedTorsionClass_add_one`), and the
complex without generators has class `1`
(`TauCeti.gradedMatrixSignRefinedTorsionClass_of_isEmpty`).

## Main definitions

* `TauCeti.gradedMatrixSignRefinedTorsionClass e D f m'`: the componentwise sign-refined torsion of
  `gradedMatrixComplex e D` along `f`, modulo signed deck monomials.

## Main results

* `HomologicalComplex.signRefinedParityTorsion_shift_of_odd`,
  `HomologicalComplex.componentwiseSignRefinedParityTorsion_shift_of_even`,
  `HomologicalComplex.componentwiseSignRefinedParityTorsion_shift_of_odd`: the sign-refined torsion
  of a shift.
* `TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_eq_of_mk_det_eq_one`,
  `TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_reindex`,
  `TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_shift_of_odd`: classes under base
  changes and odd shifts.
* `TauCeti.gradedMatrixSignRefinedTorsionClass_eq_mk`,
  `TauCeti.gradedMatrixSignRefinedTorsionClass_submatrix`: independence of the order and the
  labels of the generators.
* `TauCeti.gradedMatrixSignRefinedTorsionClass_eq_of_apply_eq_mul_mul`,
  `TauCeti.gradedMatrixSignRefinedTorsionClass_orientationChange`,
  `TauCeti.gradedMatrixSignRefinedTorsionClass_neg`: independence of rescalings, orientations and
  the sign of `D`.
* `TauCeti.gradedMatrixSignRefinedTorsionClass_add_one`: exchanging the parities takes the
  componentwise inverse.
* `TauCeti.gradedMatrixSignRefinedTorsionClass_of_isEmpty`: the empty complex has class `1`.

## References

* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §I.18 (sign-refined
  torsions).
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, Section 2 (torsion modulo signed deck monomials).
-/

public section

noncomputable section

open CategoryTheory Module Matrix HomologicalComplex

namespace HomologicalComplex

/-! ### The sign-refined torsion of a shift -/

section Field

variable {F : Type*} [Field F] {C : HomologicalComplex (ModuleCat F) (ComplexShape.up (ZMod 2))}
  {n : ZMod 2 → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i))

/-- **The sign-refined torsion of an even shift.** Shifting a based two-periodic complex by an even
integer `k`, with the bases `c (i + k)` of its terms `C⟦k⟧ᵢ = Cᵢ₊ₖ`, does not change its
sign-refined torsion. -/
theorem signRefinedParityTorsion_shift_of_even {k : ℤ} (hk : Even k) :
    (C⟦k⟧).signRefinedParityTorsion (fun i ↦ c (i + k)) = C.signRefinedParityTorsion c := by
  have hk' : (k : ZMod 2) = 0 := ZMod.intCast_eq_zero_iff_even.2 hk
  rw [signRefinedParityTorsion_def, signRefinedParityTorsion_def, parityTorsion_shift_of_even c hk,
    finrank_range_shift_d k (i' := 0) (j' := 1) (by rw [hk', add_zero]) (by rw [hk', add_zero]),
    finrank_range_shift_d k (i' := 1) (j' := 0) (by rw [hk', add_zero]) (by rw [hk', add_zero])]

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

end Field

section Componentwise

attribute [local instance] Ideal.Quotient.field

variable {A : Type*} [CommRing A] {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))} {n : ZMod 2 → ℕ}
  {c : ∀ i, Basis (Fin (n i)) A (C.X i)}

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
    rw [toMatrix_matrixBaseChange_d, toMatrix_shift_d, toMatrix_shift_d,
      toMatrix_matrixBaseChange_d, RingHom.coe_id, Matrix.map_id,
      Matrix.map_smul _ _ fun a ↦ map_zsmul φ _ a]).symm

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

/-! ### Sign-refined torsion classes modulo signs and deck monomials -/

namespace TauCeti.TorsionClass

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

/-! ### The sign-refined torsion class of a graded matrix -/

namespace TauCeti

universe u v

variable {A : Type u} [CommRing A] {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  {G : Type*} [Group G] {ι : Type v} [Fintype ι]

variable (e : ι → ZMod 2) (D : Matrix ι ι A) (hD : ∀ i k, D i k ≠ 0 → e k = e i + 1)
  (hDD : D * D = 0) (f : A →+* Q) (m' : G →* Qˣ)

/-- **The sign-refined torsion class of a graded matrix.** The componentwise sign-refined torsion
of the two-periodic complex `gradedMatrixComplex e D` along `f : A →+* Q`, in the bases of
generators of each parity, modulo signed deck monomials `m'`. It does not depend on the order of
the generators (`TauCeti.gradedMatrixSignRefinedTorsionClass_eq_mk`). -/
def gradedMatrixSignRefinedTorsionClass : TorsionClass m' :=
  TorsionClass.mk m' ((gradedMatrixComplex e D hD hDD).componentwiseSignRefinedParityTorsion
    (fun a ↦ (gradedMatrixComplexBasis e D hD hDD a).reindex (Fintype.equivFin _)) f)

variable {e D hD hDD f m'}

/-- **The sign-refined torsion class in any order of the generators.** The sign-refined torsion
class of `D` is the class of the componentwise sign-refined torsion of `gradedMatrixComplex e D`
in the bases of generators of each parity, ordered by any bijections `σ a` with `Fin (n a)`. -/
theorem gradedMatrixSignRefinedTorsionClass_eq_mk {n : ZMod 2 → ℕ}
    (σ : ∀ a, {i // e i = a} ≃ Fin (n a)) :
    gradedMatrixSignRefinedTorsionClass e D hD hDD f m' =
      TorsionClass.mk m' ((gradedMatrixComplex e D hD hDD).componentwiseSignRefinedParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis e D hD hDD a).reindex (σ a)) f) := by
  obtain rfl : n = fun a ↦ Fintype.card {i // e i = a} :=
    funext fun a ↦ by simpa using (Fintype.card_congr (σ a)).symm
  have hσ : (fun a ↦ (gradedMatrixComplexBasis e D hD hDD a).reindex (σ a)) = fun a ↦
      ((gradedMatrixComplexBasis e D hD hDD a).reindex (Fintype.equivFin _)).reindex
        ((Fintype.equivFin _).symm.trans (σ a)) :=
    funext fun a ↦ Basis.eq_of_apply_eq fun r ↦ by simp [Basis.reindex_apply]
  rw [hσ, TorsionClass.mk_componentwiseSignRefinedParityTorsion_reindex,
    gradedMatrixSignRefinedTorsionClass]

/-- **Rescaling the generators.** If `D' i k = u i * D i k * (u k)⁻¹` for units `u i` whose images
under `f` have trivial classes modulo signed deck monomials, and the parities `e'` and `e` agree,
then `D'` and `D` have the same sign-refined torsion class. -/
theorem gradedMatrixSignRefinedTorsionClass_eq_of_apply_eq_mul_mul {e' : ι → ZMod 2}
    {D' : Matrix ι ι A} {hD' : ∀ i k, D' i k ≠ 0 → e' k = e' i + 1} {hDD' : D' * D' = 0}
    (he : ∀ i, e' i = e i) (u : ι → Aˣ) (hu : ∀ i k, D' i k = u i * D i k * ↑(u k)⁻¹)
    (hm : ∀ i, TorsionClass.mk m' (f (u i)) = 1) :
    gradedMatrixSignRefinedTorsionClass e' D' hD' hDD' f m' =
      gradedMatrixSignRefinedTorsionClass e D hD hDD f m' := by
  -- The generator bases of `D`, in a fixed order, and the same bases rescaled by `u`.
  let τ (a : ZMod 2) := Fintype.equivFin {i // e i = a}
  let c (a : ZMod 2) := (gradedMatrixComplexBasis e D hD hDD a).reindex (τ a)
  let w (a : ZMod 2) (r : Fin (Fintype.card {i // e i = a})) : Aˣ := u ((τ a).symm r)
  let σ (a : ZMod 2) : {i // e' i = a} ≃ Fin (Fintype.card {i // e i = a}) :=
    (Equiv.subtypeEquivRight fun i ↦ by rw [he i]).trans (τ a)
  -- In the rescaled bases, the differential of `D` has the matrix of the differential of `D'`.
  have hd (a b : ZMod 2) :
      LinearMap.toMatrix ((gradedMatrixComplexBasis e' D' hD' hDD' a).reindex (σ a))
        ((gradedMatrixComplexBasis e' D' hD' hDD' b).reindex (σ b))
        ((gradedMatrixComplex e' D' hD' hDD').d a b).hom =
      (LinearMap.toMatrix ((c a).unitsSMul (w a)) ((c b).unitsSMul (w b))
        ((gradedMatrixComplex e D hD hDD).d a b).hom).map (RingHom.id A) := by
    ext r s
    rw [map_apply, RingHom.id_apply,
      toMatrix_gradedMatrixComplex_d_reindex_apply (κ := fun a ↦ Fin _) σ,
      LinearMap.toMatrix_apply]
    simp only [Basis.unitsSMul_apply, Basis.repr_unitsSMul, Units.smul_def, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    rw [← LinearMap.toMatrix_apply,
      toMatrix_gradedMatrixComplex_d_reindex_apply (κ := fun a ↦ Fin _) τ, hu]
    simp only [σ, Equiv.symm_trans_apply, Equiv.subtypeEquivRight_symm_apply_coe, w]
    ring
  -- The two rescalings have determinants with trivial classes.
  have hprod (a : ZMod 2) : TorsionClass.mk m' (f ↑(∏ r, w a r)) = 1 := by
    simp [w, map_prod, hm]
  rw [gradedMatrixSignRefinedTorsionClass_eq_mk σ,
    componentwiseSignRefinedParityTorsion_eq_of_toMatrix_eq (RingHom.id A) hd, RingHom.comp_id,
    componentwiseSignRefinedParityTorsion_eq_mul_det (c := c),
    gradedMatrixSignRefinedTorsionClass]
  -- The base changes have determinants `∏ r, w 0 r` and `(∏ r, w 1 r)⁻¹`, of trivial classes.
  have h₀ : (c 0).det ((c 0).unitsSMul (w 0)) = ↑(∏ r, w 0 r) := by
    rw [Basis.det_unitsSMul_self, Units.coe_prod]
  have h₁ : ((c 1).unitsSMul (w 1)).det (c 1) = ↑(∏ r, w 1 r)⁻¹ := by
    rw [Basis.det_unitsSMul, smul_apply, Basis.det_self, smul_eq_mul, mul_one]
  -- `f` sends the inverse of the unit `∏ r, w 1 r` to the inverse of its image.
  have hinv : TorsionClass.mk m' (f ↑(∏ r, w 1 r)⁻¹) = 1 := by
    have h := (TorsionClass.mk_inv_eq_one_iff m' (Units.map (f : A →* Q) (∏ r, w 1 r))).2
      (by rw [Units.coe_map, MonoidHom.coe_ofClass]; exact hprod 1)
    rwa [Units.coe_map_inv, MonoidHom.coe_ofClass] at h
  rw [map_mul, map_mul, h₀, h₁, hprod, hinv, mul_one, mul_one]

/-- **Negating the differential.** `-D` has the sign-refined torsion class of `D`: rescaling the
odd generators by `-1` negates `D`, since `D` changes the parity of the generators. -/
theorem gradedMatrixSignRefinedTorsionClass_neg {hD' : ∀ i k, (-D) i k ≠ 0 → e k = e i + 1}
    {hDD' : -D * -D = 0} :
    gradedMatrixSignRefinedTorsionClass e (-D) hD' hDD' f m' =
      gradedMatrixSignRefinedTorsionClass e D hD hDD f m' := by
  refine gradedMatrixSignRefinedTorsionClass_eq_of_apply_eq_mul_mul (fun _ ↦ rfl)
    (fun i ↦ if e i = 0 then 1 else -1) (fun i k ↦ ?_) fun i ↦ by
      split_ifs <;> simp
  by_cases h : D i k = 0
  · simp [h]
  · have hk := hD i k h
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h2 (e i) with hi | hi <;> simp [hi, hk, h11]

/-- **Reversing orientations.** Multiplying each entry `D i k` by the sign `ε i * ε k`, which
reverses the orientations of the generators `i` with `ε i = -1`, does not change the sign-refined
torsion class: it is the rescaling of each generator `i` by `ε i`. -/
theorem gradedMatrixSignRefinedTorsionClass_orientationChange (ε : ι → ℤˣ)
    {hD' : ∀ i k, D.orientationChange ε i k ≠ 0 → e k = e i + 1}
    {hDD' : D.orientationChange ε * D.orientationChange ε = 0} :
    gradedMatrixSignRefinedTorsionClass e (D.orientationChange ε) hD' hDD' f m' =
      gradedMatrixSignRefinedTorsionClass e D hD hDD f m' :=
  gradedMatrixSignRefinedTorsionClass_eq_of_apply_eq_mul_mul (fun _ ↦ rfl)
    (fun i ↦ Units.map (Int.castRingHom A).toMonoidHom (ε i))
    (fun i k ↦ by simp [Int.units_inv_eq_self, zsmul_eq_mul]; ring) fun i ↦ by simp

/-- **Exchanging the parities.** Adding `1` to the parity of every generator takes the
componentwise inverse of the sign-refined torsion class: the complex is the shift of
`gradedMatrixComplex e D` by one, up to the sign of the differential, and the shift exchanges the
two ranks without changing their product. -/
theorem gradedMatrixSignRefinedTorsionClass_add_one
    {hD' : ∀ i k, D i k ≠ 0 → e k + 1 = e i + 1 + 1} :
    gradedMatrixSignRefinedTorsionClass (fun i ↦ e i + 1) D hD' hDD f m' =
      TorsionClass.componentwiseInv m' (gradedMatrixSignRefinedTorsionClass e D hD hDD f m') := by
  let C := gradedMatrixComplex e D hD hDD
  let τ (a : ZMod 2) := Fintype.equivFin {i // e i = a}
  let c (a : ZMod 2) := (gradedMatrixComplexBasis e D hD hDD a).reindex (τ a)
  have he (a : ZMod 2) (i : ι) : e i + 1 = a ↔ e i = a + ((1 : ℤ) : ZMod 2) := by
    rw [Int.cast_one]
    generalize e i = x
    revert a x
    decide
  let σ (a : ZMod 2) := (Equiv.subtypeEquivRight (he a)).trans (τ (a + ((1 : ℤ) : ZMod 2)))
  -- `-D` changes the exchanged parities and squares to zero.
  have hDn (i k : ι) (h : (-D) i k ≠ 0) : e k + 1 = e i + 1 + 1 :=
    hD' i k fun h' ↦ h (by rw [Matrix.neg_apply, h', neg_zero])
  have hDDn : -D * -D = 0 := by rw [neg_mul_neg, hDD]
  -- In matching bases, the shift `C⟦1⟧` has the differential `-D`.
  have hd (a b : ZMod 2) :
      LinearMap.toMatrix
        ((gradedMatrixComplexBasis (fun i ↦ e i + 1) (-D) hDn hDDn a).reindex (σ a))
        ((gradedMatrixComplexBasis (fun i ↦ e i + 1) (-D) hDn hDDn b).reindex (σ b))
        ((gradedMatrixComplex (fun i ↦ e i + 1) (-D) hDn hDDn).d a b).hom =
      (LinearMap.toMatrix (c (a + ((1 : ℤ) : ZMod 2))) (c (b + ((1 : ℤ) : ZMod 2)))
        ((C⟦(1 : ℤ)⟧).d a b).hom).map (RingHom.id A) := by
    ext r s
    rw [toMatrix_shift_d, map_apply, RingHom.id_apply, Int.negOnePow_one, Matrix.smul_apply,
      toMatrix_gradedMatrixComplex_d_reindex_apply (κ := fun a ↦ Fin _) σ,
      toMatrix_gradedMatrixComplex_d_reindex_apply (κ := fun a ↦ Fin _) τ]
    simp [σ]
  rw [← gradedMatrixSignRefinedTorsionClass_neg (hD := hD') (hDD := hDD) (hD' := hDn)
      (hDD' := hDDn),
    gradedMatrixSignRefinedTorsionClass_eq_mk σ,
    componentwiseSignRefinedParityTorsion_eq_of_toMatrix_eq (RingHom.id A) hd, RingHom.comp_id]
  exact TorsionClass.mk_componentwiseSignRefinedParityTorsion_shift_of_odd (c := c) odd_one f

/-- **Relabelling the generators.** Relabelling the generators along an equivalence `σ : κ ≃ ι`
does not change the sign-refined torsion class. -/
theorem gradedMatrixSignRefinedTorsionClass_submatrix {κ : Type*} [Fintype κ] (σ : κ ≃ ι)
    {hD' : ∀ i k, D.submatrix σ σ i k ≠ 0 → (e ∘ σ) k = (e ∘ σ) i + 1}
    {hDD' : D.submatrix σ σ * D.submatrix σ σ = 0} :
    gradedMatrixSignRefinedTorsionClass (e ∘ σ) (D.submatrix σ σ) hD' hDD' f m' =
      gradedMatrixSignRefinedTorsionClass e D hD hDD f m' := by
  let τ (a : ZMod 2) := Fintype.equivFin {i // e i = a}
  let ρ (a : ZMod 2) : {k // (e ∘ σ) k = a} ≃ Fin (Fintype.card {i // e i = a}) :=
    (σ.subtypeEquiv fun _ ↦ Iff.rfl).trans (τ a)
  -- Ordered along `σ`, the generators of the relabelled complex give the same matrices.
  have hd (a b : ZMod 2) :
      LinearMap.toMatrix ((gradedMatrixComplexBasis (e ∘ σ) _ hD' hDD' a).reindex (ρ a))
        ((gradedMatrixComplexBasis (e ∘ σ) _ hD' hDD' b).reindex (ρ b))
        ((gradedMatrixComplex (e ∘ σ) _ hD' hDD').d a b).hom =
      (LinearMap.toMatrix ((gradedMatrixComplexBasis e D hD hDD a).reindex (τ a))
        ((gradedMatrixComplexBasis e D hD hDD b).reindex (τ b))
        ((gradedMatrixComplex e D hD hDD).d a b).hom).map (RingHom.id A) := by
    ext r s
    rw [map_apply, RingHom.id_apply,
      toMatrix_gradedMatrixComplex_d_reindex_apply (κ := fun a ↦ Fin _) ρ,
      toMatrix_gradedMatrixComplex_d_reindex_apply (κ := fun a ↦ Fin _) τ]
    simp [ρ]
  rw [gradedMatrixSignRefinedTorsionClass_eq_mk ρ,
    componentwiseSignRefinedParityTorsion_eq_of_toMatrix_eq (RingHom.id A) hd, RingHom.comp_id,
    gradedMatrixSignRefinedTorsionClass]

/-- The complex without generators has sign-refined torsion class `1`. -/
@[simp]
theorem gradedMatrixSignRefinedTorsionClass_of_isEmpty [IsEmpty ι] :
    gradedMatrixSignRefinedTorsionClass e D hD hDD f m' = 1 := by
  rw [gradedMatrixSignRefinedTorsionClass,
    componentwiseSignRefinedParityTorsion_eq_one (by simp) (by simp), map_one]

end TauCeti
