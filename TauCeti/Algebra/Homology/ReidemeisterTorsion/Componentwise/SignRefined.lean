/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.GradedMatrix
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.SignRefined

/-!
# Sign-refined torsion classes of two-periodic complexes given by graded matrices

The componentwise sign-refined torsion `τ'(C) = (-1) ^ (r₀ r₁) · τ(C)` of a based two-periodic
complex over a reduced Artinian ring (`HomologicalComplex.componentwiseSignRefinedParityTorsion`),
with `r₀` and `r₁` the ranks of the two differentials in each field component, depends on the
bases only through their determinants, as the torsion does. Read modulo signs and the deck
monomials `m' : G →* Qˣ`, as a `TauCeti.TorsionClass m'`, it does not change when the bases are
changed by signed deck monomials, for instance reordered, and an odd shift takes the componentwise
inverse of its class (`TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_reindex`,
`TauCeti.TorsionClass.mk_componentwiseSignRefinedParityTorsion_shift_of_odd`). The class only
absorbs a sign common to all field components of `Q`, while the factor `(-1) ^ (r₀ r₁)` may differ
from one component to the next, so these are not consequences of the statements for the torsion.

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
(`TauCeti.gradedMatrixSignRefinedTorsionClass_of_isEmpty`). The proofs are those for
`TauCeti.gradedMatrixTorsionClass`, from the same identities between the matrices of the
differentials, with the sign-refined base-change, reindexing and shift formulas in place of the
plain ones.

## Main definitions

* `TauCeti.gradedMatrixSignRefinedTorsionClass e D f m'`: the componentwise sign-refined torsion of
  `gradedMatrixComplex e D` along `f`, modulo signed deck monomials.

## Main results

* `TauCeti.gradedMatrixSignRefinedTorsionClass_eq_mk`,
  `TauCeti.gradedMatrixSignRefinedTorsionClass_submatrix`: independence of the order and the
  labels of the generators.
* `TauCeti.gradedMatrixSignRefinedTorsionClass_eq_of_apply_eq_mul_mul`,
  `TauCeti.gradedMatrixSignRefinedTorsionClass_orientationChange`,
  `TauCeti.gradedMatrixSignRefinedTorsionClass_neg`: independence of rescalings, orientations and
  the sign of `D`.
* `TauCeti.gradedMatrixSignRefinedTorsionClass_add_one`: exchanging the parities takes the
  componentwise inverse.
* `TauCeti.componentwiseSignRefinedParityTorsion_gradedMatrixComplex_congr`: equal parities and
  matrices give equal componentwise sign-refined torsions.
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
  rw [componentwiseSignRefinedParityTorsion_reindex_eq_reindex_mul_sign _ σ
      fun a ↦ Fintype.equivFin _,
    map_mul, TorsionClass.mk_intCast_units, mul_one, gradedMatrixSignRefinedTorsionClass]

/-- **Rescaling the generators.** If `D' i k = u i * D i k * (u k)⁻¹` for units `u i` whose images
under `f` have trivial classes modulo signed deck monomials, and the parities `e'` and `e` agree,
then `D'` and `D` have the same sign-refined torsion class. -/
theorem gradedMatrixSignRefinedTorsionClass_eq_of_apply_eq_mul_mul {e' : ι → ZMod 2}
    {D' : Matrix ι ι A} {hD' : ∀ i k, D' i k ≠ 0 → e' k = e' i + 1} {hDD' : D' * D' = 0}
    (he : ∀ i, e' i = e i) (u : ι → Aˣ) (hu : ∀ i k, D' i k = u i * D i k * ↑(u k)⁻¹)
    (hm : ∀ i, TorsionClass.mk m' (f (u i)) = 1) :
    gradedMatrixSignRefinedTorsionClass e' D' hD' hDD' f m' =
      gradedMatrixSignRefinedTorsionClass e D hD hDD f m' := by
  -- The generator bases of `D`, in a fixed order. Rescaled by `u`, they give the differentials of
  -- `D` the matrices of the differentials of `D'`, and the base changes have determinants whose
  -- images have trivial classes.
  let τ (a : ZMod 2) := Fintype.equivFin {i // e i = a}
  let σ (a : ZMod 2) : {i // e' i = a} ≃ Fin (Fintype.card {i // e i = a}) :=
    (Equiv.subtypeEquivRight fun i ↦ by rw [he i]).trans (τ a)
  rw [gradedMatrixSignRefinedTorsionClass_eq_mk σ,
    componentwiseSignRefinedParityTorsion_eq_of_toMatrix_eq (RingHom.id A) fun a b ↦
      (toMatrix_gradedMatrixComplex_d_reindex_eq_unitsSMul (hD := hD) (hDD := hDD) he u hu τ
        a b).trans (Matrix.map_id _).symm,
    RingHom.comp_id, componentwiseSignRefinedParityTorsion_eq_mul_det (c := fun a ↦
      (gradedMatrixComplexBasis e D hD hDD a).reindex (τ a)), gradedMatrixSignRefinedTorsionClass,
    map_mul, map_mul, TorsionClass.mk_map_det_unitsSMul_self_eq_one _ fun _ ↦ hm _,
    TorsionClass.mk_map_det_unitsSMul_eq_one _ fun _ ↦ hm _, mul_one, mul_one]

/-- **Negating the differential.** `-D` has the sign-refined torsion class of `D`: rescaling the
odd generators by `-1` negates `D`, since `D` changes the parity of the generators. -/
theorem gradedMatrixSignRefinedTorsionClass_neg {hD' : ∀ i k, (-D) i k ≠ 0 → e k = e i + 1}
    {hDD' : -D * -D = 0} :
    gradedMatrixSignRefinedTorsionClass e (-D) hD' hDD' f m' =
      gradedMatrixSignRefinedTorsionClass e D hD hDD f m' :=
  gradedMatrixSignRefinedTorsionClass_eq_of_apply_eq_mul_mul (fun _ ↦ rfl)
    (fun i ↦ if e i = 0 then 1 else -1) (gradedMatrix_neg_apply_eq_mul_mul hD) fun i ↦ by
      split_ifs <;> simp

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
  -- `-D` changes the exchanged parities and squares to zero.
  have hDn (i k : ι) (h : (-D) i k ≠ 0) : e k + 1 = e i + 1 + 1 :=
    hD' i k fun h' ↦ h (by rw [Matrix.neg_apply, h', neg_zero])
  have hDDn : -D * -D = 0 := by rw [neg_mul_neg, hDD]
  -- In matching bases, the complex of `-D` with the exchanged parities is the shift by one of the
  -- complex of `D`.
  let τ (a : ZMod 2) := Fintype.equivFin {i // e i = a}
  let σ (a : ZMod 2) :
      {i // e i + 1 = a} ≃ Fin (Fintype.card {i // e i = a + ((1 : ℤ) : ZMod 2)}) :=
    (Equiv.subtypeEquivRight fun i ↦ by rw [Int.cast_one, CharTwo.add_eq_iff_eq_add]).trans
      (τ (a + ((1 : ℤ) : ZMod 2)))
  rw [← gradedMatrixSignRefinedTorsionClass_neg (hD := hD') (hDD := hDD) (hD' := hDn)
      (hDD' := hDDn),
    gradedMatrixSignRefinedTorsionClass_eq_mk σ,
    componentwiseSignRefinedParityTorsion_eq_of_toMatrix_eq (RingHom.id A) fun a b ↦
      (toMatrix_gradedMatrixComplex_neg_d_reindex_eq_shift hD hDD τ a b).trans
        (Matrix.map_id _).symm,
    RingHom.comp_id]
  exact TorsionClass.mk_componentwiseSignRefinedParityTorsion_shift_of_odd
    (c := fun a ↦ (gradedMatrixComplexBasis e D hD hDD a).reindex (τ a)) odd_one f

/-- **Congruence.** Two graded matrix complexes with equal parities and equal matrices have the
same componentwise sign-refined torsion in their bases of generators. -/
theorem componentwiseSignRefinedParityTorsion_gradedMatrixComplex_congr {e' : ι → ZMod 2}
    {D' : Matrix ι ι A} {hD' : ∀ i k, D' i k ≠ 0 → e' k = e' i + 1} {hDD' : D' * D' = 0}
    (he : e' = e) (hM : D' = D) :
    (gradedMatrixComplex e' D' hD' hDD').componentwiseSignRefinedParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis e' D' hD' hDD' a).reindex (Fintype.equivFin _)) f =
      (gradedMatrixComplex e D hD hDD).componentwiseSignRefinedParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis e D hD hDD a).reindex (Fintype.equivFin _)) f := by
  subst he hM
  rfl

/-- **Relabelling the generators.** Relabelling the generators along an equivalence `σ : κ ≃ ι`
does not change the sign-refined torsion class. -/
theorem gradedMatrixSignRefinedTorsionClass_submatrix {κ : Type*} [Fintype κ] (σ : κ ≃ ι)
    {hD' : ∀ i k, D.submatrix σ σ i k ≠ 0 → (e ∘ σ) k = (e ∘ σ) i + 1}
    {hDD' : D.submatrix σ σ * D.submatrix σ σ = 0} :
    gradedMatrixSignRefinedTorsionClass (e ∘ σ) (D.submatrix σ σ) hD' hDD' f m' =
      gradedMatrixSignRefinedTorsionClass e D hD hDD f m' := by
  -- Ordered along `σ`, the generators of the relabelled complex give the same matrices.
  let τ (a : ZMod 2) := Fintype.equivFin {i // e i = a}
  let ρ (a : ZMod 2) : {k // (e ∘ σ) k = a} ≃ Fin (Fintype.card {i // e i = a}) :=
    (σ.subtypeEquiv fun _ ↦ Iff.rfl).trans (τ a)
  rw [gradedMatrixSignRefinedTorsionClass_eq_mk ρ,
    componentwiseSignRefinedParityTorsion_eq_of_toMatrix_eq (RingHom.id A) fun a b ↦
      (toMatrix_gradedMatrixComplex_d_reindex_submatrix (hD := hD) (hDD := hDD) σ τ a b).trans
        (Matrix.map_id _).symm,
    RingHom.comp_id, gradedMatrixSignRefinedTorsionClass]

/-- The complex without generators has sign-refined torsion class `1`. -/
@[simp]
theorem gradedMatrixSignRefinedTorsionClass_of_isEmpty [IsEmpty ι] :
    gradedMatrixSignRefinedTorsionClass e D hD hDD f m' = 1 := by
  rw [gradedMatrixSignRefinedTorsionClass,
    componentwiseSignRefinedParityTorsion_eq_one (by simp) (by simp), map_one]

end TauCeti
