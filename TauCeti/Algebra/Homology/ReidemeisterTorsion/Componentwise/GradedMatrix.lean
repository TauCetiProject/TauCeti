/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Dual
public import TauCeti.Data.Matrix.OrientationChange

/-!
# Torsion classes of two-periodic complexes given by graded matrices

Let `ι` be a finite set of generators with parities `e : ι → ZMod 2`, and `D : Matrix ι ι A` a
matrix over a commutative ring, read by rows, which changes the parity of the generators and
squares to zero. It is the differential of the two-periodic complex of free modules
`TauCeti.gradedMatrixComplex e D`, whose even and odd terms have the generators of each parity as
bases. Floer–Novikov complexes of symplectomorphisms and of circle-valued Morse functions are of
this form, over Novikov rings.

For a ring homomorphism `f : A →+* Q` into a reduced Artinian ring, such as the total ring of
fractions of a Novikov ring, the componentwise torsion of a based two-periodic complex
(`HomologicalComplex.componentwiseParityTorsion`) needs an ordering of each basis. The generators
of one parity carry no preferred order, so this file reads the torsion modulo signs and the deck
monomials `m' : G →* Qˣ`, as a `TauCeti.TorsionClass m'`:
`TauCeti.gradedMatrixTorsionClass e D f m'` is the class of the componentwise torsion of
`gradedMatrixComplex e D` along `f`, for any ordering of the generators of each parity
(`TauCeti.gradedMatrixTorsionClass_eq_mk`): reordering the generators multiplies the torsion by the
signs of the permutations (`TauCeti.TorsionClass.mk_componentwiseParityTorsion_reindex`).

The class is unchanged when the generators are rescaled by units whose images are signed deck
monomials: if `D' i k = u i * D i k * (u k)⁻¹` and the classes of all `f (u i)` are trivial, then
`D'` and `D` have the same torsion class, even if the parities are written differently
(`TauCeti.gradedMatrixTorsionClass_eq_of_apply_eq_mul_mul`). Changing the reference lifts of the
generators of a Floer–Novikov complex, or their orientations, is such a rescaling. In particular
reversing the orientations of some generators (`Matrix.orientationChange`) does not change the
class (`TauCeti.gradedMatrixTorsionClass_orientationChange`), and `-D` has the torsion class of `D`
(`TauCeti.gradedMatrixTorsionClass_neg`), by the rescaling of the odd generators by `-1`.

Exchanging the two parities, `e ↦ e + 1`, takes the componentwise inverse of the class
(`TauCeti.gradedMatrixTorsionClass_add_one`): the complex becomes the shift of
`gradedMatrixComplex e D` by one, up to the sign of the differential. The componentwise inverse
`TauCeti.TorsionClass.componentwiseInv` inverts the field components on which the complex is
acyclic and keeps the zero components. Reversing the arrows, that is, replacing `D` by the
transpose of its image under a ring homomorphism `h`, also takes the componentwise inverse, now of
the torsion itself and with no sign
(`TauCeti.componentwiseParityTorsion_gradedMatrixComplex_transpose`,
`TauCeti.gradedMatrixTorsionClass_transpose`): the complex of the transpose is the dual complex.

Two normalizations fix the conventions. The complex without generators has torsion class `1`
(`TauCeti.gradedMatrixTorsionClass_of_isEmpty`). The complex `0 → A → A → 0` with one odd
generator sent to `a` times one even generator has the class of the componentwise inverse of
`f a` (`TauCeti.gradedMatrixTorsionClass_elementary`): its torsion is `(f a)⁻¹` on the components
where `f a` does not vanish, and `0` on the others.

## Main definitions

* `TauCeti.gradedMatrixTorsionClass e D f m'`: the componentwise torsion of
  `gradedMatrixComplex e D` along `f`, modulo signed deck monomials.

## Main results

* `TauCeti.gradedMatrixTorsionClass_eq_mk`, `TauCeti.gradedMatrixTorsionClass_submatrix`: the
  class is that of the componentwise torsion in any ordering of the generators, and does not
  change when the generators are relabelled.
* `TauCeti.gradedMatrixTorsionClass_eq_of_apply_eq_mul_mul`: rescaling the generators by units
  with trivial classes does not change the class.
* `TauCeti.gradedMatrixTorsionClass_orientationChange`,
  `TauCeti.gradedMatrixTorsionClass_neg`: reversing orientations does not change the class, and
  `-D` has the torsion class of `D`.
* `TauCeti.gradedMatrixTorsionClass_add_one`: exchanging the parities takes the componentwise
  inverse of the class.
* `TauCeti.componentwiseParityTorsion_gradedMatrixComplex_congr`: equal parities and matrices
  give equal componentwise torsions.
* `TauCeti.componentwiseParityTorsion_gradedMatrixComplex_transpose`,
  `TauCeti.gradedMatrixTorsionClass_transpose`: transposing the matrix takes the componentwise
  inverse of the torsion and of its class.
* `TauCeti.gradedMatrixTorsionClass_of_isEmpty`, `TauCeti.gradedMatrixTorsionClass_elementary`:
  the empty complex has class `1`, and `0 → A → A → 0` given by `a` has the class of `(f a)⁻¹`.

## References

* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §I.1 and §I.3.
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2 (torsion modulo signed deck monomials, in the total ring of fractions of a Novikov
  ring).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2 (torsion of two-periodic Floer–Novikov complexes).
-/

public section

noncomputable section

open CategoryTheory Module Matrix HomologicalComplex

namespace TauCeti

universe u v

variable {A : Type u} [CommRing A] {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  {G : Type*} [Group G] {ι : Type v} [Fintype ι]

variable (e : ι → ZMod 2) (D : Matrix ι ι A) (hD : ∀ i k, D i k ≠ 0 → e k = e i + 1)
  (hDD : D * D = 0) (f : A →+* Q) (m' : G →* Qˣ)

/-- **The torsion class of a graded matrix.** The componentwise torsion of the two-periodic
complex `gradedMatrixComplex e D` along `f : A →+* Q`, in the bases of generators of each parity,
modulo signed deck monomials `m'`. It does not depend on the order of the generators
(`TauCeti.gradedMatrixTorsionClass_eq_mk`). -/
def gradedMatrixTorsionClass : TorsionClass m' :=
  TorsionClass.mk m' ((gradedMatrixComplex e D hD hDD).componentwiseParityTorsion
    (fun a ↦ (gradedMatrixComplexBasis e D hD hDD a).reindex (Fintype.equivFin _)) f)

variable {e D hD hDD f m'}

/-- **The torsion class in any order of the generators.** The torsion class of `D` is the class of
the componentwise torsion of `gradedMatrixComplex e D` in the bases of generators of each parity,
ordered by any bijections `σ a` with `Fin (n a)`. -/
theorem gradedMatrixTorsionClass_eq_mk {n : ZMod 2 → ℕ} (σ : ∀ a, {i // e i = a} ≃ Fin (n a)) :
    gradedMatrixTorsionClass e D hD hDD f m' =
      TorsionClass.mk m' ((gradedMatrixComplex e D hD hDD).componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis e D hD hDD a).reindex (σ a)) f) := by
  obtain rfl : n = fun a ↦ Fintype.card {i // e i = a} :=
    funext fun a ↦ by simpa using (Fintype.card_congr (σ a)).symm
  have hσ : (fun a ↦ (gradedMatrixComplexBasis e D hD hDD a).reindex (σ a)) = fun a ↦
      ((gradedMatrixComplexBasis e D hD hDD a).reindex (Fintype.equivFin _)).reindex
        ((Fintype.equivFin _).symm.trans (σ a)) :=
    funext fun a ↦ Basis.eq_of_apply_eq fun r ↦ by simp [Basis.reindex_apply]
  rw [hσ, TorsionClass.mk_componentwiseParityTorsion_reindex, gradedMatrixTorsionClass]

/-- **Rescaling the generators.** If `D' i k = u i * D i k * (u k)⁻¹` for units `u i` whose images
under `f` have trivial classes modulo signed deck monomials, and the parities `e'` and `e` agree,
then `D'` and `D` have the same torsion class. -/
theorem gradedMatrixTorsionClass_eq_of_apply_eq_mul_mul {e' : ι → ZMod 2} {D' : Matrix ι ι A}
    {hD' : ∀ i k, D' i k ≠ 0 → e' k = e' i + 1} {hDD' : D' * D' = 0} (he : ∀ i, e' i = e i)
    (u : ι → Aˣ) (hu : ∀ i k, D' i k = u i * D i k * ↑(u k)⁻¹)
    (hm : ∀ i, TorsionClass.mk m' (f (u i)) = 1) :
    gradedMatrixTorsionClass e' D' hD' hDD' f m' = gradedMatrixTorsionClass e D hD hDD f m' := by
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
  rw [gradedMatrixTorsionClass_eq_mk σ,
    componentwiseParityTorsion_eq_of_toMatrix_eq (RingHom.id A) hd, RingHom.comp_id,
    componentwiseParityTorsion_eq_mul_det (c := c), gradedMatrixTorsionClass]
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

/-- **Negating the differential.** `-D` has the torsion class of `D`: rescaling the odd generators
by `-1` negates `D`, since `D` changes the parity of the generators. -/
theorem gradedMatrixTorsionClass_neg {hD' : ∀ i k, (-D) i k ≠ 0 → e k = e i + 1}
    {hDD' : -D * -D = 0} :
    gradedMatrixTorsionClass e (-D) hD' hDD' f m' = gradedMatrixTorsionClass e D hD hDD f m' := by
  refine gradedMatrixTorsionClass_eq_of_apply_eq_mul_mul (fun _ ↦ rfl)
    (fun i ↦ if e i = 0 then 1 else -1) (fun i k ↦ ?_) fun i ↦ by
      split_ifs <;> simp
  by_cases h : D i k = 0
  · simp [h]
  · have hk := hD i k h
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h2 (e i) with hi | hi <;> simp [hi, hk, h11]

/-- **Reversing orientations.** Multiplying each entry `D i k` by the sign `ε i * ε k`, which
reverses the orientations of the generators `i` with `ε i = -1`, does not change the torsion class:
it is the rescaling of each generator `i` by `ε i`. -/
theorem gradedMatrixTorsionClass_orientationChange (ε : ι → ℤˣ)
    {hD' : ∀ i k, D.orientationChange ε i k ≠ 0 → e k = e i + 1}
    {hDD' : D.orientationChange ε * D.orientationChange ε = 0} :
    gradedMatrixTorsionClass e (D.orientationChange ε) hD' hDD' f m' =
      gradedMatrixTorsionClass e D hD hDD f m' :=
  gradedMatrixTorsionClass_eq_of_apply_eq_mul_mul (fun _ ↦ rfl)
    (fun i ↦ Units.map (Int.castRingHom A).toMonoidHom (ε i))
    (fun i k ↦ by simp [Int.units_inv_eq_self, zsmul_eq_mul]; ring) fun i ↦ by simp

/-- **Exchanging the parities.** Adding `1` to the parity of every generator takes the
componentwise inverse of the torsion class: the complex is the shift of `gradedMatrixComplex e D`
by one, up to the sign of the differential. -/
theorem gradedMatrixTorsionClass_add_one
    {hD' : ∀ i k, D i k ≠ 0 → e k + 1 = e i + 1 + 1} :
    gradedMatrixTorsionClass (fun i ↦ e i + 1) D hD' hDD f m' =
      TorsionClass.componentwiseInv m' (gradedMatrixTorsionClass e D hD hDD f m') := by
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
  rw [← gradedMatrixTorsionClass_neg (hD := hD') (hDD := hDD) (hD' := hDn) (hDD' := hDDn),
    gradedMatrixTorsionClass_eq_mk σ,
    componentwiseParityTorsion_eq_of_toMatrix_eq (RingHom.id A) hd, RingHom.comp_id]
  exact TorsionClass.mk_componentwiseParityTorsion_shift_of_odd (c := c) odd_one f

/-- **Congruence.** Two graded matrix complexes with equal parities and equal matrices have the
same componentwise torsion in their bases of generators. -/
theorem componentwiseParityTorsion_gradedMatrixComplex_congr {e' : ι → ZMod 2}
    {D' : Matrix ι ι A} {hD' : ∀ i k, D' i k ≠ 0 → e' k = e' i + 1} {hDD' : D' * D' = 0}
    (he : e' = e) (hM : D' = D) :
    (gradedMatrixComplex e' D' hD' hDD').componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis e' D' hD' hDD' a).reindex (Fintype.equivFin _)) f =
      (gradedMatrixComplex e D hD hDD).componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis e D hD hDD a).reindex (Fintype.equivFin _)) f := by
  subst he hM
  rfl

/-- **The transposed graded matrix.** Reversing the arrows of `D`, that is, taking the transpose
of its image under a ring homomorphism `h : A →+* A'`, with the same parities, takes the
componentwise inverse of the componentwise torsion in the bases of generators: the complex of
`(D.map h)ᵀ` is the dual of the complex of `D`, read through `h`. The components on which the
complex of `D` is not acyclic stay `0`. There is no sign, since both complexes enumerate the
generators of each parity in the same order. -/
theorem componentwiseParityTorsion_gradedMatrixComplex_transpose {A' : Type*} [CommRing A']
    (h : A →+* A') {hD' : ∀ i k, (D.map h)ᵀ i k ≠ 0 → e k = e i + 1}
    {hDD' : (D.map h)ᵀ * (D.map h)ᵀ = 0} (f : A' →+* Q) :
    (gradedMatrixComplex e (D.map h)ᵀ hD' hDD').componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis e _ hD' hDD' a).reindex (Fintype.equivFin _)) f =
      IsArtinianRing.componentwiseInv ((gradedMatrixComplex e D hD hDD).componentwiseParityTorsion
        (fun a ↦ (gradedMatrixComplexBasis e D hD hDD a).reindex (Fintype.equivFin _))
        (f.comp h)) := by
  -- In the bases of generators, each differential of the complex of `(D.map h)ᵀ` is the
  -- transpose of the image under `h` of the differential of the complex of `D` going back.
  have hd (a b : ZMod 2) :
      LinearMap.toMatrix
        ((gradedMatrixComplexBasis e _ hD' hDD' a).reindex (Fintype.equivFin _))
        ((gradedMatrixComplexBasis e _ hD' hDD' b).reindex (Fintype.equivFin _))
        ((gradedMatrixComplex e (D.map h)ᵀ hD' hDD').d a b).hom =
      ((LinearMap.toMatrix
        ((gradedMatrixComplexBasis e D hD hDD b).reindex (Fintype.equivFin _))
        ((gradedMatrixComplexBasis e D hD hDD a).reindex (Fintype.equivFin _))
        ((gradedMatrixComplex e D hD hDD).d b a).hom).map h)ᵀ := by
    ext r s
    rw [transpose_apply, map_apply,
      toMatrix_gradedMatrixComplex_d_reindex_apply (κ := fun a ↦ Fin _)
        (fun a ↦ Fintype.equivFin _),
      toMatrix_gradedMatrixComplex_d_reindex_apply (κ := fun a ↦ Fin _)
        (fun a ↦ Fintype.equivFin _), transpose_apply, map_apply]
  exact componentwiseParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose
    (C := gradedMatrixComplex e D hD hDD) (D := gradedMatrixComplex e (D.map h)ᵀ hD' hDD')
    (c := fun a ↦ (gradedMatrixComplexBasis e D hD hDD a).reindex (Fintype.equivFin _))
    (e := fun a ↦ (gradedMatrixComplexBasis e _ hD' hDD' a).reindex (Fintype.equivFin _))
    h (hd 0 1) (hd 1 0) f

/-- **The transposed graded matrix, modulo signed deck monomials.** The torsion class of
`(D.map h)ᵀ` is the componentwise inverse of the torsion class of `D` read through `h`. -/
theorem gradedMatrixTorsionClass_transpose {A' : Type*} [CommRing A'] (h : A →+* A')
    {hD' : ∀ i k, (D.map h)ᵀ i k ≠ 0 → e k = e i + 1} {hDD' : (D.map h)ᵀ * (D.map h)ᵀ = 0}
    (f : A' →+* Q) :
    gradedMatrixTorsionClass e (D.map h)ᵀ hD' hDD' f m' =
      TorsionClass.componentwiseInv m' (gradedMatrixTorsionClass e D hD hDD (f.comp h) m') := by
  rw [gradedMatrixTorsionClass, gradedMatrixTorsionClass, TorsionClass.componentwiseInv_mk,
    componentwiseParityTorsion_gradedMatrixComplex_transpose (hD := hD) (hDD := hDD)]

/-- **Relabelling the generators.** Relabelling the generators along an equivalence `σ : κ ≃ ι`
does not change the torsion class. -/
theorem gradedMatrixTorsionClass_submatrix {κ : Type*} [Fintype κ] (σ : κ ≃ ι)
    {hD' : ∀ i k, D.submatrix σ σ i k ≠ 0 → (e ∘ σ) k = (e ∘ σ) i + 1}
    {hDD' : D.submatrix σ σ * D.submatrix σ σ = 0} :
    gradedMatrixTorsionClass (e ∘ σ) (D.submatrix σ σ) hD' hDD' f m' =
      gradedMatrixTorsionClass e D hD hDD f m' := by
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
  rw [gradedMatrixTorsionClass_eq_mk ρ,
    componentwiseParityTorsion_eq_of_toMatrix_eq (RingHom.id A) hd, RingHom.comp_id,
    gradedMatrixTorsionClass]

/-- The complex without generators has torsion class `1`. -/
@[simp]
theorem gradedMatrixTorsionClass_of_isEmpty [IsEmpty ι] :
    gradedMatrixTorsionClass e D hD hDD f m' = 1 := by
  rw [gradedMatrixTorsionClass, componentwiseParityTorsion_eq_one (by simp) (by simp), map_one]

attribute [local instance] Ideal.Quotient.field in
/-- **The elementary complex.** The complex `0 → A → A → 0` whose odd generator `0` is sent to `a`
times the even generator `1` has the class of the componentwise inverse of `f a`: its torsion is
`(f a)⁻¹` on the field components of `Q` where `f a` does not vanish, and `0` on the others,
where the complex is not acyclic. -/
theorem gradedMatrixTorsionClass_elementary (a : A)
    {hD : ∀ i k, !![0, a; 0, 0] i k ≠ 0 → ![(1 : ZMod 2), 0] k = ![1, 0] i + 1}
    {hDD : !![0, a; 0, 0] * !![0, a; 0, 0] = 0} :
    gradedMatrixTorsionClass ![1, 0] !![0, a; 0, 0] hD hDD f m' =
      TorsionClass.mk m' (IsArtinianRing.componentwiseInv (f a)) := by
  -- There is one generator of each parity: `1` is even and `0` is odd.
  have hcard (b : ZMod 2) : Fintype.card {i : Fin 2 // ![(1 : ZMod 2), 0] i = b} = 1 := by
    revert b
    decide
  have h₀ (x : {i : Fin 2 // ![(1 : ZMod 2), 0] i = 0}) : x.val = 1 := by
    revert x
    decide
  have h₁ (x : {i : Fin 2 // ![(1 : ZMod 2), 0] i = 1}) : x.val = 0 := by
    revert x
    decide
  let σ (b : ZMod 2) := Fintype.equivFinOfCardEq (hcard b)
  let c (b : ZMod 2) := (gradedMatrixComplexBasis ![1, 0] !![0, a; 0, 0] hD hDD b).reindex (σ b)
  rw [gradedMatrixTorsionClass_eq_mk σ]
  refine congrArg _ (eq_componentwiseParityTorsion_iff.2 fun m ↦ ?_).symm
  let φ := (Ideal.Quotient.mk m.asIdeal).comp f
  -- In the bases of generators, the odd-to-even differential is multiplication by `a`, and the
  -- even-to-odd one vanishes.
  have hd₁₀ (r s : Fin 1) : LinearMap.toMatrix (c 1) (c 0)
      ((gradedMatrixComplex ![1, 0] !![0, a; 0, 0] hD hDD).d 1 0).hom r s = a := by
    simp [c, toMatrix_gradedMatrixComplex_d_reindex_apply (κ := fun _ ↦ Fin 1), h₀, h₁]
  have hd₀₁ (r s : Fin 1) : LinearMap.toMatrix (c 0) (c 1)
      ((gradedMatrixComplex ![1, 0] !![0, a; 0, 0] hD hDD).d 0 1).hom r s = 0 := by
    simp [c, toMatrix_gradedMatrixComplex_d_reindex_apply (κ := fun _ ↦ Fin 1), h₀, h₁]
  -- After the coordinate base change along `φ`, the even-to-odd differential still vanishes.
  have hd : ((gradedMatrixComplex ![1, 0] !![0, a; 0, 0] hD hDD).matrixBaseChange c φ).d 0 1 =
      0 := by
    refine ModuleCat.hom_ext ?_
    rw [hom_matrixBaseChange_d, ModuleCat.hom_zero]
    convert map_zero (Matrix.toLin (matrixBaseChangeBasis _ c φ 0) (matrixBaseChangeBasis _ c φ 1))
    ext r s
    simp [hd₀₁]
  -- The torsion is the inverse of the `1 × 1` determinant of the odd-to-even differential.
  rw [IsArtinianRing.mk_componentwiseInv, parityTorsion_of_d_zero_one hd rfl, Basis.det_apply,
    Matrix.det_unique, Basis.toMatrix_apply, ← LinearMap.toMatrix_apply,
    toMatrix_matrixBaseChange_d, map_apply, hd₁₀, RingHom.comp_apply]

end TauCeti
