/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Transpose

/-!
# Duality and parity shift of the componentwise torsion of a two-periodic complex

Let `C` be a two-periodic complex of modules over a commutative ring `A`, graded by `ZMod 2`, with
ordered bases `c i`, and let `f : A →+* Q` be a ring homomorphism into a reduced Artinian ring, such
as the total ring of fractions of a Novikov ring. The componentwise torsion
`HomologicalComplex.componentwiseParityTorsion c f` is the element of `Q` whose component in each
residue field `Q ⧸ m` is the torsion of the coordinate base change of `C` to that field; the
component is `0` exactly where that base change is not acyclic.

Over a field, the torsion of the based dual complex is the inverse of the torsion
(`HomologicalComplex.parityTorsion_eq_inv_of_toMatrix_eq_transpose`), and an odd parity shift
inverts the torsion up to the sign `(-1) ^ n₀`, where `n₀` is the rank of the even term
(`HomologicalComplex.parityTorsion_shift_of_odd`). In `Q` these become formulas for the
componentwise inverse `x ↦ x⁺` of `Q` (`IsArtinianRing.componentwiseInv`), which inverts the
nonzero field components and keeps the zero ones. It is not `Ring.inverse`, which sends every
non-unit to `0`: a complex acyclic over one field component of `Q` and not over another has
torsion of the form `(a, 0)`, and its dual has torsion `(a⁻¹, 0)`, not `0`
(`IsArtinianRing.componentwiseInv_prodMk`).

* **Duality.** Let `D` be a based two-periodic complex over `A'` whose differentials have, in the
  bases `e i`, the transposes of the images under `h : A →+* A'` of the matrices of the
  differentials of `C` in the opposite directions. This is the coordinate form of the dual
  complex, with the dual bases, read through a change of coefficients `h` such as the involution
  `g ↦ g⁻¹` of a group ring. Then the componentwise torsion of `D` along `f` is the componentwise
  inverse of that of `C` along `f ∘ h`
  (`HomologicalComplex.componentwiseParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose`).
* **Parity shift.** Shifting by an even integer `k`, with the bases `c (i + k)` of
  `C⟦k⟧ᵢ = Cᵢ₊ₖ`, does not change the componentwise torsion
  (`HomologicalComplex.componentwiseParityTorsion_shift_of_even`), while an odd shift multiplies the
  componentwise inverse by `(-1) ^ n₀`
  (`HomologicalComplex.componentwiseParityTorsion_shift_of_odd`).

Torsions of Floer–Novikov complexes are well defined only modulo signed deck monomials
(`TauCeti.TorsionClass`), and the componentwise inverse descends to these classes
(`TauCeti.TorsionClass.componentwiseInv`). On classes the sign of an odd shift disappears: the
class of the torsion of an odd shift is the componentwise inverse of the class of the torsion
(`TauCeti.TorsionClass.mk_componentwiseParityTorsion_shift_of_odd`).

## Main results

* `HomologicalComplex.componentwiseParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose`:
  the componentwise torsion of the dual complex is the componentwise inverse of the torsion.
* `HomologicalComplex.toMatrix_shift_d`: the matrices of the differentials of a shifted periodic
  complex of modules.
* `HomologicalComplex.componentwiseParityTorsion_shift_of_even`,
  `HomologicalComplex.componentwiseParityTorsion_shift_of_odd`: the componentwise torsion of a
  parity shift.
* `TauCeti.TorsionClass.mk_componentwiseParityTorsion_shift_of_odd`: modulo signed deck monomials,
  an odd shift takes the componentwise inverse of the torsion class.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. 72 (1966), §3 (the torsion of the dual
  complex).
* V. Turaev, *Introduction to combinatorial torsions*, Birkhäuser 2001, §I.1 and §I.3 (duality of
  torsions over products of fields).
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2 (torsion in the total ring of fractions of a Novikov ring, with zero components).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2 (torsion of two-periodic Floer–Novikov complexes).
-/

public section

open CategoryTheory Module
open scoped Matrix

namespace HomologicalComplex

attribute [local instance] Ideal.Quotient.field

variable {A A' Q : Type*} [CommRing A] [CommRing A'] [CommRing Q] [IsArtinianRing Q]
  [IsReduced Q] {n : ZMod 2 → ℕ}

/-! ### The dual complex -/

section Dual

variable {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))}
  {D : HomologicalComplex (ModuleCat A') (ComplexShape.up (ZMod 2))}
  {c : ∀ i, Basis (Fin (n i)) A (C.X i)} {e : ∀ i, Basis (Fin (n i)) A' (D.X i)}

/-- **The componentwise torsion of the dual complex.** Let `(D, e)` be a based two-periodic complex
over `A'` whose differentials have the transposes of the images under `h : A →+* A'` of the
matrices of the differentials of `(C, c)` in the opposite directions, as the dual complex in the
dual bases does. Then the componentwise torsion of `D` along `f : A' →+* Q` is the componentwise
inverse of the componentwise torsion of `C` along `f ∘ h`: each component on which `C` is acyclic
is inverted, and the others stay `0`. -/
theorem componentwiseParityTorsion_eq_componentwiseInv_of_toMatrix_eq_transpose (h : A →+* A')
    (h₀₁ : LinearMap.toMatrix (e 0) (e 1) (D.d 0 1).hom =
      ((LinearMap.toMatrix (c 1) (c 0) (C.d 1 0).hom).map h)ᵀ)
    (h₁₀ : LinearMap.toMatrix (e 1) (e 0) (D.d 1 0).hom =
      ((LinearMap.toMatrix (c 0) (c 1) (C.d 0 1).hom).map h)ᵀ)
    (f : A' →+* Q) :
    D.componentwiseParityTorsion e f =
      IsArtinianRing.componentwiseInv (C.componentwiseParityTorsion c (f.comp h)) := by
  refine (eq_componentwiseParityTorsion_iff.2 fun m ↦ ?_).symm
  rw [IsArtinianRing.mk_componentwiseInv, mk_componentwiseParityTorsion]
  -- In each residue field the base changes have transposed matrices, so the field case applies.
  refine (parityTorsion_eq_inv_of_toMatrix_eq_transpose ?_ ?_).symm <;>
    simp only [toMatrix_matrixBaseChange_d, h₀₁, h₁₀, Matrix.transpose_map, Matrix.map_map,
      RingHom.coe_comp, Function.comp_assoc]

end Dual

/-! ### The parity shift -/

section Shift

/-- The matrices of the differentials of the shift `C⟦k⟧` of a periodic complex of modules, in the
bases `c (i + k)` of its terms `C⟦k⟧ᵢ = Cᵢ₊ₖ`, are those of `C` multiplied by the sign
`(-1) ^ k`. -/
theorem toMatrix_shift_d {p : ℕ} {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod p))}
    {r : ZMod p → ℕ} (c : ∀ i, Basis (Fin (r i)) A (C.X i)) (k : ℤ) (i j : ZMod p) :
    LinearMap.toMatrix (c (i + k)) (c (j + k)) ((C⟦k⟧).d i j).hom =
      ((k.negOnePow : ℤ) • LinearMap.toMatrix (c (i + k)) (c (j + k))
        (C.d (i + k) (j + k)).hom) := by
  rw [TauCeti.PeriodicComplex.shiftFunctor_obj_d', Units.smul_def, ModuleCat.hom_zsmul, map_zsmul]

variable {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))}
  {c : ∀ i, Basis (Fin (n i)) A (C.X i)}

/-- The coordinate base change of the shift `C⟦k⟧` along `φ : A →+* K` has the torsion of the shift
of the coordinate base change of `C`: both have the matrices of `C`, multiplied by `(-1) ^ k`, with
`φ` applied to every entry. -/
private theorem parityTorsion_matrixBaseChange_shift {K : Type*} [Field K] (φ : A →+* K) (k : ℤ) :
    ((C⟦k⟧).matrixBaseChange (fun i ↦ c (i + k)) φ).parityTorsion
        ((C⟦k⟧).matrixBaseChangeBasis (fun i ↦ c (i + k)) φ) =
      ((C.matrixBaseChange c φ)⟦k⟧).parityTorsion
        (fun i ↦ C.matrixBaseChangeBasis c φ (i + k)) :=
  (map_parityTorsion (RingHom.id K) fun i j ↦ by
    rw [toMatrix_matrixBaseChange_d, toMatrix_shift_d, toMatrix_shift_d,
      toMatrix_matrixBaseChange_d, RingHom.coe_id, Matrix.map_id,
      Matrix.map_smul _ _ fun a ↦ map_zsmul φ _ a]).symm

/-- **The componentwise torsion of an even shift.** Shifting a based two-periodic complex by an even
integer `k`, with the bases `c (i + k)` of `C⟦k⟧ᵢ = Cᵢ₊ₖ`, does not change its componentwise
torsion. -/
theorem componentwiseParityTorsion_shift_of_even {k : ℤ} (hk : Even k) (f : A →+* Q) :
    (C⟦k⟧).componentwiseParityTorsion (fun i ↦ c (i + k)) f = C.componentwiseParityTorsion c f :=
  (eq_componentwiseParityTorsion_iff.2 fun m ↦ by
    rw [mk_componentwiseParityTorsion, parityTorsion_matrixBaseChange_shift,
      parityTorsion_shift_of_even _ hk]).symm

/-- **The componentwise torsion of an odd shift.** Shifting a based two-periodic complex by an odd
integer `k`, for instance by `1`, exchanges its even and odd terms. Its componentwise torsion is
`(-1) ^ n₀` times the componentwise inverse of the componentwise torsion of `C`, where `n₀` is the
rank of the even term of `C`: each component on which `C` is acyclic is inverted up to that sign,
and the others stay `0`. -/
theorem componentwiseParityTorsion_shift_of_odd {k : ℤ} (hk : Odd k) (f : A →+* Q) :
    (C⟦k⟧).componentwiseParityTorsion (fun i ↦ c (i + k)) f =
      (-1) ^ n 0 * IsArtinianRing.componentwiseInv (C.componentwiseParityTorsion c f) :=
  (eq_componentwiseParityTorsion_iff.2 fun m ↦ by
    rw [map_mul, map_pow, map_neg, map_one, IsArtinianRing.mk_componentwiseInv,
      mk_componentwiseParityTorsion, parityTorsion_matrixBaseChange_shift,
      parityTorsion_shift_of_odd _ hk]).symm

end Shift

end HomologicalComplex

namespace TauCeti.TorsionClass

open HomologicalComplex

variable {G A Q : Type*} [Group G] [CommRing A] [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  {m' : G →* Qˣ} {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))}
  {n : ZMod 2 → ℕ} {c : ∀ i, Basis (Fin (n i)) A (C.X i)}

/-- **Torsion classes of an odd shift.** Modulo signed deck monomials, the componentwise torsion of
the shift of a based two-periodic complex by an odd integer is the componentwise inverse of the
componentwise torsion of the complex: the sign `(-1) ^ n₀` of
`HomologicalComplex.componentwiseParityTorsion_shift_of_odd` disappears in the class. -/
theorem mk_componentwiseParityTorsion_shift_of_odd {k : ℤ} (hk : Odd k) (f : A →+* Q) :
    mk m' ((C⟦k⟧).componentwiseParityTorsion (fun i ↦ c (i + k)) f) =
      componentwiseInv m' (mk m' (C.componentwiseParityTorsion c f)) := by
  rw [componentwiseParityTorsion_shift_of_odd hk, componentwiseInv_mk, map_mul, map_pow, mk_neg,
    map_one, one_pow, one_mul]

end TauCeti.TorsionClass
