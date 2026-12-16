/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Kernel.Generator
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Fricke
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Isogeny
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.WeilPairing

/-!
# The Weil marking of the quotient by the point of `1/N`

For `z ∈ ℍ` and `N ≥ 1`, consider the lattice inclusion `ℤ z + ℤ ≤ ℤ z + ℤ / N`.
The isogeny induced by the identity has degree `N` and preserves the invariant differential.
Its kernel generator `1/N` determines a marking of the dual kernel by
`TauCeti.Isogeny.kerGeneratorEquiv`.
The value at `exp(2πi/N)` is the point of `-z/N`, so the change of variables with
`u = -1/z` identifies the marked quotient with the standard marked curve at `-1/(Nz)`.

The sign comes from the order of the arguments in `α(e_N(1/N, T)) = φ(T)` and the
calibration in `UpperHalfPlane.weilPairing_periodPair`.

## References

* M. Fütterer, *Motivic p-adic L-functions for families of modular forms*, doctoral thesis,
  Heidelberg, 2018, Chapter II §3.4, pp. 95–96, for the quotient isogeny and its marking.
* The sign convention follows the unpublished note
  *The quotient isogeny between point and multiplicative level structures* (2026).
-/

public noncomputable section

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace UpperHalfPlane

variable (N : ℕ) [NeZero N] (z : ℍ)

/-- The quotient isogeny by the point of `1/N`, induced by the lattice inclusion. -/
def quotientIsogeny :
    Isogeny z.periodPair.weierstrassCurve.toAffine
      (z.quotientPeriodPair N).weierstrassCurve.toAffine :=
  PeriodPair.scalarIsogeny 1 fun _ hw ↦ by
    simpa using z.mem_lattice_quotientPeriodPair_of_mem N hw

/-- The scalar presentation of the quotient isogeny, for use with the lattice isogeny API. -/
theorem quotientIsogeny_def :
    z.quotientIsogeny N = PeriodPair.scalarIsogeny 1
      (fun _ hw ↦ by simpa using z.mem_lattice_quotientPeriodPair_of_mem N hw) := (rfl)

/-- The algebraic isogeny induces the analytic quotient on complex points. -/
@[simp]
theorem pointMapHom_ofIsogeny_quotientIsogeny :
    (Hom.ofIsogeny (z.quotientIsogeny N)).pointMapHom = z.quotientPointHom N :=
  z.periodPair.pointHom_ext fun w ↦ by simp [quotientIsogeny_def]

/-- On each complex point the isogeny acts by the analytic quotient map. -/
@[simp]
theorem pointMap_ofIsogeny_quotientIsogeny (P : z.periodPair.weierstrassCurve.toAffine.Point) :
    (Hom.ofIsogeny (z.quotientIsogeny N)).pointMap P = z.quotientPointHom N P := by
  rw [← Hom.pointMapHom_apply, pointMapHom_ofIsogeny_quotientIsogeny]

/-- The degree of the quotient by the marked point is the level. -/
@[simp]
theorem degree_quotientIsogeny : (z.quotientIsogeny N).degree = N := by
  rw [← Isogeny.card_ker_pointMapHom_ofIsogeny, pointMapHom_ofIsogeny_quotientIsogeny,
    ker_quotientPointHom, Nat.card_zmultiples, addOrderOf_weierstrassPoint_one_div]

/-- The invariant differential on the quotient pulls back to the invariant differential on
the source, as both are given by `du` in their uniformizing coordinates. -/
@[simp]
theorem pullbackDifferential_quotientIsogeny_invariantDifferential :
    (z.quotientIsogeny N).pullbackDifferential
        (invariantDifferential (z.quotientPeriodPair N).weierstrassCurve.toAffine) =
      invariantDifferential z.periodPair.weierstrassCurve.toAffine := by
  simp [quotientIsogeny_def]

/-- The point of `1/N` as a generator of the kernel of the quotient isogeny. -/
def quotientKerGenerator :
    {P : (Hom.ofIsogeny (z.quotientIsogeny N)).pointMapHom.ker //
      addOrderOf P = (z.quotientIsogeny N).degree} :=
  ⟨⟨z.periodPair.weierstrassPoint (1 / N), by
    rw [pointMapHom_ofIsogeny_quotientIsogeny, ker_quotientPointHom]
    exact AddSubgroup.mem_zmultiples _⟩, by
      rw [← AddSubgroup.addOrderOf_coe, degree_quotientIsogeny]
      exact z.addOrderOf_weierstrassPoint_one_div⟩

/-- The underlying point of the chosen generator is represented by `1/N`. -/
@[simp]
theorem coe_quotientKerGenerator :
    (z.quotientKerGenerator N).val.val = z.periodPair.weierstrassPoint (1 / N) := (rfl)

/-- The multiplicative marking of the quotient, with image the kernel of the dual isogeny. -/
def quotientMarking :
    Additive (rootsOfUnity N ℂ) ≃+
      (Hom.ofIsogeny (z.quotientIsogeny N).dual).pointMapHom.ker :=
  (MulEquiv.subgroupCongr (congrArg (fun n ↦ rootsOfUnity n ℂ)
    (z.degree_quotientIsogeny N).symm)).toAdditive.trans
      ((z.quotientIsogeny N).kerGeneratorEquiv (NeZero.ne _) (z.quotientKerGenerator N))

/-- Evaluation uses the kernel generator equivalence after identifying the level with
the degree of the quotient isogeny. -/
theorem quotientMarking_apply (ξ : Additive (rootsOfUnity N ℂ)) :
    z.quotientMarking N ξ =
      (z.quotientIsogeny N).kerGeneratorEquiv (NeZero.ne _) (z.quotientKerGenerator N)
        ((MulEquiv.subgroupCongr (congrArg (fun n ↦ rootsOfUnity n ℂ)
          (z.degree_quotientIsogeny N).symm)).toAdditive ξ) := by
  rw [quotientMarking, AddEquiv.trans_apply]

/-- The inverse marking pairs the kernel generator with the dual kernel point and
transports the resulting root of unity from the degree to the level. -/
@[simp]
theorem quotientMarking_symm_apply
    (Q : (Hom.ofIsogeny (z.quotientIsogeny N).dual).pointMapHom.ker) :
    (z.quotientMarking N).symm Q =
      (MulEquiv.subgroupCongr (congrArg (fun n ↦ rootsOfUnity n ℂ)
        (z.degree_quotientIsogeny N).symm)).toAdditive.symm
        ((z.quotientIsogeny N).kerWeilPairing (NeZero.ne _) (z.quotientKerGenerator N).val Q) := by
  rw [quotientMarking, AddEquiv.symm_trans_apply, kerGeneratorEquiv_apply_symm_apply]

/-- The defining pairing equation for the quotient marking. The first argument is the
point of `1/N`, in coordinates with respect to the ordered periods `(z, 1)`. -/
@[simp]
theorem coe_quotientMarking_weilPairing
    (T : Submodule.torsionBy ℤ z.periodPair.weierstrassCurve.toAffine.Point (N : ℤ)) :
    (z.quotientMarking N (weilPairing z.periodPair.weierstrassCurve N (NeZero.ne _)
        ((z.periodPair.torsionEquivCoordinates N).symm ![0, 1]) T)).val =
      z.quotientPointHom N T := by
  let S : Submodule.torsionBy ℤ z.periodPair.weierstrassCurve.toAffine.Point
      ((z.quotientIsogeny N).degree : ℤ) :=
    ⟨T.val, by rw [degree_quotientIsogeny]; exact T.property⟩
  -- Changing the torsion index from the level to the degree preserves the underlying point.
  have hST : S.val = T.val := rfl
  have hT := ((z.quotientIsogeny N).coe_torsionToDualKer S).symm
  rw [hST] at hT
  rw [← pointMapHom_ofIsogeny_quotientIsogeny, Hom.pointMapHom_apply, hT]
  apply congrArg Subtype.val
  rw [← AddEquiv.eq_symm_apply, quotientMarking_symm_apply]
  apply Additive.toMul.injective
  apply Subtype.ext
  simp only [MulEquiv.toAdditive_apply_symm_apply, toMul_ofMul, MulEquiv.subgroupCongr_symm_apply]
  -- The coordinate map uses AddSubgroup.torsionBy, with the same points as
  -- Submodule.torsionBy ℤ in the lift formula.
  refine ((z.quotientIsogeny N).coe_kerWeilPairing_of_lift (NeZero.ne _)
    (z.degree_quotientIsogeny N) _ _ _ T ?_ hT).symm
  -- Use the integer lift 1 even at level one, where the least residue of 1 is 0.
  have hR := z.periodPair.torsionEquivCoordinates_symm_intCast N 0 1
  rw [Int.cast_zero, Int.cast_one] at hR
  simp [hR]

/-- The Weil marking takes the standard primitive root to the class of `-z/N`. -/
@[simp]
theorem coe_quotientMarking_exp :
    (z.quotientMarking N
      (.ofMul (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity)).val =
      (z.quotientPeriodPair N).weierstrassPoint (-z / N) := by
  -- Use the lift -1 itself to obtain -z/N directly, without reducing modulo the lattice.
  have he : weilPairing z.periodPair.weierstrassCurve N (NeZero.ne _)
      ((z.periodPair.torsionEquivCoordinates N).symm ![0, 1])
      ((z.periodPair.torsionEquivCoordinates N).symm ![(-1 : ℤ), (0 : ℤ)]) =
        .ofMul (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simpa using z.weilPairing_periodPair N 0 1 (-1) 0
  rw [← he, coe_quotientMarking_weilPairing, PeriodPair.torsionEquivCoordinates_symm_intCast]
  simp [neg_div]

/-- The quotient by the point of `1/N` with a point of exact order `N` obtained
by evaluating the dual kernel marking at `exp(2πi/N)`. -/
def quotientWeilMarked : PointedWeierstrassCurve.exactOrder ℂ N :=
  ⟨⟨(z.quotientPeriodPair N).weierstrassCurve, (z.quotientMarking N
    (.ofMul (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity)).val⟩, by
    rw [coe_quotientMarking_exp, ← quotientPointedWeierstrassCurve_def]
    exact z.quotientPointedWeierstrassCurve_mem_exactOrder N⟩

/-- The underlying model is marked by the image of the standard primitive root. -/
theorem val_quotientWeilMarked :
    (z.quotientWeilMarked N).val = ⟨(z.quotientPeriodPair N).weierstrassCurve,
      (z.quotientMarking N
        (.ofMul (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity)).val⟩ := (rfl)

/-- The Weil-marked quotient agrees with the analytic quotient marked by `-z/N`. -/
theorem quotientWeilMarked_eq :
    z.quotientWeilMarked N =
      ⟨z.quotientPointedWeierstrassCurve N,
        z.quotientPointedWeierstrassCurve_mem_exactOrder N⟩ := by
  apply Subtype.ext
  rw [val_quotientWeilMarked, coe_quotientMarking_exp, ← quotientPointedWeierstrassCurve_def]

/-- Forgetting the order proof gives the analytic quotient marked by `-z/N`. -/
@[simp]
theorem coe_quotientWeilMarked :
    (z.quotientWeilMarked N : PointedWeierstrassCurve ℂ) = z.quotientPointedWeierstrassCurve N :=
  congrArg Subtype.val (z.quotientWeilMarked_eq N)

/-- The change of variables `u ↦ -u/z` carries the quotient with its Weil marking to
the standard marked curve at `-1/(Nz)`. The source is marked by the value of its Weil
marking at `exp(2πi/N)`. The target is marked by the point of `1/N`. -/
@[simp]
theorem frickeVariableChange_smul_quotientWeilMarked :
    z.frickeVariableChange • z.quotientWeilMarked N =
      ⟨(frickeGL ℝ N • z).pointedWeierstrassCurve N,
        (frickeGL ℝ N • z).pointedWeierstrassCurve_mem_exactOrder⟩ := by
  apply Subtype.ext
  simp [frickeVariableChange_def, smul_quotientPointedWeierstrassCurve]

end UpperHalfPlane
