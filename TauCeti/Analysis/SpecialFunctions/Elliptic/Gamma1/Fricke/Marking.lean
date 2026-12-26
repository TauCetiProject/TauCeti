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
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Kernel

/-!
# The multiplicative marking of the quotient by the point of `1/N`

For `z ∈ ℍ` and `N ≥ 1`, consider the lattice inclusion `ℤ z + ℤ ≤ ℤ z + ℤ / N`.
The isogeny induced by the identity has degree `N` and preserves the invariant differential.
Its kernel generator `1/N` determines a marking of the dual kernel by
`TauCeti.Isogeny.kerGeneratorEquivOfDegreeEq` at level `N`.
The value at `exp(2πi/N)` is the point of `-z/N`, so the change of variables with
`u = -1/z` identifies the marked quotient with the standard marked curve at `-1/(Nz)`.

Any isogeny of degree `N` out of `E_z` that kills the point of `1/N` has target of `j`-invariant
`j(N z)` (`UpperHalfPlane.j_scaleGL_smul_eq_of_pointMap_eq_zero`).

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

/-- The kernel of the quotient isogeny is cyclic, generated on complex points by `1 / N`. -/
theorem isAddCyclic_ker_quotientIsogeny : IsAddCyclic (z.quotientIsogeny N).ker := by
  rw [isAddCyclic_ker_iff, pointMapHom_ofIsogeny_quotientIsogeny, ker_quotientPointHom]
  infer_instance

/-- The degree of the quotient by the marked point is the level. -/
@[simp]
theorem degree_quotientIsogeny : (z.quotientIsogeny N).degree = N := by
  rw [← Isogeny.card_ker_pointMapHom_ofIsogeny, pointMapHom_ofIsogeny_quotientIsogeny,
    ker_quotientPointHom, Nat.card_zmultiples, addOrderOf_weierstrassPoint_one_div]

/-- **An isogeny of degree `N` out of `E_z` that kills the point of `1/N`** has target of
`j`-invariant `j(N z)`, like the quotient isogeny. -/
theorem j_scaleGL_smul_eq_of_pointMap_eq_zero {W : WeierstrassCurve ℂ} [W.IsElliptic]
    (ψ : Isogeny z.periodPair.weierstrassCurve.toAffine W.toAffine) (hψ : ψ.degree = N)
    (h : (Hom.ofIsogeny ψ).pointMap (z.periodPair.weierstrassPoint (1 / N)) = 0) :
    ModularForm.j (scaleGL N • z) = W.j := by
  rw [← weierstrassCurve_j_quotientPeriodPair]
  refine j_eq_of_ker_eq (φ := z.quotientIsogeny N) (ψ := ψ) (card_ker_eq_degree _)
    (card_ker_eq_degree _) (AddSubgroup.eq_of_le_of_card_ge ?_ ?_)
  · rw [ker_eq_map_ker_pointMapHom, ker_eq_map_ker_pointMapHom,
      pointMapHom_ofIsogeny_quotientIsogeny, ker_quotientPointHom]
    exact AddSubgroup.map_mono (AddSubgroup.zmultiples_le.mpr
      ((Hom.mem_ker_pointMapHom_iff _ _).mpr h))
  · rw [card_ker_eq_degree, card_ker_eq_degree, hψ, degree_quotientIsogeny]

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
  (z.quotientIsogeny N).kerGeneratorEquivOfDegreeEq (z.degree_quotientIsogeny N) (NeZero.ne _)
    ⟨(z.quotientKerGenerator N).val, (z.quotientKerGenerator N).val.property, by
      rw [coe_quotientKerGenerator, addOrderOf_weierstrassPoint_one_div]⟩

/-- Evaluation uses the kernel generator equivalence after identifying the level with
the degree of the quotient isogeny. -/
theorem quotientMarking_apply (ξ : Additive (rootsOfUnity N ℂ)) :
    z.quotientMarking N ξ =
      (z.quotientIsogeny N).kerGeneratorEquiv (NeZero.ne _) (z.quotientKerGenerator N)
        ((MulEquiv.subgroupCongr (congrArg (fun n ↦ rootsOfUnity n ℂ)
          (z.degree_quotientIsogeny N).symm)).toAdditive ξ) := by
  rw [quotientMarking, kerGeneratorEquivOfDegreeEq_eq_subgroupCongr_trans,
    AddEquiv.trans_apply]

/-- The inverse marking pairs the kernel generator with the dual kernel point.
Comparing in `ℂˣ` removes the transport from the degree to the level. -/
@[simp]
theorem coe_quotientMarking_symm_apply
    (Q : (Hom.ofIsogeny (z.quotientIsogeny N).dual).pointMapHom.ker) :
    ((z.quotientMarking N).symm Q).toMul.val =
      ((z.quotientIsogeny N).kerWeilPairing (NeZero.ne _)
        (z.quotientKerGenerator N).val Q).toMul.val := by
  rw [quotientMarking, coe_kerGeneratorEquivOfDegreeEq_apply_symm_apply]

/-- The defining pairing equation for the quotient marking. The first argument is the
point of `1/N`, in coordinates with respect to the ordered periods `(z, 1)`. -/
@[simp]
theorem coe_quotientMarking_weilPairing
    (T : Submodule.torsionBy ℤ z.periodPair.weierstrassCurve.toAffine.Point (N : ℤ)) :
    (z.quotientMarking N (weilPairing z.periodPair.weierstrassCurve N (NeZero.ne _)
        ((z.periodPair.torsionEquivCoordinates N).symm ![0, 1]) T)).val =
      z.quotientPointHom N T := by
  rw [← pointMap_ofIsogeny_quotientIsogeny, quotientMarking]
  -- The coordinate map uses AddSubgroup.torsionBy, the underlying additive subgroup
  -- of Submodule.torsionBy ℤ in the pairing formula.
  refine kerGeneratorEquivOfDegreeEq_weilPairing _ _ _ _
    (S := (z.periodPair.torsionEquivCoordinates N).symm ![0, 1]) ?_ T
  -- Use the integer lift 1 even at level one, where the least residue of 1 is 0.
  have hR := z.periodPair.torsionEquivCoordinates_symm_intCast N 0 1
  rw [Int.cast_zero, Int.cast_one] at hR
  simp [hR]

/-- The multiplicative marking takes the standard primitive root to the class of `-z/N`. -/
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
    apply rootsOfUnity.coe_injective
    simpa using z.weilPairing_periodPair N 0 1 (-1) 0
  rw [← he, coe_quotientMarking_weilPairing, PeriodPair.torsionEquivCoordinates_symm_intCast]
  simp [neg_div]

/-- The quotient by the point of `1/N` with a point of exact order `N` obtained
by evaluating the dual kernel marking at `exp(2πi/N)`. -/
def quotientMarkingExactOrder : PointedWeierstrassCurve.exactOrder ℂ N :=
  ⟨⟨(z.quotientPeriodPair N).weierstrassCurve, (z.quotientMarking N
    (.ofMul (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity)).val⟩, by
    rw [coe_quotientMarking_exp, ← quotientPointedWeierstrassCurve_def]
    exact z.quotientPointedWeierstrassCurve_mem_exactOrder N⟩

/-- Forgetting the order proof gives the analytic quotient marked by `-z/N`. -/
@[simp]
theorem val_quotientMarkingExactOrder :
    (z.quotientMarkingExactOrder N).val = z.quotientPointedWeierstrassCurve N := by
  simp only [quotientMarkingExactOrder, coe_quotientMarking_exp,
    ← quotientPointedWeierstrassCurve_def]

/-- The change of variables `u ↦ -u/z` sends the value of the multiplicative marking at
`exp(2πi/N)` to the point of `1/N` on the standard curve at `-1/(Nz)`. -/
@[simp]
theorem frickeVariableChange_smul_quotientMarkingExactOrder :
    z.frickeVariableChange • z.quotientMarkingExactOrder N =
      ⟨(frickeGL ℝ N • z).pointedWeierstrassCurve N,
        (frickeGL ℝ N • z).pointedWeierstrassCurve_mem_exactOrder⟩ := by
  apply Subtype.ext
  simp

end UpperHalfPlane
