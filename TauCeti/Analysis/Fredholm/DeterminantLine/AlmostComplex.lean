/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.CompactPerturbation
public import TauCeti.Analysis.Fredholm.DeterminantLine.Naturality
public import TauCeti.Analysis.Fredholm.Pi
public import TauCeti.Analysis.Normed.Operator.Compact.Pi
public import TauCeti.Geometry.Symplectic.AlmostComplex.Pi
public import TauCeti.Geometry.Symplectic.Complex.Module.DetLine
public import TauCeti.LinearAlgebra.Determinant.Sign
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Canonical orientations for complex structures without complex norms

A real Cauchy–Riemann operator `D = D₀ + K` on Sobolev sections of a complex vector bundle is the
sum of an operator `D₀` commuting with multiplication by `i` and a compact operator `K`. The
canonical orientation of its determinant line `det (ker D) ⊗ (det (coker D))^*` is the complex
orientation of `D₀` transported along the segment `D₀ + t K`, `0 ≤ t ≤ 1`, of Fredholm operators.
For complex Banach spaces this is `ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation`.
On Sobolev spaces the natural complex structures are pointwise multiplication by `i`, which are
continuous almost complex structures of the real Banach spaces but need not be isometries of the
chosen norms, so the spaces carry no complex norm. This file constructs the canonical orientation
in that setting, for an operator `A` intertwining almost complex structures `J` and `J'`
(`TauCeti.IsComplexLinearMap`), whose determinant line carries the complex orientation
`TauCeti.IsComplexLinearMap.complexDetLineOrientation`.

* **The canonical orientation.** For a Fredholm operator `A` intertwining `J` and `J'` and an
  operator `B` with `B - A` compact, the operators `A + t (B - A)` are Fredholm, and
  `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation` is the complex orientation of `A`
  transported along them (`TauCeti.detLineOrientationTransport`) to the determinant line of `B`.
* **The sign along invertible segments.** If every `A + t (B - A)`, `0 ≤ t ≤ 1`, is bijective,
  then the canonical orientation is the orientation given by bijectivity, so its sign
  (`Module.Ray.detLineSign`) is `1`
  (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective`):
  transport along invertible operators from a complex-linear operator carries its complex
  orientation to the orientation given by invertibility
  (`TauCeti.detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine`).
* **Families and independence of the reference.** When `J` is continuous, as multiplication by
  `i` on Sobolev sections is, the complex module structures of `J` and `J'` make the operators
  intertwining them complex linear, and the canonical orientation of `B` built from `A` is
  `ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation` of the splitting
  `B = A + (B - A)`. So the complex-module results apply: orientation transport along a path of
  operators intertwining `J` and `J'` carries complex orientations to complex orientations
  (`TauCeti.IsComplexLinearMap.detLineOrientationTransport_complexDetLineOrientation`, from
  `TauCeti.detLineOrientationTransport_complexDetLineOrientation`), orientation transport along a
  path `B` of compact perturbations of such operators `A` carries canonical orientations to
  canonical orientations
  (`TauCeti.IsComplexLinearMap.detLineOrientationTransport_canonicalDetLineOrientation`, from
  `TauCeti.detLineOrientationTransport_canonicalDetLineOrientation`), and the canonical
  orientation of `B` does not depend on the choice of the reference `A`
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`, from
  `ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation_congr`). So the determinant sign of
  a real Cauchy–Riemann operator, read from any complex-linear operator differing from it by a
  compact operator, and along any path of such compact perturbations, is the same. In particular the
  sign is constant along segments of invertible compact perturbations
  (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_forall_bijective`).
* **Naturality.** Isomorphisms intertwining the almost complex structures which conjugate `A` to
  `A'` and `B` to `B'` carry the canonical orientation of `B` to that of `B'`
  (`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`), since they carry the
  complex orientation of `A` to that of `A'`
  (`TauCeti.IsComplexLinearMap.map_detLineCongr_complexDetLineOrientation`) and orientation
  transport is natural (`TauCeti.detLineOrientationTransport_map_detLineCongr`). So the canonical
  orientation of a Cauchy–Riemann operator does not depend on the trivialization in which it is
  written, and neither does its determinant sign
  (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_congr`).
* **Direct sums.** For compact perturbations `B` of `A` and `B'` of `A'`, the canonical
  orientation of `B ⊕ B'`, built from `A ⊕ A'` with the product almost complex structures
  (`TauCeti.AlmostComplexStructure.prod`), is the direct sum of the canonical orientations of `B`
  and `B'` (`LinearMap.detLineProdMapEquiv`), normalized by the sign
  `(-1) ^ (dim coker B * dim coker B')`
  (`TauCeti.IsComplexLinearMap.map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap`). The
  complex orientation of `A ⊕ A'` is the direct sum of those of `A` and `A'`
  (`TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine.detLineProdMapEquiv_symm_tmul`), and
  orientation transport commutes with direct sums
  (`TauCeti.detLineOrientationTransport_prodMap`). So determinant signs multiply
  (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_prodMap`): the determinant
  sign of the normal operator of a disjoint union of curves, which is the direct sum of the normal
  operators of its components, is the product of their signs.
* **Finite families.** For finitely many compact perturbations `B i` of operators `A i`
  intertwining almost complex structures, the determinant sign of the canonical orientation of the
  coordinatewise operator `piMap B`, built from `piMap A` with the product almost complex
  structures (`TauCeti.AlmostComplexStructure.pi`), is the product of the determinant signs of the
  canonical orientations of the `B i`
  (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_piMap`). Splitting off the
  first coordinate (`Fin.consEquivL`) conjugates the coordinatewise operator to a direct sum, and
  the canonical orientation is natural under such conjugations, so this follows from the case of
  direct sums by induction, after reindexing the family by some `Fin n`.
* **Complex modules.** On real Banach spaces with compatible complex module structures, with the
  almost complex structures of multiplication by `i`, the construction is
  `ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation`
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_ofComplexModule`).

## Main definitions

* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`: the canonical orientation of the
  determinant line of a compact perturbation `B` of `A`.

## Main results

* `TauCeti.IsComplexLinearMap.detLineOrientationTransport_eq_of_canonicalDetLineOrientation`: the
  canonical orientation as transport along any path equal to the segment.
* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_eq_units_smul`: scaling the complex
  orientation of `A` scales the canonical orientation.
* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_self`: with no compact part, the
  canonical orientation is the complex orientation.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective`: the
  canonical orientation has sign `1` along an invertible segment.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_one_of_subsingleton`: in
  particular it has sign `1` on zero spaces.
* `TauCeti.IsComplexLinearMap.detLineOrientationTransport_complexDetLineOrientation`:
  transport along operators intertwining continuous almost complex structures preserves complex
  orientations.
* `TauCeti.IsComplexLinearMap.detLineOrientationTransport_canonicalDetLineOrientation`: transport
  along compact perturbations of such operators preserves canonical orientations.
* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`: the canonical orientation does
  not depend on the complex-linear reference.
* `TauCeti.IsComplexLinearMap.map_detLineCongrOfEq_canonicalDetLineOrientation`: it is carried along
  equalities of operators.
* `TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`: the canonical
  orientation is natural under isomorphisms intertwining the almost complex structures.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_congr`: so is its
  determinant sign.
* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_ofComplexModule`: for complex module
  structures the construction is `ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation`.
* `TauCeti.IsComplexLinearMap.map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap`: the
  canonical orientation of a direct sum is the normalized direct sum of the canonical orientations.
* `TauCeti.IsComplexLinearMap.`
  `map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap_complexDetLine`: for a direct sum with
  a complex-linear operator, no sign is needed.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_prodMap`: the determinant
  sign of the canonical orientation of a direct sum is the product of the determinant signs.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_piMap`: the determinant
  sign of the canonical orientation of a finite coordinatewise operator is the product of the
  determinant signs.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.1 and Appendix A.2 (orientations of determinant
  lines through the complex-linear part).
-/

public section

noncomputable section

open Set Module

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F} {A B : E →L[ℝ] F}

namespace IsComplexLinearMap

/-- **Transport from a map intertwining almost complex structures along invertible
operators.** Let `T` be a path of invertible operators, continuous between `a` and `b`, whose
operator `T a` is a map `G` intertwining `J` and `J'`. Orientation transport carries the complex
orientation of `G`, that of any nonzero complex positive element `z` of its determinant line, to
the orientation of the determinant line of `T b` given by invertibility. This is
`TauCeti.detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine` for
the complex-linear map `TauCeti.IsComplexLinearMap.toComplexLinearMap` underlying `G`. -/
theorem detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine
    {T : ℝ → E →L[ℝ] F} {a b : ℝ} (hT : ContinuousOn T (uIcc a b))
    (hinv : ∀ t ∈ uIcc a b, (T t).IsInvertible) {G : E →ₗ[ℝ] F} {hG : IsComplexLinearMap J J' G}
    (hGT : G = T a) {z : G.detLine} (hz : hG.IsComplexPositiveDetLine z) (hz0 : z ≠ 0) :
    detLineOrientationTransport a b hT (fun t ht ↦ (hinv t ht).isFredholm)
        (rayOfNeZero ℝ (LinearMap.detLineCongrOfEq hGT z) ((LinearEquiv.map_ne_zero_iff _).2 hz0)) =
      rayOfNeZero ℝ ((LinearMap.detLineEquivOfBijective
        (hinv b right_mem_uIcc).bijective).symm 1) (by simp) := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  -- By definition, `G` is the real map underlying the complex-linear map of `hG`, and the complex
  -- positive elements of its determinant line are those of that complex-linear map.
  exact TauCeti.detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine
    hT hinv (f := hG.toComplexLinearMap) hGT ((hG.isComplexPositiveDetLine_iff z).1 hz)

end IsComplexLinearMap

/-- The **canonical orientation** of the determinant line of an operator `B` which differs by a
compact operator from a Fredholm operator `A` intertwining almost complex structures `J` and `J'`:
the complex orientation of `A` (`TauCeti.IsComplexLinearMap.complexDetLineOrientation`)
transported along the segment of Fredholm operators `A + t (B - A)`, `0 ≤ t ≤ 1`
(`TauCeti.detLineOrientationTransport`). For complex Banach spaces this is the construction of
`ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation`. -/
def IsComplexLinearMap.canonicalDetLineOrientation (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F))
    (hAF : A.IsFredholm) (hK : IsCompactOperator ⇑(B - A)) :
    Module.Ray ℝ (B : E →ₗ[ℝ] F).detLine :=
  have := hAF.finite_ker
  have := hAF.finite_coker
  Module.Ray.map (LinearMap.detLineCongrOfEq (by rw [one_smul, add_sub_cancel]))
    (detLineOrientationTransport (T := fun t : ℝ ↦ A + t • (B - A)) 0 1
      (Continuous.continuousOn (by fun_prop))
      (fun t _ ↦ hAF.add_of_isCompactOperator (by simpa using hK.smul t))
      (Module.Ray.map (LinearMap.detLineCongrOfEq (by rw [zero_smul, add_zero]))
        hA.complexDetLineOrientation))

/-- The defining formula of `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`: the complex
orientation of `A`, carried to the determinant line of `A + 0 (B - A)`, transported along
`t ↦ A + t (B - A)` from `0` to `1`, and carried from `A + 1 (B - A)` to `B`. -/
theorem IsComplexLinearMap.canonicalDetLineOrientation_def
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) [FiniteDimensional ℝ (LinearMap.ker (A : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (A : E →ₗ[ℝ] F))] :
    hA.canonicalDetLineOrientation hAF hK =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by rw [one_smul, add_sub_cancel]))
        (detLineOrientationTransport (T := fun t : ℝ ↦ A + t • (B - A)) 0 1
          (Continuous.continuousOn (by fun_prop))
          (fun t _ ↦ hAF.add_of_isCompactOperator (by simpa using hK.smul t))
          (Module.Ray.map (LinearMap.detLineCongrOfEq (by rw [zero_smul, add_zero]))
            hA.complexDetLineOrientation)) := by
  rw [canonicalDetLineOrientation]

/-- **Scaling the complex orientation scales the canonical orientation.** If the complex
orientation of `A` for `J`, `J'` is `u` times its complex orientation for other almost complex
structures `K`, `K'`, then the canonical orientation of `B` built from the first is `u` times that
built from the second: transport along the segment from `A` to `B` commutes with scaling. -/
theorem IsComplexLinearMap.canonicalDetLineOrientation_eq_units_smul
    {K : AlmostComplexStructure E} {K' : AlmostComplexStructure F}
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAK : IsComplexLinearMap K K' (A : E →ₗ[ℝ] F))
    (hAF : A.IsFredholm) (hK : IsCompactOperator ⇑(B - A))
    [FiniteDimensional ℝ (LinearMap.ker (A : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (A : E →ₗ[ℝ] F))] {u : ℝˣ}
    (h : hA.complexDetLineOrientation = u • hAK.complexDetLineOrientation) :
    hA.canonicalDetLineOrientation hAF hK = u • hAK.canonicalDetLineOrientation hAF hK := by
  rw [canonicalDetLineOrientation_def, canonicalDetLineOrientation_def, h,
    Module.Ray.map_units_smul, detLineOrientationTransport_units_smul, Module.Ray.map_units_smul]

/-- The canonical orientation of `B` is the complex orientation of `A` transported along any path
`P` which is pointwise equal to the segment `t ↦ A + t (B - A)`. -/
theorem IsComplexLinearMap.canonicalDetLineOrientation_eq_map
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) [FiniteDimensional ℝ (LinearMap.ker (A : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (A : E →ₗ[ℝ] F))] {P : ℝ → E →L[ℝ] F}
    (hP : ∀ t, P t = A + t • (B - A)) (hPc : ContinuousOn P (uIcc 0 1))
    (hPF : ∀ t ∈ uIcc (0 : ℝ) 1, (P t).IsFredholm) :
    hA.canonicalDetLineOrientation hAF hK =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by rw [hP, one_smul, add_sub_cancel]))
        (detLineOrientationTransport 0 1 hPc hPF
          (Module.Ray.map (LinearMap.detLineCongrOfEq (by rw [hP, zero_smul, add_zero]))
            hA.complexDetLineOrientation)) := by
  obtain rfl : P = fun t ↦ A + t • (B - A) := funext hP
  exact hA.canonicalDetLineOrientation_def hAF hK

/-- **The canonical orientation as a transport.** Let `P` be a path pointwise equal to the segment
`A + t (B - A)`, and `x` a vector of the canonical orientation of the determinant line of `B`.
Transport along `P` carries the orientation of a complex positive element `y` of the determinant
line of `A`, read at `P 0`, to that of `x`, read at `P 1`. -/
theorem IsComplexLinearMap.detLineOrientationTransport_eq_of_canonicalDetLineOrientation
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) {P : ℝ → E →L[ℝ] F} (hP : ∀ t, P t = A + t • (B - A))
    (hPc : ContinuousOn P (uIcc 0 1)) (hPF : ∀ t ∈ uIcc (0 : ℝ) 1, (P t).IsFredholm)
    {y : (A : E →ₗ[ℝ] F).detLine} (hy : hA.IsComplexPositiveDetLine y) (hy0 : y ≠ 0)
    {x : (B : E →ₗ[ℝ] F).detLine} (hx : x ≠ 0)
    (hox : rayOfNeZero ℝ x hx = hA.canonicalDetLineOrientation hAF hK)
    (h0 : (A : E →ₗ[ℝ] F) = P 0) (h1 : (B : E →ₗ[ℝ] F) = P 1) :
    detLineOrientationTransport 0 1 hPc hPF
        (rayOfNeZero ℝ (LinearMap.detLineCongrOfEq h0 y) ((LinearEquiv.map_ne_zero_iff _).2 hy0)) =
      rayOfNeZero ℝ (LinearMap.detLineCongrOfEq h1 x) ((LinearEquiv.map_ne_zero_iff _).2 hx) := by
  have := hAF.finite_ker
  have := hAF.finite_coker
  rw [hA.canonicalDetLineOrientation_eq_map hAF hK hP hPc hPF,
    hA.complexDetLineOrientation_eq hy hy0, Module.Ray.map_apply] at hox
  -- Read both sides back at `B`.
  apply (Module.Ray.map (LinearMap.detLineCongrOfEq h1.symm)).injective
  rw [← hox, Module.Ray.map_apply]
  simp only [LinearMap.detLineCongrOfEq_apply_detLineCongrOfEq]

/-- The canonical orientation of `A` itself, with no compact part, is its complex orientation. -/
theorem IsComplexLinearMap.canonicalDetLineOrientation_self
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(A - A)) [FiniteDimensional ℝ (LinearMap.ker (A : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (A : E →ₗ[ℝ] F))] :
    hA.canonicalDetLineOrientation hAF hK = hA.complexDetLineOrientation := by
  -- Along the constant path at `A`, transport is the identity.
  calc _ = _ := hA.canonicalDetLineOrientation_eq_map hAF hK (P := fun _ ↦ A)
        (fun t ↦ by rw [sub_self, smul_zero, add_zero]) continuousOn_const (fun _ _ ↦ hAF)
    _ = _ := congrArg _ (congrFun (detLineOrientationTransport_const hAF 0 1) _)
    _ = _ := LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq _ _ _
    _ = _ := by simp only [LinearMap.detLineCongrOfEq_rfl, Module.Ray.map_refl, Equiv.refl_apply]

/-- **The canonical orientation along an invertible segment.** If every operator
`A + t (B - A)`, `0 ≤ t ≤ 1`, is bijective, the canonical orientation of the determinant line of
`B` is the orientation given by bijectivity, so its sign is `1`: transport along invertible
operators carries the complex orientation of `A` to the orientation given by invertibility. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective ⇑(A + t • (B - A))) :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign = 1 := by
  have := hAF.finite_ker
  have := hAF.finite_coker
  have hinv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : (A + t • (B - A)).IsInvertible :=
    ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.2
      ⟨hAF.add_of_isCompactOperator (by simpa using hK.smul t),
        hb t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)⟩
  -- The complex orientation of `A` is that of a complex positive element `z`.
  obtain ⟨z, hz, hz0⟩ := hA.exists_isComplexPositiveDetLine
  have hb₁ : Function.Bijective ⇑B := by
    simpa using (hinv 1 right_mem_uIcc).bijective
  rw [canonicalDetLineOrientation_def, hA.complexDetLineOrientation_eq hz hz0,
    Module.Ray.map_apply,
    detLineOrientationTransport_rayOfNeZero_detLineCongrOfEq_of_isComplexPositiveDetLine
      (Continuous.continuousOn (by fun_prop)) hinv _ hz hz0,
    Module.Ray.map_apply, Module.Ray.detLineSign_rayOfNeZero hb₁,
    LinearMap.detLineEquivOfBijective_detLineCongrOfEq, LinearEquiv.apply_symm_apply, sign_one]

/-- **On zero spaces the canonical orientation has determinant sign `1`.** Every operator between
zero spaces is bijective, so this is
`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective`. This is
the sign of the coordinatewise operator of an empty family. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_one_of_subsingleton
    [Subsingleton E] [Subsingleton F] (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F))
    (hAF : A.IsFredholm) (hK : IsCompactOperator ⇑(B - A)) :
    (hA.canonicalDetLineOrientation hAF hK).detLineSign = 1 :=
  hA.detLineSign_canonicalDetLineOrientation_of_forall_bijective hAF hK fun _ _ ↦
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-! ### Families and independence of the reference -/

namespace IsComplexLinearMap

omit [CompleteSpace E] [CompleteSpace F] in
/-- In the complex module structures of `J` and `J'`, the complex orientation of an operator `A`
intertwining `J` and `J'` is `ContinuousLinearMap.IsFredholm.complexDetLineOrientation` of a
complex-linear operator `S` with underlying real operator `A`, Fredholm as a real operator. -/
private theorem complexDetLineOrientation_eq_complexModule
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F))
    [FiniteDimensional ℝ (LinearMap.ker (A : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (A : E →ₗ[ℝ] F))] :
    letI := J.complexModule
    letI := J'.complexModule
    letI := J.complexModule_isScalarTower
    letI := J'.complexModule_isScalarTower
    ∀ {S : E →L[ℂ] F} (hSA : S.restrictScalars ℝ = A) (hSF : (S.restrictScalars ℝ).IsFredholm),
      hA.complexDetLineOrientation =
        Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg _ hSA))
          hSF.complexDetLineOrientation := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  intro S hSA hSF
  subst hSA
  rw [LinearMap.detLineCongrOfEq_rfl, Module.Ray.map_refl, Equiv.refl_apply]
  obtain ⟨z, hz, hz0⟩ := hA.exists_isComplexPositiveDetLine
  rw [hA.complexDetLineOrientation_eq hz hz0]
  -- The complex-linear map `hA.toComplexLinearMap` is `S` by definition.
  exact (hSF.complexDetLineOrientation_eq ((hA.isComplexPositiveDetLine_iff z).1 hz) hz0).symm

/-- In the complex module structures of `J` and `J'`, the canonical orientation of `B` built from
`A` is `ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation` of the splitting of `B` into
a complex-linear operator `S` with underlying real operator `A` and the compact operator
`B - A`. -/
private theorem canonicalDetLineOrientation_eq_complexModule
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) :
    letI := J.complexModule
    letI := J'.complexModule
    letI := J.complexModule_isScalarTower
    letI := J'.complexModule_isScalarTower
    ∀ {S : E →L[ℂ] F} (hSA : S.restrictScalars ℝ = A) (hSF : (S.restrictScalars ℝ).IsFredholm),
      hA.canonicalDetLineOrientation hAF hK =
        Module.Ray.map (LinearMap.detLineCongrOfEq (by rw [hSA, add_sub_cancel]))
          (hSF.canonicalDetLineOrientation hK) := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  intro S hSA hSF
  subst hSA
  have := hAF.finite_ker
  have := hAF.finite_coker
  -- Both are the complex orientation of `S` transported along `t ↦ S + t (B - S)`.
  rw [canonicalDetLineOrientation_def,
    ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation_def,
    LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq,
    complexDetLineOrientation_eq_complexModule hA rfl hSF, LinearMap.detLineCongrOfEq_rfl,
    Module.Ray.map_refl, Equiv.refl_apply]

/-- **Transport preserves complex orientations.** Let `J` be continuous, and let `T` be a path which
is continuous between `a` and `b` and there consists of Fredholm operators intertwining `J` and
`J'`. Orientation
transport along `T` carries the complex orientation of `T a` to the complex orientation of `T b`.
This is the almost complex counterpart of
`TauCeti.detLineOrientationTransport_complexDetLineOrientation`. -/
theorem detLineOrientationTransport_complexDetLineOrientation
    (hJ : Continuous J) {T : ℝ → E →L[ℝ] F} {a b : ℝ} (hT : ContinuousOn T (uIcc a b))
    (hF : ∀ t ∈ uIcc a b, (T t).IsFredholm)
    (hC : ∀ t ∈ uIcc a b, IsComplexLinearMap J J' (T t : E →ₗ[ℝ] F))
    [FiniteDimensional ℝ (LinearMap.ker (T a : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (T a : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (LinearMap.ker (T b : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (T b : E →ₗ[ℝ] F))] :
    detLineOrientationTransport a b hT hF (hC a left_mem_uIcc).complexDetLineOrientation =
      (hC b right_mem_uIcc).complexDetLineOrientation := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  have := J.complexModule_continuousConstSMul hJ
  -- In the complex module structures of `J` and `J'`, `T` agrees between `a` and `b` with a path
  -- `S` of complex-linear operators, along which
  -- `TauCeti.detLineOrientationTransport_complexDetLineOrientation` transports complex
  -- orientations.
  choose! S hS using fun t ht ↦ (⟨_, (hC t ht).restrictScalars_toComplexContinuousLinearMap⟩ :
    ∃ S : E →L[ℂ] F, S.restrictScalars ℝ = T t)
  have hSc : ContinuousOn (fun t ↦ (S t).restrictScalars ℝ) (uIcc a b) := hT.congr hS
  have hSF (t : ℝ) (ht : t ∈ uIcc a b) : ((S t).restrictScalars ℝ).IsFredholm :=
    (hS t ht).symm ▸ hF t ht
  rw [complexDetLineOrientation_eq_complexModule _ (hS a left_mem_uIcc) (hSF a left_mem_uIcc),
    complexDetLineOrientation_eq_complexModule _ (hS b right_mem_uIcc) (hSF b right_mem_uIcc),
    detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn hS hSc hSF,
    TauCeti.detLineOrientationTransport_complexDetLineOrientation hSc hSF]

/-- **Transport preserves canonical orientations.** Let `J` be continuous, let `A` be a path which
is continuous between `a` and `b` and there consists of Fredholm operators intertwining `J` and
`J'`, and let `B` be a
path, continuous between `a` and `b`, with `B x - A x` compact. Orientation transport along `B`
carries the canonical orientation of `B a`, built from `A a`, to the canonical orientation of
`B b`, built from `A b`. So the complex orientation of a complex-linear operator, transported to
`B b` along any path of compact perturbations of complex-linear Fredholm operators, is the
canonical orientation of `B b`. This is the almost complex counterpart of
`TauCeti.detLineOrientationTransport_canonicalDetLineOrientation`. -/
theorem detLineOrientationTransport_canonicalDetLineOrientation
    (hJ : Continuous J) {A B : ℝ → E →L[ℝ] F} {a b : ℝ} (hA : ContinuousOn A (uIcc a b))
    (hB : ContinuousOn B (uIcc a b))
    (hC : ∀ x ∈ uIcc a b, IsComplexLinearMap J J' (A x : E →ₗ[ℝ] F))
    (hAF : ∀ x ∈ uIcc a b, (A x).IsFredholm)
    (hK : ∀ x ∈ uIcc a b, IsCompactOperator ⇑(B x - A x)) :
    detLineOrientationTransport a b hB
        (fun x hx ↦ add_sub_cancel (A x) (B x) ▸ (hAF x hx).add_of_isCompactOperator (hK x hx))
        ((hC a left_mem_uIcc).canonicalDetLineOrientation (hAF a left_mem_uIcc)
          (hK a left_mem_uIcc)) =
      (hC b right_mem_uIcc).canonicalDetLineOrientation (hAF b right_mem_uIcc)
        (hK b right_mem_uIcc) := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  have := J.complexModule_continuousConstSMul hJ
  -- In the complex module structures of `J` and `J'`, `A` agrees between `a` and `b` with a path
  -- `S` of complex-linear operators, and `B = S + (B - A)` is a path of compact perturbations of
  -- it, along which `TauCeti.detLineOrientationTransport_canonicalDetLineOrientation` transports
  -- canonical orientations.
  choose! S hS using fun x hx ↦ (⟨_, (hC x hx).restrictScalars_toComplexContinuousLinearMap⟩ :
    ∃ S : E →L[ℂ] F, S.restrictScalars ℝ = A x)
  have hSc : ContinuousOn (fun x ↦ (S x).restrictScalars ℝ) (uIcc a b) := hA.congr hS
  have hSF (x : ℝ) (hx : x ∈ uIcc a b) : ((S x).restrictScalars ℝ).IsFredholm :=
    (hS x hx).symm ▸ hAF x hx
  have h := TauCeti.detLineOrientationTransport_canonicalDetLineOrientation (A := S)
    (K := fun x ↦ B x - A x) hSc (hB.sub hA) hSF hK
  -- The path `S + (B - A)` is equal to `B` between `a` and `b`.
  have h2 := detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn
    (T₁ := fun x ↦ (S x).restrictScalars ℝ + (B x - A x)) (T₂ := B)
    (fun x hx ↦ by dsimp only; rw [hS x hx, add_sub_cancel]) (hSc.add (hB.sub hA))
    (fun x hx ↦ (hSF x hx).add_of_isCompactOperator (hK x hx)) hB
    (fun x hx ↦ add_sub_cancel (A x) (B x) ▸ (hAF x hx).add_of_isCompactOperator (hK x hx))
    ((hSF a left_mem_uIcc).canonicalDetLineOrientation (hK a left_mem_uIcc))
  -- Read both canonical orientations in the complex module structures, and transport along the
  -- path `S + (B - A)` instead of `B`.
  rw [canonicalDetLineOrientation_eq_complexModule _ _ _ (hS a left_mem_uIcc)
      (hSF a left_mem_uIcc),
    canonicalDetLineOrientation_eq_complexModule _ _ _ (hS b right_mem_uIcc)
      (hSF b right_mem_uIcc), h2, h]

/-- **The canonical orientation does not depend on the complex-linear reference.** Let `J` be
continuous. If `A` and `A'` are Fredholm operators intertwining `J` and `J'` and `B - A`,
`B - A'` are compact, the canonical orientations of the determinant line of `B` built from `A` and
from `A'` agree. This is the almost complex counterpart of
`ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation_congr`. -/
theorem canonicalDetLineOrientation_congr (hJ : Continuous J)
    {A' : E →L[ℝ] F} (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hA' : IsComplexLinearMap J J' (A' : E →ₗ[ℝ] F))
    (hA'F : A'.IsFredholm) (hK' : IsCompactOperator ⇑(B - A')) :
    hA.canonicalDetLineOrientation hAF hK = hA'.canonicalDetLineOrientation hA'F hK' := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  have := J.complexModule_continuousConstSMul hJ
  -- In the complex module structures of `J` and `J'`, `A` and `A'` are complex-linear operators
  -- `S` and `S'`, and `S + (B - A) = S' + (B - A')` are two splittings of `B`, which give the
  -- same canonical orientation by
  -- `ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation_congr`.
  obtain ⟨S, hS⟩ : ∃ S : E →L[ℂ] F, S.restrictScalars ℝ = A :=
    ⟨_, hA.restrictScalars_toComplexContinuousLinearMap⟩
  obtain ⟨S', hS'⟩ : ∃ S' : E →L[ℂ] F, S'.restrictScalars ℝ = A' :=
    ⟨_, hA'.restrictScalars_toComplexContinuousLinearMap⟩
  have hSF : (S.restrictScalars ℝ).IsFredholm := hS ▸ hAF
  have hS'F : (S'.restrictScalars ℝ).IsFredholm := hS' ▸ hA'F
  rw [canonicalDetLineOrientation_eq_complexModule hA hAF hK hS hSF,
    canonicalDetLineOrientation_eq_complexModule hA' hA'F hK' hS' hS'F,
    ← hSF.canonicalDetLineOrientation_congr hK hS'F hK'
      (by rw [hS, hS', add_sub_cancel, add_sub_cancel]),
    LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq]

/-- **The determinant sign is constant along invertible segments of compact perturbations.** Let
`J` be continuous, and let `B` and `B'` be compact perturbations of a Fredholm operator `A`
intertwining `J` and `J'`. If every operator `B + t (B' - B)`, `0 ≤ t ≤ 1`, is bijective, then the
canonical orientations of the determinant lines of `B` and `B'` have the same sign. -/
theorem detLineSign_canonicalDetLineOrientation_eq_of_forall_bijective
    (hJ : Continuous J) (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hK' : IsCompactOperator ⇑(B' - A))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, Function.Bijective ⇑(B + t • (B' - B))) :
    (hA.canonicalDetLineOrientation hAF hK').detLineSign =
      (hA.canonicalDetLineOrientation hAF hK).detLineSign := by
  let P (t : ℝ) : E →L[ℝ] F := B + t • (B' - B)
  have hPK (t : ℝ) : IsCompactOperator ⇑(P t - A) := by
    have h : P t - A = (B - A) + t • ((B' - A) - (B - A)) := by
      rw [sub_sub_sub_cancel_right, sub_add_eq_add_sub]
    rw [h]
    exact hK.add ((hK'.sub hK).smul t)
  -- The sign only depends on the operator, so it can be read at the ends of the path `P`.
  have hP {T T' : E →L[ℝ] F} (h : T = T') (hT : IsCompactOperator ⇑(T - A))
      (hT' : IsCompactOperator ⇑(T' - A)) :
      (hA.canonicalDetLineOrientation hAF hT).detLineSign =
        (hA.canonicalDetLineOrientation hAF hT').detLineSign := by
    subst h
    rfl
  rw [hP (show B' = P 1 by simp [P]) hK' (hPK 1), hP (show B = P 0 by simp [P]) hK (hPK 0),
    ← detLineOrientationTransport_canonicalDetLineOrientation hJ (A := fun _ ↦ A) (B := P)
      continuousOn_const (Continuous.continuousOn (by fun_prop)) (fun _ _ ↦ hA) (fun _ _ ↦ hAF)
      (fun t _ ↦ hPK t)]
  exact detLineSign_detLineOrientationTransport _ _
    (fun t ht ↦ hb t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)) _

end IsComplexLinearMap

/-! ### Naturality -/

section Congr

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {J₁ : AlmostComplexStructure E'} {J₁' : AlmostComplexStructure F'} {A' B' : E' →L[ℝ] F'}

/-- The canonical orientation of `B` is carried to that of `B'` along an equality `B = B'`. -/
theorem IsComplexLinearMap.map_detLineCongrOfEq_canonicalDetLineOrientation
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm) {B₁ : E →L[ℝ] F}
    (hK : IsCompactOperator ⇑(B - A)) (hK₁ : IsCompactOperator ⇑(B₁ - A)) (h : B = B₁) :
    Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg _ h))
        (hA.canonicalDetLineOrientation hAF hK) =
      hA.canonicalDetLineOrientation hAF hK₁ := by
  subst h
  rw [LinearMap.detLineCongrOfEq_rfl, Module.Ray.map_refl, Equiv.refl_apply]

/-- **The canonical orientation is natural.** Let `e₁` and `e₂` be isomorphisms intertwining the
almost complex structures, which conjugate a complex-linear Fredholm operator `A` to `A'` and its
compact perturbation `B` to `B'`: `A' ∘ e₁ = e₂ ∘ A` and `B' ∘ e₁ = e₂ ∘ B`. Then the transport of
determinant lines along `B' ∘ e₁ = e₂ ∘ B` (`LinearMap.detLineCongr`) carries the canonical
orientation of `B` to that of `B'`. The isomorphisms carry the complex orientation of `A` to that
of `A'` (`TauCeti.IsComplexLinearMap.map_detLineCongr_complexDetLineOrientation`) and conjugate
the two segments of Fredholm operators, along which orientation transport is natural
(`TauCeti.detLineOrientationTransport_map_detLineCongr`). -/
theorem IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hA' : IsComplexLinearMap J₁ J₁' (A' : E' →ₗ[ℝ] F'))
    (hA'F : A'.IsFredholm) (hK' : IsCompactOperator ⇑(B' - A')) (e₁ : E ≃L[ℝ] E')
    (e₂ : F ≃L[ℝ] F') (he₁ : ∀ x, e₁ (J x) = J₁ (e₁ x)) (he₂ : ∀ y, e₂ (J' y) = J₁' (e₂ y))
    (hAe : A' ∘L (e₁ : E →L[ℝ] E') = (e₂ : F →L[ℝ] F') ∘L A)
    (hBe : B' ∘L (e₁ : E →L[ℝ] E') = (e₂ : F →L[ℝ] F') ∘L B) :
    Module.Ray.map ((B : E →ₗ[ℝ] F).detLineCongr e₁.toLinearEquiv e₂.toLinearEquiv
        (LinearMap.ext fun x ↦ DFunLike.congr_fun hBe x))
        (hA.canonicalDetLineOrientation hAF hK) =
      hA'.canonicalDetLineOrientation hA'F hK' := by
  have := hAF.finite_ker
  have := hAF.finite_coker
  have := hA'F.finite_ker
  have := hA'F.finite_coker
  -- The segments from `A` to `B` and from `A'` to `B'` are conjugate at every time.
  have hS (t : ℝ) : ((A' + t • (B' - A') : E' →L[ℝ] F') : E' →ₗ[ℝ] F') ∘ₗ
      e₁.toLinearEquiv.toLinearMap =
        e₂.toLinearEquiv.toLinearMap ∘ₗ ((A + t • (B - A) : E →L[ℝ] F) : E →ₗ[ℝ] F) :=
    LinearMap.ext fun x ↦ DFunLike.congr_fun
      (ContinuousLinearMap.add_smul_comp_eq_comp_add_smul (K := B - A) (K' := B' - A')
        (e₁ : E →L[ℝ] E') (e₂ : F →L[ℝ] F') hAe (by rwa [add_sub_cancel, add_sub_cancel]) t) x
  have hAe' : (A' : E' →ₗ[ℝ] F') ∘ₗ e₁.toLinearEquiv.toLinearMap =
      e₂.toLinearEquiv.toLinearMap ∘ₗ (A : E →ₗ[ℝ] F) :=
    LinearMap.ext fun x ↦ DFunLike.congr_fun hAe x
  have hT : Continuous fun t : ℝ ↦ A + t • (B - A) := by fun_prop
  have hT' : Continuous fun t : ℝ ↦ A' + t • (B' - A') := by fun_prop
  -- Unfold both canonical orientations, carry the complex orientation of `A` to that of `A'`,
  -- and compare the transports along the two segments by naturality.
  rw [canonicalDetLineOrientation_def, canonicalDetLineOrientation_def,
    ← IsComplexLinearMap.map_detLineCongr_complexDetLineOrientation _ _ hAe' hA hA' he₁ he₂,
    LinearMap.map_detLineCongrOfEq_map_detLineCongr
      (f' := ((A + (0 : ℝ) • (B - A) : E →L[ℝ] F) : E →ₗ[ℝ] F))
      (by rw [zero_smul, add_zero]) _ _ _ _ (hS 0),
    detLineOrientationTransport_map_detLineCongr (T := fun t : ℝ ↦ A + t • (B - A))
      (S := fun t : ℝ ↦ A' + t • (B' - A')) (e₁ := fun _ ↦ e₁) (e₂ := fun _ ↦ e₂)
      hT.continuousOn (fun t _ ↦ hAF.add_of_isCompactOperator (by simpa using hK.smul t))
      hT'.continuousOn (fun t _ ↦ hA'F.add_of_isCompactOperator (by simpa using hK'.smul t))
      continuousOn_const continuousOn_const hS]
  exact (LinearMap.map_detLineCongrOfEq_map_detLineCongr _ _ _ _ _ _ _).symm

/-- **The determinant sign of the canonical orientation is natural.** Isomorphisms `e₁` and `e₂`
intertwining the almost complex structures, which conjugate a complex-linear Fredholm operator `A`
to `A'` and its compact perturbation `B` to `B'`, leave the determinant sign
(`Module.Ray.detLineSign`) of the canonical orientation unchanged, since they carry one canonical
orientation to the other
(`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`). -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_congr
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hA' : IsComplexLinearMap J₁ J₁' (A' : E' →ₗ[ℝ] F'))
    (hA'F : A'.IsFredholm) (hK' : IsCompactOperator ⇑(B' - A')) (e₁ : E ≃L[ℝ] E')
    (e₂ : F ≃L[ℝ] F') (he₁ : ∀ x, e₁ (J x) = J₁ (e₁ x)) (he₂ : ∀ y, e₂ (J' y) = J₁' (e₂ y))
    (hAe : A' ∘L (e₁ : E →L[ℝ] E') = (e₂ : F →L[ℝ] F') ∘L A)
    (hBe : B' ∘L (e₁ : E →L[ℝ] E') = (e₂ : F →L[ℝ] F') ∘L B) :
    (hA'.canonicalDetLineOrientation hA'F hK').detLineSign =
      (hA.canonicalDetLineOrientation hAF hK).detLineSign := by
  rw [← hA.map_detLineCongr_canonicalDetLineOrientation hAF hK hA' hA'F hK' e₁ e₂ he₁ he₂ hAe hBe,
    Module.Ray.detLineSign_map_detLineCongr]

end Congr

/-! ### Direct sums -/

section DirectSum

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {J₁ : AlmostComplexStructure E'} {J₁' : AlmostComplexStructure F'} {A' B' : E' →L[ℝ] F'}

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F'] in
/-- For `T = T₁` and `S = S₁`, the identification of the determinant lines of `T ⊕ S` and
`T₁ ⊕ S₁` carries the orientation of the normalized direct sum of `x` and `y` to that of the
normalized direct sum of their identifications. -/
private theorem map_detLineCongrOfEq_rayOfNeZero_prodMap {T T₁ : E →L[ℝ] F} {S S₁ : E' →L[ℝ] F'}
    [FiniteDimensional ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (LinearMap.ker (S : E' →ₗ[ℝ] F'))]
    [FiniteDimensional ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F'))]
    [FiniteDimensional ℝ (LinearMap.ker (T₁ : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (T₁ : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (LinearMap.ker (S₁ : E' →ₗ[ℝ] F'))]
    [FiniteDimensional ℝ (F' ⧸ LinearMap.range (S₁ : E' →ₗ[ℝ] F'))]
    (h : (T : E →ₗ[ℝ] F) = T₁) (h' : (S : E' →ₗ[ℝ] F') = S₁)
    (hTS : ((T.prodMap S : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F') = T₁.prodMap S₁)
    {x : (T : E →ₗ[ℝ] F).detLine} {y : (S : E' →ₗ[ℝ] F').detLine} (hx : x ≠ 0) (hy : y ≠ 0) :
    Module.Ray.map (LinearMap.detLineCongrOfEq hTS)
        (rayOfNeZero ℝ ((-1 : ℝ) ^ (finrank ℝ (F ⧸ T.range) * finrank ℝ (F' ⧸ S.range)) •
          ((LinearMap.detLineProdMapEquiv (T : E →ₗ[ℝ] F) (S : E' →ₗ[ℝ] F')).symm (x ⊗ₜ y) :
            (T.prodMap S : E × E' →ₗ[ℝ] F × F').detLine))
          (LinearMap.neg_one_pow_smul_detLineProdMapEquiv_symm_tmul_ne_zero _ _ _ hx hy)) =
      rayOfNeZero ℝ ((-1 : ℝ) ^ (finrank ℝ (F ⧸ T₁.range) * finrank ℝ (F' ⧸ S₁.range)) •
          ((LinearMap.detLineProdMapEquiv (T₁ : E →ₗ[ℝ] F) (S₁ : E' →ₗ[ℝ] F')).symm
            (LinearMap.detLineCongrOfEq h x ⊗ₜ LinearMap.detLineCongrOfEq h' y) :
            (T₁.prodMap S₁ : E × E' →ₗ[ℝ] F × F').detLine))
        (LinearMap.neg_one_pow_smul_detLineProdMapEquiv_symm_tmul_ne_zero _ _ _
          ((LinearEquiv.map_ne_zero_iff _).2 hx) ((LinearEquiv.map_ne_zero_iff _).2 hy)) := by
  refine (Module.Ray.map_apply _ _ _).trans ?_
  congr 1
  -- `LinearMap.detLineCongrOfEq hTS` and `LinearMap.detLineCongrOfEq (congrArg₂ _ h h')` agree by
  -- proof irrelevance, since `↑(T.prodMap S)` is `(↑T).prodMap ↑S` by definition
  -- (`ContinuousLinearMap.coe_prodMap` is proved by `rfl`).
  exact LinearMap.detLineCongrOfEq_neg_one_pow_smul_detLineProdMapEquiv_symm_tmul h h' x y

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F'] in
/-- For `T₁ = T` and `S₁ = S`, the identification of the determinant lines of `T ⊕ S` and
`T₁ ⊕ S₁`, read on the determinant line of `(T₁ : E →ₗ[ℝ] F).prodMap S₁`, carries the orientation
of the normalized direct sum of the identifications of `x` and `y` to that of the normalized
direct sum of `x` and `y`. -/
private theorem map_detLineCongrOfEq_rayOfNeZero_prodMap_coe {T T₁ : E →L[ℝ] F}
    {S S₁ : E' →L[ℝ] F'} [FiniteDimensional ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (LinearMap.ker (S : E' →ₗ[ℝ] F'))]
    [FiniteDimensional ℝ (F' ⧸ LinearMap.range (S : E' →ₗ[ℝ] F'))]
    [FiniteDimensional ℝ (LinearMap.ker (T₁ : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (T₁ : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (LinearMap.ker (S₁ : E' →ₗ[ℝ] F'))]
    [FiniteDimensional ℝ (F' ⧸ LinearMap.range (S₁ : E' →ₗ[ℝ] F'))]
    (h : (T₁ : E →ₗ[ℝ] F) = T) (h' : (S₁ : E' →ₗ[ℝ] F') = S) (hTS : T.prodMap S = T₁.prodMap S₁)
    {x : (T₁ : E →ₗ[ℝ] F).detLine} {y : (S₁ : E' →ₗ[ℝ] F').detLine} (hx : x ≠ 0) (hy : y ≠ 0) :
    Module.Ray.map (LinearMap.detLineCongrOfEq
        ((congrArg ((↑) : (E × E' →L[ℝ] F × F') → E × E' →ₗ[ℝ] F × F') hTS).trans
          (ContinuousLinearMap.coe_prodMap T₁ S₁)))
        (rayOfNeZero ℝ ((-1 : ℝ) ^ (finrank ℝ (F ⧸ T.range) * finrank ℝ (F' ⧸ S.range)) •
          ((LinearMap.detLineProdMapEquiv (T : E →ₗ[ℝ] F) (S : E' →ₗ[ℝ] F')).symm
            (LinearMap.detLineCongrOfEq h x ⊗ₜ LinearMap.detLineCongrOfEq h' y) :
            (T.prodMap S : E × E' →ₗ[ℝ] F × F').detLine))
          (LinearMap.neg_one_pow_smul_detLineProdMapEquiv_symm_tmul_ne_zero _ _ _
            ((LinearEquiv.map_ne_zero_iff _).2 hx) ((LinearEquiv.map_ne_zero_iff _).2 hy))) =
      rayOfNeZero ℝ ((-1 : ℝ) ^ (finrank ℝ (F ⧸ LinearMap.range (T₁ : E →ₗ[ℝ] F)) *
          finrank ℝ (F' ⧸ LinearMap.range (S₁ : E' →ₗ[ℝ] F'))) •
        (LinearMap.detLineProdMapEquiv (T₁ : E →ₗ[ℝ] F) (S₁ : E' →ₗ[ℝ] F')).symm (x ⊗ₜ y))
        (LinearMap.neg_one_pow_smul_detLineProdMapEquiv_symm_tmul_ne_zero _ _ _ hx hy) := by
  have e := map_detLineCongrOfEq_rayOfNeZero_prodMap h.symm h'.symm
    (congrArg ((↑) : (E × E' →L[ℝ] F × F') → E × E' →ₗ[ℝ] F × F') hTS)
    ((LinearEquiv.map_ne_zero_iff (LinearMap.detLineCongrOfEq h)).2 hx)
    ((LinearEquiv.map_ne_zero_iff (LinearMap.detLineCongrOfEq h')).2 hy)
  simp only [LinearMap.detLineCongrOfEq_apply_detLineCongrOfEq] at e
  -- `e` is the claim: `↑(T₁.prodMap S₁)` is `(↑T₁).prodMap ↑S₁` by definition
  -- (`ContinuousLinearMap.coe_prodMap` is proved by `rfl`), and the two proofs passed to
  -- `LinearMap.detLineCongrOfEq` agree by proof irrelevance.
  exact e

/-- The segment `t ↦ A + t (B - A)` of Fredholm operators, as a function given only through its
values. Keeping it opaque avoids unfolding it when determinant lines of its values are compared. -/
private theorem exists_segment (hAF : A.IsFredholm) (hK : IsCompactOperator ⇑(B - A)) :
    ∃ P : ℝ → E →L[ℝ] F, (∀ t, P t = A + t • (B - A)) ∧ ContinuousOn P (uIcc 0 1) ∧
      ∀ t ∈ uIcc (0 : ℝ) 1, (P t).IsFredholm :=
  ⟨_, fun _ ↦ rfl, (by fun_prop : Continuous fun t : ℝ ↦ A + t • (B - A)).continuousOn,
    fun t _ ↦ hAF.add_of_isCompactOperator (by simpa using hK.smul t)⟩

/-- **Canonical orientations of direct sums.** Let `A` and `A'` be Fredholm operators intertwining
almost complex structures, and `B`, `B'` operators with `B - A` and `B' - A'` compact. If `u` and
`u'` lie in the canonical orientations of the determinant lines of `B` and `B'`, built from `A` and
`A'`, then the canonical orientation of `B ⊕ B'`, built from `A ⊕ A'` with the product almost
complex structures, is that of the direct sum of `u` and `u'`
(`LinearMap.detLineProdMapEquiv`), normalized by the sign
`(-1) ^ (dim coker B * dim coker B')` of `TauCeti.detLineOrientationTransport_prodMap`. It is
read on the determinant line of `(B : E →ₗ[ℝ] F).prodMap B'` through
`ContinuousLinearMap.coe_prodMap`. -/
theorem IsComplexLinearMap.map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hA' : IsComplexLinearMap J₁ J₁' (A' : E' →ₗ[ℝ] F'))
    (hA'F : A'.IsFredholm) (hK' : IsCompactOperator ⇑(B' - A'))
    [FiniteDimensional ℝ (LinearMap.ker (B : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (B : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (LinearMap.ker (B' : E' →ₗ[ℝ] F'))]
    [FiniteDimensional ℝ (F' ⧸ LinearMap.range (B' : E' →ₗ[ℝ] F'))]
    {u : (B : E →ₗ[ℝ] F).detLine} {u' : (B' : E' →ₗ[ℝ] F').detLine} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (hou : rayOfNeZero ℝ u hu = hA.canonicalDetLineOrientation hAF hK)
    (hou' : rayOfNeZero ℝ u' hu' = hA'.canonicalDetLineOrientation hA'F hK') :
    Module.Ray.map (LinearMap.detLineCongrOfEq (ContinuousLinearMap.coe_prodMap B B'))
        ((hA.prodMap hA').canonicalDetLineOrientation (hAF.prodMap hA'F)
          (hK.prodMap_sub_prodMap hK')) =
      rayOfNeZero ℝ ((-1 : ℝ) ^ (finrank ℝ (F ⧸ LinearMap.range (B : E →ₗ[ℝ] F)) *
          finrank ℝ (F' ⧸ LinearMap.range (B' : E' →ₗ[ℝ] F'))) •
        (LinearMap.detLineProdMapEquiv (B : E →ₗ[ℝ] F) (B' : E' →ₗ[ℝ] F')).symm (u ⊗ₜ u'))
        (LinearMap.neg_one_pow_smul_detLineProdMapEquiv_symm_tmul_ne_zero _ _ _ hu hu') := by
  -- Transport along the segments `P` from `A` to `B` and `P'` from `A'` to `B'` carries complex
  -- positive elements `z` and `z'` of the determinant lines of `A` and `A'` to `u` and `u'`, so
  -- transport along `P ⊕ P'` carries the normalized direct sum of `z` and `z'` to that of `u` and
  -- `u'` (`hsplit`). The complex orientation of `A ⊕ A'` is the direct sum of `z` and `z'`
  -- (`hstart`), and the canonical orientation of `B ⊕ B'` is its transport along `P ⊕ P'`.
  obtain ⟨_, _⟩ := And.intro hAF.finite_ker hAF.finite_coker
  obtain ⟨_, _⟩ := And.intro hA'F.finite_ker hA'F.finite_coker
  obtain ⟨_, _⟩ := And.intro (hAF.prodMap hA'F).finite_ker (hAF.prodMap hA'F).finite_coker
  obtain ⟨P, hP, hPc, hPF⟩ := exists_segment hAF hK
  obtain ⟨P', hP', hP'c, hP'F⟩ := exists_segment hA'F hK'
  obtain ⟨_, _⟩ := And.intro (hPF 0 left_mem_uIcc).finite_ker (hPF 0 left_mem_uIcc).finite_coker
  obtain ⟨_, _⟩ := And.intro (hP'F 0 left_mem_uIcc).finite_ker (hP'F 0 left_mem_uIcc).finite_coker
  obtain ⟨_, _⟩ := And.intro (hPF 1 right_mem_uIcc).finite_ker (hPF 1 right_mem_uIcc).finite_coker
  obtain ⟨_, _⟩ :=
    And.intro (hP'F 1 right_mem_uIcc).finite_ker (hP'F 1 right_mem_uIcc).finite_coker
  have hQ₀ : A.prodMap A' = (P 0).prodMap (P' 0) := by
    rw [hP, hP', zero_smul, add_zero, zero_smul, add_zero]
  have hQ₁ : (P 1).prodMap (P' 1) = B.prodMap B' := by
    rw [hP, hP', one_smul, add_sub_cancel, one_smul, add_sub_cancel]
  have hQ (t : ℝ) : (P t).prodMap (P' t) = A.prodMap A' + t • (B.prodMap B' - A.prodMap A') := by
    ext <;> simp [hP, hP']
  obtain ⟨z, hz, hz0⟩ := hA.exists_isComplexPositiveDetLine
  obtain ⟨z', hz', hz0'⟩ := hA'.exists_isComplexPositiveDetLine
  have h₀ : (A : E →ₗ[ℝ] F) = P 0 := by rw [hP, zero_smul, add_zero]
  have h₀' : (A' : E' →ₗ[ℝ] F') = P' 0 := by rw [hP', zero_smul, add_zero]
  have h₁ : (B : E →ₗ[ℝ] F) = P 1 := by rw [hP, one_smul, add_sub_cancel]
  have h₁' : (B' : E' →ₗ[ℝ] F') = P' 1 := by rw [hP', one_smul, add_sub_cancel]
  have hsplit := detLineOrientationTransport_prodMap hPc hP'c hPF hP'F
    ((LinearEquiv.map_ne_zero_iff _).2 hz0) ((LinearEquiv.map_ne_zero_iff _).2 hz0')
    ((LinearEquiv.map_ne_zero_iff _).2 hu) ((LinearEquiv.map_ne_zero_iff _).2 hu')
    (hA.detLineOrientationTransport_eq_of_canonicalDetLineOrientation hAF hK hP hPc hPF hz hz0
      hu hou h₀ h₁)
    (hA'.detLineOrientationTransport_eq_of_canonicalDetLineOrientation hA'F hK' hP' hP'c hP'F hz'
      hz0' hu' hou' h₀' h₁')
  -- The complex orientation of `A ⊕ A'` is that of the direct sum of `z` and `z'`, whose
  -- normalizing sign is `1` since the cokernel of `A` is complex. Read at `P 0 ⊕ P' 0`, it is
  -- where `hsplit` starts.
  have hstart := map_detLineCongrOfEq_rayOfNeZero_prodMap h₀ h₀'
    (congrArg ((↑) : (E × E' →L[ℝ] F × F') → E × E' →ₗ[ℝ] F × F') hQ₀) hz0 hz0'
  simp only [(hA.even_finrank_quotient_range.mul_right _).neg_one_pow, one_smul] at hstart
  rw [← IsComplexLinearMap.complexDetLineOrientation_eq
    (F := ((A.prodMap A' : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F')) (hA.prodMap hA')
    (hz.detLineProdMapEquiv_symm_tmul hz')] at hstart
  -- Where `hsplit` ends, at `P 1 ⊕ P' 1`, it is read back at `B ⊕ B'`.
  have hend := map_detLineCongrOfEq_rayOfNeZero_prodMap_coe h₁ h₁' hQ₁ hu hu'
  rw [(hA.prodMap hA').canonicalDetLineOrientation_eq_map (hAF.prodMap hA'F)
      (hK.prodMap_sub_prodMap hK') hQ
      (hPc.prod_mapL ℝ hP'c) (fun t ht ↦ (hPF t ht).prodMap (hP'F t ht)), hstart,
    LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq, ← hend]
  exact congrArg _ hsplit

/-- **The canonical orientation of a direct sum with a complex-linear operator.** Let `A` and `A'`
be Fredholm operators intertwining almost complex structures, and `B` an operator with `B - A`
compact. If `u` lies in the canonical orientation of the determinant line of `B`, built from `A`,
and `z ≠ 0` is a complex positive element of the determinant line of `A'`, then the canonical
orientation of `B ⊕ A'`, built from `A ⊕ A'`, is that of the direct sum of `u` and `z`
(`LinearMap.detLineProdMapEquiv`). The sign `(-1) ^ (dim coker B * dim coker A')` of
`TauCeti.IsComplexLinearMap.map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap` is `1`, since
the cokernel of `A'` has even dimension. -/
theorem IsComplexLinearMap.map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap_complexDetLine
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hA' : IsComplexLinearMap J₁ J₁' (A' : E' →ₗ[ℝ] F'))
    (hA'F : A'.IsFredholm) (hKA : IsCompactOperator ⇑(B.prodMap A' - A.prodMap A'))
    [FiniteDimensional ℝ (LinearMap.ker (B : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (B : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (LinearMap.ker (A' : E' →ₗ[ℝ] F'))]
    [FiniteDimensional ℝ (F' ⧸ LinearMap.range (A' : E' →ₗ[ℝ] F'))]
    {u : (B : E →ₗ[ℝ] F).detLine} (hu : u ≠ 0)
    (hou : rayOfNeZero ℝ u hu = hA.canonicalDetLineOrientation hAF hK)
    {z : (A' : E' →ₗ[ℝ] F').detLine} (hz : hA'.IsComplexPositiveDetLine z) (hz₀ : z ≠ 0) :
    Module.Ray.map (LinearMap.detLineCongrOfEq (ContinuousLinearMap.coe_prodMap B A'))
        ((hA.prodMap hA').canonicalDetLineOrientation (hAF.prodMap hA'F) hKA) =
      rayOfNeZero ℝ
        ((LinearMap.detLineProdMapEquiv (B : E →ₗ[ℝ] F) (A' : E' →ₗ[ℝ] F')).symm (u ⊗ₜ z))
        (LinearMap.detLineProdMapEquiv_symm_tmul_ne_zero _ _ hu hz₀) := by
  have hA'A' : IsCompactOperator ⇑(A' - A') := by
    rw [sub_self]
    exact isCompactOperator_zero
  have h := hA.map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap hAF hK hA' hA'F hA'A' hu
    hz₀ hou (by
      rw [hA'.canonicalDetLineOrientation_self hA'F, hA'.complexDetLineOrientation_eq hz hz₀])
  simpa only [(hA'.even_finrank_quotient_range.mul_left _).neg_one_pow, one_smul] using h

/-- **Determinant signs multiply over direct sums.** Let `A` and `A'` be Fredholm operators
intertwining almost complex structures, and `B`, `B'` operators with `B - A` and `B' - A'`
compact. The determinant sign (`Module.Ray.detLineSign`) of the canonical orientation of
`B ⊕ B'`, built from `A ⊕ A'` with the product almost complex structures, is the product of the
determinant signs of the canonical orientations of `B` and `B'`. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_prodMap
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hA' : IsComplexLinearMap J₁ J₁' (A' : E' →ₗ[ℝ] F'))
    (hA'F : A'.IsFredholm) (hK' : IsCompactOperator ⇑(B' - A')) :
    ((hA.prodMap hA').canonicalDetLineOrientation (hAF.prodMap hA'F)
        (hK.prodMap_sub_prodMap hK')).detLineSign =
      (hA.canonicalDetLineOrientation hAF hK).detLineSign *
        (hA'.canonicalDetLineOrientation hA'F hK').detLineSign := by
  have hBF : B.IsFredholm := by simpa using hAF.add_of_isCompactOperator hK
  have hB'F : B'.IsFredholm := by simpa using hA'F.add_of_isCompactOperator hK'
  have := hBF.finite_ker
  have := hBF.finite_coker
  have := hB'F.finite_ker
  have := hB'F.finite_coker
  -- Split the canonical orientation of `B ⊕ B'` through vectors of those of `B` and `B'`.
  set o := hA.canonicalDetLineOrientation hAF hK
  set o' := hA'.canonicalDetLineOrientation hA'F hK'
  rw [← Module.Ray.detLineSign_map_detLineCongrOfEq (ContinuousLinearMap.coe_prodMap B B'),
    hA.map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap hAF hK hA' hA'F hK'
      o.someVector_ne_zero o'.someVector_ne_zero o.someVector_ray o'.someVector_ray,
    Module.Ray.detLineSign_rayOfNeZero_neg_one_pow_smul_detLineProdMapEquiv_symm_tmul
      o.someVector_ne_zero o'.someVector_ne_zero, o.someVector_ray, o'.someVector_ray]

end DirectSum

/-! ### Finite families -/

section Pi

/-- `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_piMap` for families
indexed by `Fin n`, by induction on `n`: splitting off the first coordinate (`Fin.consEquivL`)
turns the coordinatewise operators into the direct sum of the first operator and the
coordinatewise operators of the others. -/
private theorem detLineSign_canonicalDetLineOrientation_piMap_fin (n : ℕ) {E F : Fin n → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
    {J : ∀ i, AlmostComplexStructure (E i)} {J' : ∀ i, AlmostComplexStructure (F i)}
    {A B : ∀ i, E i →L[ℝ] F i} (hA : ∀ i, IsComplexLinearMap (J i) (J' i) (A i : E i →ₗ[ℝ] F i))
    (hAF : ∀ i, (A i).IsFredholm) (hK : ∀ i, IsCompactOperator ⇑(B i - A i)) :
    ((AlmostComplexStructure.isComplexLinearMap_piMap hA).canonicalDetLineOrientation
        (ContinuousLinearMap.IsFredholm.piMap hAF)
        (IsCompactOperator.piMap_sub_piMap hK)).detLineSign =
      ∏ i, ((hA i).canonicalDetLineOrientation (hAF i) (hK i)).detLineSign := by
  induction n with
  | zero =>
    -- All the spaces are zero, and the product is empty.
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_one_of_subsingleton _ _ _
  | succ n ih =>
    -- Split off the first coordinate, then apply the binary formula and the induction hypothesis.
    calc _ = _ := (IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_congr
          (AlmostComplexStructure.isComplexLinearMap_piMap hA)
          (ContinuousLinearMap.IsFredholm.piMap hAF) (IsCompactOperator.piMap_sub_piMap hK)
          ((hA 0).prodMap (AlmostComplexStructure.isComplexLinearMap_piMap fun i ↦ hA i.succ))
          ((hAF 0).prodMap (ContinuousLinearMap.IsFredholm.piMap fun i ↦ hAF i.succ))
          ((hK 0).prodMap_sub_prodMap (IsCompactOperator.piMap_sub_piMap
            (A := fun i : Fin n ↦ A i.succ) (B := fun i ↦ B i.succ) fun i ↦ hK i.succ))
          (Fin.consEquivL ℝ E).symm (Fin.consEquivL ℝ F).symm
          (AlmostComplexStructure.consEquivL_symm_pi_apply J)
          (AlmostComplexStructure.consEquivL_symm_pi_apply J')
          (ContinuousLinearMap.consEquivL_symm_comp_piMap A).symm
          (ContinuousLinearMap.consEquivL_symm_comp_piMap B).symm).symm
      _ = _ := IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_prodMap
          (hA 0) (hAF 0) (hK 0) (AlmostComplexStructure.isComplexLinearMap_piMap fun i ↦ hA i.succ)
          (ContinuousLinearMap.IsFredholm.piMap fun i ↦ hAF i.succ)
          (IsCompactOperator.piMap_sub_piMap (A := fun i : Fin n ↦ A i.succ)
            (B := fun i ↦ B i.succ) fun i ↦ hK i.succ)
      _ = _ := congrArg (_ * ·) (ih (fun i ↦ hA i.succ) (fun i ↦ hAF i.succ) fun i ↦ hK i.succ)
      _ = _ := (Fin.prod_univ_succ fun i ↦
          ((hA i).canonicalDetLineOrientation (hAF i) (hK i)).detLineSign).symm

variable {ι : Type*} [Fintype ι] {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)] {J : ∀ i, AlmostComplexStructure (E i)}
  {J' : ∀ i, AlmostComplexStructure (F i)} {A B : ∀ i, E i →L[ℝ] F i}

/-- **Determinant signs multiply over finite families.** Let `A i` be Fredholm operators
intertwining almost complex structures `J i` and `J' i`, and `B i` operators with `B i - A i`
compact, for `i` in a finite type. The determinant sign (`Module.Ray.detLineSign`) of the
canonical orientation of the coordinatewise operator `piMap B`, built from `piMap A` with the
product almost complex structures (`TauCeti.AlmostComplexStructure.pi`), is the product of the
determinant signs of the canonical orientations of the `B i`. -/
theorem IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_piMap
    (hA : ∀ i, IsComplexLinearMap (J i) (J' i) (A i : E i →ₗ[ℝ] F i))
    (hAF : ∀ i, (A i).IsFredholm) (hK : ∀ i, IsCompactOperator ⇑(B i - A i)) :
    ((AlmostComplexStructure.isComplexLinearMap_piMap hA).canonicalDetLineOrientation
        (ContinuousLinearMap.IsFredholm.piMap hAF)
        (IsCompactOperator.piMap_sub_piMap hK)).detLineSign =
      ∏ i, ((hA i).canonicalDetLineOrientation (hAF i) (hK i)).detLineSign := by
  -- Reindex the family by `Fin n`.
  let e := (Fintype.equivFin ι).symm
  calc _ = _ := (IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_congr
        (AlmostComplexStructure.isComplexLinearMap_piMap hA)
        (ContinuousLinearMap.IsFredholm.piMap hAF) (IsCompactOperator.piMap_sub_piMap hK)
        (AlmostComplexStructure.isComplexLinearMap_piMap fun k ↦ hA (e k))
        (ContinuousLinearMap.IsFredholm.piMap fun k ↦ hAF (e k))
        (IsCompactOperator.piMap_sub_piMap (A := fun k ↦ A (e k)) (B := fun k ↦ B (e k))
          fun k ↦ hK (e k))
        (ContinuousLinearEquiv.piCongrLeft ℝ E e).symm
        (ContinuousLinearEquiv.piCongrLeft ℝ F e).symm
        (AlmostComplexStructure.piCongrLeft_symm_pi_apply e J)
        (AlmostComplexStructure.piCongrLeft_symm_pi_apply e J')
        (ContinuousLinearMap.piCongrLeft_symm_comp_piMap e A).symm
        (ContinuousLinearMap.piCongrLeft_symm_comp_piMap e B).symm).symm
    _ = _ := detLineSign_canonicalDetLineOrientation_piMap_fin _ _ _ _
    _ = _ := e.prod_comp fun i ↦ ((hA i).canonicalDetLineOrientation (hAF i) (hK i)).detLineSign

end Pi

end TauCeti

/-! ### Complex module structures -/

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Module ℂ F]
  [IsScalarTower ℝ ℂ F] {A : E →L[ℂ] F}

omit [CompleteSpace E] [CompleteSpace F] in
/-- On real Banach spaces with compatible complex module structures, with the almost complex
structures of multiplication by `i`, the complex orientation of a complex-linear operator `A`
which is Fredholm as a real operator is `ContinuousLinearMap.IsFredholm.complexDetLineOrientation`.
-/
theorem IsComplexLinearMap.complexDetLineOrientation_ofComplexModule
    (hJ : IsComplexLinearMap (AlmostComplexStructure.ofComplexModule E)
      (AlmostComplexStructure.ofComplexModule F) (A.restrictScalars ℝ : E →ₗ[ℝ] F))
    (hA : (A.restrictScalars ℝ).IsFredholm)
    [FiniteDimensional ℝ (LinearMap.ker (A.restrictScalars ℝ : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (A.restrictScalars ℝ : E →ₗ[ℝ] F))] :
    hJ.complexDetLineOrientation = hA.complexDetLineOrientation := by
  obtain ⟨z, hz, hz0⟩ := hJ.exists_isComplexPositiveDetLine
  rw [hJ.complexDetLineOrientation_eq hz hz0, hA.complexDetLineOrientation_eq
    ((hJ.isComplexPositiveDetLine_ofComplexModule_iff z).1 hz) hz0]

/-- On real Banach spaces with compatible complex module structures, with the almost complex
structures of multiplication by `i`, the canonical orientation of a compact perturbation `A + K`
of a complex-linear operator `A` which is Fredholm as a real operator is
`ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation`. So the latter is the special case of
the construction for almost complex structures, and its results, such as the independence of the
splitting (`ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation_congr`), apply to it. -/
theorem IsComplexLinearMap.canonicalDetLineOrientation_ofComplexModule
    (hJ : IsComplexLinearMap (AlmostComplexStructure.ofComplexModule E)
      (AlmostComplexStructure.ofComplexModule F) (A.restrictScalars ℝ : E →ₗ[ℝ] F))
    (hA : (A.restrictScalars ℝ).IsFredholm) {K : E →L[ℝ] F} (hK : IsCompactOperator K) :
    hJ.canonicalDetLineOrientation (B := A.restrictScalars ℝ + K) hA
        (by simpa using hK) =
      hA.canonicalDetLineOrientation hK := by
  have := hA.finite_ker
  have := hA.finite_coker
  rw [hA.canonicalDetLineOrientation_def hK,
    hJ.canonicalDetLineOrientation_eq_map hA _
      (P := fun t ↦ A.restrictScalars ℝ + t • K) (fun t ↦ by rw [add_sub_cancel_left])
      (Continuous.continuousOn (by fun_prop))
      (fun t _ ↦ hA.restrictScalars_add_smul_of_isCompactOperator hK t),
    hJ.complexDetLineOrientation_ofComplexModule hA]

end TauCeti
