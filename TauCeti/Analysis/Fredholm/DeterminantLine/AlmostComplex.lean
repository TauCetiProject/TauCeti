/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.CompactPerturbation
public import TauCeti.Analysis.Fredholm.DeterminantLine.Naturality
public import TauCeti.Geometry.Symplectic.Complex.Module.DetLine
public import TauCeti.LinearAlgebra.Determinant.Sign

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
* **Naturality.** Isomorphisms intertwining the almost complex structures which conjugate `A` to
  `A'` and `B` to `B'` carry the canonical orientation of `B` to that of `B'`
  (`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`), since they carry the
  complex orientation of `A` to that of `A'`
  (`TauCeti.IsComplexLinearMap.map_detLineCongr_complexDetLineOrientation`) and orientation
  transport is natural (`TauCeti.detLineOrientationTransport_map_detLineCongr`). So the canonical
  orientation of a Cauchy–Riemann operator does not depend on the trivialization in which it is
  written.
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
* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_self`: with no compact part, the
  canonical orientation is the complex orientation.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective`: the
  canonical orientation has sign `1` along an invertible segment.
* `TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`: the canonical
  orientation is natural under isomorphisms intertwining the almost complex structures.
* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_ofComplexModule`: for complex module
  structures the construction is `ContinuousLinearMap.IsFredholm.canonicalDetLineOrientation`.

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
  congr 1
  rw [← LinearEquiv.trans_apply, LinearMap.detLineCongrOfEq_trans, LinearMap.detLineCongrOfEq_rfl,
    LinearEquiv.refl_apply]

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

/-! ### Naturality -/

section Congr

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {J₁ : AlmostComplexStructure E'} {J₁' : AlmostComplexStructure F'} {A' B' : E' →L[ℝ] F'}

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F'] in
/-- If `e₁` and `e₂` conjugate `A` to `A'` and `B` to `B'`, they conjugate the segment
`A + t (B - A)` to the segment `A' + t (B' - A')`. -/
private theorem comp_segment_eq_segment_comp (e₁ : E ≃L[ℝ] E') (e₂ : F ≃L[ℝ] F')
    (hAe : A' ∘L (e₁ : E →L[ℝ] E') = (e₂ : F →L[ℝ] F') ∘L A)
    (hBe : B' ∘L (e₁ : E →L[ℝ] E') = (e₂ : F →L[ℝ] F') ∘L B) (t : ℝ) :
    ((A' + t • (B' - A') : E' →L[ℝ] F') : E' →ₗ[ℝ] F') ∘ₗ e₁.toLinearEquiv.toLinearMap =
      e₂.toLinearEquiv.toLinearMap ∘ₗ ((A + t • (B - A) : E →L[ℝ] F) : E →ₗ[ℝ] F) :=
  LinearMap.ext fun x ↦ by
    have h₁ := DFunLike.congr_fun hAe x
    have h₂ := DFunLike.congr_fun hBe x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h₁ h₂
    simp [h₁, h₂]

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
  have hS := comp_segment_eq_segment_comp e₁ e₂ hAe hBe
  obtain ⟨z, hz, hz0⟩ := hA.exists_isComplexPositiveDetLine
  have hAe' : (A' : E' →ₗ[ℝ] F') ∘ₗ e₁.toLinearEquiv.toLinearMap =
      e₂.toLinearEquiv.toLinearMap ∘ₗ (A : E →ₗ[ℝ] F) :=
    LinearMap.ext fun x ↦ DFunLike.congr_fun hAe x
  rw [canonicalDetLineOrientation_def, canonicalDetLineOrientation_def,
    hA.complexDetLineOrientation_eq hz hz0,
    hA'.complexDetLineOrientation_eq (hz.detLineCongr _ _ hAe' hA' he₁ he₂)
      ((LinearEquiv.map_ne_zero_iff _).2 hz0),
    Module.Ray.map_apply, Module.Ray.map_apply]
  have hT : Continuous fun t : ℝ ↦ A + t • (B - A) := by fun_prop
  have hT' : Continuous fun t : ℝ ↦ A' + t • (B' - A') := by fun_prop
  -- Move the starting point of the transport along `A' + t (B' - A')` to that along
  -- `A + t (B - A)`, conjugated at time `0`.
  have h₀ : rayOfNeZero ℝ (LinearMap.detLineCongrOfEq
      (g := ((A' + (0 : ℝ) • (B' - A') : E' →L[ℝ] F') : E' →ₗ[ℝ] F')) (by rw [zero_smul, add_zero])
      ((A : E →ₗ[ℝ] F).detLineCongr e₁.toLinearEquiv e₂.toLinearEquiv hAe' z))
      ((LinearEquiv.map_ne_zero_iff _).2 ((LinearEquiv.map_ne_zero_iff _).2 hz0)) =
    Module.Ray.map (((A + (0 : ℝ) • (B - A) : E →L[ℝ] F) : E →ₗ[ℝ] F).detLineCongr
      e₁.toLinearEquiv e₂.toLinearEquiv (hS 0))
      (rayOfNeZero ℝ (LinearMap.detLineCongrOfEq (by rw [zero_smul, add_zero]) z)
        ((LinearEquiv.map_ne_zero_iff _).2 hz0)) := by
    rw [Module.Ray.map_apply]
    congr 1
    exact LinearMap.detLineCongrOfEq_detLineCongr _ _ _ _ _ _ z
  rw [h₀, detLineOrientationTransport_map_detLineCongr (T := fun t : ℝ ↦ A + t • (B - A))
      (S := fun t : ℝ ↦ A' + t • (B' - A')) (e₁ := fun _ ↦ e₁) (e₂ := fun _ ↦ e₂)
      hT.continuousOn (fun t _ ↦ hAF.add_of_isCompactOperator (by simpa using hK.smul t))
      hT'.continuousOn (fun t _ ↦ hA'F.add_of_isCompactOperator (by simpa using hK'.smul t))
      continuousOn_const continuousOn_const hS]
  -- Both sides are now read off the same transported orientation at time `1`.
  generalize detLineOrientationTransport (T := fun t : ℝ ↦ A + t • (B - A)) 0 1 _ _ _ = o
  induction o using Module.Ray.ind with | h v hv => ?_
  simp only [Module.Ray.map_apply]
  congr 1
  exact (LinearMap.detLineCongrOfEq_detLineCongr _ _ _ _ _ _ v).symm

end Congr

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
