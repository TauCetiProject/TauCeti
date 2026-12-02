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
* **Families and independence of the reference.** When `J` is continuous, as multiplication by
  `i` on Sobolev sections is, orientation transport along a path of operators intertwining `J`
  and `J'` carries complex orientations to complex orientations
  (`TauCeti.IsComplexLinearMap.detLineOrientationTransport_complexDetLineOrientation`): in the
  complex module structures of `J` and `J'` the path is complex linear, and this is
  `TauCeti.detLineOrientationTransport_complexDetLineOrientation`. Transporting around the
  rectangle `A x + t (B x - A x)`, orientation transport along a path `B` of compact perturbations
  of such operators `A` carries canonical orientations to canonical orientations
  (`TauCeti.IsComplexLinearMap.detLineOrientationTransport_canonicalDetLineOrientation`). Applied
  to the references `A + s (A' - A)` and the constant path at `B`, the canonical orientation of
  `B` does not depend on the choice of the reference `A`
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`). So the determinant sign of a
  real Cauchy–Riemann operator, read from any complex-linear operator differing from it by a
  compact operator, and along any path of such compact perturbations, is the same.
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

* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_self`: with no compact part, the
  canonical orientation is the complex orientation.
* `TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_of_forall_bijective`: the
  canonical orientation has sign `1` along an invertible segment.
* `TauCeti.IsComplexLinearMap.detLineOrientationTransport_complexDetLineOrientation`:
  transport along operators intertwining continuous almost complex structures preserves complex
  orientations.
* `TauCeti.IsComplexLinearMap.detLineOrientationTransport_canonicalDetLineOrientation`: transport
  along compact perturbations of such operators preserves canonical orientations.
* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_congr`: the canonical orientation does
  not depend on the complex-linear reference.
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

/-! ### Families and independence of the reference -/

/-- **Transport preserves complex orientations.** Let `J` be continuous, and let `T` be a path of
operators intertwining `J` and `J'`, continuous and Fredholm between `a` and `b`. Orientation
transport along `T` carries the complex orientation of `T a` to the complex orientation of `T b`.
This is `TauCeti.detLineOrientationTransport_complexDetLineOrientation` for the complex module
structures of `J` and `J'`, in which `T` is a path of complex-linear operators. -/
theorem IsComplexLinearMap.detLineOrientationTransport_complexDetLineOrientation
    (hJ : Continuous J) {T : ℝ → E →L[ℝ] F} {a b : ℝ} (hT : ContinuousOn T (uIcc a b))
    (hF : ∀ t ∈ uIcc a b, (T t).IsFredholm)
    (hC : ∀ t, IsComplexLinearMap J J' (T t : E →ₗ[ℝ] F))
    [FiniteDimensional ℝ (LinearMap.ker (T a : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (T a : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (LinearMap.ker (T b : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (T b : E →ₗ[ℝ] F))] :
    detLineOrientationTransport a b hT hF (hC a).complexDetLineOrientation =
      (hC b).complexDetLineOrientation := by
  let := J.complexModule
  let := J'.complexModule
  let := J.complexModule_isScalarTower
  let := J'.complexModule_isScalarTower
  have := J.complexModule_continuousConstSMul hJ
  -- The path `T` as a path of complex-linear operators, with the same underlying real operators.
  let S : ℝ → E →L[ℂ] F := fun t ↦ ⟨(hC t).toComplexLinearMap, (T t).continuous⟩
  obtain ⟨z, hz, hz0⟩ := (hC a).exists_isComplexPositiveDetLine
  obtain ⟨w, hw, hw0⟩ := (hC b).exists_isComplexPositiveDetLine
  have hSa : ((S a).restrictScalars ℝ).IsFredholm := hF a left_mem_uIcc
  have hSb : ((S b).restrictScalars ℝ).IsFredholm := hF b right_mem_uIcc
  have h := TauCeti.detLineOrientationTransport_complexDetLineOrientation (T := S) hT hF
  rw [hSa.complexDetLineOrientation_eq ((hC a).isComplexPositiveDetLine_iff z |>.1 hz) hz0,
    hSb.complexDetLineOrientation_eq ((hC b).isComplexPositiveDetLine_iff w |>.1 hw) hw0] at h
  rw [(hC a).complexDetLineOrientation_eq hz hz0, (hC b).complexDetLineOrientation_eq hw hw0]
  exact h

/-- **Transport preserves canonical orientations.** Let `J` be continuous, let `A` be a path of
operators intertwining `J` and `J'`, continuous and Fredholm between `a` and `b`, and let `B` be a
path, continuous between `a` and `b`, with `B x - A x` compact. Orientation transport along `B`
carries the canonical orientation of `B a`, built from `A a`, to the canonical orientation of
`B b`, built from `A b`. So the complex orientation of a complex-linear operator, transported to
`B b` along any path of compact perturbations of complex-linear Fredholm operators, is the
canonical orientation of `B b`. -/
theorem IsComplexLinearMap.detLineOrientationTransport_canonicalDetLineOrientation
    (hJ : Continuous J) {A B : ℝ → E →L[ℝ] F} {a b : ℝ} (hA : ContinuousOn A (uIcc a b))
    (hB : ContinuousOn B (uIcc a b)) (hC : ∀ x, IsComplexLinearMap J J' (A x : E →ₗ[ℝ] F))
    (hAF : ∀ x ∈ uIcc a b, (A x).IsFredholm)
    (hK : ∀ x ∈ uIcc a b, IsCompactOperator ⇑(B x - A x)) :
    detLineOrientationTransport a b hB
        (fun x hx ↦ add_sub_cancel (A x) (B x) ▸ (hAF x hx).add_of_isCompactOperator (hK x hx))
        ((hC a).canonicalDetLineOrientation (hAF a left_mem_uIcc) (hK a left_mem_uIcc)) =
      (hC b).canonicalDetLineOrientation (hAF b right_mem_uIcc) (hK b right_mem_uIcc) := by
  have := (hAF a left_mem_uIcc).finite_ker
  have := (hAF a left_mem_uIcc).finite_coker
  have := (hAF b right_mem_uIcc).finite_ker
  have := (hAF b right_mem_uIcc).finite_coker
  -- Transport around the rectangle `H (x, t) = A x + t (B x - A x)`. Its vertical edges define
  -- the canonical orientations, its bottom edge is the path `A` of operators intertwining `J` and
  -- `J'`, and its top edge is the path `B`. `H` is kept opaque, and its edges are compared with
  -- these paths through pointwise equalities.
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ × ℝ → E →L[ℝ] F,
      H = fun p ↦ A p.1 + p.2 • (B p.1 - A p.1) := ⟨_, rfl⟩
  have hHapp (x t : ℝ) : H (x, t) = A x + t • (B x - A x) := by rw [hHdef]
  have hfst : MapsTo Prod.fst (uIcc a b ×ˢ uIcc (0 : ℝ) 1) (uIcc a b) := fun _ hp ↦ hp.1
  have hA' := hA.comp continuousOn_fst hfst
  have hH : ContinuousOn H (uIcc a b ×ˢ uIcc 0 1) := by
    rw [hHdef]
    exact hA'.add (continuousOn_snd.smul ((hB.comp continuousOn_fst hfst).sub hA'))
  have hHF (p : ℝ × ℝ) (hp : p ∈ uIcc a b ×ˢ uIcc 0 1) : (H p).IsFredholm := by
    rw [hHdef]
    exact (hAF p.1 hp.1).add_of_isCompactOperator (by simpa using (hK p.1 hp.1).smul p.2)
  have hvert (x : ℝ) (hx : x ∈ uIcc a b) [FiniteDimensional ℝ (LinearMap.ker (A x : E →ₗ[ℝ] F))]
      [FiniteDimensional ℝ (F ⧸ LinearMap.range (A x : E →ₗ[ℝ] F))] :=
    (hC x).canonicalDetLineOrientation_eq_map (hAF x hx) (hK x hx) (P := fun t ↦ H (x, t))
      (hHapp x) (hH.comp (Continuous.prodMk_right x).continuousOn fun _ ht ↦ ⟨hx, ht⟩)
      (fun t ht ↦ hHF _ ⟨hx, ht⟩)
  have hhor (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : ContinuousOn (fun x ↦ H (x, t)) (uIcc a b) :=
    hH.comp (Continuous.prodMk_left t).continuousOn fun _ hx ↦ ⟨hx, ht⟩
  have hbot := detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn
    (T₁ := A) (T₂ := fun x ↦ H (x, 0))
    (fun x _ ↦ by dsimp only; rw [hHapp, zero_smul, add_zero]) hA hAF
    (hhor 0 left_mem_uIcc) (fun x hx ↦ hHF _ ⟨hx, left_mem_uIcc⟩)
    (hC a).complexDetLineOrientation
  rw [detLineOrientationTransport_complexDetLineOrientation hJ hA hAF hC] at hbot
  have htop := detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn
    (T₁ := fun x ↦ H (x, 1)) (T₂ := B)
    (fun x _ ↦ by dsimp only; rw [hHapp, one_smul, add_sub_cancel]) (hhor 1 right_mem_uIcc)
    (fun x hx ↦ hHF _ ⟨hx, right_mem_uIcc⟩) hB
    (fun x hx ↦ add_sub_cancel (A x) (B x) ▸ (hAF x hx).add_of_isCompactOperator (hK x hx))
  -- Up the left edge, along the top edge, then around the rectangle and down the right edge.
  calc _ = _ := congrArg _ (hvert a left_mem_uIcc)
    -- Along the top edge `H (·, 1)` rather than the path `B`.
    _ = _ := htop _
    -- Around the rectangle: along the bottom edge, then up the right edge.
    _ = _ := congrArg _ (detLineOrientationTransport_comm hH hHF _)
    -- The bottom edge is the path `A`, along which complex orientations are transported.
    _ = _ := congrArg _ (congrArg _ hbot)
    _ = _ := (hvert b right_mem_uIcc).symm

/-- **The canonical orientation does not depend on the complex-linear reference.** Let `J` be
continuous. If `A` and `A'` are Fredholm operators intertwining `J` and `J'` and `B - A`,
`B - A'` are compact, the canonical orientations of the determinant line of `B` built from `A` and
from `A'` agree. The references `A + s (A' - A)` join `A` to `A'`, intertwine `J` and `J'` and
differ from `B` by compact operators, and along the constant path at `B` orientation transport is
the identity. -/
theorem IsComplexLinearMap.canonicalDetLineOrientation_congr (hJ : Continuous J)
    {A' : E →L[ℝ] F} (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hA' : IsComplexLinearMap J J' (A' : E →ₗ[ℝ] F))
    (hA'F : A'.IsFredholm) (hK' : IsCompactOperator ⇑(B - A')) :
    hA.canonicalDetLineOrientation hAF hK = hA'.canonicalDetLineOrientation hA'F hK' := by
  -- The references are kept opaque, and compared with their values through pointwise equalities.
  obtain ⟨P, hP⟩ : ∃ P : ℝ → E →L[ℝ] F, P = fun s ↦ A + s • (A' - A) := ⟨_, rfl⟩
  have hd : IsCompactOperator ⇑(A' - A) := by simpa using hK.sub hK'
  have hPC (s : ℝ) : IsComplexLinearMap J J' (P s : E →ₗ[ℝ] F) := by
    rw [hP]
    simpa using hA.add ((hA'.sub hA).smul s)
  have hPF (s : ℝ) : (P s).IsFredholm := by
    rw [hP]
    exact hAF.add_of_isCompactOperator (by simpa using hd.smul s)
  have hPK (s : ℝ) : IsCompactOperator ⇑(B - P s) := by
    rw [hP]
    simpa [sub_add_eq_sub_sub] using hK.sub (hd.smul s)
  have hPc : ContinuousOn P (uIcc 0 1) := by
    rw [hP]
    fun_prop
  have h := detLineOrientationTransport_canonicalDetLineOrientation hJ (A := P)
    (B := fun _ ↦ B) (a := 0) (b := 1) hPc continuousOn_const hPC (fun s _ ↦ hPF s)
    (fun s _ ↦ hPK s)
  have hBF : B.IsFredholm := by simpa using hAF.add_of_isCompactOperator hK
  rw [detLineOrientationTransport_const hBF] at h
  -- The canonical orientation depends only on the reference, not on the proofs about it.
  have key (A₁ A₂ : E →L[ℝ] F) (h : A₁ = A₂) (h₁ : IsComplexLinearMap J J' (A₁ : E →ₗ[ℝ] F))
      (h₁F : A₁.IsFredholm) (h₁K : IsCompactOperator ⇑(B - A₁))
      (h₂ : IsComplexLinearMap J J' (A₂ : E →ₗ[ℝ] F)) (h₂F : A₂.IsFredholm)
      (h₂K : IsCompactOperator ⇑(B - A₂)) :
      h₁.canonicalDetLineOrientation h₁F h₁K = h₂.canonicalDetLineOrientation h₂F h₂K := by
    subst h
    rfl
  rw [key A (P 0) (by simp [hP]), key A' (P 1) (by simp [hP])]
  exact h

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
