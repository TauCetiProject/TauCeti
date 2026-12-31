/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.ContinuousLinearMap
public import TauCeti.Analysis.Fredholm.DeterminantLine.Transport
public import TauCeti.Geometry.Symplectic.Complex.Module.DetLine
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.PDE.SeibergWitten.ConjugationSign.Transport
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# The orientation from the split end, and its conjugation sign

Let `T : M → N` be a Fredholm operator and `D : P → Q` a Fredholm operator which intertwines almost
complex structures `J` and `J_Q`. Suppose that an operator `L : M × P → N × Q` is joined to the
direct sum `T ⊕ D` by the segment `c ↦ T ⊕ D + c (L - T ⊕ D)` of Fredholm operators. A nonzero
element `x` of `det T` and the complex orientation of `det D` orient `det (T ⊕ D)`, and
transport along the segment orients `det L`
(`TauCeti.SeibergWitten.splitDetLineOrientation`). This is how the determinant line of the
gauge-fixed linearized Seiberg–Witten equations is oriented: there `T` is the real deformation
operator on one-forms, with kernel and cokernel of dimensions `b₁` and `b₀ + b₂⁺`, `D` is the
Dirac operator, and `L - T ⊕ D` has order zero.

Charge conjugation is given by isomorphisms `e₁`, `e₂` of `T` with an operator `T'`, which enter
with a sign, and isomorphisms `j₁`, `j₂` of `D` with an operator `D'` which anticommute with the
almost complex structures. If it also carries `L` to an operator `L'`, then it carries the segment
of `L` to that of `L'`, and the two orientations are compared by
`TauCeti.SeibergWitten.neg_one_pow_smul_map_detLineCongr_splitDetLineOrientation`: with `k_T` and
`c_T` the dimensions of the kernel and of the cokernel of `T`, and `2k` the index of `L`, the
orientation of `det L` given by `x`, multiplied by `(-1) ^ k`, is carried to
`(-1) ^ ((c_T - k_T) / 2)` times that of `det L'` given by the image of `x`. In particular the
determinant signs of the two orientations differ by the factor `(-1) ^ ((c_T - k_T) / 2)`.

## Main definitions

* `TauCeti.SeibergWitten.IsSplitDeformation`: `L` is joined to `T ⊕ D` by a segment of Fredholm
  operators, and `D` is complex linear.
* `TauCeti.SeibergWitten.IsConjugateIntertwiner`, `TauCeti.SeibergWitten.IsConjugation`: the two
  parts of a conjugation between such deformations, on the operators `D` and on `T` and `L`.
* `TauCeti.SeibergWitten.splitDetLineOrientation`: the orientation of `det L` transported from
  `T ⊕ D`.

## Main results

* `TauCeti.SeibergWitten.splitDetLineOrientation_eq`: its value for any complex positive element of
  `det D`.
* `TauCeti.SeibergWitten.splitDetLineOrientation_units_smul`: scaling `x` scales the orientation.
* `TauCeti.SeibergWitten.neg_one_pow_smul_map_detLineCongr_splitDetLineOrientation`: the conjugation
  sign.
* `TauCeti.SeibergWitten.detLineSign_splitDetLineOrientation_eq_negOnePow_mul`: the conjugation sign
  for determinant signs.

## References

* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
-/

public section

noncomputable section

open Set Module TensorProduct LinearMap

namespace TauCeti.SeibergWitten

variable {M N M' N' P Q P' Q' : Type*}
  [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup M'] [NormedSpace ℝ M'] [CompleteSpace M']
  [NormedAddCommGroup N'] [NormedSpace ℝ N'] [CompleteSpace N']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [CompleteSpace P']
  [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] [CompleteSpace Q']
  {T : M →L[ℝ] N} {T' : M' →L[ℝ] N'} {D : P →L[ℝ] Q} {D' : P' →L[ℝ] Q'}
  {J : AlmostComplexStructure P} {JQ : AlmostComplexStructure Q}
  {J' : AlmostComplexStructure P'} {JQ' : AlmostComplexStructure Q'}
  {L : M × P →L[ℝ] N × Q} {L' : M' × P' →L[ℝ] N' × Q'}

variable (T D J JQ L) in
/-- **Fredholm deformations of a direct sum.** `T` and `D` are Fredholm operators, `D` intertwines
the almost complex structures `J` and `JQ`, and `L` is joined to `T ⊕ D` by the segment
`c ↦ T ⊕ D + c (L - T ⊕ D)`, `0 ≤ c ≤ 1`, of Fredholm operators. -/
structure IsSplitDeformation : Prop where
  /-- The first summand `T` is Fredholm. -/
  isFredholm_left : T.IsFredholm
  /-- The second summand `D` is Fredholm. -/
  isFredholm_right : D.IsFredholm
  /-- The second summand `D` intertwines the almost complex structures. -/
  isComplexLinearMap : IsComplexLinearMap J JQ (D : P →ₗ[ℝ] Q)
  /-- The operators on the segment from `T ⊕ D` to `L` are Fredholm. -/
  isFredholm_segment :
    ∀ c ∈ uIcc (0 : ℝ) 1, (T.prodMap D + c • (L - T.prodMap D)).IsFredholm

/-- **The orientation from the split end.** Let `L` be a Fredholm deformation of `T ⊕ D`, where `D`
intertwines two almost complex structures. The orientation of `det L` given by `x ≠ 0` in `det T` is
the transport along the segment from `T ⊕ D` to `L` of that of `x ⊗ z`, for a complex positive `z`
in `det D`. -/
def splitDetLineOrientation (H : IsSplitDeformation T D J JQ L) {x : T.detLine} (hx : x ≠ 0) :
    Module.Ray ℝ L.detLine :=
  have := H.isFredholm_left.finite_ker
  have := H.isFredholm_left.finite_coker
  have := H.isFredholm_right.finite_ker
  have := H.isFredholm_right.finite_coker
  Module.Ray.map (detLineCongrOfEq (by rw [one_smul, add_sub_cancel]))
    (detLineOrientationTransport (T := fun c : ℝ ↦ T.prodMap D + c • (L - T.prodMap D)) 0 1
      (Continuous.continuousOn (by fun_prop)) H.isFredholm_segment
      (Module.Ray.map (detLineCongrOfEq
          (by rw [zero_smul, add_zero, ContinuousLinearMap.coe_prodMap]))
        (rayOfNeZero ℝ ((detLineProdMapEquiv (T : M →ₗ[ℝ] N) (D : P →ₗ[ℝ] Q)).symm
          (x ⊗ₜ H.isComplexLinearMap.exists_isComplexPositiveDetLine.choose))
            (detLineProdMapEquiv_symm_tmul_ne_zero _ _ hx
              H.isComplexLinearMap.exists_isComplexPositiveDetLine.choose_spec.2))))

variable (H : IsSplitDeformation T D J JQ L)

/-- The orientation from the split end is given by any complex positive element of `det D`. -/
theorem splitDetLineOrientation_eq [FiniteDimensional ℝ (LinearMap.ker (T : M →ₗ[ℝ] N))]
    [FiniteDimensional ℝ (N ⧸ LinearMap.range (T : M →ₗ[ℝ] N))]
    [FiniteDimensional ℝ (LinearMap.ker (D : P →ₗ[ℝ] Q))]
    [FiniteDimensional ℝ (Q ⧸ LinearMap.range (D : P →ₗ[ℝ] Q))]
    {x : T.detLine} (hx : x ≠ 0) {z : (D : P →ₗ[ℝ] Q).detLine}
    (hz : H.isComplexLinearMap.IsComplexPositiveDetLine z) (hz₀ : z ≠ 0) :
    splitDetLineOrientation H hx =
      Module.Ray.map (detLineCongrOfEq (by rw [one_smul, add_sub_cancel]))
        (detLineOrientationTransport (T := fun c : ℝ ↦ T.prodMap D + c • (L - T.prodMap D)) 0 1
          (Continuous.continuousOn (by fun_prop)) H.isFredholm_segment
          (Module.Ray.map (detLineCongrOfEq
              (by rw [zero_smul, add_zero, ContinuousLinearMap.coe_prodMap]))
            (rayOfNeZero ℝ ((detLineProdMapEquiv (T : M →ₗ[ℝ] N) (D : P →ₗ[ℝ] Q)).symm (x ⊗ₜ z))
              (detLineProdMapEquiv_symm_tmul_ne_zero _ _ hx hz₀)))) := by
  obtain ⟨c, hc, h⟩ := hz.exists_pos_smul_eq
    H.isComplexLinearMap.exists_isComplexPositiveDetLine.choose_spec.1
  rw [splitDetLineOrientation]
  simp only [h, TensorProduct.tmul_smul, map_smul]
  rw [ray_pos_smul (detLineProdMapEquiv_symm_tmul_ne_zero _ _ hx hz₀) hc]

/-- Scaling the element of `det T` by a real number `u ≠ 0` scales the orientation from the split
end by `u`. In particular opposite orientations of `det T` give opposite orientations. -/
theorem splitDetLineOrientation_units_smul (u : ℝˣ) {x : T.detLine} (hx : x ≠ 0)
    (hux : u • x ≠ 0) :
    splitDetLineOrientation H hux = u • splitDetLineOrientation H hx := by
  have := H.isFredholm_left.finite_ker
  have := H.isFredholm_left.finite_coker
  have := H.isFredholm_right.finite_ker
  have := H.isFredholm_right.finite_coker
  have h (z : (D : P →ₗ[ℝ] Q).detLine) :
      (detLineProdMapEquiv (T : M →ₗ[ℝ] N) (D : P →ₗ[ℝ] Q)).symm ((u • x) ⊗ₜ z) =
        u • (detLineProdMapEquiv (T : M →ₗ[ℝ] N) (D : P →ₗ[ℝ] Q)).symm (x ⊗ₜ z) := by
    rw [Units.smul_def, Units.smul_def, ← TensorProduct.smul_tmul', map_smul]
  rw [splitDetLineOrientation, splitDetLineOrientation, ← Module.Ray.map_units_smul,
    ← detLineOrientationTransport_units_smul, ← Module.Ray.map_units_smul, smul_rayOfNeZero]
  simp only [h]

omit [CompleteSpace N] [CompleteSpace Q] in
/-- The index of a Fredholm deformation `L` of `T ⊕ D` is the sum of the indices of `T` and `D`. -/
theorem IsSplitDeformation.index_eq_add (H : IsSplitDeformation T D J JQ L) :
    L.index = T.index + D.index := by
  rw [← H.isFredholm_left.index_prodMap H.isFredholm_right]
  refine (ContinuousLinearMap.index_eq_of_segment _ _ fun c ↦ ?_).symm
  convert H.isFredholm_segment c (by simp) using 1
  module

omit [CompleteSpace N] [CompleteSpace Q] in
/-- If the kernel and the cokernel of `T` have dimensions `k_T` and `c_T` and the index of `L` is
`2k`, then the complex index of `D` satisfies `2 ind_ℂ D - (c_T - k_T) = 2k`. -/
private theorem two_mul_complexIndex_sub_eq {kT cT k : ℕ}
    (hT₁ : finrank ℝ (LinearMap.ker (T : M →ₗ[ℝ] N)) = kT)
    (hT₂ : finrank ℝ (N ⧸ LinearMap.range (T : M →ₗ[ℝ] N)) = cT) (hk : L.index = 2 * k) :
    letI := J.complexModule
    letI := JQ.complexModule
    2 * ((finrank ℂ (LinearMap.ker (H.isComplexLinearMap.toComplexContinuousLinearMap :
        P →ₗ[ℂ] Q)) : ℤ) - finrank ℂ (Q ⧸ LinearMap.range
          (H.isComplexLinearMap.toComplexContinuousLinearMap : P →ₗ[ℂ] Q))) -
      (cT - kT) = 2 * k := by
  let := J.complexModule
  let := JQ.complexModule
  rw [H.isComplexLinearMap.coe_toComplexContinuousLinearMap, ← LinearMap.index_eq_finrank_sub,
    ← H.isComplexLinearMap.index_eq_two_mul, ← D.index_def, ← hk, H.index_eq_add,
    T.index_eq_finrank_sub, hT₁, hT₂]
  ring

omit [CompleteSpace M] [CompleteSpace N] [CompleteSpace P] [CompleteSpace Q] in
/-- At time `0` the segment from `T ⊕ D` to `L` is `T` plus the restriction to `ℝ` of the
complex-linear packaging of `D`. -/
private theorem prodMap_restrictScalars_toComplexContinuousLinearMap
    (hJ : IsComplexLinearMap J JQ (D : P →ₗ[ℝ] Q)) :
    letI := J.complexModule
    letI := JQ.complexModule
    letI := J.complexModule_isScalarTower
    letI := JQ.complexModule_isScalarTower
    (T : M →ₗ[ℝ] N).prodMap ((hJ.toComplexContinuousLinearMap : P →ₗ[ℂ] Q).restrictScalars ℝ) =
      ((T.prodMap D + (0 : ℝ) • (L - T.prodMap D) : M × P →L[ℝ] N × Q) :
        M × P →ₗ[ℝ] N × Q) := by
  let := J.complexModule
  let := JQ.complexModule
  let := J.complexModule_isScalarTower
  let := JQ.complexModule_isScalarTower
  rw [zero_smul, add_zero, ContinuousLinearMap.coe_prodMap,
    ← ContinuousLinearMap.coe_restrictScalars, hJ.restrictScalars_toComplexContinuousLinearMap]

omit [CompleteSpace M] [CompleteSpace N] [CompleteSpace M'] [CompleteSpace N'] [CompleteSpace P]
  [CompleteSpace Q] [CompleteSpace P'] [CompleteSpace Q'] in
/-- If `c₁ = (-e₁ × j₁)` and `c₂ = (-e₂ × j₂)` intertwine `T ⊕ D` with `T' ⊕ D'` and `L` with `L'`,
then they intertwine the segments between them. -/
private theorem segment_comp_eq (e₁ : M ≃L[ℝ] M') (e₂ : N ≃L[ℝ] N')
    (he : T' ∘L (e₁ : M →L[ℝ] M') = (e₂ : N →L[ℝ] N') ∘L T)
    (j₁ : P ≃L[ℝ] P') (j₂ : Q ≃L[ℝ] Q') (hj : ∀ v, D' (j₁ v) = j₂ (D v))
    (c₁ : (M × P) ≃L[ℝ] M' × P') (c₂ : (N × Q) ≃L[ℝ] N' × Q')
    (hc₁ : ∀ p, c₁ p = (-e₁ p.1, j₁ p.2)) (hc₂ : ∀ q, c₂ q = (-e₂ q.1, j₂ q.2))
    (hLL : L' ∘L (c₁ : M × P →L[ℝ] M' × P') = (c₂ : N × Q →L[ℝ] N' × Q') ∘L L) (c : ℝ) :
    (T'.prodMap D' + c • (L' - T'.prodMap D')) ∘L (c₁ : M × P →L[ℝ] M' × P') =
      (c₂ : N × Q →L[ℝ] N' × Q') ∘L (T.prodMap D + c • (L - T.prodMap D)) := by
  have h₀ : T'.prodMap D' ∘L (c₁ : M × P →L[ℝ] M' × P') =
      (c₂ : N × Q →L[ℝ] N' × Q') ∘L T.prodMap D := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h₂ : T' (e₁ v.1) = e₂ (T v.1) := congr($he v.1)
    simp [hc₁, hc₂, h₂, hj]
  exact ContinuousLinearMap.add_smul_comp_eq_comp_add_smul _ _ h₀
    (by rwa [add_sub_cancel, add_sub_cancel]) c

omit [CompleteSpace M] [CompleteSpace N] [CompleteSpace M'] [CompleteSpace N'] [CompleteSpace P]
  [CompleteSpace Q] [CompleteSpace P'] [CompleteSpace Q'] in
/-- The relation `L' ∘ c₁ = c₂ ∘ L` for `c₁ = (-e₁ × j₁)` and `c₂ = (-e₂ × j₂)`, as a relation of
linear maps. -/
private theorem comp_prodCongr_neg_eq {e₁ : M ≃L[ℝ] M'} {e₂ : N ≃L[ℝ] N'} {j₁ : P ≃L[ℝ] P'}
    {j₂ : Q ≃L[ℝ] Q'} {c₁ : (M × P) ≃L[ℝ] M' × P'} {c₂ : (N × Q) ≃L[ℝ] N' × Q'}
    (hc₁ : ∀ p, c₁ p = (-e₁ p.1, j₁ p.2)) (hc₂ : ∀ q, c₂ q = (-e₂ q.1, j₂ q.2))
    (hLL : L' ∘L (c₁ : M × P →L[ℝ] M' × P') = (c₂ : N × Q →L[ℝ] N' × Q') ∘L L) :
    (L' : M' × P' →ₗ[ℝ] N' × Q') ∘ₗ
      (((LinearEquiv.neg ℝ).trans e₁.toLinearEquiv).prodCongr j₁.toLinearEquiv).toLinearMap =
        (((LinearEquiv.neg ℝ).trans e₂.toLinearEquiv).prodCongr j₂.toLinearEquiv).toLinearMap ∘ₗ
          (L : M × P →ₗ[ℝ] N × Q) :=
  LinearMap.ext fun v ↦ by simpa [hc₁, hc₂] using congr($hLL v)

omit [CompleteSpace M] [CompleteSpace N] [CompleteSpace M'] [CompleteSpace N'] [CompleteSpace P]
  [CompleteSpace Q] [CompleteSpace P'] [CompleteSpace Q'] in
/-- Transport along `c₁ = (-e₁ × j₁)` and `c₂ = (-e₂ × j₂)` is transport of the determinant lines of
the underlying linear maps along these products. -/
private theorem detLineCongr_eq {e₁ : M ≃L[ℝ] M'} {e₂ : N ≃L[ℝ] N'} {j₁ : P ≃L[ℝ] P'}
    {j₂ : Q ≃L[ℝ] Q'} {c₁ : (M × P) ≃L[ℝ] M' × P'} {c₂ : (N × Q) ≃L[ℝ] N' × Q'}
    (hc₁ : ∀ p, c₁ p = (-e₁ p.1, j₁ p.2)) (hc₂ : ∀ q, c₂ q = (-e₂ q.1, j₂ q.2))
    (hLL : L' ∘L (c₁ : M × P →L[ℝ] M' × P') = (c₂ : N × Q →L[ℝ] N' × Q') ∘L L) :
    L.detLineCongr c₁ c₂ hLL = (L : M × P →ₗ[ℝ] N × Q).detLineCongr
      (((LinearEquiv.neg ℝ).trans e₁.toLinearEquiv).prodCongr j₁.toLinearEquiv)
      (((LinearEquiv.neg ℝ).trans e₂.toLinearEquiv).prodCongr j₂.toLinearEquiv)
      (comp_prodCongr_neg_eq hc₁ hc₂ hLL) :=
  (L.detLineCongr_def c₁ c₂ hLL).trans (detLineCongr_congr
    (LinearEquiv.ext fun p ↦ by simp [hc₁]) (LinearEquiv.ext fun q ↦ by simp [hc₂]) _ _)

variable (D D' J JQ J' JQ') in
/-- **Conjugate linear intertwiners.** Isomorphisms `j₁`, `j₂` which anticommute with the almost
complex structures intertwine `D` with `D'`. For the Seiberg–Witten equations, `D` and `D'` are the
Dirac operators of a `Spinᶜ` structure and of its charge conjugate. -/
structure IsConjugateIntertwiner (j₁ : P ≃L[ℝ] P') (j₂ : Q ≃L[ℝ] Q') : Prop where
  /-- The isomorphisms `j₁` and `j₂` intertwine `D` with `D'`. -/
  map_apply : ∀ v, D' (j₁ v) = j₂ (D v)
  /-- The isomorphism `j₁` of the domains is conjugate linear. -/
  map_complexStructure_domain : ∀ v, j₁ (J v) = -J' (j₁ v)
  /-- The isomorphism `j₂` of the codomains is conjugate linear. -/
  map_complexStructure_codomain : ∀ w, j₂ (JQ w) = -JQ' (j₂ w)

variable (T T' L L') in
/-- **Conjugations of deformations of direct sums.** Isomorphisms `e₁`, `e₂` intertwine `T` with
`T'`, and the isomorphisms `c₁ = (-e₁ × j₁)` and `c₂ = (-e₂ × j₂)` intertwine `L` with `L'`. For the
Seiberg–Witten equations this is charge conjugation, which changes the sign of imaginary forms. -/
structure IsConjugation (e₁ : M ≃L[ℝ] M') (e₂ : N ≃L[ℝ] N') (j₁ : P ≃L[ℝ] P') (j₂ : Q ≃L[ℝ] Q')
    (c₁ : (M × P) ≃L[ℝ] M' × P') (c₂ : (N × Q) ≃L[ℝ] N' × Q') : Prop where
  /-- The isomorphisms `e₁` and `e₂` intertwine `T` with `T'`. -/
  comp_left : T' ∘L (e₁ : M →L[ℝ] M') = (e₂ : N →L[ℝ] N') ∘L T
  /-- The isomorphism of the domains is `-e₁` on `M` and `j₁` on `P`. -/
  domain_apply : ∀ p, c₁ p = (-e₁ p.1, j₁ p.2)
  /-- The isomorphism of the codomains is `-e₂` on `N` and `j₂` on `Q`. -/
  codomain_apply : ∀ q, c₂ q = (-e₂ q.1, j₂ q.2)
  /-- The isomorphisms `c₁` and `c₂` intertwine `L` with `L'`. -/
  comp_eq : L' ∘L (c₁ : M × P →L[ℝ] M' × P') = (c₂ : N × Q →L[ℝ] N' × Q') ∘L L

/-- **The conjugation sign of the orientation from the split end.** Let `T` be a Fredholm operator
whose kernel has dimension `k_T` and whose cokernel has dimension `c_T`, let `L` and `L'` be
Fredholm deformations of `T ⊕ D` and `T' ⊕ D'`, and let `c₁ = (-e₁ × j₁)` and `c₂ = (-e₂ × j₂)` be a
conjugation between them. If the index of `L` is `2k`, then transport along `L' ∘ c₁ = c₂ ∘ L`
carries `(-1) ^ k` times the orientation of `det L` given by `x` to `(-1) ^ ((c_T - k_T) / 2)`
times the orientation of `det L'` given by the image of `x` in `det T'`. -/
theorem neg_one_pow_smul_map_detLineCongr_splitDetLineOrientation
    (H' : IsSplitDeformation T' D' J' JQ' L') {e₁ : M ≃L[ℝ] M'} {e₂ : N ≃L[ℝ] N'}
    {j₁ : P ≃L[ℝ] P'} {j₂ : Q ≃L[ℝ] Q'} {c₁ : (M × P) ≃L[ℝ] M' × P'}
    {c₂ : (N × Q) ≃L[ℝ] N' × Q'}
    (Cj : IsConjugateIntertwiner D D' J JQ J' JQ' j₁ j₂)
    (C : IsConjugation T T' L L' e₁ e₂ j₁ j₂ c₁ c₂)
    {kT cT k : ℕ} (hT₁ : finrank ℝ (LinearMap.ker (T : M →ₗ[ℝ] N)) = kT)
    (hT₂ : finrank ℝ (N ⧸ LinearMap.range (T : M →ₗ[ℝ] N)) = cT) (hk : L.index = 2 * k)
    {x : T.detLine} (hx : x ≠ 0) :
    (-1 : ℝˣ) ^ k • Module.Ray.map (L.detLineCongr c₁ c₂ C.comp_eq)
        (splitDetLineOrientation H hx) =
      (-1 : ℝˣ) ^ ((cT - kT : ℤ) / 2) • splitDetLineOrientation H'
        (x := T.detLineCongr e₁ e₂ C.comp_left x) ((LinearEquiv.map_ne_zero_iff _).2 hx) := by
  obtain ⟨hT, hD, hJ, hL⟩ := id H
  obtain ⟨hT', hD', hJ', hL'⟩ := id H'
  obtain ⟨⟨hj, hj₁, hj₂⟩, he, hc₁, hc₂, hLL⟩ := And.intro Cj C
  obtain ⟨_, _⟩ := And.intro hT.finite_ker hT.finite_coker
  obtain ⟨_, _⟩ := And.intro hD.finite_ker hD.finite_coker
  obtain ⟨_, _⟩ := And.intro hT'.finite_ker hT'.finite_coker
  obtain ⟨_, _⟩ := And.intro hD'.finite_ker hD'.finite_coker
  -- The two operators `D` and `D'` as complex-linear operators.
  let := J.complexModule
  let := JQ.complexModule
  let := J.complexModule_isScalarTower
  let := JQ.complexModule_isScalarTower
  let := J'.complexModule
  let := JQ'.complexModule
  let := J'.complexModule_isScalarTower
  let := JQ'.complexModule_isScalarTower
  obtain ⟨_, _⟩ := hJ.coe_toComplexContinuousLinearMap ▸ hJ.finiteDimensional_ker_coker
  obtain ⟨_, _⟩ := hJ'.coe_toComplexContinuousLinearMap ▸ hJ'.finiteDimensional_ker_coker
  have hDc := hJ.coe_eq_restrictScalars_toComplexContinuousLinearMap
  have hDc' := hJ'.coe_eq_restrictScalars_toComplexContinuousLinearMap
  obtain ⟨z, hz, hz₀⟩ := hJ.exists_isComplexPositiveDetLine
  obtain ⟨z', hz', hz'₀⟩ := hJ'.exists_isComplexPositiveDetLine
  have h := neg_one_pow_smul_map_detLineCongr_detLineOrientationTransport_eq
    (D := hJ.toComplexContinuousLinearMap) (D' := hJ'.toComplexContinuousLinearMap)
    (L := fun c : ℝ ↦ T.prodMap D + c • (L - T.prodMap D))
    (L' := fun c : ℝ ↦ T'.prodMap D' + c • (L' - T'.prodMap D')) e₁ e₂
    (LinearMap.ext fun v ↦ congr($he v)) j₁ j₂
    (fun v ↦ by rw [J.complexModule_I_smul, J'.complexModule_I_smul, hj₁])
    (fun w ↦ by rw [JQ.complexModule_I_smul, JQ'.complexModule_I_smul, hj₂])
    (Continuous.continuousOn (by fun_prop)) hL (Continuous.continuousOn (by fun_prop)) hL'
    (prodMap_restrictScalars_toComplexContinuousLinearMap hJ)
    (prodMap_restrictScalars_toComplexContinuousLinearMap hJ')
    (fun c ↦ comp_prodCongr_neg_eq hc₁ hc₂
      (segment_comp_eq e₁ e₂ he j₁ j₂ hj c₁ c₂ hc₁ hc₂ hLL c))
    hT₁ hT₂ (two_mul_complexIndex_sub_eq H hT₁ hT₂ hk) hx
    ((hJ.isComplexPositiveDetLine_iff_toComplexContinuousLinearMap z hDc).1 hz)
    ((hJ'.isComplexPositiveDetLine_iff_toComplexContinuousLinearMap z' hDc').1 hz')
  -- Replace the complex packagings of `D` and `D'` by `D` and `D'`.
  simp only [detLineCongrOfEq_detLineProdMapEquiv_symm_tmul rfl hDc.symm,
    detLineCongrOfEq_detLineProdMapEquiv_symm_tmul rfl hDc'.symm,
    detLineCongrOfEq_apply_detLineCongrOfEq, detLineCongrOfEq_rfl, LinearEquiv.refl_apply] at h
  -- Read the comparison at time `1` on `det L` and `det L'`.
  have hL₁ : ((T'.prodMap D' + (1 : ℝ) • (L' - T'.prodMap D') : M' × P' →L[ℝ] N' × Q') :
      M' × P' →ₗ[ℝ] N' × Q') = L' := by rw [one_smul, add_sub_cancel]
  replace h := congrArg (Module.Ray.map (detLineCongrOfEq hL₁)) h
  rw [Module.Ray.map_units_smul, Module.Ray.map_units_smul, map_detLineCongrOfEq_map_detLineCongr
    (by rw [one_smul, add_sub_cancel]) hL₁ _ _ _ (comp_prodCongr_neg_eq hc₁ hc₂ hLL)] at h
  rw [splitDetLineOrientation_eq H hx hz hz₀, splitDetLineOrientation_eq H' _ hz' hz'₀,
    detLineCongr_eq hc₁ hc₂ hLL]
  simpa only [ContinuousLinearMap.detLineCongr_def, Module.Ray.map_apply] using h

/-- **The conjugation sign for determinant signs.** In the situation of
`TauCeti.SeibergWitten.neg_one_pow_smul_map_detLineCongr_splitDetLineOrientation`, the determinant
sign of the orientation of `det L'` given by the image of `x` is `(-1) ^ ((c_T - k_T) / 2)` times
that of the orientation of `det L` given by `x`. There is no condition on the index: both signs are
`0` unless `L` is bijective, and then the index is `0`. -/
theorem detLineSign_splitDetLineOrientation_eq_negOnePow_mul
    (H' : IsSplitDeformation T' D' J' JQ' L') {e₁ : M ≃L[ℝ] M'} {e₂ : N ≃L[ℝ] N'}
    {j₁ : P ≃L[ℝ] P'} {j₂ : Q ≃L[ℝ] Q'} {c₁ : (M × P) ≃L[ℝ] M' × P'}
    {c₂ : (N × Q) ≃L[ℝ] N' × Q'}
    (Cj : IsConjugateIntertwiner D D' J JQ J' JQ' j₁ j₂)
    (C : IsConjugation T T' L L' e₁ e₂ j₁ j₂ c₁ c₂)
    {kT cT : ℕ} (hT₁ : finrank ℝ (LinearMap.ker (T : M →ₗ[ℝ] N)) = kT)
    (hT₂ : finrank ℝ (N ⧸ LinearMap.range (T : M →ₗ[ℝ] N)) = cT)
    {x : T.detLine} (hx : x ≠ 0) :
    ((splitDetLineOrientation H' (x := T.detLineCongr e₁ e₂ C.comp_left x)
        ((LinearEquiv.map_ne_zero_iff _).2 hx)).detLineSign : ℤ) =
      ((cT - kT : ℤ) / 2).negOnePow * (splitDetLineOrientation H hx).detLineSign := by
  -- Conjugation of determinant lines preserves signs.
  have hsign : (Module.Ray.map (L.detLineCongr c₁ c₂ C.comp_eq)
      (splitDetLineOrientation H hx)).detLineSign = (splitDetLineOrientation H hx).detLineSign := by
    rw [ContinuousLinearMap.detLineCongr_def, Module.Ray.detLineSign_map_detLineCongr]
  by_cases hL : Function.Bijective L
  · have hk : L.index = 2 * (0 : ℕ) := by
      simpa using L.index_eq_zero_of_bijective hL
    have key := congrArg Module.Ray.detLineSign
      (neg_one_pow_smul_map_detLineCongr_splitDetLineOrientation H H' Cj C hT₁ hT₂ hk hx)
    rw [pow_zero, one_smul, hsign, Module.Ray.detLineSign_units_smul] at key
    rw [key, SignType.coe_mul, ← mul_assoc]
    rcases Int.even_or_odd ((cT - kT : ℤ) / 2) with he | he
    · simp [he.neg_one_zpow, Int.negOnePow_even _ he]
    · simp [he.neg_one_zpow, Int.negOnePow_odd _ he]
  · have hL' : ¬ Function.Bijective (L' : M' × P' →ₗ[ℝ] N' × Q') := by
      rwa [← Module.Ray.detLineSign_eq_zero_iff (Module.Ray.map (L.detLineCongr c₁ c₂ C.comp_eq)
        (splitDetLineOrientation H hx)), hsign, Module.Ray.detLineSign_eq_zero_iff]
    rw [Module.Ray.detLineSign_of_not_bijective hL, Module.Ray.detLineSign_of_not_bijective hL',
      SignType.coe_zero, mul_zero]

end TauCeti.SeibergWitten
