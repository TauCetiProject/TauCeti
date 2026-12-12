/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Complex.Orientation
public import TauCeti.LinearAlgebra.Determinant.Pi.Basic
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Complex orientations of determinant lines of finite products

For a finite family of complex vector spaces `U i`, the determinant line of the product is the
tensor product of the determinant lines of the factors, `⨂ᵢ det (U i) ≃ det (Πᵢ U i)`: in the
order of an enumeration `e` of the index set (`TauCeti.detLinePiOrderedEquiv`), or without any
order, since complex vector spaces have even real dimension (`TauCeti.detLinePiEquiv`). Each of
these real determinant lines carries its complex orientation (`TauCeti.IsComplexPositive`). This
file shows that the isomorphism respects them: the tensor product of complex positive elements
of the `det (U i)` goes to a complex positive element of `det (Πᵢ U i)`, whatever the enumeration
(`TauCeti.isComplexPositive_detLinePiOrderedEquiv_tprod`,
`TauCeti.isComplexPositive_detLinePiEquiv_tprod`). For two factors this is
`TauCeti.isComplexPositive_detLineProdEquiv_tmul`.

So the complex orientation of a finite product is the product of the complex orientations of its
factors, and the product needs no order of the factors. In Taubes's count of pseudoholomorphic
curves through finitely many points `x i`, a curve through the points is counted with the sign
comparing an orientation of its normal determinant line with the complex orientation of the
product `Πᵢ V (x i)` of the normal fibres at the points; for a configuration of several curves the
fibres are grouped by the component through each point. By the results here, the complex
orientation of `Πᵢ V (x i)` is the product of those of the fibres in any order; regrouping the
factors by component is a complex-linear isomorphism, which preserves complex orientations
(`TauCeti.isComplexPositive_detLineCongr_iff`), so the complex orientation of the product of the
fibres is also the product over the components of the complex orientations of their blocks.

The proof writes a complex positive element of each `det (U i)` as a positive multiple of the
exterior product of the real family `(b₀, I • b₀, b₁, I • b₁, …)` underlying a complex basis `b`
of `U i`. The product of these exterior products, pushed into `Πⱼ U j`, is the exterior product of
the real family underlying the concatenation of the complex bases, which is a complex basis of
`Πⱼ U j`.

## Main results

* `TauCeti.isComplexPositive_detLinePiOrderedEquiv_tprod`: the ordered determinant isomorphism of a
  finite product of complex vector spaces sends complex positive factors to a complex positive
  element.
* `TauCeti.isComplexPositive_detLinePiEquiv_tprod`: the same for the order-free isomorphism.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (the canonical orientation of the
  determinant line of a complex-linear Fredholm operator).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Module
open scoped TensorProduct

namespace TauCeti

variable {ι : Type*} [DecidableEq ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)]
  [∀ i, Module ℂ (U i)] [∀ i, Module ℝ (U i)] [∀ i, IsScalarTower ℝ ℂ (U i)]

/-- For complex linearly independent families `b i` of `n i` vectors of the `U i`, multiplying
along a list of distinct indices the exterior products of the real families underlying the `b i`,
pushed into `Πⱼ U j` by the inclusions of the factors, gives the exterior product of the real
family underlying a complex linearly independent family of `(l.map n).sum` vectors of `Πⱼ U j`
vanishing at the indices off the list: the concatenation of the pushed-in `b i`. -/
private theorem exists_linearIndependent_prod_ιMulti_single_complexToRealFamily {n : ι → ℕ}
    {b : (i : ι) → Fin (n i) → U i} (hb : ∀ i, LinearIndependent ℂ (b i)) {l : List ι}
    (hl : l.Nodup) :
    ∃ N, ∃ v : Fin N → ((i : ι) → U i), N = (l.map n).sum ∧ LinearIndependent ℂ v ∧
      (∀ k, ∀ j ∉ l, v k j = 0) ∧
      (l.map fun i ↦ ExteriorAlgebra.ιMulti ℝ (2 * n i)
          (LinearMap.single ℝ U i ∘ complexToRealFamily (b i))).prod =
        ExteriorAlgebra.ιMulti ℝ (2 * N) (complexToRealFamily v) := by
  induction l with
  | nil => exact ⟨0, Fin.elim0, by simp, linearIndependent_empty_type, fun k ↦ k.elim0, by simp⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨N, v, hN, hv, hsupp, heq⟩ := ih hl.2
    refine ⟨n a + N, Fin.append (LinearMap.single ℂ U a ∘ b a) v, by simp [hN],
      linearIndependent_fin_append_single (hb a) hv fun k ↦ hsupp k a hl.1, fun k j hj ↦ ?_, ?_⟩
    · rw [List.mem_cons, not_or] at hj
      induction k using Fin.addCases with
      | left k => simp [hj.1]
      | right k => simpa using hsupp k j hj.2
    · -- The product is the exterior product of the appended real families, which is the real
      -- family underlying the appended complex family.
      have h := ιMulti_append_comp_complexToRealFamily (LinearMap.single ℂ U a) (b a) v rfl rfl
      simp only [Fin.cast_refl, Function.comp_id, LinearMap.coe_restrictScalars,
        LinearMap.coe_single] at h
      rw [List.map_cons, List.prod_cons, heq, ExteriorAlgebra.ιMulti_mul_ιMulti]
      simpa only [LinearMap.coe_single] using h

variable [∀ i, FiniteDimensional ℝ (U i)]

/-- **The ordered determinant line of a product respects complex orientations.** For complex vector
spaces `U i` and an enumeration `e` of the finite index set, the ordered identification
`⨂ᵢ det (U i) ≃ det (Πᵢ U i)` of real determinant lines (`TauCeti.detLinePiOrderedEquiv`) sends
`⨂ᵢ xᵢ`, for complex positive `xᵢ`, to a complex positive element. -/
theorem isComplexPositive_detLinePiOrderedEquiv_tprod [Fintype ι] {n : ℕ} (e : Fin n ≃ ι)
    {x : (i : ι) → detLine ℝ (U i)} (hx : ∀ i, IsComplexPositive (x i)) :
    IsComplexPositive (detLinePiOrderedEquiv ℝ U e (⨂ₜ[ℝ] i, x i)) := by
  have (i : ι) : FiniteDimensional ℂ (U i) := Module.Finite.of_restrictScalars_finite ℝ ℂ (U i)
  -- The complex positive element of `det (U i)` given by a complex basis `b i`.
  let b (i : ι) := Module.finBasis ℂ (U i)
  have hfr (i : ι) : finrank ℝ (U i) = 2 * finrank ℂ (U i) :=
    finrank_real_eq_two_mul_finrank_complex
  let c (i : ι) : detLine ℝ (U i) :=
    exteriorPower.ιMulti ℝ _ (complexToRealFamily ⇑(b i) ∘ Fin.cast (hfr i))
  have hc (i : ι) : IsComplexPositive (c i) :=
    isComplexPositive_ιMulti_complexToRealFamily (b i) (hfr i)
  -- Each `x i` is a positive multiple of `c i`, so it suffices to treat the `c i`.
  choose t ht hxt using fun i ↦ (hc i).exists_pos_smul_eq (hx i)
  have hx' : (⨂ₜ[ℝ] i, x i) = (∏ i, t i) • ⨂ₜ[ℝ] i, c i := by
    simp_rw [hxt]
    exact (PiTensorProduct.tprod ℝ).map_smul_univ t c
  rw [hx', map_smul]
  refine IsComplexPositive.smul ?_ (Finset.prod_pos fun i _ ↦ ht i)
  -- The image of `⨂ᵢ c i` is the exterior product of the real family underlying the concatenation
  -- of the complex bases, in the order of `e`.
  obtain ⟨N, v, hN, hv, -, heq⟩ := exists_linearIndependent_prod_ιMulti_single_complexToRealFamily
    (n := fun i ↦ finrank ℂ (U i)) (fun i ↦ (b i).linearIndependent)
    (List.nodup_ofFn.2 e.injective)
  have hN' : Fintype.card (Fin N) = finrank ℂ ((i : ι) → U i) := by
    rw [Fintype.card_fin, hN, List.map_ofFn, List.sum_ofFn, Module.finrank_pi_fintype]
    exact e.sum_comp fun i ↦ finrank ℂ (U i)
  refine (isComplexPositive_iff (basisOfLinearIndependentOfCardEqFinrank' v hv hN')).2
    ⟨1, one_pos, ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank', one_smul, ← heq,
    coe_detLinePiOrderedEquiv_tprod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun k ↦ ?_))
  simp only [c, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti,
    LinearMap.coe_single, ExteriorAlgebra.ιMulti_comp_cast, Function.comp_apply]

/-- **The determinant line of a product respects complex orientations.** For complex vector spaces
`U i` indexed by a finite set, the order-free identification `⨂ᵢ det (U i) ≃ det (Πᵢ U i)` of real
determinant lines (`TauCeti.detLinePiEquiv`, for the even real dimensions `h` of the `U i`) sends
`⨂ᵢ xᵢ`, for complex positive `xᵢ`, to a complex positive element. -/
theorem isComplexPositive_detLinePiEquiv_tprod [Fintype ι] (h : ∀ i, Even (finrank ℝ (U i)))
    {x : (i : ι) → detLine ℝ (U i)} (hx : ∀ i, IsComplexPositive (x i)) :
    IsComplexPositive (detLinePiEquiv ℝ U h (⨂ₜ[ℝ] i, x i)) := by
  rw [detLinePiEquiv_eq_detLinePiOrderedEquiv ℝ U h (Fintype.equivFin ι).symm]
  exact isComplexPositive_detLinePiOrderedEquiv_tprod _ hx

end TauCeti
