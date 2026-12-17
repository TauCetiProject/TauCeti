/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Augmentation
public import TauCeti.LinearAlgebra.Determinant.DirectSum.LinearMap

/-!
# Direct sums of surjective and of augmented maps

For linear maps `f : M → N` and `f' : M' → N'` with finite-dimensional kernels and cokernels, the
direct sum isomorphism `LinearMap.detLineProdMapEquiv : det (f ⊕ f') ≃ det f ⊗ det f'` splits the
determinant line of `f.prodMap f'`. This file reads that splitting through two other
identifications of determinant lines.

* **Surjective maps.** For onto maps the determinant line is that of the kernel
  (`LinearMap.detLineEquivOfSurjective`), and the kernel of `f.prodMap f'` is `ker f × ker f'`
  (`LinearMap.kerProdMapEquiv`). Read through these, the direct sum isomorphism is the product
  isomorphism `det (ker f) ⊗ det (ker f') ≃ det (ker f × ker f')` (`TauCeti.detLineProdEquiv`),
  with no sign: the Koszul sign of `LinearMap.detLineProdMapEquiv` involves the dimension of the
  cokernel of `f`, which is zero
  (`LinearMap.detLineProdMapEquiv_symm_detLineEquivOfSurjective_symm_tmul`).
* **Augmented maps.** Let `f` and `f'` be augmented by finitely many conditions `g : M → V` and
  `g' : M' → V'`, with `f.prod g` and `f'.prod g'` bijective, so that `det f ≃ det V` and
  `det f' ≃ det V'` (`LinearMap.detLineEquivOfBijectiveProd`). Then the direct sum `f.prodMap f'`,
  augmented by `g.prodMap g'`, is bijective as well (`LinearMap.bijective_prod_prodMap_iff`), and
  its identification `det (f.prodMap f') ≃ det (V × V')` is the product of the two: the direct sum
  of `x ∈ det f` and `x' ∈ det f'` goes to the image of the tensor product of their images under
  `TauCeti.detLineProdEquiv`, with no sign
  (`LinearMap.detLineEquivOfBijectiveProd_prodMap_detLineProdMapEquiv_symm_tmul`).

The second statement is the binary form of
`LinearMap.detLineEquivOfBijectiveProd_detLinePiMapOrderedEquiv_symm_tprod`, stated for the
direct sum isomorphism `LinearMap.detLineProdMapEquiv` through which canonical orientations of
direct sums of Fredholm operators are compared
(`TauCeti.IsComplexLinearMap.map_detLineCongrOfEq_canonicalDetLineOrientation_prodMap`). For a
configuration of two disjoint pseudoholomorphic curves through points, `f` and `f'` are the normal
operators of the components and `g`, `g'` the evaluations at the points each component carries.

## Main results

* `LinearMap.bijective_prod_prodMap_iff`: the direct sum of two augmented maps is bijective
  exactly when both are.
* `LinearMap.detLineProdMapEquiv_symm_detLineEquivOfSurjective_symm_tmul`: for onto maps, the
  direct sum isomorphism is the product isomorphism of the determinant lines of the kernels.
* `LinearMap.detLineEquivOfBijectiveProd_prodMap_detLineProdMapEquiv_symm_tmul`: the
  identification of a direct sum of bijective augmented maps splits as the product of the
  identifications of the summands.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (determinant line bundles).
-/

public section

open Module TensorProduct

namespace LinearMap

/-- **Augmented direct sums.** The direct sum `f.prodMap f'`, augmented by the direct sum of the
conditions `g.prodMap g'`, is bijective exactly when both augmented maps `f.prod g` and
`f'.prod g'` are. This is the binary form of `LinearMap.bijective_prod_piMap_iff`. -/
theorem bijective_prod_prodMap_iff {R M₁ M₂ N₁ N₂ V₁ V₂ : Type*} [Semiring R] [AddCommMonoid M₁]
    [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N₁] [Module R N₁]
    [AddCommMonoid N₂] [Module R N₂] [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂]
    [Module R V₂] (f : M₁ →ₗ[R] N₁) (f' : M₂ →ₗ[R] N₂) (g : M₁ →ₗ[R] V₁) (g' : M₂ →ₗ[R] V₂) :
    Function.Bijective ((f.prodMap f').prod (g.prodMap g')) ↔
      Function.Bijective (f.prod g) ∧ Function.Bijective (f'.prod g') := by
  have h : ⇑((f.prodMap f').prod (g.prodMap g')) =
      Equiv.prodProdProdComm N₁ V₁ N₂ V₂ ∘ Prod.map ⇑(f.prod g) ⇑(f'.prod g') := rfl
  rw [h, Equiv.comp_bijective, Prod.map_bijective]

variable {K : Type*} [Field K] {M N M' N' : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']
  {f : M →ₗ[K] N} {f' : M' →ₗ[K] N'}

/-! ### Surjective summands -/

section Surjective

variable [FiniteDimensional K (ker f)] [FiniteDimensional K (ker f')]
  [FiniteDimensional K (N ⧸ range f)] [FiniteDimensional K (N' ⧸ range f')]

/-- **Direct sums of onto maps.** For onto maps `f` and `f'`, whose determinant lines are those of
their kernels (`LinearMap.detLineEquivOfSurjective`), the direct sum isomorphism
`LinearMap.detLineProdMapEquiv` sends the element of `det (f.prodMap f')` corresponding to the
image of `a ⊗ a'` in `det (ker f × ker f')` (`TauCeti.detLineProdEquiv`), read in
`det (ker (f.prodMap f'))` through `LinearMap.kerProdMapEquiv`, to the tensor product of the
elements of `det f` and `det f'` corresponding to `a` and `a'`. -/
theorem detLineProdMapEquiv_symm_detLineEquivOfSurjective_symm_tmul (hf : Function.Surjective f)
    (hf' : Function.Surjective f') (a : TauCeti.detLine K (ker f))
    (a' : TauCeti.detLine K (ker f')) :
    (detLineProdMapEquiv f f').symm ((detLineEquivOfSurjective hf).symm a ⊗ₜ
        (detLineEquivOfSurjective hf').symm a') =
      (detLineEquivOfSurjective (surjective_prodMap hf hf')).symm
        ((kerProdMapEquiv f f').symm.detLineCongr
          (TauCeti.detLineProdEquiv K _ _ (a ⊗ₜ a'))) := by
  have hc := finrank_quotient_range_eq_zero_of_surjective hf
  have hc' := finrank_quotient_range_eq_zero_of_surjective hf'
  have hcc := finrank_quotient_range_eq_zero_of_surjective (surjective_prodMap hf hf')
  -- Each element of the determinant line of an onto map is the kernel factor tensored with the
  -- functional taking the value `1` at the empty exterior product of the zero cokernel.
  rw [detLineEquivOfSurjective_symm_apply hf a _ (Fin.elim0 ∘ Fin.cast hc)
      (TauCeti.detLineEquivOfFinrankEqZero_ιMulti hc _),
    detLineEquivOfSurjective_symm_apply hf' a' _ (Fin.elim0 ∘ Fin.cast hc')
      (TauCeti.detLineEquivOfFinrankEqZero_ιMulti hc' _),
    detLineProdMapEquiv_symm_tmul f f' (kerProdMapEquiv f f').symm
      (coe_kerProdMapEquiv_symm_apply f f') (cokerProdMapEquiv f f').symm
      (cokerProdMapEquiv_symm_mk f f'),
    show (-1 : K) ^ (finrank K (N ⧸ range f) * finrank K (ker f')) = 1 by simp [hc], one_smul,
    TauCeti.detLineTensorDualProdEquiv_tmul, TensorProduct.congr_tmul]
  refine (detLineEquivOfSurjective_symm_apply _ _ _ (Fin.elim0 ∘ Fin.cast hcc) ?_).symm
  -- The product of the two functionals takes the value `1` at the empty exterior product of the
  -- zero cokernel of `f.prodMap f'`, which is the product of the empty exterior products of the
  -- cokernels of `f` and `f'`.
  have hγ : (cokerProdMapEquiv f f').symm.detLineCongr.symm
      (exteriorPower.ιMulti K _ (Fin.elim0 ∘ Fin.cast hcc)) =
        TauCeti.detLineProdEquiv K _ _ ((TauCeti.detLineEquivOfFinrankEqZero hc).symm 1 ⊗ₜ
          (TauCeti.detLineEquivOfFinrankEqZero hc').symm 1) := by
    refine Subtype.ext ?_
    rw [LinearEquiv.detLineCongr_symm, LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _
        (exteriorPower.ιMulti_apply_coe _ _ _), TauCeti.detLineEquivOfFinrankEqZero_symm_one,
      TauCeti.detLineEquivOfFinrankEqZero_symm_one, TauCeti.coe_detLineProdEquiv_tmul,
      ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast hcc.symm, ExteriorAlgebra.ιMulti_zero_apply,
      ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast
        (show 0 = finrank K (N ⧸ range f) + finrank K (N' ⧸ range f') by omega),
      ExteriorAlgebra.ιMulti_zero_apply]
  rw [LinearEquiv.dualMap_apply, hγ, TauCeti.detLineDualProdEquiv_tmul_apply]
  simp

end Surjective

/-! ### Augmented summands -/

section Augmented

variable {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup V']
  [Module K V'] [FiniteDimensional K V'] {g : M →ₗ[K] V} {g' : M' →ₗ[K] V'}
  [FiniteDimensional K (ker f)] [FiniteDimensional K (ker f')]
  [FiniteDimensional K (N ⧸ range f)] [FiniteDimensional K (N' ⧸ range f')]

/-- **The identification of a direct sum of augmented maps splits.** If the augmented maps
`f.prod g` and `f'.prod g'` are bijective, so is the direct sum `f.prodMap f'` augmented by
`g.prodMap g'` (`LinearMap.bijective_prod_prodMap_iff`), and its identification
`det (f.prodMap f') ≃ det (V × V')` (`LinearMap.detLineEquivOfBijectiveProd`) sends the direct sum
of `x ∈ det f` and `x' ∈ det f'` (`LinearMap.detLineProdMapEquiv`) to the image under
`TauCeti.detLineProdEquiv` of the tensor product of the images of `x` in `det V` and of `x'` in
`det V'`. -/
theorem detLineEquivOfBijectiveProd_prodMap_detLineProdMapEquiv_symm_tmul
    (h : Function.Bijective (f.prod g)) (h' : Function.Bijective (f'.prod g')) (x : f.detLine)
    (x' : f'.detLine) :
    (f.prodMap f').detLineEquivOfBijectiveProd (g.prodMap g')
        ((bijective_prod_prodMap_iff f f' g g').2 ⟨h, h'⟩)
        ((detLineProdMapEquiv f f').symm (x ⊗ₜ x')) =
      TauCeti.detLineProdEquiv K V V'
        (f.detLineEquivOfBijectiveProd g h x ⊗ₜ f'.detLineEquivOfBijectiveProd g' h' x') := by
  -- Both augmented maps are onto in their first component; read every determinant line through
  -- the kernels.
  have hf : Function.Surjective f := Prod.fst_surjective.comp h.2
  have hf' : Function.Surjective f' := Prod.fst_surjective.comp h'.2
  obtain ⟨a, rfl⟩ := (detLineEquivOfSurjective hf).symm.surjective x
  obtain ⟨a', rfl⟩ := (detLineEquivOfSurjective hf').symm.surjective x'
  rw [detLineProdMapEquiv_symm_detLineEquivOfSurjective_symm_tmul hf hf' a a']
  simp only [detLineEquivOfBijectiveProd_eq_detLineEquivOfSurjective_trans,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  -- On the kernels, the conditions of the direct sum act as the product of the conditions.
  rw [← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans, ← TensorProduct.congr_tmul,
    ← TauCeti.detLineCongr_prodCongr_detLineProdEquiv]
  congr 2
  ext ⟨k, k'⟩ <;> simp

end Augmented

end LinearMap
