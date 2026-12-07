/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.GroupTheory.Perm.KoszulSign
public import TauCeti.LinearAlgebra.Determinant.Line
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.SimpleModule.Rank
import TauCeti.LinearAlgebra.ExteriorPower.Pi
import TauCeti.RingTheory.GradedAlgebra.Supercommutativity.Permutation

/-!
# Determinant lines of finite products

For two finite-dimensional spaces the determinant line of a product is the tensor product of the
determinant lines, `det U ⊗ det W ≃ det (U × W)` (`TauCeti.detLineProdEquiv`), and exchanging the
factors costs the sign `(-1) ^ (dim U * dim W)`
(`TauCeti.detLineCongr_prodComm_detLineProdEquiv`). This file treats a finite family of spaces
`U i`.

An enumeration `e : Fin n ≃ ι` of the index set orders the family, and gives the **ordered
determinant isomorphism**

`⨂ᵢ det (U i) ≃ det (Πᵢ U i)` (`TauCeti.detLinePiOrderedEquiv`),

with the unordered tensor product `PiTensorProduct`. It sends `⨂ᵢ ωᵢ` to the exterior product
`ω_{e 0} ∧ ⋯ ∧ ω_{e (n - 1)}` of the images of the `ωᵢ` under the inclusions `U i → Πⱼ U j`,
in the order of `e` (`TauCeti.coe_detLinePiOrderedEquiv_tprod`). Listing the factors in the order
of a permutation `σ` instead multiplies it by the Koszul sign `σ.koszulSign` of the dimensions
(`Equiv.Perm.koszulSign`), the product of `(-1) ^ (dim U i * dim U j)` over the pairs of factors
whose order `σ` reverses (`TauCeti.detLinePiOrderedEquiv_perm_trans`). This is the permutation law
of ordered determinant lines. The ordered isomorphism is natural for isomorphisms of the factors
(`TauCeti.detLineCongr_piCongrRight_detLinePiOrderedEquiv`).

When every `U i` has even dimension all these signs are `+1`, and the isomorphism needs no ordering
at all: the isomorphism `TauCeti.detLinePiEquiv` sends `⨂ᵢ ωᵢ` to the exterior product of the
images of the `ωᵢ` computed in the center of the exterior algebra, without an enumeration, and it
agrees with the ordered isomorphism of every enumeration
(`TauCeti.detLinePiEquiv_eq_detLinePiOrderedEquiv`). Elements of even exterior degree are central
(`TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even`).

This is how orientations of finitely many spaces, for instance the tangent spaces of the moduli
spaces of the components of a configuration of pseudoholomorphic curves, or the kernel and
cokernel of operators on the pieces of a broken configuration, orient their product. In general
this requires an order of the factors; for even-dimensional factors, such as the tangent spaces of
the moduli of complex-oriented components, it does not.

## Main results

* `TauCeti.detLinePiOrderedEquiv`: for an enumeration `e` of the index set, the isomorphism
  `⨂ᵢ det (U i) ≃ det (Πᵢ U i)`, with value `TauCeti.coe_detLinePiOrderedEquiv_tprod`.
* `TauCeti.detLinePiOrderedEquiv_perm_trans`: reordering the factors by `σ` multiplies it by the
  Koszul sign of `σ` on the dimensions of the factors.
* `TauCeti.detLineCongr_piCongrRight_detLinePiOrderedEquiv`: it is natural for isomorphisms of the
  factors.
* `TauCeti.detLinePiEquiv`: for even-dimensional `U i`, the order-free isomorphism
  `⨂ᵢ det (U i) ≃ det (Πᵢ U i)`.
* `TauCeti.detLinePiEquiv_eq_detLinePiOrderedEquiv`, `TauCeti.coe_detLinePiEquiv_tprod`: it is the
  ordered isomorphism of any enumeration of the index set.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (determinant line bundles).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Module
open scoped TensorProduct

namespace TauCeti

variable (K : Type*) [Field K] {ι : Type*} [DecidableEq ι] (U : ι → Type*)
  [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]

section Ordered

variable [∀ i, FiniteDimensional K (U i)] [Fintype ι] {n : ℕ}

/-- The multilinear map `(ωₖ)ₖ ↦ ω₀ ∧ ⋯ ∧ ω_{n - 1}` from the determinant lines of the `U (e k)`
to that of `Πᵢ U i`, through the inclusions of the factors, in the order of `Fin n`. -/
private def detLinePiOrderedMultilinear (e : Fin n ≃ ι) :
    ((k : Fin n) → detLine K (U (e k))) →ₘₗ[K] detLine K ((i : ι) → U i) :=
  ((MultilinearMap.mkPiAlgebraFin K n (ExteriorAlgebra K ((i : ι) → U i))).compLinearMap
      fun k ↦ (ExteriorAlgebra.map (LinearMap.single K U (e k))).toLinearMap ∘ₗ
        (⋀[K]^(finrank K (U (e k))) (U (e k))).subtype).codRestrict _ fun x ↦ by
    have h := SetLike.list_prod_ofFn_mem_graded (A := fun j : ℕ ↦ ⋀[K]^j ((i : ι) → U i))
      (fun k ↦ finrank K (U (e k))) _ fun k ↦
        (LinearMap.single K U (e k)).exteriorAlgebra_map_mem_exteriorPower (x k).property
    rwa [List.sum_ofFn, e.sum_comp (fun i ↦ finrank K (U i)), ← Module.finrank_pi_fintype] at h

private theorem coe_detLinePiOrderedMultilinear_apply (e : Fin n ≃ ι)
    (x : (k : Fin n) → detLine K (U (e k))) :
    (detLinePiOrderedMultilinear K U e x : ExteriorAlgebra K ((i : ι) → U i)) =
      (List.ofFn fun k ↦ ExteriorAlgebra.map (LinearMap.single K U (e k))
        (x k : ExteriorAlgebra K (U (e k)))).prod :=
  MultilinearMap.mkPiAlgebraFin_apply (R := K) _

/-- `PiTensorProduct.lift (detLinePiOrderedMultilinear K U e)` is bijective: it is a map between
lines (`LinearMap.bijective_of_ne_zero`), nonzero on the tensor product of the exterior products
of bases. -/
private theorem bijective_lift_detLinePiOrderedMultilinear (e : Fin n ≃ ι) :
    Function.Bijective (PiTensorProduct.lift (detLinePiOrderedMultilinear K U e)) := by
  set f := PiTensorProduct.lift (detLinePiOrderedMultilinear K U e)
  -- The source is a line: it has a basis indexed by the one-point type `Πₖ Fin 1`.
  let b := Basis.piTensorProduct fun k ↦
    finBasisOfFinrankEq K (detLine K (U (e k))) (finrank_detLine K (U (e k)))
  have : IsSimpleModule K (⨂[K] k, detLine K (U (e k))) :=
    isSimpleModule_iff_finrank_eq_one.2 (by simp [Module.finrank_eq_card_basis b])
  have : IsSimpleModule K (detLine K ((i : ι) → U i)) :=
    isSimpleModule_iff_finrank_eq_one.2 (finrank_detLine K _)
  -- `f` does not vanish on the tensor product of the exterior products of bases.
  refine LinearMap.bijective_of_ne_zero (M := ⨂[K] k, detLine K (U (e k)))
    (N := detLine K ((i : ι) → U i)) fun hf ↦ ?_
  obtain ⟨N, v, hv, -, heq⟩ :=
    ExteriorAlgebra.exists_linearIndependent_prod_ιMulti_single_eq_ιMulti
      (fun i ↦ (Module.finBasis K (U i)).linearIndependent) (List.nodup_ofFn.2 e.injective)
  refine (exteriorPower.ιMulti_ne_zero_iff v).2 hv (Subtype.ext ?_)
  rw [exteriorPower.ιMulti_apply_coe, ← heq, ZeroMemClass.coe_zero, List.map_ofFn]
  calc _ = (f (⨂ₜ[K] k, exteriorPower.ιMulti K _ (Module.finBasis K (U (e k)))) :
        ExteriorAlgebra K ((i : ι) → U i)) := by
        rw [PiTensorProduct.lift.tprod, coe_detLinePiOrderedMultilinear_apply]
        simp [Function.comp_def, ExteriorAlgebra.map_apply_ιMulti]
    _ = 0 := by rw [hf, LinearMap.zero_apply, ZeroMemClass.coe_zero]

/-- **The ordered determinant line of a finite product.** For an enumeration `e : Fin n ≃ ι` of the
index set, the determinant line of `Πᵢ U i` is the tensor product of the determinant lines of the
`U i`: `⨂ᵢ det (U i) ≃ det (Πᵢ U i)`. It sends `⨂ᵢ ωᵢ` to the exterior product
`ω_{e 0} ∧ ⋯ ∧ ω_{e (n - 1)}` of the images of the `ωᵢ` under the inclusions of the factors
(`TauCeti.coe_detLinePiOrderedEquiv_tprod`). Changing the enumeration changes it by a Koszul sign
(`TauCeti.detLinePiOrderedEquiv_perm_trans`). -/
def detLinePiOrderedEquiv (e : Fin n ≃ ι) :
    (⨂[K] i, detLine K (U i)) ≃ₗ[K] detLine K ((i : ι) → U i) :=
  PiTensorProduct.reindex K (fun i ↦ detLine K (U i)) e.symm ≪≫ₗ
    LinearEquiv.ofBijective _ (bijective_lift_detLinePiOrderedMultilinear K U e)

/-- `TauCeti.detLinePiOrderedEquiv K U e` sends `⨂ᵢ ωᵢ` to the exterior product of the images of
the `ωᵢ` under the inclusions of the factors, in the order of `e`. -/
@[simp]
theorem coe_detLinePiOrderedEquiv_tprod (e : Fin n ≃ ι) (x : (i : ι) → detLine K (U i)) :
    (detLinePiOrderedEquiv K U e (⨂ₜ[K] i, x i) : ExteriorAlgebra K ((i : ι) → U i)) =
      (List.ofFn fun k ↦ ExteriorAlgebra.map (LinearMap.single K U (e k))
        (x (e k) : ExteriorAlgebra K (U (e k)))).prod := by
  simp [detLinePiOrderedEquiv, coe_detLinePiOrderedMultilinear_apply]

/-- **The permutation law of ordered determinant lines.** Listing the factors in the order
`e (σ 0), …, e (σ (n - 1))` instead of `e 0, …, e (n - 1)` multiplies the ordered determinant
isomorphism by the Koszul sign `σ.koszulSign` of the dimensions of the factors: the product of the
signs `(-1) ^ (dim U i * dim U j)` over the pairs of factors whose order `σ` reverses. -/
theorem detLinePiOrderedEquiv_perm_trans (σ : Equiv.Perm (Fin n)) (e : Fin n ≃ ι)
    (t : ⨂[K] i, detLine K (U i)) :
    detLinePiOrderedEquiv K U (σ.trans e) t =
      ((σ.koszulSign (fun k ↦ finrank K (U (e k))) : ℤ) : K) • detLinePiOrderedEquiv K U e t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, map_smul, smul_comm]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_detLinePiOrderedEquiv_tprod, Submodule.coe_smul, coe_detLinePiOrderedEquiv_tprod,
      Int.cast_smul_eq_zsmul, ← Units.smul_def]
    refine list_prod_ofFn_comp_perm_of_mul_eq_uzpow_smul_mul
      (ℬ := fun j : ℕ ↦ ⋀[K]^j ((i : ι) → U i)) (fun ha hb ↦ ?_)
      (fun k ↦ (LinearMap.single K U (e k)).exteriorAlgebra_map_mem_exteriorPower
        (x (e k)).property) σ
    -- Elements of exterior degrees `p` and `q` commute up to `(-1) ^ (p * q)`.
    simp [ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem ha hb, Units.smul_def, mul_comm,
      Algebra.smul_def]
  | add t s ht hs => rw [map_add, map_add, ht, hs, smul_add]

/-- The permutation law of ordered determinant lines, for the inverse isomorphisms: the Koszul
sign is its own inverse. -/
theorem detLinePiOrderedEquiv_symm_perm_trans (σ : Equiv.Perm (Fin n)) (e : Fin n ≃ ι)
    (y : detLine K ((i : ι) → U i)) :
    (detLinePiOrderedEquiv K U (σ.trans e)).symm y =
      ((σ.koszulSign (fun k ↦ finrank K (U (e k))) : ℤ) : K) •
        (detLinePiOrderedEquiv K U e).symm y := by
  rw [LinearEquiv.symm_apply_eq, detLinePiOrderedEquiv_perm_trans, map_smul,
    LinearEquiv.apply_symm_apply, smul_smul]
  simp [← Int.cast_mul, ← Units.val_mul]

/-- **Naturality of `TauCeti.detLinePiOrderedEquiv`.** For isomorphisms `g i : U i ≃ V i` of the
factors, the isomorphism `det (Πᵢ U i) ≃ det (Πᵢ V i)` induced by their product takes
`detLinePiOrderedEquiv K U e t` to `detLinePiOrderedEquiv K V e` of the image of `t` under the
tensor product of the isomorphisms `det (U i) ≃ det (V i)` induced by the `g i`, for the same
enumeration `e`. -/
theorem detLineCongr_piCongrRight_detLinePiOrderedEquiv {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    (g : ∀ i, U i ≃ₗ[K] V i) (e : Fin n ≃ ι) (t : ⨂[K] i, detLine K (U i)) :
    (LinearEquiv.piCongrRight g).detLineCongr (detLinePiOrderedEquiv K U e t) =
      detLinePiOrderedEquiv K V e (PiTensorProduct.congr (fun i ↦ (g i).detLineCongr) t) := by
  -- The inclusion of the `i`th factor commutes with the isomorphisms.
  have hsingle (i : ι) : LinearMap.single K V i ∘ₗ (g i).toLinearMap =
      (LinearEquiv.piCongrRight g).toLinearMap ∘ₗ LinearMap.single K U i := by
    ext x j
    exact (Pi.apply_single (fun i ↦ g i) (fun _ ↦ map_zero _) i x j).symm
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, map_smul, map_smul, map_smul, PiTensorProduct.congr_tprod]
    refine congrArg (r • ·) (Subtype.ext ?_)
    rw [coe_detLinePiOrderedEquiv_tprod, LinearEquiv.coe_detLineCongr,
      coe_detLinePiOrderedEquiv_tprod, map_list_prod, List.map_ofFn]
    refine congrArg _ (List.ofFn_inj.2 (funext fun k ↦ ?_))
    simp only [Function.comp_apply, LinearEquiv.coe_detLineCongr, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, hsingle]
  | add t s ht hs => simp only [map_add, ht, hs]

end Ordered

section Even

/-- The inclusion `det (U i) → ⋀ (Πⱼ U j)` induced by the inclusion of the `i`th factor, with
values in the center of the exterior algebra since `U i` has even dimension. -/
private def detLineSingle (h : ∀ i, Even (finrank K (U i))) (i : ι) :
    detLine K (U i) →ₗ[K] Subalgebra.center K (ExteriorAlgebra K ((i : ι) → U i)) where
  toFun x := ⟨ExteriorAlgebra.map (LinearMap.single K U i) (x : ExteriorAlgebra K (U i)),
    ExteriorAlgebra.mem_center_of_mem_of_even
      ((LinearMap.single K U i).exteriorAlgebra_map_mem_exteriorPower x.property) (h i)⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' r x := Subtype.ext (by simp)

private theorem coe_detLineSingle_apply (h : ∀ i, Even (finrank K (U i))) (i : ι)
    (x : detLine K (U i)) :
    (detLineSingle K U h i x : ExteriorAlgebra K ((i : ι) → U i)) =
      ExteriorAlgebra.map (LinearMap.single K U i) (x : ExteriorAlgebra K (U i)) :=
  (rfl)

/-- The product over a finite set of the images of elements of the determinant lines lies in the
exterior power of the sum of their dimensions. -/
private theorem coe_prod_detLineSingle_mem (h : ∀ i, Even (finrank K (U i)))
    (x : (i : ι) → detLine K (U i)) (s : Finset ι) :
    ((∏ i ∈ s, detLineSingle K U h i (x i) : Subalgebra.center K _) :
        ExteriorAlgebra K ((i : ι) → U i)) ∈ ⋀[K]^(∑ i ∈ s, finrank K (U i)) ((i : ι) → U i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Subalgebra.coe_mul]
    exact SetLike.mul_mem_graded
      ((LinearMap.single K U a).exteriorAlgebra_map_mem_exteriorPower (x a).property) ih

variable [∀ i, FiniteDimensional K (U i)] [Fintype ι] {n : ℕ}

/-- The multilinear map `(ωᵢ)ᵢ ↦ ∏ᵢ ωᵢ` from the determinant lines of the `U i` to that of
`Πᵢ U i`, the product being taken in the center of the exterior algebra. -/
private def detLinePiMultilinear (h : ∀ i, Even (finrank K (U i))) :
    ((i : ι) → detLine K (U i)) →ₘₗ[K] detLine K ((i : ι) → U i) :=
  ((Subalgebra.center K _).val.toLinearMap.compMultilinearMap
      ((MultilinearMap.mkPiAlgebra K ι (Subalgebra.center K _)).compLinearMap
        (detLineSingle K U h))).codRestrict _ fun x ↦ by
    simpa [MultilinearMap.mkPiAlgebra_apply, Module.finrank_pi_fintype] using
      coe_prod_detLineSingle_mem K U h x Finset.univ

/-- `PiTensorProduct.lift (detLinePiMultilinear K U h)` is the ordered determinant isomorphism of
every enumeration `e` of the index set: the product in the center of the exterior algebra may be
computed in the order of `e`. -/
private theorem lift_detLinePiMultilinear (h : ∀ i, Even (finrank K (U i))) (e : Fin n ≃ ι) :
    PiTensorProduct.lift (detLinePiMultilinear K U h) = (detLinePiOrderedEquiv K U e).toLinearMap :=
  PiTensorProduct.ext <| MultilinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
      LinearEquiv.coe_toLinearMap, coe_detLinePiOrderedEquiv_tprod, detLinePiMultilinear,
      MultilinearMap.codRestrict_apply_coe, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, ← e.prod_comp, ← List.prod_ofFn, AlgHom.toLinearMap_apply,
      map_list_prod, List.map_ofFn, Function.comp_def, Subalgebra.coe_val, coe_detLineSingle_apply]

/-- **The determinant line of a product of even-dimensional spaces.** If every `U i` has even
dimension, the determinant line of `Πᵢ U i` is the tensor product of the determinant lines of the
`U i`, over the unordered index set: `⨂ᵢ det (U i) ≃ det (Πᵢ U i)`. It sends `⨂ᵢ ωᵢ` to the
exterior product of the images of the `ωᵢ` under the inclusions of the factors, which may be
taken in any order (`TauCeti.coe_detLinePiEquiv_tprod`). -/
def detLinePiEquiv (h : ∀ i, Even (finrank K (U i))) :
    (⨂[K] i, detLine K (U i)) ≃ₗ[K] detLine K ((i : ι) → U i) :=
  LinearEquiv.ofBijective (PiTensorProduct.lift (detLinePiMultilinear K U h)) <| by
    rw [lift_detLinePiMultilinear K U h (Fintype.equivFin ι).symm]
    exact LinearEquiv.bijective _

/-- For even-dimensional factors, the order-free isomorphism `TauCeti.detLinePiEquiv` is the
ordered determinant isomorphism of every enumeration of the index set. -/
theorem detLinePiEquiv_eq_detLinePiOrderedEquiv (h : ∀ i, Even (finrank K (U i)))
    (e : Fin n ≃ ι) : detLinePiEquiv K U h = detLinePiOrderedEquiv K U e :=
  LinearEquiv.toLinearMap_injective (lift_detLinePiMultilinear K U h e)

/-- **The permutation law for even-dimensional factors.** `TauCeti.detLinePiEquiv` sends `⨂ᵢ ωᵢ` to
the exterior product of the images of the `ωᵢ` under the inclusions of the factors, taken in the
order of any enumeration `e` of the index set. In particular this product does not depend on
`e`. -/
theorem coe_detLinePiEquiv_tprod (h : ∀ i, Even (finrank K (U i)))
    (x : (i : ι) → detLine K (U i)) (e : Fin n ≃ ι) :
    (detLinePiEquiv K U h (⨂ₜ[K] i, x i) : ExteriorAlgebra K ((i : ι) → U i)) =
      (List.ofFn fun k ↦ ExteriorAlgebra.map (LinearMap.single K U (e k))
        (x (e k) : ExteriorAlgebra K (U (e k)))).prod := by
  rw [detLinePiEquiv_eq_detLinePiOrderedEquiv K U h e, coe_detLinePiOrderedEquiv_tprod]

end Even

end TauCeti
