/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule
import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Corestrict
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Triangular
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.Order.Hom.PowersetCard

/-!
# Weights of exterior powers and of determinant lines

Let `π : C → k[X]` present a homomorphism `D(X) → G` from a diagonalizable group, and let `V` be a
representation of `G`. A wedge `v₁ ∧ ⋯ ∧ vₙ` of vectors of weights `x₁, …, xₙ` has the weight
`x₁ ⋯ xₙ`, the sum of the `xᵢ` in additive notation. So `D(X)` acts on the determinant line of a
stable subspace `N` of dimension `d`, the image of `⋀ᵈ N` in `⋀ᵈ V`, through one character: the
product of the weights of `N`, each as often as the dimension of its weight space in `N`. This
character is `TauCeti.DiagonalizableGroup.detWeight π N`.

A subspace `N` is stable under `D(X)` exactly when it is the sum of its intersections with the
weight spaces of `V`; the results below take stability in this form. The facts about such subspaces
are in `TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Subcomodule`.

## Main declarations

* `TauCeti.DiagonalizableGroup.ιMulti_mem_weightSpace_exteriorPower`: weights add on wedges.
* `Module.Basis.exteriorPower_mem_diagonalizableGroupWeightSpace`: the weights of the basis of an
  exterior power given by a basis of weight vectors.
* `TauCeti.DiagonalizableGroup.detWeight`: the product of the weights of a subspace, with
  multiplicities. It is the product of the weights of any basis of weight vectors
  (`TauCeti.DiagonalizableGroup.detWeight_eq_prod`), and is computed for a sum of weight spaces in
  `TauCeti.DiagonalizableGroup.detWeight_biSup_weightSpace`, or
  `Module.Basis.detWeight_biSup_diagonalizableGroupWeightSpace_eq_prod` in a basis of weight
  vectors, and for the line of a weight vector in
  `TauCeti.DiagonalizableGroup.detWeight_span_singleton`.
* `TauCeti.DiagonalizableGroup.det_eq_map_detWeight`: an endomorphism of a stable subspace `N` that
  acts on the vectors of weight `x` by `χ x`, where `χ` is multiplicative, has determinant
  `χ (detWeight π N)`.
* `TauCeti.DiagonalizableGroup.detWeight_sup`: the determinant weight of the sum of two independent
  stable subspaces is the product of their determinant weights.
* `TauCeti.DiagonalizableGroup.range_exteriorPower_map_subtype_le_weightSpace`: the determinant
  line of a stable subspace `N` has the weight `detWeight π N`.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, §31.4.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §2.11.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

section Wedge

variable {R C V X : Type*} [CommRing R] [CommSemiring C] [Bialgebra R C]
  [AddCommGroup V] [Module R V] [Comodule R C V] [CommMonoid X]

attribute [local instance] Comodule.exteriorPower

/-- **Weights add on wedges.** For a bialgebra morphism `π : C → R[X]`, the wedge of vectors `vᵢ`
of weights `xᵢ` is a vector of weight `∏ xᵢ` of the exterior-power comodule. -/
theorem ιMulti_mem_weightSpace_exteriorPower (π : C →ₐc[R] MonoidAlgebra R X) {n : ℕ}
    {x : Fin n → X} {v : Fin n → V} (hv : ∀ i, v i ∈ weightSpace V π.toCoalgHom (x i)) :
    exteriorPower.ιMulti R n v ∈ weightSpace (⋀[R]^n V) π.toCoalgHom (∏ i, x i) := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π.toCoalgHom
  replace hv (i : Fin n) :
      Comodule.exteriorAlgebraCoact R (MonoidAlgebra R X) V (ExteriorAlgebra.ι R (v i)) =
        ExteriorAlgebra.ι R (v i) ⊗ₜ MonoidAlgebra.single (x i) 1 := by
    have h := hv i
    rw [weightSpace_eq_comoduleWeightSpace, Comodule.mem_weightSpace] at h
    rw [Comodule.exteriorAlgebraCoact_ι, h, LinearMap.rTensor_tmul]
  rw [weightSpace_eq_comoduleWeightSpace, ← Comodule.exteriorPower_corestrict π n,
    Comodule.mem_weightSpace, Comodule.exteriorPower_coact]
  -- Compare the two sides in the exterior algebra, where the coaction is multiplicative.
  apply DirectSum.subtype_rTensor_injective (fun i : ℕ ↦ ⋀[R]^i V) (MonoidAlgebra R X) n
  rw [Comodule.subtype_rTensor_exteriorPowerCoact, LinearMap.rTensor_tmul,
    Submodule.subtype_apply, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  have hprod (l : List (Fin n)) :
      Comodule.exteriorAlgebraCoact R (MonoidAlgebra R X) V
          (l.map fun i ↦ ExteriorAlgebra.ι R (v i)).prod =
        (l.map fun i ↦ ExteriorAlgebra.ι R (v i)).prod ⊗ₜ
          MonoidAlgebra.single (l.map x).prod 1 := by
    induction l with
    | nil => simp [Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, hv, ih, Algebra.TensorProduct.tmul_mul_tmul,
        MonoidAlgebra.single_mul_single, one_mul, List.map_cons, List.prod_cons]
  simpa [List.ofFn_eq_map, ← List.prod_ofFn] using hprod (List.finRange n)

/-- In a basis of weight vectors of `V`, the wedge of the vectors indexed by a set `s` with `n`
elements has weight `∏ i ∈ s, x i`. -/
theorem _root_.Module.Basis.exteriorPower_mem_diagonalizableGroupWeightSpace
    (π : C →ₐc[R] MonoidAlgebra R X) {ι : Type*} [LinearOrder ι] (b : Basis ι R V) {x : ι → X}
    (hb : ∀ i, b i ∈ weightSpace V π.toCoalgHom (x i)) {n : ℕ} (s : Set.powersetCard ι n) :
    b.exteriorPower n s ∈ weightSpace (⋀[R]^n V) π.toCoalgHom (∏ i ∈ s.val, x i) := by
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    ← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm]
  exact ιMulti_mem_weightSpace_exteriorPower π fun j ↦ hb _

end Wedge

section DetWeight

variable {k C V X : Type*} [Field k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommGroup V] [Module k V] [Comodule k C V] [CommMonoid X]
  {π : C →ₗc[k] MonoidAlgebra k X} {N : Submodule k V}

variable (π N) in
/-- **The weight of the determinant of a subspace**: the product of the weights `x` of `N`, each as
often as the dimension of the `x`-weight space of `N`. In additive notation it is the sum of the
weights of `N`, with multiplicities. It is meant for `N` of finite dimension. In general, an
infinite-dimensional weight space of `N` counts with exponent `0`, and the product has the junk
value `1` when infinitely many of the powers `x ^ finrank k (N ⊓ weightSpace V π x)` differ from
`1`. -/
noncomputable def detWeight : X :=
  ∏ᶠ x, x ^ finrank k (N ⊓ weightSpace V π x : Submodule k V)

variable (π N) in
/-- The defining formula of `detWeight`. -/
theorem detWeight_def :
    detWeight π N = ∏ᶠ x, x ^ finrank k (N ⊓ weightSpace V π x : Submodule k V) :=
  (rfl)

/-- `detWeight π N` is the product of the weights of any basis of `N` of weight vectors. -/
theorem detWeight_eq_prod {ι : Type*} [Fintype ι] (b : Basis ι k N) {x : ι → X}
    (hb : ∀ i, (b i : V) ∈ weightSpace V π (x i)) : detWeight π N = ∏ i, x i := by
  classical
  have h (y : X) : y ^ finrank k (N ⊓ weightSpace V π y : Submodule k V) =
      y ^ (Finset.univ.filter fun i ↦ x i = y).card := by
    rw [finrank_inf_weightSpace_eq_card b hb, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [detWeight_def, finprod_congr h, finprod_eq_prod_of_mulSupport_subset
    (s := Finset.univ.image x)]
  · exact (Finset.prod_comp id x).symm
  · refine Function.mulSupport_subset_iff'.mpr fun y hy ↦ ?_
    rw [Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ hy (by simp [← hi]), Finset.card_empty,
      pow_zero]

/-- **The determinant of the action on a stable subspace.** Let `N` be a finite-dimensional subspace
which is the sum of its intersections with the weight spaces, and let `χ` be a multiplicative
function on `X`, for instance the evaluation of characters at a point of `D(X)`. An endomorphism of
`N` that multiplies the vectors of weight `x` by `χ x` has determinant `χ (detWeight π N)`. -/
theorem det_eq_map_detWeight [FiniteDimensional k N] (hN : N = ⨆ x, N ⊓ weightSpace V π x)
    (χ : X →* k) (f : Module.End k N)
    (hf : ∀ x, ∀ v : N, (v : V) ∈ weightSpace V π x → f v = χ x • v) :
    LinearMap.det f = χ (detWeight π N) := by
  obtain ⟨x, b, hb⟩ := exists_basis_mem_weightSpace_of_eq_iSup hN
  have h := b.det_comp f b
  rw [b.det_self, mul_one, b.det_eq_prod_of_sub_smul_mem_span_image_apply_lt (fun _ ↦ 0)
    (c := fun i ↦ χ (x i)) fun i ↦ by simp [hf _ _ (hb i)]] at h
  rw [← h, detWeight_eq_prod b hb, map_prod]

/-- The determinant weight of the span of linearly independent weight vectors is the product of
their weights. -/
theorem detWeight_span_range {ι : Type*} [Fintype ι] {v : ι → V} (hv : LinearIndependent k v)
    {x : ι → X} (hx : ∀ i, v i ∈ weightSpace V π (x i)) :
    detWeight π (Submodule.span k (Set.range v)) = ∏ i, x i :=
  detWeight_eq_prod (Basis.span hv) fun i ↦ by rw [Basis.span_apply]; exact hx i

/-- The determinant weight of the line of a nonzero weight vector is the weight of the vector. -/
theorem detWeight_span_singleton {v : V} (hv : v ≠ 0) {x : X} (hx : v ∈ weightSpace V π x) :
    detWeight π (k ∙ v) = x := by
  simpa using detWeight_span_range (v := fun _ : Unit ↦ v) (LinearIndependent.of_subsingleton () hv)
    fun _ ↦ hx

/-- **The determinant weight is multiplicative on independent sums**: for two finite-dimensional
subspaces with trivial intersection, each stable under `D(X)` in the sense that it is the sum of its
intersections with the weight spaces, the determinant weight of the sum is the product of the
determinant weights. -/
theorem detWeight_sup {N' : Submodule k V} [FiniteDimensional k N] [FiniteDimensional k N']
    (hN : N = ⨆ x, N ⊓ weightSpace V π x) (hN' : N' = ⨆ x, N' ⊓ weightSpace V π x)
    (h : Disjoint N N') : detWeight π (N ⊔ N') = detWeight π N * detWeight π N' := by
  obtain ⟨x, b, hb⟩ := exists_basis_mem_weightSpace_of_eq_iSup hN
  obtain ⟨x', b', hb'⟩ := exists_basis_mem_weightSpace_of_eq_iSup hN'
  have hli : LinearIndependent k (Sum.elim (fun i ↦ (b i : V)) fun i ↦ (b' i : V)) :=
    b.linearIndependent_coe_basis.sum_type b'.linearIndependent_coe_basis
      (by rwa [b.span_range_coe, b'.span_range_coe])
  have key := detWeight_span_range (π := π) hli (x := Sum.elim x x') (Sum.rec hb hb')
  rw [detWeight_eq_prod b hb, detWeight_eq_prod b' hb']
  simpa [Set.Sum.elim_range, Submodule.span_union] using key

variable (π) in
/-- The zero subspace has the trivial determinant weight. -/
@[simp]
theorem detWeight_bot : detWeight π (⊥ : Submodule k V) = 1 := by
  rw [detWeight_def]
  exact finprod_eq_one_of_forall_eq_one fun x ↦ by rw [bot_inf_eq, finrank_bot, pow_zero]

variable (V π) in
/-- **The determinant weight of a sum of weight spaces**: the product of the weights in `s`, each as
often as the dimension of its weight space. -/
theorem detWeight_biSup_weightSpace (s : Set X) :
    detWeight π (⨆ x ∈ s, weightSpace V π x) =
      ∏ᶠ x ∈ s, x ^ finrank k (weightSpace V π x) := by
  classical
  rw [detWeight_def]
  refine finprod_congr fun y ↦ ?_
  by_cases hy : y ∈ s
  · rw [finprod_eq_if, ite_eq_left hy, inf_eq_right.mpr (le_biSup (weightSpace V π) hy)]
  · rw [finprod_eq_if, ite_eq_right hy, inf_comm,
      ((isInternal_weightSpace V π).submodule_iSupIndep.disjoint_biSup hy).eq_bot,
      finrank_bot, pow_zero]

/-- **The determinant weight of a sum of weight spaces, in a basis of weight vectors**: the product
of the weights in `s` of the basis vectors. -/
theorem _root_.Module.Basis.detWeight_biSup_diagonalizableGroupWeightSpace_eq_prod {ι : Type*}
    [Fintype ι] (b : Basis ι k V) {x : ι → X} (hb : ∀ i, b i ∈ weightSpace V π (x i)) (s : Set X)
    [DecidablePred (· ∈ s)] :
    detWeight π (⨆ y ∈ s, weightSpace V π y) = ∏ i with x i ∈ s, x i := by
  have h : ⨆ y ∈ s, weightSpace V π y =
      Submodule.span k (Set.range fun i : {i // x i ∈ s} ↦ b i) := by
    simp_rw [b.diagonalizableGroupWeightSpace_eq_span π hb, ← Submodule.span_iUnion]
    rw [Set.range_comp' b Subtype.val, Subtype.range_coe_subtype, ← Set.image_iUnion₂]
    congr 2
    ext i
    simp
  rw [h, detWeight_span_range (v := fun i : {i // x i ∈ s} ↦ b i)
    (b.linearIndependent.comp _ Subtype.val_injective) fun i ↦ hb i]
  exact (Finset.prod_subtype _ (by simp) x).symm

variable (V π) in
/-- The determinant weight of the whole space. -/
@[simp]
theorem detWeight_top :
    detWeight π (⊤ : Submodule k V) = ∏ᶠ x, x ^ finrank k (weightSpace V π x) := by
  classical
  rw [← (isInternal_weightSpace V π).submodule_iSup_eq_top]
  simpa using detWeight_biSup_weightSpace V π Set.univ

variable (V π) in
/-- The determinant weight of the weight space of `x` is the power of `x` by its dimension. -/
@[simp]
theorem detWeight_weightSpace (x : X) :
    detWeight π (weightSpace V π x) = x ^ finrank k (weightSpace V π x) := by
  simpa using detWeight_biSup_weightSpace V π {x}

end DetWeight

section DeterminantLine

variable {k C V X : Type*} [Field k] [CommSemiring C] [Bialgebra k C]
  [AddCommGroup V] [Module k V] [Comodule k C V] [CommMonoid X]

attribute [local instance] Comodule.exteriorPower

/-- **The weight of the determinant line.** Let `N` be a finite-dimensional subspace of `V`, stable
under `D(X)` in the sense that it is the sum of its intersections with the weight spaces, and let
`d` be its dimension. Every vector of the image of `⋀ᵈ N` in `⋀ᵈ V` has the weight
`detWeight π N`. -/
theorem range_exteriorPower_map_subtype_le_weightSpace (π : C →ₐc[k] MonoidAlgebra k X)
    {N : Submodule k V} [FiniteDimensional k N]
    (hN : N = ⨆ x, N ⊓ weightSpace V π.toCoalgHom x) :
    LinearMap.range (exteriorPower.map (finrank k N) N.subtype) ≤
      weightSpace (⋀[k]^(finrank k N) V) π.toCoalgHom (detWeight π.toCoalgHom N) := by
  obtain ⟨x, b, hb⟩ := exists_basis_mem_weightSpace_of_eq_iSup hN
  rw [LinearMap.range_eq_map, ← exteriorPower.span_singleton_ιMulti_eq_top_of_span_eq_top b.span_eq,
    Submodule.map_span_le, detWeight_eq_prod b hb]
  rintro _ rfl
  rw [exteriorPower.map_apply_ιMulti]
  exact ιMulti_mem_weightSpace_exteriorPower π hb

end DeterminantLine

end TauCeti.DiagonalizableGroup
