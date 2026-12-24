/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Power
import TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.Corestrict
import TauCeti.Algebra.Coalgebra.Subcomodule.Corestrict
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Weights of exterior powers and of determinant lines

Let `π : C → k[X]` present a homomorphism `D(X) → G` from a diagonalizable group, and let `V` be a
representation of `G`. A wedge `v₁ ∧ ⋯ ∧ vₙ` of vectors of weights `x₁, …, xₙ` has the weight
`x₁ ⋯ xₙ`, the sum of the `xᵢ` in additive notation. So `D(X)` acts on the determinant line of a
stable subspace `N` of dimension `d`, the image of `⋀ᵈ N` in `⋀ᵈ V`, through one character: the
product of the weights of `N`, each as often as the dimension of its weight space in `N`. This
character is `TauCeti.DiagonalizableGroup.detWeight π N`.

A subspace `N` is stable under `D(X)` exactly when it is the sum of its intersections with the
weight spaces of `V`; the results below take stability in this form.

## Main declarations

* `TauCeti.DiagonalizableGroup.ιMulti_mem_weightSpace_exteriorPower`: weights add on wedges.
* `TauCeti.Subcomodule.toSubmodule_eq_iSup_inf_weightSpace` and
  `TauCeti.DiagonalizableGroup.isInternal_comap_weightSpace_of_eq_iSup`: a subrepresentation is
  the direct sum of its intersections with the weight spaces.
* `TauCeti.DiagonalizableGroup.weightSpace_corestrict`: restriction to a subgroup containing the
  image of `D(X)` keeps the weight spaces.
* `TauCeti.DiagonalizableGroup.exists_basis_mem_weightSpace_of_eq_iSup`: a finite-dimensional
  stable subspace has a basis of weight vectors.
* `TauCeti.DiagonalizableGroup.detWeight`: the product of the weights of a subspace, with
  multiplicities. It is the product of the weights of any basis of weight vectors
  (`TauCeti.DiagonalizableGroup.detWeight_eq_prod`), and is computed for a sum of weight spaces in
  `TauCeti.DiagonalizableGroup.detWeight_biSup_weightSpace`.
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

end Wedge

section Subcomodule

variable {R C D V X : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D] [AddCommMonoid V] [Module R V] [Comodule R C V]

variable (V) in
/-- The weight spaces of a representation of `G` restricted to a subgroup `B`, for a homomorphism
`D(X) → B`, are the weight spaces of the representation of `G` for the composite `D(X) → G`. -/
theorem weightSpace_corestrict (f : C →ₗc[R] D) (π : D →ₗc[R] MonoidAlgebra R X) (x : X) :
    letI : Comodule R D V := Comodule.Corestrict f
    weightSpace V π x = weightSpace V (π.comp f) x := by
  let : Comodule R D V := Comodule.Corestrict f
  ext v
  rw [mem_weightSpace, mem_weightSpace, Comodule.corestrict_coact_apply, TensorProduct.map_map]
  rfl

/-- **A subrepresentation is the sum of its intersections with the weight spaces.** -/
theorem _root_.TauCeti.Subcomodule.toSubmodule_eq_iSup_inf_weightSpace (N : Subcomodule R C V)
    (π : C →ₗc[R] MonoidAlgebra R X) :
    N.toSubmodule = ⨆ x, N.toSubmodule ⊓ weightSpace V π x := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π
  simp only [weightSpace_eq_comoduleWeightSpace]
  rw [← N.corestrict_toSubmodule π]
  exact (Submodule.coact_mem_range_iff_eq_iSup_inf_weightSpace _).mp
    fun _ hv ↦ (N.corestrict π).coact_mem hv

end Subcomodule

open scoped Classical in
/-- **A stable submodule is the internal direct sum of its weight spaces.** Here `N` is stable
under `D(X)` in the sense that it is the sum of its intersections with the weight spaces. -/
theorem isInternal_comap_weightSpace_of_eq_iSup {R C V X : Type*} [CommRing R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] [AddCommGroup V] [Module R V] [Comodule R C V]
    {π : C →ₗc[R] MonoidAlgebra R X} {N : Submodule R V} (hN : N = ⨆ x, N ⊓ weightSpace V π x) :
    DirectSum.IsInternal fun x ↦ (weightSpace V π x).comap N.subtype := by
  simpa using DirectSum.isInternal_submodule_comap_subtype
    ((isInternal_weightSpace V π).submodule_iSupIndep.mono fun _ ↦ inf_le_right) hN.symm

section StableSubspace

variable {k C V X : Type*} [Field k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommGroup V] [Module k V] [Comodule k C V] {π : C →ₗc[k] MonoidAlgebra k X}
  {N : Submodule k V}

/-- **A finite-dimensional stable subspace has a basis of weight vectors.** Here `N` is stable
under `D(X)` in the sense that it is the sum of its intersections with the weight spaces. -/
theorem exists_basis_mem_weightSpace_of_eq_iSup [FiniteDimensional k N]
    (hN : N = ⨆ x, N ⊓ weightSpace V π x) :
    ∃ (x : Fin (finrank k N) → X) (b : Basis (Fin (finrank k N)) k N),
      ∀ i, (b i : V) ∈ weightSpace V π (x i) := by
  let : Comodule k (MonoidAlgebra k X) V := Comodule.Corestrict π
  simp only [weightSpace_eq_comoduleWeightSpace] at hN ⊢
  let N' : Subcomodule k (MonoidAlgebra k X) V := Subcomodule.ofSubmodule N
    (N.coact_mem_range_iff_eq_iSup_inf_weightSpace.mpr hN)
  have : FiniteDimensional k N' := inferInstanceAs (FiniteDimensional k N)
  obtain ⟨ι, _, b, x, hb⟩ := Comodule.exists_basis_mem_weightSpace k X N'
  simp only [Comodule.weightSpace_subcomodule, Submodule.mem_comap] at hb
  let e : ι ≃ Fin (finrank k N) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  let b₀ : Basis ι k N := b
  exact ⟨x ∘ e.symm, b₀.reindex e, fun i ↦ by rw [Basis.reindex_apply]; exact hb (e.symm i)⟩

/-- In a basis of `N` of weight vectors, the dimension of the `y`-weight space of `N` is the number
of basis vectors of weight `y`. -/
theorem finrank_inf_weightSpace_eq_card {ι : Type*} (b : Basis ι k N) {x : ι → X}
    (hb : ∀ i, (b i : V) ∈ weightSpace V π (x i)) (y : X) :
    finrank k (N ⊓ weightSpace V π y : Submodule k V) = Nat.card {i // x i = y} := by
  let : Comodule k (MonoidAlgebra k X) V := Comodule.Corestrict π
  simp only [weightSpace_eq_comoduleWeightSpace] at hb
  rw [weightSpace_eq_comoduleWeightSpace]
  have hN : N = ⨆ x, N ⊓ Comodule.weightSpace k X V x := by
    refine le_antisymm (fun v hv ↦ ?_) (iSup_le fun _ ↦ inf_le_left)
    have h : (⟨v, hv⟩ : N) ∈ (⨆ x, N ⊓ Comodule.weightSpace k X V x).comap N.subtype := by
      refine (Submodule.span_le.mpr ?_ : Submodule.span k (Set.range b) ≤ _) (b.mem_span _)
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem (x i) ⟨(b i).property, hb i⟩
    exact h
  let N' : Subcomodule k (MonoidAlgebra k X) V := Subcomodule.ofSubmodule N
    (N.coact_mem_range_iff_eq_iSup_inf_weightSpace.mpr hN)
  let b' : Basis ι k N' := b
  rw [← b'.finrank_comoduleWeightSpace_eq_card x
      (fun i ↦ by rw [Comodule.weightSpace_subcomodule]; exact hb i) y,
    Comodule.weightSpace_subcomodule, ← Submodule.map_comap_subtype]
  exact Submodule.finrank_map_subtype_eq N _

variable [CommMonoid X]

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

end StableSubspace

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
