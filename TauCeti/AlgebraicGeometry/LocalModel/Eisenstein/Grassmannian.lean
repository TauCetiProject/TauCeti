/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.Eisenstein.Pair
public import TauCeti.LinearAlgebra.LinearMap.Range
public import TauCeti.LinearAlgebra.LinearMap.RestrictScalars
public import TauCeti.LinearAlgebra.TensorProduct.Quotient.SMulTop
public import TauCeti.RingTheory.Grassmannian.Comap
public import TauCeti.RingTheory.Grassmannian.DeterminantLocus

import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Exact
import TauCeti.LinearAlgebra.TensorProduct.Map
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Grassmannian.Range

/-!
# Eisenstein pairs and Grassmannians

Let `(u, v)` be an Eisenstein pair for `O → R` (`TauCeti.IsEisensteinPair`), and assume that
`R → O → R` is the identity. Let `P` be a finite projective `O`-module such that `P ⧸ u P` has
constant rank `r` over `R`, and let `A` be an `R`-algebra, on which `O` acts through `O → R`.
With `π` the projection `A ⊗[R] P → A ⊗[O] P`, the assignment `K ↦ u • π⁻¹(K)` sends submodules of
`A ⊗[O] P` with projective quotient of rank `n` to submodules of `A ⊗[R] P` with projective quotient
of rank `n + r`. It is injective, and its image consists of the submodules between the images of
`u v` and `u`.

It respects stability under `O`-linear endomorphisms of `P`, commutes with base change in `A`, and
multiplies the determinant polynomial of a family of such endomorphisms on the quotient by the
determinant polynomial on `P ⧸ u P`.

## Main definitions

* `TauCeti.IsEisensteinPair.grassmannianMap`: the map `K ↦ u • π⁻¹(K)`.
* `TauCeti.IsEisensteinPair.cokerDetPoly`: the determinant polynomial over `R` of a family of
  `O`-linear endomorphisms of `P` on the quotient `P ⧸ u P`.

## Main results

* `TauCeti.IsEisensteinPair.grassmannianMap_injective` and
  `TauCeti.IsEisensteinPair.exists_grassmannianMap_eq_iff`: the map is injective, with the image
  described above.
* `TauCeti.IsEisensteinPair.grassmannianMap_mem_invtSubmodule_iff`: it preserves and reflects
  stability under an `O`-linear endomorphism of `P`.
* `TauCeti.IsEisensteinPair.quotientDetPoly_grassmannianMap`: its effect on determinant polynomials.
* `TauCeti.IsEisensteinPair.map_cokerDetPoly_mem_nonZeroDivisors`: the factor `cokerDetPoly` is a
  nonzerodivisor after every base change if some `R`-linear combination of the family is `1`.
* `TauCeti.IsEisensteinPair.map_grassmannianMap`: compatibility with base change.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), Definitions 3.3 and 3.8 and §5 of
  [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2).
-/

public section

universe w

open TensorProduct LinearMap Module.Grassmannian
open scoped Module.Grassmannian

namespace TauCeti.IsEisensteinPair

variable {R : Type*} {O : Type*} [CommRing R] [CommRing O] [Algebra R O] [Algebra O R]
  {u v : O} (h : IsEisensteinPair R u v)
  {P : Type*} [AddCommGroup P] [Module R P] [Module O P] [IsScalarTower R O P]
  [Module.Finite O P] [Module.Projective O P] {n r : ℕ}
  (hr : ∀ p, Module.rankAtStalk (R := R) (P ⧸ range (Algebra.lsmul R R P u)) p = r)
  [IsScalarTower R O R]

section Coker

/-- The determinant polynomial over `R` of the endomorphisms which a family of `O`-linear
endomorphisms of `P` induces on the quotient `P ⧸ u P`, for an Eisenstein pair `(u, v)`. -/
noncomputable def cokerDetPoly {κ : Type*} [Fintype κ] (φ : κ → Module.End O P) :
    MvPolynomial κ R :=
  have := h.finite_quotient_range_lsmul P
  have := h.projective_quotient_range_lsmul P
  projectiveDetPoly fun k ↦ (range (Algebra.lsmul R R P u)).mapQ (range (Algebra.lsmul R R P u))
    ((φ k).restrictScalars R)
    (range_le_comap_range_of_comp_eq (restrictScalars_comp_lsmul R (φ k) u))

omit [IsScalarTower R O R] in
/-- `TauCeti.IsEisensteinPair.cokerDetPoly` is the determinant polynomial on `P ⧸ u P`, for any
proofs that this quotient is finite projective over `R`. -/
theorem cokerDetPoly_def [Module.Finite R (P ⧸ range (Algebra.lsmul R R P u))]
    [Module.Projective R (P ⧸ range (Algebra.lsmul R R P u))] {κ : Type*} [Fintype κ]
    (φ : κ → Module.End O P) :
    h.cokerDetPoly φ = projectiveDetPoly fun k ↦
      (range (Algebra.lsmul R R P u)).mapQ (range (Algebra.lsmul R R P u))
        ((φ k).restrictScalars R)
        (range_le_comap_range_of_comp_eq (restrictScalars_comp_lsmul R (φ k) u)) :=
  (rfl)

omit [IsScalarTower R O R] in
/-- If an `R`-linear combination of the endomorphisms `φ k` is the identity, then the determinant
polynomial of the family on `P ⧸ u P` is a nonzerodivisor after every base change. -/
theorem map_cokerDetPoly_mem_nonZeroDivisors {κ : Type*} [Fintype κ] {φ : κ → Module.End O P}
    {c : κ → R} (hc : ∑ k, c k • (φ k).restrictScalars R = 1) (A : Type*) [CommRing A]
    [Algebra R A] :
    MvPolynomial.map (algebraMap R A) (h.cokerDetPoly φ) ∈ nonZeroDivisors (MvPolynomial κ A) := by
  have := h.finite_quotient_range_lsmul P
  have := h.projective_quotient_range_lsmul P
  rw [cokerDetPoly_def, ← projectiveDetPoly_baseChange]
  refine projectiveDetPoly_mem_nonZeroDivisors (u := fun k ↦ algebraMap R A (c k)) ?_
  -- the combination with coefficients `c k` is the identity, of determinant `1`
  refine Set.mem_of_eq_of_mem ((congrArg _ ?_).trans (map_one projectiveDet))
    (one_mem (nonZeroDivisors A))
  ext x
  have hx := congr((1 : A) ⊗ₜ[R] (range (Algebra.lsmul R R P u)).mkQ ($hc x))
  simp only [LinearMap.sum_apply, map_sum, tmul_sum] at hx
  simpa [algebraMap_smul] using hx

end Coker

section Points

variable {A : Type*} [CommRing A] [Algebra R A] [Algebra O A] [IsScalarTower O R A]

/-- The map `K ↦ u • π⁻¹(K)`, for `π : A ⊗[R] P → A ⊗[O] P` the projection, from the submodules of
`A ⊗[O] P` with projective quotient of rank `n` to those of `A ⊗[R] P` with projective quotient of
rank `n + r`, where `r` is the rank of `P ⧸ u P` over `R`. -/
noncomputable def grassmannianMap (K : G(n, A ⊗[O] P; A)) : G(n + r, A ⊗[R] P; A) :=
  have : IsScalarTower R O A := .to₁₂₄ R O R A
  have := h.finite_quotient_range_baseChange P A
  have := h.projective_quotient_range_baseChange P A
  (K.comap (mapOfCompatibleSMul O R A A P) (mapOfCompatibleSMul_surjective O R A A P)).mapOfKerLe
    ((Algebra.lsmul R R P u).baseChange A) (h.rankAtStalk_quotient_range_baseChange P A hr)
    ((h.ker_baseChange_lsmul_le P A).trans <|
      (ker_mapOfCompatibleSMul_eq_range_baseChange_lsmul P h.ker_algebraMap A).ge.trans <|
        K.ker_le_comap _ _)

/-- The submodule underlying `TauCeti.IsEisensteinPair.grassmannianMap` is `u • π⁻¹(K)`. -/
@[simp]
theorem toSubmodule_grassmannianMap [IsScalarTower R O A] (K : G(n, A ⊗[O] P; A)) :
    (h.grassmannianMap hr K).toSubmodule = (K.toSubmodule.comap (mapOfCompatibleSMul O R A A P)).map
      ((Algebra.lsmul R R P u).baseChange A) := by
  simp [grassmannianMap]

/-- The preimage of `u • π⁻¹(K)` under multiplication by `u` is `π⁻¹(K)`. -/
theorem comap_toSubmodule_grassmannianMap [IsScalarTower R O A] (K : G(n, A ⊗[O] P; A)) :
    (h.grassmannianMap hr K).toSubmodule.comap ((Algebra.lsmul R R P u).baseChange A) =
      K.toSubmodule.comap (mapOfCompatibleSMul O R A A P) := by
  rw [toSubmodule_grassmannianMap, Submodule.comap_map_eq, sup_eq_left]
  exact (h.ker_baseChange_lsmul_le P A).trans <|
    (ker_mapOfCompatibleSMul_eq_range_baseChange_lsmul P h.ker_algebraMap A).ge.trans <|
      ker_le_comap _

/-- The map `K ↦ u • π⁻¹(K)` is injective. -/
theorem grassmannianMap_injective :
    Function.Injective (h.grassmannianMap hr : G(n, A ⊗[O] P; A) → G(n + r, A ⊗[R] P; A)) := by
  have : IsScalarTower R O A := .to₁₂₄ R O R A
  intro K K' hK
  refine Module.Grassmannian.ext
    (Submodule.comap_injective_of_surjective (mapOfCompatibleSMul_surjective O R A A P) ?_)
  rw [← h.comap_toSubmodule_grassmannianMap hr, hK, comap_toSubmodule_grassmannianMap]

/-- The image of `K ↦ u • π⁻¹(K)` consists of the submodules which contain the image of `u v` and
are contained in the image of `u`. -/
theorem exists_grassmannianMap_eq_iff (N : G(n + r, A ⊗[R] P; A)) :
    (∃ K, h.grassmannianMap hr K = N) ↔
      range ((Algebra.lsmul R R P (u * v)).baseChange A) ≤ N.toSubmodule ∧
        N.toSubmodule ≤ range ((Algebra.lsmul R R P u).baseChange A) := by
  have : IsScalarTower R O A := .to₁₂₄ R O R A
  have huv : (Algebra.lsmul R R P (u * v)).baseChange A =
      (Algebra.lsmul R R P u).baseChange A ∘ₗ (Algebra.lsmul R R P v).baseChange A := by
    rw [map_mul, Module.End.mul_eq_comp, baseChange_comp]
  rw [huv, range_comp, ← ker_mapOfCompatibleSMul_eq_range_baseChange_lsmul P h.ker_algebraMap]
  constructor
  · rintro ⟨K, rfl⟩
    rw [toSubmodule_grassmannianMap]
    exact ⟨Submodule.map_mono (ker_le_comap _), map_le_range⟩
  · rintro ⟨h₁, h₂⟩
    have := h.projective_quotient_range_baseChange P A
    have hπ := mapOfCompatibleSMul_surjective O R A A P
    let N' := N.comapOfLeRange _ (h.rankAtStalk_quotient_range_baseChange P A hr) h₂
    refine ⟨N'.descend (mapOfCompatibleSMul O R A A P) hπ (by
      rw [toSubmodule_comapOfLeRange]
      exact Submodule.map_le_iff_le_comap.1 h₁),
      Module.Grassmannian.ext ?_⟩
    rw [toSubmodule_grassmannianMap, ← toSubmodule_comap _ _ hπ, comap_descend,
      toSubmodule_comapOfLeRange, Submodule.map_comap_eq, inf_eq_right.2 h₂]

/-- The submodule `u • π⁻¹(K)` is stable under an `O`-linear endomorphism of `P` if and only if `K`
is. -/
theorem grassmannianMap_mem_invtSubmodule_iff (T : Module.End O P) (K : G(n, A ⊗[O] P; A)) :
    (h.grassmannianMap hr K).toSubmodule ∈
        Module.End.invtSubmodule ((T.restrictScalars R).baseChange A) ↔
      K.toSubmodule ∈ Module.End.invtSubmodule (T.baseChange A) := by
  have : IsScalarTower R O A := .to₁₂₄ R O R A
  have hπ := mapOfCompatibleSMul_surjective O R A A P
  rw [Module.End.mem_invtSubmodule, Module.End.mem_invtSubmodule,
    ← Submodule.comap_le_comap_iff_of_surjective hπ, ← Submodule.comap_comp,
    ← mapOfCompatibleSMul_comp_baseChange_restrictScalars, Submodule.comap_comp]
  nth_rw 1 [toSubmodule_grassmannianMap]
  rw [Submodule.map_le_iff_le_comap, ← Submodule.comap_comp, ← baseChange_comp,
    restrictScalars_comp_lsmul, baseChange_comp, Submodule.comap_comp,
    comap_toSubmodule_grassmannianMap]

/-- The determinant polynomial of a family of `O`-linear endomorphisms of `P` on the quotient by
`u • π⁻¹(K)` is the product of the one on the quotient by `K` and the one on `P ⧸ u P`. -/
theorem quotientDetPoly_grassmannianMap {κ : Type*} [Fintype κ] (φ : κ → Module.End O P)
    (K : G(n, A ⊗[O] P; A))
    (hK : ∀ k, K.toSubmodule ∈ Module.End.invtSubmodule ((φ k).baseChange A)) :
    quotientDetPoly (h.grassmannianMap hr K) (fun k ↦ (φ k).restrictScalars R)
        (fun k ↦ (h.grassmannianMap_mem_invtSubmodule_iff hr (φ k) K).2 (hK k)) =
      quotientDetPoly K φ hK * MvPolynomial.map (algebraMap R A) (h.cokerDetPoly φ) := by
  have : IsScalarTower R O A := .to₁₂₄ R O R A
  set N := h.grassmannianMap hr K
  set U := (Algebra.lsmul R R P u).baseChange A
  have hN : N.toSubmodule ≤ range U := ((h.exists_grassmannianMap_eq_iff hr N).1 ⟨K, rfl⟩).2
  have hNK : N.toSubmodule.comap U = K.toSubmodule.comap (mapOfCompatibleSMul O R A A P) :=
    h.comap_toSubmodule_grassmannianMap hr K
  have := h.finite_quotient_range_lsmul P
  have := h.projective_quotient_range_lsmul P
  have := h.finite_quotient_range_baseChange P A
  have := h.projective_quotient_range_baseChange P A
  -- the quotient by `N` is an extension of `A ⊗ (P ⧸ u P)` by the quotient by `K`
  obtain ⟨i, hix, hi, hip⟩ : ∃ i : ((A ⊗[O] P) ⧸ K.toSubmodule) →ₗ[A] (A ⊗[R] P) ⧸ N.toSubmodule,
      (∀ x, i (Submodule.Quotient.mk (mapOfCompatibleSMul O R A A P x)) =
        Submodule.Quotient.mk (U x)) ∧
      Function.Injective i ∧ Function.Exact i (Submodule.factor hN) := by
    let e : ((A ⊗[R] P) ⧸ N.toSubmodule.comap U) ≃ₗ[A] (A ⊗[O] P) ⧸ K.toSubmodule :=
      (Submodule.quotEquivOfEq _ _ hNK).trans
        ((mapOfCompatibleSMul O R A A P).quotientComapEquivOfSupEqTop K.toSubmodule (by
          rw [range_eq_top.2 (mapOfCompatibleSMul_surjective O R A A P), top_sup_eq]))
    refine ⟨(N.toSubmodule.comap U).mapQ N.toSubmodule U le_rfl ∘ₗ e.symm.toLinearMap,
      fun x ↦ ?_, ((Submodule.mapQ_injective_iff _ _ U le_rfl).2 le_rfl).comp e.symm.injective, ?_⟩
    · have he : e.symm (Submodule.Quotient.mk (mapOfCompatibleSMul O R A A P x)) =
          Submodule.Quotient.mk x := by simp [LinearEquiv.symm_apply_eq, e]
      simp [he]
    · rw [LinearMap.exact_iff, LinearEquiv.range_comp, ← LinearMap.exact_iff]
      exact Submodule.exact_mapQ_comap_factor hN
  let e := (Algebra.lsmul R R P u).cokernelBaseChangeEquiv (S := A)
  rw [quotientDetPoly_def, quotientDetPoly_def, cokerDetPoly_def, ← projectiveDetPoly_baseChange]
  refine projectiveDetPoly_eq_mul_of_exact (p := e.symm.toLinearMap ∘ₗ Submodule.factor hN) hi
    (by rwa [LinearMap.exact_iff, LinearEquiv.ker_comp, ← LinearMap.exact_iff])
    (e.symm.surjective.comp (Submodule.factor_surjective hN)) (fun k ↦ ?_) fun k ↦ ?_
  · refine LinearMap.ext fun y ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, rfl⟩ := mapOfCompatibleSMul_surjective O R A A P y
    have hπ := LinearMap.congr_fun
      (mapOfCompatibleSMul_comp_baseChange_restrictScalars A (φ k)) x
    have hU := LinearMap.congr_fun
      congr(($(restrictScalars_comp_lsmul R (φ k) u)).baseChange A) x
    rw [baseChange_comp, baseChange_comp] at hU
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hπ hU
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hix, Submodule.mapQ_apply,
      Submodule.mapQ_apply, ← hπ, hix, hU]
  · ext x
    simp [e]

end Points

section Map

variable {A B : Type w} [CommRing A] [Algebra R A] [Algebra O A] [IsScalarTower O R A]
  [CommRing B] [Algebra R B] [Algebra O B] [IsScalarTower O R B]

/-- The map `K ↦ u • π⁻¹(K)` commutes with base change along a homomorphism `A → B`. -/
@[simp]
theorem map_grassmannianMap (f : A →ₐ[R] B) (K : G(n, A ⊗[O] P; A)) :
    map f (h.grassmannianMap hr K) = h.grassmannianMap hr (map (f.restrictScalars O) K) := by
  have : IsScalarTower R O A := .to₁₂₄ R O R A
  have : IsScalarTower R O B := .to₁₂₄ R O R B
  have := h.finite_quotient_range_baseChange P A
  have := h.projective_quotient_range_baseChange P A
  have := h.finite_quotient_range_baseChange P B
  have := h.projective_quotient_range_baseChange P B
  have hπ := mapOfCompatibleSMul_surjective O R B B P
  -- `f` commutes with the projections `π`
  have hf (x : A ⊗[R] P) : mapOfCompatibleSMul O R B B P (f.toLinearMap.rTensor P x) =
      (f.restrictScalars O).toLinearMap.rTensor P (mapOfCompatibleSMul O R A A P x) := by
    induction x with
    | tmul a p => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hK : map f (K.comap _ (mapOfCompatibleSMul_surjective O R A A P)) =
      (map (f.restrictScalars O) K).comap _ hπ := by
    refine eq_of_le ?_
    rw [map_toSubmodule_eq_span, Submodule.span_le, toSubmodule_comap, toSubmodule_comap]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hf]
    exact rTensor_mem_map (f.restrictScalars O) hx
  simp only [grassmannianMap, ← hK]
  exact map_mapOfKerLe ..

end Map

end TauCeti.IsEisensteinPair
