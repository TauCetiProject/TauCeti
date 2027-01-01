/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Polynomial.Module.TensorProduct
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Module.LinearMap.CompHom

/-!
# Coefficients and evaluation of polynomial modules

This file records facts on the polynomial module `PolynomialModule R M` of an `R`-module `M`.

* The coefficients of `s • x` are those of `x` multiplied by `s`, for every commutative semiring
  `S` acting on `M` (`PolynomialModule.coeff_smul`).
* Mathlib's linear map `PolynomialModule.lsingle R i` is `PolynomialModule.single R i` as a function
  (`PolynomialModule.coe_lsingle`).
* The coefficients of `PolynomialModule.map R' φ x` are the images under `φ` of those of `x`
  (`PolynomialModule.coeff_map`).
* A map `f : M → M'` semilinear along a ring homomorphism `φ : R → R'` can be applied to the
  coefficients of `x : PolynomialModule R M`, and the value of the result at `φ r` is the image
  under `f` of the value of `x` at `r` (`PolynomialModule.eval_ofCoeff_mapRange`). It extends
  Mathlib's `PolynomialModule.eval_map` to semilinear maps.
* The action of `R[X]` has a top coefficient formula: if the coefficients of `f : R[X]` above `l`
  kill `x : PolynomialModule R M` and the coefficients of `x` above `d` vanish, the coefficient of
  `f • x` in degree `l + d` is `f.coeff l • x.coeff d`
  (`PolynomialModule.coeff_smul_add_of_forall_lt`). This is the polynomial-module form of
  Mathlib's `Polynomial.coeff_mul_add_eq_of_natDegree_le`, with the weaker hypothesis on `f` that
  its coefficients above `l` kill `x` rather than vanish.
* For a commutative ring `R`, the polynomial module `PolynomialModule R R` is identified with the
  polynomial ring `R[X]` by `PolynomialModule.equivPolynomial`, and the identification is
  compatible with evaluation at a point `t : R` (`PolynomialModule.eval_equivPolynomial`), the
  `eval` form of Mathlib's `PolynomialModule.aeval_equivPolynomial`.
* The inverse of Mathlib's `R[X]`-linear identification `PolynomialModule.equivPolynomialSelf`
  preserves coefficients (`PolynomialModule.coeff_equivPolynomialSelf_symm`).
* For a commutative ring `R`, an `R`-linear map `φ : M → M'` induces the `R[X]`-linear map
  `PolynomialModule.mapLinear φ : PolynomialModule R M → PolynomialModule R M'`, Mathlib's
  `PolynomialModule.map` bundled with its compatibility with the action of `R[X]`. It sends the
  identity to the identity, zero to zero and composites to composites
  (`PolynomialModule.mapLinear_id`, `PolynomialModule.mapLinear_zero`,
  `PolynomialModule.mapLinear_comp`), and surjective maps to surjective maps
  (`PolynomialModule.mapLinear_surjective`).
* For a commutative ring `R`, the constant vectors of a generating set of `M` over `R` generate
  `PolynomialModule R M` over `R[X]` (`PolynomialModule.span_single_zero_image_eq_top`). For a
  finite generating family this is a surjective linear map from a finite free `R[X]`-module
  (`PolynomialModule.fintypeLinearCombination_single_zero_surjective`).
* A polynomial vector with coefficients in a direct sum is the sum of finitely many of
  its components (`PolynomialModule.exists_sum_map_lof_comp_component_eq`).
* For a family of submodules `P` of `M`, every coefficient of a monomial `m tⁿ` with `m ∈ P n`
  lies in the corresponding member of the family (`PolynomialModule.coeff_single_mem`).
* Over a field, a polynomial vector whose values at infinitely many points lie in a subspace takes
  all its values in that subspace (`PolynomialModule.eval_mem_of_infinite`).
-/

public section

open scoped Polynomial

namespace PolynomialModule

variable {R : Type*} [CommRing R]

section Coeff

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The linear map `lsingle R i` sends `m` to the monomial `single R i m`. -/
theorem coe_lsingle (i : ℕ) : ⇑(lsingle R i : M →ₗ[R] PolynomialModule R M) = single R i :=
  rfl

/-- The coefficients of `s • x` are those of `x` multiplied by `s`. -/
@[simp]
theorem coeff_smul {S : Type*} [CommSemiring S] [Module S M] (s : S) (x : PolynomialModule R M) :
    (s • x).coeff = s • x.coeff :=
  rfl

/-- If the coefficients of `f` above `l` kill `x` and the coefficients of `x` above `d` vanish, the
coefficient of `f • x` in degree `l + d` is `f.coeff l • x.coeff d`. -/
theorem coeff_smul_add_of_forall_lt {f : R[X]} {x : PolynomialModule R M} {l d : ℕ}
    (hf : ∀ i, l < i → f.coeff i • x = 0) (hx : ∀ j, d < j → x.coeff j = 0) :
    (f • x).coeff (l + d) = f.coeff l • x.coeff d := by
  -- This follows the top-coefficient step in the proof of Mathlib's
  -- `Polynomial.eq_zero_of_mul_eq_zero_of_smul`.
  rw [smul_apply, Finset.sum_eq_single (l, d) _ (by simp)]
  rintro ⟨i, j⟩ hij hne
  rw [Finset.mem_antidiagonal] at hij
  obtain hi | rfl | hi := lt_trichotomy i l
  · rw [hx j (by lia), smul_zero]
  · exact absurd (by simp only [Prod.mk.injEq, true_and]; lia) hne
  · simpa using congr($(hf i hi).coeff j)

/-- For a family of submodules `P`, every coefficient of the monomial `m tⁿ` with `m ∈ P n` lies in
the corresponding member of the family. -/
theorem coeff_single_mem {P : ℕ → Submodule R M} {n : ℕ} {m : M} (hm : m ∈ P n) (i : ℕ) :
    (single R n m).coeff i ∈ P i := by
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ hm
  · exact zero_mem _

end Coeff

/-- **Evaluation commutes with `equivPolynomial`.** Evaluating the polynomial named by an element
`q` of `PolynomialModule R R` at `t` is evaluating `q` itself at `t`. -/
@[simp]
theorem eval_equivPolynomial (q : PolynomialModule R R) (t : R) :
    (equivPolynomial q).eval t = eval t q := by
  rw [← Polynomial.coe_aeval_eq_eval, aeval_equivPolynomial, Algebra.linearMap_self,
    eval_map', LinearMap.id_apply]

/-- The element of `PolynomialModule R R` corresponding to a polynomial `f` under
`equivPolynomialSelf` has the same coefficients as `f`. -/
@[simp]
theorem coeff_equivPolynomialSelf_symm (f : R[X]) (n : ℕ) :
    (equivPolynomialSelf.symm f).coeff n = f.coeff n :=
  rfl

section Map

variable {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M'']

/-- The coefficients of `map R' φ x` are the images under `φ` of those of `x`. -/
@[simp]
theorem coeff_map (R' : Type*) [CommRing R'] [Module R' M'] (φ : M →ₗ[R] M')
    (x : PolynomialModule R M) :
    (map R' φ x).coeff = x.coeff.mapRange φ (map_zero φ) := by
  simp [map]

/-- `PolynomialModule.map` along an `R`-linear map `φ : M → M'`, as an `R[X]`-linear map
`M[X] → M'[X]`. It applies `φ` to every coefficient, which commutes with the action of `R[X]`
(`PolynomialModule.map_smul`). -/
noncomputable def mapLinear (φ : M →ₗ[R] M') :
    PolynomialModule R M →ₗ[R[X]] PolynomialModule R M' where
  toFun := map R φ
  map_add' := map_add (map R φ)
  map_smul' p x := by simpa using map_smul R φ p x

@[simp]
theorem mapLinear_apply (φ : M →ₗ[R] M') (x : PolynomialModule R M) :
    mapLinear φ x = map R φ x := by
  simp [mapLinear]

/-- Mapping along the identity is the identity. -/
@[simp]
theorem mapLinear_id : mapLinear (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i m => simp

/-- Mapping along the zero map is zero. -/
@[simp]
theorem mapLinear_zero : mapLinear (0 : M →ₗ[R] M') = 0 :=
  LinearMap.ext fun x ↦ coeff_injective <| Finsupp.ext fun i ↦ by simp

/-- Mapping along a composite is the composite of the maps. -/
theorem mapLinear_comp (ψ : M' →ₗ[R] M'') (φ : M →ₗ[R] M') :
    mapLinear (ψ.comp φ) = (mapLinear ψ).comp (mapLinear φ) := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single i m => simp

/-- Mapping along a surjective linear map is surjective. -/
theorem mapLinear_surjective {φ : M →ₗ[R] M'} (hφ : Function.Surjective φ) :
    Function.Surjective (mapLinear φ) := by
  intro x
  obtain ⟨y, hy⟩ := Finsupp.mapRange_surjective φ (map_zero φ) hφ x.coeff
  exact ⟨ofCoeff R y, coeff_injective <| by rw [mapLinear_apply, coeff_map, coeff_ofCoeff, hy]⟩

end Map

section DirectSum

open scoped DirectSum

/-- A polynomial vector with coefficients in a direct sum is the sum of finitely many of its
components, viewed as polynomial vectors with coefficients in the direct sum. -/
theorem exists_sum_map_lof_comp_component_eq {κ : Type*} [DecidableEq κ] {M : κ → Type*}
    [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] (x : PolynomialModule R (⨁ k, M k)) :
    ∃ s : Finset κ,
      ∑ k ∈ s, map R (DirectSum.lof R κ M k ∘ₗ DirectSum.component R κ M k) x = x := by
  classical
  refine ⟨x.coeff.support.biUnion fun n ↦ DFinsupp.support (x.coeff n), coeff_injective ?_⟩
  refine Finsupp.ext fun n ↦ ?_
  simp only [coeff_sum, sum_apply, coeff_map, Finsupp.mapRange_apply, LinearMap.comp_apply,
    ← DirectSum.apply_eq_component, DirectSum.lof_eq_of]
  -- Enlarging the support of the coefficient `x.coeff n` adds only zero terms.
  conv_rhs => rw [← DirectSum.sum_support_of (x.coeff n)]
  refine (Finset.sum_subset (fun k hk ↦ Finset.mem_biUnion.2 ⟨n, ?_, hk⟩) fun k _ hk ↦ ?_).symm
  · rw [Finsupp.mem_support_iff]
    intro h
    simp [h] at hk
  · rw [DFinsupp.notMem_support_iff.1 hk, map_zero]

end DirectSum

/-- Let `f : M → M'` be semilinear along a ring homomorphism `φ : R → R'`, and apply `f` to the
coefficients of a polynomial `x` with coefficients in `M`. The value of the result at `φ r` is the
image under `f` of the value of `x` at `r`. -/
@[simp]
theorem eval_ofCoeff_mapRange {R' M M' : Type*} [CommRing R'] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R' M'] {φ : R →+* R'} (f : M →ₛₗ[φ] M') (x : PolynomialModule R M)
    (r : R) :
    eval (φ r) (ofCoeff R' (x.coeff.mapRange f (map_zero f))) = f (eval r x) := by
  algebraize [φ]
  let : Module R M' := Module.compHom M' φ
  have : IsScalarTower R R' M' := .of_compHom R R' M'
  -- `R` acts on `M'` through `φ` by definition, so `f` is linear over `R`.
  let g : M →ₗ[R] M' := f.toLinearMapOfCompHom fun _ _ ↦ rfl
  have hg : ofCoeff R' (x.coeff.mapRange f (map_zero f)) = map R' g x :=
    coeff_injective <| by simp [g]
  simpa [hg, g, RingHom.algebraMap_toAlgebra] using eval_map R' g x r

section Span

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The constant vectors of a generating set of `M` over `R` generate the polynomial module of `M`
over `R[X]`. -/
theorem span_single_zero_image_eq_top {s : Set M} (hs : Submodule.span R s = ⊤) :
    Submodule.span R[X] (single R 0 '' s) = ⊤ := by
  -- Mathlib's equivalence `R[X] ⊗[R] M ≃ M[X]` sends `p ⊗ m` to `p` times the constant vector `m`.
  have h : (polynomialTensorProductLEquivPolynomialModule R M).toLinearMap =
      LinearMap.liftBaseChange R[X] (lsingle R 0) := by
    ext
    simp [polynomialTensorProductLEquivPolynomialModule]
  rw [← coe_lsingle, ← Submodule.span_span_of_tower R R[X], Submodule.span_image, hs,
    Submodule.map_top, ← LinearMap.range_liftBaseChange, ← h, LinearEquiv.range]

/-- If a finite family `m` generates `M` over `R`, every polynomial vector is an `R[X]`-linear
combination of the constant vectors `m j`. -/
theorem fintypeLinearCombination_single_zero_surjective {ι : Type*} [Fintype ι] {m : ι → M}
    (hm : Submodule.span R (Set.range m) = ⊤) :
    Function.Surjective
      (Fintype.linearCombination R[X] fun j ↦ (single R 0 (m j) : PolynomialModule R M)) := by
  rw [← span_range_eq_top_iff_surjective_fintypeLinearCombination,
    ← span_single_zero_image_eq_top hm, ← Set.range_comp']

end Span

/-- Over a field `K`, let `x` be a polynomial with coefficients in a vector space `V` and `W` a
subspace of `V`. If the values of `x` at the points of an infinite subset of `K` lie in `W`, then
all its values do. -/
theorem eval_mem_of_infinite {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x : PolynomialModule K V} {W : Submodule K V} {S : Set K} (hS : S.Infinite)
    (h : ∀ t ∈ S, eval t x ∈ W) (t : K) : eval t x ∈ W := by
  by_contra ht
  -- A linear form vanishing on `W` but not at the value at `t` turns `x` into a polynomial.
  obtain ⟨φ, hφt, hφ⟩ := Submodule.exists_le_ker_of_notMem ht
  have he (r : K) : (equivPolynomial (map K φ x)).eval r = φ (eval r x) := by
    simpa using eval_map K φ x r
  have h0 : equivPolynomial (map K φ x) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ <| hS.mono fun r hr ↦ (he r).trans (hφ (h r hr))
  exact hφt (by rw [← he, h0, Polynomial.eval_zero])

end PolynomialModule
