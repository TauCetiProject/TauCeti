/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Domain
import TauCeti.LinearAlgebra.LinearIndependent.Quotient.SMul
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Flat
import TauCeti.RingTheory.Ideal.Operations.Bilinear

/-!
# Independence modulo an ideal in a tensor product

Let `I` be a prime ideal of `R`, and let `v` and `w` be families in `R`-modules `M` and `N` whose
classes in `M ⧸ I M` and `N ⧸ I N` are linearly independent over `R ⧸ I`. Then the classes of the
products `v i ⊗ w j` in `(M ⊗ N) ⧸ I (M ⊗ N)` are linearly independent over `R ⧸ I`.

If `M` is flat, there is a similar statement for every ideal `I`: if the classes of the `v i` in
`M ⧸ I M` are independent, and all linear relations between the `w j` have their coefficients in
`I`, then so have all linear relations between the products `v i ⊗ w j`.

This implies the form for `R`-submodules `L ⊆ V` and `L' ⊆ W` of modules over a localization `K` of
`R`, where `L` is flat over `R` and `W` is flat over `K`. The main case is a free module `L` over a
domain `R` and vector spaces over its fraction field. There independence modulo `I` is written out:
a combination that lies in `I • L` has all its coefficients in `I`.

For a local ring `R` with maximal ideal `𝔪` and crystal lattices `L`, `L'`, this shows that the
classes of the products of the basis vectors are linearly independent in `L ⊗ L'` modulo
`𝔪 (L ⊗ L')`. This is one part of the tensor product theorem for crystal bases.

## Main results

* `LinearIndependent.mk_tmul_of_isPrime`: independence modulo `I` in a tensor product.
* `LinearIndependent.mem_of_sum_smul_tmul_eq_zero`: relations between the products, if `M` is flat.
* `Submodule.mem_of_sum_smul_tmul_mem_smul`: the statement for submodules `L ⊆ V`, `L' ⊆ W` of
  modules over a localization `K`, with `L` flat over `R` and `W` flat over `K`.
-/

public section

open TensorProduct

variable {R M N ι κ : Type*} [CommRing R] {I : Ideal R} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {v : ι → M} {w : κ → N}

/-- If the classes of `v` and `w` modulo a prime ideal `I` are linearly independent over `R ⧸ I`,
then so are the classes of the products `v i ⊗ w j` in the tensor product. -/
theorem LinearIndependent.mk_tmul_of_isPrime [I.IsPrime]
    (hv : LinearIndependent (R ⧸ I) fun i =>
      (Submodule.Quotient.mk (v i) : M ⧸ (I • ⊤ : Submodule R M)))
    (hw : LinearIndependent (R ⧸ I) fun j =>
      (Submodule.Quotient.mk (w j) : N ⧸ (I • ⊤ : Submodule R N))) :
    LinearIndependent (R ⧸ I) fun p : ι × κ =>
      (Submodule.Quotient.mk (v p.1 ⊗ₜ[R] w p.2) :
        (M ⊗[R] N) ⧸ (I • ⊤ : Submodule R (M ⊗[R] N))) := by
  -- The products of the classes are independent in the tensor product over `R ⧸ I` of the
  -- quotients, and the natural map `φ` to it factors through `(M ⊗ N) ⧸ I (M ⊗ N)`.
  let φ : M ⊗[R] N →ₗ[R]
      (M ⧸ (I • ⊤ : Submodule R M)) ⊗[R ⧸ I] (N ⧸ (I • ⊤ : Submodule R N)) :=
    TensorProduct.mapOfCompatibleSMul (R ⧸ I) R R _ _ ∘ₗ
      TensorProduct.map (Submodule.mkQ _) (Submodule.mkQ _)
  have hφ : I • ⊤ ≤ LinearMap.ker φ := Submodule.smul_le.2 fun r hr x _ => by
    rw [LinearMap.mem_ker, map_smul, ← algebraMap_smul (R ⧸ I) r, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_smul]
  refine .of_comp ((Submodule.liftQ _ φ hφ).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective) ?_
  convert hv.tmul_of_isDomain hw using 1
  ext p
  simp [φ]

/-- Let `M` be flat, let the classes of the `v i` in `M ⧸ I M` be linearly independent over `R ⧸ I`,
and let all linear relations between the `w j` have their coefficients in `I`. Then all linear
relations between the products `v i ⊗ w j` have their coefficients in `I`. -/
theorem LinearIndependent.mem_of_sum_smul_tmul_eq_zero [Module.Flat R M]
    (hv : LinearIndependent (R ⧸ I) fun i =>
      (Submodule.Quotient.mk (v i) : M ⧸ (I • ⊤ : Submodule R M)))
    (hw : ∀ c : κ →₀ R, (c.sum fun j a => a • w j) = 0 → ∀ j, c j ∈ I) (c : ι × κ →₀ R)
    (hc : (c.sum fun p a => a • (v p.1 ⊗ₜ[R] w p.2)) = 0) (p : ι × κ) : c p ∈ I := by
  obtain ⟨i, j⟩ := p
  -- The span of the `w j` is `(κ →₀ R) ⧸ ker g`, and the `j`-th coefficient modulo `I` is a linear
  -- map `π` on it.
  let g : (κ →₀ R) →ₗ[R] N := Finsupp.linearCombination R w
  let π : ((κ →₀ R) ⧸ LinearMap.ker g) →ₗ[R] R ⧸ I :=
    (LinearMap.ker g).liftQ (I.mkQ ∘ₗ FunLike.evalLinearMap R (κ →₀ R) j) fun d hd => by
      simpa [Ideal.Quotient.eq_zero_iff_mem] using
        hw d (by simpa [g, Finsupp.linearCombination_apply] using hd) j
  -- By flatness, the relation holds in the tensor product of `M` with the span of the `w j`.
  have ht : (c.curry.sum fun i e => v i ⊗ₜ[R] (LinearMap.ker g).mkQ e) = 0 := by
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := M)
      ((LinearMap.ker g).liftQ g le_rfl)
      (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl)) ?_
    rw [map_zero, map_finsuppSum, ← hc,
      ← Finsupp.sum_curry_index c fun i j a => a • (v i ⊗ₜ[R] w j)]
    refine Finsupp.sum_congr fun i _ => ?_
    simp [g, Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum]
  -- Apply `π`, and read the result in `M ⧸ I M`.
  have h := congrArg (fun z => TensorProduct.tensorQuotEquivQuotSMul M I (π.lTensor M z)) ht
  refine Module.linearIndependent_mk_smul_top_iff.mp hv
    (c.curry.mapRange (fun e : κ →₀ R => e j) rfl) ?_ i
  rw [Finsupp.sum_mapRange_index (by simp), ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
    map_finsuppSum]
  rw [map_finsuppSum, map_finsuppSum, map_zero, map_zero] at h
  rw [← h]
  refine Finsupp.sum_congr fun i _ => ?_
  simp [π, TensorProduct.tensorQuotEquivQuotSMul_tmul_mk]

namespace Submodule

variable {K V W : Type*} [CommRing K] [Algebra R K] [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V] [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]
  (S : Submonoid R) [IsLocalization S K] {L : Submodule R V} {L' : Submodule R W}

include S in
/-- **Independence modulo an ideal in a tensor product of submodules.** Let `K` be a localization of
`R`, let `L` be a flat `R`-submodule of a `K`-module `V` and `L'` an `R`-submodule of a flat
`K`-module `W`. Let `x i ∈ L` and `y j ∈ W` be families that are independent modulo the ideal `I`: a
combination in `I • L`, respectively `I • L'`, has all its coefficients in `I`. Then the products
`x i ⊗ y j` have this property for the span of the products of `L` and `L'`. The `y j` need not lie
in `L'`. -/
theorem mem_of_sum_smul_tmul_mem_smul [Module.Flat R L] [Module.Flat K W]
    {x : ι → V} {y : κ → W} (hx : ∀ i, x i ∈ L)
    (hxI : ∀ c : ι →₀ R, (c.sum fun i a => a • x i) ∈ I • L → ∀ i, c i ∈ I)
    (hyI : ∀ c : κ →₀ R, (c.sum fun j a => a • y j) ∈ I • L' → ∀ j, c j ∈ I) (c : ι × κ →₀ R)
    (hc : (c.sum fun p a => a • (x p.1 ⊗ₜ[K] y p.2)) ∈
      I • map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L L') (p : ι × κ) : c p ∈ I := by
  rw [← map₂_smul_right, ← range_tensorProductMap] at hc
  obtain ⟨z, hz⟩ := hc
  -- The products vanish in `L ⊗ (W ⧸ I L')`, since `L ⊗ W` embeds in `V ⊗[K] W`.
  let J : Submodule R (⊤ : Submodule R W) := (I • L').submoduleOf ⊤
  have hu : (c.sum fun p a => a • ((⟨x p.1, hx p.1⟩ : L) ⊗ₜ[R] (⟨y p.2, mem_top⟩ :
      (⊤ : Submodule R W)))) = (inclusion (le_top : I • L' ≤ ⊤)).lTensor L z := by
    refine L.tensorProductMap_injective_of_flat (K := K) S ⊤ ?_
    have h : L.tensorProductMap (K := K) ⊤ ∘ₗ (inclusion (le_top : I • L' ≤ ⊤)).lTensor L =
        L.tensorProductMap (I • L') := TensorProduct.ext' fun a b => by simp
    rw [← LinearMap.comp_apply, h, hz, map_finsuppSum]
    simp only [map_smul, tensorProductMap_tmul]
  have hJ : J.mkQ ∘ₗ inclusion (le_top : I • L' ≤ ⊤) = 0 :=
    LinearMap.ext fun a => (Quotient.mk_eq_zero _).2 (mem_submoduleOf.2 a.property)
  refine ((linearIndependent_mk_smul_top_iff hx).mpr hxI).mem_of_sum_smul_tmul_eq_zero
    (w := fun j => J.mkQ ⟨y j, mem_top⟩) (fun d hd => hyI d ?_) c ?_ p
  · simp only [← map_smul, ← map_finsuppSum] at hd
    rw [mkQ_apply, Quotient.mk_eq_zero, mem_submoduleOf, ← subtype_apply, map_finsuppSum] at hd
    simpa using hd
  · have h := congrArg (J.mkQ.lTensor L) hu
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hJ, LinearMap.lTensor_zero,
      LinearMap.zero_apply, map_finsuppSum] at h
    simpa only [map_smul, LinearMap.lTensor_tmul] using h

end Submodule
