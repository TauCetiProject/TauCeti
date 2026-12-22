/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.LinearAlgebra.TensorProduct.FlatSubmodule
import Mathlib.RingTheory.Flat.Domain

/-!
# Independence modulo a prime ideal in a tensor product

Let `I` be a prime ideal of `R`, and let `v` and `w` be families in `R`-modules `M` and `N` whose
classes in `M ⧸ I M` and `N ⧸ I N` are linearly independent over `R ⧸ I`. Then the classes of the
products `v i ⊗ w j` in `(M ⊗ N) ⧸ I (M ⊗ N)` are linearly independent over `R ⧸ I`.

The second statement is the form for `R`-submodules `L ⊆ V` and `L' ⊆ W` of modules over a
localization `K` of `R`, where `L` is flat over `R` and `W` is flat over `K`. The main case is a free
module `L` over a domain `R` and vector spaces over its fraction field. There independence
modulo `I` is written out: a combination that lies in `I • L` has all its coefficients in `I`.

For a local ring `R` and its maximal ideal this is what makes the tensor product of two crystal
bases a crystal basis.

## Main results

* `LinearIndependent.mk_tmul_of_isPrime`: independence modulo `I` in a tensor product.
* `Submodule.linearIndependent_mk_smul_top_iff`: independence modulo `I`, written out.
* `Submodule.mem_of_sum_smul_tmul_mem_smul`: the statement for submodules `L ⊆ V`, `L' ⊆ W` of
  modules over a localization `K`, with `L` flat over `R` and `W` flat over `K`.
-/

public section

open TensorProduct

variable {R M N ι κ : Type*} [CommRing R] {I : Ideal R} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {v : ι → M} {w : κ → N}

namespace Submodule

/-- The classes of the `v i` modulo `I • ⊤` are linearly independent over `R ⧸ I` if and only if
every combination of the `v i` that lies in `I • ⊤` has all its coefficients in `I`. -/
theorem linearIndependent_mk_smul_top_iff :
    LinearIndependent (R ⧸ I) (fun i =>
      (Quotient.mk (v i) : M ⧸ (I • ⊤ : Submodule R M))) ↔
      ∀ c : ι →₀ R, (c.sum fun i a => a • v i) ∈ (I • ⊤ : Submodule R M) → ∀ i, c i ∈ I := by
  have key (c : ι →₀ R) : Finsupp.linearCombination (R ⧸ I)
      (fun i => (Quotient.mk (v i) : M ⧸ (I • ⊤ : Submodule R M)))
        (c.mapRange (Ideal.Quotient.mk I) (map_zero _)) =
      Quotient.mk (c.sum fun i a => a • v i) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp),
      ← mkQ_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun i _ => Module.Quotient.mk_smul_mk M I (c i) (v i)
  rw [linearIndependent_iff]
  refine ⟨fun h c hc i => ?_, fun h l hl => ?_⟩
  · have h0 := h _ ((key c).trans ((Quotient.mk_eq_zero _).mpr hc))
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Finsupp.mapRange_apply (hf := map_zero _), h0,
      zero_apply]
  · obtain ⟨c, rfl⟩ := Finsupp.mapRange_surjective _ (map_zero _) Ideal.Quotient.mk_surjective l
    ext i
    rw [Finsupp.mapRange_apply, zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact h c ((Quotient.mk_eq_zero _).mp ((key c).symm.trans hl)) i

/-- If `f` and `g` map to modules over `R ⧸ I` for a prime ideal `I`, and the `f (v i)` and the
`g (w j)` are linearly independent, then a combination of the `v i ⊗ w j` in `I • ⊤` has all its
coefficients in `I`. -/
private theorem mem_of_sum_smul_tmul_mem [I.IsPrime] {A B : Type*} [AddCommGroup A] [Module R A]
    [Module (R ⧸ I) A] [IsScalarTower R (R ⧸ I) A] [AddCommGroup B] [Module R B]
    [Module (R ⧸ I) B] [IsScalarTower R (R ⧸ I) B] (f : M →ₗ[R] A) (g : N →ₗ[R] B)
    (hv : LinearIndependent (R ⧸ I) fun i => f (v i))
    (hw : LinearIndependent (R ⧸ I) fun j => g (w j)) (c : ι × κ →₀ R)
    (hc : (c.sum fun p a => a • (v p.1 ⊗ₜ[R] w p.2)) ∈ (I • ⊤ : Submodule R (M ⊗[R] N)))
    (p : ι × κ) : c p ∈ I := by
  let φ : M ⊗[R] N →ₗ[R] A ⊗[R ⧸ I] B :=
    TensorProduct.mapOfCompatibleSMul (R ⧸ I) R R A B ∘ₗ TensorProduct.map f g
  have hφ : I • ⊤ ≤ LinearMap.ker φ := smul_le.2 fun r hr x _ => by
    rw [LinearMap.mem_ker, map_smul, ← algebraMap_smul (R ⧸ I) r, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 hr, zero_smul]
  have h := LinearMap.mem_ker.1 (hφ hc)
  rw [map_finsuppSum] at h
  have h0 := linearIndependent_iff.1 (hv.tmul_of_isDomain hw)
    (c.mapRange (Ideal.Quotient.mk I) (map_zero _)) (by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), ← h]
      refine Finsupp.sum_congr fun q _ => ?_
      rw [map_smul, ← algebraMap_smul (R ⧸ I) (c q), Ideal.Quotient.algebraMap_eq]
      simp [φ])
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Finsupp.mapRange_apply (hf := map_zero _), h0, zero_apply]

end Submodule

open Submodule in
/-- If the classes of `v` and `w` modulo a prime ideal `I` are linearly independent over `R ⧸ I`,
then so are the classes of the products `v i ⊗ w j` in the tensor product. -/
theorem LinearIndependent.mk_tmul_of_isPrime [I.IsPrime]
    (hv : LinearIndependent (R ⧸ I) fun i =>
      (Submodule.Quotient.mk (v i) : M ⧸ (I • ⊤ : Submodule R M)))
    (hw : LinearIndependent (R ⧸ I) fun j =>
      (Submodule.Quotient.mk (w j) : N ⧸ (I • ⊤ : Submodule R N))) :
    LinearIndependent (R ⧸ I) fun p : ι × κ =>
      (Submodule.Quotient.mk (v p.1 ⊗ₜ[R] w p.2) :
        (M ⊗[R] N) ⧸ (I • ⊤ : Submodule R (M ⊗[R] N))) :=
  linearIndependent_mk_smul_top_iff.mpr (mem_of_sum_smul_tmul_mem (mkQ _) (mkQ _) hv hw)

namespace Submodule

variable {K V W : Type*} [CommRing K] [Algebra R K] [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V] [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]
  (S : Submonoid R) [IsLocalization S K] {L : Submodule R V} {L' : Submodule R W}

private theorem linearIndependent_mk_of_forall {x : ι → V} (hx : ∀ i, x i ∈ L)
    (h : ∀ c : ι →₀ R, (c.sum fun i a => a • x i) ∈ I • L → ∀ i, c i ∈ I) :
    LinearIndependent (R ⧸ I) fun i =>
      (Quotient.mk (⟨x i, hx i⟩ : L) : L ⧸ (I • ⊤ : Submodule R L)) := by
  refine linearIndependent_mk_smul_top_iff.mpr fun c hc => h c ?_
  rw [mem_smul_top_iff, ← L.subtype_apply, map_finsuppSum] at hc
  simpa only [map_smul, subtype_apply] using hc

include S in
/-- **Independence modulo a prime ideal in a tensor product of submodules.** Let `K` be a
localization of `R`, let `L` be a flat `R`-submodule of a `K`-module `V` and `L'` an `R`-submodule
of a flat `K`-module `W`. Let `x i ∈ L` and `y j ∈ L'` be families that are independent modulo the
prime ideal `I`: a combination in `I • L`, respectively `I • L'`, has all its coefficients in `I`.
Then the products `x i ⊗ y j` have this property for the span of the products of `L` and `L'`. -/
theorem mem_of_sum_smul_tmul_mem_smul [I.IsPrime] [Module.Flat R L] [Module.Flat K W]
    {x : ι → V} {y : κ → W} (hx : ∀ i, x i ∈ L) (hy : ∀ j, y j ∈ L')
    (hxI : ∀ c : ι →₀ R, (c.sum fun i a => a • x i) ∈ I • L → ∀ i, c i ∈ I)
    (hyI : ∀ c : κ →₀ R, (c.sum fun j a => a • y j) ∈ I • L' → ∀ j, c j ∈ I) (c : ι × κ →₀ R)
    (hc : (c.sum fun p a => a • (x p.1 ⊗ₜ[K] y p.2)) ∈
      I • map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L L') (p : ι × κ) : c p ∈ I := by
  have hli := (linearIndependent_mk_of_forall hx hxI).mk_tmul_of_isPrime
    (linearIndependent_mk_of_forall hy hyI)
  refine linearIndependent_mk_smul_top_iff.mp hli c ?_ p
  rw [← range_tensorProductMap, LinearMap.range_eq_map, ← map_smul''] at hc
  obtain ⟨z, hz, hzc⟩ := hc
  have hzeq : z = c.sum fun p a => a • ((⟨x p.1, hx p.1⟩ : L) ⊗ₜ[R] (⟨y p.2, hy p.2⟩ : L')) := by
    refine L.tensorProductMap_injective_of_flat (K := K) S L' ?_
    rw [hzc, map_finsuppSum]
    simp only [map_smul, tensorProductMap_tmul]
  exact hzeq ▸ hz

end Submodule
