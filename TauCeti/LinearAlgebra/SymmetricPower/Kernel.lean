/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.Algebra
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The kernel of a symmetric power

Over a field, two linear maps induce the same positive-degree symmetric power exactly
when they differ by a root of unity of order dividing the degree. Testing pure powers
against linear forms detects proportionality at each vector. A mixed tensor then fixes
the same scalar for all vectors, without division by the factorial of the degree.
-/

public section

open scoped TensorProduct

namespace SymmetricPower

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ} {f g : V →ₗ[K] W}

private theorem pow_apply_eq_of_map_eq (h : map (ι := Fin d) f = map g)
    (v : V) (ℓ : Module.Dual K W) : ℓ (f v) ^ d = ℓ (g v) ^ d := by
  have he := LinearMap.congr_fun h (⨂ₛ[K] (_ : Fin d), v)
  rw [map_tprod, map_tprod] at he
  simpa using congrArg (fun x ↦ SymmetricAlgebra.lift ℓ (toSymmetricAlgebra K W d x)) he

/-- Two linear maps inducing the same positive symmetric power differ by a scalar
whose order divides the degree. -/
theorem map_eq_map_iff (hd : d ≠ 0) :
    map (ι := Fin d) f = map g ↔ ∃ a : K, a ^ d = 1 ∧ f = a • g := by
  have hscale (a : K) (ha : a ^ d = 1) : map (ι := Fin d) (a • g) = map g := by
    simp [ha]
  constructor
  · intro h
    have hspan (v : V) : f v ∈ Submodule.span K {g v} := by
      by_contra hout
      obtain ⟨ℓ, hne, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hout inferInstance
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_eq_bot] at hzero
      exact pow_ne_zero d hne ((pow_apply_eq_of_map_eq h v ℓ).trans (by rw [hzero, zero_pow hd]))
    by_cases hg : ∀ v, g v = 0
    · refine ⟨1, one_pow _, LinearMap.ext fun v ↦ ?_⟩
      simpa [hg] using hspan v
    obtain ⟨v, hv⟩ := not_forall.mp hg
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hspan v)
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one K hv
    have ha' : a ^ d = 1 := by
      simpa [← ha, hℓ] using pow_apply_eq_of_map_eq h v ℓ
    refine ⟨a, ha', ?_⟩
    have he := h.trans (hscale a ha').symm
    have hne : f v ≠ 0 := by
      rw [← ha]
      exact smul_ne_zero ((pow_ne_zero_iff hd).mp (by rw [ha']; exact one_ne_zero)) hv
    -- Cancel the common factors contributed by v in the symmetric algebra.
    obtain _ | n := d
    · contradiction
    refine LinearMap.ext fun x ↦ SymmetricAlgebra.ι_injective K W ?_
    have hinj := SymmetricAlgebra.ι_injective K W
    apply mul_right_cancel₀ (pow_ne_zero n ((map_ne_zero_iff _ hinj).mpr hne))
    let m : Fin (n + 1) → V := Fin.cons x (fun _ ↦ v)
    have ht := LinearMap.congr_fun he (⨂ₛ[K] i, m i)
    rw [map_tprod, map_tprod] at ht
    simpa [m, Fin.prod_univ_succ, ← ha] using congrArg (toSymmetricAlgebra K W (n + 1)) ht
  · rintro ⟨a, ha, rfl⟩
    exact hscale a ha

/-- The kernel of the degree-`d` symmetric power consists precisely of scalar operators
whose scalar is a `d`-th root of unity. -/
theorem map_eq_one_iff (hd : d ≠ 0) {f : Module.End K V} :
    map (ι := Fin d) f = 1 ↔ ∃ a : K, a ^ d = 1 ∧ f = a • 1 := by
  simpa only [Module.End.one_eq_id, map_id] using map_eq_map_iff (f := f) (g := 1) hd

/-- Faithfully flat extension of scalars preserves and reflects equality of symmetric powers. -/
@[simp]
theorem map_baseChange_eq_iff {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f g : M →ₗ[R] N} (S : Type*) [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (d : ℕ) :
    map (ι := Fin d) (f.baseChange S) = map (g.baseChange S) ↔
      map (ι := Fin d) f = map g := by
  have hspan := TauCeti.span_one_tmul_eq_top (R := R) (A := S) (X := (id : M → M)) (by simp)
  -- Compare both maps on products of generators from the original module.
  let e := SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S) (M := N)
  have hinj : Function.Injective (e ∘ Algebra.TensorProduct.includeRight (R := R) (A := S)
      (B := SymmetricAlgebra R N)) := by
    refine e.injective.comp ?_
    intro x y h
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S)
    simpa only [Algebra.TensorProduct.includeRight_apply, TensorProduct.mk_apply] using h
  have hcompare (m : Fin d → M) :
      map (f.baseChange S) (⨂ₛ[S] i, (1 : S) ⊗ₜ[R] m i) =
        map (g.baseChange S) (⨂ₛ[S] i, (1 : S) ⊗ₜ[R] m i) ↔
      map f (⨂ₛ[R] i, m i) = map g (⨂ₛ[R] i, m i) := by
    rw [← (toSymmetricAlgebra_injective (R := S) (M := S ⊗[R] N) d).eq_iff,
      ← (toSymmetricAlgebra_injective (R := R) (M := N) d).eq_iff, ← hinj.eq_iff]
    simp only [map_tprod, toSymmetricAlgebra_tprod, LinearMap.baseChange_tmul, map_prod,
      Function.comp_apply, Algebra.TensorProduct.includeRight_apply, e,
      SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι]
  constructor
  · exact fun h ↦ SymmetricPower.ext fun m ↦ (hcompare m).mp (LinearMap.congr_fun h _)
  · intro h
    exact LinearMap.ext_on_range (span_tprod_comp_eq_top_of_span_eq_top hspan)
      fun m ↦ (hcompare m).mpr (LinearMap.congr_fun h _)

end SymmetricPower
