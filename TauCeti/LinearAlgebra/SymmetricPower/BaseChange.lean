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

/-!
# Equality of symmetric powers after base change

Two linear maps induce the same map on a symmetric power if and only if they do so
after a faithfully flat extension of scalars. This allows the comparison to be made
over a larger coefficient ring in any degree.
-/

public section

open scoped TensorProduct

namespace SymmetricPower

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
