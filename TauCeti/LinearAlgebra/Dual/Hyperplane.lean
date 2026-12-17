/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Counting hyperplanes that miss a vector

Let `V` be a vector space of finite dimension `m` over a field with `q` elements. The hyperplanes
of `V` that do not contain a given nonzero vector `v` are the kernels of the linear forms `f` with
`f v = 1`. These forms make up a coset of a subspace of dimension `m - 1` of the dual space, and
distinct forms with `f v = 1` have distinct kernels, so there are `q ^ (m - 1)` such hyperplanes.

## Main results

* `Submodule.natCard_isCoatom_notMem`: a vector space of finite dimension `m` has
  `q ^ (m - 1)` hyperplanes not containing a given nonzero vector.
-/

public section

open Module

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The hyperplanes of a vector space `V` of finite dimension `m` that do not contain a given
nonzero vector `v` are `q ^ (m - 1)` in number, where `q` is the number of scalars. -/
theorem natCard_isCoatom_notMem [FiniteDimensional K V] {v : V} (hv : v ≠ 0) :
    Nat.card {t : Submodule K V // IsCoatom t ∧ v ∉ t} = Nat.card K ^ (finrank K V - 1) := by
  -- The linear forms `f` with `f v = 1` form a fibre of the evaluation at `v`, a coset of its
  -- kernel, and `f ↦ ker f` maps them bijectively onto the hyperplanes missing `v`.
  let φ : Dual K V →ₗ[K] K := Dual.eval K V v
  have hφ (f : Dual K V) : φ f = f v := Dual.eval_apply K V v f
  obtain ⟨f₀, hf₀⟩ := Projective.exists_dual_eq_one K hv
  have hsurj : Function.Surjective φ := fun c => ⟨c • f₀, by simp [hφ, hf₀]⟩
  have h1 (f : φ ⁻¹' {1}) : f.val v = 1 :=
    (hφ f.val).symm.trans (Set.mem_singleton_iff.1 (Set.mem_preimage.1 f.property))
  let e : (φ ⁻¹' {1}) → {t : Submodule K V // IsCoatom t ∧ v ∉ t} := fun f =>
    ⟨LinearMap.ker f.val, LinearMap.isCoatom_ker_of_surjective fun c =>
      ⟨c • v, by simp [h1]⟩, by simp [h1]⟩
  have he : Function.Bijective e := by
    refine ⟨fun f g hfg => Subtype.ext ?_, fun t => ?_⟩
    · exact Dual.eq_of_ker_eq_of_apply_eq v (congrArg Subtype.val hfg) ((h1 f).trans (h1 g).symm)
        (by simp [h1])
    · -- The projection onto `K ∙ v` along `t`, read as a scalar, is the form with kernel `t`.
      have hinj : Function.Injective (LinearMap.toSpanSingleton K V v) :=
        smul_left_injective K hv
      have hc : IsCompl (LinearMap.range (LinearMap.toSpanSingleton K V v)) t := by
        rw [← LinearMap.span_singleton_eq_range]
        exact (isCompl_span_singleton_of_isCoatom_of_notMem t.property.1 t.property.2).symm
      have hker := LinearMap.ker_linearProjOfIsCompl _ _ hinj hc
      refine ⟨⟨LinearMap.linearProjOfIsCompl _ _ hinj hc, ?_⟩, Subtype.ext hker⟩
      simpa [hφ] using LinearMap.linearProjOfIsCompl_apply_left _ _ hinj hc 1
  have hker : finrank K (LinearMap.ker φ) = finrank K V - 1 := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_self,
      Subspace.dual_finrank_eq] at this
    omega
  calc Nat.card {t : Submodule K V // IsCoatom t ∧ v ∉ t}
      = Nat.card (φ ⁻¹' {1}) := (Nat.card_congr (Equiv.ofBijective e he)).symm
    _ = Nat.card φ.toAddMonoidHom.ker :=
        Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective (f := φ.toAddMonoidHom) hsurj 1)
    _ = Nat.card (LinearMap.ker φ) := Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    _ = Nat.card K ^ (finrank K V - 1) := by rw [natCard_eq_pow_finrank (K := K), hker]

end Submodule
