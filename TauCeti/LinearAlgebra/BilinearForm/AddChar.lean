/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Character sums of a bilinear form over a subspace

For a bilinear form `ω` on a vector space `V` over a field `k`, a nontrivial additive character
`ψ` of `k` with values in a domain, and a finite subspace `A`, the sum `∑_{a ∈ A} ψ(ω(a, v))` is
`|A|` when `v` lies in the orthogonal `ω.orthogonal A` and vanishes otherwise
(`LinearMap.BilinForm.sum_addChar_apply_eq_ite`).
-/

public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {k V K : Type*} [Field k] [AddCommGroup V] [Module k V] [CommSemiring K] [IsDomain K]

/-- **Character sums over a subspace**: for a nontrivial additive character `ψ` of `k` with values
in a domain and a finite subspace `A`, the sum `∑_{a ∈ A} ψ(ω(a, v))` is `|A|` when `v` is
orthogonal to `A` and `0` otherwise. -/
theorem sum_addChar_apply_eq_ite {ψ : AddChar k K} (hψ : ψ ≠ 1) (ω : BilinForm k V)
    (A : Submodule k V) [Fintype A] (v : V) [Decidable (v ∈ ω.orthogonal A)] :
    ∑ a : A, ψ (ω a v) = if v ∈ ω.orthogonal A then (Fintype.card A : K) else 0 := by
  split_ifs with hv
  · have h0 (a : A) : ω a v = 0 := hv a a.property
    simp [h0]
  obtain ⟨a₀, ha₀, hav⟩ : ∃ a₀ ∈ A, ω a₀ v ≠ 0 := by
    by_contra! h
    exact hv h
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.1 hψ
  let χ : AddChar A K := ψ.compAddMonoidHom ((ω.flip v).domRestrict A).toAddMonoidHom
  have hχ : χ ≠ 1 := AddChar.ne_one_iff.2
    ⟨⟨(t / ω a₀ v) • a₀, A.smul_mem _ ha₀⟩, by simpa [χ, div_mul_cancel₀ _ hav] using ht⟩
  classical
  -- The trivial character `1` of `A` is also written `0`.
  have hχ0 : χ ≠ 0 := hχ
  simpa [χ, hχ0] using χ.sum_eq_ite

end LinearMap.BilinForm
