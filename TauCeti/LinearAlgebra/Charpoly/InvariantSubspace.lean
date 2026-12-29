/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.LinearAlgebra.Charpoly.Degree
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.End.OrbitSpan

/-!
# Invariant subspaces with a prescribed characteristic polynomial

Let `T` be an endomorphism of a finite-dimensional vector space `E` over a field `K`. The
characteristic polynomial of the restriction of `T` to an invariant subspace is a monic divisor of
that of `T`. Conversely every monic divisor `p` of `T.charpoly` arises in this way. For
`p = X - C a` the subspace is an eigenline; over `ℝ` an irreducible quadratic divisor gives an
invariant plane carrying a pair of conjugate nonreal eigenvalues.

## Main results

* `LinearMap.exists_invariant_charpoly_restrict_eq_iff`: `p` is the characteristic polynomial of
  the restriction of `T` to some invariant subspace exactly when `p` is monic and divides
  `T.charpoly`.
-/

public section

open Module Polynomial

namespace LinearMap

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- A monic irreducible divisor of the characteristic polynomial of `T` is the characteristic
polynomial of `T` on the subspace spanned by the iterates of a vector killed by `p(T)`. -/
private theorem exists_invariant_charpoly_restrict_eq_of_irreducible (T : E →ₗ[K] E) {p : K[X]}
    (hp : Irreducible p) (hpm : p.Monic) (hdvd : p ∣ T.charpoly) :
    ∃ (W : Submodule K E) (hW : ∀ x ∈ W, T x ∈ W), (T.restrict hW).charpoly = p := by
  have hker : ker (aeval T p) ≠ ⊥ := fun h ↦ hp.coprime_iff_not_dvd.1
    (isUnit_aeval_iff_isCoprime_charpoly.1 ((isUnit_iff_ker_eq_bot _).2 h)).symm hdvd
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let W := Submodule.span K (Set.range fun n : ℕ ↦ T^[n] v)
  have hW : ∀ x ∈ W, T x ∈ W := Module.End.mapsTo_span_range_iterate T v
  have hW0 : Nontrivial W :=
    ⟨⟨⟨v, Submodule.subset_span ⟨0, rfl⟩⟩, 0, by simpa [Subtype.ext_iff] using hv0⟩⟩
  have haeval : aeval (T.restrict hW) p = 0 := by
    refine (Module.End.aeval_restrict_eq_zero_iff T hW p).2 (Submodule.span_le.2 ?_)
    rintro _ ⟨n, rfl⟩
    exact Set.MapsTo.iterate (Module.End.mapsTo_ker_aeval T p) n hv
  obtain ⟨j, hj⟩ := (T.restrict hW).exists_charpoly_eq_pow_of_isNilpotent_aeval hp hpm
    (haeval ▸ IsNilpotent.zero)
  have hdim : finrank K W = j * p.natDegree := by
    rw [← (T.restrict hW).charpoly_natDegree, hj, hpm.natDegree_pow]
  have hle : finrank K W ≤ p.natDegree :=
    Module.End.finrank_span_range_iterate_le_natDegree T hpm hv
  have hj1 : j = 1 := by
    have h0 : 0 < j * p.natDegree := hdim ▸ finrank_pos
    exact le_antisymm (Nat.le_of_mul_le_mul_right (by rwa [one_mul, ← hdim]) hp.natDegree_pos)
      (Nat.pos_of_mul_pos_right h0)
  exact ⟨W, hW, by rw [hj, hj1, pow_one]⟩

/-- **Invariant subspaces and divisors of the characteristic polynomial.** A polynomial `p` is the
characteristic polynomial of the restriction of `T` to some invariant subspace exactly when it is
monic and divides the characteristic polynomial of `T`. -/
theorem exists_invariant_charpoly_restrict_eq_iff (T : E →ₗ[K] E) {p : K[X]} :
    (∃ (W : Submodule K E) (hW : ∀ x ∈ W, T x ∈ W), (T.restrict hW).charpoly = p) ↔
      p.Monic ∧ p ∣ T.charpoly := by
  constructor
  · rintro ⟨W, hW, rfl⟩
    exact ⟨charpoly_monic _, charpoly_dvd_of_injective_of_comp_eq_comp _ T W.subtype
      W.injective_subtype rfl⟩
  rintro ⟨hpm, hdvd⟩
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p E with
  | _ n ih =>
  by_cases hu : IsUnit p
  · obtain rfl := hpm.eq_one_of_isUnit hu
    exact ⟨⊥, by simp, charpoly_eq_one_of_subsingleton _⟩
  -- split off an irreducible factor `q` and apply the induction hypothesis to the quotient
  obtain ⟨q, hqm, hq, r, rfl⟩ := exists_monic_irreducible_factor p hu
  have hrm : r.Monic := hqm.of_mul_monic_left hpm
  obtain ⟨W₁, hW₁, hq₁⟩ :=
    T.exists_invariant_charpoly_restrict_eq_of_irreducible hq hqm (dvd_of_mul_right_dvd hdvd)
  let S := W₁.mapQ W₁ T hW₁
  have hS : r ∣ S.charpoly := by
    rw [charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W₁ T hW₁, hq₁] at hdvd
    exact (mul_dvd_mul_iff_left hqm.ne_zero).1 hdvd
  obtain ⟨W₂, hW₂, hr₂⟩ := ih r.natDegree
    (by rw [← hn, hqm.natDegree_mul hrm]; have := hq.natDegree_pos; omega) S hrm hS rfl
  let W := W₂.comap W₁.mkQ
  have hW : ∀ x ∈ W, T x ∈ W := fun x hx ↦ hW₂ _ hx
  have hle : W₁ ≤ W := fun x hx ↦ by simp [W, (Submodule.Quotient.mk_eq_zero W₁).2 hx]
  refine ⟨W, hW, ?_⟩
  let π : W →ₗ[K] W₂ := W₁.mkQ.restrict fun _ hx ↦ hx
  rw [charpoly_eq_mul_of_exact (f := T.restrict hW) (fN := T.restrict hW₁) (fQ := S.restrict hW₂)
    (i := Submodule.inclusion hle) (π := π) (Submodule.inclusion_injective hle) ?_ ?_ rfl ?_,
    hq₁, hr₂]
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := W₁.mkQ_surjective y
    exact ⟨⟨x, hy⟩, rfl⟩
  · intro x
    simp [π, Subtype.ext_iff, Submodule.inclusion]
  · ext x
    simp [π, S]

end LinearMap
