/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Log.Norm

/-!
# The projection to the positive part of a diagonalizable subgroup

Let `Z → G` be a homomorphism from a diagonalizable group to an affine group over `k`, for instance
the inclusion of a central subgroup, and let `K` be a normed field over `k` and over `ℝ`. Suppose
that `k` has no zero divisors and that the coordinate algebra of `Z` is torsion-free over `k`; both
hold when `k` is a field. The points
`z ∈ Z(K)` have a positive part `exp (log z)`. Suppose that a positive power of every character of
`Z` extends to `G`, and that only characters of finite order of `G` are trivial on `Z`. Then
`a_Z → a_G` is an isomorphism, and the composite
```
G(K) → a_G ≃ a_Z → Z(K)
```
of the logarithm of `G`, the inverse of this isomorphism and the exponential of `Z` is a continuous
homomorphism which extends `z ↦ exp (log z)`. This file defines it and proves that it is natural,
is idempotent, and has compact kernel on `Z(K)` when `K` is proper.

For a central closed subgroup `Z`, powers of the characters of `Z` extend to `G` by
`BialgHom.exists_mapGroupLike_eq_pow`. For the centre of a reductive group over an algebraically
closed field of characteristic zero, both hypotheses hold and the centre is diagonalizable. The file
`TauCeti.Algebra.AlgebraicGroup.Reductive.PositiveCenter` treats this case over `ℂ`.

## Main declarations

* `TauCeti.RealCharacterSpace.positiveProjection`: the homomorphism `G(K) → Z(K)`.
* `TauCeti.RealCharacterSpace.map_logNorm_positiveProjection`: its logarithm has
  image `log x` in `a_G`.
* `TauCeti.RealCharacterSpace.positiveProjection_eq_one_iff`: its kernel is that of the logarithm.
* `TauCeti.RealCharacterSpace.positiveProjection_apply_of_mapGroupLike_eq_pow`: its value at a
  character of `Z` with a power extending to `G`.
* `TauCeti.RealCharacterSpace.positiveProjection_apply_mapGroupLike`: its value at the restriction
  of a character of `G`.
* `TauCeti.RealCharacterSpace.continuous_positiveProjection`: it is continuous.
* `TauCeti.RealCharacterSpace.mapDomain_positiveProjection`: it is natural in `Z → G`.
* `TauCeti.RealCharacterSpace.positiveProjection_mapDomain`: it extends `z ↦ exp (log z)`.
* `TauCeti.RealCharacterSpace.positiveProjection_mapDomain_positiveProjection`: it is idempotent.
* `TauCeti.RealCharacterSpace.isCompact_setOf_positiveProjection_mapDomain_eq_one`: its kernel on
  `Z(K)` is compact.

## References

* A. Borel, *Automorphic L-functions*, §§8–10.
-/

public section

noncomputable section

open Set WithConv
open TauCeti.PointTopology

namespace TauCeti.RealCharacterSpace

variable {k H C : Type*} [CommRing k] [NoZeroDivisors k] [Semiring H] [HopfAlgebra k H]
  [CommSemiring C] [HopfAlgebra k C] [Module.IsTorsionFree k C]
  (K : Type*) [NormedField K] [NormedAlgebra ℝ K] [Algebra k K] {f : H →ₐc[k] C}

/-- **The projection to the positive part.** Let `f : H → C` be the coordinate map of a homomorphism
`Z → G`, with `C` spanned by its characters. Suppose that a positive power of every character of
`Z` extends to `G`, and that only characters of finite order of `G` are trivial on `Z`. This is the
homomorphism `G(K) → Z(K)` which sends `x` to `exp a` for the element `a ∈ a_Z` whose image in
`a_G` is `log x`. -/
def positiveProjection (hC : Submodule.span k (range (GroupLike.val (R := k) (A := C))) = ⊤)
    (hpow : ∀ ψ : GroupLike k C, ∃ n, 0 < n ∧ ∃ χ : GroupLike k H, f.mapGroupLike χ = ψ ^ n)
    (hker : ∀ χ : GroupLike k H, f.mapGroupLike χ = 1 → IsOfFinOrder χ) :
    WithConv (H →ₐ[k] K) →* WithConv (C →ₐ[k] K) :=
  letI e := LinearEquiv.ofBijective (map f) (map_bijective_of_forall_exists_pow hpow hker)
  (expPoint K hC).comp (e.symm.toLinearMap.toAddMonoidHom.toMultiplicative.comp (logNorm k H K))

variable {K} (hC : Submodule.span k (range (GroupLike.val (R := k) (A := C))) = ⊤)
  (hpow : ∀ ψ : GroupLike k C, ∃ n, 0 < n ∧ ∃ χ : GroupLike k H, f.mapGroupLike χ = ψ ^ n)
  (hker : ∀ χ : GroupLike k H, f.mapGroupLike χ = 1 → IsOfFinOrder χ)

/-- The positive projection of `x` is `exp a` if `a ∈ a_Z` has image `log x` in `a_G`. -/
theorem positiveProjection_eq_expPoint {x : WithConv (H →ₐ[k] K)} {a : RealCharacterSpace k C}
    (h : map f a = (logNorm k H K x).toAdd) :
    positiveProjection K hC hpow hker x = expPoint K hC (.ofAdd a) := by
  have ha : (LinearEquiv.ofBijective (map f) (map_bijective_of_forall_exists_pow hpow hker)).symm
      (logNorm k H K x).toAdd = a := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, h]
  simp [positiveProjection, ha]

/-- The logarithm of the positive projection of `x` has image `log x` in `a_G`. -/
@[simp]
theorem map_logNorm_positiveProjection (x : WithConv (H →ₐ[k] K)) :
    map f (logNorm k C K (positiveProjection K hC hpow hker x)).toAdd =
      (logNorm k H K x).toAdd := by
  obtain ⟨a, ha⟩ := (map_bijective_of_forall_exists_pow hpow hker).surjective
    (logNorm k H K x).toAdd
  rw [positiveProjection_eq_expPoint hC hpow hker ha, logNorm_expPoint, toAdd_ofAdd, ha]

/-- The values of the positive projection are their own positive parts. -/
@[simp]
theorem expPoint_logNorm_positiveProjection (x : WithConv (H →ₐ[k] K)) :
    expPoint K hC (logNorm k C K (positiveProjection K hC hpow hker x)) =
      positiveProjection K hC hpow hker x := by
  have h := positiveProjection_eq_expPoint hC hpow hker
    (map_logNorm_positiveProjection hC hpow hker x)
  rw [ofAdd_toAdd] at h
  exact h.symm

/-- If the power `ψ ^ n` of a character of `Z` extends to a character `χ` of `G`, then the value of
`ψ` at the positive projection of `x` is the positive `n`-th root of `‖χ x‖`. -/
theorem positiveProjection_apply_of_mapGroupLike_eq_pow {ψ : GroupLike k C} {n : ℕ} (hn : n ≠ 0)
    {χ : GroupLike k H} (hχ : f.mapGroupLike χ = ψ ^ n) (x : WithConv (H →ₐ[k] K)) :
    (positiveProjection K hC hpow hker x).ofConv ψ =
      algebraMap ℝ K (Real.exp (Real.log ‖x.ofConv χ‖ / n)) := by
  rw [← expPoint_logNorm_positiveProjection, expPoint_apply, ← logNorm_apply,
    ← map_logNorm_positiveProjection hC hpow hker, map_apply, hχ, apply_pow,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]

/-- The value of a character of `G` at the positive projection of `x` is the absolute value of its
value at `x`. -/
@[simp]
theorem positiveProjection_apply_mapGroupLike (χ : GroupLike k H) (x : WithConv (H →ₐ[k] K)) :
    (positiveProjection K hC hpow hker x).ofConv (f.mapGroupLike χ) =
      algebraMap ℝ K ‖x.ofConv χ‖ := by
  rw [positiveProjection_apply_of_mapGroupLike_eq_pow hC hpow hker one_ne_zero (pow_one _).symm,
    Nat.cast_one, div_one, Real.exp_log (norm_pos_iff.2 (χ.ofConv_apply_ne_zero x))]

/-- The kernel of the positive projection is the kernel of the logarithm of `G`. -/
theorem positiveProjection_eq_one_iff {x : WithConv (H →ₐ[k] K)} :
    positiveProjection K hC hpow hker x = 1 ↔ logNorm k H K x = 1 := by
  rw [← expPoint_logNorm_positiveProjection, map_eq_one_iff _ (expPoint_injective K hC),
    ← toAdd_eq_zero, ← toAdd_eq_zero, ← map_logNorm_positiveProjection hC hpow hker,
    map_eq_zero_iff _ (map_injective_of_forall_exists_pow hpow)]

variable (K) in
/-- The positive projection is continuous. -/
@[fun_prop]
theorem continuous_positiveProjection : Continuous (positiveProjection K hC hpow hker) := by
  refine (continuous_withConv_iff_groupLike hC).2 fun ψ ↦ ?_
  obtain ⟨n, hn, χ, hχ⟩ := hpow ψ
  simp only [positiveProjection_apply_of_mapGroupLike_eq_pow hC hpow hker hn.ne' hχ]
  refine (continuous_algebraMap ℝ K).comp (Real.continuous_exp.comp (Continuous.div_const ?_ _))
  exact (continuous_eval_ofConv (χ : H)).norm.log fun x ↦
    norm_ne_zero_iff.2 (χ.ofConv_apply_ne_zero x)

/-- **Naturality of the positive projection.** Let `φ` and `φ'` be the coordinate maps of
homomorphisms `G' → G` and `Z' → Z` compatible with `Z → G` and `Z' → G'`. They commute with the
positive projections. -/
theorem mapDomain_positiveProjection {H' C' : Type*} [Semiring H'] [HopfAlgebra k H']
    [CommSemiring C'] [HopfAlgebra k C'] [Module.IsTorsionFree k C'] {f' : H' →ₐc[k] C'}
    (hC' : Submodule.span k (range (GroupLike.val (R := k) (A := C'))) = ⊤)
    (hpow' : ∀ ψ : GroupLike k C', ∃ n, 0 < n ∧ ∃ χ : GroupLike k H', f'.mapGroupLike χ = ψ ^ n)
    (hker' : ∀ χ : GroupLike k H', f'.mapGroupLike χ = 1 → IsOfFinOrder χ)
    {φ : H →ₐc[k] H'} {φ' : C →ₐc[k] C'} (h : φ'.comp f = f'.comp φ) (x : WithConv (H' →ₐ[k] K)) :
    φ'.mapDomain (positiveProjection K hC' hpow' hker' x) =
      positiveProjection K hC hpow hker (φ.mapDomain x) := by
  rw [← expPoint_logNorm_positiveProjection hC' hpow' hker' x, mapDomain_expPoint hC' hC]
  refine (positiveProjection_eq_expPoint hC hpow hker ?_).symm
  rw [← LinearMap.comp_apply, ← map_comp, h, map_comp, LinearMap.comp_apply,
    map_logNorm_positiveProjection, logNorm_mapDomain, toAdd_ofAdd]

/-- The positive projection extends `z ↦ exp (log z)` from `Z(K)` to `G(K)`. -/
@[simp]
theorem positiveProjection_mapDomain (z : WithConv (C →ₐ[k] K)) :
    positiveProjection K hC hpow hker (f.mapDomain z) = expPoint K hC (logNorm k C K z) := by
  rw [positiveProjection_eq_expPoint hC hpow hker (a := (logNorm k C K z).toAdd)
    (by rw [logNorm_mapDomain, toAdd_ofAdd]), ofAdd_toAdd]

/-- The positive projection is idempotent. -/
theorem positiveProjection_mapDomain_positiveProjection (x : WithConv (H →ₐ[k] K)) :
    positiveProjection K hC hpow hker (f.mapDomain (positiveProjection K hC hpow hker x)) =
      positiveProjection K hC hpow hker x := by
  rw [positiveProjection_mapDomain, expPoint_logNorm_positiveProjection]

/-- The kernel of the positive projection on `Z(K)` is compact, for a proper field `K`. -/
theorem isCompact_setOf_positiveProjection_mapDomain_eq_one {C : Type*} [CommRing C]
    [HopfAlgebra k C] [Module.IsTorsionFree k C] [ProperSpace K] {f : H →ₐc[k] C}
    (hC : Submodule.span k (range (GroupLike.val (R := k) (A := C))) = ⊤)
    (hpow : ∀ ψ : GroupLike k C, ∃ n, 0 < n ∧ ∃ χ : GroupLike k H, f.mapGroupLike χ = ψ ^ n)
    (hker : ∀ χ : GroupLike k H, f.mapGroupLike χ = 1 → IsOfFinOrder χ) :
    IsCompact {z : WithConv (C →ₐ[k] K) |
      positiveProjection K hC hpow hker (f.mapDomain z) = 1} := by
  simpa only [positiveProjection_mapDomain, map_eq_one_iff _ (expPoint_injective K hC)] using
    isCompact_setOf_logNorm_eq_one hC

end TauCeti.RealCharacterSpace
