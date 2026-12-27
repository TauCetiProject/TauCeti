/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.RationalEndomorphism
-- Proof-only: the dual of an endomorphism is its trace minus itself.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
-- Proof-only: a subgroup is of index two when products of outside elements lie in it.
import TauCeti.GroupTheory.Index.Two
-- Proof-only: a normal subgroup of index dividing two contains every square.
import TauCeti.GroupTheory.Index.CommutePow
-- Proof-only: a formally real field has characteristic zero.
import Mathlib.Algebra.Ring.Semireal.Basic

/-!
# The Galois action on the geometric endomorphisms in characteristic zero

Let `W` be an elliptic curve over a field `F` of characteristic zero and `K / F` an extension. An
endomorphism `f` of `W⁄K` acts on the invariant differential by a scalar `[f] ∈ K`, and Galois
conjugation acts on these scalars through the automorphism: `[f^σ] = σ([f])`
(`TauCeti.Isogeny.Hom.differentialScalar_galoisConj`; compare Silverman, *Advanced Topics*,
II.2.2(a)). In characteristic zero `f ↦ [f]` is injective, so the action is read off the scalars.

The scalar `[f]` is a root of `X² - t X + deg f`, where `t` is the trace of `f`, whose other root is
`[f̂] = t - [f]`. Hence every conjugate of `f` is `f` or its dual `f̂`. By additivity the choice is
the same for all endomorphisms at once: an automorphism `σ` either fixes every endomorphism or
sends every endomorphism to its dual
(`TauCeti.Isogeny.Hom.forall_galoisConj_eq_or_forall_galoisConj_eq_dual`).

If moreover `F` is the fixed field of `Aut(K / F)`, as for a Galois extension or for an
algebraically closed field `K`, and some endomorphism has its scalar outside `F`, the automorphisms
fixing every endomorphism form a subgroup of index two
(`TauCeti.Isogeny.Hom.index_ker_galoisAction_eq_two`). This applies whenever `F` is formally real,
for instance a totally real number field, and `W` has a geometric endomorphism which is not an
integer: its scalar then lies outside `F`
(`WeierstrassCurve.mem_range_intCast_of_endDifferentialRingHom_mem_range`).

Informally, if `W` has geometric complex multiplication by an order in the imaginary quadratic field
`T`, embedded in `K` by the scalars, the automorphisms fixing every endomorphism are those fixing
`T`, so they form `Gal(K / FT)`, and the others act on `T` by complex conjugation. The field `T` and
these identifications are not formalised here.

## Main results

* `TauCeti.Isogeny.Hom.differentialScalar_galoisConj`: `[f^σ] = σ([f])`.
* `TauCeti.Isogeny.Hom.galoisConj_eq_or_eq_dual`: every conjugate of `f` is `f` or `f̂`.
* `TauCeti.Isogeny.Hom.forall_galoisConj_eq_or_forall_galoisConj_eq_dual`: an automorphism fixes
  every endomorphism or sends every endomorphism to its dual.
* `TauCeti.Isogeny.Hom.galoisConj_eq_dual_of_notMem_ker`: an automorphism moving some
  endomorphism sends every endomorphism to its dual.
* `TauCeti.Isogeny.Hom.index_ker_galoisAction_dvd_two` and
  `TauCeti.Isogeny.Hom.sq_mem_ker_galoisAction`: the automorphisms fixing every endomorphism form a
  subgroup of index one or two, which contains the square of every automorphism.
* `TauCeti.Isogeny.Hom.index_ker_galoisAction_eq_two`: if `F` is the fixed field of `Aut(K / F)` and
  some endomorphism has its scalar outside `F`, the automorphisms fixing every endomorphism form a
  subgroup of index two.
* `TauCeti.Isogeny.Hom.index_ker_galoisAction_eq_two_of_isFormallyReal`: the same if `F` is the
  fixed field of `Aut(K / F)` and formally real, and some endomorphism is not an integer.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.1.1 and
  II.2.2.
* B. V. Le Hung, *A geometric prime switch for elliptic curves over totally real and CM fields*,
  discussion draft, 2026, §5.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

section General

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- **Conjugation acts on the differential scalar through the automorphism**: `[f^σ] = σ([f])`
(compare Silverman, *Advanced Topics*, II.2.2(a)). -/
@[simp]
theorem differentialScalar_galoisConj (f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine)
    (σ : K ≃ₐ[F] K) :
    (f.galoisConj W₁ W₂ σ).differentialScalar = σ f.differentialScalar := by
  apply smul_left_injective K (invariantDifferential_ne_zero (W₁⁄K).toAffine)
  dsimp only
  rw [← pullbackDifferential_invariantDifferential_eq_differentialScalar_smul]
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp
  rw [galoisConj_ofIsogeny, pullbackDifferential_ofIsogeny]
  refine Isogeny.pullbackDifferential_galoisConj_invariantDifferential_eq_smul W₁ W₂ φ σ ?_
  rw [← pullbackDifferential_ofIsogeny,
    pullbackDifferential_invariantDifferential_eq_differentialScalar_smul]

/-- In characteristic zero a morphism is fixed by `σ` exactly when its differential scalar is. -/
theorem galoisConj_eq_self_iff [CharZero F]
    {f : Hom (W₁⁄K).toAffine (W₂⁄K).toAffine} {σ : K ≃ₐ[F] K} :
    f.galoisConj W₁ W₂ σ = f ↔ σ f.differentialScalar = f.differentialScalar := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  rw [← (differentialScalar_injective (W₁ := (W₁⁄K).toAffine)
      (W₂ := (W₂⁄K).toAffine)).eq_iff, differentialScalar_galoisConj]

end General

variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W : WeierstrassCurve F) [W.IsElliptic]

section CharZero

variable [CharZero F]

/-- **Every conjugate of an endomorphism is itself or its dual**, in characteristic zero. -/
theorem galoisConj_eq_or_eq_dual (f : Hom (W⁄K).toAffine (W⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    f.galoisConj W W σ = f ∨ f.galoisConj W W σ = f.dual := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hroot := congrArg (endDifferentialRingHom (W⁄K)) (mul_self_eq_polar_smul_sub_degree f)
  have hdual := congrArg (endDifferentialRingHom (W⁄K)) (dual_eq_polar_smul_one_sub f)
  simp only [zsmul_eq_mul, mul_one, _root_.map_mul, _root_.map_sub, _root_.map_intCast]
    at hroot hdual
  -- `σ [f]` is a root of the same quadratic `X² - t X + deg f` as `[f]`, and `[f] + [f̂] = t`, for
  -- the trace `t` of `f`
  have hσ := congrArg σ hroot
  simp only [_root_.map_mul, _root_.map_sub, _root_.map_intCast] at hσ
  have h : (σ (endDifferentialRingHom (W⁄K) f) - endDifferentialRingHom (W⁄K) f) *
      (σ (endDifferentialRingHom (W⁄K) f) - endDifferentialRingHom (W⁄K) f.dual) = 0 := by
    rw [hdual]
    linear_combination hσ - hroot
  simp only [WeierstrassCurve.endDifferentialRingHom_apply] at h
  simp_rw [← differentialScalar_galoisConj] at h
  rcases mul_eq_zero.mp h with h | h
  · exact .inl (differentialScalar_injective (sub_eq_zero.mp h))
  · exact .inr (differentialScalar_injective (sub_eq_zero.mp h))

/-- **An automorphism fixes every endomorphism or sends every endomorphism to its dual**, in
characteristic zero. -/
theorem forall_galoisConj_eq_or_forall_galoisConj_eq_dual (σ : K ≃ₐ[F] K) :
    (∀ f : Hom (W⁄K).toAffine (W⁄K).toAffine, f.galoisConj W W σ = f) ∨
      ∀ f : Hom (W⁄K).toAffine (W⁄K).toAffine, f.galoisConj W W σ = f.dual := by
  -- if `f^σ = f̂ ≠ f` and `g^σ = g ≠ ĝ`, then `(f + g)^σ = f̂ + g` is neither `f + g` nor `f̂ + ĝ`
  by_contra! ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
  have hf' := (galoisConj_eq_or_eq_dual W f σ).resolve_left hf
  have hg' := (galoisConj_eq_or_eq_dual W g σ).resolve_right hg
  rcases galoisConj_eq_or_eq_dual W (f + g) σ with h | h <;>
    rw [galoisConj_add, hf', hg'] at h
  · exact hf (hf'.trans (add_right_cancel h))
  · rw [dual_add] at h
    exact hg (hg'.trans (add_left_cancel h))

/-- **An automorphism moving some endomorphism sends every endomorphism to its dual**, in
characteristic zero. -/
theorem galoisConj_eq_dual_of_notMem_ker {σ : K ≃ₐ[F] K} (hσ : σ ∉ (galoisAction K W).ker)
    (f : Hom (W⁄K).toAffine (W⁄K).toAffine) : f.galoisConj W W σ = f.dual :=
  (forall_galoisConj_eq_or_forall_galoisConj_eq_dual W σ).resolve_left
    (fun h ↦ hσ ((mem_ker_galoisAction W).mpr h)) f

/-- **The product of two automorphisms moving some endomorphism fixes every endomorphism**, in
characteristic zero: each of them sends every endomorphism to its dual. -/
theorem mul_mem_ker_galoisAction_of_notMem {σ τ : K ≃ₐ[F] K} (hσ : σ ∉ (galoisAction K W).ker)
    (hτ : τ ∉ (galoisAction K W).ker) : σ * τ ∈ (galoisAction K W).ker :=
  (mem_ker_galoisAction W).mpr fun f ↦ by
    rw [← galoisConj_galoisConj, galoisConj_eq_dual_of_notMem_ker W hτ,
      galoisConj_eq_dual_of_notMem_ker W hσ, dual_dual]

variable (K) in
/-- **The automorphisms fixing every endomorphism form a subgroup of index one or two**, in
characteristic zero. The index is one for instance when `W` has no complex multiplication over `K`,
or when its complex multiplications are defined over `F`. -/
theorem index_ker_galoisAction_dvd_two : (galoisAction K W).ker.index ∣ 2 :=
  Subgroup.index_dvd_two_of_mul_mem fun _ _ ↦ mul_mem_ker_galoisAction_of_notMem W

/-- **The square of an automorphism fixes every endomorphism**, in characteristic zero. -/
theorem sq_mem_ker_galoisAction (σ : K ≃ₐ[F] K) : σ ^ 2 ∈ (galoisAction K W).ker :=
  (galoisAction K W).ker.pow_mem_of_index_dvd (index_ker_galoisAction_dvd_two K W) σ

/-- **The automorphisms fixing every endomorphism form a subgroup of index two**, in characteristic
zero, if `F` is the fixed field of `Aut(K / F)`, for instance if `K / F` is Galois, and some
endomorphism has its differential scalar outside `F`. -/
theorem index_ker_galoisAction_eq_two [Algebra.IsInvariant F K (K ≃ₐ[F] K)]
    {f : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hf : endDifferentialRingHom (W⁄K) f ∉ Set.range (algebraMap F K)) :
    (galoisAction K W).ker.index = 2 := by
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : K ≃ₐ[F] K,
      σ (endDifferentialRingHom (W⁄K) f) ≠ endDifferentialRingHom (W⁄K) f := by
    by_contra! h
    exact hf (Algebra.IsInvariant.isInvariant (G := K ≃ₐ[F] K) _ fun σ ↦
      (AlgEquiv.smul_def σ _).trans (h σ))
  have hσ₀H : σ₀ ∉ (galoisAction K W).ker := fun h ↦ by
    have hfix : σ₀ f.differentialScalar = f.differentialScalar :=
      (galoisConj_eq_self_iff.mp ((mem_ker_galoisAction W).mp h f))
    exact hσ₀ (by
      rw [WeierstrassCurve.endDifferentialRingHom_apply]
      exact hfix)
  exact Subgroup.index_eq_two_of_mul_mem
    (fun _ _ ↦ mul_mem_ker_galoisAction_of_notMem W) hσ₀H

end CharZero

/-- **Over a formally real field, geometric complex multiplication gives an index-two subgroup**:
if `F` is formally real (for instance a totally real number field), `F` is the fixed field of
`Aut(K / F)` (for instance if `K / F` is Galois) and some endomorphism of `W⁄K` is not an integer,
then the automorphisms fixing every endomorphism form a subgroup of index two. -/
theorem index_ker_galoisAction_eq_two_of_isFormallyReal [Algebra.IsInvariant F K (K ≃ₐ[F] K)]
    [IsFormallyReal F] {f : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom (W⁄K).toAffine (W⁄K).toAffine)) :
    (galoisAction K W).ker.index = 2 :=
  have : CharZero F := inferInstance
  index_ker_galoisAction_eq_two W fun h ↦ hf (mem_range_intCast_of_endDifferentialRingHom_mem_range
    (W⁄K) h)

end TauCeti.Isogeny.Hom

end
