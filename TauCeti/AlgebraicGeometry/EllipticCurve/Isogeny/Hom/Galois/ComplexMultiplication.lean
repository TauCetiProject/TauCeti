/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.RationalEndomorphism
-- Proof-only: the dual of an endomorphism is its trace minus itself.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree

/-!
# The Galois action on the geometric endomorphisms in characteristic zero

Let `W` be an elliptic curve over a field `F` of characteristic zero and `K / F` an extension. An
endomorphism `f` of `W⁄K` acts on the invariant differential by a scalar `[f] ∈ K`, and Galois
conjugation acts on these scalars through the automorphism: `[f^σ] = σ([f])`
(`TauCeti.Isogeny.Hom.endDifferentialRingHom_galoisConj`; compare Silverman, *Advanced Topics*,
II.2.2(a)). In characteristic zero `f ↦ [f]` is injective, so the action is read off the scalars.

The scalar `[f]` is a root of `X² - t X + deg f`, where `t` is the trace of `f`, whose other root is
`[f̂] = t - [f]`. Hence every conjugate of `f` is `f` or its dual `f̂`. By additivity the choice is
the same for all endomorphisms at once: an automorphism `σ` either fixes every endomorphism or
sends every endomorphism to its dual
(`TauCeti.Isogeny.Hom.forall_galoisConj_eq_or_forall_galoisConj_eq_dual`).
When `W` has geometric complex multiplication by an order in the imaginary quadratic field `T`,
the automorphisms of the first kind are those fixing `T` inside `K`, and those of the second kind
act on `T` by complex conjugation.

If moreover `K / F` is Galois and some endomorphism has its scalar outside `F`, the automorphisms
fixing every endomorphism form a subgroup of index two, `Gal(K / FT)`
(`TauCeti.Isogeny.Hom.index_ker_galoisAction_eq_two`). This applies whenever `F` is formally real,
for instance a totally real number field, and `W` has a geometric endomorphism which is not an
integer: its scalar, an element of the CM field `T`, lies outside `F`
(`WeierstrassCurve.mem_range_intCast_of_endDifferentialRingHom_mem_range`), so that `T ⊄ F`,
`[FT : F] = 2`, and the automorphisms outside `Gal(K / FT)` act on the endomorphisms as complex
conjugation.

## Main results

* `TauCeti.Isogeny.Hom.endDifferentialRingHom_galoisConj`: `[f^σ] = σ([f])`.
* `TauCeti.Isogeny.Hom.galoisConj_eq_or_eq_dual`: every conjugate of `f` is `f` or `f̂`.
* `TauCeti.Isogeny.Hom.forall_galoisConj_eq_or_forall_galoisConj_eq_dual`: an automorphism fixes
  every endomorphism or sends every endomorphism to its dual.
* `TauCeti.Isogeny.Hom.galoisConj_eq_dual_of_notMem_ker`: an automorphism moving some
  endomorphism sends every endomorphism to its dual.
* `TauCeti.Isogeny.Hom.index_ker_galoisAction_eq_two` and
  `TauCeti.Isogeny.Hom.index_ker_galoisAction_eq_two_of_isFormallyReal`: the automorphisms fixing
  every endomorphism form a subgroup of index two.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.1.1 and
  II.2.2.
* B. V. Le Hung, *A geometric prime switch for elliptic curves over totally real and CM fields*,
  discussion draft, 2026, §5.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W : WeierstrassCurve F) [W.IsElliptic]

/-- **Conjugation acts on the differential scalar through the automorphism**: `[f^σ] = σ([f])`
(compare Silverman, *Advanced Topics*, II.2.2(a)). -/
@[simp]
theorem endDifferentialRingHom_galoisConj (f : Hom (W⁄K).toAffine (W⁄K).toAffine)
    (σ : K ≃ₐ[F] K) :
    endDifferentialRingHom (W⁄K) (f.galoisConj W W σ) = σ (endDifferentialRingHom (W⁄K) f) := by
  apply smul_left_injective K (invariantDifferential_ne_zero (W⁄K).toAffine)
  dsimp only
  rw [← pullbackDifferential_invariantDifferential_eq_endDifferentialRingHom_smul]
  rcases eq_zero_or_exists_ofIsogeny f with rfl | ⟨φ, rfl⟩
  · simp
  rw [ofIsogeny_galoisConj, pullbackDifferential_ofIsogeny]
  refine Isogeny.pullbackDifferential_galoisConj_invariantDifferential_eq_smul W W φ σ ?_
  rw [← pullbackDifferential_ofIsogeny,
    pullbackDifferential_invariantDifferential_eq_endDifferentialRingHom_smul]

section CharZero

variable [CharZero F]

/-- In characteristic zero an endomorphism is fixed by `σ` exactly when its differential scalar
is. -/
theorem galoisConj_eq_iff {f : Hom (W⁄K).toAffine (W⁄K).toAffine} {σ : K ≃ₐ[F] K} :
    f.galoisConj W W σ = f ↔
      σ (endDifferentialRingHom (W⁄K) f) = endDifferentialRingHom (W⁄K) f := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  rw [← endDifferentialRingHom_galoisConj, (endDifferentialRingHom_injective (W⁄K)).eq_iff]

/-- **Every conjugate of an endomorphism is itself or its dual**, in characteristic zero: `[f^σ]`
and `[f]` are roots of the same quadratic `X² - t X + deg f`, whose other root is `[f̂]`. -/
theorem galoisConj_eq_or_eq_dual (f : Hom (W⁄K).toAffine (W⁄K).toAffine) (σ : K ≃ₐ[F] K) :
    f.galoisConj W W σ = f ∨ f.galoisConj W W σ = f.dual := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set t := QuadraticMap.polar (fun h : Hom (W⁄K).toAffine (W⁄K).toAffine ↦ (h.degree : ℤ)) f 1
  have hroot := congrArg (endDifferentialRingHom (W⁄K)) (mul_self_eq_polar_smul_sub_degree f)
  have hdual := congrArg (endDifferentialRingHom (W⁄K)) (dual_eq_polar_smul_one_sub f)
  rw [_root_.map_mul, _root_.map_sub, _root_.map_zsmul, _root_.map_zsmul, _root_.map_one] at hroot
  rw [_root_.map_sub, _root_.map_zsmul, _root_.map_one] at hdual
  -- `σ [f]` is a root of the same quadratic, and `[f] + [f̂] = t`
  have hσ := congrArg σ hroot
  simp only [_root_.map_mul, _root_.map_sub, _root_.map_zsmul, _root_.map_one] at hσ
  have h : (σ (endDifferentialRingHom (W⁄K) f) - endDifferentialRingHom (W⁄K) f) *
      (σ (endDifferentialRingHom (W⁄K) f) - endDifferentialRingHom (W⁄K) f.dual) = 0 := by
    rw [hdual]
    simp only [zsmul_eq_mul, mul_one] at hσ hroot ⊢
    linear_combination hσ - hroot
  simp_rw [← endDifferentialRingHom_galoisConj] at h
  rcases mul_eq_zero.mp h with h | h
  · exact .inl (endDifferentialRingHom_injective _ (sub_eq_zero.mp h))
  · exact .inr (endDifferentialRingHom_injective _ (sub_eq_zero.mp h))

/-- **An automorphism fixes every endomorphism or sends every endomorphism to its dual**, in
characteristic zero. If `f^σ = f̂ ≠ f` and `g^σ = g ≠ ĝ`, then `(f + g)^σ = f̂ + g` is neither
`f + g` nor `f̂ + ĝ`. -/
theorem forall_galoisConj_eq_or_forall_galoisConj_eq_dual (σ : K ≃ₐ[F] K) :
    (∀ f : Hom (W⁄K).toAffine (W⁄K).toAffine, f.galoisConj W W σ = f) ∨
      ∀ f : Hom (W⁄K).toAffine (W⁄K).toAffine, f.galoisConj W W σ = f.dual := by
  by_contra! ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
  have hf' := (galoisConj_eq_or_eq_dual W f σ).resolve_left hf
  have hg' := (galoisConj_eq_or_eq_dual W g σ).resolve_right hg
  rcases galoisConj_eq_or_eq_dual W (f + g) σ with h | h <;>
    rw [add_galoisConj, hf', hg'] at h
  · exact hf (hf'.trans (add_right_cancel h))
  · rw [dual_add] at h
    exact hg (hg'.trans (add_left_cancel h))

/-- **An automorphism moving some endomorphism sends every endomorphism to its dual**, in
characteristic zero. -/
theorem galoisConj_eq_dual_of_notMem_ker {σ : K ≃ₐ[F] K} (hσ : σ ∉ (galoisAction W).ker)
    (f : Hom (W⁄K).toAffine (W⁄K).toAffine) : f.galoisConj W W σ = f.dual :=
  (forall_galoisConj_eq_or_forall_galoisConj_eq_dual W σ).resolve_left
    (fun h ↦ hσ ((mem_ker_galoisAction W).mpr h)) f

/-- **The automorphisms fixing every endomorphism form a subgroup of index two**, if `K / F` is
Galois and some endomorphism has its differential scalar outside `F`. This subgroup is
`Gal(K / FT)`, for the CM field `T`. -/
theorem index_ker_galoisAction_eq_two [IsGalois F K] {f : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hf : endDifferentialRingHom (W⁄K) f ∉ Set.range (algebraMap F K)) :
    (galoisAction (K := K) W).ker.index = 2 := by
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed] at hf
  push Not at hf
  obtain ⟨σ₀, hσ₀⟩ := hf
  have hσ₀H : σ₀ ∉ (galoisAction W).ker := fun h ↦
    hσ₀ ((galoisConj_eq_iff W).mp ((mem_ker_galoisAction W).mp h f))
  refine Subgroup.index_eq_two_iff.mpr ⟨σ₀, fun σ ↦ ?_⟩
  by_cases hσ : σ ∈ (galoisAction W).ker
  · refine .inr ⟨hσ, fun h ↦ hσ₀H ?_⟩
    simpa using (galoisAction W).ker.mul_mem ((galoisAction W).ker.inv_mem hσ) h
  · refine .inl ⟨(mem_ker_galoisAction W).mpr fun g ↦ ?_, hσ⟩
    rw [← galoisConj_galoisConj, galoisConj_eq_dual_of_notMem_ker W hσ₀H,
      galoisConj_eq_dual_of_notMem_ker W hσ, dual_dual]

/-- **Over a formally real field, geometric complex multiplication gives an index-two subgroup**:
if `K / F` is Galois, `F` is formally real (for instance a totally real number field) and some
endomorphism of `W⁄K` is not an integer, then the automorphisms fixing every endomorphism form a
subgroup of index two. -/
theorem index_ker_galoisAction_eq_two_of_isFormallyReal [IsGalois F K] [IsFormallyReal F]
    {f : Hom (W⁄K).toAffine (W⁄K).toAffine}
    (hf : f ∉ Set.range ((↑) : ℤ → Hom (W⁄K).toAffine (W⁄K).toAffine)) :
    (galoisAction (K := K) W).ker.index = 2 :=
  index_ker_galoisAction_eq_two W fun h ↦ hf (mem_range_intCast_of_endDifferentialRingHom_mem_range
    (W⁄K) h)

end CharZero

end TauCeti.Isogeny.Hom

end
