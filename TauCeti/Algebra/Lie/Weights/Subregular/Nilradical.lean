/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.Weights.RegularNilradical
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.LinearAlgebra.End.Exp
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram

/-!
# Conjugacy of the nilradicals of minimal parabolic subalgebras

Let `L` be a finite-dimensional Lie algebra with nondegenerate Killing form over an algebraically
closed field `K` of characteristic zero, let `H` be a Cartan subalgebra and let `b` be a base of its
root system. For a simple root `αᵢ` let `nᵢ` be the span of the root spaces of the positive roots
other than `αᵢ`, the nilradical of the minimal parabolic subalgebra `pᵢ = H ⊕ L_{-αᵢ} ⊕ n⁺`. By
Kostant's criterion (`TauCeti.isCentralizerRegular_iff_forall_genWeightSpaceProjection_ne_zero`) the
elements of `n⁺` that are not regular are those of the union of the `nᵢ`. This file proves that,
when the root system is irreducible, the `nᵢ` have the same conjugates: every element of `nᵢ` is
carried into `nⱼ` by an inner automorphism
(`TauCeti.exists_mem_intLieAlgebra_smul_mem_rootSpaceSpan_posRoots_sdiff_singleton`).

Since the Dynkin diagram is connected, it is enough to treat adjacent nodes `i` and `j`. Let
`(h, e, f)` be an `sl₂` triple with `e ∈ L_{αᵢ}` and `f ∈ L_{-αᵢ}`, and write `xⱼ` for the component
of `x` at `αⱼ`. The automorphisms `exp (s ad e)` and `exp (t ad f)` preserve `nᵢ`. Since `αⱼ - αᵢ`
is not a root, `f` kills `xⱼ`, so `[f, [e, x]]ⱼ = -⟨αⱼ, αᵢ^∨⟩ xⱼ`. Let `xⱼ ≠ 0`.

* The polynomial `s ↦ [f, exp (s ad e) x]ⱼ` has linear coefficient `-⟨αⱼ, αᵢ^∨⟩ xⱼ ≠ 0`, so after
  conjugating by some `exp (s ad e)` we may assume that `[f, x]ⱼ ≠ 0`.
* The polynomial `t ↦ (exp (t ad f) x)ⱼ` then has nonzero linear coefficient `[f, x]ⱼ`, so it has a
  root `t`, and `exp (t ad f) x` lies in `nᵢ ∩ nⱼ`.

## Main results

* `TauCeti.exists_mem_intLieAlgebra_smul_mem_rootSpaceSpan_posRoots_sdiff_singleton`: for an
  irreducible root system, every element of `nᵢ` is conjugate under `Int(L)` to an element of `nⱼ`.

## References

* R. Steinberg, *Conjugacy Classes in Algebraic Groups*, Lecture Notes in Mathematics **366**,
  Springer, 1974, §3.10.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §4.2.
-/

public section

open LieAlgebra LieModule LieAlgebra.IsKilling Module LinearMap.GeneralLinearGroup Polynomial

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

namespace TauCeti

/-- For a nilpotent endomorphism `N` and a linear form `ψ`, the function `t ↦ ψ (exp (t N) w)` is a
polynomial in `t` with linear coefficient `ψ (N w)`. -/
private theorem exists_polynomial_eval_eq_exp_smul {V : Type*} [AddCommGroup V] [Module K V]
    [Module ℚ V] {N : End K V} (hN : IsNilpotent N) (ψ : V →ₗ[K] K) (w : V) :
    ∃ P : K[X], P.coeff 1 = ψ (N w) ∧ ∀ t : K, P.eval t = ψ (IsNilpotent.exp (t • N) w) := by
  obtain ⟨k, hk⟩ := hN
  have hk' (t : K) : (t • N) ^ (k + 2) = 0 := by rw [smul_pow, pow_add N, hk, zero_mul, smul_zero]
  refine ⟨∑ i ∈ Finset.range (k + 2), C ((i.factorial : K)⁻¹ * ψ ((N ^ i) w)) * X ^ i, ?_,
    fun t ↦ ?_⟩
  · simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp
  · rw [IsNilpotent.exp_eq_sum (hk' t), LinearMap.sum_apply, map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.smul_apply, map_rat_smul, smul_pow, LinearMap.smul_apply, map_smul,
      Rat.smul_def]
    simp
    ring

omit [CharZero K] in
/-- For `y` with `ad y` nilpotent, `exp (s ad y)` is an inner automorphism. -/
private theorem exists_mem_intLieAlgebra_forall_smul_eq_exp [LieAlgebra ℚ L] {y : L}
    (hy : IsNilpotent (ad K L y)) (s : K) :
    ∃ g ∈ intLieAlgebra K L, ∀ z : L, g • z = IsNilpotent.exp (s • ad K L y) z := by
  have hs : IsNilpotent (ad K L (s • y)) := by simpa using hy.smul s
  exact ⟨_, ofLinearEquiv_expAd_mem_intLieAlgebra _ hs, fun z ↦ by
    rw [Units.smul_def, coe_ofLinearEquiv_expAd _ hs, map_smul, Module.End.smul_def]⟩

variable [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The exponentials of the root vectors for `±αᵢ` preserve the span of the root spaces of the
positive roots other than the simple root `αᵢ`. -/
private theorem exp_smul_mem_rootSpaceSpan {i : H.root} (hi : i ∈ b.support) {y : L}
    (hy : y ∈ rootSpace H ((i : Weight K H L) : H → K) ∨
      y ∈ rootSpace H (-((i : Weight K H L) : H → K)))
    [Module ℚ L] (s : K) {x : L} (hx : x ∈ rootSpaceSpan H (posRoots (rootSystem H) b \ {i})) :
    IsNilpotent.exp (s • ad K L y) x ∈ rootSpaceSpan H (posRoots (rootSystem H) b \ {i}) := by
  have hT (k : H.root) (hk : k ∈ insert (-i) (posRoots (rootSystem H) b)) :
      rootSpace H (k : H → K) ≤ genWeightSpaceSpan H L
        (insert 0 ((fun k : H.root ↦ (k : H → K)) '' insert (-i) (posRoots (rootSystem H) b))) := by
    have hk' : (k : H → K) ∈
        insert 0 ((fun k : H.root ↦ (k : H → K)) '' insert (-i) (posRoots (rootSystem H) b)) :=
      .inr ⟨k, hk, rfl⟩
    exact genWeightSpace_le_genWeightSpaceSpan hk'
  refine Module.End.exp_apply_mem_of_forall_mem _
    (rootSpaceSpan H (posRoots (rootSystem H) b \ {i})).toSubmodule (fun z hz ↦ ?_) hx
  exact Submodule.smul_mem _ _ (lie_mem_rootSpaceSpan
    (fun _ hχ _ hδ ↦ rootSpace_add_le_rootSpaceSpan_posRoots_sdiff b hi hχ hδ)
    (hy.elim (fun h ↦ hT i (.inr (support_subset_posRoots (rootSystem H) b hi)) h)
      fun h ↦ hT (-i) (.inl rfl) h) hz)

/-- For distinct simple roots `αᵢ` and `αⱼ` and an `sl₂` triple `(h, e, f)` at `αᵢ`, the component
of `⁅f, ⁅e, x⁆⁆` at `αⱼ` is `-⟨αⱼ, αᵢ^∨⟩` times that of `x`, because `αⱼ - αᵢ` is not a root. -/
private theorem genWeightSpaceProjection_lie_lie {i j : H.root} (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : i ≠ j) {h e f : L} (t : IsSl2Triple h e f)
    (he : e ∈ rootSpace H ((i : Weight K H L) : H → K))
    (hf : f ∈ rootSpace H (-((i : Weight K H L) : H → K))) (x : L) :
    genWeightSpaceProjection K H L (j : Weight K H L) ⁅f, ⁅e, x⁆⁆ =
      -((rootSystem H).pairing j i) • genWeightSpaceProjection K H L (j : Weight K H L) x := by
  classical
  have hfe (χ : Weight K H L) {v : L} (hv : v ∈ rootSpace H (χ : H → K)) :
      ⁅f, ⁅e, v⁆⁆ ∈ rootSpace H (χ : H → K) := by
    simpa using lie_mem_genWeightSpace_of_mem_genWeightSpace hf
      (lie_mem_genWeightSpace_of_mem_genWeightSpace he hv)
  conv_lhs => rw [← sum_genWeightSpaceProjection_apply (K := K) (L := H) x]
  simp only [lie_sum, map_sum]
  rw [Finset.sum_eq_single (j : Weight K H L) (fun χ _ hχ ↦
    genWeightSpaceProjection_apply_of_mem_of_ne hχ
      (hfe χ (genWeightSpaceProjection_apply_mem χ x))) (by simp),
    genWeightSpaceProjection_apply_of_mem (hfe _ (genWeightSpaceProjection_apply_mem _ x))]
  set v := genWeightSpaceProjection K H L (j : Weight K H L) x
  have hv : v ∈ rootSpace H ((j : Weight K H L) : H → K) := genWeightSpaceProjection_apply_mem _ x
  have hfv : ⁅f, v⁆ = 0 := by
    have hroot : (rootSystem H).root (-i) = -(rootSystem H).root i := by
      rw [← rootSystem_reflectionPerm_self_eq_neg]
      exact RootPairing.root_reflectionPerm_self (rootSystem H) i
    have hle := rootSpace_add_le_rootSpaceSpan_of_forall (S := ∅) (γ := -i) (δ := j)
      (by
        rw [hroot, neg_add_eq_sub, sub_ne_zero]
        exact fun h ↦ hij ((rootSystem H).root.injective h).symm)
      fun k hk ↦ (b.sub_notMem_range_root hj hi ⟨k, by rw [hk, hroot, neg_add_eq_sub]⟩).elim
    have := hle (lie_mem_genWeightSpace_of_mem_genWeightSpace hf hv)
    simpa [rootSpaceSpan_eq_iSup] using this
  have hhv : ⁅h, v⁆ = (rootSystem H).pairing j i • v := by
    rw [t.h_eq_coroot (H.isNonZero_coe_root i) he hf]
    exact lie_eq_smul_of_mem_rootSpace hv _
  rw [leibniz_lie, hfv, lie_zero, add_zero, ← lie_skew f e, t.lie_e_f, neg_lie, hhv, neg_smul]

/-- If `x` has nonzero component at a root `β`, there is a linear form on `L` that is nonzero at
this component and that vanishes at the component of `y` at `β` only when that component is zero:
root spaces are lines. -/
private theorem exists_dual_genWeightSpaceProjection_ne_zero (β : H.root) {x : L}
    (hx : genWeightSpaceProjection K H L (β : Weight K H L) x ≠ 0) :
    ∃ φ : Dual K L, φ (genWeightSpaceProjection K H L (β : Weight K H L) x) ≠ 0 ∧
      ∀ y, φ (genWeightSpaceProjection K H L (β : Weight K H L) y) = 0 →
        genWeightSpaceProjection K H L (β : Weight K H L) y = 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hx
  refine ⟨φ, hφ, fun y hy ↦ ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨_, genWeightSpaceProjection_apply_mem (β : Weight K H L) x⟩ :
      rootSpace H ((β : Weight K H L) : H → K)) (by simpa using hx)).mp
    (finrank_rootSpace_eq_one _ (H.isNonZero_coe_root β))
    ⟨_, genWeightSpaceProjection_apply_mem (β : Weight K H L) y⟩
  replace hc := congrArg Subtype.val hc
  dsimp only [LieSubmodule.coe_smul] at hc
  rw [← hc, map_smul, smul_eq_mul] at hy
  rw [← hc, (mul_eq_zero.mp hy).resolve_right hφ, zero_smul]

variable [IsAlgClosed K] [LieAlgebra ℚ L]

/-- For simple roots `αᵢ` and `αⱼ` joined by an edge of the Dynkin diagram, every element of the
span of the root spaces of the positive roots other than `αᵢ` is conjugate to an element of that for
`αⱼ`. -/
private theorem exists_mem_intLieAlgebra_smul_mem_of_pairing_ne_zero {i j : H.root}
    (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : i ≠ j)
    (hp : (rootSystem H).pairing j i ≠ 0) {x : L}
    (hx : x ∈ rootSpaceSpan H (posRoots (rootSystem H) b \ {i})) :
    ∃ g ∈ intLieAlgebra K L, g • x ∈ rootSpaceSpan H (posRoots (rootSystem H) b \ {j}) := by
  obtain ⟨h, e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root i)
  have hen : IsNilpotent (ad K L e) := isNilpotent_ad_of_mem_rootSpace H (H.isNonZero_coe_root i) he
  have hfn : IsNilpotent (ad K L f) := isNilpotent_ad_of_mem_rootSpace H
    (neg_ne_zero.mpr (H.isNonZero_coe_root i)) hf
  by_cases hxj : genWeightSpaceProjection K H L (j : Weight K H L) x = 0
  · exact ⟨1, one_mem _, by
      rw [one_smul]
      exact (mem_rootSpaceSpan_posRoots_sdiff_singleton_iff b).mpr
        ⟨((mem_rootSpaceSpan_posRoots_sdiff_singleton_iff b).mp hx).1, hxj⟩⟩
  -- A linear form `ψ` with the same kernel as the projection to the root space of `αⱼ`.
  obtain ⟨φ, hφ, hφ'⟩ := exists_dual_genWeightSpaceProjection_ne_zero j hxj
  let ψ : L →ₗ[K] K := φ ∘ₗ genWeightSpaceProjection K H L (j : Weight K H L)
  -- Applying `exp (s ad e)`, we may assume `ψ ⁅f, x⁆ ≠ 0`.
  obtain ⟨P, hP1, hP⟩ := exists_polynomial_eval_eq_exp_smul hen (ψ ∘ₗ ad K L f) x
  have hP0 : P ≠ 0 := by
    rintro rfl
    refine mul_ne_zero (neg_ne_zero.mpr hp) hφ ?_
    rw [← smul_eq_mul, ← map_smul, ← genWeightSpaceProjection_lie_lie b hi hj hij t he hf]
    exact hP1.symm.trans (coeff_zero 1)
  obtain ⟨s, hs⟩ : ∃ s, P.eval s ≠ 0 := by
    by_contra! h
    exact hP0 (Polynomial.funext (by simpa using h))
  obtain ⟨g₁, hg₁, hg₁x⟩ := exists_mem_intLieAlgebra_forall_smul_eq_exp hen s
  have hx₁ := exp_smul_mem_rootSpaceSpan b hi (.inl he) s hx
  rw [hP, ← hg₁x] at hs
  rw [← hg₁x] at hx₁
  -- Now `ψ (exp (t ad f) x)` is a nonconstant polynomial in `t`.
  obtain ⟨Q, hQ1, hQ⟩ := exists_polynomial_eval_eq_exp_smul hfn ψ (g₁ • x)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q fun h ↦ hs <| by
    rw [LinearMap.comp_apply, ← hQ1]
    exact coeff_eq_zero_of_degree_lt (h ▸ by norm_num)
  obtain ⟨g₂, hg₂, hg₂x⟩ := exists_mem_intLieAlgebra_forall_smul_eq_exp hfn r
  have hx₂ := exp_smul_mem_rootSpaceSpan b hi (.inr hf) r hx₁
  rw [IsRoot.def, hQ, ← hg₂x] at hr
  rw [← hg₂x] at hx₂
  refine ⟨g₂ * g₁, mul_mem hg₂ hg₁, ?_⟩
  rw [mul_smul]
  exact (mem_rootSpaceSpan_posRoots_sdiff_singleton_iff b).mpr
    ⟨((mem_rootSpaceSpan_posRoots_sdiff_singleton_iff b).mp hx₂).1, hφ' _ hr⟩

/-- **The nilradicals of the minimal parabolic subalgebras have the same conjugates.** Let the root
system be irreducible, and let `αᵢ` and `αⱼ` be simple roots. Every element of the span of the root
spaces of the positive roots other than `αᵢ` is carried by an inner automorphism into the span of
the root spaces of the positive roots other than `αⱼ`. -/
theorem exists_mem_intLieAlgebra_smul_mem_rootSpaceSpan_posRoots_sdiff_singleton
    [(rootSystem H).IsIrreducible] {i j : H.root} (hi : i ∈ b.support) (hj : j ∈ b.support) {x : L}
    (hx : x ∈ rootSpaceSpan H (posRoots (rootSystem H) b \ {i})) :
    ∃ g ∈ intLieAlgebra K L, g • x ∈ rootSpaceSpan H (posRoots (rootSystem H) b \ {j}) := by
  obtain ⟨p⟩ := preconnected_diagramGraph_cartanMatrix b ⟨i, hi⟩ ⟨j, hj⟩
  suffices ∀ {i j : b.support} (_ : (diagramGraph b.cartanMatrix).Walk i j) {x : L},
      x ∈ rootSpaceSpan H (posRoots (rootSystem H) b \ {(i : H.root)}) →
        ∃ g ∈ intLieAlgebra K L,
          g • x ∈ rootSpaceSpan H (posRoots (rootSystem H) b \ {(j : H.root)}) from this p hx
  intro i j p
  induction p with
  | nil => exact fun hx ↦ ⟨1, one_mem _, by rwa [one_smul]⟩
  | cons h _ ih =>
    intro x hx
    obtain ⟨hne, -, h⟩ := diagramGraph_adj.mp h
    obtain ⟨g, hg, hgx⟩ := exists_mem_intLieAlgebra_smul_mem_of_pairing_ne_zero b
      (Subtype.property _) (Subtype.property _) (Subtype.coe_ne_coe.mpr hne)
      (b.cartanMatrix_apply_eq_zero_iff_pairing.not.mp h) hx
    obtain ⟨g', hg', hgx'⟩ := ih hgx
    exact ⟨g' * g, mul_mem hg' hg, by rwa [mul_smul]⟩

end TauCeti
