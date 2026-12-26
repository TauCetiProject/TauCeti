/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre
public import Mathlib.Algebra.Lie.Basis.Base
import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.Algebra.Lie.Weights.Killing
import TauCeti.Algebra.Lie.Weights.Sl2System
import TauCeti.LinearAlgebra.RootSystem.Basic

/-!
# Serre systems in a split semisimple Lie algebra

Let `L` be a finite-dimensional Lie algebra with nondegenerate Killing form over a field `K` of
characteristic zero, let `H` be a splitting Cartan subalgebra, and let `b` be a base of the root
system of `(L, H)`. Choosing an `sl₂` triple `(αⱼ∨, eⱼ, fⱼ)` for each simple root `αⱼ` produces a
*Serre system* in the sense of `TauCeti.IsSerreSystem`: the three families satisfy exactly the
relators of the Serre presentation of the Cartan matrix of `b`.

Four of the six relations are immediate from the choice of `sl₂` triples together with the fact
that `αᵢ - αⱼ` is never a root for distinct simple roots. The two higher relations

```text
(ad eᵢ) ^ (1 - ⟨αⱼ, αᵢ∨⟩) eⱼ = 0
```

are the content here. They come from the `αᵢ`-root string through `αⱼ`: since `αⱼ - αᵢ` is not a
root, that string has no lower part, so `⟨αⱼ, αᵢ∨⟩` is minus the length of its upper part, and one
step past the top of the string the root space vanishes.

Together with `TauCeti.serreLift` this presents `L` as a quotient of the Serre algebra of its own
Cartan matrix, `TauCeti.exists_surjective_serreLift_of_base`. The corresponding statement for
Mathlib's bundled `LieAlgebra.Basis` avoids the Killing-form, finite-dimensionality, splitting
Cartan and triangularizability hypotheses, but retains characteristic zero and requires the Lie
algebra to be torsion-free and Noetherian over the coefficient domain. It is proved by `sl₂`-strings
instead, in `TauCeti/Algebra/Lie/Presentation/Serre/Basis.lean`.

Note that the Cartan matrix is transposed on the way: `TauCeti.IsSerreSystem` follows Serre's
convention `⁅Hᵢ, Eⱼ⁆ = CMᵢⱼ Eⱼ`, whereas `RootPairing.Base.cartanMatrix i j` is `⟨αᵢ, αⱼ∨⟩`.

## Main results

* `TauCeti.ad_pow_lie_eq_zero_of_rootSpace_sub_eq_bot`: the higher Serre relation for a pair of
  root vectors whose difference of roots is not a root.
* `TauCeti.rootSpace_sub_eq_bot_of_base`: the difference of two distinct simple roots is not a
  root.
* `TauCeti.lie_lie_eq_zero_of_pairing_eq_neg_one`: the Serre relation `⁅x, ⁅x, y⁆⁆ = 0` for root
  vectors `x`, `y` of `-αᵢ`, `-αⱼ`, simple roots with `⟨αⱼ, αᵢ∨⟩ = -1`.
* `TauCeti.isSerreSystem_coroot`: simple-root `sl₂` triples form a Serre system for the transposed
  Cartan matrix of the base.
* `TauCeti.lieSpan_eq_top_of_isSerreSystem`: the raising and lowering families of any Serre system
  for the simple coroots generate `L`.
* `TauCeti.exists_isSerreSystem_of_mem_rootSpace` and `TauCeti.exists_isSerreSystem_of_base`: every
  choice of nonzero simple root vectors is the raising family of such a Serre system, so one
  exists.
* `TauCeti.exists_surjective_serreLift_of_base`: `L` is a quotient of the Serre algebra of its
  Cartan matrix, by a homomorphism sending `Hᵢ` to the simple coroot `αᵢ∨`.

## References

* [J.P. Serre, *Complex Semisimple Lie Algebras*][serre1965], chapter VI
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972], §18.1

## Applications

The Serre presentation is the explicit carrier of the split semisimple Lie algebra whose Chevalley
basis and Kostant `ℤ`-form build the Chevalley--Demazure group scheme. This file shows that the
split semisimple Lie algebras that construction is about really are Serre systems for their Cartan
matrices.
-/

public section

namespace TauCeti

open LieAlgebra LieAlgebra.IsKilling LieModule LieSubalgebra Module RootPairing Set
open scoped Matrix

/-! ## The higher Serre relation from a root string -/

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L}
  [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- **The higher Serre relation.** If `x` and `y` are root vectors for roots `α` and `β` whose
difference `β - α` is not a root, and `n = ⟨β, α∨⟩`, then `ad x` kills `⁅x, y⁆` after `-n` further
steps: one step past the top of the `α`-root string through `β`. -/
theorem ad_pow_lie_eq_zero_of_rootSpace_sub_eq_bot {α β : Weight K H L}
    (hsub : rootSpace H (⇑β - ⇑α) = ⊥) {n : ℤ} (hn : (n : K) = β (coroot α))
    {x y : L} (hx : x ∈ rootSpace H (⇑α)) (hy : y ∈ rootSpace H (⇑β)) :
    ((ad K L x) ^ (-n).toNat) ⁅x, y⁆ = 0 := by
  by_cases hα : α.IsZero
  · have hβ : rootSpace H (⇑β) = ⊥ := by simpa [hα.eq] using hsub
    have hy0 : y = 0 := by simpa [hβ] using hy
    simp [hy0]
  have hbot := LieModule.chainBotCoeff_eq_zero_of_genWeightSpace_sub_eq_bot hsub
  have hcast : ((n : ℤ) : K) = (((chainBotCoeff (⇑α) β : ℤ) - chainTopCoeff (⇑α) β : ℤ) : K) :=
    hn.trans (apply_coroot_eq_cast α β)
  have hn' : n = (chainBotCoeff (⇑α) β : ℤ) - chainTopCoeff (⇑α) β := by exact_mod_cast hcast
  have hexp : (-n).toNat = chainTopCoeff (⇑α) β + 1 - 1 := by omega
  have hmem := toEnd_pow_apply_mem hx hy (chainTopCoeff (⇑α) β + 1)
  rw [genWeightSpace_chainTopCoeff_add_one_nsmul_add (⇑α) β hα] at hmem
  have hzero : ((toEnd K L L x) ^ (chainTopCoeff (⇑α) β + 1)) y = 0 := by
    simpa using hmem
  have hadt : ((ad K L) x : Module.End K L) = toEnd K L L x := by
    ext z
    simp
  rw [hexp, Nat.add_sub_cancel, hadt]
  rw [pow_succ] at hzero
  simpa [mul_apply_eq_comp] using hzero

/-! ## Simple roots -/

/-- The difference of two distinct simple roots is not a root. -/
theorem rootSpace_sub_eq_bot_of_base (b : (rootSystem H).Base) {i j : ↥b.support} (hij : i ≠ j) :
    rootSpace H (⇑((i : H.root) : Weight K H L) - ⇑((j : H.root) : Weight K H L)) = ⊥ := by
  by_contra hbot
  have hχ0 : ⇑((i : H.root) : Weight K H L) - ⇑((j : H.root) : Weight K H L) ≠ 0 := by
    rw [sub_ne_zero]
    intro hc
    exact hij (Subtype.ext (Subtype.ext (LieModule.Weight.ext (congrFun hc))))
  have hsub := b.sub_notMem_range_root i.property j.property
  simp only [rootSystem_root_apply, mem_range, Subtype.exists, not_exists] at hsub
  refine hsub ⟨_, hbot⟩ ?_ (LinearMap.ext fun x ↦ by simp)
  simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun hc ↦ hχ0 hc

/-- Root vectors for distinct simple roots `αᵢ` and `-αⱼ` commute, since `αᵢ - αⱼ` is not a root. -/
theorem lie_eq_zero_of_mem_rootSpace_of_base (b : (rootSystem H).Base) {i j : ↥b.support}
    (hij : i ≠ j) {x y : L} (hx : x ∈ rootSpace H (⇑((i : H.root) : Weight K H L)))
    (hy : y ∈ rootSpace H (-⇑((j : H.root) : Weight K H L))) :
    ⁅x, y⁆ = 0 := by
  have hmem : ⁅x, y⁆ ∈ rootSpace H
      (⇑((i : H.root) : Weight K H L) - ⇑((j : H.root) : Weight K H L)) := by
    rw [sub_eq_add_neg]
    exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K L H L _ _ hx hy
  simpa [rootSpace_sub_eq_bot_of_base b hij] using hmem

/-- **The Serre relation for lowering vectors of adjacent simple roots.** If `αᵢ` and `αⱼ` are
simple roots with `⟨αⱼ, αᵢ∨⟩ = -1`, then `⁅x, ⁅x, y⁆⁆ = 0` for `x` in the root space of `-αᵢ` and
`y` in that of `-αⱼ`. -/
theorem lie_lie_eq_zero_of_pairing_eq_neg_one {b : (rootSystem H).Base} {i j : H.root}
    (hi : i ∈ b.support) (hj : j ∈ b.support) (hji : (rootSystem H).pairing j i = -1) {x y : L}
    (hx : x ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K))
    (hy : y ∈ rootSpace H ((-(j : Weight K H L) : Weight K H L) : H → K)) :
    ⁅x, ⁅x, y⁆⁆ = 0 := by
  have hsub : rootSpace H (⇑(-(j : Weight K H L)) - ⇑(-(i : Weight K H L))) = ⊥ := by
    rw [Weight.coe_neg, Weight.coe_neg, neg_sub_neg]
    exact rootSpace_sub_eq_bot_of_base b (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
      fun h ↦ RootPairing.ne_of_pairing_eq_neg_one hji (congrArg Subtype.val h).symm
  have h := ad_pow_lie_eq_zero_of_rootSpace_sub_eq_bot hsub (n := -1) ?_ hx hy
  · simpa using h
  · rw [rootSystem_pairing_apply] at hji
    simp [hji]

/-- The corresponding entry of the Cartan matrix of the base is the pairing of two simple roots. -/
theorem cartanMatrix_eq_apply_coroot (b : (rootSystem H).Base) (i j : ↥b.support) :
    ((b.cartanMatrix j i : ℤ) : K) =
      ((j : H.root) : Weight K H L) (coroot ((i : H.root) : Weight K H L)) := by
  have h := (rootSystem H).algebraMap_pairingIn ℤ (j : H.root) (i : H.root)
  rw [rootSystem_pairing_apply, algebraMap_int_eq] at h
  simpa [Base.cartanMatrix, Base.cartanMatrixIn_def] using h

/-! ## Serre systems from simple-root `sl₂` triples -/

/-- **`sl₂` triples for the simple roots of a base form a Serre system.** The relevant Cartan
matrix is the transpose of `RootPairing.Base.cartanMatrix`, because `TauCeti.IsSerreSystem`
follows Serre's convention `⁅Hᵢ, Eⱼ⁆ = CMᵢⱼ Eⱼ`. -/
theorem isSerreSystem_coroot (b : (rootSystem H).Base) {e f : ↥b.support → L}
    (hsl2 : ∀ i : ↥b.support, IsSl2Triple (((rootSystem H).coroot i : H) : L) (e i) (f i))
    (he : ∀ i : ↥b.support, e i ∈ rootSpace H (⇑((i : H.root) : Weight K H L)))
    (hf : ∀ i : ↥b.support, f i ∈ rootSpace H (-⇑((i : H.root) : Weight K H L))) :
    IsSerreSystem K b.cartanMatrixᵀ (fun i ↦ (((rootSystem H).coroot i : H) : L)) e f where
  lie_H_H i j := LieSubalgebra.lie_eq_zero_of_mem (Subtype.prop _) (Subtype.prop _)
  lie_E_F_self i := (hsl2 i).lie_e_f
  lie_E_F_of_ne i j hij := lie_eq_zero_of_mem_rootSpace_of_base b hij (he i) (hf j)
  lie_H_E i j := by
    rw [Matrix.transpose_apply, ← LieSubalgebra.coe_bracket_of_module,
      lie_eq_smul_of_mem_rootSpace (he j), ← Int.cast_smul_eq_zsmul K,
      cartanMatrix_eq_apply_coroot b i j, rootSystem_coroot_apply]
  lie_H_F i j := by
    rw [Matrix.transpose_apply, ← LieSubalgebra.coe_bracket_of_module,
      lie_eq_smul_of_mem_rootSpace (hf j), ← Int.cast_smul_eq_zsmul K,
      cartanMatrix_eq_apply_coroot b i j, rootSystem_coroot_apply, Pi.neg_apply, neg_smul]
  ad_pow_lie_E_E i j := by
    rcases eq_or_ne i j with rfl | hij
    · simp
    have hn : ((b.cartanMatrixᵀ i j : ℤ) : K) =
        ((j : H.root) : Weight K H L) (coroot ((i : H.root) : Weight K H L)) := by
      rw [Matrix.transpose_apply]
      exact cartanMatrix_eq_apply_coroot b i j
    exact ad_pow_lie_eq_zero_of_rootSpace_sub_eq_bot
      (rootSpace_sub_eq_bot_of_base b hij.symm) hn (he i) (he j)
  ad_pow_lie_F_F i j := by
    rcases eq_or_ne i j with rfl | hij
    · simp
    have hx : f i ∈ rootSpace H (⇑(-((i : H.root) : Weight K H L))) := by
      rw [Weight.coe_neg]; exact hf i
    have hy : f j ∈ rootSpace H (⇑(-((j : H.root) : Weight K H L))) := by
      rw [Weight.coe_neg]; exact hf j
    have hsub : rootSpace H
        (⇑(-((j : H.root) : Weight K H L)) - ⇑(-((i : H.root) : Weight K H L))) = ⊥ := by
      rw [Weight.coe_neg, Weight.coe_neg, neg_sub_neg]
      exact rootSpace_sub_eq_bot_of_base b hij
    have hn : ((b.cartanMatrixᵀ i j : ℤ) : K) =
        (-((j : H.root) : Weight K H L)) (coroot (-((i : H.root) : Weight K H L))) := by
      rw [coroot_neg, Weight.coe_neg, Pi.neg_apply, map_neg, neg_neg, Matrix.transpose_apply]
      exact cartanMatrix_eq_apply_coroot b i j
    exact ad_pow_lie_eq_zero_of_rootSpace_sub_eq_bot hsub hn hx hy

/-- **The raising and lowering families of a Serre system for the simple coroots generate the
split semisimple Lie algebra.** -/
theorem lieSpan_eq_top_of_isSerreSystem {b : (rootSystem H).Base} {e f : ↥b.support → L}
    (hS : IsSerreSystem K b.cartanMatrixᵀ (fun i ↦ (((rootSystem H).coroot i : H) : L)) e f) :
    lieSpan K L (range e ∪ range f) = ⊤ := by
  have hpair (i k : b.support) : ((b.cartanMatrixᵀ k i : ℤ) : K) =
      ((i : H.root) : Weight K H L) ((rootSystem H).coroot k) := by
    rw [Matrix.transpose_apply, rootSystem_coroot_apply]
    exact cartanMatrix_eq_apply_coroot b k i
  refine lieSpan_range_union_eq_top_of_mem_rootSpace b e f (fun i ↦ hS.isSl2Triple
    (by rw [Matrix.transpose_apply, b.cartanMatrix_apply_same])
    (ZeroMemClass.coe_eq_zero.not.mpr ((rootSystem H).ne_zero' i))) (fun i ↦ ?_) fun i ↦ ?_
  · refine (b.mem_rootSpace_iff_forall_lie_coroot ((i : H.root) : Weight K H L).toLinear).2
      fun k ↦ ?_
    rw [hS.lie_H_E_smul, hpair, Weight.toLinear_apply]
  · refine (b.mem_rootSpace_iff_forall_lie_coroot (-((i : H.root) : Weight K H L).toLinear)).2
      fun k ↦ ?_
    rw [hS.lie_H_F_smul, hpair, LinearMap.neg_apply, Weight.toLinear_apply]

/-- **Every choice of nonzero simple root vectors is the raising family of a Serre system.** -/
theorem exists_isSerreSystem_of_mem_rootSpace (b : (rootSystem H).Base) {e : ↥b.support → L}
    (he : ∀ i : ↥b.support, e i ∈ rootSpace H (⇑((i : H.root) : Weight K H L)))
    (he0 : ∀ i, e i ≠ 0) :
    ∃ f : ↥b.support → L,
      IsSerreSystem K b.cartanMatrixᵀ (fun i ↦ (((rootSystem H).coroot i : H) : L)) e f := by
  have nonZero (i : ↥b.support) : ((i : H.root) : Weight K H L).IsNonZero :=
    H.isNonZero_coe_root _
  choose f hf hef using fun i ↦ exists_mem_rootSpace_neg_lie_eq_coroot (nonZero i) (he i) (he0 i)
  refine ⟨f, isSerreSystem_coroot b (fun i ↦ ?_) he hf⟩
  refine ⟨by simp, hef i, ?_, ?_⟩
  · rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (he i),
      rootSystem_coroot_apply, root_apply_coroot (nonZero i), two_smul, two_smul]
  · rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (hf i),
      rootSystem_coroot_apply, Pi.neg_apply, root_apply_coroot (nonZero i), neg_smul, two_smul,
      two_smul]

/-- **A split semisimple Lie algebra carries a Serre system for its Cartan matrix.** -/
theorem exists_isSerreSystem_of_base (b : (rootSystem H).Base) :
    ∃ e f : ↥b.support → L,
      IsSerreSystem K b.cartanMatrixᵀ (fun i ↦ (((rootSystem H).coroot i : H) : L)) e f := by
  choose e he he0 using fun i : ↥b.support ↦ ((i : H.root) : Weight K H L).exists_ne_zero
  exact ⟨e, exists_isSerreSystem_of_mem_rootSpace b he he0⟩

open scoped Classical in
/-- **A split semisimple Lie algebra is a quotient of the Serre algebra of its Cartan matrix**,
by a homomorphism sending the generator `Hᵢ` to the simple coroot `αᵢ∨`. -/
theorem exists_surjective_serreLift_of_base (b : (rootSystem H).Base) :
    ∃ φ : Matrix.ToLieAlgebra K b.cartanMatrixᵀ →ₗ⁅K⁆ L, Function.Surjective φ ∧
      ∀ i, φ (serreH K b.cartanMatrixᵀ i) = (((rootSystem H).coroot i : H) : L) := by
  obtain ⟨e, f, hS⟩ := exists_isSerreSystem_of_base b
  exact ⟨serreLift hS, serreLift_surjective hS (lieSpan_eq_top_of_isSerreSystem hS),
    fun i ↦ serreLift_serreH hS i⟩

end TauCeti
