/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Integrable
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.Basic
import TauCeti.Algebra.Lie.ToEndPow

/-!
# Weyl symmetry of the weights of integrable Kac–Moody modules

Let `M` be a module over the Kac–Moody algebra of a Cartan realization on which the simple
generators `eᵢ` and `fᵢ` act locally nilpotently, for instance an integrable module. This file
proves that the weight multiplicities of `M` are invariant under the Weyl group: for every Weyl
group element `w` and every weight `μ`, the weight spaces `M_{wμ}` and `M_μ` are isomorphic. In
particular the set of weights of `M` is Weyl stable and `dim M_{wμ} = dim M_μ`. No
finite-dimensionality is assumed, either of `M` or of its weight spaces, so this applies to the
infinite-dimensional integrable highest-weight modules of affine and indefinite type.

The isomorphism for a simple reflection `sᵢ` is explicit. If `μ(hᵢ) = n` is a natural number,
then `fᵢⁿ` maps `M_μ` bijectively onto `M_{sᵢ μ} = M_{μ - n αᵢ}`. The rank-one input is
`TauCeti.IsSl2TripleOrZero.bijOn_toEnd_f_pow_eigenspace_of_locallyNilpotent`: on a module where
the generators of an `sl₂` triple act locally nilpotently, `fⁿ` maps the `n`-eigenspace of `hᵢ`
bijectively onto the `(-n)`-eigenspace. A preimage `v` of a vector of `M_{sᵢ μ}` lies in `M_μ`:
for each Cartan element `x`, the vector `⁅x, v⁆ - μ(x) v` is again in the `n`-eigenspace of `hᵢ`
and is killed by `fᵢⁿ`, hence vanishes. The weights of such a module take integral values on the
simple coroots, so every weight is covered by this case or by its mirror image.

This is the module-level counterpart of the Weyl invariance of root multiplicities
`TauCeti.KacMoody.finrank_rootSpace_smul`, which uses Kac's adjoint exponentials instead.

## Main results

* `TauCeti.KacMoody.exists_int_apply_coroot_of_weightSpace_ne_bot`: weights take integral values
  on the simple coroots.
* `TauCeti.KacMoody.bijOn_pow_negativeGenerator_weightSpace`: `fᵢⁿ` maps `M_μ` bijectively onto
  `M_{sᵢ μ}` when `μ(hᵢ) = n`.
* `TauCeti.KacMoody.nonempty_linearEquiv_weightSpace_smul`: `M_{wμ} ≃ M_μ` for every Weyl group
  element `w`, with the corollaries `TauCeti.KacMoody.finrank_weightSpace_smul` and
  `TauCeti.KacMoody.weightSpace_smul_eq_bot_iff`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Proposition 3.7 and §10.1.
-/

public section

open LieAlgebra LieModule

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
  [LieModule K (PresentedLieAlgebra R) M]

variable [CharZero K] {i : I}

/-- **Weights of a locally nilpotent module are integral on the coroots.** If `eᵢ` and `fᵢ` act
locally nilpotently on `M`, as on an integrable module, then every weight `μ` of `M` takes an
integral value on the simple coroot `hᵢ`. -/
theorem exists_int_apply_coroot_of_weightSpace_ne_bot (hdiag : A i i = 2)
    (he : ∀ m : M, ∃ a : ℕ, (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ a) m = 0)
    (hf : ∀ m : M, ∃ b : ℕ, (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ b) m = 0)
    {μ : Module.Dual K H} (hμ : weightSpace R M μ ≠ ⊥) : ∃ z : ℤ, μ (R.coroot i) = z := by
  classical
  set E := toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hμ
  -- `a + 1` is the least power of `eᵢ` killing `v`, so `w = eᵢ ^ a v` is the top of the string.
  have hex : ∃ a : ℕ, (E ^ a) v = 0 := he v
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h0 ↦ hv0 (by
    simpa [h0] using Nat.find_spec hex)
  obtain ⟨a, ha⟩ : ∃ a, Nat.find hex = a + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hw0 : (E ^ a) v ≠ 0 := Nat.find_min hex (by omega)
  have hwe : ⁅positiveGenerator R i, (E ^ a) v⁆ = 0 := by
    have := Nat.find_spec hex
    rwa [ha, pow_succ', mul_apply_eq_comp, toEnd_apply_apply] at this
  have hwμ := mem_weightSpace_iff.1 (pow_positiveGenerator_mem_weightSpace hv i a) (R.coroot i)
  obtain ⟨n, hn⟩ := exists_nat_of_pow_negativeGenerator_eq_zero hdiag hw0 hwμ hwe
    (hf ((E ^ a) v)).choose_spec
  refine ⟨n - 2 * a, ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, CartanRealization.root_coroot,
    Matrix.map_apply, hdiag, Int.cast_ofNat, nsmul_eq_mul] at hn
  push_cast
  linear_combination hn

omit [CharZero K] in
/-- A vector `v` in the `n`-eigenspace of `hᵢ` whose image `fᵢⁿ v` has weight `μ - n αᵢ` has
weight `μ`, provided `fᵢⁿ` is injective on that eigenspace. For each Cartan element `x`, the
vector `⁅x, v⁆ - μ(x) v` lies in the same eigenspace, as the Cartan elements commute, and is
killed by `fᵢⁿ`, as `⁅x, fᵢ⁆ = -αᵢ(x) fᵢ`. -/
private theorem mem_weightSpace_of_pow_negativeGenerator_mem {μ : Module.Dual K H} {n : ℕ}
    (hinj : Set.InjOn (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n)
      ((toEnd K (PresentedLieAlgebra R) M (cartanElement R (R.coroot i))).eigenspace (n : K)))
    {v : M}
    (hv : v ∈ (toEnd K (PresentedLieAlgebra R) M (cartanElement R (R.coroot i))).eigenspace
      (n : K))
    (hu : (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n) v ∈
      weightSpace R M (μ - (n : K) • R.root i)) :
    v ∈ weightSpace R M μ := by
  set F := toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i)
  refine mem_weightSpace_iff.2 fun x ↦ ?_
  have hvn := Module.End.mem_eigenspace_iff.1 hv
  set y := ⁅cartanElement R x, v⁆ - μ x • v
  -- `y` lies in the `n`-eigenspace of `hᵢ`, since the Cartan elements commute.
  have hy : y ∈ (toEnd K (PresentedLieAlgebra R) M (cartanElement R (R.coroot i))).eigenspace
      (n : K) := by
    rw [Module.End.mem_eigenspace_iff]
    simp only [y, map_sub, map_smul, toEnd_apply_apply] at hvn ⊢
    rw [leibniz_lie, lie_cartanElement_cartanElement, zero_lie, zero_add, hvn, lie_smul, smul_sub,
      smul_comm]
  -- `fᵢⁿ y = 0`, by moving the Cartan element past `fᵢⁿ`.
  have hFy : (F ^ n) y = 0 := by
    have hcomm := lie_pow_toEnd_of_lie_eq (R := K) (M := M)
      (lie_cartanElement_negativeGenerator R x i) (by simp) v n
    have hterm : (n : K) • ⁅-(R.root i x • negativeGenerator R i), (F ^ (n - 1)) v⁆ =
        -((n : K) * R.root i x) • (F ^ n) v := by
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, neg_lie, smul_lie, pow_succ' F, mul_apply_eq_comp]
        simp only [F, toEnd_apply_apply]
        module
    rw [hterm, mem_weightSpace_iff.1 hu x] at hcomm
    simp only [y, map_sub, map_smul]
    rw [eq_sub_of_add_eq hcomm.symm]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    module
  exact sub_eq_zero.1 (hinj hy (Submodule.zero_mem _) (by rw [hFy, map_zero]))

variable (hdiag : ∀ i, A i i = 2)
include hdiag

/-- **The lowering generator identifies a weight space with its reflection.** If `eᵢ` and `fᵢ`
act locally nilpotently on `M` and `μ(hᵢ) = n` is a natural number, then `fᵢⁿ` maps the weight
space `M_μ` bijectively onto `M_{sᵢ μ} = M_{μ - n αᵢ}`. -/
theorem bijOn_pow_negativeGenerator_weightSpace
    (he : ∀ m : M, ∃ a : ℕ, (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ a) m = 0)
    (hf : ∀ m : M, ∃ b : ℕ, (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ b) m = 0)
    {μ : Module.Dual K H} {n : ℕ} (hn : μ (R.coroot i) = n) :
    Set.BijOn (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n)
      (weightSpace R M μ)
      (weightSpace R M (R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i μ)) := by
  -- `fᵢⁿ` is a bijection between the eigenspaces of `hᵢ` at `n` and `-n`.
  have hb := (isSl2TripleOrZero_generators (R := R) (hdiag i))
    |>.bijOn_toEnd_f_pow_eigenspace_of_locallyNilpotent he hf n
  have hs : R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i μ =
      μ - (n : K) • R.root i := by
    rw [CartanRealization.simpleReflection_apply, hn]
  have hsμ : (μ - (n : K) • R.root i) (R.coroot i) = -(n : K) := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, hn, CartanRealization.root_coroot,
      Matrix.map_apply, hdiag, Int.cast_ofNat, smul_eq_mul]
    ring
  rw [hs]
  have hle (ν : Module.Dual K H) : weightSpace R M ν ≤
      (toEnd K (PresentedLieAlgebra R) M (cartanElement R (R.coroot i))).eigenspace
        (ν (R.coroot i)) :=
    (weightSpace_def R M ν).le.trans (iInf_le _ _)
  have hμle : (weightSpace R M μ : Set M) ⊆
      (toEnd K (PresentedLieAlgebra R) M (cartanElement R (R.coroot i))).eigenspace (n : K) := by
    simpa [hn] using hle μ
  refine ⟨fun v hv ↦ ?_, hb.injOn.mono hμle, fun u hu ↦ ?_⟩
  · simpa [Nat.cast_smul_eq_nsmul] using pow_negativeGenerator_mem_weightSpace hv i n
  obtain ⟨v, hv, rfl⟩ := hb.surjOn
    (by simpa [hsμ] using hle _ hu)
  exact ⟨v, mem_weightSpace_of_pow_negativeGenerator_mem hb.injOn hv hu, rfl⟩

/-- **Simple reflections preserve weight spaces up to isomorphism.** If `eᵢ` and `fᵢ` act
locally nilpotently on `M`, then `M_{sᵢ μ}` and `M_μ` are isomorphic for every `μ`. -/
theorem nonempty_linearEquiv_weightSpace_simpleReflection
    (he : ∀ m : M, ∃ a : ℕ, (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ a) m = 0)
    (hf : ∀ m : M, ∃ b : ℕ, (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ b) m = 0)
    (μ : Module.Dual K H) :
    Nonempty (weightSpace R M (R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i μ)
      ≃ₗ[K] weightSpace R M μ) := by
  set s := R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i
  -- A bijection `fᵢⁿ : M_ν → M_{sᵢ ν}` gives an isomorphism of the weight spaces.
  have hequiv {ν : Module.Dual K H} {n : ℕ} (hn : ν (R.coroot i) = n) :
      Nonempty (weightSpace R M ν ≃ₗ[K] weightSpace R M (s ν)) := by
    have hb := bijOn_pow_negativeGenerator_weightSpace hdiag he hf hn
    exact ⟨LinearEquiv.ofBijective
      ((toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n).restrict hb.mapsTo)
      ⟨fun a b hab ↦ Subtype.ext (hb.injOn a.property b.property (congrArg Subtype.val hab)),
        fun b ↦ let ⟨a, ha, hab⟩ := hb.surjOn b.property; ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩⟩
  have hsapp (ν : Module.Dual K H) : s ν (R.coroot i) = -ν (R.coroot i) := by
    simp only [s, CartanRealization.simpleReflection_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, CartanRealization.root_coroot, Matrix.map_apply, hdiag]
    push_cast
    ring
  by_cases hbot : weightSpace R M μ = ⊥ ∧ weightSpace R M (s μ) = ⊥
  · have := Submodule.subsingleton_iff_eq_bot.2 hbot.1
    have := Submodule.subsingleton_iff_eq_bot.2 hbot.2
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  -- Otherwise `μ(hᵢ)` is an integer, and `fᵢ` to its absolute value gives the isomorphism.
  obtain ⟨z, hz⟩ : ∃ z : ℤ, μ (R.coroot i) = z := by
    rw [not_and_or] at hbot
    rcases hbot with h | h
    · exact exists_int_apply_coroot_of_weightSpace_ne_bot (hdiag i) he hf h
    · obtain ⟨z, hz⟩ := exists_int_apply_coroot_of_weightSpace_ne_bot (hdiag i) he hf h
      exact ⟨-z, by rw [Int.cast_neg, ← hz, hsapp, neg_neg]⟩
  rcases le_total 0 z with hz0 | hz0
  · obtain ⟨e⟩ := hequiv (n := z.toNat) (by
      rw [hz, ← Int.cast_natCast (R := K), Int.toNat_of_nonneg hz0])
    exact ⟨e.symm⟩
  · obtain ⟨e⟩ := hequiv (ν := s μ) (n := (-z).toNat) (by
      rw [hsapp, hz, ← Int.cast_natCast (R := K), Int.toNat_of_nonneg (by omega), Int.cast_neg])
    rw [show s (s μ) = μ from CartanRealization.simpleReflection_simpleReflection _ _ _ _] at e
    exact ⟨e⟩

/-- **Weyl invariance of weight spaces.** If every `eᵢ` and `fᵢ` acts locally nilpotently on
`M`, as on an integrable module, then the weight spaces `M_{wμ}` and `M_μ` are isomorphic for
every Weyl group element `w` and every weight `μ` (Kac, Proposition 3.7). -/
theorem nonempty_linearEquiv_weightSpace_smul
    (he : ∀ (i : I) (m : M),
      ∃ a : ℕ, (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ a) m = 0)
    (hf : ∀ (i : I) (m : M),
      ∃ b : ℕ, (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ b) m = 0)
    (w : R.weylGroup (CartanRealization.diag_map_intCast hdiag)) (μ : Module.Dual K H) :
    Nonempty (weightSpace R M (w • μ) ≃ₗ[K] weightSpace R M μ) := by
  induction w using R.weylGroup_induction (CartanRealization.diag_map_intCast hdiag)
    generalizing μ with
  | one => exact ⟨LinearEquiv.ofEq _ _ (by rw [one_smul])⟩
  | simple i =>
    rw [R.weylSimple_smul, ← CartanRealization.simpleReflection_apply
      (hA := CartanRealization.diag_map_intCast hdiag)]
    exact nonempty_linearEquiv_weightSpace_simpleReflection hdiag (he i) (hf i) μ
  | mul u v hu hv =>
    obtain ⟨eu⟩ := hu (v • μ)
    obtain ⟨ev⟩ := hv μ
    rw [mul_smul]
    exact ⟨eu.trans ev⟩

/-- **Weyl invariance of weight multiplicities.** If every `eᵢ` and `fᵢ` acts locally
nilpotently on `M`, as on an integrable module, then `dim M_{wμ} = dim M_μ` for every Weyl group
element `w`. Both sides are `0` when the weight spaces are infinite-dimensional, which happens
for both or neither. -/
theorem finrank_weightSpace_smul
    (he : ∀ (i : I) (m : M),
      ∃ a : ℕ, (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ a) m = 0)
    (hf : ∀ (i : I) (m : M),
      ∃ b : ℕ, (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ b) m = 0)
    (w : R.weylGroup (CartanRealization.diag_map_intCast hdiag)) (μ : Module.Dual K H) :
    Module.finrank K (weightSpace R M (w • μ)) = Module.finrank K (weightSpace R M μ) :=
  (nonempty_linearEquiv_weightSpace_smul hdiag he hf w μ).some.finrank_eq

/-- **The weights of an integrable module are Weyl stable.** If every `eᵢ` and `fᵢ` acts locally
nilpotently on `M`, then `wμ` is a weight of `M` exactly when `μ` is. -/
theorem weightSpace_smul_eq_bot_iff
    (he : ∀ (i : I) (m : M),
      ∃ a : ℕ, (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ a) m = 0)
    (hf : ∀ (i : I) (m : M),
      ∃ b : ℕ, (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ b) m = 0)
    (w : R.weylGroup (CartanRealization.diag_map_intCast hdiag)) (μ : Module.Dual K H) :
    weightSpace R M (w • μ) = ⊥ ↔ weightSpace R M μ = ⊥ := by
  obtain ⟨e⟩ := nonempty_linearEquiv_weightSpace_smul hdiag he hf w μ
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact e.toEquiv.subsingleton_congr

end TauCeti.KacMoody
