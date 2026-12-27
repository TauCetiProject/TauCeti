/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.InvariantForm
import TauCeti.Algebra.Lie.KacMoody.CartanInjective
import TauCeti.Algebra.Lie.KacMoody.Derivation
import TauCeti.Algebra.Lie.KacMoody.Integrable
import TauCeti.Algebra.Lie.TensorProduct.LieModule
import TauCeti.Algebra.Lie.Weights.TensorProduct
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# The Gabber–Kac theorem

Let `𝔤` be the Lie algebra `TauCeti.KacMoody.PresentedLieAlgebra R` presented by the Chevalley and
Serre relations of a symmetrizable generalized Cartan matrix. This file proves that no nonzero ideal
of `𝔤` meets the Cartan subalgebra `H` trivially. Kac defines the Kac–Moody algebra as the quotient
by the largest such ideal, so this says that the Serre relations already present Kac's algebra.

Equivalently, the radical of the standard invariant form on `𝔤` is no larger than the radical of its
restriction to `H`. In particular the root spaces `𝔤_α` and `𝔤_{-α}` are dual to each other for
`α ≠ 0`, which is what is needed to choose the dual bases entering the Casimir operator.

## The proof

Kac's proof uses the Casimir operator on category `O`. The one given here stays inside `𝔤 ⊗ 𝔤`. Let
`δ : 𝔤 → 𝔤 ⊗ 𝔤` be the standard cobracket, the derivation vanishing on `H` with
`δ eᵢ = dᵢ hᵢ ∧ eᵢ` and `δ fᵢ = dᵢ hᵢ ∧ fᵢ`; it exists by
`TauCeti.KacMoody.existsUnique_lieDerivation`. Let `x` be a root vector of the radical whose weight
`α ∈ Q₊` has minimal height.

* Then `⁅fᵢ, x⁆ = 0` for every `i`, and `δ x = t_α ∧ x + w` where `w ∈ n⁺ ⊗ n⁺` is again killed by
  every `fᵢ`. The left tensor factors of `w` span a subspace of `n⁺` stable under every `ad fᵢ`.
  Such a subspace lies in the radical, so it is zero by minimality, and `w = 0`.
* Applying the bracket `𝔤 ⊗ 𝔤 → 𝔤` to `δ x` gives `4 (ρ, α) x`, and applying it to `t_α ∧ x` gives
  `2 (α, α) x`. If `x ≠ 0`, then `(α, α) = 2 (ρ, α) > 0`.
* On the other hand `x` is a lowest weight vector for the adjoint action of every `sl₂`-triple, so
  `α(hᵢ) ≤ 0` for every `i` and `(α, α) ≤ 0`, a contradiction.

## Main results

* `TauCeti.KacMoody.eq_bot_of_disjoint_cartanSubalgebra`: the Gabber–Kac theorem.
* `TauCeti.KacMoody.ker_invariantForm`, `TauCeti.KacMoody.nondegenerate_invariantForm_iff`: the
  radical of the standard invariant form is that of its restriction to `H`.
* `TauCeti.KacMoody.nondegenerate_invariantForm_rootSpace`: the pairing of `𝔤_α` with `𝔤_{-α}` is
  nondegenerate for `α ≠ 0`.
* `TauCeti.KacMoody.eq_zero_of_mem_positiveSubalgebra_of_lie_negativeGenerator_eq_zero`,
  `TauCeti.KacMoody.eq_zero_of_mem_negativeSubalgebra_of_lie_positiveGenerator_eq_zero`: an element
  of `n⁺` commuting with every `fᵢ` is zero, and dually.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Cambridge University Press, 1990,
  Theorem 9.11; §§1.5 and 2.2 for the consequences.
* O. Gabber, V. G. Kac, *On defining relations of certain infinite-dimensional Lie algebras*,
  Bulletin of the American Mathematical Society (N.S.) 5 (1981), 185–189.
-/

open LieAlgebra LieModule Module TensorProduct

open scoped TensorProduct

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  {A : SymmetrizableDatum I} {R : CartanRealization (A.cartan.map (Int.cast : ℤ → K)) H}

section Orthogonality

omit [CharZero K] in
private theorem lie_positiveGenerator_cartanElement (i : I) (h : H) :
    ⁅positiveGenerator R i, cartanElement R h⁆ = -(R.root i h • positiveGenerator R i) := by
  rw [← lie_skew, lie_cartanElement_positiveGenerator]

omit [CharZero K] in
private theorem lie_negativeGenerator_cartanElement (i : I) (h : H) :
    ⁅negativeGenerator R i, cartanElement R h⁆ = R.root i h • negativeGenerator R i := by
  rw [← lie_skew, lie_cartanElement_negativeGenerator, neg_neg]

variable (B : R.InvariantForm A)

/-- The invariant form pairs `n⁺` trivially with the root spaces of nonnegative weight. -/
private theorem invariantForm_eq_zero_of_mem_positiveSubalgebra {x y : PresentedLieAlgebra R}
    (hx : x ∈ positiveSubalgebra R) {β : Dual K H} (hβ : β ∈ R.posRootCone)
    (hy : y ∈ rootSpace R β) : invariantForm B x y = 0 := by
  have hx' : x ∈ (positiveSubalgebra R).toSubmodule := hx
  rw [positiveSubalgebra_toSubmodule_eq_biSup_rootSpace] at hx'
  have hle : (⨆ α ∈ {α : Dual K H | α ∈ R.posRootCone ∧ α ≠ 0}, rootSpace R α) ≤
      LinearMap.ker ((invariantForm B).flip y) := by
    refine iSup₂_le fun α hα z hz => ?_
    refine (lieInvariant_invariantForm B).apply_eq_zero_of_mem_kacMoodyRootSpace (fun h => ?_) hz hy
    exact hα.2 (R.isPointed_posRootCone _ hα.1 (eq_neg_of_add_eq_zero_right h ▸ hβ))
  exact hle hx'

/-- A subspace of `n⁺` stable under every `ad fᵢ` lies in the radical of the invariant form. -/
private theorem le_ker_invariantForm {N : Submodule K (PresentedLieAlgebra R)}
    (hN : N ≤ (positiveSubalgebra R).toSubmodule)
    (hf : ∀ i, ∀ x ∈ N, ⁅negativeGenerator R i, x⁆ ∈ N) : N ≤ LinearMap.ker (invariantForm B) := by
  have hinv := lieInvariant_invariantForm B
  have hneg {y : PresentedLieAlgebra R} (hy : y ∈ negativeSubalgebra R) :
      (∀ x ∈ N, ⁅y, x⁆ ∈ N) ∧ ∀ x ∈ N, invariantForm B x y = 0 := by
    rw [negativeSubalgebra_def] at hy
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine ⟨hf i, fun x hx => ?_⟩
      -- Pair `⁅fᵢ, x⁆ ∈ n⁺` with `hᵢ`.
      have h0 := invariantForm_eq_zero_of_mem_positiveSubalgebra B (hN (hf i x hx))
        (zero_mem _) (cartanElement_mem_rootSpace_zero R (R.coroot i))
      rw [hinv, lie_negativeGenerator_cartanElement, R.root_coroot, map_smul, neg_eq_zero,
        smul_eq_zero] at h0
      exact h0.resolve_left (by simp)
    | zero => simp
    | add y z _ _ h h' =>
      exact ⟨fun x hx => by rw [add_lie]; exact add_mem (h.1 x hx) (h'.1 x hx),
        fun x hx => by rw [map_add, h.2 x hx, h'.2 x hx, add_zero]⟩
    | smul c y _ h =>
      exact ⟨fun x hx => by rw [smul_lie]; exact N.smul_mem c (h.1 x hx),
        fun x hx => by rw [map_smul, h.2 x hx, smul_zero]⟩
    | lie y z _ _ h h' =>
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rw [lie_lie]
        exact sub_mem (h.1 _ (h'.1 x hx)) (h'.1 _ (h.1 x hx))
      · have := hinv y x z
        rw [h'.2 _ (h.1 x hx), eq_comm, neg_eq_zero] at this
        exact this
  intro x hx
  refine LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)
  have hy : y ∈ (negativeSubalgebra R).toSubmodule ⊔ (cartanSubalgebra R).toSubmodule ⊔
      (positiveSubalgebra R).toSubmodule := by
    rw [negativeSubalgebra_sup_cartanSubalgebra_sup_positiveSubalgebra_eq_top]; trivial
  obtain ⟨u, hu, p, hp, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨n, hn, h, hh, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨h, rfl⟩ := (mem_cartanSubalgebra_iff R).1 hh
  have hp0 : invariantForm B x p = 0 := by
    rw [positiveSubalgebra_toSubmodule_eq_biSup_rootSpace] at hp
    have hle : (⨆ α ∈ {α : Dual K H | α ∈ R.posRootCone ∧ α ≠ 0}, rootSpace R α) ≤
        LinearMap.ker (invariantForm B x) := iSup₂_le fun α hα z hz =>
      invariantForm_eq_zero_of_mem_positiveSubalgebra B (hN hx) hα.1 hz
    exact hle hp
  rw [map_add, map_add, (hneg hn).2 x hx, hp0,
    invariantForm_eq_zero_of_mem_positiveSubalgebra B (hN hx) (zero_mem _)
      (cartanElement_mem_rootSpace_zero R h)]
  simp

end Orthogonality

/-! ### The cobracket -/

section Cobracket

omit [CharZero K]

variable (R) in
/-- The tensor `x ∧ y = x ⊗ y - y ⊗ x`. -/
private noncomputable def wedge :
    PresentedLieAlgebra R →ₗ[K] PresentedLieAlgebra R →ₗ[K]
      PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R :=
  TensorProduct.mk K _ _ - (TensorProduct.mk K _ _).flip

private theorem wedge_apply (x y : PresentedLieAlgebra R) :
    wedge R x y = x ⊗ₜ y - y ⊗ₜ x := (rfl)

private theorem lie_wedge (z x y : PresentedLieAlgebra R) :
    ⁅z, wedge R x y⁆ = wedge R ⁅z, x⁆ y + wedge R x ⁅z, y⁆ := by
  simp only [wedge_apply, lie_sub, LieModule.lie_tmul_right]
  abel

private theorem wedge_swap (x y : PresentedLieAlgebra R) : wedge R x y = -wedge R y x := by
  simp [wedge_apply]

private theorem wedge_self (x : PresentedLieAlgebra R) : wedge R x x = 0 := by
  simp [wedge_apply]

private theorem toModuleHom_wedge (x y : PresentedLieAlgebra R) :
    LieModule.toModuleHom K (PresentedLieAlgebra R) (PresentedLieAlgebra R) (wedge R x y) =
      (2 : K) • ⁅x, y⁆ := by
  rw [wedge_apply, map_sub, toModuleHom_apply, toModuleHom_apply, ← lie_skew x y]
  module

end Cobracket

section

variable (R) in
/-- The standard cobracket: the derivation `𝔤 → 𝔤 ⊗ 𝔤` vanishing on `H` with
`eᵢ ↦ dᵢ hᵢ ∧ eᵢ` and `fᵢ ↦ dᵢ hᵢ ∧ fᵢ`. -/
private theorem exists_cobracket :
    ∃ δ : LieDerivation K (PresentedLieAlgebra R)
        (PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R),
      (∀ i, δ (positiveGenerator R i) =
        (A.symmetrizer i : K) • wedge R (cartanElement R (R.coroot i)) (positiveGenerator R i)) ∧
      ∀ i, δ (negativeGenerator R i) =
        (A.symmetrizer i : K) • wedge R (cartanElement R (R.coroot i)) (negativeGenerator R i) := by
  obtain ⟨δ, h, -⟩ := existsUnique_lieDerivation (R := R)
    (M := PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R) A.isGeneralizedCartan.diag
    A.isGeneralizedCartan.offDiag_nonpos (fun i j => (A.isGeneralizedCartan.zero_comm i j).1)
    (fun i => exists_pow_toEnd_tensorProduct_eq_zero (locallyNilpotent_positiveGenerator R i)
      (locallyNilpotent_positiveGenerator R i))
    (fun i => exists_pow_toEnd_tensorProduct_eq_zero (locallyNilpotent_negativeGenerator R i)
      (locallyNilpotent_negativeGenerator R i))
    (φ := 0)
    (E := fun i => (A.symmetrizer i : K) •
      wedge R (cartanElement R (R.coroot i)) (positiveGenerator R i))
    (F := fun i => (A.symmetrizer i : K) •
      wedge R (cartanElement R (R.coroot i)) (negativeGenerator R i))
    (by simp)
    (fun x i => by
      simp only [LinearMap.zero_apply, lie_zero, sub_zero, lie_smul, lie_wedge,
        lie_cartanElement_cartanElement, map_zero, lie_cartanElement_positiveGenerator, map_smul,
        zero_add, smul_comm (A.symmetrizer i : K)])
    (fun x i => by
      simp only [LinearMap.zero_apply, lie_zero, sub_zero, lie_smul, lie_wedge,
        lie_cartanElement_cartanElement, map_zero, lie_cartanElement_negativeGenerator, map_smul,
        map_neg, zero_add, smul_neg, smul_comm (A.symmetrizer i : K)])
    (fun i => by
      simp only [lie_smul, lie_wedge, lie_positiveGenerator_cartanElement,
        lie_negativeGenerator_cartanElement, lie_positiveGenerator_negativeGenerator_self,
        ← lie_skew (negativeGenerator R i) (positiveGenerator R i), map_neg, map_smul,
        LinearMap.neg_apply, LinearMap.smul_apply, wedge_self,
        wedge_swap (negativeGenerator R i), LinearMap.zero_apply]
      module)
    (fun i j hij => by
      have hA : (A.symmetrizer i : K) * A.cartan i j = A.symmetrizer j * A.cartan j i := by
        exact_mod_cast A.symmetrizes i j
      simp only [lie_smul, lie_wedge, lie_positiveGenerator_cartanElement,
        lie_negativeGenerator_cartanElement, lie_positiveGenerator_negativeGenerator_of_ne R hij,
        ← lie_skew (negativeGenerator R j) (positiveGenerator R i), map_neg, map_smul, map_zero,
        LinearMap.neg_apply, LinearMap.smul_apply, wedge_swap (negativeGenerator R j), neg_zero,
        R.root_coroot, Matrix.map_apply, smul_neg, smul_smul, add_zero, hA])
  exact ⟨δ, h.2⟩

/-! ### The cobracket on `n⁺` -/

omit [CharZero K] in
private theorem root_apply_eq_apply_coroot {t : Dual K H →ₗ[K] H}
    (ht : ∀ i, t (R.root i) = (A.symmetrizer i : K) • R.coroot i) {α : Dual K H}
    (hα : α ∈ R.posRootCone) (i : I) :
    R.root i (t α) = A.symmetrizer i * α (R.coroot i) := by
  rw [R.posRootCone_def] at hα
  induction hα using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [ht, map_smul, smul_eq_mul, R.root_coroot, R.root_coroot, Matrix.map_apply, Matrix.map_apply]
    exact_mod_cast congrArg (Int.cast : ℤ → K) (A.symmetrizes j i)
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx, hy, mul_add]
  | smul c _ _ hx => rw [map_nsmul, map_nsmul, hx, LinearMap.smul_apply, mul_smul_comm]

variable (R) in
/-- The part of `n⁺ ⊗ n⁺` of weight `α`. -/
private noncomputable def positiveTensor (α : Dual K H) :
    Submodule K (PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R) :=
  Submodule.span K {u | ∃ β γ : Dual K H, (β ∈ R.posRootCone ∧ β ≠ 0) ∧
    (γ ∈ R.posRootCone ∧ γ ≠ 0) ∧ β + γ = α ∧
      ∃ y ∈ rootSpace R β, ∃ z ∈ rootSpace R γ, y ⊗ₜ z = u}

omit [CharZero K] in
private theorem tmul_mem_positiveTensor {α β γ : Dual K H} (hβ : β ∈ R.posRootCone ∧ β ≠ 0)
    (hγ : γ ∈ R.posRootCone ∧ γ ≠ 0) (h : β + γ = α) {y z : PresentedLieAlgebra R}
    (hy : y ∈ rootSpace R β) (hz : z ∈ rootSpace R γ) : y ⊗ₜ z ∈ positiveTensor R α :=
  Submodule.subset_span ⟨β, γ, hβ, hγ, h, y, hy, z, hz, rfl⟩

omit [CharZero K] in
private theorem wedge_mem_positiveTensor {α β γ : Dual K H} (hβ : β ∈ R.posRootCone ∧ β ≠ 0)
    (hγ : γ ∈ R.posRootCone ∧ γ ≠ 0) (h : β + γ = α) {y z : PresentedLieAlgebra R}
    (hy : y ∈ rootSpace R β) (hz : z ∈ rootSpace R γ) : wedge R y z ∈ positiveTensor R α :=
  sub_mem (tmul_mem_positiveTensor hβ hγ h hy hz)
    (tmul_mem_positiveTensor hγ hβ (by rw [add_comm, h]) hz hy)

private theorem root_add_mem {β : Dual K H} (hβ : β ∈ R.posRootCone) (i : I) :
    R.root i + β ∈ R.posRootCone ∧ R.root i + β ≠ 0 :=
  ⟨add_mem (R.root_mem_posRootCone i) hβ, fun h => R.root_linearIndependent.ne_zero i
    (R.isPointed_posRootCone _ (R.root_mem_posRootCone i) (eq_neg_of_add_eq_zero_right h ▸ hβ))⟩

private theorem lie_mem_positiveTensor {α : Dual K H} (i : I)
    {u : PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R} (hu : u ∈ positiveTensor R α) :
    ⁅positiveGenerator R i, u⁆ ∈ positiveTensor R (R.root i + α) := by
  induction hu using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨β, γ, hβ, hγ, rfl, y, hy, z, hz, rfl⟩ := hu
    have he := positiveGenerator_mem_rootSpace R i
    rw [LieModule.lie_tmul_right]
    exact add_mem
      (tmul_mem_positiveTensor (root_add_mem hβ.1 i) hγ (add_assoc _ _ _)
        (lie_mem_rootSpace R he hy) hz)
      (tmul_mem_positiveTensor hβ (root_add_mem hγ.1 i) (add_left_comm _ _ _) hy
        (lie_mem_rootSpace R he hz))
  | zero => simp
  | add _ _ _ _ h h' => rw [lie_add]; exact add_mem h h'
  | smul c _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h

/-- The step from `y` to `⁅eⱼ, y⁆` in `cobracket_of_mem_rootSpace`. -/
private theorem cobracket_lie_positiveGenerator {t : Dual K H →ₗ[K] H} {c : Dual K H →ₗ[K] K}
    (ht : ∀ i, t (R.root i) = (A.symmetrizer i : K) • R.coroot i)
    (hc : ∀ i, c (R.root i) = 4 * A.symmetrizer i)
    {δ : LieDerivation K (PresentedLieAlgebra R) (PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R)}
    (hδ : ∀ i, δ (positiveGenerator R i) =
      (A.symmetrizer i : K) • wedge R (cartanElement R (R.coroot i)) (positiveGenerator R i))
    (j : I) {β : Dual K H} (hβ : β ∈ R.posRootCone ∧ β ≠ 0) {y : PresentedLieAlgebra R}
    (hxw : y ∈ rootSpace R β)
    (h1 : LieModule.toModuleHom K (PresentedLieAlgebra R) (PresentedLieAlgebra R) (δ y) = c β • y)
    (h2 : δ y - wedge R (cartanElement R (t β)) y ∈ positiveTensor R β) :
    LieModule.toModuleHom K (PresentedLieAlgebra R) (PresentedLieAlgebra R)
        (δ ⁅positiveGenerator R j, y⁆) = c (R.root j + β) • ⁅positiveGenerator R j, y⁆ ∧
      δ ⁅positiveGenerator R j, y⁆ -
        wedge R (cartanElement R (t (R.root j + β))) ⁅positiveGenerator R j, y⁆ ∈
          positiveTensor R (R.root j + β) := by
  have hy (h : H) : ⁅y, cartanElement R h⁆ = -(β h • y) := by
    rw [← lie_skew, lie_cartanElement_of_mem_rootSpace R hxw]
  rw [LieDerivation.apply_lie_eq_sub, hδ]
  constructor
  · rw [map_sub, LieModuleHom.map_lie, h1, LieModuleHom.map_lie, map_smul, toModuleHom_wedge,
      lie_cartanElement_positiveGenerator, R.root_coroot, map_add, hc, lie_smul, lie_smul,
      lie_smul, lie_smul, ← lie_skew y]
    simp only [Matrix.map_apply, A.cartan_apply_self]
    module
  · have h3 := lie_mem_positiveTensor j h2
    have h4 := wedge_mem_positiveTensor ⟨R.root_mem_posRootCone j,
      R.root_linearIndependent.ne_zero j⟩ hβ rfl (positiveGenerator_mem_rootSpace R j) hxw
    have h5 := add_mem h3 (Submodule.smul_mem _
      (-R.root j (t β) - A.symmetrizer j * β (R.coroot j)) h4)
    have h6 : ⁅positiveGenerator R j, wedge R (cartanElement R (t β)) y⁆ =
        -(R.root j (t β) • wedge R (positiveGenerator R j) y) +
          wedge R (cartanElement R (t β)) ⁅positiveGenerator R j, y⁆ := by
      rw [lie_wedge, lie_positiveGenerator_cartanElement, map_neg, map_smul,
        LinearMap.neg_apply, LinearMap.smul_apply]
    have h7 : ⁅y, wedge R (cartanElement R (R.coroot j)) (positiveGenerator R j)⁆ =
        β (R.coroot j) • wedge R (positiveGenerator R j) y -
          wedge R (cartanElement R (R.coroot j)) ⁅positiveGenerator R j, y⁆ := by
      rw [lie_wedge, hy, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
        wedge_swap y, smul_neg, neg_neg, ← lie_skew y, map_neg, sub_eq_add_neg]
    rw [lie_sub, h6] at h5
    rw [lie_smul, h7, map_add, map_add, ht, map_smul, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
    convert h5 using 1
    module

/-- The cobracket on a root vector `x` of positive weight `α`: modulo `n⁺ ⊗ n⁺` it is `t α ∧ x`,
and the bracket of its two tensor factors is a multiple of `x` depending linearly on `α`. -/
private theorem cobracket_of_mem_rootSpace {t : Dual K H →ₗ[K] H} {c : Dual K H →ₗ[K] K}
    (ht : ∀ i, t (R.root i) = (A.symmetrizer i : K) • R.coroot i)
    (hc : ∀ i, c (R.root i) = 4 * A.symmetrizer i)
    {δ : LieDerivation K (PresentedLieAlgebra R) (PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R)}
    (hδ : ∀ i, δ (positiveGenerator R i) =
      (A.symmetrizer i : K) • wedge R (cartanElement R (R.coroot i)) (positiveGenerator R i))
    {α : Dual K H} (hα : -α ∉ R.posRootCone) {x : PresentedLieAlgebra R}
    (hx : x ∈ rootSpace R α) :
    LieModule.toModuleHom K (PresentedLieAlgebra R) (PresentedLieAlgebra R) (δ x) = c α • x ∧
      δ x - wedge R (cartanElement R (t α)) x ∈ positiveTensor R α := by
  rw [rootSpace_eq_span_rightNormedBracket_positiveGenerator R hα] at hx
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨⟨i, w⟩, hw, rfl⟩ := hx
    dsimp only at hw ⊢
    clear hα
    induction w generalizing α with
    | nil =>
      obtain rfl : R.root i = α := by simpa using hw
      rw [rightNormedBracket_nil, hδ, ht, map_smul, map_smul, map_smul, LinearMap.smul_apply,
        sub_self, toModuleHom_wedge, lie_cartanElement_positiveGenerator, R.root_coroot, hc]
      refine ⟨?_, zero_mem _⟩
      simp only [Matrix.map_apply, A.cartan_apply_self]
      module
    | cons j w ih =>
      obtain ⟨h1, h2⟩ := ih rfl
      have hxw := rightNormedBracket_positiveGenerator_mem_rootSpace R i w
      have hβ : ((i :: w).map R.root).sum ∈ R.posRootCone ∧ ((i :: w).map R.root).sum ≠ 0 := by
        rw [List.map_cons, List.sum_cons]
        exact root_add_mem (list_sum_mem (by
          simpa using fun k _ => R.root_mem_posRootCone k)) i
      have hsum : R.root j + ((i :: w).map R.root).sum = α := by
        rw [← hw]; simp only [List.map_cons, List.sum_cons]; abel
      rw [rightNormedBracket_cons, ← hsum]
      exact cobracket_lie_positiveGenerator ht hc hδ j hβ hxw h1 h2
  | zero => simp
  | add _ _ _ _ h h' =>
    refine ⟨by rw [map_add, map_add, h.1, h'.1, smul_add], ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem h.2 h'.2
  | smul k _ _ h =>
    refine ⟨by rw [map_smul, map_smul, h.1, smul_comm], ?_⟩
    rw [map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ h.2

/-! ### The radical has no root of positive weight -/

section Radical

variable (B : R.InvariantForm A)

/-- The radical of the invariant form is stable under the adjoint action. -/
private theorem lie_mem_ker_invariantForm (y : PresentedLieAlgebra R) {x : PresentedLieAlgebra R}
    (hx : x ∈ LinearMap.ker (invariantForm B)) : ⁅y, x⁆ ∈ LinearMap.ker (invariantForm B) := by
  refine LinearMap.mem_ker.2 (LinearMap.ext fun z => ?_)
  rw [lieInvariant_invariantForm B, LinearMap.mem_ker.1 hx]
  simp

/-- The radical of the invariant form is the sum of its intersections with the root spaces. -/
private theorem ker_invariantForm_eq_iSup :
    LinearMap.ker (invariantForm B) =
      ⨆ α, LinearMap.ker (invariantForm B) ⊓ rootSpace R α := by
  let J : LieSubmodule K (PresentedLieAlgebra R) (PresentedLieAlgebra R) :=
    { LinearMap.ker (invariantForm B) with
      lie_mem := fun {y _} hx => lie_mem_ker_invariantForm B y hx }
  have h := J.inf_iSup_kacMoodyWeightSpace
  simp only [weightSpace_eq_rootSpace, iSup_rootSpace_eq_top, inf_top_eq] at h
  exact h

omit [CharZero K] in
/-- The contractions of a tensor in `n⁺ ⊗ n⁺` of weight `α` have weights strictly between `0` and
`α`. -/
private theorem tensorComponent_mem_of_mem_positiveTensor {α : Dual K H}
    {w : PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R} (hw : w ∈ positiveTensor R α)
    (φ : Dual K (PresentedLieAlgebra R)) :
    LinearMap.tensorComponent φ w ∈
      ⨆ β ∈ {β | (β ∈ R.posRootCone ∧ β ≠ 0) ∧ α - β ∈ R.posRootCone ∧ α - β ≠ 0},
        rootSpace R β := by
  induction hw using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨β, γ, hβ, hγ, rfl, y, hy, z, -, rfl⟩ := hu
    rw [LinearMap.tensorComponent_tmul]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem β
      (Submodule.mem_iSup_of_mem ⟨hβ, by simpa using hγ⟩ hy))
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- A tensor in `n⁺ ⊗ n⁺` of weight `α` killed by every `fᵢ` vanishes, if the radical of the
invariant form has no roots strictly between `0` and `α`. -/
private theorem eq_zero_of_mem_positiveTensor {α : Dual K H}
    (hα : ∀ β, β ∈ R.posRootCone → β ≠ 0 → α - β ∈ R.posRootCone → α - β ≠ 0 →
      LinearMap.ker (invariantForm B) ⊓ rootSpace R β = ⊥)
    {w : PresentedLieAlgebra R ⊗[K] PresentedLieAlgebra R} (hw : w ∈ positiveTensor R α)
    (hf : ∀ i, ⁅negativeGenerator R i, w⁆ = 0) : w = 0 := by
  -- The left support `N` of `w` is a subspace of `n⁺` stable under every `ad fᵢ`.
  let N : Submodule K (PresentedLieAlgebra R) :=
    LinearMap.range (LinearMap.tensorComponent.flip w)
  let S : Set (Dual K H) := {β | (β ∈ R.posRootCone ∧ β ≠ 0) ∧ α - β ∈ R.posRootCone ∧ α - β ≠ 0}
  have hNS : N ≤ ⨆ β ∈ S, rootSpace R β := by
    rintro _ ⟨φ, rfl⟩
    exact tensorComponent_mem_of_mem_positiveTensor hw φ
  have hNpos : N ≤ (positiveSubalgebra R).toSubmodule := by
    rw [positiveSubalgebra_toSubmodule_eq_biSup_rootSpace]
    exact hNS.trans (biSup_mono fun β hβ => hβ.1)
  have hN : N ≤ LinearMap.ker (invariantForm B) := by
    refine le_ker_invariantForm B hNpos ?_
    rintro i _ ⟨φ, rfl⟩
    refine ⟨-(φ ∘ₗ ad K _ (negativeGenerator R i)), ?_⟩
    have h := LieModule.tensorComponent_lie φ (negativeGenerator R i) w
    rw [hf, map_zero] at h
    rw [LinearMap.flip_apply, LinearMap.flip_apply, map_neg, LinearMap.neg_apply]
    exact (eq_neg_of_add_eq_zero_left h.symm).symm
  -- Hence `N` lies in the radical, which has none of the weights of `N`.
  have hker : LinearMap.ker (invariantForm B) ≤ ⨆ β ∈ Sᶜ, rootSpace R β := by
    rw [ker_invariantForm_eq_iSup]
    refine iSup_le fun β => ?_
    by_cases hβ : β ∈ S
    · rw [hα β hβ.1.1 hβ.1.2 hβ.2.1 hβ.2.2]
      exact bot_le
    · exact inf_le_right.trans (le_biSup (rootSpace R) hβ)
  have hbot : N = ⊥ := le_bot_iff.1 <|
    ((iSupIndep_rootSpace R).disjoint_biSup_biSup disjoint_compl_right) hNS (hN.trans hker)
  refine tensor_eq_zero_of_forall_tensorComponent_eq_zero (id : Dual K _ → Dual K _)
    (fun n hn => (Module.forall_dual_apply_eq_zero_iff K n).1 hn) w fun φ => ?_
  exact (Submodule.mem_bot K).1 (hbot ▸ ⟨φ, rfl⟩)

/-- The radical contains no root vector of weight `αᵢ`. -/
private theorem ker_inf_rootSpace_root (i : I) :
    LinearMap.ker (invariantForm B) ⊓ rootSpace R (R.root i) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x ⟨hx, hx'⟩ => ?_
  rw [rootSpace_root_eq_span_singleton R i] at hx'
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  have := LinearMap.congr_fun (LinearMap.mem_ker.1 hx) (negativeGenerator R i)
  rw [map_smul, LinearMap.smul_apply, invariantForm_positiveGenerator_negativeGenerator_self,
    LinearMap.zero_apply, smul_eq_zero] at this
  rw [this.resolve_right (inv_ne_zero (A.symmetrizer_cast_ne_zero i)), zero_smul]

/-- If a weight of `Q₊` takes nonpositive integral values on the simple coroots and
`(α, α) = 2 (ρ, α)`, then it is zero. -/
private theorem eq_zero_of_apply_coroot_nonpos {t : Dual K H →ₗ[K] H} {c : Dual K H →ₗ[K] K}
    (ht : ∀ i, t (R.root i) = (A.symmetrizer i : K) • R.coroot i)
    (hc : ∀ i, c (R.root i) = 4 * A.symmetrizer i) {α : Dual K H} (hα : α ∈ R.posRootCone)
    (hneg : ∀ i, ∃ n : ℕ, α (R.coroot i) = -(n : K)) (h : c α = 2 * α (t α)) : α = 0 := by
  have key : ∃ a b : ℕ, c α = a ∧ α (t α) = -(b : K) ∧ (a = 0 → α = 0) := by
    clear h
    suffices ∀ β ∈ R.posRootCone, ∃ a b : ℕ, c β = a ∧ α (t β) = -(b : K) ∧ (a = 0 → β = 0) from
      this α hα
    intro β hβ
    rw [R.posRootCone_def] at hβ
    induction hβ using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨n, hn⟩ := hneg i
      exact ⟨4 * A.symmetrizer i, A.symmetrizer i * n, by simp [hc], by simp [ht, hn],
        fun h => absurd h (by simp)⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, h1, h2, h3⟩ := hx
      obtain ⟨a', b', h1', h2', h3'⟩ := hy
      refine ⟨a + a', b + b', by simp [h1, h1'], by simp [h2, h2', add_comm], fun h => ?_⟩
      rw [h3 (by omega), h3' (by omega), add_zero]
    | smul k x _ hx =>
      obtain ⟨a, b, h1, h2, h3⟩ := hx
      refine ⟨k * a, k * b, by simp [map_nsmul, h1], by simp [map_nsmul, h2], fun h => ?_⟩
      rcases Nat.mul_eq_zero.1 h with rfl | h
      · simp
      · rw [h3 h, smul_zero]
  obtain ⟨a, b, h1, h2, h3⟩ := key
  refine h3 ?_
  rw [h1, h2] at h
  have : ((a + 2 * b : ℕ) : K) = 0 := by push_cast; linear_combination h
  have := Nat.cast_eq_zero.1 this
  omega

/-- The inductive step: a root vector in the radical whose weight `α ∈ Q₊` is minimal is zero. -/
private theorem eq_zero_of_minimal {α : Dual K H} (hα : α ∈ R.posRootCone) (hα0 : α ≠ 0)
    (hmin : ∀ β, β ∈ R.posRootCone → β ≠ 0 → α - β ∈ R.posRootCone → α - β ≠ 0 →
      LinearMap.ker (invariantForm B) ⊓ rootSpace R β = ⊥)
    {x : PresentedLieAlgebra R} (hx : x ∈ rootSpace R α)
    (hf : ∀ i, ⁅negativeGenerator R i, x⁆ = 0) : x = 0 := by
  obtain ⟨t, ht⟩ := R.root_linearIndependent.exists_linearMap_forall_apply_eq
    fun i => (A.symmetrizer i : K) • R.coroot i
  obtain ⟨c, hc⟩ := R.root_linearIndependent.exists_linearMap_forall_apply_eq
    fun i => (4 * A.symmetrizer i : K)
  obtain ⟨δ, hδe, hδf⟩ := exists_cobracket R
  obtain ⟨h1, h2⟩ := cobracket_of_mem_rootSpace ht hc hδe
    (fun h => hα0 (R.isPointed_posRootCone _ hα h)) hx
  -- The part of `δ x` in `n⁺ ⊗ n⁺` is killed by every `fᵢ`, so it vanishes.
  have h3 := eq_zero_of_mem_positiveTensor B hmin h2 fun i => by
    have h4 : δ ⁅negativeGenerator R i, x⁆ = 0 := by rw [hf, map_zero]
    have h5 : ⁅x, cartanElement R (R.coroot i)⁆ = -(α (R.coroot i) • x) := by
      rw [← lie_skew, lie_cartanElement_of_mem_rootSpace R hx]
    rw [LieDerivation.apply_lie_eq_sub, sub_eq_zero, hδf, lie_smul, lie_wedge, h5,
      ← lie_skew x, hf, neg_zero, map_zero, add_zero] at h4
    rw [lie_sub, h4, lie_wedge, lie_negativeGenerator_cartanElement, hf, map_zero, add_zero,
      root_apply_eq_apply_coroot ht hα, map_neg, map_smul, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, wedge_swap x]
    module
  rw [sub_eq_zero] at h3
  by_contra hx0
  refine hα0 (eq_zero_of_apply_coroot_nonpos ht hc hα (fun i => ?_) ?_)
  · obtain ⟨k, hk⟩ := locallyNilpotent_positiveGenerator R i x
    exact exists_nat_of_pow_positiveGenerator_eq_zero (M := PresentedLieAlgebra R)
      (A.isGeneralizedCartan.diag i) hx0
      (lie_cartanElement_of_mem_rootSpace R hx _) (hf i) hk
  · rw [h3, toModuleHom_wedge, lie_cartanElement_of_mem_rootSpace R hx, smul_smul] at h1
    exact (smul_left_injective K hx0 h1).symm

/-- The radical of the invariant form contains no root vector of positive weight. -/
private theorem ker_inf_rootSpace_of_mem_posRootCone {α : Dual K H} (hα : α ∈ R.posRootCone)
    (hα0 : α ≠ 0) : LinearMap.ker (invariantForm B) ⊓ rootSpace R α = ⊥ := by
  induction hn : R.height ⟨α, hα⟩ using Nat.strong_induction_on generalizing α with
  | _ n IH =>
  have hlt {β γ : Dual K H} (hβ : β ∈ R.posRootCone) (hγ : γ ∈ R.posRootCone) (hγ0 : γ ≠ 0)
      (h : β + γ = α) : R.height ⟨β, hβ⟩ < n := by
    have h1 : (⟨α, hα⟩ : R.posRootCone) = ⟨β, hβ⟩ + ⟨γ, hγ⟩ := Subtype.ext h.symm
    have h2 : R.height ⟨γ, hγ⟩ ≠ 0 := by
      rw [Ne, R.height_eq_zero_iff]
      exact fun h => hγ0 (congrArg Subtype.val h)
    rw [← hn, h1, map_add]
    omega
  by_cases hi : ∃ i, α = R.root i
  · obtain ⟨i, rfl⟩ := hi
    exact ker_inf_rootSpace_root B i
  refine (Submodule.eq_bot_iff _).2 fun x ⟨hxk, hx⟩ => eq_zero_of_minimal B hα hα0
    (fun β hβ hβ0 hγ hγ0 => IH _ (hlt hβ hγ hγ0 (by abel)) hβ hβ0 rfl) hx fun i => ?_
  have hfx := lie_mem_rootSpace R (negativeGenerator_mem_rootSpace R i) hx
  rw [neg_add_eq_sub] at hfx
  by_cases hpos : α - R.root i ∈ R.posRootCone
  · have h := IH _ (hlt hpos (R.root_mem_posRootCone i) (R.root_linearIndependent.ne_zero i)
      (by abel)) hpos (sub_ne_zero.2 fun h => hi ⟨i, h⟩) rfl
    exact (Submodule.eq_bot_iff _).1 h _ ⟨lie_mem_ker_invariantForm B _ hxk, hfx⟩
  by_cases hneg : -(α - R.root i) ∈ R.posRootCone
  · exfalso
    have h1 : (⟨R.root i, R.root_mem_posRootCone i⟩ : R.posRootCone) =
        ⟨_, hneg⟩ + ⟨α, hα⟩ := Subtype.ext (by simp)
    have h2 := congrArg R.height h1
    rw [map_add, R.height_root] at h2
    have h3 : R.height ⟨α, hα⟩ ≠ 0 := by
      rw [Ne, R.height_eq_zero_iff]
      exact fun h => hα0 (congrArg Subtype.val h)
    have h4 := (R.height_eq_zero_iff ⟨_, hneg⟩).1 (by omega)
    exact hi ⟨i, sub_eq_zero.1 (neg_eq_zero.1 (congrArg Subtype.val h4))⟩
  · rw [rootSpace_eq_bot_of_notMem_posRootCone_of_neg_notMem R hpos hneg, Submodule.mem_bot] at hfx
    exact hfx

/-- The radical of the invariant form contains no root vector of nonzero weight. -/
private theorem ker_inf_rootSpace_of_ne_zero {α : Dual K H} (hα : α ≠ 0) :
    LinearMap.ker (invariantForm B) ⊓ rootSpace R α = ⊥ := by
  by_cases hpos : α ∈ R.posRootCone
  · exact ker_inf_rootSpace_of_mem_posRootCone B hpos hα
  by_cases hneg : -α ∈ R.posRootCone
  · refine (Submodule.eq_bot_iff _).2 fun x ⟨hx, hx'⟩ => ?_
    have h : chevalleyInvolution R x = 0 := (Submodule.eq_bot_iff _).1
      (ker_inf_rootSpace_of_mem_posRootCone B hneg (neg_ne_zero.2 hα)) _ ⟨?_, ?_⟩
    · rw [← chevalleyInvolution_chevalleyInvolution R x, h, map_zero]
    · refine LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)
      rw [← chevalleyInvolution_chevalleyInvolution R y, invariantForm_chevalleyInvolution,
        LinearMap.mem_ker.1 hx]
      simp
    · rw [← map_chevalleyInvolution_rootSpace]
      exact Submodule.mem_map_of_mem hx'
  · rw [rootSpace_eq_bot_of_notMem_posRootCone_of_neg_notMem R hpos hneg, inf_bot_eq]

end Radical

public section

variable (B : R.InvariantForm A)

/-! ### The Gabber–Kac theorem -/

/-- The radical of the standard invariant form on the Kac–Moody algebra is the radical of its
restriction to `H`. -/
@[simp]
theorem ker_invariantForm :
    LinearMap.ker (invariantForm B) = (LinearMap.ker B.form).map (cartanElement R) := by
  refine le_antisymm ?_ ?_
  · rw [ker_invariantForm_eq_iSup]
    refine iSup_le fun α => ?_
    by_cases hα : α = 0
    · subst hα
      rintro x ⟨hx, hx0⟩
      obtain ⟨h, rfl⟩ := (mem_rootSpace_zero_iff R).1 hx0
      refine Submodule.mem_map_of_mem (LinearMap.mem_ker.2 (LinearMap.ext fun k => ?_))
      rw [← invariantForm_cartanElement_cartanElement, LinearMap.mem_ker.1 hx]
      simp
    · rw [ker_inf_rootSpace_of_ne_zero B hα]
      exact bot_le
  · rintro _ ⟨h, hh, rfl⟩
    refine LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)
    refine induction_rootSpace R (C := fun y => invariantForm B (cartanElement R h) y = 0)
      (map_zero _) (fun _ _ h h' => by rw [map_add, h, h', add_zero]) (fun β _ y hy => ?_) y
    by_cases hβ : β = 0
    · subst hβ
      obtain ⟨k, rfl⟩ := (mem_rootSpace_zero_iff R).1 hy
      rw [invariantForm_cartanElement_cartanElement, LinearMap.mem_ker.1 hh, LinearMap.zero_apply]
    · exact (lieInvariant_invariantForm B).apply_eq_zero_of_mem_kacMoodyRootSpace
        (by rwa [zero_add]) (cartanElement_mem_rootSpace_zero R h) hy

/-- **Nondegeneracy of the invariant form**: the standard invariant form on the Kac–Moody algebra
presented by the Serre relations is nondegenerate exactly when its restriction to `H` is. -/
@[simp]
theorem nondegenerate_invariantForm_iff :
    (invariantForm B).Nondegenerate ↔ B.form.Nondegenerate := by
  refine (isSymm_invariantForm B).isRefl.nondegenerate_iff_separatingLeft.trans ?_
  rw [LinearMap.separatingLeft_iff_ker_eq_bot, ker_invariantForm,
    B.nondegenerate_form_iff_ker_eq_bot]
  have hinj : Function.Injective (cartanElement R) :=
    cartanElement_injective A.isGeneralizedCartan.diag A.isGeneralizedCartan.offDiag_nonpos
      fun i j => (A.isGeneralizedCartan.zero_comm i j).1
  exact (Submodule.map_injective_of_injective hinj).eq_iff' (Submodule.map_bot _)

/-- The invariant form pairs `𝔤_α` and `𝔤_{-α}` nondegenerately for `α ≠ 0`, even when its
restriction to `H` is degenerate (Kac, Theorem 2.2). -/
theorem nondegenerate_invariantForm_rootSpace {α : Dual K H} (hα : α ≠ 0) :
    ((invariantForm B).domRestrict₁₂ (rootSpace R α) (rootSpace R (-α))).Nondegenerate := by
  have key {α : Dual K H} (hα : α ≠ 0) {x : PresentedLieAlgebra R} (hx : x ∈ rootSpace R α)
      (h : ∀ y ∈ rootSpace R (-α), invariantForm B x y = 0) : x = 0 := by
    refine (Submodule.eq_bot_iff _).1 (ker_inf_rootSpace_of_ne_zero B hα) x
      ⟨LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_), hx⟩
    refine induction_rootSpace R (C := fun y => invariantForm B x y = 0) (map_zero _)
      (fun _ _ h h' => by rw [map_add, h, h', add_zero]) (fun β _ y hy => ?_) y
    by_cases hβ : α + β = 0
    · exact h y (eq_neg_of_add_eq_zero_right hβ ▸ hy)
    · exact (lieInvariant_invariantForm B).apply_eq_zero_of_mem_kacMoodyRootSpace hβ hx hy
  refine ⟨fun x h => Subtype.ext (key hα x.property fun y hy => h ⟨y, hy⟩),
    fun y h => Subtype.ext (key (neg_ne_zero.2 hα) y.property fun x hx => ?_)⟩
  rw [neg_neg] at hx
  exact ((isSymm_invariantForm B).eq _ _).trans (h ⟨x, hx⟩)

/-- **The Gabber–Kac theorem** (Kac, Theorem 9.11): in the Lie algebra presented by the Chevalley
and Serre relations of a symmetrizable generalized Cartan matrix, every ideal meeting `H` trivially
is zero. -/
theorem eq_bot_of_disjoint_cartanSubalgebra {J : LieIdeal K (PresentedLieAlgebra R)}
    (hJ : Disjoint J.toSubmodule (cartanSubalgebra R).toSubmodule) : J = ⊥ := by
  obtain ⟨B⟩ := CartanRealization.InvariantForm.nonempty A R
  have hle := (lieInvariant_invariantForm B).le_ker_of_disjoint_kacMoodyCartanSubalgebra hJ
  rw [ker_invariantForm] at hle
  rw [← LieSubmodule.toSubmodule_eq_bot, ← le_bot_iff]
  refine hJ le_rfl (hle.trans ?_)
  rw [cartanSubalgebra_toSubmodule]
  exact LinearMap.map_le_range

/-- An element of `n⁺` commuting with every `fᵢ` is zero (Kac, §1.5). -/
theorem eq_zero_of_mem_positiveSubalgebra_of_lie_negativeGenerator_eq_zero
    {x : PresentedLieAlgebra R} (hx : x ∈ positiveSubalgebra R)
    (h : ∀ i, ⁅negativeGenerator R i, x⁆ = 0) : x = 0 := by
  obtain ⟨B⟩ := CartanRealization.InvariantForm.nonempty A R
  have hle : K ∙ x ≤ LinearMap.ker (invariantForm B) := by
    refine le_ker_invariantForm B ((Submodule.span_singleton_le_iff_mem _ _).2 hx) fun i y hy => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [lie_smul, h, smul_zero]
    exact zero_mem _
  rw [ker_invariantForm] at hle
  refine Submodule.disjoint_def.1 (disjoint_positiveSubalgebra_cartanSubalgebra R) x hx ?_
  rw [cartanSubalgebra_toSubmodule]
  exact LinearMap.map_le_range (hle (Submodule.mem_span_singleton_self x))

/-- An element of `n⁻` commuting with every `eᵢ` is zero (Kac, §1.5). -/
theorem eq_zero_of_mem_negativeSubalgebra_of_lie_positiveGenerator_eq_zero
    {x : PresentedLieAlgebra R} (hx : x ∈ negativeSubalgebra R)
    (h : ∀ i, ⁅positiveGenerator R i, x⁆ = 0) : x = 0 := by
  have h0 : chevalleyInvolution R x = 0 := by
    refine eq_zero_of_mem_positiveSubalgebra_of_lie_negativeGenerator_eq_zero ?_ fun i => ?_
    · rw [← map_chevalleyInvolution_negativeSubalgebra]
      exact ⟨x, hx, rfl⟩
    · have hi : negativeGenerator R i = -chevalleyInvolution R (positiveGenerator R i) := by simp
      rw [hi, neg_lie, ← LieEquiv.map_lie, h, map_zero, neg_zero]
  rw [← chevalleyInvolution_chevalleyInvolution R x, h0, map_zero]

end

end

end TauCeti.KacMoody
