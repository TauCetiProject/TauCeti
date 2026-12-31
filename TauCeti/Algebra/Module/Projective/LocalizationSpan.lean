/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Projectivity over an algebra is local on the base

Let `B` be an algebra, not necessarily commutative, over a commutative ring `A`, and let `P` be a
finitely generated `B`-module. If elements `f` of `A` generate the unit ideal and each localization
`P_f` is projective over `B_f`, then `P` is projective over `B`. For `B = A`, finite generation of
`P` also descends; see `Module.finite_and_projective_of_isLocalized_span`.

For a surjection `π : Bⁿ → P` with kernel `K`, a section of the localization of `π` at `f` gives,
after clearing denominators, an endomorphism `E` of `Bⁿ` with `π ∘ E = f ^ N • π` such that every
element of `E(K)` is killed by a power of `f`. Finitely many of the `f` generate the unit ideal. The
elements `f ^ N • x - E x`, for these `f` and for `x` in the standard basis of `Bⁿ`, then generate
`K`, so `K` is finitely generated. Hence a power of `f` times `E` kills `K` and descends to a map
`P → Bⁿ` that splits `π` up to a power of `f`. These maps combine to a section of `π`.

## Main results

* `Module.projective_of_isLocalized_span`: projectivity of a finitely generated module over an
  `A`-algebra can be checked on a cover of `Spec A` by principal opens.
-/

public section

namespace Module

variable {A B P : Type*} [CommRing A] [Ring B] [Algebra A B] [AddCommGroup P] [Module A P]
  [Module B P] [IsScalarTower A B P]

/-- A section of the localization at `a` of a linear map `π : Bⁿ → P` gives, after clearing
denominators, an endomorphism `E` of `Bⁿ` that lifts a power of `a` along `π`, and that kills the
kernel of `π` up to powers of `a`. -/
private theorem exists_comp_eq_pow_smul_of_projective {n : ℕ} {π : (Fin n → B) →ₗ[B] P}
    (hπ : Function.Surjective π) (a : A) {B' P' : Type*} [Ring B'] [Algebra A B']
    [AddCommGroup P'] [Module A P'] [Module B' P'] [IsScalarTower A B' P'] (φ : B →ₐ[A] B')
    (g : P →ₗ[A] P') [IsLocalizedModule.Away a φ.toLinearMap] [IsLocalizedModule.Away a g]
    (hg : ∀ b p, g (b • p) = φ b • g p) [Module.Projective B' P'] :
    ∃ (E : (Fin n → B) →ₗ[B] (Fin n → B)) (N : ℕ), π ∘ₗ E = a ^ N • π ∧
      ∀ k ∈ LinearMap.ker π, ∃ m : ℕ, a ^ m • E k = 0 := by
  let v (i : Fin n) : P := π (Pi.single i 1)
  have hv (x : Fin n → B) : π x = ∑ i, x i • v i := by
    conv_lhs => rw [← LinearMap.sum_single_apply (fun _ ↦ B) x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  -- The localizations `π'` of `π` and `ψ` of `Bⁿ`.
  let π' : (Fin n → B') →ₗ[B'] P' := Fintype.linearCombination B' fun i ↦ g (v i)
  let ψ : (Fin n → B) →ₗ[A] (Fin n → B') := .pi fun i ↦ φ.toLinearMap ∘ₗ .proj i
  have hψ (b : B) (x : Fin n → B) : ψ (b • x) = φ b • ψ x := by ext; simp [ψ]
  have hπ' (x : Fin n → B) : π' (ψ x) = g (π x) := by
    simp [π', ψ, Fintype.linearCombination_apply, hv, hg]
  have hsurj : Function.Surjective π' := fun p ↦ by
    obtain ⟨⟨p₀, _, m, rfl⟩, hp⟩ := IsLocalizedModule.surj (.powers a) g p
    obtain ⟨x, rfl⟩ := hπ p₀
    obtain ⟨y, hy⟩ := ((Module.End.isUnit_iff _).1
      (IsLocalizedModule.map_units φ.toLinearMap (⟨_, m, rfl⟩ : Submonoid.powers a))).2 1
    replace hp : a ^ m • p = g (π x) := hp
    replace hy : a ^ m • y = 1 := hy
    exact ⟨y • ψ x, by rw [map_smul, hπ', ← hp, smul_comm, ← smul_assoc, hy, one_smul]⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π' LinearMap.id hsurj
  -- Lift the values of `σ` on the generators to `Bⁿ`, up to a power of `a`.
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := IsLocalizedModule.exist_integer_multiples_of_finite (.powers a) ψ
    fun i ↦ σ (g (v i))
  choose w hw using hN
  replace hw (i : Fin n) : ψ (w i) = a ^ N • σ (g (v i)) := hw i
  let E : (Fin n → B) →ₗ[B] (Fin n → B) := Fintype.linearCombination B w
  have hE (x : Fin n → B) : ψ (E x) = a ^ N • σ (g (π x)) := by
    simp only [E, Fintype.linearCombination_apply, map_sum, hψ, hw, hv, hg, map_smul,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  -- `π ∘ E` and `a ^ N • π` agree after localization, hence up to a power of `a`.
  obtain ⟨L, hL⟩ : ∃ m : ℕ, ∀ i, a ^ m • π (w i) = a ^ m • a ^ N • v i := by
    let γ : (Fin n → P) →ₗ[A] (Fin n → P') := .pi fun i ↦ g ∘ₗ .proj i
    have : γ (fun i ↦ π (w i)) = γ (a ^ N • v) := funext fun i ↦ by
      have h : g (π (w i)) = a ^ N • g (v i) := by
        rw [← hπ', hw, LinearMap.map_smul_of_tower]
        exact congrArg (a ^ N • ·) (LinearMap.congr_fun hσ _)
      simpa [γ] using h
    obtain ⟨⟨_, m, rfl⟩, h⟩ := (IsLocalizedModule.eq_iff_exists (.powers a) γ).1 this
    exact ⟨m, congrFun h⟩
  refine ⟨a ^ L • E, L + N, LinearMap.ext fun x ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower, E,
      Fintype.linearCombination_apply, map_sum, map_smul, hv x, Finset.smul_sum, pow_add, mul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm _ (x i), hL, smul_comm (a ^ N) (x i), smul_comm (a ^ L) (x i)]
  · have : ψ (E k) = ψ 0 := by
      rw [hE, LinearMap.mem_ker.1 hk, map_zero, map_zero, smul_zero, map_zero]
    obtain ⟨⟨_, m, rfl⟩, h⟩ := (IsLocalizedModule.eq_iff_exists (.powers a) ψ).1 this
    replace h : a ^ m • E k = a ^ m • 0 := h
    exact ⟨m, by rw [LinearMap.smul_apply, smul_comm, h, smul_zero, smul_zero]⟩

/-- Let `s ⊆ A` generate the unit ideal. If every `a ∈ s` has an endomorphism `E a` of `Bⁿ` as in
`exists_comp_eq_pow_smul_of_projective`, then the kernel of `π` is finitely generated, by the
elements `a ^ N • x - E a x` for finitely many `a ∈ s` and for `x` in a basis of `Bⁿ`. -/
private theorem fg_ker_of_comp_eq_pow_smul {n : ℕ} {π : (Fin n → B) →ₗ[B] P} (s : Set A)
    (hs : Ideal.span s = ⊤) {E : s → (Fin n → B) →ₗ[B] (Fin n → B)} {N : s → ℕ}
    (hE : ∀ a, π ∘ₗ E a = a.val ^ N a • π)
    (hK : ∀ a, ∀ k ∈ LinearMap.ker π, ∃ m : ℕ, a.val ^ m • E a k = 0) :
    (LinearMap.ker π).FG := by
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).1 hs
  let c (a : t) : s := ⟨a.val, hts a.property⟩
  let G (a : t) : (Fin n → B) →ₗ[B] (Fin n → B) := a.val ^ N (c a) • LinearMap.id - E (c a)
  have hG (a : t) (x : Fin n → B) : G a x = a.val ^ N (c a) • x - E (c a) x := rfl
  suffices hker : LinearMap.ker π = ⨆ a, LinearMap.range (G a) from
    hker ▸ Submodule.fg_iSup _ fun a ↦ Module.Finite.iff_fg.1 (Module.Finite.range (G a))
  refine le_antisymm (fun k hk ↦ ?_) (iSup_le fun a ↦ ?_)
  · refine Submodule.mem_of_span_eq_top_of_smul_pow_mem
      ((⨆ a, LinearMap.range (G a)).restrictScalars A) (t : Set A) ht k fun a ↦ ?_
    obtain ⟨m, hm⟩ := hK (c a) k hk
    refine ⟨m + N (c a), ?_⟩
    have : a.val ^ (m + N (c a)) • k = a.val ^ m • G a k := by
      rw [hG, smul_sub, show a.val ^ m • E (c a) k = 0 from hm, sub_zero, smul_smul, pow_add]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem a ⟨k, rfl⟩)
  · rintro _ ⟨x, rfl⟩
    have : π (E (c a) x) = a.val ^ N (c a) • π x := LinearMap.congr_fun (hE (c a)) x
    rw [LinearMap.mem_ker, hG, map_sub, this, LinearMap.map_smul_of_tower, sub_self]

/-- **Projectivity over an algebra is local on the base.** Let `B` be an algebra over a commutative
ring `A`, not necessarily commutative, and let `s ⊆ A` generate the unit ideal. A finitely
generated `B`-module `P` is projective if its localization at each `a ∈ s` is projective over the
localization of `B` at `a`. -/
theorem projective_of_isLocalized_span [Module.Finite B P] (s : Set A) (hs : Ideal.span s = ⊤)
    {B' P' : s → Type*} [∀ a, Ring (B' a)] [∀ a, Algebra A (B' a)] [∀ a, AddCommGroup (P' a)]
    [∀ a, Module A (P' a)] [∀ a, Module (B' a) (P' a)] [∀ a, IsScalarTower A (B' a) (P' a)]
    (φ : ∀ a, B →ₐ[A] B' a) (g : ∀ a, P →ₗ[A] P' a)
    [∀ a : s, IsLocalizedModule.Away a.val (φ a).toLinearMap]
    [∀ a : s, IsLocalizedModule.Away a.val (g a)]
    (hg : ∀ a b p, g a (b • p) = φ a b • g a p) [∀ a, Module.Projective (B' a) (P' a)] :
    Module.Projective B P := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' B P
  choose E N hE hK using fun a : s ↦
    exists_comp_eq_pow_smul_of_projective hπ a.val (φ a) (g a) (hg a)
  have hE' (a : s) (x : Fin n → B) : π (E a x) = a.val ^ N a • π x := LinearMap.congr_fun (hE a) x
  have hfg := fg_ker_of_comp_eq_pow_smul s hs hE hK
  -- So a power of `a` times `E a` kills the kernel, and descends to a map `h : P → Bⁿ`.
  have key (a : s) : ∃ m : ℕ, ∃ h : P →ₗ[B] (Fin n → B), π ∘ₗ h = a.val ^ m • LinearMap.id := by
    obtain ⟨T, hT⟩ := hfg
    choose! m hm using hK a
    have hle : LinearMap.ker π ≤ LinearMap.ker (a.val ^ T.sup m • E a) := by
      rw [← hT, Submodule.span_le]
      intro k hk
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.smul_apply,
        ← Nat.sub_add_cancel (Finset.le_sup (f := m) hk), pow_add, mul_smul,
        hm k (hT ▸ Submodule.subset_span hk), smul_zero]
    refine ⟨T.sup m + N a, (LinearMap.ker π).liftQ _ hle ∘ₗ
      (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, LinearMap.ext fun p ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hπ p
    have hx : (π.quotKerEquivOfSurjective hπ).symm (π x) = Submodule.Quotient.mk x :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx, Submodule.liftQ_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.map_smul_of_tower, hE', smul_smul,
      pow_add]
  have hid : LinearMap.id ∈ (LinearMap.range (LinearMap.compRight A π : (P →ₗ[B] _) →ₗ[A] _)) :=
    Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hs _ fun a ↦
      let ⟨m, h, hh⟩ := key a
      ⟨m, h, hh⟩
  obtain ⟨σ, hσ⟩ := hid
  exact .of_split σ π hσ

end Module
