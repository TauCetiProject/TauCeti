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
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Projectivity over an algebra is local on the base

Let `B` be an algebra, not necessarily commutative, over a commutative semiring `A`, and let `P` be
a finitely generated `B`-module. If elements `f` of `A` generate the unit ideal and each
localization `P_f` is projective over `B_f`, then `P` is projective over `B`. If `B = A` is a
commutative ring, finite generation of `P` also descends; see
`Module.finite_and_projective_of_isLocalized_span`.

Let `π : Bⁿ → P` be surjective. A section of the localization of `π` at `f` gives, after clearing
denominators, an endomorphism `E_f` of `Bⁿ` with `π ∘ E_f = f ^ N • π` such that, if `π x = π y`,
then `E_f x` and `E_f y` agree after multiplication by a power of `f`. This power can be chosen
independently of `x` and `y`. Finitely many elements `g` among the `f` generate the unit ideal, and
`π (E_g e) = π (g ^ N • e)` for `e` in the standard basis of `Bⁿ`. So there is one power `f ^ M`
with `f ^ M • E_f (E_g x) = g ^ N • f ^ M • E_f x` for all these `g` and all `x`. If `π x = π y`, it
follows that `f ^ M • E_f x` and `f ^ M • E_f y` agree after multiplication by a power of each `g`,
hence are equal. Therefore `f ^ M • E_f` descends to a map `P → Bⁿ` that splits `π` up to a power
of `f`. These maps combine to a section of `π`.

## Main results

* `Module.projective_of_isLocalized_span`: projectivity of a finitely generated module over an
  `A`-algebra can be checked on a cover of `Spec A` by principal opens.
-/

public section

namespace Module

variable {A B P : Type*} [CommSemiring A] [Semiring B] [Algebra A B] [AddCommMonoid P] [Module A P]
  [Module B P]

/-- A section of the localization at `a` of a linear map `π : Bⁿ → P` gives, after clearing
denominators, an endomorphism `E` of `Bⁿ` that lifts a power of `a` along `π`, and that factors
through `π` up to powers of `a`. -/
private theorem exists_comp_eq_pow_smul_of_projective [IsScalarTower A B P] {n : ℕ}
    {π : (Fin n → B) →ₗ[B] P} (hπ : Function.Surjective π) (a : A) {B' P' : Type*}
    [Semiring B'] [Algebra A B'] [AddCommMonoid P'] [Module A P'] [Module B' P']
    [IsScalarTower A B' P'] (φ : B →ₐ[A] B') (g : P →ₗ[A] P')
    [IsLocalizedModule.Away a φ.toLinearMap] [IsLocalizedModule.Away a g]
    (hg : ∀ b p, g (b • p) = φ b • g p) [Module.Projective B' P'] :
    ∃ (E : (Fin n → B) →ₗ[B] (Fin n → B)) (N : ℕ), π ∘ₗ E = a ^ N • π ∧
      ∀ x y, π x = π y → ∃ m : ℕ, a ^ m • E x = a ^ m • E y := by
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
    simp only [Submonoid.smul_def, Module.algebraMap_end_apply] at hp hy
    exact ⟨y • ψ x, by rw [map_smul, hπ', ← hp, smul_comm, ← smul_assoc, hy, one_smul]⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π' LinearMap.id hsurj
  -- Lift the values of `σ` on the generators to `Bⁿ`, up to a power of `a`.
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := IsLocalizedModule.exist_integer_multiples_of_finite (.powers a) ψ
    fun i ↦ σ (g (v i))
  choose w hw using hN
  simp only at hw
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
    simp only [Submonoid.smul_def] at h
    exact ⟨m, fun i ↦ by simpa only [Pi.smul_apply] using congrFun h i⟩
  refine ⟨a ^ L • E, L + N, LinearMap.ext fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower, E,
      Fintype.linearCombination_apply, map_sum, map_smul, hv x, Finset.smul_sum, pow_add, mul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm _ (x i), hL, smul_comm (a ^ N) (x i), smul_comm (a ^ L) (x i)]
  · obtain ⟨⟨_, m, rfl⟩, h⟩ := (IsLocalizedModule.eq_iff_exists (.powers a) ψ).1
      (show ψ (E x) = ψ (E y) by rw [hE, hE, hxy])
    simp only [Submonoid.smul_def] at h
    exact ⟨m, by rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_comm, h, smul_comm]⟩

/-- Let `s ⊆ A` generate the unit ideal. If every `a ∈ s` has an endomorphism `E a` of `Bⁿ` as in
`exists_comp_eq_pow_smul_of_projective`, then a single power of `a` times `E a` factors
through `π`. -/
private theorem exists_forall_pow_smul_eq [IsScalarTower A B P] {n : ℕ} {π : (Fin n → B) →ₗ[B] P}
    (s : Set A) (hs : Ideal.span s = ⊤) {E : s → (Fin n → B) →ₗ[B] (Fin n → B)} {N : s → ℕ}
    (hE : ∀ a, π ∘ₗ E a = a.val ^ N a • π)
    (hK : ∀ a x y, π x = π y → ∃ m : ℕ, a.val ^ m • E a x = a.val ^ m • E a y) (a : s) :
    ∃ m : ℕ, ∀ x y, π x = π y → a.val ^ m • E a x = a.val ^ m • E a y := by
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).1 hs
  let c (b : t) : s := ⟨b.val, hts b.property⟩
  -- `E b x` and `b ^ N b • x` have the same image in `P`. Take `m` for `x` in the standard basis.
  choose m hm using fun (i : t × Fin n) ↦ hK a (E (c i.1) (Pi.single i.2 1))
    (i.1.val ^ N (c i.1) • Pi.single i.2 1)
    (by rw [LinearMap.map_smul_of_tower]; exact LinearMap.congr_fun (hE (c i.1)) _)
  let M := Finset.univ.sup m
  have hM (b : t) : (a.val ^ M • E a) ∘ₗ E (c b) = b.val ^ N (c b) • a.val ^ M • E a := by
    refine LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_
    have h := congrArg (a.val ^ (M - m (b, i)) • ·) (hm (b, i))
    have hle : m (b, i) ≤ M := Finset.le_sup (Finset.mem_univ (b, i))
    simp only [← mul_smul, ← pow_add, Nat.sub_add_cancel hle] at h
    simpa [LinearMap.map_smul_of_tower, smul_comm (b.val ^ N (c b))] using h
  refine ⟨M, fun x y hxy ↦ ?_⟩
  -- The elements `d` of `A` with `d • a ^ M • E a x = d • a ^ M • E a y` form the unit ideal.
  have h1 : (1 : A) ∈ Module.eqIdeal A (a.val ^ M • E a x) (a.val ^ M • E a y) := by
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ (t : Set A) ht 1 fun b ↦ ?_
    obtain ⟨k, hk⟩ := hK (c b) x y hxy
    have hMb (z : Fin n → B) : b.val ^ (k + N (c b)) • a.val ^ M • E a z =
        a.val ^ M • E a (b.val ^ k • E (c b) z) := by
      rw [pow_add, mul_smul, LinearMap.map_smul_of_tower, smul_comm (a.val ^ M)]
      exact congrArg (b.val ^ k • ·) (LinearMap.congr_fun (hM b) z).symm
    refine ⟨k + N (c b), ?_⟩
    rw [smul_eq_mul, mul_one]
    exact (hMb x).trans ((congrArg (a.val ^ M • E a ·) hk).trans (hMb y).symm)
  simpa [Module.eqIdeal] using h1

/-- **Projectivity over an algebra is local on the base.** Let `B` be an algebra over a commutative
semiring `A`, not necessarily commutative, and let `s ⊆ A` generate the unit ideal. A finitely
generated `B`-module `P` is projective if its localization at each `a ∈ s` is projective over the
localization of `B` at `a`. -/
theorem projective_of_isLocalized_span [Module.Finite B P] (s : Set A) (hs : Ideal.span s = ⊤)
    {B' P' : s → Type*} [∀ a, Semiring (B' a)] [∀ a, Algebra A (B' a)] [∀ a, AddCommMonoid (P' a)]
    [∀ a, Module A (P' a)] [∀ a, Module (B' a) (P' a)] [∀ a, IsScalarTower A (B' a) (P' a)]
    (φ : ∀ a, B →ₐ[A] B' a) (g : ∀ a, P →ₗ[A] P' a)
    [∀ a : s, IsLocalizedModule.Away a.val (φ a).toLinearMap]
    [∀ a : s, IsLocalizedModule.Away a.val (g a)]
    (hg : ∀ a b p, g a (b • p) = φ a b • g a p) [∀ a, Module.Projective (B' a) (P' a)] :
    Module.Projective B P := by
  -- `A` acts on `P` through `B`, since it acts on each `P' a` through `B' a`.
  have : IsScalarTower A B P := .of_algebraMap_smul fun c p ↦
    Module.eq_of_isLocalized_span s hs P' g _ _ fun a ↦ by
      rw [hg, AlgHom.commutes, algebraMap_smul, map_smul]
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' B P
  choose E N hE hK using fun a : s ↦
    exists_comp_eq_pow_smul_of_projective hπ a.val (φ a) (g a) (hg a)
  choose m hm using exists_forall_pow_smul_eq s hs hE hK
  -- So `a ^ m a • E a` descends to a map `h : P → Bⁿ`.
  have key (a : s) : ∃ h : P →ₗ[B] (Fin n → B), π ∘ₗ h = a.val ^ (m a + N a) • LinearMap.id := by
    have hr := Function.rightInverse_surjInv hπ
    let F : (Fin n → B) →ₗ[B] (Fin n → B) := a.val ^ m a • E a
    have hF {x y} (h : π x = π y) : F x = F y := hm a x y h
    refine ⟨{ toFun p := F (Function.surjInv hπ p)
              map_add' p q := by rw [← map_add]; exact hF (by rw [map_add, hr, hr, hr])
              map_smul' b p := by
                rw [RingHom.id_apply, ← map_smul]; exact hF (by rw [map_smul, hr, hr]) },
      LinearMap.ext fun p ↦ ?_⟩
    have := LinearMap.congr_fun (hE a) (Function.surjInv hπ p)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hr p] at this
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, F, LinearMap.smul_apply]
    rw [LinearMap.map_smul_of_tower, this, smul_smul, ← pow_add, LinearMap.id_apply]
  have hid : LinearMap.id ∈ LinearMap.range (LinearMap.compRight A π : (P →ₗ[B] _) →ₗ[A] _) :=
    Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hs _ fun a ↦
      let ⟨h, hh⟩ := key a
      ⟨m a + N a, h, hh⟩
  obtain ⟨σ, hσ⟩ := hid
  exact .of_split σ π hσ

end Module
