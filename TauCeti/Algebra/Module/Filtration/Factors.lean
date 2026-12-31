/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.Fintype.BigOperators
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Finite filtrations with prescribed factors

Let `V i`, for `i : ι`, be modules over a ring `A`. A submodule `N` of an `A`-module has a
filtration with factors `s`, for a multiset `s` of indices, if there is a finite chain of
submodules `0 = F 0 ≤ F 1 ≤ ⋯ ≤ F n = N` with quotients `F (j + 1) / F j ≃ V (μ j)` such that `s`
consists of the `μ j`, counted with multiplicity. For instance, the standard filtrations of
highest weight theory are those whose factors are Verma modules.

For a module `M` itself, take the submodule `⊤` of `M`. The factors need not be determined by `N`:
`0 ≤ ℤ` is a filtration of `ℤ` with the factor `ℤ`, and `0 ≤ 2ℤ ≤ ℤ` is one with the factors `ℤ` and
`ℤ / 2`.

## Main definitions

* `Submodule.HasFiltrationFactors`: the submodule `N` has a filtration with factors `s`. The
  definition is inductive: each step adds one factor at the top.

## Main results

* `Submodule.hasFiltrationFactors_iff_exists_chain`: the definition in terms of chains.
* `Submodule.hasFiltrationFactors_zero_iff`, `Submodule.hasFiltrationFactors_singleton_iff` and
  `Submodule.hasFiltrationFactors_top_singleton_iff`: filtrations with no factor and with one.
* `Submodule.HasFiltrationFactors.map`, `Submodule.HasFiltrationFactors.comap` and
  `LinearEquiv.hasFiltrationFactors_top_iff`: images under injective maps, preimages under
  surjective maps, and invariance under linear equivalences.
* `Submodule.HasFiltrationFactors.add_of_exact`: in a short exact sequence, the factors of the two
  ends are together the factors of a filtration of the middle term.
* `Submodule.HasFiltrationFactors.prod` and `Submodule.HasFiltrationFactors.pi`: filtrations of the
  summands give a filtration of the finite direct sum with the combined factors.
* `Submodule.smul_eq_zero_of_mem_mul_of_subquotient_equiv` and
  `Submodule.HasFiltrationFactors.smul_eq_zero_of_mem_prod`: products of ideals killing the factors
  kill the filtered module, for one step and for the whole filtration.
-/

public section

namespace Submodule

variable {A : Type*} [Ring A] {ι : Type*} (V : ι → Type*) [∀ i, AddCommGroup (V i)]
  [∀ i, Module A (V i)]

/-- `N.HasFiltrationFactors V s` means that the submodule `N` has a finite filtration with factors
the modules `V i` for `i` in the multiset `s`, counted with multiplicity: a chain of submodules from
`0` to `N` whose successive quotients are isomorphic to these modules, in some order. See
`Submodule.hasFiltrationFactors_iff_exists_chain` for the chain. -/
inductive HasFiltrationFactors {M : Type*} [AddCommGroup M] [Module A M] :
    Submodule A M → Multiset ι → Prop
  /-- The zero submodule has the filtration without factors. -/
  | bot : HasFiltrationFactors ⊥ 0
  /-- A filtration of `P` extends by one step to every `Q ≥ P` with `Q / P ≃ V i`. -/
  | step {P Q : Submodule A M} {s : Multiset ι} {i : ι} (hP : HasFiltrationFactors P s)
      (hPQ : P ≤ Q) (e : Q.Subquotient P ≃ₗ[A] V i) : HasFiltrationFactors Q (i ::ₘ s)

variable {V} {M M' M'' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  [AddCommGroup M''] [Module A M''] {N : Submodule A M} {s t : Multiset ι}

/-- Only the zero submodule has a filtration without factors. -/
@[simp]
theorem hasFiltrationFactors_zero_iff : N.HasFiltrationFactors V 0 ↔ N = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .bot⟩
  generalize hs : (0 : Multiset ι) = s at h
  cases h with
  | bot => rfl
  | step => exact absurd hs (Multiset.zero_ne_cons)

/-- A submodule has a filtration with the single factor `V i` if and only if it is isomorphic to
`V i`. -/
@[simp]
theorem hasFiltrationFactors_singleton_iff {i : ι} :
    N.HasFiltrationFactors V {i} ↔ Nonempty (N ≃ₗ[A] V i) := by
  have e₀ : N.Subquotient (⊥ : Submodule A M) ≃ₗ[A] N :=
    quotEquivOfEqBot _ (by simp)
  constructor
  · intro h
    generalize hs : ({i} : Multiset ι) = s at h
    cases h with
    | bot => simp at hs
    | step hP _ e =>
      rw [Multiset.singleton_eq_cons_iff] at hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain rfl := hasFiltrationFactors_zero_iff.mp hP
      exact ⟨e₀.symm.trans e⟩
  · rintro ⟨e⟩
    exact .step .bot bot_le (e₀.trans e)

/-- A module has a filtration with the single factor `V i` if and only if it is isomorphic to
`V i`. -/
theorem hasFiltrationFactors_top_singleton_iff {i : ι} :
    (⊤ : Submodule A M).HasFiltrationFactors V {i} ↔ Nonempty (M ≃ₗ[A] V i) :=
  hasFiltrationFactors_singleton_iff.trans
    ⟨fun ⟨e⟩ ↦ ⟨topEquiv.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨topEquiv.trans e⟩⟩

/-- The image of a submodule under an injective linear map has filtrations with the same
factors. -/
theorem HasFiltrationFactors.map (h : N.HasFiltrationFactors V s) {f : M →ₗ[A] M'}
    (hf : Function.Injective f) : (N.map f).HasFiltrationFactors V s := by
  induction h with
  | bot => rw [map_bot]; exact .bot
  | step _ hPQ e ih =>
    exact .step ih (map_mono hPQ) ((f.mapSubquotientEquivOfInjective hf _ _).trans e)

/-- If a submodule has a filtration with factors `s`, and the kernel of a surjective linear map has
one with factors `t`, then the preimage of the submodule has one with factors `s + t`. -/
theorem HasFiltrationFactors.comap {N : Submodule A M'} (h : N.HasFiltrationFactors V s)
    {f : M →ₗ[A] M'} (hf : Function.Surjective f)
    (hker : (LinearMap.ker f).HasFiltrationFactors V t) :
    (N.comap f).HasFiltrationFactors V (s + t) := by
  induction h with
  | bot => rwa [comap_bot, zero_add]
  | step _ hPQ e ih =>
    rw [Multiset.cons_add]
    exact .step ih (comap_mono hPQ) ((f.comapSubquotientEquivOfSurjective hf _ _).trans e)

/-- Linearly equivalent modules have filtrations with the same factors. -/
theorem _root_.LinearEquiv.hasFiltrationFactors_top_iff (e : M ≃ₗ[A] M') :
    (⊤ : Submodule A M).HasFiltrationFactors V s ↔
      (⊤ : Submodule A M').HasFiltrationFactors V s :=
  ⟨fun h ↦ by simpa using h.map e.injective, fun h ↦ by simpa using h.map e.symm.injective⟩

/-- In a short exact sequence `0 → M' → M → M'' → 0`, filtrations of `M'` with factors `s` and of
`M''` with factors `t` give a filtration of `M` with factors `s + t`. -/
theorem HasFiltrationFactors.add_of_exact {f : M' →ₗ[A] M} {g : M →ₗ[A] M''}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hs : (⊤ : Submodule A M').HasFiltrationFactors V s)
    (ht : (⊤ : Submodule A M'').HasFiltrationFactors V t) :
    (⊤ : Submodule A M).HasFiltrationFactors V (s + t) := by
  rw [← comap_top g, add_comm]
  refine ht.comap hg ?_
  rw [hfg.linearMap_ker_eq, ← map_top]
  exact hs.map hf

/-- Filtrations of `M` with factors `s` and of `M'` with factors `t` give a filtration of `M × M'`
with factors `s + t`. -/
theorem HasFiltrationFactors.prod (hs : (⊤ : Submodule A M).HasFiltrationFactors V s)
    (ht : (⊤ : Submodule A M').HasFiltrationFactors V t) :
    (⊤ : Submodule A (M × M')).HasFiltrationFactors V (s + t) :=
  .add_of_exact LinearMap.inl_injective LinearMap.snd_surjective .inl_snd hs ht

/-- For a finite family of modules `M k` with filtrations with factors `s k`, the product of the
`M k` has a filtration with factors `∑ k, s k`. -/
theorem HasFiltrationFactors.pi {κ : Type*} [Fintype κ] {M : κ → Type*} [∀ k, AddCommGroup (M k)]
    [∀ k, Module A (M k)] {s : κ → Multiset ι}
    (h : ∀ k, (⊤ : Submodule A (M k)).HasFiltrationFactors V (s k)) :
    (⊤ : Submodule A (∀ k, M k)).HasFiltrationFactors V (∑ k, s k) := by
  refine Fintype.induction_empty_option (P := fun κ _ ↦ ∀ (M : κ → Type _)
    [∀ k, AddCommGroup (M k)] [∀ k, Module A (M k)] (s : κ → Multiset ι),
      (∀ k, (⊤ : Submodule A (M k)).HasFiltrationFactors V (s k)) →
        (⊤ : Submodule A (∀ k, M k)).HasFiltrationFactors V (∑ k, s k)) ?_ ?_ ?_ κ M s h
  · intro α β _ e ih M _ _ s h
    let _ := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp s]
    exact (LinearEquiv.piCongrLeft A M e).hasFiltrationFactors_top_iff.mp
      (ih (fun a ↦ M (e a)) (fun a ↦ s (e a)) fun a ↦ h (e a))
  · intro M _ _ s _
    rw [Fintype.sum_empty, hasFiltrationFactors_zero_iff]
    exact Subsingleton.elim _ _
  · intro α _ ih M _ _ s h
    rw [Fintype.sum_option]
    exact (LinearEquiv.piOptionEquivProd A).symm.hasFiltrationFactors_top_iff.mp
      ((h none).prod (ih (fun a ↦ M (some a)) (fun a ↦ s (some a)) fun a ↦ h (some a)))

/-- A submodule `N` has a filtration with factors `s` if and only if there is a chain of submodules
`0 = F 0 ≤ F 1 ≤ ⋯ ≤ F n = N` with `F (j + 1) / F j ≃ V (μ j)` for every `j`, where `s` consists of
the `μ j`, counted with multiplicity. -/
theorem hasFiltrationFactors_iff_exists_chain :
    N.HasFiltrationFactors V s ↔
      ∃ (n : ℕ) (F : Fin (n + 1) → Submodule A M) (μ : Fin n → ι), F 0 = ⊥ ∧ F (Fin.last n) = N ∧
        (∀ j, F j.castSucc ≤ F j.succ ∧
          Nonempty ((F j.succ).Subquotient (F j.castSucc) ≃ₗ[A] V (μ j))) ∧
        Finset.univ.val.map μ = s := by
  have hsnoc {n : ℕ} (μ : Fin n → ι) (i : ι) :
      Finset.univ.val.map (Fin.snoc μ i : Fin (n + 1) → ι) = i ::ₘ Finset.univ.val.map μ := by
    simp [Fin.univ_castSuccEmb, Function.comp_def]
  constructor
  · intro h
    induction h with
    | bot => exact ⟨0, fun _ ↦ ⊥, Fin.elim0, rfl, rfl, fun j ↦ j.elim0, rfl⟩
    | @step P Q s i _ hPQ e ih =>
      obtain ⟨n, F, μ, h₀, hₙ, hF, rfl⟩ := ih
      refine ⟨n + 1, Fin.snoc F Q, Fin.snoc μ i, ?_, Fin.snoc_last _ _, fun j ↦ ?_, hsnoc μ i⟩
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h₀]
      · refine j.lastCases ?_ fun j ↦ ?_
        · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.snoc_last, hₙ]
          exact ⟨hPQ, ⟨e⟩⟩
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hF j
  · rintro ⟨n, F, μ, h₀, rfl, hF, rfl⟩
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      obtain ⟨hle, ⟨e⟩⟩ := hF (Fin.last n)
      have h := ih (fun j ↦ F j.castSucc) (Fin.init μ) h₀ fun j ↦ hF j.castSucc
      rw [← Fin.snoc_init_self μ, hsnoc]
      exact h.step hle e

section AnnihilatorEquiv

variable {S : Type*} [Semiring S] [SMul S A] [Module S M] [IsScalarTower S A M]
  {W : Type*} [AddCommGroup W] [Module A W] [Module S W] [IsScalarTower S A W]
  {P Q : Submodule A M}

/-- If `Q / P ≃ W`, then a scalar killing `W` maps `Q` into `P`. -/
theorem smul_mem_of_subquotient_equiv (e : Q.Subquotient P ≃ₗ[A] W) {a : S}
    (ha : a ∈ Module.annihilator S W) {x : M} (hx : x ∈ Q) : a • x ∈ P := by
  rw [← (e.restrictScalars S).annihilator_eq, annihilator_subquotient, mem_colon] at ha
  exact ha x hx

/-- If `Q / P ≃ W`, the ideal `J` kills `P` and the ideal `I` kills `W`, then `J * I` kills `Q`. -/
theorem smul_eq_zero_of_mem_mul_of_subquotient_equiv (e : Q.Subquotient P ≃ₗ[A] W) {I J : Ideal S}
    (hJ : ∀ a ∈ J, ∀ x ∈ P, a • x = 0) (hI : I ≤ Module.annihilator S W) {a : S} (ha : a ∈ J * I)
    {x : M} (hx : x ∈ Q) : a • x = 0 := by
  induction ha using Submodule.smul_induction_on' with
  | smul a ha b hb =>
    rw [smul_eq_mul, mul_smul, hJ a ha _ (smul_mem_of_subquotient_equiv e (hI hb) hx)]
  | add a _ b _ ha hb => rw [add_smul, ha, hb, add_zero]

end AnnihilatorEquiv

section Annihilator

variable {Z : Type*} [CommRing Z] [SMul Z A] [Module Z M] [IsScalarTower Z A M]
  [∀ i, Module Z (V i)] [∀ i, IsScalarTower Z A (V i)]

/-- **A module with a finite filtration is killed by the product of annihilators of its
factors.** Let `N` have a filtration with factors `V i`, `i ∈ s`, and let `I i` be an ideal of `Z`
killing `V i`. Then the product of the `I i`, over `i ∈ s` counted with multiplicity, kills `N`. -/
theorem HasFiltrationFactors.smul_eq_zero_of_mem_prod
    (hN : N.HasFiltrationFactors V s) {I : ι → Ideal Z}
    (hI : ∀ i ∈ s, I i ≤ Module.annihilator Z (V i)) {z : Z} (hz : z ∈ (s.map I).prod) {x : M}
    (hx : x ∈ N) : z • x = 0 := by
  induction hN generalizing z x with
  | bot => rw [(mem_bot A).mp hx, smul_zero]
  | @step P Q s i _ _ e ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm] at hz
    exact smul_eq_zero_of_mem_mul_of_subquotient_equiv e
      (fun _ ha _ hy ↦ ih (fun j hj ↦ hI j (Multiset.mem_cons_of_mem hj)) ha hy)
      (hI i (Multiset.mem_cons_self i s)) hz hx

end Annihilator

end Submodule
