/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.WittVector.Truncated
public import TauCeti.LinearAlgebra.Pi.Staircase

/-!
# Checks for the staircase lemma

* The statement in the indexing of Hesselholt and Nikolaus, with `cᵥ : Aᵥ → Bᵥ` for `v ≥ 1`,
  `φᵥ : Aᵥ → Bᵥ₊₁`, and a bound `s ≥ 0`: the kernel is `Aₛ₋₁` if `s ≥ 1` and `A₀` if `s = 0`.
* The application to a long exact sequence `∏ᵥ B_{q+1,v} → T_q → ∏ᵥ A_{q,v} → ∏ᵥ B_{q,v}`: the group
  `T_q` is one of the `A_{q,v}`, and `T_q = 0` for odd `q` if `A_{q,v} = 0` for odd `q`.
* The staircase with `s = 2` of truncated Witt vectors: `A₀, A₁, A₂, A₃, … = W₁, W₂, W₂, W₃, …` and
  `B₁, B₂, … = W₁, W₂, …`, with `φ₀`, `φ₁` and all `cᵥ` for `v ≥ 2` the identity. The kernel is
  `A₁ = W₂(k)`, whatever the other maps are.
* The case `s = 0` with `Aᵥ = Bᵥ = ℤ/pᵛ` and `cᵥ` the identity: the map `δ` is bijective.
* The hypotheses are needed: if `Aᵥ = Bᵥ = ℤ/p` and all maps are zero, `δ` is not surjective, and
  the projections from its kernel to the `Aₖ` are not injective.
-/

public section

open Function LinearMap

namespace TauCeti.StaircaseExamples

/-! ### The indexing of the sources -/

section Indexing

variable {A B : ℕ → Type*} [∀ v, AddCommGroup (A v)] [∀ v, AddCommGroup (B v)]
  (φ : ∀ v, A v →+ B (v + 1)) (c : ∀ v, A v →+ B v) (s : ℕ)

/-- The map `δ(x)ᵥ = φᵥ₋₁(xᵥ₋₁) - cᵥ(xᵥ)`, for `v ≥ 1`. -/
abbrev delta : (∀ v, A v) →ₗ[ℤ] ∀ v, B (v + 1) :=
  staircaseMap (B := fun v ↦ B (v + 1)) (fun v ↦ (φ v).toIntLinearMap)
    fun v ↦ (c (v + 1)).toIntLinearMap

variable {φ c s} (hφ : ∀ v < s, Bijective (φ v)) (hc : ∀ v, max s 1 ≤ v → Bijective (c v))
include hφ hc

example : Surjective (delta φ c) :=
  staircaseMap_surjective (k := s) (fun v hv ↦ (hφ v hv).surjective)
    fun v _ ↦ (hc (v + 1) (by lia)).surjective

example (hs : 1 ≤ s) : ∃ e : ker (delta φ c) ≃+ A (s - 1), ∀ x, e x = (x : ∀ v, A v) (s - 1) :=
  ⟨(kerStaircaseMapEquiv (k := s - 1) (fun v _ ↦ hφ v (by lia))
    fun v _ ↦ hc (v + 1) (by lia)).toAddEquiv, kerStaircaseMapEquiv_apply _ _⟩

example (hs : s = 0) : ∃ e : ker (delta φ c) ≃+ A 0, ∀ x, e x = (x : ∀ v, A v) 0 :=
  ⟨(kerStaircaseMapEquiv (k := 0) (fun v _ ↦ hφ v (by lia))
    fun v _ ↦ hc (v + 1) (by lia)).toAddEquiv, kerStaircaseMapEquiv_apply _ _⟩

end Indexing

/-! ### Long exact sequences with homotopy in one parity -/

section LongExact

variable {A B : ℤ → ℕ → Type*} {T : ℤ → Type*} [∀ q v, AddCommGroup (A q v)]
  [∀ q v, AddCommGroup (B q v)] [∀ q, AddCommGroup (T q)]
  {φ : ∀ q v, A q v →ₗ[ℤ] B q v} {c : ∀ q v, A q (v + 1) →ₗ[ℤ] B q v}
  {d : ∀ q, (∀ v, B (q + 1) v) →ₗ[ℤ] T q} {i : ∀ q, T q →ₗ[ℤ] ∀ v, A q v} {k : ℤ → ℕ}
  (hφ : ∀ q, ∀ v < k q, Bijective (φ q v)) (hc : ∀ q v, k q ≤ v → Bijective (c q v))
  (h₁ : ∀ q, Exact (staircaseMap (φ (q + 1)) (c (q + 1))) (d q)) (h₂ : ∀ q, Exact (d q) (i q))
include hφ hc h₁ h₂

example (h₃ : ∀ q, Exact (i q) (staircaseMap (φ q) (c q))) (q : ℤ) :
    Nonempty (T q ≃+ A q (k q)) :=
  ⟨(staircaseEquivOfExact (hφ q) (hc q) (injective_of_exact_staircaseMap
    (fun v hv ↦ (hφ (q + 1) v hv).surjective) (fun v hv ↦ (hc (q + 1) v hv).surjective)
    (h₁ q) (h₂ q)) (h₃ q)).toAddEquiv⟩

example (hA : ∀ q, Odd q → ∀ v, Subsingleton (A q v)) (q : ℤ) (hq : Odd q) :
    Subsingleton (T q) :=
  have := hA q hq
  (injective_of_exact_staircaseMap (fun v hv ↦ (hφ (q + 1) v hv).surjective)
    (fun v hv ↦ (hc (q + 1) v hv).surjective) (h₁ q) (h₂ q)).subsingleton

end LongExact

/-! ### Truncated Witt vectors -/

section Witt

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]

/-- The length of the Witt vectors in the `v`-th column: `1, 2, 2, 3, 4, …`. -/
abbrev len : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | v + 2 => v + 2

/-- The maps `φᵥ : Aᵥ → Bᵥ₊₁`: the identity for `v < 2`, and arbitrary maps for `v ≥ 2`. -/
noncomputable abbrev wittφ
    (g : ∀ v, TruncatedWittVector p (v + 2) k →+ TruncatedWittVector p (v + 3) k) :
    ∀ v, TruncatedWittVector p (len v) k →ₗ[ℤ] TruncatedWittVector p (v + 1) k
  | 0 => .id
  | 1 => .id
  | v + 2 => (g v).toIntLinearMap

/-- The maps `cᵥ : Aᵥ → Bᵥ` for `v ≥ 1`: the identity for `v ≥ 2`, and any map for `v = 1`. -/
noncomputable abbrev wittC (r : TruncatedWittVector p 2 k →+ TruncatedWittVector p 1 k) :
    ∀ v, TruncatedWittVector p (len (v + 1)) k →ₗ[ℤ] TruncatedWittVector p (v + 1) k
  | 0 => r.toIntLinearMap
  | _ + 1 => .id

noncomputable example
    (g : ∀ v, TruncatedWittVector p (v + 2) k →+ TruncatedWittVector p (v + 3) k)
    (r : TruncatedWittVector p 2 k →+ TruncatedWittVector p 1 k) :
    ker (staircaseMap (wittφ p k g) (wittC p k r)) ≃+ TruncatedWittVector p 2 k :=
  (kerStaircaseMapEquiv (k := 1)
    (fun | 0, _ => bijective_id)
    (fun | _ + 1, _ => bijective_id)).toAddEquiv

end Witt

/-! ### The case `s = 0` -/

example (p : ℕ) (φ : ∀ v, ZMod (p ^ v) →+ ZMod (p ^ (v + 1))) :
    Bijective (staircaseMap (A := fun v ↦ ZMod (p ^ v)) (fun v ↦ (φ v).toIntLinearMap)
      fun _ ↦ .id) := by
  refine ⟨fun x y h ↦ ?_, staircaseMap_surjective (k := 0) (by simp) fun _ _ ↦ surjective_id⟩
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  exact eq_of_staircaseMap_eq (k := 0) (by simp) (fun _ _ ↦ injective_id) h (Subsingleton.elim _ _)

/-! ### Zero maps -/

section Zero

variable (p : ℕ) [Fact p.Prime]

/-- The map `δ` of the staircase of zero maps between copies of `ℤ/p`. -/
abbrev zeroDelta : (ℕ → ZMod p) →ₗ[ℤ] (ℕ → ZMod p) :=
  staircaseMap (fun _ ↦ 0) fun _ ↦ 0

example : ¬ Surjective (zeroDelta p) := fun h ↦ by
  obtain ⟨x, hx⟩ := h 1
  simpa using congrFun hx 0

example (k : ℕ) : ¬ Injective fun x : ker (zeroDelta p) ↦ (x : ℕ → ZMod p) k := fun h ↦ by
  have := @h ⟨Pi.single (k + 1) 1, by ext; simp⟩ 0 (by simp)
  simpa using congrFun (congrArg Subtype.val this) (k + 1)

end Zero

end TauCeti.StaircaseExamples
