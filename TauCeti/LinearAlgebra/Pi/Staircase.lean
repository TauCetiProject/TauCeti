/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Exact

/-!
# The staircase lemma

Let `A₀, A₁, …` and `B₀, B₁, …` be modules with linear maps in the shape of a staircase

```text
A₀ --φ₀--> B₀ <--c₀-- A₁ --φ₁--> B₁ <--c₁-- A₂ --φ₂--> ⋯
```

and let `δ : ∏ Aᵥ → ∏ Bᵥ` be the difference of the two maps, `δ(x)ᵥ = φᵥ(xᵥ) - cᵥ(xᵥ₊₁)`. If for
some `k` the maps `φᵥ` with `v < k` and `cᵥ` with `v ≥ k` are isomorphisms, so that every arrow
pointing towards `Aₖ` is invertible, then `δ` is surjective, and the projection `x ↦ xₖ` is an
isomorphism from its kernel to `Aₖ`.

Topological cyclic homology is the fibre of `φ - can : TC⁻ → TP`. For the pointed monoid algebras
of coordinate axes, cusps and truncated polynomials, `TC⁻` and `TP` are products of pieces indexed
by the powers of `p`, which `can` preserves and the Frobenius `φ` shifts by one. In a fixed degree
`φ` is an isomorphism on the first few pieces and `can` on all later ones, so the lemma reads off
the homotopy groups of the fibre from the long exact sequence.

In the sources `cᵥ` is a map `Aᵥ → Bᵥ` for `v ≥ 1`, and `φᵥ` a map `Aᵥ → Bᵥ₊₁`; here `Bᵥ₊₁` and
`cᵥ₊₁` are renamed to `Bᵥ` and `cᵥ`. They assume that `φᵥ` is an isomorphism for `v < s` and
`cᵥ : Aᵥ → Bᵥ` for `v ≥ max(s, 1)`. This is the case `k = s - 1` if `s ≥ 1`, where the hypothesis
on `φₛ₋₁` is not needed, and the case `k = 0` if `s = 0`.

If `Aᵥ = Bᵥ` and `φᵥ = id`, then `δ` is the map whose kernel and cokernel are `lim` and `lim¹` of
the tower of the `cᵥ`; `TauCeti.seqTelescope` is this map for multiplication by scalars on a fixed
module.

## Main definitions

* `TauCeti.staircaseMap φ c`: the map `δ`.
* `TauCeti.kerStaircaseMapEquiv`: the projection `ker δ ≃ₗ Aₖ`.
* `TauCeti.staircaseEquivOfExact`: the same for a module `T` in an exact sequence
  `0 → T → ∏ Aᵥ → ∏ Bᵥ`.

## Main results

* `TauCeti.exists_staircaseMap_eq_and_apply_eq`: `δ(x) = b` has a solution with any given value of
  `xₖ`.
* `TauCeti.eq_of_staircaseMap_eq`: `x` is determined by `δ(x)` and `xₖ`.
* `TauCeti.staircaseMap_surjective`: `δ` is surjective.
* `TauCeti.injective_of_exact_staircaseMap`: if `∏ Aᵥ → ∏ Bᵥ → T → N` is exact, then `T → N` is
  injective.

## References

* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*,
  [arXiv:1903.08295](https://arxiv.org/abs/1903.08295), §2.
* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §5.
* N. Riggenbach, *K-theory of truncated polynomials*,
  [arXiv:2211.11110](https://arxiv.org/abs/2211.11110), proof of Theorem 6.4.
-/

public section

open Function LinearMap

namespace TauCeti

variable {R : Type*} [Semiring R] {A B : ℕ → Type*} [∀ v, AddCommMonoid (A v)]
  [∀ v, Module R (A v)] [∀ v, AddCommGroup (B v)] [∀ v, Module R (B v)]

/-- The difference `δ(x)ᵥ = φᵥ(xᵥ) - cᵥ(xᵥ₊₁)` of the two maps `∏ Aᵥ → ∏ Bᵥ` given by linear maps
`φᵥ : Aᵥ → Bᵥ` and `cᵥ : Aᵥ₊₁ → Bᵥ`. -/
def staircaseMap (φ : ∀ v, A v →ₗ[R] B v) (c : ∀ v, A (v + 1) →ₗ[R] B v) :
    (∀ v, A v) →ₗ[R] ∀ v, B v :=
  .pi fun v ↦ φ v ∘ₗ proj v - c v ∘ₗ proj (v + 1)

section

variable (φ : ∀ v, A v →ₗ[R] B v) (c : ∀ v, A (v + 1) →ₗ[R] B v)

@[simp]
lemma staircaseMap_apply (x : ∀ v, A v) (v : ℕ) :
    staircaseMap φ c x v = φ v (x v) - c v (x (v + 1)) :=
  (rfl)

/-- The kernel of `δ` consists of the families with `φᵥ(xᵥ) = cᵥ(xᵥ₊₁)` for all `v`. -/
lemma mem_ker_staircaseMap {x : ∀ v, A v} :
    x ∈ ker (staircaseMap φ c) ↔ ∀ v, φ v (x v) = c v (x (v + 1)) := by
  simp [funext_iff, sub_eq_zero]

end

variable {φ : ∀ v, A v →ₗ[R] B v} {c : ∀ v, A (v + 1) →ₗ[R] B v} {k : ℕ}

/-- If `φᵥ` is surjective for `v < k` and `cᵥ` for `v ≥ k`, then `δ(x) = b` has a solution with any
given value of `xₖ`. -/
theorem exists_staircaseMap_eq_and_apply_eq (hφ : ∀ v < k, Surjective (φ v))
    (hc : ∀ v, k ≤ v → Surjective (c v)) (b : ∀ v, B v) (a : A k) :
    ∃ x, staircaseMap φ c x = b ∧ x k = a := by
  induction k generalizing A B with
  | zero =>
    choose g hg using fun v ↦ hc v v.zero_le
    -- `x₀ = a` and `xᵥ₊₁` is a preimage of `φᵥ(xᵥ) - bᵥ` under `cᵥ`.
    exact ⟨Nat.rec a fun v y ↦ g v (φ v y - b v), by ext v; simp [hg], rfl⟩
  | succ k ih =>
    -- Solve the staircase without `A₀` and `B₀`, then choose `x₀` with `φ₀(x₀) = b₀ + c₀(x₁)`.
    obtain ⟨y, hy, rfl⟩ := ih (φ := fun v ↦ φ (v + 1)) (c := fun v ↦ c (v + 1))
      (fun v hv ↦ hφ _ (by lia)) (fun v hv ↦ hc _ (by lia)) (fun v ↦ b (v + 1)) a
    obtain ⟨z, hz⟩ := hφ 0 k.succ_pos (b 0 + c 0 (y 0))
    refine ⟨Nat.rec z fun v _ ↦ y v, ?_, rfl⟩
    ext (_ | v)
    · simp [hz]
    · simpa using congrFun hy v

/-- If `φᵥ` is injective for `v < k` and `cᵥ` for `v ≥ k`, then `x` is determined by `δ(x)` and
`xₖ`. -/
theorem eq_of_staircaseMap_eq (hφ : ∀ v < k, Injective (φ v))
    (hc : ∀ v, k ≤ v → Injective (c v)) {x y : ∀ v, A v}
    (h : staircaseMap φ c x = staircaseMap φ c y) (hk : x k = y k) : x = y := by
  have h (v : ℕ) : φ v (x v) - c v (x (v + 1)) = φ v (y v) - c v (y (v + 1)) := by
    simpa using congrFun h v
  ext v
  obtain hv | hv := le_total k v
  · induction v, hv using Nat.le_induction with
    | base => exact hk
    | succ v hv ih => exact hc v hv (by simpa [ih] using h v)
  · induction hv using Nat.decreasingInduction with
    | self => exact hk
    | of_succ v hv ih => exact hφ v hv (by simpa [ih] using h v)

/-- **The staircase lemma**, surjectivity: if `φᵥ` is surjective for `v < k` and `cᵥ` for `v ≥ k`,
then `δ` is surjective. -/
theorem staircaseMap_surjective (hφ : ∀ v < k, Surjective (φ v))
    (hc : ∀ v, k ≤ v → Surjective (c v)) : Surjective (staircaseMap φ c) := fun b ↦
  (exists_staircaseMap_eq_and_apply_eq hφ hc b 0).imp fun _ ↦ And.left

/-- **The staircase lemma**, kernel: if `φᵥ` is an isomorphism for `v < k` and `cᵥ` for `v ≥ k`,
then the projection `x ↦ xₖ` is an isomorphism from the kernel of `δ` to `Aₖ`. -/
noncomputable def kerStaircaseMapEquiv (hφ : ∀ v < k, Bijective (φ v))
    (hc : ∀ v, k ≤ v → Bijective (c v)) : ker (staircaseMap φ c) ≃ₗ[R] A k :=
  .ofBijective (proj k ∘ₗ (ker (staircaseMap φ c)).subtype) <| by
    refine ⟨fun x y h ↦ Subtype.ext ?_, fun a ↦ ?_⟩
    · exact eq_of_staircaseMap_eq (fun v hv ↦ (hφ v hv).injective) (fun v hv ↦ (hc v hv).injective)
        (x.property.trans y.property.symm) h
    · obtain ⟨x, hx, hk⟩ := exists_staircaseMap_eq_and_apply_eq (fun v hv ↦ (hφ v hv).surjective)
        (fun v hv ↦ (hc v hv).surjective) 0 a
      exact ⟨⟨x, hx⟩, hk⟩

section

variable (hφ : ∀ v < k, Bijective (φ v)) (hc : ∀ v, k ≤ v → Bijective (c v))

@[simp]
lemma kerStaircaseMapEquiv_apply (x : ker (staircaseMap φ c)) :
    kerStaircaseMapEquiv hφ hc x = (x : ∀ v, A v) k :=
  (rfl)

/-- The family in the kernel of `δ` which corresponds to `a ∈ Aₖ` has the value `a` at `k`. -/
@[simp]
lemma kerStaircaseMapEquiv_symm_apply_self (a : A k) :
    ((kerStaircaseMapEquiv hφ hc).symm a : ∀ v, A v) k = a :=
  (kerStaircaseMapEquiv hφ hc).apply_symm_apply a

/-- The values of the family in the kernel of `δ` which corresponds to `a ∈ Aₖ` satisfy
`φᵥ(xᵥ) = cᵥ(xᵥ₊₁)`. With `kerStaircaseMapEquiv_symm_apply_self` this determines them. -/
lemma map_kerStaircaseMapEquiv_symm_apply (a : A k) (v : ℕ) :
    φ v (((kerStaircaseMapEquiv hφ hc).symm a : ∀ v, A v) v) =
      c v (((kerStaircaseMapEquiv hφ hc).symm a : ∀ v, A v) (v + 1)) :=
  (mem_ker_staircaseMap φ c).mp ((kerStaircaseMapEquiv hφ hc).symm a).property v

end

section Naturality

variable {A' B' : ℕ → Type*} [∀ v, AddCommMonoid (A' v)] [∀ v, Module R (A' v)]
  [∀ v, AddCommGroup (B' v)] [∀ v, Module R (B' v)] {φ' : ∀ v, A' v →ₗ[R] B' v}
  {c' : ∀ v, A' (v + 1) →ₗ[R] B' v} {f : ∀ v, A v →ₗ[R] A' v} {g : ∀ v, B v →ₗ[R] B' v}

/-- Families of maps which commute with the `φᵥ` and the `cᵥ` commute with `δ`. -/
lemma staircaseMap_comp_piMap (hfφ : ∀ v, φ' v ∘ₗ f v = g v ∘ₗ φ v)
    (hfc : ∀ v, c' v ∘ₗ f (v + 1) = g v ∘ₗ c v) :
    staircaseMap φ' c' ∘ₗ piMap f = piMap g ∘ₗ staircaseMap φ c := by
  ext x v
  simpa using congr($(hfφ v) (x v) - $(hfc v) (x (v + 1)))

/-- The isomorphism of the staircase lemma is natural: a map of staircases sends the family in the
kernel of `δ` which corresponds to `a ∈ Aₖ` to the family which corresponds to the image of `a`. -/
lemma map_kerStaircaseMapEquiv_symm (hfφ : ∀ v, φ' v ∘ₗ f v = g v ∘ₗ φ v)
    (hfc : ∀ v, c' v ∘ₗ f (v + 1) = g v ∘ₗ c v) (hφ : ∀ v < k, Bijective (φ v))
    (hc : ∀ v, k ≤ v → Bijective (c v)) (hφ' : ∀ v < k, Bijective (φ' v))
    (hc' : ∀ v, k ≤ v → Bijective (c' v)) (a : A k) (v : ℕ) :
    f v (((kerStaircaseMapEquiv hφ hc).symm a : ∀ v, A v) v) =
      ((kerStaircaseMapEquiv hφ' hc').symm (f k a) : ∀ v, A' v) v := by
  refine congrFun (eq_of_staircaseMap_eq (φ := φ') (c := c') (k := k)
    (x := piMap f ((kerStaircaseMapEquiv hφ hc).symm a)) (fun v hv ↦ (hφ' v hv).injective)
    (fun v hv ↦ (hc' v hv).injective) ?_ (by simp)) v
  rw [← LinearMap.comp_apply, staircaseMap_comp_piMap hfφ hfc, LinearMap.comp_apply,
    mem_ker.mp (Subtype.prop _), mem_ker.mp (Subtype.prop _), map_zero]

end Naturality

section Exact

/-- If `∏ Aᵥ → ∏ Bᵥ → T → N` is exact, where the first map is the `δ` of a staircase whose `φᵥ` for
`v < k` and `cᵥ` for `v ≥ k` are surjective, then `T → N` is injective. In particular `T = 0` if
`N = 0`. -/
theorem injective_of_exact_staircaseMap {T N : Type*} [AddCommGroup T] [Module R T]
    [AddCommMonoid N] [Module R N] (hφ : ∀ v < k, Surjective (φ v))
    (hc : ∀ v, k ≤ v → Surjective (c v)) {d : (∀ v, B v) →ₗ[R] T} {i : T →ₗ[R] N}
    (h₁ : Exact (staircaseMap φ c) d) (h₂ : Exact d i) : Injective i := by
  refine (injective_iff_map_eq_zero i).mpr fun t ht ↦ ?_
  obtain ⟨b, rfl⟩ := (h₂ t).mp ht
  exact (h₁ b).mpr (staircaseMap_surjective hφ hc b)

variable {T : Type*} [AddCommMonoid T] [Module R T] (hφ : ∀ v < k, Bijective (φ v))
  (hc : ∀ v, k ≤ v → Bijective (c v)) {i : T →ₗ[R] ∀ v, A v} (hi : Injective i)
  (h : Exact i (staircaseMap φ c))

/-- If `0 → T → ∏ Aᵥ → ∏ Bᵥ` is exact, where the second map is the `δ` of a staircase whose `φᵥ` for
`v < k` and `cᵥ` for `v ≥ k` are isomorphisms, then the `k`-th component of `T → ∏ Aᵥ` is an
isomorphism `T ≃ₗ Aₖ`. In a long exact sequence, `TauCeti.injective_of_exact_staircaseMap` in the
next higher degree shows that `T → ∏ Aᵥ` is injective. -/
noncomputable def staircaseEquivOfExact : T ≃ₗ[R] A k :=
  h.linearEquivOfInjective hi ≪≫ₗ kerStaircaseMapEquiv hφ hc

@[simp]
lemma staircaseEquivOfExact_apply (t : T) : staircaseEquivOfExact hφ hc hi h t = i t k := by
  simp [staircaseEquivOfExact]

/-- The map `T → ∏ Aᵥ` sends the element of `T` which corresponds to `a ∈ Aₖ` to the family in the
kernel of `δ` which corresponds to `a`. -/
@[simp]
lemma apply_staircaseEquivOfExact_symm (a : A k) :
    i ((staircaseEquivOfExact hφ hc hi h).symm a) = (kerStaircaseMapEquiv hφ hc).symm a := by
  simp [staircaseEquivOfExact]

end Exact

end TauCeti
