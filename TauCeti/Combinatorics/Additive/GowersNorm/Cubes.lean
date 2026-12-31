/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import TauCeti.Combinatorics.Additive.FreimanHom
public import TauCeti.Combinatorics.Additive.GowersNorm.DiscreteCube

/-!
# Cubes in a finite subset of an abelian group

Let `Q` be a finite subset of an abelian group `A`. A *cube* of dimension `k` in `Q` is a pair
`(x, h)` of a base point `x : A` and directions `h : Fin k → A` such that all the vertices
`x + ω · h`, for `ω : Fin k → Bool`, lie in `Q`. This file defines the finite set `Q.cubes k` of
these cubes, over which the Gowers norms of functions on `Q` are averages, and proves:

* `Finset.card_le_card_cubes`, `Finset.card_cubes_one`, `Finset.cubes_univ`: `Q` has at least
  `#Q` cubes in every dimension and exactly `#Q ^ 2` in dimension one, and in a finite group all
  pairs `(x, h)` are cubes of the whole group;
* `Finset.sum_cubes_succ`, `Finset.card_cubes_succ`: **splitting off the first direction**, the
  cubes of dimension `k + 1` with first direction `h` are the cubes of dimension `k` in
  `{x ∈ Q | x + h ∈ Q}`, and `h` runs over `Q - Q`;
* `IsAddFreimanHom.map_add_shift`: a Freiman homomorphism of order `2` maps cubes to cubes;
* `IsAddFreimanIso.bijOn_cubes`, `IsAddFreimanIso.card_cubes_eq`: a Freiman isomorphism of order
  `2` from `Q` to `R` induces a bijection between the cubes of `Q` and those of `R`. In particular
  a translate of `Q` has as many cubes as `Q` (`Finset.card_cubes_vadd`).

## References

* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B.
* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press, 2006.
-/

public section

open TauCeti.DiscreteCube
open scoped Finset Pointwise

/-! ### Cubes in a finite set -/

namespace Finset

variable {A : Type*} [AddCommGroup A] [DecidableEq A] {k : ℕ} {Q R : Finset A}

/-- The cubes of dimension `k` in a finite subset `Q` of an abelian group: the pairs `(x, h)` of a
base point and `k` directions such that every vertex `x + ω · h` lies in `Q`. -/
def cubes (k : ℕ) (Q : Finset A) : Finset (A × (Fin k → A)) :=
  {p ∈ Q ×ˢ Fintype.piFinset fun _ ↦ Q - Q | ∀ ω : Fin k → Bool, p.1 + shift ω p.2 ∈ Q}

/-- A pair `(x, h)` is a cube of `Q` when all its vertices `x + ω · h` lie in `Q`. -/
@[simp]
theorem mem_cubes {p : A × (Fin k → A)} :
    p ∈ Q.cubes k ↔ ∀ ω : Fin k → Bool, p.1 + shift ω p.2 ∈ Q := by
  refine mem_filter.trans (and_iff_right_of_imp fun h ↦ mem_product.2 ⟨by simpa using h 0, ?_⟩)
  refine Fintype.mem_piFinset.2 fun i ↦ mem_sub.2 ⟨_, h (Pi.single i true), _, h 0, ?_⟩
  simp

/-- The base point of a cube of `Q` lies in `Q`. -/
theorem fst_mem_of_mem_cubes {p : A × (Fin k → A)} (hp : p ∈ Q.cubes k) : p.1 ∈ Q := by
  simpa using mem_cubes.1 hp 0

/-- The neighbours `x + h i` of the base point of a cube `(x, h)` of `Q` lie in `Q`. -/
theorem fst_add_snd_mem_of_mem_cubes {p : A × (Fin k → A)} (hp : p ∈ Q.cubes k) (i : Fin k) :
    p.1 + p.2 i ∈ Q := by
  simpa using mem_cubes.1 hp (Pi.single i true)

/-- A larger set has more cubes. -/
@[gcongr]
theorem cubes_mono (h : Q ⊆ R) : Q.cubes k ⊆ R.cubes k :=
  fun _ hp ↦ mem_cubes.2 fun ω ↦ h (mem_cubes.1 hp ω)

/-- The degenerate pair `(x, 0)` is a cube of `Q` exactly when `x ∈ Q`. -/
theorem mk_zero_mem_cubes {x : A} : (x, (0 : Fin k → A)) ∈ Q.cubes k ↔ x ∈ Q := by
  simp

@[simp]
theorem cubes_nonempty : (Q.cubes k).Nonempty ↔ Q.Nonempty :=
  ⟨fun ⟨_, hp⟩ ↦ ⟨_, fst_mem_of_mem_cubes hp⟩, fun ⟨_, hx⟩ ↦ ⟨_, mk_zero_mem_cubes.2 hx⟩⟩

@[simp]
theorem cubes_empty : (∅ : Finset A).cubes k = ∅ :=
  not_nonempty_iff_eq_empty.1 (by simp)

/-- In a finite group, every pair `(x, h)` is a cube of the whole group. -/
@[simp]
theorem cubes_univ [Fintype A] : (univ : Finset A).cubes k = univ := by
  ext
  simp

/-- A finite abelian group has `card A ^ (k + 1)` cubes of dimension `k`. -/
theorem card_cubes_univ [Fintype A] :
    #((univ : Finset A).cubes k) = Fintype.card A ^ (k + 1) := by
  simp [pow_succ']

/-- A finite set `Q` has at least `#Q` cubes in every dimension, the degenerate ones. -/
theorem card_le_card_cubes : #Q ≤ #(Q.cubes k) :=
  card_le_card_of_injOn (fun x ↦ (x, 0)) (fun _ hx ↦ mk_zero_mem_cubes.2 hx) (by simp [Set.InjOn])

section Sum

variable {M : Type*} [AddCommMonoid M]

/-- A sum over the cubes of dimension zero is a sum over the set. -/
theorem sum_cubes_zero (F : A × (Fin 0 → A) → M) :
    ∑ p ∈ Q.cubes 0, F p = ∑ x ∈ Q, F (x, 0) :=
  sum_nbij' Prod.fst (fun x ↦ (x, 0)) (fun _ ↦ fst_mem_of_mem_cubes)
    (fun _ ↦ mk_zero_mem_cubes.2) (fun _ _ ↦ Prod.ext rfl (Subsingleton.elim _ _)) (by simp)
    fun _ _ ↦ congrArg F (Prod.ext rfl (Subsingleton.elim _ _))

/-- A sum over the cubes of dimension one is a sum over the pairs `(x, y)` of points of the set,
the corresponding cube being `(x, y - x)`. -/
theorem sum_cubes_one (F : A × (Fin 1 → A) → M) :
    ∑ p ∈ Q.cubes 1, F p = ∑ x ∈ Q, ∑ y ∈ Q, F (x, fun _ ↦ y - x) := by
  rw [← sum_product']
  refine sum_nbij' (fun p ↦ (p.1, p.1 + p.2 0)) (fun q ↦ (q.1, fun _ ↦ q.2 - q.1))
    (fun p hp ↦ mem_product.2 ⟨fst_mem_of_mem_cubes hp, fst_add_snd_mem_of_mem_cubes hp 0⟩)
    (fun q hq ↦ ?_) (fun p _ ↦ ?_) (by simp) (fun p _ ↦ ?_)
  · obtain ⟨hx, hy⟩ := mem_product.1 hq
    refine mem_cubes.2 fun ω ↦ ?_
    cases h : ω 0 <;> simp [shift_apply, h, hx, hy]
  all_goals
    have : (fun _ ↦ p.2 0) = p.2 := funext fun i ↦ by rw [Subsingleton.elim i 0]
    simp [this]

/-- The cubes of dimension `k + 1` of `Q` with first direction `h₀` are the cubes of dimension `k`
of the set of `x ∈ Q` with `x + h₀ ∈ Q`. -/
theorem mk_cons_mem_cubes {x h₀ : A} {h : Fin k → A} :
    (x, (Fin.cons h₀ h : Fin (k + 1) → A)) ∈ Q.cubes (k + 1) ↔
      (x, h) ∈ {y ∈ Q | y + h₀ ∈ Q}.cubes k := by
  simp only [mem_cubes, mem_filter, forall_and, Fin.forall_fin_succ_pi, Bool.forall_bool,
    shift_cons, Bool.false_eq_true, ↓reduceIte, zero_add, add_assoc, add_comm h₀]

/-- **Splitting off the first direction.** A sum over the cubes of dimension `k + 1` of `Q` is the
sum, over the possible first directions `h ∈ Q - Q`, of sums over the cubes of dimension `k` of
the set of `x ∈ Q` with `x + h ∈ Q`. -/
theorem sum_cubes_succ (F : A × (Fin (k + 1) → A) → M) :
    ∑ p ∈ Q.cubes (k + 1), F p =
      ∑ h ∈ Q - Q, ∑ p ∈ {x ∈ Q | x + h ∈ Q}.cubes k, F (p.1, Fin.cons h p.2) := by
  rw [sum_sigma']
  refine sum_nbij' (fun p ↦ ⟨p.2 0, p.1, Fin.tail p.2⟩) (fun q ↦ (q.2.1, Fin.cons q.1 q.2.2))
    (fun p hp ↦ mem_sigma.2 ⟨?_, mk_cons_mem_cubes.1 ?_⟩)
    (fun q hq ↦ mk_cons_mem_cubes.2 (mem_sigma.1 hq).2) ?_ ?_ ?_
  · exact mem_sub.2 ⟨_, fst_add_snd_mem_of_mem_cubes hp 0, _, fst_mem_of_mem_cubes hp, by simp⟩
  · rwa [Fin.cons_self_tail]
  all_goals simp

end Sum

@[simp]
theorem card_cubes_zero : #(Q.cubes 0) = #Q := by
  simp only [card_eq_sum_ones, sum_cubes_zero]

@[simp]
theorem card_cubes_one : #(Q.cubes 1) = #Q ^ 2 := by
  rw [card_eq_sum_ones, sum_cubes_one]
  simp [sq]

/-- The number of cubes of dimension `k + 1` of `Q`, split according to the first direction. -/
theorem card_cubes_succ :
    #(Q.cubes (k + 1)) = ∑ h ∈ Q - Q, #({x ∈ Q | x + h ∈ Q}.cubes k) := by
  simp only [card_eq_sum_ones, sum_cubes_succ]

end Finset

/-! ### Freiman invariance -/

section Freiman

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {φ : A → B}

/-- A Freiman homomorphism of order `2` on a set `s` maps every cube with vertices in `s` to a
cube, with base point `φ x` and directions `φ (x + h i) - φ x`. -/
theorem IsAddFreimanHom.map_add_shift {ι : Type*} [Fintype ι] {s : Set A} {t : Set B}
    (hφ : IsAddFreimanHom 2 s t φ) {x : A} {h : ι → A} (hs : ∀ ω : ι → Bool, x + shift ω h ∈ s)
    (ω : ι → Bool) :
    φ (x + shift ω h) = φ x + shift ω fun i ↦ φ (x + h i) - φ x := by
  classical
  have key := eq_add_shift_of_parallelogram (p := fun ω ↦ φ (x + shift ω h))
    (fun ω i j hij hi hj ↦ hφ.add_eq_add (hs _) (hs _) (hs _) (hs _)
      (exists_eq_add_shift_iff.1 ⟨x, h, fun _ ↦ rfl⟩ ω i j hij hi hj)) ω
  simpa using key

variable [DecidableEq A] [DecidableEq B] {Q : Finset A} {R : Finset B}

/-- A Freiman homomorphism of order `2` from `Q` to `R` maps the cubes of `Q` to cubes of `R`. -/
theorem IsAddFreimanHom.mapsTo_cubes (hφ : IsAddFreimanHom 2 (Q : Set A) R φ) (k : ℕ) :
    Set.MapsTo (fun p : A × (Fin k → A) ↦ (φ p.1, fun i ↦ φ (p.1 + p.2 i) - φ p.1))
      (Q.cubes k) (R.cubes k) := fun p hp ↦ Finset.mem_cubes.2 fun ω ↦ by
  have hs := Finset.mem_cubes.1 hp
  rw [← hφ.map_add_shift (fun ω ↦ Finset.mem_coe.2 (hs ω))]
  exact hφ.mapsTo (hs ω)

/-- A Freiman isomorphism of order `2` from `Q` to `R` induces a bijection from the cubes of `Q`
to the cubes of `R`. -/
theorem IsAddFreimanIso.bijOn_cubes (hφ : IsAddFreimanIso 2 (Q : Set A) R φ) (k : ℕ) :
    Set.BijOn (fun p : A × (Fin k → A) ↦ (φ p.1, fun i ↦ φ (p.1 + p.2 i) - φ p.1))
      (Q.cubes k) (R.cubes k) := by
  have hinv := hφ.bijOn.invOn_invFunOn
  refine Set.InvOn.bijOn ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩ (hφ.isAddFreimanHom.mapsTo_cubes k)
    (hφ.invFunOn.isAddFreimanHom.mapsTo_cubes k)
  · simp [hinv.1 (Finset.fst_mem_of_mem_cubes hp),
      hinv.1 (Finset.fst_add_snd_mem_of_mem_cubes hp _)]
  · simp [hinv.2 (Finset.fst_mem_of_mem_cubes hp),
      hinv.2 (Finset.fst_add_snd_mem_of_mem_cubes hp _)]

/-- Finite sets that are Freiman isomorphic of order `2` have equally many cubes. -/
theorem IsAddFreimanIso.card_cubes_eq (hφ : IsAddFreimanIso 2 (Q : Set A) R φ) (k : ℕ) :
    #(Q.cubes k) = #(R.cubes k) :=
  Finset.card_nbij _ (hφ.bijOn_cubes k).mapsTo (hφ.bijOn_cubes k).injOn (hφ.bijOn_cubes k).surjOn

/-- A translate of a finite set has as many cubes as the set. -/
@[simp]
theorem Finset.card_cubes_vadd (a : A) (Q : Finset A) (k : ℕ) :
    #((a +ᵥ Q).cubes k) = #(Q.cubes k) :=
  (IsAddFreimanIso.card_cubes_eq (by simpa using (Q : Set A).isAddFreimanIso_vadd 2 a) k).symm

end Freiman
