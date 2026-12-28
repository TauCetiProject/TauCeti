/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.LinearAlgebra.PerfectPairing.Prod
import Mathlib.LinearAlgebra.StdBasis

/-!
# Orthogonal sums of root pairings

The orthogonal sum of a finite family of root pairings `P k`, with roots indexed by `ι k` in
`M k` and coroots in `N k`, is the root pairing `RootPairing.pi P` on `∀ k, M k` and `∀ k, N k`,
paired by `⟨x, y⟩ = ∑ k, ⟨x k, y k⟩`. Its roots are indexed by the disjoint union `Σ k, ι k`: the
root at `⟨k, i⟩` is the root `αᵢ` of `P k` placed in the factor `k`, and likewise for coroots. Roots
in different factors are orthogonal, the reflection in a root of `P k` acts on the factor `k` only,
and the roots of the sum are the union of the roots of the factors, with no sums across factors.

A family of bases of the factors is a base of the sum (`RootPairing.Base.pi`), and the sum is a root
system, crystallographic, or reduced (over a domain) when every factor is.

## Main declarations

* `RootPairing.pi`: the orthogonal sum of a finite family of root pairings.
* `RootPairing.pairing_pi_mk_mk` and `RootPairing.pairing_pi_of_ne`: a pairing of two roots of
  one factor is their pairing there, and roots of different factors are orthogonal.
* `RootPairing.reflectionPerm_pi_mk_mk` and `RootPairing.reflectionPerm_pi_of_ne`: the
  reflection permutations act factorwise.
* `RootPairing.Base.pi`: the base of the orthogonal sum whose support is the disjoint union of the
  supports.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2.
-/

public section

open Function Set Submodule

namespace RootPairing

variable {κ R : Type*} {ι M N : κ → Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
  [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] [∀ k, AddCommGroup (N k)]
  [∀ k, Module R (N k)]

omit [Fintype κ] in
/-- A family of vectors of the factors, each placed in its own factor of the product, is injective
on the disjoint union of the index types when every member is injective and nonzero. -/
private theorem injective_sigma_single {X : κ → Type*} [∀ k, AddCommMonoid (X k)]
    {f : ∀ k, ι k → X k} (hf : ∀ k, Injective (f k)) (h0 : ∀ k i, f k i ≠ 0) :
    Injective fun i : Σ k, ι k ↦ (Pi.single i.1 (f i.1 i.2) : ∀ k, X k) := by
  rintro ⟨k, i⟩ ⟨l, j⟩ h
  obtain rfl : l = k := by
    by_contra hlk
    have := congr_fun h k
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne' hlk] at this
    exact h0 k i this
  exact congrArg (Sigma.mk _) (hf _ (Pi.single_injective _ h))

omit [Fintype κ] in
/-- Vectors spanning every factor span the product once placed in their factors. -/
private theorem span_range_sigma_single_eq_top [Finite κ] {X : κ → Type*} [∀ k, AddCommGroup (X k)]
    [∀ k, Module R (X k)] {f : ∀ k, ι k → X k} (hf : ∀ k, span R (range (f k)) = ⊤) :
    span R (range fun i : Σ k, ι k ↦ (Pi.single i.1 (f i.1 i.2) : ∀ k, X k)) = ⊤ := by
  rw [eq_top_iff, ← LinearMap.iSup_range_single, iSup_le_iff]
  rintro k _ ⟨x, rfl⟩
  have hx := mem_map_of_mem (f := LinearMap.single R X k) ((hf k).ge (mem_top (x := x)))
  rw [map_span] at hx
  refine span_mono ?_ hx
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨⟨k, i⟩, rfl⟩

/-- Independent families of the factors, each placed in its own factor, form an independent family
on the disjoint union of the index sets. -/
private theorem linearIndepOn_sigma_single {X : κ → Type*} [∀ k, AddCommGroup (X k)]
    [∀ k, Module R (X k)] {f : ∀ k, ι k → X k} {s : ∀ k, Finset (ι k)}
    (hf : ∀ k, LinearIndepOn R (f k) (s k)) :
    LinearIndepOn R (fun i : Σ k, ι k ↦ (Pi.single i.1 (f i.1 i.2) : ∀ k, X k))
      (Finset.univ.sigma s : Finset (Σ k, ι k)) := by
  have hφ : Injective fun i : (Finset.univ.sigma s : Finset (Σ k, ι k)) ↦
      (⟨i.val.fst, ⟨i.val.snd, (Finset.mem_sigma.mp i.property).2⟩⟩ : Σ k, s k) := by
    rintro ⟨⟨k, i⟩, hi⟩ ⟨⟨l, j⟩, hj⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Subtype.mk.injEq] at h
    subst h
    rfl
  exact (Pi.linearIndependent_single (fun k (i : s k) ↦ f k i) fun k ↦ hf k).comp _ hφ

/-- A vector of the additive closure of a family of vectors of the factor `k`, placed in that
factor, lies in the additive closure of the family on the disjoint union of the index sets. -/
private theorem single_mem_closure {X : κ → Type*} [∀ k, AddCommGroup (X k)]
    {f : ∀ k, ι k → X k} {s : ∀ k, Finset (ι k)} {k : κ} {x : X k}
    (hx : x ∈ AddSubmonoid.closure (f k '' s k)) :
    Pi.single k x ∈ AddSubmonoid.closure ((fun i : Σ k, ι k ↦ (Pi.single i.1 (f i.1 i.2) :
      ∀ k, X k)) '' (Finset.univ.sigma s : Finset (Σ k, ι k))) := by
  have h := AddSubmonoid.mem_map_of_mem (AddMonoidHom.single X k) hx
  rw [AddMonoidHom.map_mclosure] at h
  refine AddSubmonoid.closure_mono ?_ h
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  exact ⟨⟨k, i⟩, by simpa using hi, rfl⟩

/-- The orthogonal sum of a family of pairings pairs a vector of one factor through the pairing of
that factor. -/
private theorem sum_compl₁₂_proj_single_left {X Y : κ → Type*} [∀ k, AddCommGroup (X k)]
    [∀ k, Module R (X k)] [∀ k, AddCommGroup (Y k)] [∀ k, Module R (Y k)]
    (p : ∀ k, X k →ₗ[R] Y k →ₗ[R] R) (k : κ) (x : X k) (y : ∀ k, Y k) :
    (∑ m, (p m).compl₁₂ (LinearMap.proj m) (LinearMap.proj m)) (Pi.single k x) y = p k x (y k) := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_eq_single k
    (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl]) (by simp)]
  simp

/-- **The orthogonal sum of a finite family of root pairings.** The weights and coweights are the
products of those of the factors, paired factor by factor, and the root at `⟨k, i⟩` is the root `i`
of `P k` in the factor `k`. -/
def pi [NeZero (2 : R)] (P : ∀ k, RootPairing (ι k) R (M k) (N k)) :
    RootPairing (Σ k, ι k) R (∀ k, M k) (∀ k, N k) where
  toLinearMap := ∑ k, (P k).toLinearMap.compl₁₂ (LinearMap.proj k) (LinearMap.proj k)
  root := ⟨fun i ↦ Pi.single i.1 ((P i.1).root i.2),
    injective_sigma_single (fun k ↦ (P k).root.injective) fun k i ↦ (P k).ne_zero i⟩
  coroot := ⟨fun i ↦ Pi.single i.1 ((P i.1).coroot i.2),
    injective_sigma_single (fun k ↦ (P k).coroot.injective) fun k i ↦ (P k).ne_zero' i⟩
  root_coroot_two i := by
    simp only [Embedding.coeFn_mk]
    rw [sum_compl₁₂_proj_single_left]
    simp
  reflectionPerm i := .sigmaCongrRight (update (fun _ ↦ .refl _) i.1 ((P i.1).reflectionPerm i.2))
  reflectionPerm_root i j := by
    obtain ⟨k, i⟩ := i
    obtain ⟨l, j⟩ := j
    simp only [Equiv.sigmaCongrRight_apply, Embedding.coeFn_mk]
    rw [sum_compl₁₂_proj_single_left]
    by_cases hlk : l = k
    · subst hlk
      simp [← Pi.single_smul, ← Pi.single_sub, reflection_apply_root]
    · simp [Pi.single_eq_of_ne hlk, update_of_ne hlk]
  reflectionPerm_coroot i j := by
    obtain ⟨k, i⟩ := i
    obtain ⟨l, j⟩ := j
    simp only [Equiv.sigmaCongrRight_apply, Embedding.coeFn_mk]
    rw [sum_compl₁₂_proj_single_left]
    by_cases hlk : l = k
    · subst hlk
      simp [← Pi.single_smul, ← Pi.single_sub, coreflection_apply_coroot]
    · simp [Pi.single_eq_of_ne' hlk, update_of_ne hlk]

variable [NeZero (2 : R)] (P : ∀ k, RootPairing (ι k) R (M k) (N k))

/-- The orthogonal sum pairs a weight and a coweight factor by factor. -/
@[simp]
theorem toLinearMap_pi_apply (x : ∀ k, M k) (y : ∀ k, N k) :
    (pi P).toLinearMap x y = ∑ k, (P k).toLinearMap (x k) (y k) := by
  simp [pi]

@[simp]
theorem root_pi (i : Σ k, ι k) : (pi P).root i = Pi.single i.1 ((P i.1).root i.2) :=
  (rfl)

@[simp]
theorem coroot_pi (i : Σ k, ι k) : (pi P).coroot i = Pi.single i.1 ((P i.1).coroot i.2) :=
  (rfl)

theorem coe_root_pi : ⇑(pi P).root = fun i ↦ Pi.single i.1 ((P i.1).root i.2) :=
  funext (root_pi P)

theorem coe_coroot_pi : ⇑(pi P).coroot = fun i ↦ Pi.single i.1 ((P i.1).coroot i.2) :=
  funext (coroot_pi P)

/-- A weight in one factor pairs with a coweight through the pairing of that factor. -/
theorem toLinearMap_pi_single_left (k : κ) (x : M k) (y : ∀ k, N k) :
    (pi P).toLinearMap (Pi.single k x) y = (P k).toLinearMap x (y k) :=
  sum_compl₁₂_proj_single_left _ k x y

/-- A coweight in one factor pairs with a weight through the pairing of that factor. -/
theorem toLinearMap_pi_single_right (k : κ) (x : ∀ k, M k) (y : N k) :
    (pi P).toLinearMap x (Pi.single k y) = (P k).toLinearMap (x k) y := by
  rw [toLinearMap_pi_apply, Finset.sum_eq_single k (fun l _ hl ↦ by simp [Pi.single_eq_of_ne hl])
    (by simp), Pi.single_eq_same]

/-- The pairing of two roots of one factor is their pairing in that factor. -/
@[simp]
theorem pairing_pi_mk_mk (k : κ) (i j : ι k) :
    (pi P).pairing ⟨k, i⟩ ⟨k, j⟩ = (P k).pairing i j := by
  rw [← root_coroot_eq_pairing, root_pi, coroot_pi, toLinearMap_pi_single_left, Pi.single_eq_same,
    root_coroot_eq_pairing]

/-- Roots of different factors are orthogonal. -/
theorem pairing_pi_of_ne {i j : Σ k, ι k} (h : i.1 ≠ j.1) : (pi P).pairing i j = 0 := by
  rw [← root_coroot_eq_pairing, root_pi, coroot_pi, toLinearMap_pi_single_left,
    Pi.single_eq_of_ne h, map_zero]

/-- The reflection in a root of the factor `k` permutes the roots of that factor as in `P k`. -/
@[simp]
theorem reflectionPerm_pi_mk_mk (k : κ) (i j : ι k) :
    (pi P).reflectionPerm ⟨k, i⟩ ⟨k, j⟩ = ⟨k, (P k).reflectionPerm i j⟩ := by
  simp [pi]

/-- The reflection in a root fixes the roots of the other factors. -/
theorem reflectionPerm_pi_of_ne {i j : Σ k, ι k} (h : j.1 ≠ i.1) :
    (pi P).reflectionPerm i j = j := by
  obtain ⟨k, i⟩ := i
  obtain ⟨l, j⟩ := j
  simp [pi, update_of_ne h]

/-- The orthogonal sum of root systems is a root system. -/
instance [∀ k, (P k).IsRootSystem] : (pi P).IsRootSystem where
  span_root_eq_top := by
    rw [coe_root_pi]
    exact span_range_sigma_single_eq_top fun _ ↦ IsRootSystem.span_root_eq_top
  span_coroot_eq_top := by
    rw [coe_coroot_pi]
    exact span_range_sigma_single_eq_top fun _ ↦ IsRootSystem.span_coroot_eq_top

/-- The orthogonal sum of crystallographic root pairings is crystallographic. -/
instance [∀ k, (P k).IsCrystallographic] : (pi P).IsCrystallographic where
  exists_value i j := by
    obtain ⟨k, i⟩ := i
    obtain ⟨l, j⟩ := j
    by_cases hlk : k = l
    · subst hlk
      rw [pairing_pi_mk_mk]
      exact (P k).exists_value i j
    · exact ⟨0, by rw [pairing_pi_of_ne P hlk, map_zero]⟩

omit [Fintype κ] [DecidableEq κ] in
/-- A multiple of a root vanishes only when the scalar does, over a domain. -/
private theorem eq_zero_of_smul_root_eq_zero [IsDomain R] {k : κ} {i : ι k} {s : R}
    (h : s • (P k).root i = 0) : s = 0 := by
  have h2 := congr_arg ((P k).coroot' i) h
  rw [map_smul, root_coroot'_eq_pairing, pairing_same, map_zero, smul_eq_mul,
    mul_eq_zero] at h2
  exact h2.resolve_right two_ne_zero

/-- The orthogonal sum of reduced root pairings over a domain is reduced. -/
instance [IsDomain R] [∀ k, (P k).IsReduced] : (pi P).IsReduced where
  eq_or_eq_neg i j h := by
    obtain ⟨k, i⟩ := i
    obtain ⟨l, j⟩ := j
    rcases eq_or_ne k l with rfl | hkl
    · -- Two roots of one factor are proportional in the sum exactly when they are in the factor.
      have hk : ¬ LinearIndependent R ![(P k).root i, (P k).root j] := fun hli ↦ h <|
        LinearIndependent.pair_iff.mpr fun s t hst ↦ LinearIndependent.pair_iff.mp hli s t <| by
          rw [root_pi, root_pi, ← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add] at hst
          exact Pi.single_injective k (hst.trans (Pi.single_zero k).symm)
      rcases IsReduced.eq_or_eq_neg i j hk with h' | h'
      · exact .inl (by rw [root_pi, root_pi, h'])
      · exact .inr (by rw [root_pi, root_pi, h', Pi.single_neg])
    · -- Roots of different factors are linearly independent.
      refine absurd (LinearIndependent.pair_iff.mpr fun s t hst ↦ ⟨?_, ?_⟩) h
      · have h1 := congr_fun hst k
        simp only [root_pi, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hkl, smul_zero, add_zero, Pi.zero_apply] at h1
        exact eq_zero_of_smul_root_eq_zero P h1
      · have h2 := congr_fun hst l
        simp only [root_pi, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hkl.symm, smul_zero, zero_add, Pi.zero_apply] at h2
        exact eq_zero_of_smul_root_eq_zero P h2

/-! ### Bases -/

namespace Base

/-- **A base of an orthogonal sum.** Bases of the factors give the base of the orthogonal sum whose
simple roots are those of the factors, each in its own factor. -/
def pi (b : ∀ k, (P k).Base) : (RootPairing.pi P).Base where
  support := Finset.univ.sigma fun k ↦ (b k).support
  linearIndepOn_root := by
    rw [coe_root_pi]
    exact linearIndepOn_sigma_single (f := fun k ↦ (P k).root) (s := fun k ↦ (b k).support)
      fun k ↦ (b k).linearIndepOn_root
  linearIndepOn_coroot := by
    rw [coe_coroot_pi]
    exact linearIndepOn_sigma_single (f := fun k ↦ (P k).coroot) (s := fun k ↦ (b k).support)
      fun k ↦ (b k).linearIndepOn_coroot
  root_mem_or_neg_mem i := by
    obtain ⟨k, i⟩ := i
    rw [root_pi, coe_root_pi, ← Pi.single_neg]
    exact (b k).root_mem_or_neg_mem i |>.imp
      (single_mem_closure (f := fun k ↦ (P k).root) (s := fun k ↦ (b k).support))
      (single_mem_closure (f := fun k ↦ (P k).root) (s := fun k ↦ (b k).support))
  coroot_mem_or_neg_mem i := by
    obtain ⟨k, i⟩ := i
    rw [coroot_pi, coe_coroot_pi, ← Pi.single_neg]
    exact (b k).coroot_mem_or_neg_mem i |>.imp
      (single_mem_closure (f := fun k ↦ (P k).coroot) (s := fun k ↦ (b k).support))
      (single_mem_closure (f := fun k ↦ (P k).coroot) (s := fun k ↦ (b k).support))

@[simp]
theorem support_pi (b : ∀ k, (P k).Base) :
    (Base.pi P b).support = Finset.univ.sigma fun k ↦ (b k).support :=
  (rfl)

/-- A root of the orthogonal sum is simple exactly when it is simple in its factor. -/
theorem mem_support_pi_iff (b : ∀ k, (P k).Base) {i : Σ k, ι k} :
    i ∈ (Base.pi P b).support ↔ i.2 ∈ (b i.1).support := by
  simp

end Base

end RootPairing
