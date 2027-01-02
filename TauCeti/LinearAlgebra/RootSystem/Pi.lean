/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.LinearAlgebra.PerfectPairing.Prod
import TauCeti.LinearAlgebra.Pi.SigmaSingle
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Base.Basic

/-!
# Orthogonal sums of root pairings

The orthogonal sum of a finite family of root pairings `P k`, with roots indexed by `ι k` in
`M k` and coroots in `N k`, is the root pairing `RootPairing.pi P` on `∀ k, M k` and `∀ k, N k`,
paired by `⟨x, y⟩ = ∑ k, ⟨x k, y k⟩`. Its roots are indexed by the disjoint union `Σ k, ι k`: the
root at `⟨k, i⟩` is the root `αᵢ` of `P k` placed in the factor `k`, and likewise for coroots. Roots
in different factors are orthogonal, the reflection in a root of `P k` acts on the factor `k` only,
and the roots of the sum are the union of the roots of the factors, with no sums across factors.

A family of bases of the factors is a base of the sum (`RootPairing.Base.pi`), and the sum is a root
system, valued in a ring `S` (in particular crystallographic), or reduced (over a domain) when every
factor is.

## Main declarations

* `RootPairing.pi`: the orthogonal sum of a finite family of root pairings.
* `RootPairing.Equiv.weightEquiv_single_root` and
  `RootPairing.Equiv.coweightEquiv_symm_single_coroot`: the roots and coroots of a root pairing
  isomorphic to the orthogonal sum, in terms of those of the factors.
* `RootPairing.flip_pi`: the dual of an orthogonal sum is the orthogonal sum of the duals.
* `RootPairing.pairing_pi_mk_mk` and `RootPairing.pairing_pi_of_ne`: a pairing of two roots of
  one factor is their pairing there, and roots of different factors are orthogonal.
* `RootPairing.pairingIn_pi_mk_mk` and `RootPairing.pairingIn_pi_of_ne`: the same for the
  pairings valued in a subring `S`.
* `RootPairing.reflectionPerm_pi_mk_mk` and `RootPairing.reflectionPerm_pi_of_ne`: the
  reflection permutations act factorwise.
* `RootPairing.reflection_pi_apply` and `RootPairing.coreflection_pi_apply`: the reflection in a
  root of the factor `k` acts as the reflection of that factor on the factor `k` and as the identity
  on the other factors, and likewise for coreflections.
* `RootPairing.piUniqueEquiv`: the orthogonal sum of a family with one member is that member.
* `RootPairing.Base.pi`: the base of the orthogonal sum whose support is the disjoint union of the
  supports.
* `RootPairing.Base.flip_pi_induction`: a property of the orthogonal sum of the dual root pairings
  with the dual bases holds for the dual of the orthogonal sum with the dual base.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2.
-/

public section

open Function Set Submodule

namespace RootPairing

variable {κ R : Type*} {ι M N : κ → Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
  [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] [∀ k, AddCommGroup (N k)]
  [∀ k, Module R (N k)]

/-- **The orthogonal sum of a finite family of root pairings.** The weights and coweights are the
products of those of the factors, paired factor by factor, and the root at `⟨k, i⟩` is the root `i`
of `P k` in the factor `k`. -/
def pi [NeZero (2 : R)] (P : ∀ k, RootPairing (ι k) R (M k) (N k)) :
    RootPairing (Σ k, ι k) R (∀ k, M k) (∀ k, N k) where
  toLinearMap := ∑ k, (P k).toLinearMap.compl₁₂ (LinearMap.proj k) (LinearMap.proj k)
  root := ⟨fun i ↦ Pi.single i.1 ((P i.1).root i.2),
    Pi.injective_sigma_single (fun k ↦ (P k).root.injective) fun k i ↦ (P k).ne_zero i⟩
  coroot := ⟨fun i ↦ Pi.single i.1 ((P i.1).coroot i.2),
    Pi.injective_sigma_single (fun k ↦ (P k).coroot.injective) fun k i ↦ (P k).ne_zero' i⟩
  root_coroot_two i := by
    simp only [Embedding.coeFn_mk]
    rw [LinearMap.sum_compl₁₂_proj_apply_single_left]
    simp
  reflectionPerm i := .sigmaCongrRight (update (fun _ ↦ .refl _) i.1 ((P i.1).reflectionPerm i.2))
  reflectionPerm_root i j := by
    obtain ⟨k, i⟩ := i
    obtain ⟨l, j⟩ := j
    simp only [Equiv.sigmaCongrRight_apply, Embedding.coeFn_mk]
    rw [LinearMap.sum_compl₁₂_proj_apply_single_left]
    by_cases hlk : l = k
    · subst hlk
      simp [← Pi.single_smul, ← Pi.single_sub, reflection_apply_root]
    · simp [Pi.single_eq_of_ne hlk, update_of_ne hlk]
  reflectionPerm_coroot i j := by
    obtain ⟨k, i⟩ := i
    obtain ⟨l, j⟩ := j
    simp only [Equiv.sigmaCongrRight_apply, Embedding.coeFn_mk]
    rw [LinearMap.sum_compl₁₂_proj_apply_single_left]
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

section Hom

variable {P} {ι' M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  {Q : RootPairing ι' R M' N'}

/-- A homomorphism `f` from the orthogonal sum to a root pairing `Q` takes a root of one factor,
extended by zero, to the root of `Q` with the corresponding index. -/
@[simp]
theorem Hom.weightMap_single_root (f : (pi P).Hom Q) (k : κ) (i : ι k) :
    f.weightMap (Pi.single k ((P k).root i)) = Q.root (f.indexEquiv ⟨k, i⟩) := by
  rw [← root_pi P ⟨k, i⟩, Hom.root_weightMap_apply]

/-- An isomorphism `e` from the orthogonal sum to a root pairing `Q` takes a root of one factor,
extended by zero, to the root of `Q` with the corresponding index. -/
@[simp↓]
theorem Equiv.weightEquiv_single_root (e : (pi P).Equiv Q) (k : κ) (i : ι k) :
    e.weightEquiv (Pi.single k ((P k).root i)) = Q.root (e.indexEquiv ⟨k, i⟩) := by
  rw [Equiv.weightEquiv_apply, Hom.weightMap_single_root]

/-- An isomorphism `e` from the orthogonal sum to a root pairing `Q` identifies a coroot of one
factor, extended by zero, with the coroot of `Q` with the corresponding index. -/
@[simp]
theorem Equiv.coweightEquiv_symm_single_coroot (e : (pi P).Equiv Q) (k : κ) (i : ι k) :
    e.coweightEquiv.symm (Pi.single k ((P k).coroot i)) = Q.coroot (e.indexEquiv ⟨k, i⟩) := by
  rw [← coroot_pi P ⟨k, i⟩, Equiv.coweightEquiv_symm_coroot]

end Hom

/-- A weight in one factor pairs with a coweight through the pairing of that factor. -/
@[simp high]
theorem toLinearMap_pi_single_left (k : κ) (x : M k) (y : ∀ k, N k) :
    (pi P).toLinearMap (Pi.single k x) y = (P k).toLinearMap x (y k) :=
  LinearMap.sum_compl₁₂_proj_apply_single_left _ k x y

/-- A coweight in one factor pairs with a weight through the pairing of that factor. -/
@[simp high]
theorem toLinearMap_pi_single_right (k : κ) (x : ∀ k, M k) (y : N k) :
    (pi P).toLinearMap x (Pi.single k y) = (P k).toLinearMap (x k) y :=
  LinearMap.sum_compl₁₂_proj_apply_single_right _ x k y

/-- **The dual of an orthogonal sum** of root pairings is the orthogonal sum of the duals. -/
@[simp]
theorem flip_pi : (pi P).flip = pi fun k ↦ (P k).flip := by
  -- By definition `flip` exchanges the roots and the coroots and keeps `reflectionPerm`, and `pi`
  -- treats roots and coroots alike. So these fields agree on the nose, and only the pairings, which
  -- are sums of bilinear maps, have to be compared.
  simp only [pi, RootPairing.flip, RootPairing.mk.injEq, and_true]
  exact LinearMap.ext₂ fun y x ↦ by simp

/-- The pairing of two roots of one factor is their pairing in that factor. -/
@[simp]
theorem pairing_pi_mk_mk (k : κ) (i j : ι k) :
    (pi P).pairing ⟨k, i⟩ ⟨k, j⟩ = (P k).pairing i j := by
  rw [← root_coroot_eq_pairing, root_pi, coroot_pi, toLinearMap_pi_single_left, Pi.single_eq_same,
    root_coroot_eq_pairing]

/-- Roots of different factors are orthogonal. -/
@[simp]
theorem pairing_pi_of_ne {i j : Σ k, ι k} (h : i.1 ≠ j.1) : (pi P).pairing i j = 0 := by
  rw [← root_coroot_eq_pairing, root_pi, coroot_pi, toLinearMap_pi_single_left,
    Pi.single_eq_of_ne h, map_zero]

/-- The reflection in a root of the factor `k` permutes the roots of that factor as in `P k`. -/
@[simp]
theorem reflectionPerm_pi_mk_mk (k : κ) (i j : ι k) :
    (pi P).reflectionPerm ⟨k, i⟩ ⟨k, j⟩ = ⟨k, (P k).reflectionPerm i j⟩ := by
  simp [pi]

/-- The reflection in a root fixes the roots of the other factors. -/
@[simp]
theorem reflectionPerm_pi_of_ne {i j : Σ k, ι k} (h : j.1 ≠ i.1) :
    (pi P).reflectionPerm i j = j := by
  obtain ⟨k, i⟩ := i
  obtain ⟨l, j⟩ := j
  simp [pi, update_of_ne h]

/-- The reflection in a root of the factor `k` acts on that factor as the reflection of `P k` and
fixes the other factors. -/
@[simp]
theorem reflection_pi_apply (i : Σ k, ι k) (x : ∀ k, M k) :
    (pi P).reflection i x = update x i.1 ((P i.1).reflection i.2 (x i.1)) := by
  obtain ⟨k, i⟩ := i
  rw [reflection_apply, coroot', LinearMap.flip_apply, coroot_pi, toLinearMap_pi_single_right,
    root_pi]
  ext l
  rcases eq_or_ne l k with rfl | hl
  · simp [reflection_apply]
  · simp [Pi.single_eq_of_ne hl, update_of_ne hl]

/-- The coreflection in a coroot of the factor `k` acts on that factor as the coreflection of `P k`
and fixes the other factors. -/
@[simp]
theorem coreflection_pi_apply (i : Σ k, ι k) (y : ∀ k, N k) :
    (pi P).coreflection i y = update y i.1 ((P i.1).coreflection i.2 (y i.1)) := by
  obtain ⟨k, i⟩ := i
  rw [coreflection_apply, root', root_pi, toLinearMap_pi_single_left, coroot_pi]
  ext l
  rcases eq_or_ne l k with rfl | hl
  · simp [coreflection_apply]
  · simp [Pi.single_eq_of_ne hl, update_of_ne hl]

/-- If the roots of every factor span its weights, then the roots of the orthogonal sum span the
weights. -/
theorem rootSpan_pi_eq_top (h : ∀ k, (P k).rootSpan R = ⊤) : (pi P).rootSpan R = ⊤ := by
  rw [rootSpan, coe_root_pi]
  exact span_range_sigma_single_eq_top h

/-- If the coroots of every factor span its coweights, then the coroots of the orthogonal sum span
the coweights. -/
theorem corootSpan_pi_eq_top (h : ∀ k, (P k).corootSpan R = ⊤) : (pi P).corootSpan R = ⊤ := by
  rw [corootSpan, coe_coroot_pi]
  exact span_range_sigma_single_eq_top h

/-- The orthogonal sum of root systems is a root system. -/
instance [∀ k, (P k).IsRootSystem] : (pi P).IsRootSystem where
  span_root_eq_top := rootSpan_pi_eq_top P fun _ ↦ IsRootSystem.span_root_eq_top
  span_coroot_eq_top := corootSpan_pi_eq_top P fun _ ↦ IsRootSystem.span_coroot_eq_top

section IsValuedIn

variable (S : Type*) [CommRing S] [Algebra S R]

/-- The orthogonal sum of root pairings valued in `S` is valued in `S`; in particular, the
orthogonal sum of crystallographic root pairings is crystallographic. -/
instance [∀ k, (P k).IsValuedIn S] : (pi P).IsValuedIn S where
  exists_value i j := by
    obtain ⟨k, i⟩ := i
    obtain ⟨l, j⟩ := j
    by_cases hlk : k = l
    · subst hlk
      rw [pairing_pi_mk_mk]
      exact (P k).exists_value i j
    · exact ⟨0, by rw [pairing_pi_of_ne P hlk, map_zero]⟩

variable [FaithfulSMul S R] [∀ k, (P k).IsValuedIn S]

/-- The `S`-valued pairing of two roots of one factor is their `S`-valued pairing in that
factor. -/
@[simp]
theorem pairingIn_pi_mk_mk (k : κ) (i j : ι k) :
    (pi P).pairingIn S ⟨k, i⟩ ⟨k, j⟩ = (P k).pairingIn S i j :=
  FaithfulSMul.algebraMap_injective S R <| by simp

/-- The `S`-valued pairing of roots of different factors vanishes. -/
@[simp]
theorem pairingIn_pi_of_ne {i j : Σ k, ι k} (h : i.1 ≠ j.1) : (pi P).pairingIn S i j = 0 :=
  FaithfulSMul.algebraMap_injective S R <| by simp [h]

end IsValuedIn

/-- The orthogonal sum of reduced root pairings over a domain is reduced. -/
instance [IsDomain R] [∀ k, (P k).IsReduced] : (pi P).IsReduced where
  eq_or_eq_neg i j h := by
    obtain ⟨k, i⟩ := i
    obtain ⟨l, j⟩ := j
    have (k : κ) : Module.IsReflexive R (M k) := .of_isPerfPair (P k).toLinearMap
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
        exact smul_left_injective R ((P k).ne_zero i) (h1.trans (zero_smul R _).symm)
      · have h2 := congr_fun hst l
        simp only [root_pi, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hkl.symm, smul_zero, zero_add, Pi.zero_apply] at h2
        exact smul_left_injective R ((P l).ne_zero j) (h2.trans (zero_smul R _).symm)

/-! ### Families with one member -/

/-- The orthogonal sum of a family with one member is equivalent to that member. -/
def piUniqueEquiv [Unique κ] : (pi P).Equiv (P default) where
  weightMap := (LinearEquiv.piUnique R M).toLinearMap
  coweightMap := (LinearEquiv.piUnique R N).symm.toLinearMap
  indexEquiv := .uniqueSigma ι
  weight_coweight_transpose := LinearMap.ext₂ fun y x ↦ by simp
  root_weightMap := by
    ext ⟨k, i⟩
    obtain rfl := Unique.eq_default k
    simp [Equiv.uniqueSigma_apply]
  coroot_coweightMap := by
    ext i k
    obtain rfl := Unique.eq_default k
    simp
  bijective_weightMap := (LinearEquiv.piUnique R M).bijective
  bijective_coweightMap := (LinearEquiv.piUnique R N).symm.bijective

@[simp]
theorem piUniqueEquiv_weightMap [Unique κ] :
    (piUniqueEquiv P).weightMap = LinearMap.proj default := by
  ext
  simp [piUniqueEquiv]

@[simp]
theorem piUniqueEquiv_coweightMap [Unique κ] :
    (piUniqueEquiv P).coweightMap = LinearMap.single R N default := by
  ext y k
  obtain rfl := Unique.eq_default k
  simp [piUniqueEquiv]

@[simp]
theorem piUniqueEquiv_indexEquiv [Unique κ] :
    (piUniqueEquiv P).indexEquiv = .uniqueSigma ι :=
  (rfl)

/-! ### Bases -/

namespace Base

variable {P}

/-- **A base of an orthogonal sum.** Bases of the factors give the base of the orthogonal sum whose
simple roots are those of the factors, each in its own factor. -/
def pi (b : ∀ k, (P k).Base) : (RootPairing.pi P).Base where
  support := Finset.univ.sigma fun k ↦ (b k).support
  linearIndepOn_root := by
    rw [coe_root_pi, Finset.coe_sigma, Finset.coe_univ]
    exact Pi.linearIndepOn_sigma_single (f := fun k ↦ (P k).root) (s := fun k ↦ (b k).support)
      fun k ↦ (b k).linearIndepOn_root
  linearIndepOn_coroot := by
    rw [coe_coroot_pi, Finset.coe_sigma, Finset.coe_univ]
    exact Pi.linearIndepOn_sigma_single (f := fun k ↦ (P k).coroot) (s := fun k ↦ (b k).support)
      fun k ↦ (b k).linearIndepOn_coroot
  root_mem_or_neg_mem i := by
    obtain ⟨k, i⟩ := i
    rw [root_pi, coe_root_pi, ← Pi.single_neg, Finset.coe_sigma, Finset.coe_univ]
    exact (b k).root_mem_or_neg_mem i |>.imp
      (Pi.single_mem_closure_image_sigma_single (f := fun k ↦ (P k).root)
        (s := fun k ↦ (b k).support))
      (Pi.single_mem_closure_image_sigma_single (f := fun k ↦ (P k).root)
        (s := fun k ↦ (b k).support))
  coroot_mem_or_neg_mem i := by
    obtain ⟨k, i⟩ := i
    rw [coroot_pi, coe_coroot_pi, ← Pi.single_neg, Finset.coe_sigma, Finset.coe_univ]
    exact (b k).coroot_mem_or_neg_mem i |>.imp
      (Pi.single_mem_closure_image_sigma_single (f := fun k ↦ (P k).coroot)
        (s := fun k ↦ (b k).support))
      (Pi.single_mem_closure_image_sigma_single (f := fun k ↦ (P k).coroot)
        (s := fun k ↦ (b k).support))

@[simp]
theorem support_pi (b : ∀ k, (P k).Base) :
    (Base.pi b).support = Finset.univ.sigma fun k ↦ (b k).support :=
  (rfl)

/-- A root of the orthogonal sum is simple exactly when it is simple in its factor. -/
theorem mem_support_pi_iff (b : ∀ k, (P k).Base) {i : Σ k, ι k} :
    i ∈ (Base.pi b).support ↔ i.2 ∈ (b i.1).support := by
  simp

/-- **The dual base of an orthogonal sum.** To prove a property `p` of the dual of an orthogonal sum
with the dual base, it is enough to prove it for the orthogonal sum of the duals with the dual bases
of the factors. This is the version with bases of `RootPairing.flip_pi`: the bases have different
types, so they cannot be compared by an equation. -/
theorem flip_pi_induction (b : ∀ k, (P k).Base)
    {p : ∀ Q : RootPairing (Σ k, ι k) R (∀ k, N k) (∀ k, M k), Q.Base → Prop}
    (h : p (RootPairing.pi fun k ↦ (P k).flip) (Base.pi fun k ↦ (b k).flip)) :
    p (RootPairing.pi P).flip (Base.pi b).flip := by
  have key (Q : RootPairing (Σ k, ι k) R (∀ k, N k) (∀ k, M k)) (c : Q.Base)
      (hQ : Q = RootPairing.pi fun k ↦ (P k).flip)
      (hc : c.support = Finset.univ.sigma fun k ↦ (b k).support) : p Q c := by
    subst hQ
    rwa [Base.ext (b := c) (b' := Base.pi fun k ↦ (b k).flip) (by simp [hc])]
  exact key _ _ (flip_pi P) (by simp)

end Base

end RootPairing
