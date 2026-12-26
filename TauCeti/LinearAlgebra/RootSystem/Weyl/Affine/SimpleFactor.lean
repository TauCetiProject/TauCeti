/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Alcove
public import TauCeti.LinearAlgebra.RootSystem.Component.SimpleFactor
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Product
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove

/-!
# The affine Weyl group of a root pairing over a field, one simple factor at a time

Let `P` be a finite root pairing over a field of characteristic zero, with coweights `N`. Its roots
need not span, and it need not be irreducible. The affine Weyl group of `P` acts on `N`, and the
projections of `N` to the coroot spans of the simple factors form a coroot splitting of `P`
(`RootPairing.simpleFactorCorootSplitting`). So a statement about the affine Weyl group of an
irreducible root pairing can be applied to each simple factor.

This file does this for the freeness of the action on the alcoves: over a linearly ordered field, if
no affine root hyperplane contains `x` or separates `x` from `f x`, for an element `f` of the affine
Weyl group, then `f = 1`
(`RootPairing.eq_one_of_mem_affineWeylGroup_of_separatingAffineRoots_eq_empty`).

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2 and §2.
-/

public section

open Function Set

namespace RootPairing

section Splitting

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N)

/-- A finite root pairing over a field of characteristic zero splits into its simple factors. The
projections are defined on the coweights, which are the weights of `P.flip`, so the simple factors
are those of `P.flip`, flipped. -/
noncomputable def simpleFactorCorootSplitting :
    P.CorootSplitting (fun C : P.flip.SimpleFactor ↦ C.supp)
      fun C ↦ (P.flip.simpleFactorPairing C).flip where
  proj := P.flip.simpleFactorProj
  proj_surjective := P.flip.simpleFactorProj_surjective
  existsUnique_mem i := ⟨(P.flip.restrictScalars' K).componentOf i, rfl, fun _ h ↦ h.symm⟩
  root'_proj C i x := by
    rw [flip_root', coroot'_simpleFactorProj, flip_coroot']
  proj_coroot C i := P.flip.simpleFactorProj_root C i
  proj_coroot_of_notMem C _ hi := P.flip.simpleFactorProj_root_of_notMem C hi

@[simp]
theorem simpleFactorCorootSplitting_proj (C : P.flip.SimpleFactor) :
    P.simpleFactorCorootSplitting.proj C = P.flip.simpleFactorProj C := (rfl)

end Splitting

section Free

/-- The case of an irreducible root pairing. -/
private theorem eq_one_of_forall_intCast_lt_root'_apply_iff {ι R M N : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {P : RootPairing ι R M N} [Finite ι] [Nonempty ι] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] (b : P.Base) {x : N}
    (hx : ∀ j, ∃ n : ℤ, (n : R) < P.root' j x) (hreg : ∀ j (k : ℤ), P.root' j x ≠ k)
    {f : N ≃ᵃ[R] N} (hf : f ∈ P.affineWeylGroup)
    (h : ∀ j (k : ℤ), (k : R) < P.root' j (f x) ↔ (k : R) < P.root' j x) : f = 1 := by
  obtain ⟨g, hg, hgx⟩ := exists_mem_affineWeylGroup_apply_mem_fundamentalAlcove_of_lt b hx hreg
  have hgfx : g (f x) ∈ fundamentalAlcove P b := (mem_fundamentalAlcove_iff_of_mem hgx).mpr
    fun j k ↦ ⟨P.intCast_lt_root'_apply_iff_of_mem_affineWeylGroup hg h j k,
      P.root'_apply_ne_intCast_of_mem_affineWeylGroup hg
        (P.root'_apply_ne_intCast_of_mem_affineWeylGroup hf hreg) j k⟩
  have h1 : g * f * g⁻¹ = 1 := eq_one_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove b
    (mul_mem (mul_mem hg hf) (inv_mem hg)) hgx (by simpa [AffineEquiv.inv_def] using hgfx)
  rwa [mul_inv_eq_one, mul_eq_left] at h1

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] [Finite ι] {P : RootPairing ι K M N}
  [P.IsCrystallographic] [P.IsReduced]

/-- **Only the identity of the affine Weyl group carries a point of an alcove into that alcove**, for
a finite, reduced, crystallographic root pairing over a linearly ordered field, which need not be
irreducible: if `x` lies on no affine root hyperplane and none separates `x` from `f x`, then
`f = 1`. Every root is assumed to be bounded below by an integer at `x`; over an archimedean field
this always holds. -/
theorem eq_one_of_mem_affineWeylGroup_of_separatingAffineRoots_eq_empty {x : N}
    (hx : ∀ j, ∃ n : ℤ, (n : K) < P.root' j x) (hreg : ∀ j (k : ℤ), P.root' j x ≠ k)
    {f : N ≃ᵃ[K] N} (hf : f ∈ P.affineWeylGroup) (h : P.separatingAffineRoots x (f x) = ∅) :
    f = 1 := by
  let := P.indexNeg
  have hregf := P.root'_apply_ne_intCast_of_mem_affineWeylGroup hf hreg
  have hsep (j : ι) (k : ℤ) : ¬((k : K) < P.root' j x ∧ P.root' j (f x) < k) := fun hjk ↦
    notMem_empty (j, k) (h ▸ P.mem_separatingAffineRoots.mpr hjk)
  have hiff (j : ι) (k : ℤ) : (k : K) < P.root' j (f x) ↔ (k : K) < P.root' j x := by
    refine ⟨fun hk ↦ not_le.mp fun hk' ↦ hsep (-j) (-k) ?_, fun hk ↦ not_le.mp fun hk' ↦
      hsep j k ⟨hk, hk'.lt_of_ne (hregf j k)⟩⟩
    simp only [root', root_neg_index, map_neg, LinearMap.neg_apply, Int.cast_neg, neg_lt_neg_iff]
    exact ⟨hk'.lt_of_ne (hreg j k), hk⟩
  have := HasUniqueDiv.of_isTorsionFree K N
  have : P.flip.IsReduced := P.instFlipIsReduced
  let S := P.simpleFactorCorootSplitting
  have h1 : S.affineWeylGroupEquiv ⟨f, hf⟩ = 1 := funext fun C ↦ Subtype.ext <| by
    have : (P.flip.simpleFactorPairing C).flip.IsReduced :=
      (P.flip.simpleFactorPairing C).instFlipIsReduced
    obtain ⟨b⟩ := (P.flip.simpleFactorPairing C).flip.nonempty_base
    refine eq_one_of_forall_intCast_lt_root'_apply_iff b (x := S.proj C x)
      (fun j ↦ by rw [S.root'_proj]; exact hx j) (fun j k ↦ by rw [S.root'_proj]; exact hreg j k)
      (Subtype.property _) fun j k ↦ ?_
    rw [S.affineWeylGroupEquiv_apply_proj, S.root'_proj, S.root'_proj]
    exact hiff j k
  exact congrArg Subtype.val ((MulEquiv.map_eq_one_iff _).mp h1)

end Free

end RootPairing
