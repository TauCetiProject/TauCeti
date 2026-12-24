/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Basic

/-!
# Affine Weyl groups of root pairings that split into orthogonal parts

Let `P` be a root pairing with coweights `N`, and let `Q k`, for `k` in a finite set, be root
pairings with coweights `N' k` on sets `s k` of roots that partition the roots of `P`. A
**coroot splitting** (`RootPairing.CorootSplitting`) is a family of surjective linear maps
`N → N' k` which preserve the values of the roots in `s k`, carry the coroots in `s k` to those of
`Q k`, and kill the other coroots. Suppose that there is one, that `P` has finitely many roots, and
that `N` has unique division by nonzero integers, as over a field of characteristic zero. Then the
affine Weyl group of `P` is the product of those of the `Q k`
(`RootPairing.CorootSplitting.affineWeylGroupEquiv`), and an element acts on `N' k` through its
`k`-th component (`RootPairing.CorootSplitting.affineWeylGroupEquiv_apply_proj`). The dot actions
correspond as well (`RootPairing.CorootSplitting.dotAction_affineWeylGroupEquiv_apply_proj`).

The roots of `P` need not span, and the `Q k` need not be the pairings obtained from `P` by
restriction to the irreducible components. This is what the level-`ℓ` pairings of a root system
need: there the roots of each simple factor are rescaled separately. For a root datum over `ℤ` the
projections to the components are not surjective, and
`RootPairing.affineWeylGroupComponentEquiv` is the corresponding statement.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2 and §2.
-/

public section

open Function Set

namespace RootPairing

variable {ι κ R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {M' N' : κ → Type*} [∀ k, AddCommGroup (M' k)] [∀ k, Module R (M' k)]
  [∀ k, AddCommGroup (N' k)] [∀ k, Module R (N' k)]

/-- A **coroot splitting** of a root pairing `P` into root pairings `Q k` on sets `s k` of roots
partitioning those of `P`: surjective linear maps from the coweights of `P` to those of `Q k`, which
preserve the values of the roots in `s k`, carry the coroots in `s k` to those of `Q k`, and kill
the other coroots. -/
structure CorootSplitting (P : RootPairing ι R M N) (s : κ → Set ι)
    (Q : ∀ k, RootPairing (s k) R (M' k) (N' k)) where
  /-- The projection of the coweights to the `k`-th part. -/
  proj (k : κ) : N →ₗ[R] N' k
  proj_surjective (k : κ) : Surjective (proj k)
  existsUnique_mem (i : ι) : ∃! k, i ∈ s k
  root'_proj (k : κ) (i : s k) (x : N) : (Q k).root' i (proj k x) = P.root' i x
  proj_coroot (k : κ) (i : s k) : proj k (P.coroot i) = (Q k).coroot i
  proj_coroot_of_notMem (k : κ) (i : ι) (hi : i ∉ s k) : proj k (P.coroot i) = 0

namespace CorootSplitting

attribute [simp] root'_proj proj_coroot

variable {P : RootPairing ι R M N} {s : κ → Set ι} {Q : ∀ k, RootPairing (s k) R (M' k) (N' k)}
  (S : P.CorootSplitting s Q)

/-- The projection to a part carries the affine reflections of that part to its affine
reflections. -/
@[simp]
theorem proj_affineCoreflection (k : κ) (i : s k) (c : R) (x : N) :
    S.proj k (P.affineCoreflection i c x) = (Q k).affineCoreflection i c (S.proj k x) := by
  rw [affineCoreflection_apply_eq_sub, affineCoreflection_apply_eq_sub, map_sub, map_smul,
    S.proj_coroot, S.root'_proj]

/-- The projection to a part is invariant under the affine reflections of the other parts. -/
theorem proj_affineCoreflection_of_notMem {k : κ} {i : ι} (hi : i ∉ s k) (c : R) (x : N) :
    S.proj k (P.affineCoreflection i c x) = S.proj k x := by
  rw [affineCoreflection_apply_eq_sub, map_sub, map_smul, S.proj_coroot_of_notMem k i hi,
    smul_zero, sub_zero]

/-- An affine automorphism of a part is determined by its composite with the projection. -/
private theorem ext_proj {k : κ} {g g' : N' k ≃ᵃ[R] N' k}
    (h : ∀ x, g (S.proj k x) = g' (S.proj k x)) : g = g' :=
  AffineEquiv.ext ((S.proj_surjective k).forall.mpr h)

private theorem exists_component (k : κ) (f : P.affineWeylGroup) :
    ∃ g : (Q k).affineWeylGroup, ∀ x, S.proj k (f.val x) = g.val (S.proj k x) := by
  induction f using P.affineWeylGroup_induction with
  | mem i c =>
    by_cases hi : i ∈ s k
    · exact ⟨⟨_, (Q k).affineCoreflection_mem_affineWeylGroup ⟨i, hi⟩ c⟩,
        S.proj_affineCoreflection k ⟨i, hi⟩ c⟩
    · exact ⟨1, S.proj_affineCoreflection_of_notMem hi c⟩
  | one => exact ⟨1, fun _ ↦ rfl⟩
  | mul f f' hf hf' =>
    obtain ⟨g, hg⟩ := hf
    obtain ⟨g', hg'⟩ := hf'
    exact ⟨g * g', fun x ↦ by simp [AffineEquiv.mul_def, hg, hg']⟩

/-- The homomorphism from the affine Weyl group to the product of those of the parts. -/
private noncomputable def toPi : P.affineWeylGroup →* ∀ k, (Q k).affineWeylGroup where
  toFun f k := (S.exists_component k f).choose
  map_one' := funext fun k ↦ Subtype.ext <| S.ext_proj fun x ↦
    ((S.exists_component k 1).choose_spec x).symm
  map_mul' f f' := funext fun k ↦ Subtype.ext <| S.ext_proj fun x ↦ by
    rw [← (S.exists_component k (f * f')).choose_spec x]
    simp [AffineEquiv.mul_def, ← (S.exists_component k f).choose_spec,
      ← (S.exists_component k f').choose_spec]

private theorem toPi_apply_proj (f : P.affineWeylGroup) (k : κ) (x : N) :
    (S.toPi f k).val (S.proj k x) = S.proj k (f.val x) :=
  ((S.exists_component k f).choose_spec x).symm

private theorem toPi_injective [Finite ι] [HasUniqueDiv N] : Injective S.toPi := by
  refine (injective_iff_map_eq_one _).mpr fun f hf ↦ Subtype.ext (AffineEquiv.ext fun x ↦ ?_)
  -- `f x - x` is in the span of the coroots, and every root vanishes on it
  have hspan : f.val x - x ∈ P.corootSpan R := by
    clear hf
    induction f using P.affineWeylGroup_induction generalizing x with
    | mem i c =>
      rw [affineCoreflection_apply_eq_sub, sub_sub_cancel_left]
      exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    | one => simp
    | mul f f' hf hf' =>
      simpa [AffineEquiv.mul_def] using add_mem (hf (f'.val x)) (hf' x)
  have hker : f.val x - x ∈ P.flip.corootKer := by
    refine mem_corootKer.mpr fun i ↦ ?_
    obtain ⟨k, hk, -⟩ := S.existsUnique_mem i
    have h := S.toPi_apply_proj f k x
    rw [hf] at h
    -- `P.flip.coroot'` is `P.root'` by definition
    change P.root' i (f.val x - x) = 0
    rw [← S.root'_proj k ⟨i, hk⟩, map_sub, ← h]
    simp
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp P.flip.disjoint_rootSpan_corootKer _ hspan hker)

private theorem toPi_affineCoreflection [DecidableEq κ] (k : κ) (i : s k) (c : ℤ) :
    S.toPi ⟨P.affineCoreflection i c, P.affineCoreflection_mem_affineWeylGroup i c⟩ =
      Pi.mulSingle k ⟨(Q k).affineCoreflection i c,
        (Q k).affineCoreflection_mem_affineWeylGroup i c⟩ := by
  refine funext fun j ↦ Subtype.ext (S.ext_proj fun x ↦ ?_)
  rw [toPi_apply_proj]
  by_cases hj : j = k
  · subst hj
    rw [Pi.mulSingle_eq_same]
    exact S.proj_affineCoreflection j i c x
  · rw [Pi.mulSingle_eq_of_ne hj]
    exact S.proj_affineCoreflection_of_notMem
      (fun hi ↦ hj ((S.existsUnique_mem i).unique hi i.property)) c x

private theorem toPi_surjective [Finite κ] : Surjective S.toPi := by
  classical
  exact surjective_of_mulSingle_affineCoreflection_mem_range fun k i c ↦
    ⟨_, S.toPi_affineCoreflection k i c⟩

variable [Finite ι] [Finite κ] [HasUniqueDiv N]

/-- **The affine Weyl group of a root pairing with a coroot splitting is the product of the affine
Weyl groups of the parts**, if there are finitely many roots and the coweights have unique division
by nonzero integers. -/
noncomputable def affineWeylGroupEquiv : P.affineWeylGroup ≃* ∀ k, (Q k).affineWeylGroup :=
  MulEquiv.ofBijective S.toPi ⟨S.toPi_injective, S.toPi_surjective⟩

/-- **The projection to a part intertwines an element of the affine Weyl group with its component.**
This determines the component: see
`RootPairing.CorootSplitting.affineWeylGroupEquiv_apply_eq_iff`. -/
@[simp]
theorem affineWeylGroupEquiv_apply_proj (f : P.affineWeylGroup) (k : κ) (x : N) :
    (S.affineWeylGroupEquiv f k : N' k ≃ᵃ[R] N' k) (S.proj k x) =
      S.proj k ((f : N ≃ᵃ[R] N) x) :=
  S.toPi_apply_proj f k x

/-- The `k`-th component of an element `f` of the affine Weyl group is the only element whose action
is intertwined with that of `f` by the projection. -/
theorem affineWeylGroupEquiv_apply_eq_iff {f : P.affineWeylGroup} {k : κ}
    {g : (Q k).affineWeylGroup} :
    S.affineWeylGroupEquiv f k = g ↔
      ∀ x, (g : N' k ≃ᵃ[R] N' k) (S.proj k x) = S.proj k ((f : N ≃ᵃ[R] N) x) := by
  refine ⟨?_, fun h ↦ Subtype.ext (S.ext_proj fun x ↦ ?_)⟩
  · rintro rfl
    exact S.affineWeylGroupEquiv_apply_proj f k
  · rw [affineWeylGroupEquiv_apply_proj, h]

/-- **The projection to a part intertwines the dot actions**, for the vectors `ρ` and its
projection. -/
theorem dotAction_affineWeylGroupEquiv_apply_proj (ρ : N) (f : P.affineWeylGroup) (k : κ) (x : N) :
    AffineEquiv.dotAction (S.proj k ρ) (S.affineWeylGroupEquiv f k : N' k ≃ᵃ[R] N' k)
        (S.proj k x) =
      S.proj k (AffineEquiv.dotAction ρ (f : N ≃ᵃ[R] N) x) := by
  rw [AffineEquiv.dotAction_apply, AffineEquiv.dotAction_apply, ← map_add,
    affineWeylGroupEquiv_apply_proj, map_sub]

/-- The affine reflections of a part correspond to those of the root pairing. -/
@[simp]
theorem affineWeylGroupEquiv_affineCoreflection [DecidableEq κ] (k : κ) (i : s k) (c : ℤ) :
    S.affineWeylGroupEquiv
        ⟨P.affineCoreflection i c, P.affineCoreflection_mem_affineWeylGroup i c⟩ =
      Pi.mulSingle k ⟨(Q k).affineCoreflection i c,
        (Q k).affineCoreflection_mem_affineWeylGroup i c⟩ :=
  S.toPi_affineCoreflection k i c

end CorootSplitting

end RootPairing
