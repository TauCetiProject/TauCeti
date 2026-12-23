/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.Gap
public import TauCeti.Data.Finset.GapIndex

/-!
# Bounds of a gap in a flag of kernels

For a flag in a finite projective module of constant rank `N`, neighboring kernels
bound the steps that can be inserted in a gap. The lower bound of the first gap is
zero and the upper bound of the last gap is the whole module. Their respective coranks
come from prepending `N` and appending zero to the retained list of quotient ranks.

`GrassmannianFlag.gap` constructs a `FlagRefinement.Gap` from a weakly decreasing
rank function and an increasing list of retained indices. Insertions may come from
any finite set of candidates. For example, between retained kernels of coranks four
and one, new coranks three and two give quotient ranks two and one in the rank-three
interval quotient. Import `FlagRefinement.Intrinsic` to apply
`Gap.intrinsicFamilyEquiv` to this gap and obtain the affine pullback.

The two span identities for `gapLower` and `gapUpper` let one restrict these kernels
along changes of affine chart.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians
(`Grassmannians.Refinement.OrderedBounds` and `OrderedGap`). Compare Qingyuan Jiang,
*Derived Grassmannians and derived Schur functors* (arXiv:2212.10488v3),
Corollary 4.34(3), in the classical case with quotient ranks in reverse order.
-/

public section

open Module.Grassmannian
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.GrassmannianFlag

noncomputable section

section Bounds

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  {m k N : ℕ} {p : Fin m → ℕ} (F : GrassmannianFlag A M p)
  (t : Fin (m + 1))

/-- The first retained kernel after a gap, or the whole module at the right end. -/
def gapUpper : G(Fin.snoc (α := fun _ ↦ ℕ) p 0 t, M; A) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) t
  · let V : G(0, M; A) := default
    exact { V with rankAtStalk_eq := fun x ↦ by rw [Fin.snoc_last, V.rankAtStalk_eq] }
  · exact { F.val j with
      rankAtStalk_eq := fun x ↦ by rw [Fin.snoc_castSucc, (F.val j).rankAtStalk_eq] }

/-- The kernels bounding the gaps on the right append the whole module to the flag. -/
@[simp] theorem toSubmodule_gapUpper :
    (F.gapUpper t).toSubmodule =
      Fin.snoc (α := fun _ ↦ Submodule A M) (fun j ↦ (F.val j).toSubmodule) ⊤ t := by
  cases t using Fin.lastCases <;> simp [gapUpper]

/-- After any extension of scalars, lying in the upper kernel is equivalent to
lying in every retained kernel after the gap. -/
theorem le_baseChange_toSubmodule_gapUpper_iff {B : Type*} [Semiring B] [Algebra A B]
    (W : Submodule B (B ⊗[A] M)) :
    W ≤ (F.gapUpper t).toSubmodule.baseChange B ↔
      ∀ j : Fin m, t.val ≤ j.val → W ≤ (F.val j).toSubmodule.baseChange B := by
  rw [toSubmodule_gapUpper]
  cases t using Fin.lastCases with
  | last => simp
  | cast i =>
    rw [Fin.snoc_castSucc, Fin.val_castSucc]
    exact ⟨fun h j hj ↦ h.trans (Submodule.baseChange_mono B (F.mono (Fin.le_def.mpr hj))),
      fun h ↦ h i le_rfl⟩

variable {B M' : Type*} [CommRing B] [AddCommGroup M'] [Module B M']
  {p' : Fin m → ℕ} (F' : GrassmannianFlag B M' p')

/-- Taking spans of images preserves the upper bound if it preserves the retained
kernels and the image of the entire module spans the target. -/
theorem toSubmodule_gapUpper_eq_span (f : M → M')
    (hf : Submodule.span B (Set.range f) = ⊤)
    (hF : ∀ j, (F'.val j).toSubmodule = Submodule.span B (f '' (F.val j).toSubmodule)) :
    (F'.gapUpper t).toSubmodule = Submodule.span B (f '' (F.gapUpper t).toSubmodule) := by
  rw [toSubmodule_gapUpper, toSubmodule_gapUpper]
  cases t using Fin.lastCases <;> simp [hf, hF]

variable [Module.Finite A M] [Module.Projective A M]
  (hN : ∀ x : PrimeSpectrum A, Module.rankAtStalk (R := A) M x = N)
  (hk : Fin.cons (α := fun _ ↦ ℕ) N p t = k)

/-- The last retained kernel before a gap, or zero at the left end.
The equality permits using the corank in a prescribed form such as a sum. -/
def gapLower : G(k, M; A) := by
  let U := (uniqueOfRankAtStalkEq hN).default
  refine Fin.cases (motive := fun t ↦ Fin.cons (α := fun _ ↦ ℕ) N p t = k → G(k, M; A))
    (fun h ↦ ?_) (fun j h ↦ ?_) t hk
  · rw [Fin.cons_zero] at h
    exact { U with rankAtStalk_eq := fun x ↦ (U.rankAtStalk_eq x).trans h }
  · rw [Fin.cons_succ] at h
    exact { F.val j with rankAtStalk_eq := fun x ↦ ((F.val j).rankAtStalk_eq x).trans h }

/-- The kernels bounding the gaps on the left prepend zero to the flag. -/
@[simp] theorem toSubmodule_gapLower :
    (F.gapLower t hN hk).toSubmodule =
      Fin.cons (α := fun _ ↦ Submodule A M) ⊥ (fun j ↦ (F.val j).toSubmodule) t := by
  cases t using Fin.cases <;> simp [gapLower, toSubmodule_eq_bot_of_rankAtStalk_eq hN]

/-- The neighboring kernels are nested, including the two outside gaps. -/
theorem toSubmodule_gapLower_le_gapUpper :
    (F.gapLower t hN hk).toSubmodule ≤ (F.gapUpper t).toSubmodule := by
  rw [toSubmodule_gapLower, toSubmodule_gapUpper]
  have hm : Monotone fun j ↦ (F.val j).toSubmodule := fun _ _ hij ↦ F.mono hij
  exact hm.cons_le_snoc (fun _ ↦ bot_le) (fun _ ↦ le_top) bot_le t

/-- After any extension of scalars, containing the lower kernel is equivalent to
containing every retained kernel before the gap. -/
theorem baseChange_toSubmodule_gapLower_le_iff {C : Type*} [Semiring C] [Algebra A C]
    (W : Submodule C (C ⊗[A] M)) :
    (F.gapLower t hN hk).toSubmodule.baseChange C ≤ W ↔
      ∀ j : Fin m, j.val < t.val → (F.val j).toSubmodule.baseChange C ≤ W := by
  rw [toSubmodule_gapLower]
  cases t using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Fin.cons_succ, Fin.val_succ]
    simp only [Nat.lt_succ_iff]
    exact ⟨fun h j hj ↦ (Submodule.baseChange_mono C (F.mono (Fin.le_def.mpr hj))).trans h,
      fun h ↦ h i le_rfl⟩

/-- Taking spans of images preserves the lower bound if it preserves the retained
kernels and the function preserves zero. -/
theorem toSubmodule_gapLower_eq_span [Module.Finite B M'] [Module.Projective B M']
    {k' N' : ℕ} (hN' : ∀ x : PrimeSpectrum B, Module.rankAtStalk (R := B) M' x = N')
    (hk' : Fin.cons (α := fun _ ↦ ℕ) N' p' t = k') (f : M → M') (hf : f 0 = 0)
    (hF : ∀ j, (F'.val j).toSubmodule = Submodule.span B (f '' (F.val j).toSubmodule)) :
    (F'.gapLower t hN' hk').toSubmodule =
      Submodule.span B (f '' (F.gapLower t hN hk).toSubmodule) := by
  rw [toSubmodule_gapLower, toSubmodule_gapLower]
  cases t using Fin.cases <;> simp [hf, hF]

end Bounds

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module.Finite A M] [Module.Projective A M]
  {m N : ℕ} {α : Type*} [LinearOrder α] {r : α → ℕ} {e : Fin m → α}
  (F : GrassmannianFlag A M (r ∘ e)) (he : StrictMono e) (q : Finset α) (t : Fin (m + 1))
  (hN : ∀ x : PrimeSpectrum A, Module.rankAtStalk (R := A) M x = N)

/-- The neighboring kernels and shifted ranks give a gap for the flag obtained
by inserting the previously unretained candidates of `q` in gap `t`. This includes
empty gaps and both outside gaps. Only retained ranks have to be bounded by `N`
to specify the endpoints. -/
theorem gap (hr : Antitone r) (hb : ∀ i, r (e i) ≤ N) :
    let d := he.gapSteps q t
    let h := (congrArg (fun g ↦ r ∘ g) d.entries_comp_retain.symm).trans
      (Function.comp_assoc r d.entries d.retain).symm
    let G : GrassmannianFlag A M ((r ∘ d.entries) ∘ d.retain) := h ▸ F
    FlagRefinement.Gap (G.baseChange A) (he.gapInsert q t)
      ((F.gapLower t hN (Nat.sub_add_cancel
        ((hr.comp_monotone he.monotone).snoc_le_cons hb (fun _ ↦ Nat.zero_le _)
          (Nat.zero_le N) t)).symm).baseChange A)
      ((F.gapUpper t).baseChange A) (he.gapRanks q t r) := by
  dsimp only
  refine ⟨he.isShuffle_gapSteps_retain_gapInsert q t, ?_, ?_, ?_, ?_⟩
  · funext i
    simp only [Function.comp_apply, he.gapRanks_add_snoc q t hr]
  · rw [toSubmodule_baseChange, toSubmodule_baseChange]
    exact Submodule.baseChange_mono A (F.toSubmodule_gapLower_le_gapUpper t hN _)
  · intro C _ _ f i W
    simp only [baseChange_val, map_baseChange, toSubmodule_baseChange,
      baseChange_toSubmodule_gapLower_le_iff, toSubmodule_eqRec, he.gapSteps_retain_lt_gapInsert]
  · intro C _ _ f i W
    simp only [baseChange_val, map_baseChange, toSubmodule_baseChange,
      le_baseChange_toSubmodule_gapUpper_iff, toSubmodule_eqRec, he.gapInsert_lt_gapSteps_retain]

end
end TauCeti.AlgebraicGeometry.GrassmannianFlag
