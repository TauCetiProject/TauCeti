/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Forget
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.SingleStep
import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Classified
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Smoothness of flag bundles and forgetful morphisms

Let `E` be a vector bundle on a scheme `X`, and let `q` be any list of quotient ranks. The flag
bundle of `E` is smooth over `X`, and so are its morphisms to the relative Grassmannian of each step
and all morphisms that forget steps.

Suppose that `E` has constant rank and that the flag bundle is nonempty. Then the ranks `q` decrease
and are at most the rank of `E`, and a morphism that forgets one quotient is the Grassmannian bundle
of a successive quotient, by
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isPullback_flagFamilyStepLift`. The flag bundle is
therefore an iterated Grassmannian bundle. Smoothness needs neither assumption: it is local on `X`,
where the rank of `E` is locally constant, and it is trivial for the empty scheme.

If `E` has constant rank `N`, the flag bundle has relative dimension `∑ (qⱼ - qⱼ₊₁) * (N - qⱼ)`,
where the rank after the last one is zero. For example, for `N = 3` and the ranks `2, 1` it is
`1 * 1 + 1 * 2 = 3`.

## Main results

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.smooth_flagBundleToBase`: the flag bundle is
  smooth over the base.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.smooth_flagBundleForget`: the morphism retaining
  the steps indexed by any monotone map, allowing repetitions, is smooth.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.smooth_flagBundleπ`: the morphism to the
  relative Grassmannian of each step is smooth.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.smoothOfRelativeDimension_flagBundleToBase`:
  the relative dimension of the flag bundle.
* `smoothOfRelativeDimension_flagBundleForget_succAbove`, in the same namespace: the relative
  dimension of the morphism that forgets one quotient.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.9.4 for
  flag bundles and 9.9.8 for the morphisms that forget steps. There the kernels decrease along the
  list, so the quotient ranks run in the opposite order.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open Scheme.Modules

variable {X T : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)

section Step

variable {n N : ℕ} (q : Fin (n + 1) → ℕ) (i : Fin (n + 1))

/-- Let the rank of `E` be `N` along a family `F` of flags without the `i`th quotient. The scheme
`P` of flags that insert an `i`th quotient in `F` is smooth over the base `T` of the family, of
relative dimension `(q i - b) * (a - q i)`, where `a` and `b` are the ranks before and after `q i`.
For the first step `a` is `N`, and for the last step `b` is zero. -/
private theorem smoothOfRelativeDimension_of_isPullback_flagBundleForget_succAbove
    {P : Scheme.{u}} {F : T ⟶ E.obj.flagBundle (q ∘ i.succAbove)} {g : P ⟶ E.obj.flagBundle q}
    {p : P ⟶ T}
    (H : IsPullback g p (E.obj.flagBundleForget q (Fin.strictMono_succAbove i).monotone) F)
    (hE : ∀ x, E.rank ((F ≫ E.obj.flagBundleToBase _) x) = N) :
    SmoothOfRelativeDimension
      ((q i - Fin.snoc (α := fun _ ↦ ℕ) (q ∘ i.succAbove) 0 i) *
        (Fin.cons (α := fun _ ↦ ℕ) N (q ∘ i.succAbove) i - q i)) p := by
  rcases isEmpty_or_nonempty P with h | ⟨⟨z⟩⟩
  · exact ⟨fun x ↦ h.elim x⟩
  have hq := E.obj.antitone_of_nonempty_flagBundle ⟨g z⟩
  have hb (j) : q j ≤ N := by
    have h := H.w =≫ E.obj.flagBundleToBase _
    rw [Category.assoc, E.obj.flagBundleForget_toBase, Category.assoc] at h
    exact (E.le_rank_flagBundleToBase (g z) j).trans_eq <| by
      rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, hE]
  have hi : Fin.snoc (α := fun _ ↦ ℕ) (q ∘ i.succAbove) 0 i ≤ q i := by
    cases i using Fin.lastCases with
    | last => simp
    | cast j => simpa using hq j.castSucc_lt_succ.le
  have h := (E.flagFamilyGapBundle F hE (hq.comp_monotone (Fin.strictMono_succAbove i).monotone)
    (fun _ ↦ hb _) i).smoothOfRelativeDimension_grassmannianToBase
      (q i - Fin.snoc (α := fun _ ↦ ℕ) (q ∘ i.succAbove) 0 i)
      (E.rank_flagFamilyGapBundle F hE _ _ i)
  rw [tsub_tsub_tsub_cancel_right hi] at h
  have H' := E.isPullback_flagFamilyStepLift F hE hq (fun _ ↦ hb _) rfl
  rw [← H.isoIsPullback_hom_snd _ _ H']
  exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension _) _ _).2 h

/-- **Relative dimension of forgetting one quotient.** Let `E` have constant rank `N`. The morphism
that forgets the `i`th quotient of a flag is smooth of relative dimension `(q i - b) * (a - q i)`,
where `a` is the rank before `q i`, or `N` if `i` is the first step, and `b` is the rank after
`q i`, or zero if `i` is the last step. -/
theorem smoothOfRelativeDimension_flagBundleForget_succAbove (hE : ∀ x, E.rank x = N) :
    SmoothOfRelativeDimension
      ((q i - Fin.snoc (α := fun _ ↦ ℕ) (q ∘ i.succAbove) 0 i) *
        (Fin.cons (α := fun _ ↦ ℕ) N (q ∘ i.succAbove) i - q i))
      (E.obj.flagBundleForget q (Fin.strictMono_succAbove i).monotone) :=
  E.smoothOfRelativeDimension_of_isPullback_flagBundleForget_succAbove q i .of_id_fst fun _ ↦ hE _

/-- The morphism that forgets the `i`th quotient of a flag is smooth, for `E` of any rank. -/
private theorem smooth_flagBundleForget_succAbove :
    Smooth (E.obj.flagBundleForget q (Fin.strictMono_succAbove i).monotone) := by
  -- instance search does not find that `Smooth` is local on the target
  have := HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth)
  let r := E.rank.comap (E.obj.flagBundleToBase (q ∘ i.succAbove)).base.hom
  let U (N : ℕ) := (r.fiberClopens N).toOpens
  refine IsZariskiLocalAtTarget.of_iSup_eq_top U r.iSup_toOpens_fiberClopens fun N ↦ ?_
  obtain ⟨d, h⟩ : ∃ d, SmoothOfRelativeDimension d (E.obj.flagBundleForget q _ ∣_ U N) :=
    ⟨_, E.smoothOfRelativeDimension_of_isPullback_flagBundleForget_succAbove (N := N) q i
      (isPullback_morphismRestrict _ (U N)).flip fun x ↦ by
        rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply (U N) x]
        -- `Clopens.toOpens` keeps the carrier, so `x.property` is membership in the clopen fiber
        simpa only [r, LocallyConstant.coe_comap_apply] using
          (LocallyConstant.mem_fiberClopens (f := r)).1 x.property⟩
  exact SmoothOfRelativeDimension.smooth d _

end Step

variable {n : ℕ} (q : Fin n → ℕ)

/-- **Forgetting steps of a flag is smooth.** This is the morphism retaining the steps indexed by a
monotone map. -/
instance smooth_flagBundleForget {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) :
    Smooth (E.obj.flagBundleForget q he) := by
  induction n generalizing m with
  | zero =>
    have := E.obj.isIso_flagBundleForget q he fun j ↦ j.elim0
    infer_instance
  | succ n ih =>
    by_cases h : Function.Surjective e
    · have := E.obj.isIso_flagBundleForget q he h
      infer_instance
    -- `e` misses some `k`, so it factors through the map that forgets the `k`th quotient
    simp only [Function.Surjective, not_forall, not_exists] at h
    obtain ⟨k, hk⟩ := h
    choose e' he' using fun x ↦ Fin.exists_succAbove_eq (hk x)
    obtain rfl : e = k.succAbove ∘ e' := funext fun x ↦ (he' x).symm
    have hk' := Fin.strictMono_succAbove k
    have he'' : Monotone e' := fun _ _ h ↦ hk'.le_iff_le.1 (he h)
    have h₁ := E.smooth_flagBundleForget_succAbove q k
    have h₂ := ih (q ∘ k.succAbove) he''
    exact E.obj.flagBundleForget_comp q hk'.monotone he'' ▸ inferInstance

/-- The morphism from a flag bundle to the relative Grassmannian of any one step is smooth. -/
instance smooth_flagBundleπ (i : Fin n) : Smooth (E.obj.flagBundleπ q i) := by
  rw [← E.obj.flagBundleForget_flagBundleπ q (monotone_const (α := Fin 1) (c := i)) 0]
  infer_instance

/-- **The flag bundle of a vector bundle is smooth** over the base scheme. -/
instance smooth_flagBundleToBase : Smooth (E.obj.flagBundleToBase q) := by
  have he : Monotone (Fin.elim0 : Fin 0 → Fin n) := fun i ↦ i.elim0
  rw [← E.obj.flagBundleForget_toBase q he]
  infer_instance

/-- **Relative dimension of the flag bundle of a vector bundle.** If `E` has constant rank `N`, then
the bundle of flags of quotient ranks `q₀, …, qₙ₋₁` is smooth over the base scheme of relative
dimension `∑ (qⱼ - qⱼ₊₁) * (N - qⱼ)`, where `qₙ = 0`. -/
theorem smoothOfRelativeDimension_flagBundleToBase {N : ℕ} (hE : ∀ x, E.rank x = N) :
    SmoothOfRelativeDimension
      (∑ j, (q j - Fin.snoc (α := fun _ ↦ ℕ) q 0 j.succ) * (N - q j))
      (E.obj.flagBundleToBase q) := by
  induction n with
  | zero => simpa using inferInstanceAs (SmoothOfRelativeDimension 0 _)
  | succ n ih =>
    have h₁ := E.smoothOfRelativeDimension_flagBundleForget_succAbove q 0 hE
    have h₂ := ih (q ∘ Fin.succAbove 0)
    rw [← E.obj.flagBundleForget_toBase q (Fin.strictMono_succAbove 0).monotone,
      Fin.sum_univ_succ]
    have hs (j : Fin (n + 1)) : Fin.snoc (α := fun _ ↦ ℕ) (q ∘ Fin.succAbove 0) 0 j =
        Fin.snoc (α := fun _ ↦ ℕ) q 0 j.succ := by
      simpa only [Fin.succAbove_zero, Fin.tail_def, Function.comp_def] using
        (congrFun (Fin.tail_snoc q 0) j).symm
    simp only [hs, Fin.cons_zero, Function.comp_apply, Fin.zero_succAbove] at h₁ h₂
    exact smoothOfRelativeDimension_comp _ _ _ _

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
