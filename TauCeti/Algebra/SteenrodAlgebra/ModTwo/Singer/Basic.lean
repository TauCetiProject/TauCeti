/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RingTheory.Binomial

/-!
# The Singer construction at the prime 2

Let `M` be a module over the mod 2 Steenrod algebra. The *Singer construction* `R₊(M)` is the
suspension of `𝔽₂[x, x⁻¹] ⊗ M`, where `x` has degree one, with the action

`Sq^s (x^r ⊗ a) = ∑_{j ≤ s / 2} (r - j choose s - 2 j) x^(r + s - j) ⊗ Sq^j a`,

in which the binomial coefficients have integral upper argument. It comes with a natural linear map
`ε : R₊(M) → M`, the augmentation, given by `ε (x^r ⊗ a) = Sq^(r + 1) a` for `r ≥ -1` and by `0`
for `r < -1`. This file constructs `R₊(M)` (`TauCeti.SingerModule`) and `ε`, and shows that `R₊` is
an exact functor. The modules here need neither a grading nor an instability or finiteness
condition: the sum above is finite for every `M`.

When `M` is graded, so is `R₊(M)`, with `x^r ⊗ a` in degree `r + 1 + |a|`; the summand `1` is the
suspension. The squares raise degrees as they should, and `ε` preserves them.

## Main definitions

* `TauCeti.SingerModule`: the Singer construction, a module over the mod 2 Steenrod algebra.
* `TauCeti.SingerModule.single`, `TauCeti.SingerModule.coeff`, `TauCeti.SingerModule.support`: the
  elements `x^r ⊗ a`, the coefficient of `x^r`, and the exponents with nonzero coefficient.
* `TauCeti.SingerModule.map`: functoriality.
* `TauCeti.SingerModule.augmentation`: the augmentation `ε`.
* `TauCeti.SingerModule.grading`: the grading induced by a grading of `M`.

## Main results

* `TauCeti.SingerModule.steenrodSq_smul_single`: Singer's formula for the action.
* `TauCeti.SingerModule.map_exact`: the Singer construction preserves exact sequences.
* `TauCeti.SingerModule.augmentation_map`: the augmentation is natural.
* `TauCeti.SingerModule.augmentation_surjective`: the augmentation is surjective.
* `TauCeti.SingerModule.map_augmentation_grading`: the augmentation is surjective in every degree.

## The proof

That Singer's formula satisfies the Adem relations is checked in a larger group. Send `x^r ⊗ a` to
the series `∑_j x^(r - j) ⊗ Sq^j a`, which is infinite in the negative direction. This map is
injective, since it preserves leading terms. It takes Singer's formula to the action given by the
Cartan formula, with `Sq^i x^q = (q choose i) x^(q + i)`. The latter satisfies the Adem relations by
`TauCeti.isAdemFamily_sum_antidiagonal_choose_mul_choose_smul`; that the two correspond is
`TauCeti.ModTwoSteenrodAlgebra.sum_antidiagonal_choose_smul_steenrodSq_smul_eq`. The augmentation
is the coefficient of `x⁻¹` of the series. It is linear because `(-1 - i choose i)` is even for
`i > 0`.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.
-/

public section

noncomputable section

namespace TauCeti

open Finset ModTwoSteenrodAlgebra

section Additive

variable {M : Type*} [AddCommGroup M]

/-- The Singer construction `R₊(M)` at the prime `2`: finite sums of terms `x^r ⊗ a` with `r : ℤ`
and `a : M`. For a module `M` over the mod 2 Steenrod algebra it carries the twisted action of
`TauCeti.SingerModule.steenrodSq_smul_single`. -/
def SingerModule (M : Type*) [AddCommGroup M] : Type _ := ℤ →₀ M

namespace SingerModule

/-! ### Elements and coefficients

The declarations of this section are the interface to the underlying type `ℤ →₀ M`. -/

instance : AddCommGroup (SingerModule M) := inferInstanceAs (AddCommGroup (ℤ →₀ M))

/-- The element `x^r ⊗ a`. -/
def single (r : ℤ) : M →+ SingerModule M := Finsupp.singleAddHom r

/-- The coefficient of `x^r`. -/
def coeff (r : ℤ) : SingerModule M →+ M := FunLike.evalAddMonoidHom (ℤ →₀ M) r

/-- The coefficients of `x^r ⊗ a`. -/
theorem coeff_single (r s : ℤ) (a : M) : coeff s (single r a) = if r = s then a else 0 :=
  (Finsupp.single_apply (M := M)).trans (by simp only [eq_comm])

@[simp]
theorem coeff_single_self (r : ℤ) (a : M) : coeff r (single r a) = a := by simp [coeff_single]

@[simp]
theorem coeff_single_of_ne {r s : ℤ} (h : r ≠ s) (a : M) : coeff s (single r a) = 0 := by
  rw [coeff_single, ite_eq_right h]

/-- Elements of the Singer module agree if all their coefficients agree. -/
@[ext]
theorem ext {v w : SingerModule M} (h : ∀ r, coeff r v = coeff r w) : v = w := Finsupp.ext h

/-- Additive maps out of the Singer module agree if, for every `r`, their composites with
`a ↦ x^r ⊗ a` agree. -/
@[ext]
theorem addHom_ext {A : Type*} [AddZeroClass A] {f g : SingerModule M →+ A}
    (h : ∀ r, f.comp (single r) = g.comp (single r)) : f = g :=
  Finsupp.addHom_ext' h

/-- To prove a statement for all elements of the Singer module, it suffices to prove it for the
`x^r ⊗ a` and to show that it is closed under addition. -/
@[elab_as_elim]
theorem induction {motive : SingerModule M → Prop} (zero : motive 0)
    (add : ∀ v w, motive v → motive w → motive (v + w)) (single : ∀ r a, motive (single r a))
    (v : SingerModule M) : motive v :=
  Finsupp.induction_linear v zero add single

/-- The finite set of exponents `r` for which the coefficient of `x^r` is nonzero. -/
def support (v : SingerModule M) : Finset ℤ := Finsupp.support v

@[simp]
theorem mem_support_iff {v : SingerModule M} {r : ℤ} : r ∈ support v ↔ coeff r v ≠ 0 :=
  Finsupp.mem_support_iff

/-- An element of the Singer module is the finite sum of its terms `x^r ⊗ v_r`. -/
theorem sum_single_coeff (v : SingerModule M) : ∑ r ∈ support v, single r (coeff r v) = v :=
  Finsupp.sum_single v

/-- Functoriality of the Singer construction for additive maps. -/
private def mapHom {N : Type*} [AddCommGroup N] (f : M →+ N) : SingerModule M →+ SingerModule N :=
  Finsupp.mapRange.addMonoidHom f

private theorem coeff_mapHom {N : Type*} [AddCommGroup N] (f : M →+ N) (r : ℤ)
    (v : SingerModule M) : coeff r (mapHom f v) = f (coeff r v) :=
  Finsupp.mapRange_apply (hf := f.map_zero)

private theorem mapHom_injective {N : Type*} [AddCommGroup N] {f : M →+ N}
    (hf : Function.Injective f) : Function.Injective (mapHom f) :=
  Finsupp.mapRange_injective f f.map_zero hf

private theorem mapHom_surjective {N : Type*} [AddCommGroup N] {f : M →+ N}
    (hf : Function.Surjective f) : Function.Surjective (mapHom f) :=
  Finsupp.mapRange_surjective f f.map_zero hf

/-! ### Grading -/

/-- The grading of the Singer construction induced by a grading `ℳ` of `M`: the element `x^r ⊗ a`
with `a` of degree `e` has degree `r + 1 + e`. -/
def grading (ℳ : ℤ → AddSubgroup M) (d : ℤ) : AddSubgroup (SingerModule M) :=
  ⨅ r, (ℳ (d - 1 - r)).comap (coeff r)

section Grading

variable {ℳ : ℤ → AddSubgroup M} {d : ℤ}

/-- An element has degree `d` if and only if its coefficient of `x^r` has degree `d - 1 - r`. -/
theorem mem_grading_iff {v : SingerModule M} :
    v ∈ grading ℳ d ↔ ∀ r, coeff r v ∈ ℳ (d - 1 - r) := by
  simp [grading, AddSubgroup.mem_iInf]

/-- The element `x^r ⊗ a` has degree `d` if and only if `a` has degree `d - 1 - r`. -/
@[simp]
theorem single_mem_grading_iff {r : ℤ} {a : M} :
    single r a ∈ grading ℳ d ↔ a ∈ ℳ (d - 1 - r) := by
  rw [mem_grading_iff]
  refine ⟨fun h ↦ by simpa using h r, fun h t ↦ ?_⟩
  rw [coeff_single]
  split_ifs with hrt
  · exact hrt ▸ h
  · exact zero_mem _

end Grading

section Decomposition

variable (ℳ : ℤ → AddSubgroup M) [DirectSum.Decomposition ℳ]

/-- The elements `x^r ⊗ a` with `a` of degree `e`, as elements of degree `r + 1 + e`. -/
private def singleGrading (r e : ℤ) : ℳ e →+ grading ℳ (r + 1 + e) :=
  ((single r).comp (ℳ e).subtype).codRestrict _ fun a ↦
    single_mem_grading_iff.2 (by simp [show r + 1 + e - 1 - r = e by ring])

/-- The decomposition of an element of the Singer construction into homogeneous components. -/
private def decomposeHom : SingerModule M →+ DirectSum ℤ fun d ↦ grading ℳ d :=
  Finsupp.liftAddHom fun r ↦ (DirectSum.toAddMonoid fun e ↦
    (DirectSum.of (fun d ↦ grading ℳ d) (r + 1 + e)).comp (singleGrading ℳ r e)).comp
      (DirectSum.decomposeAddEquiv ℳ).toAddMonoidHom

private theorem decomposeHom_single (r e d : ℤ) (hd : r + 1 + e = d) (a : M) (ha : a ∈ ℳ e)
    (h : single r a ∈ grading ℳ d) :
    decomposeHom ℳ (single r a) = DirectSum.of (fun d ↦ grading ℳ d) d ⟨single r a, h⟩ := by
  subst hd
  refine (Finsupp.liftAddHom_apply_single _ r a).trans ?_
  simp [DirectSum.decompose_of_mem ℳ ha, singleGrading]

/-- A grading of `M` induces a grading of the Singer construction. -/
@[no_expose] instance instDecomposition : DirectSum.Decomposition (grading ℳ) :=
  .ofAddHom _ (decomposeHom ℳ)
    (addHom_ext fun r ↦ AddMonoidHom.ext fun a ↦ by
      induction a using DirectSum.Decomposition.inductionOn ℳ with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | @homogeneous e a =>
        have h : single r (a : M) ∈ grading ℳ (r + 1 + e) :=
          single_mem_grading_iff.2 (by simp [show r + 1 + e - 1 - r = e by ring])
        simp [decomposeHom_single ℳ r e _ rfl a a.property h])
    (DirectSum.addHom_ext fun d v ↦ by
      obtain ⟨v, hv⟩ := v
      have h (r : ℤ) : single r (coeff r v) ∈ grading ℳ d :=
        single_mem_grading_iff.2 (mem_grading_iff.1 hv r)
      have hv' : (⟨v, hv⟩ : grading ℳ d) = ∑ r ∈ support v,
          ⟨single r (coeff r v), h r⟩ :=
        Subtype.ext (by simpa using (sum_single_coeff v).symm)
      rw [hv', map_sum, map_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      simp [decomposeHom_single ℳ r _ d (by ring) _ (mem_grading_iff.1 hv r) (h r)])

/-- The coefficient of `x^r` in the component of degree `d` of `v` is the component of degree
`d - 1 - r` of the coefficient of `x^r` in `v`. -/
@[simp]
theorem coeff_decompose (r d : ℤ) (v : SingerModule M) :
    coeff r (DirectSum.decompose (grading ℳ) v d : SingerModule M) =
      DirectSum.decompose ℳ (coeff r v) (d - 1 - r) :=
  DirectSum.map_decompose_shift (grading ℳ) ℳ (coeff r) (fun e ↦ e - 1 - r)
    (fun _ _ h ↦ by lia) (fun _ _ h ↦ mem_grading_iff.1 h r) d v

/-- The component of degree `d` of `x^r ⊗ a` is `x^r ⊗ a'`, where `a'` is the component of degree
`d - 1 - r` of `a`. -/
@[simp]
theorem decompose_single (r d : ℤ) (a : M) :
    (DirectSum.decompose (grading ℳ) (single r a) d : SingerModule M) =
      single r (DirectSum.decompose ℳ a (d - 1 - r) : M) := by
  ext s
  obtain rfl | h := eq_or_ne r s
  · simp
  · simp [h]

end Decomposition

end SingerModule

end Additive

variable {M N P : Type*} [AddCommGroup M] [Module ModTwoSteenrodAlgebra M] [AddCommGroup N]
  [Module ModTwoSteenrodAlgebra N] [AddCommGroup P] [Module ModTwoSteenrodAlgebra P]

namespace SingerModule

/-- The additive map given by Singer's formula for `Sq^s (x^r ⊗ a)`. -/
private def sqHom (s : ℕ) : SingerModule M →+ SingerModule M :=
  Finsupp.liftAddHom fun r ↦ ∑ j ∈ range (s / 2 + 1), Ring.choose (r - j) (s - 2 * j) •
    (single (r + s - j)).comp (DistribSMul.toAddMonoidHom M (steenrodSq j))

private theorem sqHom_single (s : ℕ) (r : ℤ) (a : M) :
    sqHom s (single r a) = ∑ j ∈ range (s / 2 + 1),
      Ring.choose (r - j) (s - 2 * j) • single (r + s - j) (steenrodSq j • a) := by
  refine (Finsupp.liftAddHom_apply_single _ r a).trans ?_
  simp

/-- The map `x^r ⊗ a ↦ ∑ x^(r-j) ⊗ Sq^j a` into series which may be infinite in the
negative direction. -/
private def toSeries : SingerModule M →+ (ℤ → M) :=
  Finsupp.liftAddHom fun r ↦ AddMonoidHom.pi fun m ↦
    if m ≤ r then DistribSMul.toAddMonoidHom M (steenrodSq (r - m).toNat) else 0

private theorem toSeries_single (r m : ℤ) (a : M) :
    toSeries (single r a) m = if m ≤ r then steenrodSq (r - m).toNat • a else 0 := by
  refine (congrFun (Finsupp.liftAddHom_apply_single _ r a) m).trans ?_
  rw [AddMonoidHom.pi_apply]
  split_ifs <;> simp

/-- If `v` has no terms above `x^m`, then `v` and its image have the same coefficient of `x^m`. -/
private theorem toSeries_apply_of_forall_lt (v : SingerModule M) (m : ℤ)
    (hv : ∀ r, m < r → coeff r v = 0) : toSeries v m = coeff m v := by
  suffices h : ∀ r, toSeries (single r (coeff r v)) m = coeff m (single r (coeff r v)) by
    rw [← sum_single_coeff v, map_sum, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun r _ ↦ h r
  intro r
  rw [toSeries_single, coeff_single]
  rcases lt_trichotomy m r with hr | rfl | hr
  · rw [hv r hr, ite_eq_right hr.ne', smul_zero, ite_self]
  · simp
  · rw [ite_eq_right hr.not_ge, ite_eq_right hr.ne]

private theorem toSeries_injective : Function.Injective (toSeries (M := M)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  have hs : (support v).Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h ↦ ?_
    exact hne (by rw [← sum_single_coeff v, h, sum_empty])
  refine mem_support_iff.1 ((support v).max'_mem hs)
    ((toSeries_apply_of_forall_lt v _ fun r hr ↦ ?_).symm.trans (congrFun hv _))
  by_contra h
  exact ((support v).le_max' r (mem_support_iff.2 h)).not_gt hr

/-- The action on series given by the Cartan formula, with `Sq^i x^q = (q choose i) x^(q + i)`. -/
private def seriesSq (s : ℕ) : (ℤ → M) →+ (ℤ → M) :=
  AddMonoidHom.pi fun m ↦ ∑ ik ∈ antidiagonal s, Ring.choose (m - (ik.1 : ℕ)) ik.1 •
    (DistribSMul.toAddMonoidHom M (steenrodSq ik.2)).comp (Pi.evalAddMonoidHom _ (m - (ik.1 : ℕ)))

private theorem seriesSq_apply (s : ℕ) (F : ℤ → M) (m : ℤ) :
    seriesSq s F m = ∑ ik ∈ antidiagonal s, Ring.choose (m - (ik.1 : ℕ)) ik.1 •
      steenrodSq ik.2 • F (m - (ik.1 : ℕ)) := by
  simp [seriesSq]

/-- The action on series satisfies the Adem relations. -/
private theorem isAdemFamily_seriesSq (F : ℤ → M) :
    IsAdemFamily 2 fun i j ↦ seriesSq i (seriesSq j F) := by
  rw [isAdemFamily_two_iff fun F ↦ funext fun m ↦ ModTwoSteenrodAlgebra.two_nsmul_eq_zero (F m)]
  intro i j hij
  funext m
  let _ : Module (ZMod 2) M := AddCommGroup.zmodModule ModTwoSteenrodAlgebra.two_nsmul_eq_zero
  have h := (isAdemFamily_two_iff (ZModModule.char_nsmul_eq_zero 2)).1
    (isAdemFamily_sum_antidiagonal_choose_mul_choose_smul
      (b := fun e k l ↦ steenrodSq k • steenrodSq l • F (m - (e : ℕ)))
      (fun e ↦ isAdemFamily_steenrodSq_smul _) m) i j hij
  have h' (i j : ℕ) : seriesSq i (seriesSq j F) m = ∑ ii ∈ antidiagonal i, ∑ jj ∈ antidiagonal j,
      (Ring.choose (m - (ii.1 : ℕ)) ii.1 * Ring.choose (m - (ii.1 : ℕ) - (jj.1 : ℕ)) jj.1) •
        steenrodSq ii.2 • steenrodSq jj.2 • F (m - ((ii.1 + jj.1 : ℕ) : ℤ)) := by
    simp only [seriesSq_apply, smul_sum]
    refine sum_congr rfl fun ii _ ↦ sum_congr rfl fun jj _ ↦ ?_
    rw [smul_comm (steenrodSq ii.2), smul_smul, Nat.cast_add, sub_sub]
  simp only [Nat.cast_ofNat, Int.reduceSub, one_mul] at h
  simp only [Finset.sum_apply, Pi.smul_apply, h']
  exact h

/-- The coefficient of `x^(r + s - n)` in the image of `Sq^s (x^r ⊗ a)` under `toSeries`. -/
private theorem sum_range_choose_smul_ite_eq (s n : ℕ) (r : ℤ) (a : M) :
    (∑ j ∈ range (s / 2 + 1), Ring.choose (r - j) (s - 2 * j) •
      if j ≤ n then steenrodSq (n - j) • steenrodSq j • a else 0) =
    ∑ kl ∈ antidiagonal n, (if 2 * kl.2 ≤ s then Ring.choose (r - kl.2) (s - 2 * kl.2) else 0) •
      steenrodSq kl.1 • steenrodSq kl.2 • a := by
  rw [← sum_filter_of_ne (p := (· ≤ n))]
  · refine sum_of_injOn (fun j ↦ (n - j, j)) ?_ ?_ ?_ ?_
    · exact fun j _ j' _ h ↦ congrArg Prod.snd h
    · intro j hj
      simp only [mem_coe, mem_filter, mem_antidiagonal] at hj ⊢
      lia
    · rintro ⟨k, l⟩ h h'
      rw [mem_antidiagonal] at h
      refine (congrArg (· • _) (ite_eq_right fun hl ↦ h' ⟨l, ?_, ?_⟩)).trans (zero_smul _ _)
      · simp only [mem_coe, mem_filter, mem_range]; lia
      · simp only [Prod.mk.injEq]; lia
    · intro j hj
      rw [mem_filter, mem_range] at hj
      dsimp only
      rw [ite_eq_left (by lia), ite_eq_left (by lia)]
  · intro j _ hj
    by_contra h
    exact hj (by rw [ite_eq_right h, smul_zero])

/-- The coefficient of `x^(r + s - n)` in `Sq^s` of the image of `x^r ⊗ a` under `toSeries`. -/
private theorem sum_antidiagonal_choose_smul_ite_eq (s n : ℕ) (r : ℤ) (a : M) :
    (∑ ik ∈ antidiagonal s, Ring.choose (r + s - n - (ik.1 : ℕ)) ik.1 • steenrodSq ik.2 •
      if ik.2 ≤ n then steenrodSq (n - ik.2) • a else 0) =
    ∑ kl ∈ antidiagonal n, (if kl.1 ≤ s then Ring.choose (r - kl.2) (s - kl.1) else 0) •
      steenrodSq kl.1 • steenrodSq kl.2 • a := by
  rw [← sum_filter_of_ne (p := fun ik ↦ ik.2 ≤ n)]
  · refine sum_of_injOn (fun ik ↦ (ik.2, n - ik.2)) ?_ ?_ ?_ ?_
    · rintro ⟨i, k⟩ hi ⟨i', k'⟩ hi' h
      simp only [mem_coe, mem_filter, mem_antidiagonal, Prod.mk.injEq] at hi hi' h ⊢
      lia
    · intro ik hik
      simp only [mem_coe, mem_filter, mem_antidiagonal] at hik ⊢
      lia
    · rintro ⟨k, l⟩ h h'
      rw [mem_antidiagonal] at h
      refine (congrArg (· • _) (ite_eq_right fun hk ↦ h' ⟨(s - k, k), ?_, ?_⟩)).trans
        (zero_smul _ _)
      · simp only [mem_coe, mem_filter, mem_antidiagonal]; lia
      · simp only [Prod.mk.injEq]; lia
    · rintro ⟨i, k⟩ hik
      simp only [mem_filter, mem_antidiagonal] at hik
      dsimp only
      rw [ite_eq_left (by lia), ite_eq_left (by lia), show s - k = i by lia,
        show r - ((n - k : ℕ) : ℤ) = r + s - n - (i : ℕ) by lia]
  · rintro ⟨i, k⟩ _ h
    by_contra h'
    exact h (by rw [ite_eq_right h', smul_zero, smul_zero])

/-- The map `toSeries` takes Singer's formula to the Cartan formula: this is the comparison of the
coefficients of `x^m` for the element `x^r ⊗ a`. -/
private theorem sum_choose_smul_steenrodSq_smul_eq (s : ℕ) (r m : ℤ) (a : M) :
    (∑ j ∈ range (s / 2 + 1), Ring.choose (r - j) (s - 2 * j) •
      if m ≤ r + s - j then steenrodSq (r + s - j - m).toNat • steenrodSq j • a else 0) =
    ∑ ik ∈ antidiagonal s, Ring.choose (m - (ik.1 : ℕ)) ik.1 • steenrodSq ik.2 •
      if m - (ik.1 : ℕ) ≤ r then steenrodSq (r - (m - (ik.1 : ℕ))).toNat • a else 0 := by
  by_cases hn : m ≤ r + s
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = r + s - n := ⟨(r + s - m).toNat, by lia⟩
    calc
      _ = ∑ j ∈ range (s / 2 + 1), Ring.choose (r - j) (s - 2 * j) •
            if j ≤ n then steenrodSq (n - j) • steenrodSq j • a else 0 := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [show (r + s - j - (r + s - n)).toNat = n - j by lia]
        exact congrArg _ (ite_congr (by simp; lia) (fun _ ↦ rfl) fun _ ↦ rfl)
      _ = ∑ kl ∈ antidiagonal n,
            (if 2 * kl.2 ≤ s then Ring.choose (r - kl.2) (s - 2 * kl.2) else 0) •
              steenrodSq kl.1 • steenrodSq kl.2 • a := sum_range_choose_smul_ite_eq s n r a
      _ = ∑ kl ∈ antidiagonal n,
            (if kl.1 ≤ s then Ring.choose (r - kl.2) (s - kl.1) else 0) •
              steenrodSq kl.1 • steenrodSq kl.2 • a :=
        (sum_antidiagonal_choose_smul_steenrodSq_smul_eq n s r a).symm
      _ = ∑ ik ∈ antidiagonal s, Ring.choose (r + s - n - (ik.1 : ℕ)) ik.1 • steenrodSq ik.2 •
            if ik.2 ≤ n then steenrodSq (n - ik.2) • a else 0 :=
        (sum_antidiagonal_choose_smul_ite_eq s n r a).symm
      _ = _ := by
        refine sum_congr rfl fun ik hik ↦ ?_
        rw [mem_antidiagonal] at hik
        rw [show (r - (r + s - n - (ik.1 : ℕ))).toNat = n - ik.2 by lia]
        exact congrArg _ (congrArg _ (ite_congr (by simp; lia) (fun _ ↦ rfl) fun _ ↦ rfl))
  · rw [sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by lia), smul_zero],
      sum_eq_zero fun ik hik ↦ by
        rw [mem_antidiagonal] at hik
        rw [ite_eq_right (by lia), smul_zero, smul_zero]]

private theorem toSeries_sqHom (s : ℕ) (v : SingerModule M) :
    toSeries (sqHom s v) = seriesSq s (toSeries v) := by
  suffices h : (toSeries.comp (sqHom s) : SingerModule M →+ _) = (seriesSq s).comp toSeries from
    DFunLike.congr_fun h v
  refine addHom_ext fun r ↦ AddMonoidHom.ext fun a ↦ funext fun m ↦ ?_
  simp only [AddMonoidHom.comp_apply, sqHom_single, map_sum, map_zsmul, Finset.sum_apply,
    Pi.smul_apply, toSeries_single, seriesSq_apply]
  exact sum_choose_smul_steenrodSq_smul_eq s r m a

private theorem two_nsmul_eq_zero' (v : SingerModule M) : 2 • v = 0 :=
  ext fun r ↦ by rw [map_nsmul, ModTwoSteenrodAlgebra.two_nsmul_eq_zero, map_zero]

private theorem sqHom_zero (v : SingerModule M) : sqHom 0 v = v := by
  suffices h : (sqHom 0 : SingerModule M →+ _) = .id _ from DFunLike.congr_fun h v
  exact addHom_ext fun r ↦ AddMonoidHom.ext fun a ↦ by simp [sqHom_single]

private theorem isAdemFamily_sqHom (v : SingerModule M) :
    IsAdemFamily 2 fun i j ↦ sqHom i (sqHom j v) :=
  isAdemFamily_iff.2 fun i j hij ↦ toSeries_injective <| by
    simp only [map_sum, map_zsmul, toSeries_sqHom]
    exact isAdemFamily_iff.1 (isAdemFamily_seriesSq (toSeries v)) i j hij

/-- The Singer construction of a module over the mod 2 Steenrod algebra is a module over the mod 2
Steenrod algebra. The action is given by `TauCeti.SingerModule.steenrodSq_smul_single`. -/
@[no_expose] instance instModule : Module ModTwoSteenrodAlgebra (SingerModule M) :=
  moduleOfSteenrodSq two_nsmul_eq_zero' sqHom sqHom_zero isAdemFamily_sqHom

private theorem steenrodSq_smul_eq (s : ℕ) (v : SingerModule M) : steenrodSq s • v = sqHom s v :=
  moduleOfSteenrodSq_steenrodSq_smul _ _ _ _ s v

/-- The coefficient of `x⁻¹` of a series commutes with the squares. -/
private theorem seriesSq_apply_neg_one (s : ℕ) (F : ℤ → M) :
    seriesSq s F (-1) = steenrodSq s • F (-1) := by
  rw [seriesSq_apply, sum_eq_single (0, s)]
  · simp
  · rintro ⟨i, k⟩ hik hne
    rw [mem_antidiagonal] at hik
    have hi : i ≠ 0 := fun h ↦ hne (by simp only [Prod.mk.injEq]; lia)
    obtain ⟨c, hc⟩ : (2 : ℤ) ∣ Ring.choose (-1 - (i : ℤ)) i := by
      simpa only [one_mul, Nat.reduceAdd, Nat.cast_ofNat, neg_sub_comm] using
        Ring.natCast_dvd_choose_neg_natCast_sub_one (R := ℤ) 1 hi
    dsimp only
    rw [hc, mul_comm, mul_smul, ofNat_zsmul, ModTwoSteenrodAlgebra.two_nsmul_eq_zero, smul_zero]
  · intro h
    exact (h (by simp)).elim

/-- **Singer's formula** for the action of the Steenrod squares on `x^r ⊗ a`. -/
theorem steenrodSq_smul_single (s : ℕ) (r : ℤ) (a : M) :
    steenrodSq s • single r a = ∑ j ∈ range (s / 2 + 1),
      Ring.choose (r - j) (s - 2 * j) • single (r + s - j) (steenrodSq j • a) :=
  (steenrodSq_smul_eq s _).trans (sqHom_single s r a)

/-- Linear maps out of the Singer module agree if they agree on all `x^r ⊗ a`. The hypothesis is
stated on elements because `a ↦ x^r ⊗ a` is not linear over the Steenrod algebra. -/
@[ext]
theorem linearMap_ext {A : Type*} [AddCommMonoid A] [Module ModTwoSteenrodAlgebra A]
    {f g : SingerModule M →ₗ[ModTwoSteenrodAlgebra] A}
    (h : ∀ r a, f (single r a) = g (single r a)) : f = g :=
  LinearMap.toAddMonoidHom_injective <| addHom_ext fun r ↦ AddMonoidHom.ext fun a ↦ by
    simpa using h r a

/-- The coefficients of `Sq^s v`, for an arbitrary element `v` of the Singer module. -/
theorem coeff_steenrodSq_smul (s : ℕ) (t : ℤ) (v : SingerModule M) :
    coeff t (steenrodSq s • v) = ∑ j ∈ range (s / 2 + 1),
      Ring.choose (t - s) (s - 2 * j) • steenrodSq j • coeff (t - s + j) v := by
  induction v using induction with
  | zero => simp
  | add v w hv hw => simp only [smul_add, map_add, hv, hw, sum_add_distrib]
  | single r a =>
    simp only [steenrodSq_smul_single, map_sum, map_zsmul, coeff_single]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases h : r + s - j = t
    · rw [ite_eq_left h, ite_eq_left (by lia), show r - j = t - s by lia]
    · rw [ite_eq_right h, ite_eq_right (by lia), smul_zero, smul_zero, smul_zero]

/-- If all squares of positive degree vanish on `a`, then the squares act on `x^r ⊗ a` as they do on
the power `x^r`, by `Sq^s x^r = (r choose s) x^(r + s)`. -/
theorem steenrodSq_smul_single_of_forall {a : M} (ha : ∀ i, 0 < i → steenrodSq i • a = 0) (s : ℕ)
    (r : ℤ) : steenrodSq s • single r a = Ring.choose r s • single (r + s) a := by
  rw [steenrodSq_smul_single, sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [ha j (Nat.pos_of_ne_zero hj), map_zero, smul_zero]
  · simp

/-! ### Functoriality -/

/-- The linear map between Singer constructions induced by a linear map, `x^r ⊗ a ↦ x^r ⊗ f a`. -/
def map (f : M →ₗ[ModTwoSteenrodAlgebra] N) :
    SingerModule M →ₗ[ModTwoSteenrodAlgebra] SingerModule N :=
  linearMapOfSteenrodSq (mapHom f.toAddMonoidHom) fun s v ↦ ext fun t ↦ by
    simp only [coeff_steenrodSq_smul, coeff_mapHom, LinearMap.toAddMonoidHom_coe, map_sum,
      map_zsmul, map_smul]

private theorem coe_map (f : M →ₗ[ModTwoSteenrodAlgebra] N) :
    ⇑(map f) = mapHom f.toAddMonoidHom :=
  funext fun v ↦ by rw [map, linearMapOfSteenrodSq_apply]

@[simp]
theorem coeff_map (f : M →ₗ[ModTwoSteenrodAlgebra] N) (r : ℤ) (v : SingerModule M) :
    coeff r (map f v) = f (coeff r v) := by
  rw [coe_map, coeff_mapHom, LinearMap.toAddMonoidHom_coe]

@[simp]
theorem map_single (f : M →ₗ[ModTwoSteenrodAlgebra] N) (r : ℤ) (a : M) :
    map f (single r a) = single r (f a) :=
  ext fun s ↦ by simp only [coeff_map, coeff_single, apply_ite f, map_zero]

@[simp]
theorem map_id : map (LinearMap.id : M →ₗ[ModTwoSteenrodAlgebra] M) = LinearMap.id :=
  LinearMap.ext fun v ↦ ext fun r ↦ by simp

/-- The Singer construction is compatible with composition. -/
theorem map_comp (g : N →ₗ[ModTwoSteenrodAlgebra] P) (f : M →ₗ[ModTwoSteenrodAlgebra] N) :
    map (g ∘ₗ f) = map g ∘ₗ map f :=
  LinearMap.ext fun v ↦ ext fun r ↦ by simp

/-- The Singer construction preserves injective maps. -/
theorem map_injective {f : M →ₗ[ModTwoSteenrodAlgebra] N} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  rw [coe_map]
  exact mapHom_injective hf

/-- The Singer construction preserves surjective maps. -/
theorem map_surjective {f : M →ₗ[ModTwoSteenrodAlgebra] N} (hf : Function.Surjective f) :
    Function.Surjective (map f) := by
  rw [coe_map]
  exact mapHom_surjective hf

/-- The Singer construction preserves exact sequences. -/
theorem map_exact {f : M →ₗ[ModTwoSteenrodAlgebra] N} {g : N →ₗ[ModTwoSteenrodAlgebra] P}
    (h : Function.Exact f g) : Function.Exact (map f) (map g) := by
  refine fun w ↦ ⟨fun hw ↦ ?_, ?_⟩
  · have hw' (r : ℤ) : ∃ a, f a = coeff r w :=
      (h _).1 (by simpa using congrArg (coeff r) hw)
    choose a ha using hw'
    refine ⟨∑ r ∈ support w, single r (a r), ?_⟩
    simp only [map_sum, map_single, ha]
    exact sum_single_coeff w
  · rintro ⟨v, rfl⟩
    exact ext fun r ↦ by simp [h.apply_apply_eq_zero]

/-! ### Augmentation -/

/-- The augmentation `ε : R₊(M) → M` of the Singer construction, given by
`ε (x^r ⊗ a) = Sq^(r + 1) a` for `r ≥ -1` and by `0` for `r < -1`. -/
def augmentation : SingerModule M →ₗ[ModTwoSteenrodAlgebra] M :=
  linearMapOfSteenrodSq ((Pi.evalAddMonoidHom _ (-1)).comp toSeries) fun s v ↦ by
    simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, steenrodSq_smul_eq,
      toSeries_sqHom, seriesSq_apply_neg_one]

/-- The values of the augmentation on the elements `x^r ⊗ a`. -/
theorem augmentation_single (r : ℤ) (a : M) :
    augmentation (single r a) = if -1 ≤ r then steenrodSq (r + 1).toNat • a else 0 := by
  rw [augmentation, linearMapOfSteenrodSq_apply, AddMonoidHom.comp_apply,
    Pi.evalAddMonoidHom_apply, toSeries_single, sub_neg_eq_add]

/-- The map `a ↦ x⁻¹ ⊗ a` is a section of the augmentation. It is not linear in general. -/
@[simp]
theorem augmentation_single_neg_one (a : M) : augmentation (single (-1) a) = a := by
  simp [augmentation_single]

/-- The augmentation is surjective. -/
theorem augmentation_surjective : Function.Surjective (augmentation (M := M)) := fun a ↦
  ⟨single (-1) a, augmentation_single_neg_one a⟩

/-- The augmentation is natural. -/
theorem augmentation_map (f : M →ₗ[ModTwoSteenrodAlgebra] N) (v : SingerModule M) :
    augmentation (map f v) = f (augmentation v) := by
  induction v using induction with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single r a => simp only [map_single, augmentation_single, apply_ite f, map_smul, map_zero]

/-! ### Compatibility with gradings -/

section Grading

variable {ℳ : ℤ → AddSubgroup M} {d : ℤ}

/-- If `Sq^i` raises degrees in `M` by `i`, it does so in the Singer construction. -/
theorem steenrodSq_smul_mem_grading
    (hℳ : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e, steenrodSq i • a ∈ ℳ (e + i)) (s : ℕ)
    {v : SingerModule M} (hv : v ∈ grading ℳ d) : steenrodSq s • v ∈ grading ℳ (d + s) := by
  rw [mem_grading_iff] at hv ⊢
  intro t
  rw [coeff_steenrodSq_smul]
  refine sum_mem fun j _ ↦ zsmul_mem ?_ _
  have h := hℳ j _ _ (hv (t - s + j))
  rwa [show d - 1 - (t - s + j) + j = d + s - 1 - t by ring] at h

/-- If `Sq^i` raises degrees in `M` by `i`, the augmentation preserves degrees. -/
theorem augmentation_mem_of_mem_grading
    (hℳ : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e, steenrodSq i • a ∈ ℳ (e + i))
    {v : SingerModule M} (hv : v ∈ grading ℳ d) : augmentation v ∈ ℳ d := by
  rw [mem_grading_iff] at hv
  rw [← sum_single_coeff v, map_sum]
  refine sum_mem fun r _ ↦ ?_
  rw [augmentation_single]
  split_ifs with hr
  · have h := hℳ (r + 1).toNat _ _ (hv r)
    rwa [Int.toNat_of_nonneg (by lia), show d - 1 - r + (r + 1) = d by ring] at h
  · exact zero_mem _

/-- If `Sq^i` raises degrees in `M` by `i`, the augmentation maps the elements of degree `d` of the
Singer construction onto those of `M`. -/
theorem map_augmentation_grading
    (hℳ : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e, steenrodSq i • a ∈ ℳ (e + i)) (d : ℤ) :
    (grading ℳ d).map (augmentation (M := M)).toAddMonoidHom = ℳ d := by
  refine le_antisymm ?_ fun a ha ↦ ⟨single (-1) a, by simpa using ha, by simp⟩
  rintro _ ⟨v, hv, rfl⟩
  exact augmentation_mem_of_mem_grading hℳ hv

/-- The map induced by a degree-preserving linear map preserves degrees. -/
theorem map_mem_grading {𝒩 : ℤ → AddSubgroup N} {f : M →ₗ[ModTwoSteenrodAlgebra] N}
    (hf : ∀ e, ∀ a ∈ ℳ e, f a ∈ 𝒩 e) {v : SingerModule M} (hv : v ∈ grading ℳ d) :
    map f v ∈ grading 𝒩 d := by
  rw [mem_grading_iff] at hv ⊢
  exact fun r ↦ by simpa using hf _ _ (hv r)

end Grading

end SingerModule

end TauCeti
