/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Jordan.Frame.Basic
public import TauCeti.Algebra.Jordan.Frame.Peirce
public import TauCeti.Algebra.Jordan.Simple.Basic
public import TauCeti.Algebra.Jordan.SpinFactor
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.Algebra.Jordan.Primitive
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Simplicity and Jordan frames of spin factors

Let `b` be a symmetric bilinear form on a vector space `W` over a field `K`. If `b` is nondegenerate
and `W` is not one-dimensional, the spin factor `K × W` is a simple Jordan algebra. Over a real
closed field a formally real spin factor is simple exactly when `W` is not one-dimensional. When `W`
is one-dimensional, the line through an idempotent other than `0` and `1` is a proper ideal.

Suppose that `2` is invertible. The idempotents of the spin factor other than `0` and `1` are the
elements `(1/2, v)` with `b v v = 1/4`. If there are any, they are its primitive idempotents, the
Jordan frames are the pairs `(1/2, v)`, `(1/2, -v)`, and the off-diagonal Peirce block of a frame
consists of the elements `(0, w)` with `b v w = 0`, a space of dimension `dim W - 1`. A formally
real spin factor over a real closed field with `W ≠ 0` has such elements.

So `Spin_n`, the spin factor of the dot product on `ℝⁿ`, is simple for `n ≠ 1`, and for `n ≥ 1` its
frames have two members and an off-diagonal block of dimension `n - 1`.

## Main results

* `TauCeti.Jordan.SpinFactor.isSimpleJordan`,
  `TauCeti.Jordan.SpinFactor.isSimpleJordan_iff`: simplicity of spin factors.
* `TauCeti.Jordan.SpinFactor.isIdempotentElem_iff`,
  `TauCeti.Jordan.SpinFactor.isPrimitiveIdempotent_iff`: the idempotents.
* `TauCeti.Jordan.SpinFactor.isJordanFrame_mk`,
  `TauCeti.Jordan.SpinFactor.card_eq_two_of_isJordanFrame`,
  `TauCeti.Jordan.SpinFactor.finrank_peirceBlock_add_one`: the Jordan frames.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Chapter II.3 and Corollary IV.1.5.
-/

public section

namespace TauCeti.Jordan.SpinFactor

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {b : LinearMap.BilinForm K W}

/-! ### Idempotents -/

section Idempotents

variable [Invertible (2 : K)]

/-- A vector `v` with `b v v = 1/4` pairs nontrivially with itself. -/
private theorem apply_ne_zero {v : W} (hv : b v v = ⅟2 * ⅟2) : b v ≠ 0 := fun h ↦ by
  rw [h, LinearMap.zero_apply] at hv
  exact mul_ne_zero (Invertible.ne_zero (⅟(2 : K))) (Invertible.ne_zero _) hv.symm

/-- The element `(1/2, v)` is idempotent when `b v v = 1/4`. -/
theorem isIdempotentElem_mk {v : W} (hv : b v v = ⅟2 * ⅟2) :
    IsIdempotentElem (mk b ⅟(2 : K) v) := by
  ext
  · simp only [fst_mul, fst_mk, snd_mk, hv]
    linear_combination ⅟(2 : K) * mul_invOf_self (2 : K)
  · simp only [snd_mul, fst_mk, snd_mk, ← add_smul, invOf_two_add_invOf_two, one_smul]

/-- The idempotents of a spin factor are `0`, `1` and the elements `(1/2, v)` with `b v v = 1/4`. -/
theorem isIdempotentElem_iff {x : SpinFactor b} :
    IsIdempotentElem x ↔ x = 0 ∨ x = 1 ∨ x.fst = ⅟2 ∧ b x.snd x.snd = ⅟2 * ⅟2 := by
  have h2 := mul_invOf_self (2 : K)
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hf : x.fst * x.fst + b x.snd x.snd = x.fst := congr(fst $h)
    have hs : x.fst • x.snd + x.fst • x.snd = x.snd := congr(snd $h)
    by_cases hx : x.snd = 0
    · rw [hx, map_zero, add_zero] at hf
      obtain hf | hf := (IsIdempotentElem.iff_eq_zero_or_one (p := x.fst)).1 hf
      exacts [.inl (SpinFactor.ext hf hx), .inr (.inl (SpinFactor.ext hf hx))]
    · have h' : (2 * x.fst - 1) • x.snd = 0 := by linear_combination (norm := module) hs
      have ht : x.fst = ⅟2 := by
        linear_combination ⅟(2 : K) * (smul_eq_zero.1 h').resolve_right hx - x.fst * h2
      refine .inr (.inr ⟨ht, ?_⟩)
      rw [ht] at hf
      linear_combination hf - ⅟(2 : K) * h2
  · rintro (rfl | rfl | ⟨h, h'⟩)
    · exact .zero
    · exact .one
    · rw [← mk_fst_snd x, h]
      exact isIdempotentElem_mk h'

variable [Fact b.IsSymm]

/-- The element `(1/2, v)` is a primitive idempotent when `b v v = 1/4`. -/
theorem isPrimitiveIdempotent_mk {v : W} (hv : b v v = ⅟2 * ⅟2) :
    IsPrimitiveIdempotent (mk b ⅟(2 : K) v) := by
  have h2 := mul_invOf_self (2 : K)
  refine isPrimitiveIdempotent_of_peirceSpace_one_eq_span (R := K)
    (fun h ↦ Invertible.ne_zero (⅟(2 : K)) congr(fst $h)) (le_antisymm (fun x hx ↦ ?_) ?_)
  · have h : ⅟(2 : K) • x.snd + x.fst • v = (1 : K) • x.snd :=
      congr(snd $(mem_peirceSpace.1 hx))
    refine Submodule.mem_span_singleton.2 ⟨2 * x.fst, SpinFactor.ext ?_ ?_⟩
    · simp only [fst_smul, fst_mk]
      linear_combination x.fst * h2
    · simp only [snd_smul, snd_mk]
      have h' : (2 * ⅟(2 : K)) • x.snd = x.snd := by rw [h2, one_smul]
      linear_combination (norm := module) (2 : K) • h - h'
  · rw [Submodule.span_singleton_le_iff_mem, mem_peirceSpace, one_smul]
    exact isIdempotentElem_mk hv

/-- If `b` takes the value `1/4` on the diagonal, the primitive idempotents of its spin factor are
the elements `(1/2, v)` with `b v v = 1/4`. -/
theorem isPrimitiveIdempotent_iff (h : ∃ v, b v v = ⅟2 * ⅟2) {x : SpinFactor b} :
    IsPrimitiveIdempotent x ↔ x.fst = ⅟2 ∧ b x.snd x.snd = ⅟2 * ⅟2 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain rfl | rfl | hx' := isIdempotentElem_iff.1 hx.isIdempotentElem
    · exact absurd rfl hx.ne_zero
    · -- The unit is not primitive, because `(1/2, v)` is a smaller idempotent.
      obtain ⟨v, hv⟩ := h
      obtain h | h := hx.eq_zero_or_eq (isIdempotentElem_mk hv) (one_mul _) (mul_one _)
      · exact absurd congr(fst $h) (Invertible.ne_zero (⅟(2 : K)))
      · have hv0 : v = 0 := congr(snd $h)
        exact absurd (by rw [hv0, map_zero]) (apply_ne_zero hv)
    · exact hx'
  · rw [← mk_fst_snd x, hx.1]
    exact isPrimitiveIdempotent_mk hx.2

/-! ### Jordan frames -/

/-- The two idempotents `(1/2, v)` and `(1/2, -v)` with `b v v = 1/4` form a Jordan frame. -/
theorem isJordanFrame_mk {v : W} (hv : b v v = ⅟2 * ⅟2) :
    IsJordanFrame ![mk b ⅟(2 : K) v, mk b ⅟(2 : K) (-v)] := by
  have hp (i : Fin 2) :
      IsPrimitiveIdempotent (![mk b ⅟(2 : K) v, mk b ⅟(2 : K) (-v)] i) := by
    fin_cases i
    exacts [isPrimitiveIdempotent_mk hv, isPrimitiveIdempotent_mk (by simpa using hv)]
  refine ⟨⟨fun i ↦ (hp i).ne_zero, fun i j h ↦ ?_, ?_⟩, hp⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | ext <;> simp [hv]
  · rw [Fin.sum_univ_two]
    ext
    · simpa using invOf_two_add_invOf_two (R := K)
    · simp

variable {ι : Type*} [Fintype ι] {c : ι → SpinFactor b}

/-- If `b` takes the value `1/4` on the diagonal, two members of a Jordan frame of its spin factor
sum to the unit. -/
theorem add_eq_one_of_isJordanFrame (h : ∃ v, b v v = ⅟2 * ⅟2) (hc : IsJordanFrame c) {i j : ι}
    (hij : i ≠ j) : c i + c j = 1 := by
  have hf (k : ι) : (c k).fst = ⅟2 := ((isPrimitiveIdempotent_iff h).1 (hc.isPrimitive k)).1
  have hs : (c i).fst • (c j).snd + (c j).fst • (c i).snd = 0 := congr(snd $(hc.orthogonal hij))
  rw [hf, hf, ← smul_add] at hs
  refine SpinFactor.ext ?_ ?_
  · rw [fst_add, hf, hf, invOf_two_add_invOf_two, fst_one]
  · rw [snd_add, add_comm, (smul_eq_zero.1 hs).resolve_left (Invertible.ne_zero _), snd_one]

/-- If `b` takes the value `1/4` on the diagonal, every Jordan frame of its spin factor has two
members. -/
theorem card_eq_two_of_isJordanFrame (h : ∃ v, b v v = ⅟2 * ⅟2) (hc : IsJordanFrame c) :
    Fintype.card ι = 2 := by
  classical
  have hf (k : ι) : (c k).fst = ⅟2 := ((isPrimitiveIdempotent_iff h).1 (hc.isPrimitive k)).1
  have h1 : ⅟(2 : K) ≠ 1 := fun h ↦ by
    have h' := invOf_two_add_invOf_two (R := K)
    rw [h] at h'
    exact one_ne_zero (add_eq_left.1 h')
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra hι
    have := not_nonempty_iff.1 hι
    exact zero_ne_one (congr(fst $(hc.sum_eq_one)).symm.trans (by simp)).symm
  obtain ⟨j, hji⟩ : ∃ j, j ≠ i := by
    by_contra! hι
    refine h1 ((hf i).symm.trans ?_)
    rw [← fst_one (b := b), ← hc.sum_eq_one, Fintype.sum_eq_single i fun k hk ↦ absurd (hι k) hk]
  refine Finset.card_eq_two.2 ⟨i, j, hji.symm, (Finset.eq_univ_iff_forall.2 fun k ↦ ?_).symm⟩
  by_contra hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hkj : c k = c j := add_left_cancel <|
    (add_eq_one_of_isJordanFrame h hc (Ne.symm hk.1)).trans
      (add_eq_one_of_isJordanFrame h hc hji.symm).symm
  have h0 : c k * c j = 0 := hc.orthogonal hk.2
  rw [hkj, (hc.isIdempotentElem j).eq] at h0
  exact (hc.isPrimitive j).ne_zero h0

/-- The Peirce half space of `(1/2, v)`, where `b v v = 1/4`, consists of the elements `(0, w)` with
`b v w = 0`. -/
theorem mem_peirceSpace_mk_invOf_two {v : W} (hv : b v v = ⅟2 * ⅟2) {x : SpinFactor b} :
    x ∈ peirceSpace K (mk b ⅟2 v) ⅟2 ↔ x.fst = 0 ∧ b v x.snd = 0 := by
  have hv0 : v ≠ 0 := fun h ↦ apply_ne_zero hv (by rw [h, map_zero])
  rw [mem_peirceSpace, SpinFactor.ext_iff]
  simp [hv0, and_comm]

/-- The Peirce half space of `(1/2, v)`, where `b v v = 1/4`, has dimension `dim W - 1`. -/
theorem finrank_peirceSpace_mk_invOf_two_add_one [Module.Finite K W] {v : W}
    (hv : b v v = ⅟2 * ⅟2) :
    Module.finrank K (peirceSpace K (mk b ⅟2 v) ⅟2) + 1 = Module.finrank K W := by
  -- The half space is the image of the kernel of `b v`.
  let f : W →ₗ[K] SpinFactor b := (toProd b).symm.toLinearMap ∘ₗ LinearMap.inr K K W
  have hf : Function.Injective f := (toProd b).symm.injective.comp LinearMap.inr_injective
  have h : peirceSpace K (mk b ⅟2 v) ⅟2 = (b v).ker.map f := by
    ext x
    rw [mem_peirceSpace_mk_invOf_two hv, Submodule.mem_map]
    constructor
    · exact fun hx ↦ ⟨x.snd, hx.2, SpinFactor.ext (by simp [f, hx.1]) (by simp [f])⟩
    · rintro ⟨w, hw, rfl⟩
      simpa [f] using hw
  rw [h, ← (Submodule.equivMapOfInjective f hf _).finrank_eq,
    Module.Dual.finrank_ker_add_one_of_ne_zero (apply_ne_zero hv)]

/-- If `b` takes the value `1/4` on the diagonal, the off-diagonal Peirce block of a Jordan frame of
its spin factor has dimension `dim W - 1`. -/
theorem finrank_peirceBlock_add_one [Module.Finite K W] [DecidableEq ι]
    (h : ∃ v, b v v = ⅟2 * ⅟2) (hc : IsJordanFrame c) {i j : ι} (hij : i ≠ j) :
    Module.finrank K (peirceBlock K c s(i, j)) + 1 = Module.finrank K W := by
  obtain ⟨hf, hv⟩ := (isPrimitiveIdempotent_iff h).1 (hc.isPrimitive i)
  have hci : c i = mk b ⅟2 (c i).snd := SpinFactor.ext hf rfl
  rw [peirceBlock_offDiag c hij, eq_sub_of_add_eq' (add_eq_one_of_isJordanFrame h hc hij),
    peirceSpace_one_sub, one_sub_invOf_two, inf_idem, hci]
  exact finrank_peirceSpace_mk_invOf_two_add_one hv

end Idempotents

variable [Fact b.IsSymm]

/-! ### Simplicity -/

/-- A Jordan ideal containing a vector `(0, u)` with `b u ≠ 0` is the whole spin factor. -/
private theorem eq_top_of_mk_zero_mem {I : Submodule K (SpinFactor b)} (hI : I.IsJordanIdeal)
    {u v : W} (h : b v u ≠ 0) (hu : mk b 0 u ∈ I) : I = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  have h1 : (1 : SpinFactor b) = (b v u)⁻¹ • (mk b 0 v * mk b 0 u) := by
    ext <;> simp [h]
  rw [← mul_one x, h1]
  exact hI.mul_mem_left x (I.smul_mem _ (hI.mul_mem_left _ hu))

/-- The spin factor of a nondegenerate symmetric form on a space that is not one-dimensional is a
simple Jordan algebra. -/
theorem isSimpleJordan (hb : b.Nondegenerate) (hW : Module.rank K W ≠ 1) :
    IsSimpleJordan K (SpinFactor b) where
  nontrivial := ⟨0, 1, fun h ↦ zero_ne_one congr(fst $h)⟩
  eq_bot_or_eq_top {I} hI := by
    refine or_iff_not_imp_left.2 fun hbot ↦ ?_
    obtain ⟨x, hxI, hx0⟩ := I.ne_bot_iff.1 hbot
    -- It is enough to find a nonzero vector in the ideal.
    have key {u : W} (hu : u ≠ 0) (hmem : mk b 0 u ∈ I) : I = ⊤ := by
      obtain ⟨v, hv⟩ : ∃ v, b v u ≠ 0 := by
        by_contra! h
        exact hu (hb.2 u h)
      exact eq_top_of_mk_zero_mem hI hv hmem
    by_cases ht : x.fst = 0
    · have hx : mk b 0 x.snd = x := SpinFactor.ext (by simp [ht]) rfl
      exact key (fun hu ↦ hx0 (SpinFactor.ext ht hu)) (hx ▸ hxI)
    by_cases hw : ∃ w, w ≠ 0 ∧ b w x.snd = 0
    · obtain ⟨w, hw0, hw⟩ := hw
      refine key (smul_ne_zero ht hw0) ?_
      have h : mk b 0 w * x = mk b 0 (x.fst • w) := by ext <;> simp [hw]
      exact h ▸ hI.mul_mem_left _ hxI
    -- Otherwise every vector is a multiple of `x.snd`, so `x` is a scalar.
    push Not at hw
    have hu : x.snd = 0 := by
      by_contra hu
      have huu : b x.snd x.snd ≠ 0 := fun h ↦ hw _ hu h
      refine hW (rank_eq_one x.snd hu fun w ↦ ⟨b w x.snd / b x.snd x.snd, ?_⟩)
      by_contra hne
      exact hw _ (sub_ne_zero.2 (Ne.symm hne)) (by simp [huu])
    refine eq_top_iff.2 fun y _ ↦ ?_
    have h : y = (x.fst⁻¹ • y) * x := by ext <;> simp [hu, ht, mul_right_comm]
    exact h ▸ hI.mul_mem_left _ hxI

/-! ### Formally real spin factors -/

section FormallyReal

variable [IsFormallyReal (SpinFactor b)]

/-- The form of a formally real spin factor is anisotropic. -/
theorem apply_self_ne_zero {u : W} (hu : u ≠ 0) : b u u ≠ 0 := fun h ↦ hu <| by
  have h' : mk b 0 u = 0 := IsFormallyReal.eq_zero_of_mul_self_eq_zero (by ext <;> simp [h])
  exact congr(snd $h')

variable [IsRealClosed K]

/-- In a formally real spin factor over a real closed field, `b u u` is a nonzero square for every
nonzero vector `u`. -/
theorem exists_mul_self_eq {u : W} (hu : u ≠ 0) : ∃ s : K, s ≠ 0 ∧ s * s = b u u := by
  have h0 := apply_self_ne_zero (b := b) hu
  obtain ⟨s, hs⟩ | ⟨s, hs⟩ := IsRealClosed.isSquare_or_isSquare_neg (b u u)
  · exact ⟨s, fun h ↦ h0 (by rw [hs, h, zero_mul]), hs.symm⟩
  · refine absurd ‹IsFormallyReal (SpinFactor b)›
      (not_isFormallyReal_of_mul_self_add_eq_zero (s := s) (u := u) ?_ ?_)
    · rw [← hs, neg_add_cancel]
    · rw [← hs]
      exact neg_ne_zero.2 h0

variable (b) in
/-- The form of a formally real spin factor over a real closed field takes the value `1/4` on the
diagonal when `W ≠ 0`. -/
theorem exists_apply_self_eq [Nontrivial W] [Invertible (2 : K)] : ∃ v, b v v = ⅟2 * ⅟2 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : W)
  obtain ⟨s, hs, h⟩ := exists_mul_self_eq (b := b) hu
  refine ⟨(⅟2 * s⁻¹) • u, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← h]
  field_simp

/-- A formally real spin factor `K × W` over a real closed field is simple exactly when `W` is not
one-dimensional. -/
theorem isSimpleJordan_iff : IsSimpleJordan K (SpinFactor b) ↔ Module.rank K W ≠ 1 := by
  refine ⟨fun hs hW ↦ ?_, isSimpleJordan <| LinearMap.BilinForm.nondegenerate_of_anisotropic _
    fun u hu ↦ by_contra fun h ↦ apply_self_ne_zero h hu⟩
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have : Nontrivial W := rank_pos_iff_nontrivial.1 (hW ▸ one_pos)
  obtain ⟨v, hv⟩ := exists_apply_self_eq b
  have hp := isPrimitiveIdempotent_mk hv
  have hv0 : v ≠ 0 := fun h ↦ apply_ne_zero hv (by rw [h, map_zero])
  have hspan := (finrank_eq_one_iff_of_ne_zero' v hv0).1
    (Module.rank_eq_one_iff_finrank_eq_one.1 hW)
  -- The line through `(1/2, v)` is a proper nonzero ideal.
  have hI : (K ∙ mk b ⅟2 v).IsJordanIdeal := by
    refine ⟨fun x y hy ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨r, hr⟩ := hspan x.snd
    refine Submodule.mem_span_singleton.2 ⟨a * (x.fst + ⅟2 * r), SpinFactor.ext ?_ ?_⟩
    · simp only [fst_smul, fst_mul, fst_mk, snd_smul, snd_mk, ← hr, map_smul, LinearMap.smul_apply,
        smul_eq_mul, hv]
      ring
    · simp only [fst_smul, fst_mk, snd_smul, snd_mul, snd_mk, ← hr]
      module
  obtain h | h := hs.eq_bot_or_eq_top hI
  · exact hp.ne_zero (Submodule.span_singleton_eq_bot.1 h)
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_top (x := 1))
    have ha0 : a = 0 := (smul_eq_zero.1 congr(snd $ha)).resolve_right hv0
    exact zero_ne_one (α := K) (by simpa [ha0] using congr(fst $ha))

end FormallyReal

/-- `Spin_n`, the spin factor of the dot product on `ℝⁿ`, is simple exactly when `n ≠ 1`. -/
theorem isSimpleJordan_dotProductBilin_iff (n : ℕ) :
    IsSimpleJordan ℝ (SpinFactor (dotProductBilin ℝ ℝ : LinearMap.BilinForm ℝ (Fin n → ℝ))) ↔
      n ≠ 1 := by
  have : IsFormallyReal (SpinFactor (dotProductBilin ℝ ℝ : LinearMap.BilinForm ℝ (Fin n → ℝ))) :=
    isFormallyReal fun u hu ↦ (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)).lt_of_ne
      (Ne.symm (mt dotProduct_self_eq_zero.1 hu))
  rw [isSimpleJordan_iff, rank_fin_fun, Nat.cast_ne_one]

end TauCeti.Jordan.SpinFactor
