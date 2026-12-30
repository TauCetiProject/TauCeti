/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.SteenrodAlgebra.Singer.Basic
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.Linarith

/-!
# The extended power filtration of the Singer construction

Let `p` be a prime and `M` a graded abelian group. In the Singer construction `R₊(M)`, let `F n` be
the subgroup spanned by the terms `t_r ⊗ a` with `a` homogeneous and `(p - 1) (|a| - n) ≤ r`. This
is an increasing filtration of `R₊(M)` with union `R₊(M)` and intersection zero.

The filtration comes from extended powers. Let `B` be a spectrum which is bounded below and has
finite mod `p` cohomology in each degree, and let `M = H^*(B)`. The cohomology of the extended power
`D_{C_p}(B)` contains classes `w_k ⊗ a^{⊗ p}` of degree `k + p |a|` for `k ≥ 0`, and in the colimit
of the groups `H^*(Σ^(1 + n) D_{C_p}(Σ^(-n) B))` over `n`, which is `R₊(M)`, the class
`w_k ⊗ (Σ^(-n) a)^{⊗ p}` corresponds to `t_r ⊗ a` with `r = k + (p - 1) (|a| - n)`, up to a unit. So
`F n` consists of the classes coming from stage `n`. These facts about spectra are only motivation:
nothing in this file depends on them.

If `M` is nonzero, then `R₊(M)` has nonzero elements of arbitrarily negative degree. In contrast,
each `F n` is bounded below if `M` is, and in that case it is finite in each degree if `M` is.

The definition and its properties are the same at all primes, and are stated here for an integer
`c`, which is `p - 1` in the applications. That the subgroups `F n` are stable under the Steenrod
algebra is proved in `TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Filtration` and
`TauCeti.Algebra.SteenrodAlgebra.OddPrime.Singer.Filtration`.

## Main definitions

* `TauCeti.SingerModule.filtration`: the subgroup `F n` for a grading of `M`.

## Main results

* `TauCeti.SingerModule.mem_filtration_iff`: the elements of `F n` in terms of coefficients.
* `TauCeti.SingerModule.iSup_filtration`, `TauCeti.SingerModule.iInf_filtration`: the
  filtration is exhaustive and separated.
* `TauCeti.SingerModule.coeff_eq_zero_of_mem_filtration_of_mem_grading`: a lower bound for `M`
  bounds the exponents `r` which occur in an element of `F n` of given degree.
* `TauCeti.SingerModule.eq_zero_of_mem_filtration_of_mem_grading`: a lower bound for `M` gives one
  for `F n`.
* `TauCeti.SingerModule.finite_filtration_inter_grading`: finiteness of `F n` in each degree.
* `TauCeti.SingerModule.filtration_comp_sub`: a suspension of `M` shifts the filtration.

## References

* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909.
-/

public section

noncomputable section

namespace TauCeti

namespace SingerModule

variable {M : Type*} [AddCommGroup M]

/-- The subgroup of the Singer construction spanned by the terms `t_r ⊗ a` with `a` homogeneous for
the grading `ℳ` and `c (|a| - n) ≤ r`. For the prime `p` one takes `c = p - 1`. -/
def filtration (ℳ : ℤ → AddSubgroup M) (c n : ℤ) : AddSubgroup (SingerModule M) :=
  ⨆ (r : ℤ) (e : ℤ) (_ : c * (e - n) ≤ r), (ℳ e).map (single r)

variable {ℳ : ℤ → AddSubgroup M} {c m n : ℤ}

/-- A subgroup contains `filtration ℳ c n` if and only if it contains the terms `t_r ⊗ a` with `a`
homogeneous and `c (|a| - n) ≤ r`. -/
theorem filtration_le_iff {U : AddSubgroup (SingerModule M)} :
    filtration ℳ c n ≤ U ↔ ∀ r e, c * (e - n) ≤ r → ∀ a ∈ ℳ e, single r a ∈ U := by
  simp only [filtration, iSup_le_iff, AddSubgroup.map_le_iff_le_comap]
  simp only [IsMemLE.le_iff_mem_imp_mem, AddSubgroup.mem_comap]

/-- The term `t_r ⊗ a` with `a` of degree `e` lies in the filtration step `n` if
`c (e - n) ≤ r`. -/
theorem single_mem_filtration {r e : ℤ} (h : c * (e - n) ≤ r) {a : M} (ha : a ∈ ℳ e) :
    single r a ∈ filtration ℳ c n :=
  filtration_le_iff.1 le_rfl r e h a ha

/-- An additive map sends the filtration step `n` into a subgroup `U` if it sends the terms
`t_r ⊗ a` with `a` homogeneous and `c (|a| - n) ≤ r` into `U`. -/
theorem map_mem_of_mem_filtration {X : Type*} [AddGroup X] (g : SingerModule M →+ X)
    {U : AddSubgroup X} (h : ∀ r e, c * (e - n) ≤ r → ∀ a ∈ ℳ e, g (single r a) ∈ U)
    {v : SingerModule M} (hv : v ∈ filtration ℳ c n) : g v ∈ U :=
  AddSubgroup.mem_comap.1 <| filtration_le_iff.2
    (fun r e hr a ha ↦ AddSubgroup.mem_comap.2 (h r e hr a ha)) hv

/-- The filtration is increasing. -/
theorem monotone_filtration (hc : 0 ≤ c) : Monotone (filtration ℳ c) := fun m n hmn ↦
  filtration_le_iff.2 fun _ _ h _ ha ↦ single_mem_filtration
    ((mul_le_mul_of_nonneg_left (by lia) hc).trans h) ha

/-- For the grading of the `k`-fold suspension of `M`, the filtration is shifted by `k`. -/
theorem filtration_comp_sub (ℳ : ℤ → AddSubgroup M) (c n k : ℤ) :
    filtration (fun e ↦ ℳ (e - k)) c n = filtration ℳ c (n - k) := by
  refine le_antisymm (filtration_le_iff.2 fun r e h a ha ↦ single_mem_filtration ?_ ha)
    (filtration_le_iff.2 fun r e h a ha ↦ single_mem_filtration (e := e + k) ?_ (by simpa using ha))
  · rwa [show e - k - (n - k) = e - n by ring]
  · rwa [show e + k - n = e - (n - k) by ring]

/-! ### Functoriality -/

section Map

variable {N : Type*} [AddCommGroup N] {𝒩 : ℤ → AddSubgroup N} {f : M →+ N}

/-- The map induced by a degree-preserving additive map preserves the filtration. -/
theorem mapAddHom_mem_filtration (hf : ∀ e, ∀ a ∈ ℳ e, f a ∈ 𝒩 e) {v : SingerModule M}
    (hv : v ∈ filtration ℳ c n) : mapAddHom f v ∈ filtration 𝒩 c n :=
  map_mem_of_mem_filtration _ (fun r e hr a ha ↦ by
    simpa using single_mem_filtration hr (hf e a ha)) hv

/-- If `f` maps the elements of degree `e` of `M` onto those of `N`, for every `e`, then `mapAddHom`
maps each step of the filtration onto the corresponding one. -/
theorem map_mapAddHom_filtration (hf : ∀ e, (ℳ e).map f = 𝒩 e) :
    (filtration ℳ c n).map (mapAddHom f) = filtration 𝒩 c n := by
  refine le_antisymm (AddSubgroup.map_le_iff_le_comap.2 fun v hv ↦
    mapAddHom_mem_filtration (fun e a ha ↦ hf e ▸ AddSubgroup.mem_map_of_mem f ha) hv)
    (filtration_le_iff.2 fun r e hr b hb ↦ ?_)
  obtain ⟨a, ha, rfl⟩ := hf e ▸ hb
  exact ⟨single r a, single_mem_filtration hr ha, mapAddHom_single f r a⟩

end Map

/-! ### The filtration in terms of coefficients -/

section Decomposition

variable [DirectSum.Decomposition ℳ]

/-- An element lies in the filtration step `n` if and only if its coefficient of `t_r` only has
components in degrees `e` with `c (e - n) ≤ r`. -/
theorem mem_filtration_iff {v : SingerModule M} : v ∈ filtration ℳ c n ↔
    ∀ r e, r < c * (e - n) → (DirectSum.decompose ℳ (coeff r v) e : M) = 0 := by
  classical
  refine ⟨fun hv r e hr ↦ ?_, fun h ↦ ?_⟩
  · let g : SingerModule M →+ M :=
      .mk' (fun w ↦ (DirectSum.decompose ℳ (coeff r w) e : M)) fun _ _ ↦ by simp
    have hg : g v ∈ (⊥ : AddSubgroup M) := map_mem_of_mem_filtration g (fun s d hs a ha ↦ by
      rw [AddSubgroup.mem_bot, AddMonoidHom.mk'_apply]
      obtain rfl | hsr := eq_or_ne s r
      · rw [coeff_single_self, DirectSum.decompose_of_mem_ne ℳ ha]
        rintro rfl
        exact hs.not_gt hr
      · simp [hsr]) hv
    simpa only [AddSubgroup.mem_bot, g, AddMonoidHom.mk'_apply] using hg
  · refine mem_of_forall_single_decompose_mem (ℳ := ℳ) fun r e ↦ ?_
    obtain hr | hr := lt_or_ge r (c * (e - n))
    · simp [h r e hr]
    · exact single_mem_filtration hr (SetLike.coe_mem _)

/-- For an element `v` of degree `d`, only the coefficients with `c (d - 1 - r - n) ≤ r` can be
nonzero if `v` lies in the filtration step `n`, and this characterizes such `v`. -/
theorem mem_filtration_iff_of_mem_grading {d : ℤ} {v : SingerModule M} (hv : v ∈ grading ℳ d) :
    v ∈ filtration ℳ c n ↔ ∀ r, r < c * (d - 1 - r - n) → coeff r v = 0 := by
  rw [mem_grading_iff] at hv
  rw [mem_filtration_iff]
  refine ⟨fun h r hr ↦ ?_, fun h r e hr ↦ ?_⟩
  · rw [← h r _ hr, DirectSum.decompose_of_mem_same ℳ (hv r)]
  · obtain rfl | he := eq_or_ne (d - 1 - r) e
    · simp [h r hr]
    · exact DirectSum.decompose_of_mem_ne ℳ (hv r) he

/-- The steps of the filtration are homogeneous. -/
theorem isHomogeneous_filtration :
    DirectSum.SetLike.IsHomogeneous (grading ℳ) (filtration ℳ c n) := fun d v hv ↦ by
  rw [mem_filtration_iff] at hv ⊢
  intro r e hr
  rw [coeff_decompose]
  obtain rfl | he := eq_or_ne (d - 1 - r) e
  · rw [DirectSum.decompose_of_mem_same ℳ (SetLike.coe_mem _), hv r _ hr]
  · exact DirectSum.decompose_of_mem_ne ℳ (SetLike.coe_mem _) he

/-- Every element of the Singer construction lies in a step of the filtration, and the index of the
step can be taken to be a natural number. -/
theorem exists_natCast_mem_filtration (hc : 0 < c) (v : SingerModule M) :
    ∃ n : ℕ, v ∈ filtration ℳ c n := by
  have hdir : Directed (· ≤ ·) fun n : ℕ ↦ filtration ℳ c n :=
    ((monotone_filtration hc.le).comp Nat.mono_cast).directed_le
  refine (AddSubgroup.mem_iSup_of_directed hdir).1 ?_
  refine mem_of_forall_single_decompose_mem (ℳ := ℳ) fun r e ↦
    AddSubgroup.mem_iSup_of_mem (e + |r|).toNat ?_
  refine single_mem_filtration ?_ (SetLike.coe_mem _)
  have h := mul_le_mul_of_nonneg_left (show e - (e + |r|).toNat ≤ -|r| by lia) hc.le
  have := mul_le_mul_of_nonneg_right (show 1 ≤ c by lia) (abs_nonneg r)
  linarith [neg_abs_le r]

variable (ℳ) in
/-- The filtration exhausts the Singer construction. -/
theorem iSup_filtration (hc : 0 < c) : ⨆ n, filtration ℳ c n = ⊤ :=
  top_unique fun v _ ↦ have ⟨n, hn⟩ := exists_natCast_mem_filtration (ℳ := ℳ) hc v
    AddSubgroup.mem_iSup_of_mem (n : ℤ) hn

variable (ℳ) in
/-- The steps of the filtration have intersection zero. -/
theorem iInf_filtration (hc : 0 < c) : ⨅ n, filtration ℳ c n = ⊥ := by
  refine eq_bot_iff.2 fun v hv ↦ mem_of_forall_single_decompose_mem (ℳ := ℳ) fun r e ↦ ?_
  rw [mem_filtration_iff.1 (AddSubgroup.mem_iInf.1 hv (e - |r| - 1)) r e ?_, map_zero]
  · exact zero_mem _
  have := mul_le_mul_of_nonneg_right (show 1 ≤ c by lia) (show 0 ≤ |r| + 1 by positivity)
  linarith [le_abs_self r]

end Decomposition

/-! ### Boundedness and finiteness -/

/-- If `M` vanishes in degrees below `b`, then for an element of degree `d` in the filtration step
`n` only the coefficients of `t_r` with `c (b - n) ≤ r ≤ d - 1 - b` can be nonzero. -/
theorem coeff_eq_zero_of_mem_filtration_of_mem_grading (hc : 0 ≤ c) {b d r : ℤ}
    (hb : ∀ e < b, ℳ e = ⊥) (hr : r ∉ Set.Icc (c * (b - n)) (d - 1 - b)) {v : SingerModule M}
    (hv : v ∈ filtration ℳ c n) (hvd : v ∈ grading ℳ d) : coeff r v = 0 := by
  obtain he | he := lt_or_ge (d - 1 - r) b
  · simpa [hb _ he] using mem_grading_iff.1 hvd r
  · have hr' : r < c * (b - n) := not_le.1 fun h ↦ hr ⟨h, by lia⟩
    refine AddSubgroup.mem_bot.1 (map_mem_of_mem_filtration (coeff r) (fun s e hs a ha ↦ ?_) hv)
    rw [AddSubgroup.mem_bot]
    obtain rfl | hsr := eq_or_ne s r
    · have heb : e < b := by
        by_contra! h
        linarith [mul_le_mul_of_nonneg_left (show b - n ≤ e - n by lia) hc]
      simpa [hb e heb] using ha
    · exact coeff_single_of_ne hsr a

/-- If `M` vanishes in degrees below `b`, then the filtration step `n` vanishes in degrees below
`1 + b + c (b - n)`. -/
theorem eq_zero_of_mem_filtration_of_mem_grading (hc : 0 ≤ c) {b d : ℤ} (hb : ∀ e < b, ℳ e = ⊥)
    (hd : d < 1 + b + c * (b - n)) {v : SingerModule M} (hv : v ∈ filtration ℳ c n)
    (hvd : v ∈ grading ℳ d) : v = 0 := by
  ext r
  rw [map_zero]
  exact coeff_eq_zero_of_mem_filtration_of_mem_grading hc hb
    (fun h ↦ by linarith [h.1.trans h.2]) hv hvd

/-- If `M` vanishes in degrees below `b` and is finite in each degree, then every step of the
filtration is finite in each degree. -/
theorem finite_filtration_inter_grading (hc : 0 ≤ c) {b : ℤ} (hb : ∀ e < b, ℳ e = ⊥)
    (hfin : ∀ e, (ℳ e : Set M).Finite) (n d : ℤ) :
    ((filtration ℳ c n : Set (SingerModule M)) ∩ grading ℳ d).Finite := by
  -- The coefficient of `t_r` in an element of the intersection vanishes unless `r` lies in `I`.
  let I := Set.Icc (c * (b - n)) (d - 1 - b)
  have : Finite I := (Set.finite_Icc _ _).to_subtype
  refine Set.Finite.of_injOn (f := fun v (r : I) ↦ coeff r v)
    (t := {g | ∀ r : I, g r ∈ (ℳ (d - 1 - r) : Set M)})
    (fun v hv (r : I) ↦ mem_grading_iff.1 hv.2 r) (fun v hv w hw h ↦ ext fun r ↦ ?_)
    (Set.Finite.pi' fun r : I ↦ hfin (d - 1 - r))
  by_cases hr : r ∈ I
  · exact congrFun h ⟨r, hr⟩
  · rw [coeff_eq_zero_of_mem_filtration_of_mem_grading hc hb hr hv.1 hv.2,
      coeff_eq_zero_of_mem_filtration_of_mem_grading hc hb hr hw.1 hw.2]

/-- The form of `finite_filtration_inter_grading` for a module over a finite ring which is graded by
submodules, finitely generated in each degree. -/
theorem finite_filtration_inter_grading_toAddSubgroup {R : Type*} [Ring R] [Finite R] [Module R M]
    {𝒢 : ℤ → Submodule R M} [∀ e, Module.Finite R (𝒢 e)] (hc : 0 ≤ c) {b : ℤ}
    (hb : ∀ e < b, 𝒢 e = ⊥) (n d : ℤ) :
    ((filtration (fun e ↦ (𝒢 e).toAddSubgroup) c n : Set (SingerModule M)) ∩
      grading (fun e ↦ (𝒢 e).toAddSubgroup) d).Finite :=
  finite_filtration_inter_grading hc (b := b) (fun e he ↦ by simp [hb e he])
    (fun e ↦ have : Finite (𝒢 e) := Module.finite_of_finite R
      (𝒢 e : Set M).toFinite) n d

end SingerModule

end TauCeti
