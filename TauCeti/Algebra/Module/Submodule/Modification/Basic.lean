/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.Algebra.Module.LocalizedModule.Saturation

/-!
# Modifications of submodules along an ideal

Let `V` be a module over a commutative ring `R` and let `I` be an ideal of `R`. Two submodules `L`
and `M` of `V` are *modifications of each other along `I`* if `I ^ n • L ≤ M` and `I ^ n • M ≤ L`
for some `n`. If `V` is the generic fibre of a vector bundle on `Spec R`, then `L` and `M` are two
vector bundles with the same generic fibre, and the condition says that the identity of `V` is an
isomorphism of `L` with `M` away from the closed subset `V(I)`, meromorphic along it.

The formulation by powers of `I` needs no localization and no finiteness. For finitely generated
`L`, `M` and `I` it is equivalent to `L` and `M` having the same localization at every prime not
containing `I` (`Submodule.isModificationAlong_iff_forall_prime`).

## Main definitions

* `Submodule.IsModificationAlong`: the relation. It is an equivalence relation on submodules.

## Main statements

* `Submodule.IsModificationAlong.of_pow_le`: the relation only becomes weaker when `I` is replaced
  by an ideal with a power in `I`. So it depends only on the closed subset `V(I)` if the ideals are
  finitely generated.
* `Submodule.IsModificationAlong.mul`: modifications along `I` and along `J` compose to a
  modification along `I * J`.
* `Submodule.IsModificationAlong.sup`: a modification along `I` and along `J` is one along `I ⊔ J`.
  In particular submodules that are modifications of each other along two coprime ideals are equal
  (`Submodule.IsModificationAlong.eq_of_isCoprime`).
* `Submodule.IsModificationAlong.span_image`: the relation is preserved by extension of scalars. The
  extensions agree if `I` generates the unit ideal
  (`Submodule.IsModificationAlong.span_image_eq`).

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*][FarguesScholze],
  III.3, for modifications of bundles that are meromorphic along a divisor.
-/

public section

namespace Submodule

variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W] {I J : Ideal R} {L M N L' M' : Submodule R V}

/-- Two submodules `L` and `M` are **modifications of each other along the ideal `I`** if some power
of `I` multiplies each of them into the other. -/
def IsModificationAlong (I : Ideal R) (L M : Submodule R V) : Prop :=
  ∃ n : ℕ, I ^ n • L ≤ M ∧ I ^ n • M ≤ L

/-- The defining condition of `Submodule.IsModificationAlong`. -/
theorem isModificationAlong_def :
    IsModificationAlong I L M ↔ ∃ n : ℕ, I ^ n • L ≤ M ∧ I ^ n • M ≤ L :=
  Iff.rfl

namespace IsModificationAlong

/-- The two inclusions defining a modification may use different powers of the ideal. -/
theorem of_smul_le {m n : ℕ} (hL : I ^ m • L ≤ M) (hM : I ^ n • M ≤ L) :
    IsModificationAlong I L M :=
  ⟨m + n, (smul_mono_left (Ideal.pow_le_pow_right (m.le_add_right n))).trans hL,
    (smul_mono_left (Ideal.pow_le_pow_right (n.le_add_left m))).trans hM⟩

/-- Every submodule is a modification of itself. -/
@[refl]
theorem refl (I : Ideal R) (L : Submodule R V) : IsModificationAlong I L L :=
  ⟨0, by simp, by simp⟩

/-- The modification relation is symmetric. -/
@[symm]
theorem symm (h : IsModificationAlong I L M) : IsModificationAlong I M L :=
  h.imp fun _ ↦ And.symm

/-- The modification relation is transitive. -/
@[trans]
theorem trans (h : IsModificationAlong I L M) (h' : IsModificationAlong I M N) :
    IsModificationAlong I L N := by
  obtain ⟨m, hLM, hML⟩ := h
  obtain ⟨n, hMN, hNM⟩ := h'
  refine ⟨n + m, ?_, ?_⟩
  · rw [pow_add, mul_smul]
    exact (smul_mono_right _ hLM).trans hMN
  · rw [add_comm, pow_add, mul_smul]
    exact (smul_mono_right _ hNM).trans hML

/-- If a power of `J` lies in `I`, then modifications along `I` are modifications along `J`. -/
theorem of_pow_le {k : ℕ} (h : IsModificationAlong I L M) (hJ : J ^ k ≤ I) :
    IsModificationAlong J L M := by
  obtain ⟨n, hLM, hML⟩ := h
  have hle : J ^ (k * n) ≤ I ^ n := pow_mul J k n ▸ Ideal.pow_right_mono hJ n
  exact ⟨k * n, (smul_mono_left hle).trans hLM, (smul_mono_left hle).trans hML⟩

/-- Modifications along `I` are modifications along every smaller ideal. -/
theorem anti (h : IsModificationAlong I L M) (hJ : J ≤ I) : IsModificationAlong J L M :=
  h.of_pow_le (k := 1) (by simpa using hJ)

/-- Modifications along `I` and along `J` compose to a modification along `I * J`. -/
theorem mul (h : IsModificationAlong I L M) (h' : IsModificationAlong J M N) :
    IsModificationAlong (I * J) L N :=
  (h.anti Ideal.mul_le_left).trans (h'.anti Ideal.mul_le_right)

private theorem sup_pow_add_smul_le {m n : ℕ} (h : I ^ m • L ≤ M) (h' : J ^ n • L ≤ M) :
    (I ⊔ J) ^ (m + n) • L ≤ M := by
  have hle : (I ⊔ J) ^ (m + n) • L ≤ (I ^ m ⊔ J ^ n) • L :=
    smul_mono_left Ideal.sup_pow_add_le_pow_sup_pow
  exact hle.trans ((sup_smul (I ^ m) (J ^ n) L).trans_le (sup_le h h'))

/-- A modification along `I` and along `J` is a modification along `I ⊔ J`. -/
theorem sup (h : IsModificationAlong I L M) (h' : IsModificationAlong J L M) :
    IsModificationAlong (I ⊔ J) L M := by
  obtain ⟨m, hLM, hML⟩ := h
  obtain ⟨n, hLM', hML'⟩ := h'
  exact ⟨m + n, sup_pow_add_smul_le hLM hLM', sup_pow_add_smul_le hML hML'⟩

end IsModificationAlong

/-- Being modifications of each other along `I` is an equivalence relation on submodules. -/
theorem equivalence_isModificationAlong (I : Ideal R) :
    Equivalence (IsModificationAlong (V := V) I) :=
  ⟨.refl I, .symm, .trans⟩

/-- The modification relation is symmetric. -/
theorem isModificationAlong_comm : IsModificationAlong I L M ↔ IsModificationAlong I M L :=
  ⟨.symm, .symm⟩

/-- Along the unit ideal, whose vanishing locus is empty, only equal submodules are modifications of
each other. -/
@[simp]
theorem isModificationAlong_top : IsModificationAlong (⊤ : Ideal R) L M ↔ L = M := by
  refine ⟨fun ⟨n, hLM, hML⟩ ↦ ?_, fun h ↦ h ▸ .refl _ _⟩
  rw [← Ideal.one_eq_top, one_pow, one_smul] at hLM hML
  exact hLM.antisymm hML

/-- Any two submodules are modifications of each other along the zero ideal. -/
@[simp]
theorem isModificationAlong_bot : IsModificationAlong (⊥ : Ideal R) L M :=
  ⟨1, by simp, by simp⟩

/-- Modifications along `I` and along a positive power of `I` are the same. -/
@[simp]
theorem isModificationAlong_pow_iff {n : ℕ} (hn : n ≠ 0) :
    IsModificationAlong (I ^ n) L M ↔ IsModificationAlong I L M :=
  ⟨fun h ↦ h.of_pow_le le_rfl, fun h ↦ h.anti (Ideal.pow_le_self hn)⟩

/-- Modifications along a principal ideal `(f)`: a power of `f` multiplies each of the submodules
into the other. -/
theorem isModificationAlong_span_singleton_iff {f : R} :
    IsModificationAlong (Ideal.span {f}) L M ↔
      ∃ n : ℕ, (∀ x ∈ L, f ^ n • x ∈ M) ∧ ∀ x ∈ M, f ^ n • x ∈ L := by
  simp only [isModificationAlong_def, Ideal.span_singleton_pow, ideal_span_singleton_smul]
  exact exists_congr fun n ↦ and_congr map_le_iff_le_comap map_le_iff_le_comap

namespace IsModificationAlong

/-- Submodules that are modifications of each other along two coprime ideals are equal. -/
theorem eq_of_isCoprime (h : IsModificationAlong I L M) (h' : IsModificationAlong J L M)
    (hIJ : IsCoprime I J) : L = M :=
  isModificationAlong_top.1 (Ideal.isCoprime_iff_sup_eq.1 hIJ ▸ h.sup h')

/-- Multiplying a submodule by a power of `I` is a modification along `I`. -/
theorem pow_smul_left (I : Ideal R) (n : ℕ) (L : Submodule R V) :
    IsModificationAlong I (I ^ n • L) L :=
  of_smul_le (m := 0) (n := n) (by simpa using smul_le_right) le_rfl

/-- Sums of modifications along `I` are modifications along `I`. -/
theorem sup_sup (h : IsModificationAlong I L M) (h' : IsModificationAlong I L' M') :
    IsModificationAlong I (L ⊔ L') (M ⊔ M') := by
  obtain ⟨m, hLM, hML⟩ := h
  obtain ⟨n, hLM', hML'⟩ := h'
  refine ⟨m + n, ?_, ?_⟩ <;> rw [smul_sup]
  · exact _root_.sup_le_sup ((smul_mono_left (Ideal.pow_le_pow_right (m.le_add_right n))).trans hLM)
      ((smul_mono_left (Ideal.pow_le_pow_right (n.le_add_left m))).trans hLM')
  · exact _root_.sup_le_sup ((smul_mono_left (Ideal.pow_le_pow_right (m.le_add_right n))).trans hML)
      ((smul_mono_left (Ideal.pow_le_pow_right (n.le_add_left m))).trans hML')

/-- Images of modifications along `I` under a linear map are modifications along `I`. -/
theorem map (h : IsModificationAlong I L M) (f : V →ₗ[R] W) :
    IsModificationAlong I (L.map f) (M.map f) :=
  h.imp fun _ ⟨hLM, hML⟩ ↦
    ⟨(map_smul'' _ _ f).symm.trans_le (map_mono hLM),
      (map_smul'' _ _ f).symm.trans_le (map_mono hML)⟩

/-- Preimages of modifications along `I` under a linear map are modifications along `I`. -/
theorem comap {L M : Submodule R W} (h : IsModificationAlong I L M) (f : V →ₗ[R] W) :
    IsModificationAlong I (L.comap f) (M.comap f) :=
  h.imp fun n ⟨hLM, hML⟩ ↦ ⟨(smul_comap_le_comap_smul f L (I ^ n)).trans (comap_mono hLM),
    (smul_comap_le_comap_smul f M (I ^ n)).trans (comap_mono hML)⟩

section BaseChange

variable {A : Type*} [CommSemiring A] [Algebra R A] [Module A W] [IsScalarTower R A W]

/-- Extension of scalars: if `L` and `M` are modifications of each other along `I`, then the
`A`-submodules that they generate in an `A`-module `W` are modifications of each other along the
ideal `I A`. -/
theorem span_image (h : IsModificationAlong I L M) (f : V →ₗ[R] W) :
    IsModificationAlong (I.map (algebraMap R A)) (span A (f '' L)) (span A (f '' M)) := by
  have key {n : ℕ} {P Q : Submodule R V} (h : I ^ n • P ≤ Q) :
      I.map (algebraMap R A) ^ n • span A (f '' P) ≤ span A (f '' Q) := by
    rw [← Ideal.map_pow, Ideal.map, span_smul_span, span_le]
    rintro _ ⟨_, ⟨r, hr, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
    simp only [algebraMap_smul, ← map_smul]
    exact subset_span ⟨_, h (smul_mem_smul hr hx), rfl⟩
  exact h.imp fun n ⟨hLM, hML⟩ ↦ ⟨key hLM, key hML⟩

/-- If `I` generates the unit ideal of `A`, then modifications along `I` generate the same
`A`-submodule: a modification changes nothing away from its ideal. -/
theorem span_image_eq (h : IsModificationAlong I L M) (hI : I.map (algebraMap R A) = ⊤)
    (f : V →ₗ[R] W) : span A (f '' L) = span A (f '' M) :=
  isModificationAlong_top.1 (hI ▸ h.span_image f)

end BaseChange

end IsModificationAlong

section Prime

/-- If every prime `p` not containing the finitely generated ideal `I` admits a multiplier outside
`p` carrying `L` into `M`, then a power of `I` carries `L` into `M`. -/
private theorem exists_pow_smul_le (hI : I.FG)
    (h : ∀ p : Ideal R, [p.IsPrime] → ¬ I ≤ p → ∃ r ∈ p.primeCompl, ∀ x ∈ L, r • x ∈ M) :
    ∃ n : ℕ, I ^ n • L ≤ M := by
  have hle : I ≤ (M.colon (L : Set V)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun p ⟨hLp, _⟩ ↦ ?_
    by_contra hIp
    obtain ⟨r, hr, hrL⟩ := h p hIp
    exact hr (hLp (mem_colon.2 hrL))
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle hI
  exact ⟨n, smul_le.2 fun r hr ↦ mem_colon.1 (hn hr)⟩

/-- For finitely generated `I`, `L` and `M`, the submodules `L` and `M` are modifications of each
other along `I` if and only if they agree away from `V(I)`, that is, have the same localization at
every prime not containing `I`. -/
theorem isModificationAlong_iff_forall_prime (hI : I.FG) (hL : L.FG) (hM : M.FG) :
    IsModificationAlong I L M ↔ ∀ p : Ideal R, [p.IsPrime] → ¬ I ≤ p →
      L.localized p.primeCompl = M.localized p.primeCompl := by
  refine ⟨fun h p hp hIp ↦ ?_, fun h ↦ ?_⟩
  · simp only [localized, localized'_eq_span]
    exact h.span_image_eq (by
      obtain ⟨r, hrI, hrp⟩ := not_le_iff_exists_mem_notMem.1 hIp
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hrI)
        (IsLocalization.map_units (Localization p.primeCompl)
          (⟨r, hrp⟩ : p.primeCompl))) _
  · have key {P Q : Submodule R V} (hP : P.FG) (h : ∀ p : Ideal R, [p.IsPrime] → ¬ I ≤ p →
        P.localized p.primeCompl = Q.localized p.primeCompl) : ∃ n : ℕ, I ^ n • P ≤ Q := by
      refine exists_pow_smul_le hI fun p hp hIp ↦ hP.exists_smul_mem_of_le_saturation ?_
      rw [← comap_localized' (Localization p.primeCompl) p.primeCompl
        (LocalizedModule.mkLinearMap p.primeCompl V)]
      refine le_trans ?_ (comap_mono (restrictScalars_mono R (h p hIp).le))
      rw [comap_localized']
      exact (saturation p.primeCompl).le_closure P
    obtain ⟨m, hm⟩ := key hL h
    obtain ⟨n, hn⟩ := key hM fun p _ hIp ↦ (h p hIp).symm
    exact .of_smul_le hm hn

end Prime

end Submodule
