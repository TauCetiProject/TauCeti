/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Casimir.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-!
# Weight vectors with a Casimir eigenvalue are eigenvectors of the enveloping centre

Let `L` be a Lie algebra over a field of characteristic zero that is spanned by an `sl₂` triple
`(h, e, f)` and a central subspace `S`; the examples are `𝔰𝔩₂` and `𝔤𝔩₂`. Let `m` be a vector of an
`L`-module, of any dimension, that is an eigenvector of `h`, of the Casimir operator and of every
element of `S`. Then `m` is an eigenvector of the whole centre of `U(L)`, and so it is finite under
that centre. The structure of the centre as a polynomial algebra is not used.

The reason is that the span of the vectors `eⁿ m` and `fⁿ m` is stable under `L`: the Casimir
eigenvalue turns `f e` and `e f` into scalars on every weight vector of the two strings. The weights
`c`, `c ± 2`, `c ± 4`, … of these vectors are distinct, so the `c`-weight space of the span is
the line through `m`, and the centre of `U(L)` preserves it.

## Main results

* `TauCeti.exists_mem_centerEigenspace_of_sl2Casimir_eq_smul`: such a vector lies in an eigenspace
  of the centre of the enveloping algebra.
* `TauCeti.isCenterFinite_of_sl2Casimir_eq_smul`: it is finite under the centre.
-/

public section

namespace TauCeti

open LieModule Module

section Strings

variable {K : Type*} [Field K] [NeZero (2 : K)]
variable {L : Type*} [LieRing L] [LieAlgebra K L]
variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
variable {h e f : L} {m : M} {c l : K}

/-- On a vector of weight `c` with Casimir eigenvalue `l`, the product `e f` acts by the scalar
`(l + c - c² / 2) / 2`. -/
theorem lie_e_lie_f_of_sl2Casimir_eq_smul (t : IsSl2Triple h e f) (hh : ⁅h, m⁆ = c • m)
    (hC : sl2Casimir K h e f M m = l • m) :
    ⁅e, ⁅f, m⁆⁆ = ((l + c - c ^ 2 / 2) / 2) • m := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hfe : ⁅f, ⁅e, m⁆⁆ = ⁅e, ⁅f, m⁆⁆ - c • m := by
    rw [leibniz_lie e f m, t.lie_e_f, hh, add_sub_cancel_left]
  rw [sl2Casimir_apply, hfe, hh, lie_smul, hh] at hC
  have key : (2 : K) • ⁅e, ⁅f, m⁆⁆ = (l + c - c ^ 2 / 2) • m := by
    linear_combination (norm := module) hC
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- On a vector of weight `c` with Casimir eigenvalue `l`, the product `f e` acts by the scalar
`(l - c - c² / 2) / 2`. -/
theorem lie_f_lie_e_of_sl2Casimir_eq_smul (t : IsSl2Triple h e f) (hh : ⁅h, m⁆ = c • m)
    (hC : sl2Casimir K h e f M m = l • m) :
    ⁅f, ⁅e, m⁆⁆ = ((l - c - c ^ 2 / 2) / 2) • m := by
  have := lie_e_lie_f_of_sl2Casimir_eq_smul t.symm (m := m) (c := -c) (l := l)
    (by rw [neg_lie, hh, neg_smul]) (by rwa [sl2Casimir_neg_swap])
  rw [this, neg_sq, ← sub_eq_add_neg]

end Strings

section CenterFinite

variable {K : Type*} [Field K] [CharZero K]
variable {L : Type*} [LieRing L] [LieAlgebra K L]
variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
variable {h e f : L} {m : M} {c l : K}

/-- The powers of `e` take a vector of weight `c` with Casimir eigenvalue `l` to vectors of weight
`c + 2n` with the same Casimir eigenvalue. -/
private theorem weight_casimir_pow_e (t : IsSl2Triple h e f) (hh : ⁅h, m⁆ = c • m)
    (hC : sl2Casimir K h e f M m = l • m) (n : ℕ) :
    ⁅h, (toEnd K L M e ^ n) m⁆ = (c + 2 * n) • (toEnd K L M e ^ n) m ∧
      sl2Casimir K h e f M ((toEnd K L M e ^ n) m) = l • (toEnd K L M e ^ n) m := by
  induction n with
  | zero => simpa [-sl2Casimir_apply] using ⟨hh, hC⟩
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
    refine ⟨?_, by rw [← lie_e_sl2Casimir t, ih.2, lie_smul]⟩
    rw [leibniz_lie, t.lie_h_e_smul K, ih.1, smul_lie, lie_smul]
    push_cast
    module

/-- The powers of `f` take a vector of weight `c` with Casimir eigenvalue `l` to vectors of weight
`c - 2n` with the same Casimir eigenvalue. -/
private theorem weight_casimir_pow_f (t : IsSl2Triple h e f) (hh : ⁅h, m⁆ = c • m)
    (hC : sl2Casimir K h e f M m = l • m) (n : ℕ) :
    ⁅h, (toEnd K L M f ^ n) m⁆ = (c - 2 * n) • (toEnd K L M f ^ n) m ∧
      sl2Casimir K h e f M ((toEnd K L M f ^ n) m) = l • (toEnd K L M f ^ n) m := by
  have := weight_casimir_pow_e t.symm (m := m) (c := -c) (l := l)
    (by rw [neg_lie, hh, neg_smul]) (by rwa [sl2Casimir_neg_swap]) n
  rw [sl2Casimir_neg_swap, neg_lie, neg_eq_iff_eq_neg, ← neg_smul] at this
  refine ⟨this.1.trans ?_, this.2⟩
  congr 1
  ring

variable (K L) in
/-- The span of the two strings `eⁿ m` and `fⁿ m` through `m`. -/
private def stringSpan (e f : L) (m : M) : Submodule K M :=
  Submodule.span K (Set.range (fun n : ℕ ↦ (toEnd K L M e ^ n) m) ∪
    Set.range fun n : ℕ ↦ (toEnd K L M f ^ n) m)

omit [CharZero K] in
private theorem pow_e_mem_stringSpan (n : ℕ) :
    (toEnd K L M e ^ n) m ∈ stringSpan K L e f m :=
  Submodule.subset_span (.inl ⟨n, rfl⟩)

omit [CharZero K] in
private theorem pow_f_mem_stringSpan (n : ℕ) :
    (toEnd K L M f ^ n) m ∈ stringSpan K L e f m :=
  Submodule.subset_span (.inr ⟨n, rfl⟩)

omit [CharZero K] in
/-- An element of `L` that maps both strings into their span preserves the span. -/
private theorem lie_mem_stringSpan {x : L}
    (he : ∀ n : ℕ, ⁅x, (toEnd K L M e ^ n) m⁆ ∈ stringSpan K L e f m)
    (hf : ∀ n : ℕ, ⁅x, (toEnd K L M f ^ n) m⁆ ∈ stringSpan K L e f m)
    {w : M} (hw : w ∈ stringSpan K L e f m) : ⁅x, w⁆ ∈ stringSpan K L e f m := by
  have : stringSpan K L e f m ≤ (stringSpan K L e f m).comap (toEnd K L M x) := by
    refine Submodule.span_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨n, rfl⟩
      exact he n
    · rintro _ ⟨n, rfl⟩
      exact hf n
  exact this hw

/-- The span of the two strings is stable under `L`. -/
private theorem forall_lie_mem_stringSpan (t : IsSl2Triple h e f) {S : Submodule K L}
    (hS : S ≤ (LieAlgebra.center K L).toSubmodule)
    (htop : (t.toLieSubalgebra K).toSubmodule ⊔ S = ⊤)
    (hh : ⁅h, m⁆ = c • m) (hC : sl2Casimir K h e f M m = l • m)
    (hm : ∀ z ∈ S, ∃ a : K, ⁅z, m⁆ = a • m) (x : L) {w : M}
    (hw : w ∈ stringSpan K L e f m) : ⁅x, w⁆ ∈ stringSpan K L e f m := by
  have hE n := weight_casimir_pow_e t hh hC n
  have hF n := weight_casimir_pow_f t hh hC n
  have he : ⁅e, w⁆ ∈ stringSpan K L e f m := by
    refine lie_mem_stringSpan (fun n ↦ ?_) (fun n ↦ ?_) hw
    · simpa [pow_succ'] using pow_e_mem_stringSpan (K := K) (e := e) (f := f) (m := m) (n + 1)
    · cases n with
      | zero => simpa using pow_e_mem_stringSpan (K := K) (e := e) (f := f) (m := m) 1
      | succ n =>
        rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply,
          lie_e_lie_f_of_sl2Casimir_eq_smul t (hF n).1 (hF n).2]
        exact Submodule.smul_mem _ _ (pow_f_mem_stringSpan n)
  have hf : ⁅f, w⁆ ∈ stringSpan K L e f m := by
    refine lie_mem_stringSpan (fun n ↦ ?_) (fun n ↦ ?_) hw
    · cases n with
      | zero => simpa using pow_f_mem_stringSpan (K := K) (e := e) (f := f) (m := m) 1
      | succ n =>
        rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply,
          lie_f_lie_e_of_sl2Casimir_eq_smul t (hE n).1 (hE n).2]
        exact Submodule.smul_mem _ _ (pow_e_mem_stringSpan n)
    · simpa [pow_succ'] using pow_f_mem_stringSpan (K := K) (e := e) (f := f) (m := m) (n + 1)
  have hh' : ⁅h, w⁆ ∈ stringSpan K L e f m :=
    lie_mem_stringSpan (fun n ↦ (hE n).1 ▸ Submodule.smul_mem _ _ (pow_e_mem_stringSpan n))
      (fun n ↦ (hF n).1 ▸ Submodule.smul_mem _ _ (pow_f_mem_stringSpan n)) hw
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := x))
  obtain ⟨a, b, d, rfl⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.1
    ((LieSubalgebra.mem_toSubmodule _).1 hy)
  have hcomm (y : L) (n : ℕ) :
      ⁅z, (toEnd K L M y ^ n) m⁆ = (toEnd K L M y ^ n) ⁅z, m⁆ :=
    LinearMap.congr_fun ((commute_toEnd_of_mem_center_left M (hS hz) y).pow_right n).eq m
  obtain ⟨u, hu⟩ := hm z hz
  have hz' : ⁅z, w⁆ ∈ stringSpan K L e f m := by
    refine lie_mem_stringSpan (fun n ↦ ?_) (fun n ↦ ?_) hw <;> rw [hcomm, hu, map_smul]
    exacts [Submodule.smul_mem _ _ (pow_e_mem_stringSpan n),
      Submodule.smul_mem _ _ (pow_f_mem_stringSpan n)]
  simp only [add_lie, smul_lie, t.lie_e_f]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ he) (Submodule.smul_mem _ _ hf))
    (Submodule.smul_mem _ _ hh')) hz'

/-- The span of the strings lies in the sum of the line through `m` and the weight spaces of `h` for
the weights different from that of `m`. -/
private theorem stringSpan_le (t : IsSl2Triple h e f)
    (hh : ⁅h, m⁆ = c • m) (hC : sl2Casimir K h e f M m = l • m) :
    stringSpan K L e f m ≤ (K ∙ m) ⊔ ⨆ μ : K, ⨆ _ : μ ≠ c, (toEnd K L M h).eigenspace μ := by
  have hne (n : ℕ) : (2 * ((n + 1 : ℕ) : K)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero)
  refine Submodule.span_le.2 (Set.union_subset ?_ ?_)
  · rintro _ ⟨_ | n, rfl⟩
    · exact Submodule.mem_sup_left (by simp [Submodule.mem_span_singleton_self])
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (c + 2 * ((n + 1 : ℕ) : K))
        (Submodule.mem_iSup_of_mem (by simpa using hne n) (End.mem_eigenspace_iff.2 ?_)))
      exact (weight_casimir_pow_e t hh hC (n + 1)).1
  · rintro _ ⟨_ | n, rfl⟩
    · exact Submodule.mem_sup_left (by simp [Submodule.mem_span_singleton_self])
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (c - 2 * ((n + 1 : ℕ) : K))
        (Submodule.mem_iSup_of_mem (by simpa using hne n) (End.mem_eigenspace_iff.2 ?_)))
      exact (weight_casimir_pow_f t hh hC (n + 1)).1

/-- **A weight vector with a Casimir eigenvalue is an eigenvector of the enveloping centre.** Let
`L` be spanned by an `sl₂` triple and a central subspace `S`, over a field of characteristic zero. A
vector of an `L`-module that is an eigenvector of `h`, of the Casimir operator and of every element
of `S` is an eigenvector of every element of the centre of `U(L)`. -/
theorem exists_mem_centerEigenspace_of_sl2Casimir_eq_smul (t : IsSl2Triple h e f)
    {S : Submodule K L} (hS : S ≤ (LieAlgebra.center K L).toSubmodule)
    (htop : (t.toLieSubalgebra K).toSubmodule ⊔ S = ⊤)
    (hh : ⁅h, m⁆ = c • m) (hC : sl2Casimir K h e f M m = l • m)
    (hm : ∀ z ∈ S, ∃ a : K, ⁅z, m⁆ = a • m) :
    ∃ χ, m ∈ UniversalEnvelopingAlgebra.centerEigenspace K L M χ := by
  suffices H : ∀ z : Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K L), ∃ a : K,
      _root_.TauCeti.UniversalEnvelopingAlgebra.representation K L M z m = a • m by
    choose χ hχ using H
    exact ⟨χ, UniversalEnvelopingAlgebra.mem_centerEigenspace.2 hχ⟩
  intro z
  have hmem : UniversalEnvelopingAlgebra.representation K L M z m ∈ stringSpan K L e f m := by
    let _ : Module (_root_.UniversalEnvelopingAlgebra K L) M :=
      UniversalEnvelopingAlgebra.asModule K L M
    have := UniversalEnvelopingAlgebra.isScalarTower_asModule K L M
    rw [← UniversalEnvelopingAlgebra.asModule_smul_def]
    refine UniversalEnvelopingAlgebra.smul_mem_of_forall_ι_smul_mem (fun x w hw ↦ ?_) _ m
      (by simpa using pow_e_mem_stringSpan (K := K) (e := e) (f := f) (m := m) 0)
    rw [UniversalEnvelopingAlgebra.asModule_ι_smul]
    exact forall_lie_mem_stringSpan t hS htop hh hC hm x hw
  obtain ⟨_, hv, w, hw, hvw⟩ := Submodule.mem_sup.1 (stringSpan_le t hh hC hmem)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
  refine ⟨a, ?_⟩
  -- The remaining component has weight `c` and is a sum of vectors of other weights.
  have hwc : w ∈ (toEnd K L M h).eigenspace c := by
    rw [← sub_eq_iff_eq_add'.2 hvw.symm]
    refine sub_mem (End.mem_eigenspace_iff.2 ?_)
      (Submodule.smul_mem _ a (End.mem_eigenspace_iff.2 hh))
    rw [toEnd_apply_apply, ← UniversalEnvelopingAlgebra.centralAction_apply,
      ← UniversalEnvelopingAlgebra.centralAction_lie, hh, map_smul]
  have hw0 : w = 0 :=
    Submodule.disjoint_def.1 ((End.eigenspaces_iSupIndep (toEnd K L M h)) c) w hwc hw
  rw [← hvw, hw0, add_zero]

/-- **A weight vector with a Casimir eigenvalue is finite under the enveloping centre**, for a Lie
algebra spanned by an `sl₂` triple and a central subspace `S` whose elements have the vector as an
eigenvector. -/
theorem isCenterFinite_of_sl2Casimir_eq_smul (t : IsSl2Triple h e f)
    {S : Submodule K L} (hS : S ≤ (LieAlgebra.center K L).toSubmodule)
    (htop : (t.toLieSubalgebra K).toSubmodule ⊔ S = ⊤)
    (hh : ⁅h, m⁆ = c • m) (hC : sl2Casimir K h e f M m = l • m)
    (hm : ∀ z ∈ S, ∃ a : K, ⁅z, m⁆ = a • m) :
    UniversalEnvelopingAlgebra.IsCenterFinite K L m := by
  obtain ⟨χ, hχ⟩ := exists_mem_centerEigenspace_of_sl2Casimir_eq_smul t hS htop hh hC hm
  exact .of_mem_centerEigenspace hχ

end CenterFinite

end TauCeti
