/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Killing.CompactIdeal
import TauCeti.Algebra.Lie.Killing.Prod
import TauCeti.Algebra.Lie.Prod.Ideal

/-!
# The compact ideal of a product

For finite-dimensional Lie algebras `L` and `L'` with nondegenerate Killing form over an ordered
field, the compact ideal of `L × L'` is the product of the compact ideals of the factors, and
likewise for the noncompact ideals.

A simple ideal `I` of `L` gives the simple ideal `I × 0` of `L × L'`, and the Killing form of the
product restricts on `I × 0` to that of `L` on `I` (`LieAlgebra.killingForm_prod_apply`). So the
product of the compact ideals lies in the compact ideal of `L × L'`, the product of the noncompact
ideals lies in its noncompact ideal, and since both pairs are complementary the inclusions are
equalities.

## Main results

* `LieAlgebra.compactIdeal_prod`, `LieAlgebra.mem_compactIdeal_prod_iff`: the compact ideal of
  `L × L'` consists of the pairs whose components lie in the compact ideals of the factors.
* `LieAlgebra.noncompactIdeal_prod`, `LieAlgebra.mem_noncompactIdeal_prod_iff`: the same for the
  noncompact ideals.
-/

public section

open LieModule

namespace LieAlgebra

variable {K L L' : Type*} [Field K] [LinearOrder K] [LieRing L] [LieAlgebra K L] [LieRing L']
  [LieAlgebra K L']

/-- Let `s : M → L × L'` be a section of `f` with values in `ker g`, inverse to `f` on `ker g`, and
preserving Killing forms. A simple ideal `I` of `M` gives the simple ideal `f⁻¹(I) ⊓ ker g` of
`L × L'`, whose Killing form is negative definite exactly when that of `M` is on `I`; so `s` maps
`I` into the compact ideal of the product when `I` lies in the compact ideal of `M`, and into the
noncompact ideal otherwise. -/
private theorem le_comap_of_section (P : Prop → Prop) {X : LieIdeal K (L × L')}
    (hX : ∀ J : LieIdeal K (L × L'), IsAtom J →
      P (∀ x ∈ J, x ≠ 0 → killingForm K (L × L') x x < 0) → J ≤ X)
    {M N : Type*} [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    {f : L × L' →ₗ⁅K⁆ M} {g : L × L' →ₗ⁅K⁆ N} {s : M →ₗ⁅K⁆ L × L'}
    (hfs : ∀ x, f (s x) = x) (hgs : ∀ x, g (s x) = 0) (hsf : ∀ p, g p = 0 → s (f p) = p)
    (hκ : ∀ x, killingForm K (L × L') (s x) (s x) = killingForm K M x x)
    (I : LieIdeal K M) (hI : IsAtom I) (h : P (∀ x ∈ I, x ≠ 0 → killingForm K M x x < 0)) :
    I ≤ X.comap s := by
  have hmem (x : M) (hx : x ∈ I) : s x ∈ I.comap f ⊓ g.ker :=
    ⟨LieIdeal.mem_comap.mpr ((hfs x).symm ▸ hx), LieHom.mem_ker.mpr (hgs x)⟩
  have hatom := LieIdeal.isAtom_comap_inf_ker (fun x ↦ ⟨s x, hfs x, hgs x⟩)
    (fun p h₁ h₂ ↦ by rw [← hsf p h₂, h₁, map_zero]) hI
  have hiff : (∀ p ∈ I.comap f ⊓ g.ker, p ≠ 0 → killingForm K (L × L') p p < 0) ↔
      ∀ x ∈ I, x ≠ 0 → killingForm K M x x < 0 := by
    refine ⟨fun h' y hy hy₀ ↦ ?_, fun h' p hp hp₀ ↦ ?_⟩
    · rw [← hκ]
      exact h' (s y) (hmem y hy) fun h0 ↦ hy₀ (by rw [← hfs y, h0, map_zero])
    · have hp' := hsf p (LieHom.mem_ker.mp hp.2)
      rw [← hp', hκ]
      exact h' _ hp.1 fun h0 ↦ hp₀ (by rw [← hp', h0, map_zero])
  exact fun x hx ↦ hX _ hatom (propext hiff ▸ h) (hmem x hx)

variable [FiniteDimensional K L] [FiniteDimensional K L']

/-- `le_comap_of_section` for the first factor. -/
private theorem le_comap_inl (P : Prop → Prop) {X : LieIdeal K (L × L')}
    (hX : ∀ J : LieIdeal K (L × L'), IsAtom J →
      P (∀ x ∈ J, x ≠ 0 → killingForm K (L × L') x x < 0) → J ≤ X) :
    ∀ I : LieIdeal K L, IsAtom I → P (∀ x ∈ I, x ≠ 0 → killingForm K L x x < 0) →
      I ≤ X.comap (LieHom.inl K L L') :=
  le_comap_of_section P hX (f := LieHom.fst K L L') (g := LieHom.snd K L L') (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun p hp ↦ Prod.ext rfl hp.symm) (by simp)

/-- `le_comap_of_section` for the second factor. -/
private theorem le_comap_inr (P : Prop → Prop) {X : LieIdeal K (L × L')}
    (hX : ∀ J : LieIdeal K (L × L'), IsAtom J →
      P (∀ x ∈ J, x ≠ 0 → killingForm K (L × L') x x < 0) → J ≤ X) :
    ∀ I : LieIdeal K L', IsAtom I → P (∀ x ∈ I, x ≠ 0 → killingForm K L' x x < 0) →
      I ≤ X.comap (LieHom.inr K L L') :=
  le_comap_of_section P hX (f := LieHom.snd K L L') (g := LieHom.fst K L L') (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun p hp ↦ Prod.ext hp.symm rfl) (by simp)

variable [IsKilling K L] [IsKilling K L']

/-- The compact and noncompact ideals of a product are the products of those of the factors. -/
private theorem compactIdeal_prod_aux :
    compactIdeal K (L × L') = (compactIdeal K L).comap (LieHom.fst K L L') ⊓
      (compactIdeal K L').comap (LieHom.snd K L L') ∧
    noncompactIdeal K (L × L') = (noncompactIdeal K L).comap (LieHom.fst K L L') ⊓
      (noncompactIdeal K L').comap (LieHom.snd K L L') := by
  have hA : (compactIdeal K L).comap (LieHom.fst K L L') ⊓
      (compactIdeal K L').comap (LieHom.snd K L L') ≤ compactIdeal K (L × L') :=
    LieIdeal.comap_fst_inf_comap_snd_le_iff.mpr
      ⟨compactIdeal_le_iff.mpr (le_comap_inl id fun _ ↦ le_compactIdeal_of_isAtom),
        compactIdeal_le_iff.mpr (le_comap_inr id fun _ ↦ le_compactIdeal_of_isAtom)⟩
  have hB : (noncompactIdeal K L).comap (LieHom.fst K L L') ⊓
      (noncompactIdeal K L').comap (LieHom.snd K L L') ≤ noncompactIdeal K (L × L') :=
    LieIdeal.comap_fst_inf_comap_snd_le_iff.mpr
      ⟨noncompactIdeal_le_iff.mpr (le_comap_inl Not fun _ ↦ le_noncompactIdeal_of_isAtom),
        noncompactIdeal_le_iff.mpr (le_comap_inr Not fun _ ↦ le_noncompactIdeal_of_isAtom)⟩
  -- Every pair splits into compact and noncompact parts componentwise.
  have hAB : (compactIdeal K L).comap (LieHom.fst K L L') ⊓
      (compactIdeal K L').comap (LieHom.snd K L L') ⊔
      (noncompactIdeal K L).comap (LieHom.fst K L L') ⊓
      (noncompactIdeal K L').comap (LieHom.snd K L L') = ⊤ := by
    refine eq_top_iff.mpr fun p _ ↦ ?_
    obtain ⟨c, hc, n, hn, hcn⟩ := (LieSubmodule.mem_sup ..).mp
      ((isCompl_compactIdeal_noncompactIdeal (K := K) (L := L)).sup_eq_top ▸
        LieSubmodule.mem_top p.1)
    obtain ⟨c', hc', n', hn', hcn'⟩ := (LieSubmodule.mem_sup ..).mp
      ((isCompl_compactIdeal_noncompactIdeal (K := K) (L := L')).sup_eq_top ▸
        LieSubmodule.mem_top p.2)
    exact (LieSubmodule.mem_sup ..).mpr
      ⟨(c, c'), ⟨hc, hc'⟩, (n, n'), ⟨hn, hn'⟩, Prod.ext hcn hcn'⟩
  -- In a modular lattice, `A ≤ X`, `B ≤ Y`, `A ⊔ B = ⊤` and `X ⊓ Y = ⊥` force `A = X`.
  have key {A B X Y : LieIdeal K (L × L')} (hA : A ≤ X) (hB : B ≤ Y) (hAB : A ⊔ B = ⊤)
      (hXY : Disjoint X Y) : X = A :=
    (eq_of_le_of_inf_le_of_le_sup hA ((hXY.mono_right hB).eq_bot ▸ bot_le)
      (hAB ▸ le_top)).symm
  have hXY := (isCompl_compactIdeal_noncompactIdeal (K := K) (L := L × L')).disjoint
  exact ⟨key hA hB hAB hXY, key hB hA (by rwa [sup_comm] at hAB) hXY.symm⟩

/-- **The compact ideal of a product is the product of the compact ideals**, for
finite-dimensional Lie algebras with nondegenerate Killing form over an ordered field. -/
theorem compactIdeal_prod :
    compactIdeal K (L × L') = (compactIdeal K L).comap (LieHom.fst K L L') ⊓
      (compactIdeal K L').comap (LieHom.snd K L L') :=
  compactIdeal_prod_aux.1

/-- **The noncompact ideal of a product is the product of the noncompact ideals**, for
finite-dimensional Lie algebras with nondegenerate Killing form over an ordered field. -/
theorem noncompactIdeal_prod :
    noncompactIdeal K (L × L') = (noncompactIdeal K L).comap (LieHom.fst K L L') ⊓
      (noncompactIdeal K L').comap (LieHom.snd K L L') :=
  compactIdeal_prod_aux.2

/-- **The compact ideal of a product consists of the pairs of elements of the compact ideals.** -/
@[simp]
theorem mem_compactIdeal_prod_iff {p : L × L'} :
    p ∈ compactIdeal K (L × L') ↔ p.1 ∈ compactIdeal K L ∧ p.2 ∈ compactIdeal K L' := by
  simp [compactIdeal_prod, LieSubmodule.mem_inf, LieIdeal.mem_comap]

/-- **The noncompact ideal of a product consists of the pairs of elements of the noncompact
ideals.** -/
@[simp]
theorem mem_noncompactIdeal_prod_iff {p : L × L'} :
    p ∈ noncompactIdeal K (L × L') ↔ p.1 ∈ noncompactIdeal K L ∧ p.2 ∈ noncompactIdeal K L' := by
  simp [noncompactIdeal_prod, LieSubmodule.mem_inf, LieIdeal.mem_comap]

end LieAlgebra
