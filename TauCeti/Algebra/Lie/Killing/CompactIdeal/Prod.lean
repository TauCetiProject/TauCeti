/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Killing.CompactIdeal
import TauCeti.Algebra.Lie.Killing.Prod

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

section Atom

variable {R M L L' : Type*} [CommRing R] [LieRing M] [LieAlgebra R M] [LieRing L]
  [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- If every element of `L` is `f p` for some `p ∈ ker g`, and `ker f ⊓ ker g = ⊥`, then a simple
ideal `I` of `L` gives the simple ideal `f⁻¹(I) ∩ ker g` of `M`. Applied to the projections of a
product, this is the simple ideal `I × 0` of `L × L'`. -/
private theorem isAtom_comap_inf_ker {f : M →ₗ⁅R⁆ L} {g : M →ₗ⁅R⁆ L'}
    (hf : ∀ x, ∃ p, f p = x ∧ g p = 0) (hfg : ∀ p, f p = 0 → g p = 0 → p = 0)
    {I : LieIdeal R L} (hI : IsAtom I) : IsAtom (I.comap f ⊓ g.ker) := by
  refine ⟨fun h ↦ hI.1 (eq_bot_iff.mpr fun x hx ↦ ?_), fun J hJ ↦ ?_⟩
  · obtain ⟨p, rfl, hp⟩ := hf x
    have hp' : p ∈ I.comap f ⊓ g.ker := ⟨hx, LieHom.mem_ker.mpr hp⟩
    rw [h, LieSubmodule.mem_bot] at hp'
    rw [hp', map_zero]
    exact LieSubmodule.zero_mem _
  have hJle : J.map f ≤ I := LieIdeal.map_le_iff_le_comap.mpr (hJ.le.trans inf_le_left)
  have hJg : ∀ p ∈ J, g p = 0 := fun p hp ↦ LieHom.mem_ker.mp (hJ.le hp).2
  rcases hI.le_iff.mp hJle with h | h
  · refine eq_bot_iff.mpr fun p hp ↦ (LieSubmodule.mem_bot p).mpr (hfg p ?_ (hJg p hp))
    exact (LieSubmodule.mem_bot _).mp (h ▸ LieIdeal.mem_map hp)
  · refine absurd (fun p hp ↦ ?_) hJ.not_ge
    obtain ⟨q, hqp⟩ := LieIdeal.mem_map_of_surjective
      (fun x ↦ (hf x).imp fun _ h ↦ h.1) (h.symm ▸ hp.1 : f p ∈ J.map f)
    have hpq : p = q := by
      refine sub_eq_zero.mp (hfg _ ?_ ?_)
      · rw [map_sub, hqp, sub_self]
      · rw [map_sub, LieHom.mem_ker.mp hp.2, hJg q q.property, sub_self]
    exact hpq ▸ q.property

end Atom

variable {K L L' : Type*} [Field K] [LinearOrder K] [LieRing L] [LieAlgebra K L] [LieRing L']
  [LieAlgebra K L']

section Factor

variable [FiniteDimensional K L] [FiniteDimensional K L']

/-- A simple ideal `I` of `L` gives the simple ideal `I × 0` of `L × L'`, whose Killing form is
negative definite exactly when that of `L` is on `I`; so `I × 0` lies in the compact ideal of the
product when `I` lies in the compact ideal of `L`, and in the noncompact ideal otherwise. -/
private theorem le_comap_inl (P : Prop → Prop) {X : LieIdeal K (L × L')}
    (hX : ∀ J : LieIdeal K (L × L'), IsAtom J →
      P (∀ x ∈ J, x ≠ 0 → killingForm K (L × L') x x < 0) → J ≤ X)
    (I : LieIdeal K L) (hI : IsAtom I) (h : P (∀ x ∈ I, x ≠ 0 → killingForm K L x x < 0)) :
    I ≤ X.comap (LieHom.inl K L L') := by
  have hatom := isAtom_comap_inf_ker (f := LieHom.fst K L L') (g := LieHom.snd K L L')
    (fun x ↦ ⟨(x, 0), rfl, rfl⟩) (fun p h₁ h₂ ↦ Prod.ext h₁ h₂) hI
  have hiff : (∀ p ∈ I.comap (LieHom.fst K L L') ⊓ (LieHom.snd K L L').ker, p ≠ 0 →
      killingForm K (L × L') p p < 0) ↔ ∀ x ∈ I, x ≠ 0 → killingForm K L x x < 0 := by
    refine ⟨fun h' y hy hy₀ ↦ ?_, fun h' p hp hp₀ ↦ ?_⟩
    · simpa using h' (y, 0) ⟨hy, LieHom.mem_ker.mpr rfl⟩ (by simpa using hy₀)
    · have hp₂ : p.2 = 0 := LieHom.mem_ker.mp hp.2
      simpa [hp₂] using h' p.1 hp.1 fun h ↦ hp₀ (Prod.ext h hp₂)
  exact fun x hx ↦ hX _ hatom (propext hiff ▸ h) ⟨hx, LieHom.mem_ker.mpr rfl⟩

/-- The companion of `le_comap_inl` for the second factor. -/
private theorem le_comap_inr (P : Prop → Prop) {X : LieIdeal K (L × L')}
    (hX : ∀ J : LieIdeal K (L × L'), IsAtom J →
      P (∀ x ∈ J, x ≠ 0 → killingForm K (L × L') x x < 0) → J ≤ X)
    (I : LieIdeal K L') (hI : IsAtom I) (h : P (∀ x ∈ I, x ≠ 0 → killingForm K L' x x < 0)) :
    I ≤ X.comap (LieHom.inr K L L') := by
  have hatom := isAtom_comap_inf_ker (f := LieHom.snd K L L') (g := LieHom.fst K L L')
    (fun x ↦ ⟨(0, x), rfl, rfl⟩) (fun p h₁ h₂ ↦ Prod.ext h₂ h₁) hI
  have hiff : (∀ p ∈ I.comap (LieHom.snd K L L') ⊓ (LieHom.fst K L L').ker, p ≠ 0 →
      killingForm K (L × L') p p < 0) ↔ ∀ x ∈ I, x ≠ 0 → killingForm K L' x x < 0 := by
    refine ⟨fun h' y hy hy₀ ↦ ?_, fun h' p hp hp₀ ↦ ?_⟩
    · simpa using h' (0, y) ⟨hy, LieHom.mem_ker.mpr rfl⟩ (by simpa using hy₀)
    · have hp₁ : p.1 = 0 := LieHom.mem_ker.mp hp.2
      simpa [hp₁] using h' p.2 hp.1 fun h ↦ hp₀ (Prod.ext hp₁ h)
  exact fun x hx ↦ hX _ hatom (propext hiff ▸ h) ⟨hx, LieHom.mem_ker.mpr rfl⟩

omit [LinearOrder K] [FiniteDimensional K L] [FiniteDimensional K L'] in
/-- If `I ≤ X.comap inl` and `I' ≤ X.comap inr`, then `I × I' ≤ X`. -/
private theorem prod_le {X : LieIdeal K (L × L')} {I : LieIdeal K L} {I' : LieIdeal K L'}
    (h : I ≤ X.comap (LieHom.inl K L L')) (h' : I' ≤ X.comap (LieHom.inr K L L')) :
    I.comap (LieHom.fst K L L') ⊓ I'.comap (LieHom.snd K L L') ≤ X := fun p hp ↦ by
  have := X.add_mem (h hp.1) (h' hp.2)
  simpa using this

end Factor

variable [FiniteDimensional K L] [FiniteDimensional K L'] [IsKilling K L] [IsKilling K L']

/-- The compact and noncompact ideals of a product are the products of those of the factors. -/
private theorem compactIdeal_prod_aux :
    compactIdeal K (L × L') = (compactIdeal K L).comap (LieHom.fst K L L') ⊓
      (compactIdeal K L').comap (LieHom.snd K L L') ∧
    noncompactIdeal K (L × L') = (noncompactIdeal K L).comap (LieHom.fst K L L') ⊓
      (noncompactIdeal K L').comap (LieHom.snd K L L') := by
  have hA : (compactIdeal K L).comap (LieHom.fst K L L') ⊓
      (compactIdeal K L').comap (LieHom.snd K L L') ≤ compactIdeal K (L × L') :=
    prod_le (compactIdeal_le_iff.mpr (le_comap_inl id fun _ ↦ le_compactIdeal_of_isAtom))
      (compactIdeal_le_iff.mpr (le_comap_inr id fun _ ↦ le_compactIdeal_of_isAtom))
  have hB : (noncompactIdeal K L).comap (LieHom.fst K L L') ⊓
      (noncompactIdeal K L').comap (LieHom.snd K L L') ≤ noncompactIdeal K (L × L') :=
    prod_le (noncompactIdeal_le_iff.mpr (le_comap_inl Not fun _ ↦ le_noncompactIdeal_of_isAtom))
      (noncompactIdeal_le_iff.mpr (le_comap_inr Not fun _ ↦ le_noncompactIdeal_of_isAtom))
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
  -- In a modular lattice, `A ≤ X`, `B ≤ Y`, `A ⊔ B = ⊤` and `X ⊓ Y = ⊥` force `X = A`.
  have key {A B X Y : LieIdeal K (L × L')} (hA : A ≤ X) (hB : B ≤ Y) (hAB : A ⊔ B = ⊤)
      (hXY : Disjoint X Y) : X = A := by
    calc X = (A ⊔ B) ⊓ X := by rw [hAB, top_inf_eq]
      _ = A ⊔ B ⊓ X := sup_inf_assoc_of_le _ hA
      _ = A := by rw [(hXY.symm.mono_left hB).eq_bot, sup_bot_eq]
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
theorem mem_compactIdeal_prod_iff {p : L × L'} :
    p ∈ compactIdeal K (L × L') ↔ p.1 ∈ compactIdeal K L ∧ p.2 ∈ compactIdeal K L' := by
  rw [compactIdeal_prod]
  rfl

/-- **The noncompact ideal of a product consists of the pairs of elements of the noncompact
ideals.** -/
theorem mem_noncompactIdeal_prod_iff {p : L × L'} :
    p ∈ noncompactIdeal K (L × L') ↔ p.1 ∈ noncompactIdeal K L ∧ p.2 ∈ noncompactIdeal K L' := by
  rw [noncompactIdeal_prod]
  rfl

end LieAlgebra
