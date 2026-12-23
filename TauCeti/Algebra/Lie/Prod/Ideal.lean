/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Semisimple.Defs
import TauCeti.Algebra.Lie.Ideal
import TauCeti.Algebra.Lie.SimpleIdeal

/-!
# Ideals of a product of Lie algebras

For Lie algebras `L` and `L'`, this file records some facts about the ideals of `L × L'`.

## Main results

* `LieIdeal.isAtom_comap_inf_ker`: if `f : M → L` maps `ker g` onto `L` and `ker f ⊓ ker g = ⊥`,
  then a simple ideal `I` of `L` gives the simple ideal `f⁻¹(I) ⊓ ker g` of `M`.
* `LieIdeal.isAtom_comap_fst_inf_ker_snd`, `LieIdeal.isAtom_comap_snd_inf_ker_fst`: a simple
  ideal `I` of `L` gives the simple ideal `I × 0` of `L × L'`, and likewise `0 × I'`.
* `LieIdeal.isAtom_prod_iff`: for semisimple `L`, `L'` and `L × L'`, these are all the simple ideals
  of `L × L'`.
* `LieIdeal.comap_fst_inf_comap_snd_le_iff`: the product ideal `I × I'` lies in an ideal `X` of
  `L × L'` exactly when `I × 0` and `0 × I'` do.
* `LieIdeal.comap_fst_inf_comap_snd_sup_eq_top`: if `A ⊔ B = ⊤` in `L` and `A' ⊔ B' = ⊤` in `L'`,
  then `(A × A') ⊔ (B × B') = ⊤` in `L × L'`.
* `LieIdeal.le_ker_snd_or_le_ker_fst`: an ideal of `L × L'` that is a simple Lie algebra lies in
  `L × 0` or in `0 × L'`.
* `LieIdeal.nonempty_equiv_left_or_right`: if `L` and `L'` are simple, an ideal of `L × L'` that is
  a simple Lie algebra is isomorphic to `L` or to `L'`.
-/

public section

namespace LieIdeal

variable {R M L L' : Type*} [CommRing R] [LieRing M] [LieAlgebra R M] [LieRing L]
  [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- If every element of `L` is `f p` for some `p ∈ ker g`, and `ker f ⊓ ker g = ⊥`, then a simple
ideal `I` of `L` gives the simple ideal `f⁻¹(I) ⊓ ker g` of `M`. -/
theorem isAtom_comap_inf_ker {f : M →ₗ⁅R⁆ L} {g : M →ₗ⁅R⁆ L'}
    (hf : ∀ x, ∃ p, f p = x ∧ g p = 0) (hfg : ∀ p, f p = 0 → g p = 0 → p = 0)
    {I : LieIdeal R L} (hI : IsAtom I) : IsAtom (I.comap f ⊓ g.ker) := by
  refine ⟨fun h ↦ hI.1 (eq_bot_iff.mpr fun x hx ↦ ?_), fun J hJ ↦ ?_⟩
  · obtain ⟨p, rfl, hp⟩ := hf x
    have hp' : p ∈ I.comap f ⊓ g.ker :=
      (LieSubmodule.mem_inf ..).mpr ⟨LieIdeal.mem_comap.mpr hx, LieHom.mem_ker.mpr hp⟩
    rw [h, LieSubmodule.mem_bot] at hp'
    rw [hp', map_zero]
    exact LieSubmodule.zero_mem _
  have hJle : J.map f ≤ I := LieIdeal.map_le_iff_le_comap.mpr (hJ.le.trans inf_le_left)
  have hJg : ∀ p ∈ J, g p = 0 := fun p hp ↦
    LieHom.mem_ker.mp ((LieSubmodule.mem_inf ..).mp (hJ.le hp)).2
  rcases hI.le_iff.mp hJle with h | h
  · refine eq_bot_iff.mpr fun p hp ↦ (LieSubmodule.mem_bot p).mpr (hfg p ?_ (hJg p hp))
    exact (LieSubmodule.mem_bot _).mp (h ▸ LieIdeal.mem_map hp)
  · refine absurd (fun p hp ↦ ?_) hJ.not_ge
    obtain ⟨hpI, hpg⟩ := (LieSubmodule.mem_inf ..).mp hp
    obtain ⟨q, hqp⟩ := LieIdeal.mem_map_of_surjective
      (fun x ↦ (hf x).imp fun _ h ↦ h.1) (h.symm ▸ LieIdeal.mem_comap.mp hpI : f p ∈ J.map f)
    have hpq : p = q := by
      refine sub_eq_zero.mp (hfg _ ?_ ?_)
      · rw [map_sub, hqp, sub_self]
      · rw [map_sub, LieHom.mem_ker.mp hpg, hJg q q.property, sub_self]
    exact hpq ▸ q.property

/-- A simple ideal `I` of `L` gives the simple ideal `I × 0` of `L × L'`. -/
theorem isAtom_comap_fst_inf_ker_snd {I : LieIdeal R L} (hI : IsAtom I) :
    IsAtom (I.comap (LieHom.fst R L L') ⊓ (LieHom.snd R L L').ker) :=
  isAtom_comap_inf_ker (fun x ↦ ⟨(x, 0), rfl, rfl⟩) (fun _ h₁ h₂ ↦ Prod.ext h₁ h₂) hI

/-- A simple ideal `I'` of `L'` gives the simple ideal `0 × I'` of `L × L'`. -/
theorem isAtom_comap_snd_inf_ker_fst {I' : LieIdeal R L'} (hI' : IsAtom I') :
    IsAtom (I'.comap (LieHom.snd R L L') ⊓ (LieHom.fst R L L').ker) :=
  isAtom_comap_inf_ker (fun x ↦ ⟨(0, x), rfl, rfl⟩) (fun _ h₁ h₂ ↦ Prod.ext h₂ h₁) hI'

/-- The product ideal `I × I'` lies in an ideal `X` of `L × L'` exactly when `I × 0` and `0 × I'`
do. -/
theorem comap_fst_inf_comap_snd_le_iff {X : LieIdeal R (L × L')} {I : LieIdeal R L}
    {I' : LieIdeal R L'} :
    I.comap (LieHom.fst R L L') ⊓ I'.comap (LieHom.snd R L L') ≤ X ↔
      I ≤ X.comap (LieHom.inl R L L') ∧ I' ≤ X.comap (LieHom.inr R L L') := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨h, h'⟩ p hp ↦ ?_⟩
  · exact h ((LieSubmodule.mem_inf ..).mpr
      ⟨LieIdeal.mem_comap.mpr hx, LieIdeal.mem_comap.mpr I'.zero_mem⟩)
  · exact h ((LieSubmodule.mem_inf ..).mpr
      ⟨LieIdeal.mem_comap.mpr I.zero_mem, LieIdeal.mem_comap.mpr hx⟩)
  obtain ⟨hp₁, hp₂⟩ := (LieSubmodule.mem_inf ..).mp hp
  simpa using X.add_mem (h (LieIdeal.mem_comap.mp hp₁)) (h' (LieIdeal.mem_comap.mp hp₂))

/-- The simple ideals of a product of semisimple Lie algebras are the ideals `I × 0` and `0 × I'`, for
simple ideals `I` of `L` and `I'` of `L'`. -/
theorem isAtom_prod_iff [LieAlgebra.IsSemisimple R L] [LieAlgebra.IsSemisimple R L']
    [LieAlgebra.IsSemisimple R (L × L')] {K : LieIdeal R (L × L')} :
    IsAtom K ↔
      (∃ I : LieIdeal R L, IsAtom I ∧ I.comap (LieHom.fst R L L') ⊓ (LieHom.snd R L L').ker = K) ∨
      ∃ I' : LieIdeal R L', IsAtom I' ∧
        I'.comap (LieHom.snd R L L') ⊓ (LieHom.fst R L L').ker = K := by
  constructor
  · intro hK
    -- The ideals on the right are simple, and together they generate `L × L'`.
    let S : Set (LieIdeal R (L × L')) := {K |
      (∃ I : LieIdeal R L, IsAtom I ∧ I.comap (LieHom.fst R L L') ⊓ (LieHom.snd R L L').ker = K) ∨
      ∃ I' : LieIdeal R L', IsAtom I' ∧
        I'.comap (LieHom.snd R L L') ⊓ (LieHom.fst R L L').ker = K}
    refine LieAlgebra.IsSemisimple.mem_of_isAtom_of_sSup_eq_top (S := S) ?_ ?_ hK
    · rintro _ (⟨I, hI, rfl⟩ | ⟨I', hI', rfl⟩)
      · exact isAtom_comap_fst_inf_ker_snd hI
      · exact isAtom_comap_snd_inf_ker_fst hI'
    · have h : (⊤ : LieIdeal R L).comap (LieHom.fst R L L') ⊓
          (⊤ : LieIdeal R L').comap (LieHom.snd R L L') ≤ sSup S := by
        refine comap_fst_inf_comap_snd_le_iff.mpr ⟨?_, ?_⟩
        · rw [← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := R) (L := L)]
          exact sSup_le fun I hI x hx ↦ LieIdeal.mem_comap.mpr <|
            le_sSup (show _ ∈ S from .inl ⟨I, hI, rfl⟩)
              ((LieSubmodule.mem_inf ..).mpr ⟨LieIdeal.mem_comap.mpr hx, LieHom.mem_ker.mpr rfl⟩)
        · rw [← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := R) (L := L')]
          exact sSup_le fun I hI x hx ↦ LieIdeal.mem_comap.mpr <|
            le_sSup (show _ ∈ S from .inr ⟨I, hI, rfl⟩)
              ((LieSubmodule.mem_inf ..).mpr ⟨LieIdeal.mem_comap.mpr hx, LieHom.mem_ker.mpr rfl⟩)
      refine eq_top_iff.mpr (le_trans (fun p _ ↦ ?_) h)
      exact (LieSubmodule.mem_inf ..).mpr
        ⟨LieIdeal.mem_comap.mpr (LieSubmodule.mem_top _),
          LieIdeal.mem_comap.mpr (LieSubmodule.mem_top _)⟩
  · rintro (⟨I, hI, rfl⟩ | ⟨I', hI', rfl⟩)
    · exact isAtom_comap_fst_inf_ker_snd hI
    · exact isAtom_comap_snd_inf_ker_fst hI'

/-- If `A ⊔ B = ⊤` in `L` and `A' ⊔ B' = ⊤` in `L'`, then the product ideals `A × A'` and `B × B'`
of `L × L'` also have supremum `⊤`. -/
theorem comap_fst_inf_comap_snd_sup_eq_top {A B : LieIdeal R L} {A' B' : LieIdeal R L'}
    (h : A ⊔ B = ⊤) (h' : A' ⊔ B' = ⊤) :
    A.comap (LieHom.fst R L L') ⊓ A'.comap (LieHom.snd R L L') ⊔
      B.comap (LieHom.fst R L L') ⊓ B'.comap (LieHom.snd R L L') = ⊤ := by
  refine eq_top_iff.mpr fun p _ ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := (LieSubmodule.mem_sup ..).mp (h ▸ LieSubmodule.mem_top p.1)
  obtain ⟨a', ha', b', hb', hab'⟩ := (LieSubmodule.mem_sup ..).mp (h' ▸ LieSubmodule.mem_top p.2)
  refine (LieSubmodule.mem_sup ..).mpr ⟨(a, a'), ?_, (b, b'), ?_, Prod.ext hab hab'⟩
  · exact (LieSubmodule.mem_inf ..).mpr ⟨LieIdeal.mem_comap.mpr ha, LieIdeal.mem_comap.mpr ha'⟩
  · exact (LieSubmodule.mem_inf ..).mpr ⟨LieIdeal.mem_comap.mpr hb, LieIdeal.mem_comap.mpr hb'⟩

/-- An ideal of `L × L'` that is a simple Lie algebra lies in `L × 0` or in `0 × L'`: otherwise it
meets both in zero, and then it is abelian. -/
theorem le_ker_snd_or_le_ker_fst (I : LieIdeal R (L × L')) [LieAlgebra.IsSimple R I] :
    I ≤ (LieHom.snd R L L').ker ∨ I ≤ (LieHom.fst R L L').ker := by
  by_contra! h
  refine LieAlgebra.IsSimple.non_abelian R (L := I) ⟨fun x y ↦ Subtype.ext ?_⟩
  have h₁ : ⁅x.val, ((y.val.1, 0) : L × L')⁆ = 0 :=
    eq_zero_of_not_le_ker h.1 (lie_mem_left R _ I x.val _ x.property) (by simp)
  have h₂ : ⁅x.val, ((0, y.val.2) : L × L')⁆ = 0 :=
    eq_zero_of_not_le_ker h.2 (lie_mem_left R _ I x.val _ x.property) (by simp)
  have h₁' : ⁅x.val.1, y.val.1⁆ = 0 := by
    simpa only [LieAlgebra.Prod.bracket_apply, Prod.fst_zero] using congrArg Prod.fst h₁
  have h₂' : ⁅x.val.2, y.val.2⁆ = 0 := by
    simpa only [LieAlgebra.Prod.bracket_apply, Prod.snd_zero] using congrArg Prod.snd h₂
  rw [LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket, LieAlgebra.Prod.bracket_apply, h₁',
    h₂', Prod.mk_zero_zero, ZeroMemClass.coe_zero]

/-- If `L` and `L'` are simple, an ideal of `L × L'` that is a simple Lie algebra is isomorphic to
`L` or to `L'`. -/
theorem nonempty_equiv_left_or_right [LieAlgebra.IsSimple R L] [LieAlgebra.IsSimple R L']
    (I : LieIdeal R (L × L')) [LieAlgebra.IsSimple R I] :
    Nonempty (I ≃ₗ⁅R⁆ L) ∨ Nonempty (I ≃ₗ⁅R⁆ L') := by
  rcases I.le_ker_snd_or_le_ker_fst with h | h
  · exact .inl <| nonempty_equiv_of_surjective LieHom.fst_surjective fun x hx h₁ ↦
      Prod.ext (by simpa using h₁) (by simpa using LieHom.mem_ker.mp (h hx))
  · exact .inr <| nonempty_equiv_of_surjective LieHom.snd_surjective fun x hx h₂ ↦
      Prod.ext (by simpa using LieHom.mem_ker.mp (h hx)) (by simpa using h₂)

end LieIdeal
