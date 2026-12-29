/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.Semisimple.Basic
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.SimpleIdeal

/-!
# Ideals of a product of Lie algebras

For Lie algebras `L` and `L'`, this file records some facts about the ideals of `L × L'`.

## Main results

* `LieIdeal.isAtom_comap_inf_ker`: if `f : M → L` maps `ker g` onto `L` and `ker f ⊓ ker g = ⊥`,
  then a simple ideal `I` of `L` gives the simple ideal `f⁻¹(I) ⊓ ker g` of `M`.
* `LieIdeal.exists_isAtom_comap_inf_ker_eq`: conversely, if `f` is surjective and
  `ker f ⊓ ker g = ⊥`, then every simple ideal of `M` contained in `ker g` has this form.
* `LieIdeal.map_comap_inf_ker`: if `f` maps `ker g` onto `L`, then `f(f⁻¹(I) ⊓ ker g) = I` for every
  ideal `I` of `L`.
* `LieIdeal.comap_map_inf_ker`: if `f` is surjective and `ker f ⊓ ker g = ⊥`, then
  `f⁻¹(f(J)) ⊓ ker g = J` for every ideal `J` of `M` contained in `ker g`.
* `LieIdeal.not_isLieAbelian_comap_inf_ker`: if `f` maps `ker g` onto `L` and `I` is not abelian,
  then neither is `f⁻¹(I) ⊓ ker g`.
* `LieIdeal.isAtom_comap_fst_inf_ker_snd`, `LieIdeal.isAtom_comap_snd_inf_ker_fst`: a simple
  ideal `I` of `L` gives the simple ideal `I × 0` of `L × L'`, and likewise `0 × I'`.
* `LieIdeal.isAtom_prod_iff`: if `L` or `L'` has trivial centre, for instance if one of them is
  semisimple, these are all the simple ideals of `L × L'`.
* `LieAlgebra.IsSemisimple.instProd`: a product of two semisimple Lie algebras is semisimple.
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

/-- If every element of `L` is `f p` for some `p ∈ ker g`, then `f` maps the ideal `f⁻¹(I) ⊓ ker g`
of `M` onto the ideal `I` of `L`. -/
theorem map_comap_inf_ker {f : M →ₗ⁅R⁆ L} {g : M →ₗ⁅R⁆ L'} (hf : ∀ x, ∃ p, f p = x ∧ g p = 0)
    (I : LieIdeal R L) : (I.comap f ⊓ g.ker).map f = I := by
  refine le_antisymm (LieIdeal.map_le_iff_le_comap.mpr inf_le_left) fun x hx ↦ ?_
  obtain ⟨p, rfl, hp⟩ := hf x
  exact LieIdeal.mem_map
    ((LieSubmodule.mem_inf ..).mpr ⟨LieIdeal.mem_comap.mpr hx, LieHom.mem_ker.mpr hp⟩)

/-- If `f` is surjective and `ker f ⊓ ker g = ⊥`, then an ideal `J` of `M` contained in `ker g` is
recovered from its image as `f⁻¹(f(J)) ⊓ ker g`. -/
theorem comap_map_inf_ker {f : M →ₗ⁅R⁆ L} {g : M →ₗ⁅R⁆ L'}
    (hf : Function.Surjective f) (hfg : ∀ p, f p = 0 → g p = 0 → p = 0)
    {J : LieIdeal R M} (hJ : J ≤ g.ker) : (J.map f).comap f ⊓ g.ker = J := by
  refine le_antisymm (fun p hp ↦ ?_) (le_inf (LieIdeal.map_le_iff_le_comap.mp le_rfl) hJ)
  obtain ⟨hpJ, hpg⟩ := (LieSubmodule.mem_inf ..).mp hp
  obtain ⟨q, hqp⟩ := LieIdeal.mem_map_of_surjective hf (LieIdeal.mem_comap.mp hpJ)
  have hpq : p = q := by
    refine sub_eq_zero.mp (hfg _ ?_ ?_)
    · rw [map_sub, hqp, sub_self]
    · rw [map_sub, LieHom.mem_ker.mp hpg, LieHom.mem_ker.mp (hJ q.property), sub_self]
  exact hpq ▸ q.property

/-- If every element of `L` is `f p` for some `p ∈ ker g`, and `ker f ⊓ ker g = ⊥`, then a simple
ideal `I` of `L` gives the simple ideal `f⁻¹(I) ⊓ ker g` of `M`. -/
theorem isAtom_comap_inf_ker {f : M →ₗ⁅R⁆ L} {g : M →ₗ⁅R⁆ L'}
    (hf : ∀ x, ∃ p, f p = x ∧ g p = 0) (hfg : ∀ p, f p = 0 → g p = 0 → p = 0)
    {I : LieIdeal R L} (hI : IsAtom I) : IsAtom (I.comap f ⊓ g.ker) := by
  refine ⟨fun h ↦ hI.1 ?_, fun J hJ ↦ ?_⟩
  · rw [← map_comap_inf_ker hf I, h, (LieIdeal.gc_map_comap f).l_bot]
  have hf' : Function.Surjective f := fun x ↦ (hf x).imp fun _ h ↦ h.1
  have hJ' := comap_map_inf_ker hf' hfg (hJ.le.trans inf_le_right)
  rcases hI.le_iff.mp (LieIdeal.map_le_iff_le_comap.mpr (hJ.le.trans inf_le_left)) with h | h
  · rw [← hJ', h, ← (LieIdeal.gc_map_comap f).l_bot, comap_map_inf_ker hf' hfg bot_le]
  · exact absurd (h ▸ hJ').symm hJ.ne

/-- If `f` is surjective and `ker f ⊓ ker g = ⊥`, then every simple ideal `K` of `M` contained in
`ker g` is `f⁻¹(I) ⊓ ker g` for a simple ideal `I` of `L`. This is the converse of
`LieIdeal.isAtom_comap_inf_ker`. -/
theorem exists_isAtom_comap_inf_ker_eq {f : M →ₗ⁅R⁆ L} {g : M →ₗ⁅R⁆ L'}
    (hf : Function.Surjective f) (hfg : ∀ p, f p = 0 → g p = 0 → p = 0)
    {K : LieIdeal R M} (hK : IsAtom K) (hKg : K ≤ g.ker) :
    ∃ I : LieIdeal R L, IsAtom I ∧ I.comap f ⊓ g.ker = K := by
  have hK' := comap_map_inf_ker hf hfg hKg
  refine ⟨K.map f, ⟨fun h ↦ hK.1 ?_, fun J hJ ↦ (LieSubmodule.eq_bot_iff _).mpr fun x hx ↦ ?_⟩, hK'⟩
  · rw [← hK', h, ← (LieIdeal.gc_map_comap f).l_bot, comap_map_inf_ker hf hfg bot_le]
  -- A smaller ideal `J` gives an ideal `f⁻¹(J) ⊓ ker g` smaller than `K`, which is then zero.
  have hlt : J.comap f ⊓ g.ker < K :=
    ((inf_le_inf_right _ (LieIdeal.comap_mono hJ.le)).trans_eq hK').lt_of_ne fun h ↦
      hJ.not_ge (LieIdeal.map_le_iff_le_comap.mpr (h.ge.trans inf_le_left))
  -- An element of `J` is the image of an element of `K`, which lies in `f⁻¹(J) ⊓ ker g`.
  obtain ⟨q, rfl⟩ := LieIdeal.mem_map_of_surjective hf (hJ.le hx)
  have hq : (q : M) ∈ J.comap f ⊓ g.ker :=
    (LieSubmodule.mem_inf ..).mpr ⟨LieIdeal.mem_comap.mpr hx, hKg q.property⟩
  rw [hK.2 _ hlt, LieSubmodule.mem_bot] at hq
  rw [hq, map_zero]

/-- If every element of `L` is `f p` for some `p ∈ ker g`, and the ideal `I` of `L` is not abelian,
then neither is the ideal `f⁻¹(I) ⊓ ker g` of `M`. -/
theorem not_isLieAbelian_comap_inf_ker {f : M →ₗ⁅R⁆ L} {g : M →ₗ⁅R⁆ L'}
    (hf : ∀ x, ∃ p, f p = x ∧ g p = 0) {I : LieIdeal R L} (hI : ¬ IsLieAbelian I) :
    ¬ IsLieAbelian (I.comap f ⊓ g.ker : LieIdeal R M) := by
  -- `f` restricts to a surjection from `f⁻¹(I) ⊓ ker g` onto `I`.
  refine fun h ↦ hI <| Function.Surjective.isLieAbelian (f := (f.lieIdealComap I).comp
    (LieIdeal.inclusion inf_le_left)) (fun ⟨x, hx⟩ ↦ ?_) h
  obtain ⟨p, rfl, hp⟩ := hf x
  exact ⟨⟨p, (LieSubmodule.mem_inf ..).mpr ⟨LieIdeal.mem_comap.mpr hx, LieHom.mem_ker.mpr hp⟩⟩,
    Subtype.ext (LieHom.coe_lieIdealComap_apply ..)⟩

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

/-- If every element of `L` is `f q` for some `q ∈ ker g`, then `f` maps every ideal `K` of `M` that
meets `ker g` in zero into the centre of `L`. -/
private theorem mem_center_of_disjoint_ker {f : M →ₗ⁅R⁆ L} {g : M →ₗ⁅R⁆ L'}
    (hf : ∀ x, ∃ q, f q = x ∧ g q = 0) {K : LieIdeal R M} (hK : Disjoint K g.ker) {p : M}
    (hp : p ∈ K) : f p ∈ LieAlgebra.center R L := by
  refine (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr fun x ↦ ?_
  obtain ⟨q, rfl, hq⟩ := hf x
  -- The bracket `⁅q, p⁆` lies in `K` and in `ker g`, so it is zero.
  have h := hK.le_bot ((LieSubmodule.mem_inf ..).mpr
    ⟨lie_mem_right R _ K q p hp, LieHom.mem_ker.mpr (by rw [LieHom.map_lie, hq, zero_lie])⟩)
  rw [← LieHom.map_lie, (LieSubmodule.mem_bot _).mp h, map_zero]

/-- The simple ideals of a product of two Lie algebras, one of which has trivial centre, for
instance is semisimple, are the ideals `I × 0` and `0 × I'`, for simple ideals `I` of `L` and `I'`
of `L'`. -/
theorem isAtom_prod_iff (hcenter : LieAlgebra.center R L = ⊥ ∨ LieAlgebra.center R L' = ⊥)
    {K : LieIdeal R (L × L')} :
    IsAtom K ↔
      (∃ I : LieIdeal R L, IsAtom I ∧ I.comap (LieHom.fst R L L') ⊓ (LieHom.snd R L L').ker = K) ∨
      ∃ I' : LieIdeal R L', IsAtom I' ∧
        I'.comap (LieHom.snd R L L') ⊓ (LieHom.fst R L L').ker = K := by
  refine ⟨fun hK ↦ ?_, ?_⟩
  · by_cases h : K ≤ (LieHom.snd R L L').ker
    · exact .inl <| exists_isAtom_comap_inf_ker_eq LieHom.fst_surjective
        (fun _ h₁ h₂ ↦ Prod.ext h₁ h₂) hK h
    by_cases h' : K ≤ (LieHom.fst R L L').ker
    · exact .inr <| exists_isAtom_comap_inf_ker_eq LieHom.snd_surjective
        (fun _ h₁ h₂ ↦ Prod.ext h₂ h₁) hK h'
    -- Otherwise `K` meets both factors in zero, so it brackets to zero with them. Then its
    -- components are central, so one of them vanishes and `K` lies in a factor after all.
    rcases hcenter with hL | hL'
    · refine absurd (fun p hp ↦ ?_) h'
      have hc := mem_center_of_disjoint_ker (f := LieHom.fst R L L') (fun x ↦ ⟨(x, 0), rfl, rfl⟩)
        (hK.not_le_iff_disjoint.mp h) hp
      rw [hL] at hc
      exact LieHom.mem_ker.mpr ((LieSubmodule.mem_bot _).mp hc)
    · refine absurd (fun p hp ↦ ?_) h
      have hc := mem_center_of_disjoint_ker (f := LieHom.snd R L L') (fun x ↦ ⟨(0, x), rfl, rfl⟩)
        (hK.not_le_iff_disjoint.mp h') hp
      rw [hL'] at hc
      exact LieHom.mem_ker.mpr ((LieSubmodule.mem_bot _).mp hc)
  · rintro (⟨I, hI, rfl⟩ | ⟨I', hI', rfl⟩)
    · exact isAtom_comap_fst_inf_ker_snd hI
    · exact isAtom_comap_snd_inf_ker_fst hI'

/-- Let `L` be semisimple and `ker f ⊓ ker g = ⊥`. If every simple ideal of `M` is either
`f⁻¹(I₁) ⊓ ker g` for a simple ideal `I₁` of `L` or contained in `ker f`, then `f⁻¹(I) ⊓ ker g` is
independent of the other simple ideals of `M`, for every simple ideal `I` of `L`. -/
private theorem disjoint_comap_inf_ker_sSup [LieAlgebra.IsSemisimple R L] {f : M →ₗ⁅R⁆ L}
    {g : M →ₗ⁅R⁆ L'} (hfg : ∀ p, f p = 0 → g p = 0 → p = 0)
    (hatom : ∀ J : LieIdeal R M, IsAtom J →
      (∃ I₁ : LieIdeal R L, IsAtom I₁ ∧ I₁.comap f ⊓ g.ker = J) ∨ J ≤ f.ker)
    {I : LieIdeal R L} (hI : IsAtom I) :
    Disjoint (I.comap f ⊓ g.ker) (sSup ({J : LieIdeal R M | IsAtom J} \ {I.comap f ⊓ g.ker})) := by
  -- The other simple ideals lie in `f⁻¹(C)`, where `C` is the sum of the simple ideals of `L` other
  -- than `I`.
  have hle : sSup ({J : LieIdeal R M | IsAtom J} \ {I.comap f ⊓ g.ker}) ≤
      (sSup ({J : LieIdeal R L | IsAtom J} \ {I})).comap f := by
    refine sSup_le fun J ⟨hJ, hne⟩ ↦ ?_
    rcases hatom J hJ with ⟨I₁, hI₁, rfl⟩ | h
    · exact inf_le_left.trans (LieIdeal.comap_mono (le_sSup ⟨hI₁, fun h ↦ hne (h ▸ rfl)⟩))
    · exact h.trans (LieHom.ker_le_comap _ _)
  refine Disjoint.mono_right hle (disjoint_iff_inf_le.mpr fun p hp ↦ ?_)
  simp only [LieSubmodule.mem_inf, LieIdeal.mem_comap, LieHom.mem_ker] at hp
  have hfp := (LieAlgebra.IsSemisimple.sSupIndep_isAtom hI).le_bot
    ((LieSubmodule.mem_inf ..).mpr ⟨hp.1.1, hp.2⟩)
  exact (LieSubmodule.mem_bot p).mpr (hfg p ((LieSubmodule.mem_bot _).mp hfp) hp.1.2)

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

namespace LieAlgebra

open _root_.LieIdeal

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- A product of two semisimple Lie algebras is semisimple. -/
instance IsSemisimple.instProd [IsSemisimple R L] [IsSemisimple R L'] :
    IsSemisimple R (L × L') where
  sSup_atoms_eq_top := by
    have h : (⊤ : LieIdeal R L).comap (LieHom.fst R L L') ⊓
        (⊤ : LieIdeal R L').comap (LieHom.snd R L L') ≤
          sSup {K : LieIdeal R (L × L') | IsAtom K} := by
      rw [comap_fst_inf_comap_snd_le_iff, ← sSup_atoms_eq_top (R := R) (L := L),
        ← sSup_atoms_eq_top (R := R) (L := L')]
      exact ⟨sSup_le fun I hI x hx ↦ le_sSup (Set.mem_ofPred.mpr (isAtom_comap_fst_inf_ker_snd hI))
          (by simpa [LieSubmodule.mem_inf, LieHom.mem_ker] using hx),
        sSup_le fun I hI x hx ↦ le_sSup (Set.mem_ofPred.mpr (isAtom_comap_snd_inf_ker_fst hI))
          (by simpa [LieSubmodule.mem_inf, LieHom.mem_ker] using hx)⟩
    exact top_le_iff.mp (le_trans (fun p _ ↦ by simp [LieSubmodule.mem_inf]) h)
  sSupIndep_isAtom := by
    have hatom {K : LieIdeal R (L × L')} (hK : IsAtom K) :=
      (isAtom_prod_iff (.inl (center_eq_bot R L))).mp hK
    intro K hK
    rcases hatom hK with ⟨I, hI, rfl⟩ | ⟨I, hI, rfl⟩
    · exact disjoint_comap_inf_ker_sSup (fun _ h₁ h₂ ↦ Prod.ext h₁ h₂)
        (fun J hJ ↦ (hatom hJ).imp_right fun ⟨_, _, h⟩ ↦ h ▸ inf_le_right) hI
    · exact disjoint_comap_inf_ker_sSup (fun _ h₁ h₂ ↦ Prod.ext h₂ h₁)
        (fun J hJ ↦ (hatom hJ).symm.imp_right fun ⟨_, _, h⟩ ↦ h ▸ inf_le_right) hI
  non_abelian_of_isAtom K hK := by
    rcases (isAtom_prod_iff (.inl (center_eq_bot R L))).mp hK with
      ⟨I, hI, rfl⟩ | ⟨I, hI, rfl⟩
    · exact not_isLieAbelian_comap_inf_ker (fun x ↦ ⟨(x, 0), rfl, rfl⟩)
        (non_abelian_of_isAtom I hI)
    · exact not_isLieAbelian_comap_inf_ker (fun x ↦ ⟨(0, x), rfl, rfl⟩)
        (non_abelian_of_isAtom I hI)

end LieAlgebra
