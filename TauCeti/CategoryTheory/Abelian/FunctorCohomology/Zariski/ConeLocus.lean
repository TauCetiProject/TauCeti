/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace.ConeLocus
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Transfer

/-!
# Pull-back to the cone locus of a Noether normalization is injective

Let `g : ι → L` be a tuple in a `k`-algebra `L` and `Λ : κ → ι → k` linear forms, with cone locus
`TauCeti.CommAlgCat.projSpace.coneLocus Λ g` and projection `coneProjection Λ g` to
`projSpace k κ`. Given a Galois closure `Γ` of `Λ` (`TauCeti.IsNoetherNormalization.GaloisClosure`),
we prove `TauCeti.CommAlgCat.projSpace.precomp_free_injective_of_galoisClosure`: for a functor
`T : C ⥤ CommAlgCat k` whose values are test rings, a coefficient functor `F` with Zariski descent
and any functor `O` through which the cone locus maps to `projSpace k κ`, pull-back along
`ℤ[O] ⟶ ℤ[projSpace k κ]` is injective on `Extⁿ(-, F)` as soon as multiplication by `|Γ.G|` is.
This is the transfer of `CategoryTheory.precomp_free_injective_of_isZariskiLocallyTop` for the
`|Γ.G|` maps from the Galois cover to `O`, whose density conditions are
`TauCeti.CommAlgCat.projSpace.exists_galoisCover_near_prime` and
`TauCeti.CommAlgCat.projSpace.exists_shift_near_prime`. Over a field of characteristic zero every
Noether normalization has a Galois closure, which gives
`TauCeti.CommAlgCat.projSpace.precomp_free_injective_of_isNoetherNormalization`.

## References

* [ShortProof]: `src/Lib/Cohomology/PointClass/ProjectiveSpace.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
  `New.Variety.CutsOutLocus.IsNoetherNormalization.pullback_injective`, restated for the cone of
  `g` in place of a projective scheme.
* A. Suslin and V. Voevodsky, *Singular homology of abstract algebraic varieties*, Invent. Math.
  123 (1996), 61–94, §§4–6.
-/

public section

open CategoryTheory Abelian

universe t w v u

namespace TauCeti.CommAlgCat.projSpace

section Pullback

variable {k : Type w} [CommRing k] {ι κ : Type w} [Fintype ι] {L : Type w} [CommRing L]
  [Algebra k L] {Λ : κ → ι → k} {g : ι → L} {C : Type u} [Category.{v} C]
  (T : C ⥤ CommAlgCat.{w} k)

/-- **Pull-back to the cone locus is injective.** Let `Γ` be a Galois closure of the linear forms
`Λ` at `g` over a Noetherian ring `k`, and `T : C ⥤ CommAlgCat k` a functor whose values are test
rings. Let `O` be a functor with maps `s` from the cone locus and `π` to `projSpace k κ` (both
after `T`) whose composite is the projection `[v] ↦ [Λ v]`. For a coefficient functor `F` with
Zariski descent, if multiplication by `|Γ.G|` is injective on `Extⁿ(ℤ[projSpace k κ], F)`, then
pull-back along `ℤ[π]` is injective on `Extⁿ(-, F)`. -/
theorem precomp_free_injective_of_galoisClosure [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})]
    [IsNoetherianRing k] [Finite κ] (Γ : IsNoetherNormalization.GaloisClosure.{w, w} k Λ g)
    (hT : ∀ c, IsTestRing (T.obj c)) {F : C ⥤ AddCommGrpCat.{max u v w}}
    (hF : HasZariskiDescent.{t} (T ⋙ forget₂ (CommAlgCat.{w} k) CommRingCat.{w}) F)
    {O : C ⥤ Type (max u v w)}
    (s : T ⋙ (coneLocus Λ g).toFunctor ⋙ uliftFunctor.{max u v} ⟶ O)
    (π : O ⟶ T ⋙ projSpace.{w} k κ ⋙ uliftFunctor.{max u v})
    (hπ : s ≫ π = T.whiskerLeft (Functor.whiskerRight (coneProjection Λ g) uliftFunctor.{max u v}))
    (n : ℕ) (hcard : Function.Injective fun x : Ext.{t}
      ((T ⋙ projSpace.{w} k κ ⋙ uliftFunctor.{max u v}) ⋙ AddCommGrpCat.free) F n ↦
        Nat.card Γ.G • x) :
    Function.Injective
      ((Ext.mk₀ (Functor.whiskerRight π AddCommGrpCat.free)).precomp F (zero_add n)) := by
  classical
  let := Fintype.ofFinite Γ.G
  let t (σ : Γ.G) : T ⋙ galoisCover Γ ⋙ uliftFunctor.{max u v} ⟶ O :=
    T.whiskerLeft (Functor.whiskerRight (galoisCoverToCone Γ σ) uliftFunctor.{max u v}) ≫ s
  -- the components of `t σ`, by unfolding the whiskerings, `≫` and `uliftFunctor.map`
  have t_app (σ : Γ.G) (c : C) (z : (T ⋙ galoisCover Γ ⋙ uliftFunctor.{max u v}).obj c) :
      (t σ).app c z = s.app c (ULift.up ((galoisCoverToCone Γ σ).app (T.obj c) z.down)) :=
    rfl
  have ht (σ : Γ.G) : t σ ≫ π = t 1 ≫ π := by
    simp only [t, Category.assoc, hπ, ← Functor.whiskerLeft_comp, ← Functor.whiskerRight_comp,
      galoisCoverToCone_comp_coneProjection]
  let p : T ⋙ galoisCover Γ ⋙ uliftFunctor.{max u v} ⟶
      T ⋙ projSpace.{w} k κ ⋙ uliftFunctor.{max u v} :=
    T.whiskerLeft
      (Functor.whiskerRight (galoisCoverToCone Γ 1 ≫ coneProjection Λ g) uliftFunctor)
  have hp : t 1 ≫ π = p := by
    simp only [t, p, Category.assoc, hπ, ← Functor.whiskerLeft_comp, ← Functor.whiskerRight_comp]
  -- the components of `p`, by unfolding the whiskerings, `≫` and `uliftFunctor.map`
  have p_app (c : C) (z : (T ⋙ galoisCover Γ ⋙ uliftFunctor.{max u v}).obj c) :
      p.app c z = ULift.up ((coneProjection Λ g).app (T.obj c)
        ((galoisCoverToCone Γ 1).app (T.obj c) z.down)) :=
    rfl
  refine precomp_free_injective_of_isZariskiLocallyTop _ hF t (t 1 ≫ π) ht ?_ ?_ n
    (by rwa [Nat.card_eq_fintype_card] at hcard)
  · rw [hp]
    refine (Subfunctor.isZariskiLocallyTop_iff _ _).mpr fun c y m hm ↦ ?_
    have := hT c
    obtain ⟨a, ha, h⟩ := exists_galoisCover_near_prime Γ (T.obj c) m y.down
    refine ⟨a, ha, fun c' φ hφ ↦ ?_⟩
    obtain ⟨y', hy'⟩ := h (T.obj c') (T.map φ) hφ
    refine ⟨ULift.up y', ?_⟩
    rw [p_app]
    -- `(T ⋙ projSpace k κ ⋙ uliftFunctor).map φ y` is `ULift.up ((projSpace k κ).map (T.map φ)
    -- y.down)` by `Functor.comp_map` and `uliftFunctor_map`
    exact congrArg ULift.up hy'
  · rw [hp]
    refine (Subfunctor.isZariskiLocallyTop_iff _ _).mpr fun c x m hm ↦ ?_
    have := hT c
    have hx := x.property
    rw [p_app, p_app] at hx
    obtain ⟨a, ha, τ, h⟩ := exists_shift_near_prime Γ (T.obj c) m x.val.1.down x.val.2.down
      (ULift.up.inj hx)
    refine ⟨a, ha, fun c' φ hφ ↦
      (mem_permutedPairs_iff _ _ _).mpr ⟨Equiv.mulLeft τ, fun σ ↦ ?_⟩⟩
    rw [fiberPairFunctor_map_val_fst, fiberPairFunctor_map_val_snd, t_app, t_app]
    -- `(T ⋙ galoisCover Γ ⋙ uliftFunctor).map φ z` is `ULift.up ((galoisCover Γ).map (T.map φ)
    -- z.down)` by `Functor.comp_map` and `uliftFunctor_map`
    exact congrArg (fun z ↦ s.app c' (ULift.up z)) (h (T.obj c') (T.map φ) hφ σ)

end Pullback

/-- **Pull-back to the cone locus of a Noether normalization is injective.** Over a field `k` of
characteristic zero, let `Λ` be a Noether normalization of a tuple `g` in a field `L`, and
`T : C ⥤ CommAlgCat k` a functor whose values are test rings. Let `O` be a functor with maps `s`
from the cone locus and `π` to `projSpace k κ` (both after `T`) whose composite is the projection
`[v] ↦ [Λ v]`. For a coefficient functor `F` with Zariski descent, if multiplication by every
non-zero integer is injective on `Extⁿ(ℤ[projSpace k κ], F)`, then pull-back along `ℤ[π]` is
injective on `Extⁿ(-, F)`. -/
theorem precomp_free_injective_of_isNoetherNormalization {k : Type w} [Field k] [CharZero k]
    {ι κ : Type w} [Fintype ι] [Finite κ] {L : Type w} [Field L] [Algebra k L] {Λ : κ → ι → k}
    {g : ι → L} {C : Type u} [Category.{v} C] (T : C ⥤ CommAlgCat.{w} k)
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})] (hΛ : IsNoetherNormalization.{w} k Λ g)
    (hT : ∀ c, IsTestRing (T.obj c)) {F : C ⥤ AddCommGrpCat.{max u v w}}
    (hF : HasZariskiDescent.{t} (T ⋙ forget₂ (CommAlgCat.{w} k) CommRingCat.{w}) F)
    {O : C ⥤ Type (max u v w)}
    (s : T ⋙ (coneLocus Λ g).toFunctor ⋙ uliftFunctor.{max u v} ⟶ O)
    (π : O ⟶ T ⋙ projSpace.{w} k κ ⋙ uliftFunctor.{max u v})
    (hπ : s ≫ π = T.whiskerLeft (Functor.whiskerRight (coneProjection Λ g) uliftFunctor.{max u v}))
    (n : ℕ) (hcard : ∀ m : ℕ, m ≠ 0 → Function.Injective fun x : Ext.{t}
      ((T ⋙ projSpace.{w} k κ ⋙ uliftFunctor.{max u v}) ⋙ AddCommGrpCat.free) F n ↦ m • x) :
    Function.Injective
      ((Ext.mk₀ (Functor.whiskerRight π AddCommGrpCat.free)).precomp F (zero_add n)) :=
  precomp_free_injective_of_galoisClosure T (hΛ.nonempty_galoisClosure.{w, w}).some hT hF s π hπ
    n (hcard _ Nat.card_pos.ne')

end TauCeti.CommAlgCat.projSpace
