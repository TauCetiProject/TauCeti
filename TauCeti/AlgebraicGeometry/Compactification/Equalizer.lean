/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.FinitePresentation
public import TauCeti.AlgebraicGeometry.Compactification.Strict
public import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Equalizers of scheme compactifications

Let `a b : C ⟶ D` be parallel morphisms of compactifications of `f : X ⟶ S`. Their ambient maps
`C.Xbar ⟶ D.Xbar` agree after the proper, hence separated, map `D.p`, so their equalizer is a
closed subscheme `E` of `C.Xbar`: the base change of the diagonal of `D.p` along the map
`C.Xbar ⟶ D.Xbar ×_S D.Xbar` induced by the two ambient maps. Both ambient maps restrict to `D.j`
on the interior, so `C.j` factors through `E`, and as `E ⟶ C.Xbar` is a monomorphism, `X` is the
inverse image of the interior of `C` in `E`. Hence `X ⟶ E` is a quasi-compact open immersion and
`E` is a compactification of `f` (`TauCeti.Compactification.equalizerFork`). It is the equalizer
of `a` and `b` in the category of compactifications
(`TauCeti.Compactification.equalizerForkIsLimit`), so this category has equalizers, and its
inclusion into `C` is strict (`TauCeti.Compactification.strict_equalizerFork_ι`). The equalizer of
a morphism with itself is its whole source.

Over a finitely presented `C`, the equalizer is again finitely presented: the diagonal of the
proper map `D.p` is locally of finite presentation, so `E ⟶ C.Xbar` is a closed immersion of
finite presentation. Hence the finitely presented compactifications are closed under equalizers,
so their full subcategory `TauCeti.FPCompactification f` has equalizers too, and any two parallel
morphisms of finitely presented compactifications are equalized by a strict morphism out of a
finitely presented compactification
(`TauCeti.FPCompactification.exists_strict_comp_eq_comp`). Unlike the strict equalizing morphism
out of a dense common refinement (`TauCeti.Compactification.exists_strict_comp_eq_comp`), this
construction needs no schematic closure and no hypothesis on `S`; schematic closures need not be
finitely presented over a non-noetherian base.

## Main declarations

* `TauCeti.Compactification.equalizerFork`, `TauCeti.Compactification.equalizerForkIsLimit`: the
  equalizer of two parallel morphisms of compactifications.
* `TauCeti.Compactification.strict_ι_of_isLimit`, `TauCeti.Compactification.strict_equalizer_ι`:
  equalizer inclusions are strict.
* `TauCeti.FPCompactification.exists_strict_comp_eq_comp`: parallel morphisms of finitely
  presented compactifications are equalized by a strict morphism of finitely presented
  compactifications.

## References

* B. Zavyalov, *Mod-p Poincaré duality in p-adic analytic geometry*, Ann. of Math. 201 (2025),
  arXiv:2111.01830, Corollary 2.1.5 and its proof.
* The Stacks Project, tag 01KM, for the equalizer of morphisms into a separated scheme, and
  tag 0818, for the finite presentation of the diagonal.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace TauCeti

variable {X S : Scheme.{u}} {f : X ⟶ S}

namespace Compactification

variable {C D : Compactification f} (a b : C ⟶ D)

/-- The ambient maps of two parallel morphisms of compactifications agree after the structure
map of the target. -/
theorem hom_h_comp_p_eq : a.hom.h ≫ D.p = b.hom.h ≫ D.p := by
  rw [a.hom.h_π, b.hom.h_π]

/-- The ambient maps of two parallel morphisms of compactifications agree on the interior. -/
theorem j_comp_hom_h_eq : C.j ≫ a.hom.h = C.j ≫ b.hom.h := by
  rw [a.hom.ι_h, b.hom.ι_h]

/-- The equalizer of the ambient maps of two parallel morphisms of compactifications is a closed
subscheme of the source ambient scheme. -/
instance isClosedImmersion_equalizer_ι_hom_h : IsClosedImmersion (equalizer.ι a.hom.h b.hom.h) :=
  isClosedImmersion_equalizer_ι D.p (hom_h_comp_p_eq a b)

/-- The interior `X` is the inverse image of the interior of `C` in the equalizer of the ambient
maps: the square formed by the factorization of `C.j` through the equalizer, the inclusion of the
equalizer and the identity of `X` is cartesian. -/
theorem isPullback_equalizer_lift :
    IsPullback (𝟙 X) (equalizer.lift C.j (j_comp_hom_h_eq a b)) C.j
      (equalizer.ι a.hom.h b.hom.h) :=
  IsPullback.of_horiz_isIso_mono ⟨by simp⟩

instance isOpenImmersion_equalizer_lift :
    IsOpenImmersion (equalizer.lift C.j (j_comp_hom_h_eq a b)) :=
  MorphismProperty.of_isPullback (isPullback_equalizer_lift a b) inferInstance

instance quasiCompact_equalizer_lift : QuasiCompact (equalizer.lift C.j (j_comp_hom_h_eq a b)) :=
  MorphismProperty.of_isPullback (isPullback_equalizer_lift a b) inferInstance

/-- The equalizer of two parallel morphisms `a b : C ⟶ D` of compactifications: the closed
subscheme of `C.Xbar` on which the two ambient maps agree, with the interior of `C`. -/
-- The ambient scheme and maps must compute when elaborating the dependent projection formulas.
@[expose, implicit_reducible]
noncomputable def equalizerFork : Fork a b :=
  Fork.ofι (P := ofHom (equalizer.lift C.j (j_comp_hom_h_eq a b))
      (equalizer.ι a.hom.h b.hom.h ≫ C.p) (by simp))
    (ObjectProperty.homMk
      { h := equalizer.ι a.hom.h b.hom.h
        ι_h := equalizer.lift_ι _ _
        h_π := rfl })
    (ObjectProperty.hom_ext _ <| Factorisation.Hom.ext <| equalizer.condition _ _)

@[simp]
theorem equalizerFork_pt_Xbar : (equalizerFork a b).pt.Xbar = equalizer a.hom.h b.hom.h :=
  (rfl)

@[simp]
theorem equalizerFork_pt_j :
    (equalizerFork a b).pt.j = equalizer.lift C.j (j_comp_hom_h_eq a b) :=
  (rfl)

@[simp]
theorem equalizerFork_pt_p : (equalizerFork a b).pt.p = equalizer.ι a.hom.h b.hom.h ≫ C.p :=
  (rfl)

@[simp]
theorem equalizerFork_ι_hom_h : (equalizerFork a b).ι.hom.h = equalizer.ι a.hom.h b.hom.h :=
  (rfl)

/-- The inclusion of the equalizer of `a` and `b` is a closed immersion of ambient schemes. -/
instance isClosedImmersion_equalizerFork_ι_hom_h :
    IsClosedImmersion (equalizerFork a b).ι.hom.h :=
  isClosedImmersion_equalizer_ι_hom_h a b

/-- `equalizerFork a b` is the equalizer of `a` and `b` in the category of compactifications:
a morphism `k : E ⟶ C` with `k ≫ a = k ≫ b` factors through it, via the factorization of the
ambient map of `k` through the equalizer of the ambient maps. -/
noncomputable def equalizerForkIsLimit : IsLimit (equalizerFork a b) :=
  Fork.IsLimit.mk' _ fun s ↦
    have hs : s.ι.hom.h ≫ a.hom.h = s.ι.hom.h ≫ b.hom.h := by
      simpa using congrArg (fun k ↦ k.hom.h) s.condition
    ⟨ObjectProperty.homMk
        { h := equalizer.lift s.ι.hom.h hs
          ι_h := by
            rw [← cancel_mono (equalizer.ι a.hom.h b.hom.h)]
            simp [s.ι.hom.ι_h]
          h_π := by simp [s.ι.hom.h_π] },
      ObjectProperty.hom_ext _ <| Factorisation.Hom.ext <| by simp,
      fun {m} hm ↦ ObjectProperty.hom_ext _ <| Factorisation.Hom.ext <| by
        rw [← cancel_mono (equalizer.ι a.hom.h b.hom.h)]
        simpa using congrArg (fun k ↦ k.hom.h) hm⟩

instance : HasEqualizers (Compactification f) :=
  have {C D : Compactification f} {a b : C ⟶ D} : HasLimit (parallelPair a b) :=
    ⟨⟨⟨_, equalizerForkIsLimit a b⟩⟩⟩
  hasEqualizers_of_hasLimit_parallelPair _

/-- The inclusion of the equalizer of two parallel morphisms of compactifications is strict. -/
theorem strict_equalizerFork_ι : strict f (equalizerFork a b).ι :=
  (strict_iff_isPullback _).mpr (isPullback_equalizer_lift a b)

/-- The inclusion of any equalizer of two parallel morphisms of compactifications is strict. -/
theorem strict_ι_of_isLimit {c : Fork a b} (hc : IsLimit c) : strict f c.ι := by
  have h := hc.conePointUniqueUpToIso_hom_comp (equalizerForkIsLimit a b) WalkingParallelPair.zero
  rw [Fork.app_zero_eq_ι, Fork.app_zero_eq_ι] at h
  rw [← h]
  exact (strict f).comp_mem _ _ (strict_of_isIso _) (strict_equalizerFork_ι a b)

/-- In the category of compactifications, the inclusion of the equalizer is strict. -/
theorem strict_equalizer_ι : strict f (equalizer.ι a b) := by
  simpa using strict_ι_of_isLimit a b (equalizerIsEqualizer a b)

/-- The equalizer of a morphism with itself is all of its source. -/
instance isIso_equalizerFork_self_ι (a : C ⟶ D) : IsIso (equalizerFork a a).ι :=
  isIso_limit_cone_parallelPair_of_self (equalizerForkIsLimit a a)

/-- Over a finitely presented compactification, the equalizer of two parallel morphisms is
finitely presented: the diagonal of the proper map of the target is locally of finite
presentation. -/
instance locallyOfFinitePresentation_equalizerFork_pt_p [LocallyOfFinitePresentation C.p] :
    LocallyOfFinitePresentation (equalizerFork a b).pt.p := by
  have := locallyOfFinitePresentation_equalizer_ι D.p (hom_h_comp_p_eq a b)
  rw [equalizerFork_pt_p]
  infer_instance

end Compactification

/-- Finitely presented compactifications are closed under equalizers. -/
instance : (fpCompactificationProperty f).IsClosedUnderLimitsOfShape WalkingParallelPair :=
  .mk' <| by
    rintro _ ⟨F, hF⟩
    have : LocallyOfFinitePresentation (F.obj WalkingParallelPair.zero).p :=
      (fpCompactificationProperty_iff f _).mp (hF _)
    refine (fpCompactificationProperty f).prop_of_iso ((limit.isoLimitCone
      ⟨_, Compactification.equalizerForkIsLimit _ _⟩).symm ≪≫
        HasLimit.isoOfNatIso (diagramIsoParallelPair F).symm) ?_
    exact (fpCompactificationProperty_iff f _).mpr inferInstance

namespace FPCompactification

/-- Any two parallel morphisms of finitely presented compactifications are equalized by a strict
morphism out of a finitely presented compactification, the inclusion of their equalizer. No
hypothesis on the base is needed. -/
theorem exists_strict_comp_eq_comp {C D : FPCompactification f} (a b : C ⟶ D) :
    ∃ (E : FPCompactification f) (g : E ⟶ C), Compactification.strict f g.hom ∧ g ≫ a = g ≫ b :=
  ⟨⟨_, (fpCompactificationProperty_iff f _).mpr inferInstance⟩,
    ObjectProperty.homMk (Compactification.equalizerFork a.hom b.hom).ι,
    Compactification.strict_equalizerFork_ι _ _,
    ObjectProperty.hom_ext _ (Compactification.equalizerFork a.hom b.hom).condition⟩

end FPCompactification

end TauCeti
