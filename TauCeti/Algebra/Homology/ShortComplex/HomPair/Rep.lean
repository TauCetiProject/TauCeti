/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.Algebra.Homology.ShortComplex.HomPair.Action

/-!
# The short exact sequence of representations for compatible triples

The two equivariant maps on compatible triples form a short complex of integral
representations, `Action.homPairShortComplex`. With a short exact target in a balanced
category and a projective middle source object, `Action.homPairShortComplex_shortExact`
proves short exactness. This gives the input for the long exact sequence
in group cohomology used in R. Kottwitz, *B(G) for all local and global fields*, §6.2.
-/

public section

open CategoryTheory CategoryTheory.ShortComplex

universe v u

namespace Action

variable {C : Type u} [Category.{v} C] [Preadditive C] {G : Type*} [Group G]
  (S T : Action (ShortComplex C) G)

/-- The sequence from compatible triples to pairs of components and then to the
difference of the two composites in the last square, with conjugation actions. -/
-- The evaluation lemmas below apply the arrows to concrete morphisms and pairs.
-- Their types require the carriers to reduce to the corresponding hom groups.
@[expose]
noncomputable def homPairShortComplex : ShortComplex (Rep.{v} ℤ G) :=
  letI := S.homDistribMulAction T
  letI := S.homPairDistribMulAction T
  letI : DistribMulAction G (S.V.X₂ ⟶ T.V.X₃) :=
    ((π₂.mapAction G).obj S).homDistribMulAction ((π₃.mapAction G).obj T)
  { X₁ := Rep.ofDistribMulAction ℤ G (S.V ⟶ T.V)
    X₂ := Rep.ofDistribMulAction ℤ G ((S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃))
    X₃ := Rep.ofDistribMulAction ℤ G (S.V.X₂ ⟶ T.V.X₃)
    f := Rep.ofHom ⟨(S.V.homPair T.V).toIntLinearMap,
      fun g ↦ by
        rw [← S.homPairEquivariant_toAddMonoidHom T]
        exact LinearMap.ext fun φ ↦ map_smul (S.homPairEquivariant T) g φ⟩
    g := Rep.ofHom ⟨(S.V.homPairDiff T.V).toIntLinearMap,
      fun g ↦ by
        rw [← S.homPairDiffEquivariant_toAddMonoidHom T]
        exact LinearMap.ext fun p ↦ map_smul (S.homPairDiffEquivariant T) g p⟩
    zero := by
      have h (φ : S.V ⟶ T.V) : S.V.homPairDiff T.V (S.V.homPair T.V φ) = 0 := by
        rw [homPair_apply, homPairDiff_apply, sub_eq_zero]
        exact φ.comm₂₃
      ext φ
      exact h φ }

/-- The first arrow records the last two components of a morphism. -/
@[simp]
lemma homPairShortComplex_f_hom_apply (φ : S.V ⟶ T.V) :
    (S.homPairShortComplex T).f.hom φ = (φ.τ₂, φ.τ₃) :=
  S.V.homPair_apply T.V φ

/-- The second arrow measures failure of the last square to commute. -/
@[simp]
lemma homPairShortComplex_g_hom_apply (p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    (S.homPairShortComplex T).g.hom p = p.1 ≫ T.V.g - S.V.g ≫ p.2 :=
  S.V.homPairDiff_apply T.V p

/-- The sequence of representations is short exact when the target is short exact
and the middle object of the source is projective. The source need not be exact. -/
theorem homPairShortComplex_shortExact [Balanced C] [Mono T.V.f] [Epi T.V.g]
    [Projective S.V.X₂] (hT : T.V.Exact) : (S.homPairShortComplex T).ShortExact where
  exact := (forget₂ (Rep.{v} ℤ G) (ModuleCat ℤ)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun p hp ↦
      (S.V.exact_homPair_homPairDiff T.V hT p).mp hp
  mono_f := (Rep.mono_iff_injective _).2 (S.V.homPair_injective T.V)
  epi_g := (Rep.epi_iff_surjective _).2 (S.V.homPairDiff_surjective T.V)

end Action
