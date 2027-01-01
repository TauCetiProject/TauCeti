/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.HomPair.Action
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Rep.Tensor.ShortExact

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
    f := Rep.ofHom (S.homPairEquivariant T).toIntertwiningMap
    g := Rep.ofHom (S.homPairDiffEquivariant T).toIntertwiningMap
    zero := by
      have h (φ : S.V ⟶ T.V) :
          (S.homPairDiffEquivariant T).toIntertwiningMap
            ((S.homPairEquivariant T).toIntertwiningMap φ) = 0 := by
        rw [DistribMulActionHom.coe_toIntertwiningMap, DistribMulActionHom.coe_toIntertwiningMap,
          homPairDiffEquivariant_apply, homPairEquivariant_apply, sub_eq_zero]
        exact φ.comm₂₃
      ext φ
      exact h φ }

/-- The group acts on compatible triples by conjugation. -/
@[simp]
lemma homPairShortComplex_X₁_ρ_apply (g : G) (φ : S.V ⟶ T.V) :
    (S.homPairShortComplex T).X₁.ρ g φ = (S.ρ g⁻¹).asHom ≫ φ ≫ (T.ρ g).asHom :=
  S.homDistribMulAction_smul T g φ

/-- The middle representation conjugates each component in its own degree. -/
@[simp]
lemma homPairShortComplex_X₂_ρ_apply (g : G)
    (p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    (S.homPairShortComplex T).X₂.ρ g p =
      ((S.ρ g⁻¹).asHom.τ₂ ≫ p.1 ≫ (T.ρ g).asHom.τ₂,
       (S.ρ g⁻¹).asHom.τ₃ ≫ p.2 ≫ (T.ρ g).asHom.τ₃) :=
  S.homPairDistribMulAction_smul T g p

/-- The last action uses the middle source and the last target component. -/
@[simp]
lemma homPairShortComplex_X₃_ρ_apply (g : G) (u : S.V.X₂ ⟶ T.V.X₃) :
    (S.homPairShortComplex T).X₃.ρ g u = (S.ρ g⁻¹).asHom.τ₂ ≫ u ≫ (T.ρ g).asHom.τ₃ :=
  homDistribMulAction_smul ((π₂.mapAction G).obj S) ((π₃.mapAction G).obj T) g u

/-- The first arrow records the last two components of a morphism. -/
@[simp]
lemma homPairShortComplex_f_hom_apply (φ : S.V ⟶ T.V) :
    (S.homPairShortComplex T).f.hom φ = (φ.τ₂, φ.τ₃) :=
  letI := S.homDistribMulAction T
  letI := S.homPairDistribMulAction T
  (congrFun (DistribMulActionHom.coe_toIntertwiningMap (S.homPairEquivariant T)) φ).trans
    (S.homPairEquivariant_apply T φ)

/-- The second arrow measures failure of the last square to commute. -/
@[simp]
lemma homPairShortComplex_g_hom_apply (p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    (S.homPairShortComplex T).g.hom p = p.1 ≫ T.V.g - S.V.g ≫ p.2 :=
  letI := S.homPairDistribMulAction T
  letI : DistribMulAction G (S.V.X₂ ⟶ T.V.X₃) :=
    ((π₂.mapAction G).obj S).homDistribMulAction ((π₃.mapAction G).obj T)
  (congrFun (DistribMulActionHom.coe_toIntertwiningMap (S.homPairDiffEquivariant T)) p).trans
    (S.homPairDiffEquivariant_apply T p)

/-- The sequence of representations is short exact when the target is short exact
and the middle object of the source is projective. The source need not be exact. -/
theorem homPairShortComplex_shortExact [Balanced C] [Mono T.V.f] [Epi T.V.g]
    [Projective S.V.X₂] (hT : T.V.Exact) : (S.homPairShortComplex T).ShortExact := by
  have hf : ⇑(S.homPairShortComplex T).f.hom = ⇑(S.V.homPair T.V) := by
    funext φ
    exact (S.homPairShortComplex_f_hom_apply T φ).trans (S.V.homPair_apply T.V φ).symm
  have hg : ⇑(S.homPairShortComplex T).g.hom = ⇑(S.V.homPairDiff T.V) := by
    funext p
    exact (S.homPairShortComplex_g_hom_apply T p).trans (S.V.homPairDiff_apply T.V p).symm
  refine
    { exact := (Rep.exact_iff_function_exact _).2 ?_
      mono_f := (Rep.mono_iff_injective _).2 ?_
      epi_g := (Rep.epi_iff_surjective _).2 ?_ }
  · rw [hf, hg]
    exact S.V.exact_homPair_homPairDiff T.V hT
  · rw [hf]
    exact S.V.homPair_injective T.V
  · rw [hg]
    exact S.V.homPairDiff_surjective T.V

end Action
