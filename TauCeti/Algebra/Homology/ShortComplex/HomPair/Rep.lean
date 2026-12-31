/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.Algebra.Homology.ShortComplex.HomPair.Action
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# The short exact sequence of representations for compatible triples

The two equivariant maps on compatible triples form a short complex of integral
representations, `Action.homPairShortComplex`. With a short exact target in a balanced
category and a projective middle source object, `Action.homPairShortComplex_shortExact`
proves short exactness. This gives the input for the long exact sequence
in group cohomology used in R. Kottwitz, *B(G) for all local and global fields*, §6.2.

For a group homomorphism and equivariant maps on the source and target complexes,
`Action.homPairShortComplexMap` acts by precomposition and postcomposition after restriction.
This gives the coefficient maps for the comparison in §8.4, equation (8.17).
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

section Map

variable {G' : Type*} [Group G'] {S T : Action (ShortComplex C) G}
  {S' T' : Action (ShortComplex C) G'} (q : G' →* G)
  (a : S' ⟶ (res _ q).obj S) (b : (res _ q).obj T ⟶ T')

/-- Whiskering carries the two commuting squares to the conjugation identity. -/
private lemma homPairMap_comm {D : Type*} [Category* D] {X X' Y Y' : D}
    {u : X' ⟶ X} {v : Y ⟶ Y'} {s : X ⟶ X} {s' : X' ⟶ X'} {t : Y ⟶ Y} {t' : Y' ⟶ Y'}
    (hu : s' ≫ u = u ≫ s) (hv : t ≫ v = v ≫ t') (f : X ⟶ Y) :
    u ≫ (s ≫ f ≫ t) ≫ v = s' ≫ (u ≫ f ≫ v) ≫ t' := by
  simp only [Category.assoc, hv]
  rw [← Category.assoc s' u, hu, Category.assoc]

/-- Equivariance at the inverse element after restriction along `q`. -/
private lemma homPairMap_comm_inv (g : G') :
    (S'.ρ g⁻¹).asHom ≫ a.hom = a.hom ≫ (S.ρ (q g)⁻¹).asHom := by
  rw [← map_inv]
  exact a.comm g⁻¹

/-- Restrict the group along `q`, precompose by `a` and postcompose by `b` in the
sequence of compatible triples. Both maps must respect the restricted actions. -/
noncomputable def homPairShortComplexMap (q : G' →* G)
    (a : S' ⟶ (res _ q).obj S) (b : (res _ q).obj T ⟶ T') :
    (S.homPairShortComplex T).map (Rep.resFunctor q) ⟶ S'.homPairShortComplex T' where
  τ₁ := Rep.ofHom ⟨((Preadditive.leftComp _ a.hom).comp
    (Preadditive.rightComp _ b.hom)).toIntLinearMap, fun g ↦ by
      refine LinearMap.ext fun φ ↦ ?_
      refine (congrArg (fun φ : S.V ⟶ T.V ↦ a.hom ≫ φ ≫ b.hom)
        (S.homPairShortComplex_X₁_ρ_apply T (q g) φ)).trans ?_
      refine Eq.trans ?_ (S'.homPairShortComplex_X₁_ρ_apply T' g
        (a.hom ≫ φ ≫ b.hom)).symm
      exact homPairMap_comm (homPairMap_comm_inv q a g) (b.comm g) φ⟩
  τ₂ := Rep.ofHom ⟨(AddMonoidHom.prodMap
    ((Preadditive.leftComp _ a.hom.τ₂).comp (Preadditive.rightComp _ b.hom.τ₂))
    ((Preadditive.leftComp _ a.hom.τ₃).comp (Preadditive.rightComp _ b.hom.τ₃))).toIntLinearMap,
    fun g ↦ by
      refine LinearMap.ext fun p ↦ ?_
      refine (congrArg (fun p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃) ↦
        (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃))
        (S.homPairShortComplex_X₂_ρ_apply T (q g) p)).trans ?_
      refine Eq.trans ?_ (S'.homPairShortComplex_X₂_ρ_apply T' g
        (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃)).symm
      exact Prod.ext
        (homPairMap_comm (congrArg (·.τ₂) (homPairMap_comm_inv q a g))
          (congrArg (·.τ₂) (b.comm g)) p.1)
        (homPairMap_comm (congrArg (·.τ₃) (homPairMap_comm_inv q a g))
          (congrArg (·.τ₃) (b.comm g)) p.2)⟩
  τ₃ := Rep.ofHom ⟨((Preadditive.leftComp _ a.hom.τ₂).comp
    (Preadditive.rightComp _ b.hom.τ₃)).toIntLinearMap, fun g ↦ by
      refine LinearMap.ext fun u ↦ ?_
      refine (congrArg (fun u : S.V.X₂ ⟶ T.V.X₃ ↦ a.hom.τ₂ ≫ u ≫ b.hom.τ₃)
        (S.homPairShortComplex_X₃_ρ_apply T (q g) u)).trans ?_
      refine Eq.trans ?_ (S'.homPairShortComplex_X₃_ρ_apply T' g
        (a.hom.τ₂ ≫ u ≫ b.hom.τ₃)).symm
      exact homPairMap_comm (congrArg (·.τ₂) (homPairMap_comm_inv q a g))
        (congrArg (·.τ₃) (b.comm g)) u⟩
  comm₁₂ := by
    refine Rep.hom_ext (DFunLike.ext _ _ fun φ ↦ ?_)
    refine (S'.homPairShortComplex_f_hom_apply T' (a.hom ≫ φ ≫ b.hom)).trans ?_
    exact (congrArg (fun p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃) ↦
      (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃))
      (S.homPairShortComplex_f_hom_apply T φ)).symm
  comm₂₃ := by
    refine Rep.hom_ext (DFunLike.ext _ _ fun p ↦ ?_)
    refine (S'.homPairShortComplex_g_hom_apply T'
      (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃)).trans ?_
    refine Eq.trans ?_ (congrArg (fun u : S.V.X₂ ⟶ T.V.X₃ ↦ a.hom.τ₂ ≫ u ≫ b.hom.τ₃)
      (S.homPairShortComplex_g_hom_apply T p)).symm
    refine (S'.V.homPairDiff_apply T'.V
      (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃)).symm.trans ?_
    exact (ShortComplex.Hom.homPairDiff_naturality a.hom b.hom p).trans
      (congrArg (fun u : S.V.X₂ ⟶ T.V.X₃ ↦ a.hom.τ₂ ≫ u ≫ b.hom.τ₃)
        (S.V.homPairDiff_apply T.V p))

-- Evaluate before ShortComplex.map_X₁, map_X₂ and map_X₃ simplify the restricted carriers.
/-- On triples the induced map composes the two morphisms of complexes with the triple. -/
@[simp↓]
lemma homPairShortComplexMap_τ₁_hom_apply (φ : S.V ⟶ T.V) :
    (homPairShortComplexMap q a b).τ₁.hom φ = a.hom ≫ φ ≫ b.hom := (rfl)

/-- On pairs the induced map acts in each degree separately. -/
@[simp↓]
lemma homPairShortComplexMap_τ₂_hom_apply (p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    (homPairShortComplexMap q a b).τ₂.hom p =
      (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃) := (rfl)

/-- On the difference of composites the induced map uses degrees two and three. -/
@[simp↓]
lemma homPairShortComplexMap_τ₃_hom_apply (u : S.V.X₂ ⟶ T.V.X₃) :
    (homPairShortComplexMap q a b).τ₃.hom u = a.hom.τ₂ ≫ u ≫ b.hom.τ₃ := (rfl)

/-- Identity maps induce the identity of the sequence of compatible triples. -/
@[simp]
lemma homPairShortComplexMap_id (S T : Action (ShortComplex C) G) :
    homPairShortComplexMap (S := S) (T := T) (MonoidHom.id G) (𝟙 S) (𝟙 T) =
      𝟙 (S.homPairShortComplex T) := by
  apply ShortComplex.hom_ext
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : S.V ⟶ T.V ↦ ?_)
    refine (homPairShortComplexMap_τ₁_hom_apply (S := S) (T := T)
      (MonoidHom.id G) (𝟙 S) (𝟙 T) x).trans ?_
    refine Eq.trans ?_ (Rep.id_apply (S.homPairShortComplex T).X₁ x).symm
    exact (Category.id_comp (x ≫ 𝟙 _)).trans (Category.comp_id x)
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃) ↦ ?_)
    refine (homPairShortComplexMap_τ₂_hom_apply (S := S) (T := T)
      (MonoidHom.id G) (𝟙 S) (𝟙 T) x).trans ?_
    refine Eq.trans ?_ (Rep.id_apply (S.homPairShortComplex T).X₂ x).symm
    exact Prod.ext ((Category.id_comp (x.1 ≫ 𝟙 _)).trans (Category.comp_id x.1))
      ((Category.id_comp (x.2 ≫ 𝟙 _)).trans (Category.comp_id x.2))
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : S.V.X₂ ⟶ T.V.X₃ ↦ ?_)
    refine (homPairShortComplexMap_τ₃_hom_apply (S := S) (T := T)
      (MonoidHom.id G) (𝟙 S) (𝟙 T) x).trans ?_
    refine Eq.trans ?_ (Rep.id_apply (S.homPairShortComplex T).X₃ x).symm
    exact (Category.id_comp (x ≫ 𝟙 _)).trans (Category.comp_id x)

/-- Reassociate the five factors in the composite on each underlying hom group. -/
private lemma homPairMap_assoc {D : Type*} [Category* D] {U V W X Y Z : D}
    (c : U ⟶ V) (a : V ⟶ W) (x : W ⟶ X) (b : X ⟶ Y) (d : Y ⟶ Z) :
    c ≫ (a ≫ x ≫ b) ≫ d = (c ≫ a) ≫ x ≫ (b ≫ d) := by
  simp only [Category.assoc]

/-- Two successive changes of group and complexes induce the composite map after restriction. -/
@[reassoc (attr := simp)]
lemma homPairShortComplexMap_comp {G'' : Type*} [Group G'']
    {S'' T'' : Action (ShortComplex C) G''} (r : G'' →* G')
    (c : S'' ⟶ (res _ r).obj S') (d : (res _ r).obj T' ⟶ T'') :
    (Rep.resFunctor r).mapShortComplex.map (homPairShortComplexMap q a b) ≫
      homPairShortComplexMap r c d =
        homPairShortComplexMap (S := S) (T := T) (q.comp r)
          (c ≫ (res _ r).map a) ((res _ r).map b ≫ d) := by
  apply ShortComplex.hom_ext
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : S.V ⟶ T.V ↦ ?_)
    refine (congrArg (homPairShortComplexMap r c d).τ₁.hom
      (homPairShortComplexMap_τ₁_hom_apply q a b x)).trans ?_
    refine (homPairShortComplexMap_τ₁_hom_apply r c d
      (a.hom ≫ x ≫ b.hom)).trans ?_
    refine Eq.trans ?_ (homPairShortComplexMap_τ₁_hom_apply (S := S) (T := T)
      (q.comp r) (c ≫ (res _ r).map a) ((res _ r).map b ≫ d) x).symm
    exact homPairMap_assoc c.hom a.hom x b.hom d.hom
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃) ↦ ?_)
    refine (congrArg (homPairShortComplexMap r c d).τ₂.hom
      (homPairShortComplexMap_τ₂_hom_apply q a b x)).trans ?_
    refine (homPairShortComplexMap_τ₂_hom_apply r c d
      (a.hom.τ₂ ≫ x.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ x.2 ≫ b.hom.τ₃)).trans ?_
    refine Eq.trans ?_ (homPairShortComplexMap_τ₂_hom_apply (S := S) (T := T)
      (q.comp r) (c ≫ (res _ r).map a) ((res _ r).map b ≫ d) x).symm
    exact Prod.ext (homPairMap_assoc c.hom.τ₂ a.hom.τ₂ x.1 b.hom.τ₂ d.hom.τ₂)
      (homPairMap_assoc c.hom.τ₃ a.hom.τ₃ x.2 b.hom.τ₃ d.hom.τ₃)
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : S.V.X₂ ⟶ T.V.X₃ ↦ ?_)
    refine (congrArg (homPairShortComplexMap r c d).τ₃.hom
      (homPairShortComplexMap_τ₃_hom_apply q a b x)).trans ?_
    refine (homPairShortComplexMap_τ₃_hom_apply r c d
      (a.hom.τ₂ ≫ x ≫ b.hom.τ₃)).trans ?_
    refine Eq.trans ?_ (homPairShortComplexMap_τ₃_hom_apply (S := S) (T := T)
      (q.comp r) (c ≫ (res _ r).map a) ((res _ r).map b ≫ d) x).symm
    exact homPairMap_assoc c.hom.τ₂ a.hom.τ₂ x b.hom.τ₃ d.hom.τ₃

end Map

end Action
