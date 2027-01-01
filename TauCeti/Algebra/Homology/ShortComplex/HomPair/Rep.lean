/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.Algebra.Homology.ShortComplex.HomPair.Action
public import TauCeti.CategoryTheory.Action.MapAction
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Rep.ActionHom
public import TauCeti.RepresentationTheory.Rep.TensorShortExact
import TauCeti.CategoryTheory.Action.Restriction

/-!
# The short exact sequence of representations for compatible triples

The two equivariant maps on compatible triples form a short complex of integral
representations, `Action.homPairShortComplex`. With a short exact target in a balanced
category and a projective middle source object, `Action.homPairShortComplex_shortExact`
proves short exactness. This gives the input for the long exact sequence
in group cohomology used in R. Kottwitz, *B(G) for all local and global fields*, §6.2.

The middle term is the biproduct of the representations on `S₂ ⟶ T₂` and `S₃ ⟶ T₃`
(`Action.homPairBicone`), and the two maps of the sequence are given by their components.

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

/-- The middle term of `homPairShortComplex` as the biproduct of the representations on the middle
and on the last component maps. -/
-- Reducible, so that its point is seen as that middle term.
noncomputable abbrev homPairBicone :
    Limits.BinaryBicone (((π₂.mapAction G).obj S).homRep ((π₂.mapAction G).obj T))
      (((π₃.mapAction G).obj S).homRep ((π₃.mapAction G).obj T)) :=
  { Rep.binaryBicone (((π₂.mapAction G).obj S).homRep ((π₂.mapAction G).obj T))
      (((π₃.mapAction G).obj S).homRep ((π₃.mapAction G).obj T)) with
    pt := (S.homPairShortComplex T).X₂ }

/-- `homPairBicone` is a biproduct. -/
noncomputable def homPairBiconeIsBilimit : (S.homPairBicone T).IsBilimit :=
  Rep.binaryBiconeIsBilimit _ _

/-- The first projection of `homPairBicone` takes the middle component. -/
@[simp]
lemma homPairBicone_fst_hom_apply (p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    (S.homPairBicone T).fst.hom p = p.1 :=
  (rfl)

/-- The second projection of `homPairBicone` takes the last component. -/
@[simp]
lemma homPairBicone_snd_hom_apply (p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    (S.homPairBicone T).snd.hom p = p.2 :=
  (rfl)

/-- The first inclusion of `homPairBicone` has last component zero. -/
@[simp]
lemma homPairBicone_inl_hom_apply (f : S.V.X₂ ⟶ T.V.X₂) :
    (S.homPairBicone T).inl.hom f = (f, 0) :=
  (rfl)

/-- The second inclusion of `homPairBicone` has middle component zero. -/
@[simp]
lemma homPairBicone_inr_hom_apply (f : S.V.X₃ ⟶ T.V.X₃) :
    (S.homPairBicone T).inr.hom f = (0, f) :=
  (rfl)

/-- The first component of the first map is the projection to the middle component. -/
@[reassoc]
lemma homPairShortComplex_f_comp_fst :
    (S.homPairShortComplex T).f ≫ (S.homPairBicone T).fst = π₂.mapHomRep S T := by
  ext (φ : S.V ⟶ T.V)
  exact (Rep.hom_comp_apply_eq (S.homPairShortComplex_f_hom_apply T φ)
    (S.homPairBicone_fst_hom_apply T (φ.τ₂, φ.τ₃))).trans (π₂.mapHomRep_hom_apply S T φ).symm

/-- The second component of the first map is the projection to the last component. -/
@[reassoc]
lemma homPairShortComplex_f_comp_snd :
    (S.homPairShortComplex T).f ≫ (S.homPairBicone T).snd = π₃.mapHomRep S T := by
  ext (φ : S.V ⟶ T.V)
  exact (Rep.hom_comp_apply_eq (S.homPairShortComplex_f_hom_apply T φ)
    (S.homPairBicone_snd_hom_apply T (φ.τ₂, φ.τ₃))).trans (π₃.mapHomRep_hom_apply S T φ).symm

/-- On the middle component, the second map is composition with `T₂ ⟶ T₃`. -/
@[reassoc]
lemma homPairBicone_inl_comp_g :
    (S.homPairBicone T).inl ≫ (S.homPairShortComplex T).g =
      Hom.homRepMap (𝟙 _) ((NatTrans.mapAction π₂Toπ₃ G).app T) := by
  ext (f : S.V.X₂ ⟶ T.V.X₂)
  refine (Rep.hom_comp_apply_eq (S.homPairBicone_inl_hom_apply T f)
    (S.homPairShortComplex_g_hom_apply T (f, 0))).trans (.trans ?_
      (Hom.homRepMap_hom_apply (𝟙 ((π₂.mapAction G).obj S))
        ((NatTrans.mapAction π₂Toπ₃ G).app T) f).symm)
  rw [NatTrans.mapAction_app_hom, π₂Toπ₃_app, Action.id_hom]
  -- The goal is an equality in the carrier of `homRep`, which is this group of morphisms of `C`.
  exact (by simp : f ≫ T.V.g - S.V.g ≫ 0 = 𝟙 _ ≫ f ≫ T.V.g)

/-- On the last component, the second map is the negative of composition with `S₂ ⟶ S₃`. -/
@[reassoc]
lemma homPairBicone_inr_comp_g :
    (S.homPairBicone T).inr ≫ (S.homPairShortComplex T).g =
      -Hom.homRepMap ((NatTrans.mapAction π₂Toπ₃ G).app S) (𝟙 _) := by
  ext (f : S.V.X₃ ⟶ T.V.X₃)
  refine (Rep.hom_comp_apply_eq (S.homPairBicone_inr_hom_apply T f)
    (S.homPairShortComplex_g_hom_apply T (0, f))).trans (.trans ?_
      (congrArg Neg.neg (Hom.homRepMap_hom_apply ((NatTrans.mapAction π₂Toπ₃ G).app S)
        (𝟙 ((π₃.mapAction G).obj T)) f)).symm)
  rw [NatTrans.mapAction_app_hom, π₂Toπ₃_app, Action.id_hom]
  -- The goal is an equality in the carrier of `homRep`, which is this group of morphisms of `C`.
  exact (by simp : 0 ≫ T.V.g - S.V.g ≫ f = -(S.V.g ≫ f ≫ 𝟙 _))

section Map

variable {G' : Type*} [Group G'] (S : Action (ShortComplex C) G) {T : Action (ShortComplex C) G}
  {S' T' : Action (ShortComplex C) G'} (q : G' →* G)
  (a : S' ⟶ (res _ q).obj S) (b : (res _ q).obj T ⟶ T')

/-- The second square is the naturality of the difference map on pairs. -/
private lemma homPairMap_diff (p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    (S'.homPairShortComplex T').g.hom
        (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃) =
      a.hom.τ₂ ≫ (S.homPairShortComplex T).g.hom p ≫ b.hom.τ₃ := by
  -- `((res _ q).obj S).V` reduces to `S.V`, and likewise for `T`. Thus the naturality of the
  -- difference for `a.hom` and `b.hom` applies to the complexes before restriction.
  refine (S'.homPairShortComplex_g_hom_apply T'
    (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃)).trans ?_
  refine Eq.trans ?_ (congrArg (fun u : S.V.X₂ ⟶ T.V.X₃ ↦ a.hom.τ₂ ≫ u ≫ b.hom.τ₃)
    (S.homPairShortComplex_g_hom_apply T p)).symm
  refine (S'.V.homPairDiff_apply T'.V
    (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃)).symm.trans ?_
  exact (ShortComplex.Hom.homPairDiff_naturality a.hom b.hom p).trans
    (congrArg (fun u : S.V.X₂ ⟶ T.V.X₃ ↦ a.hom.τ₂ ≫ u ≫ b.hom.τ₃)
      (S.V.homPairDiff_apply T.V p))

-- By `Rep.coe_res_obj_ρ'`, `Rep.res q M` acts at `g` by `M.ρ (q g)`. The three maps below use the
-- action formulas of the source at `q g`. In `pairMap` and `mixedMap` the components of a
-- restricted action are definitionally the restrictions of the components.
/-- Whisker triples after restriction. -/
private noncomputable def tripleMap (q : G' →* G)
    (a : S' ⟶ (res _ q).obj S) (b : (res _ q).obj T ⟶ T') :
    Rep.res q (S.homPairShortComplex T).X₁ ⟶ (S'.homPairShortComplex T').X₁ :=
  Rep.ofHom ((Linear.leftComp ℤ T'.V a.hom ∘ₗ Linear.rightComp ℤ S.V b.hom)
    |>.intertwiningMap_of_isIntertwiningMap _ _ fun g x ↦
      (congrArg (fun y : S.V ⟶ T.V ↦ a.hom ≫ y ≫ b.hom)
        (S.homPairShortComplex_X₁_ρ_apply T (q g) x)).trans
        ((a.comp_conj_comp b g x).trans
          (S'.homPairShortComplex_X₁_ρ_apply T' g (a.hom ≫ x ≫ b.hom)).symm))

/-- Whisker pairs in their respective degrees. -/
private noncomputable def pairMap (q : G' →* G)
    (a : S' ⟶ (res _ q).obj S) (b : (res _ q).obj T ⟶ T') :
    Rep.res q (S.homPairShortComplex T).X₂ ⟶ (S'.homPairShortComplex T').X₂ :=
  Rep.ofHom (((Linear.leftComp ℤ T'.V.X₂ a.hom.τ₂ ∘ₗ Linear.rightComp ℤ S.V.X₂ b.hom.τ₂).prodMap
      (Linear.leftComp ℤ T'.V.X₃ a.hom.τ₃ ∘ₗ Linear.rightComp ℤ S.V.X₃ b.hom.τ₃))
    |>.intertwiningMap_of_isIntertwiningMap _ _ fun g x ↦
      (congrArg (fun y : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃) ↦
          (a.hom.τ₂ ≫ y.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ y.2 ≫ b.hom.τ₃))
        (S.homPairShortComplex_X₂_ρ_apply T (q g) x)).trans
        ((Prod.ext (Hom.comp_conj_comp (S := (π₂.mapAction G).obj S) (T := (π₂.mapAction G).obj T)
              ((π₂.mapAction G').map a) ((π₂.mapAction G').map b) g x.1)
            (Hom.comp_conj_comp (S := (π₃.mapAction G).obj S) (T := (π₃.mapAction G).obj T)
              ((π₃.mapAction G').map a) ((π₃.mapAction G').map b) g x.2)).trans
          (S'.homPairShortComplex_X₂_ρ_apply T' g
            (a.hom.τ₂ ≫ x.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ x.2 ≫ b.hom.τ₃)).symm))

/-- Whisker the difference in degrees two and three. -/
private noncomputable def mixedMap (q : G' →* G)
    (a : S' ⟶ (res _ q).obj S) (b : (res _ q).obj T ⟶ T') :
    Rep.res q (S.homPairShortComplex T).X₃ ⟶ (S'.homPairShortComplex T').X₃ :=
  Rep.ofHom ((Linear.leftComp ℤ T'.V.X₃ a.hom.τ₂ ∘ₗ Linear.rightComp ℤ S.V.X₂ b.hom.τ₃)
    |>.intertwiningMap_of_isIntertwiningMap _ _ fun g x ↦
      (congrArg (fun y : S.V.X₂ ⟶ T.V.X₃ ↦ a.hom.τ₂ ≫ y ≫ b.hom.τ₃)
        (S.homPairShortComplex_X₃_ρ_apply T (q g) x)).trans
        ((Hom.comp_conj_comp (S := (π₂.mapAction G).obj S) (T := (π₃.mapAction G).obj T)
            ((π₂.mapAction G').map a) ((π₃.mapAction G').map b) g x).trans
          (S'.homPairShortComplex_X₃_ρ_apply T' g (a.hom.τ₂ ≫ x ≫ b.hom.τ₃)).symm))

-- `Rep.ofHom` stores the given linear map, and `Linear.leftComp` and `Linear.rightComp` evaluate
-- to composition by definition. The domain of `Rep.res q M` is the carrier of `M`.
private lemma tripleMap_apply (x : S.V ⟶ T.V) :
    (S.tripleMap q a b).hom x = a.hom ≫ x ≫ b.hom := (rfl)

private lemma pairMap_apply (x : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    (S.pairMap q a b).hom x =
      (a.hom.τ₂ ≫ x.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ x.2 ≫ b.hom.τ₃) := (rfl)

private lemma mixedMap_apply (x : S.V.X₂ ⟶ T.V.X₃) :
    (S.mixedMap q a b).hom x = a.hom.τ₂ ≫ x ≫ b.hom.τ₃ := (rfl)

-- The carrier of `Rep.res q M` is that of `M`. Hence the vectors in the next two proofs are
-- morphisms or pairs of morphisms of the complexes before restriction.
private lemma tripleMap_f :
    S.tripleMap q a b ≫ (S'.homPairShortComplex T').f =
      Rep.resMap q (S.homPairShortComplex T).f ≫ S.pairMap q a b := by
  refine Rep.hom_ext (DFunLike.ext _ _ fun φ ↦ ?_)
  refine (Rep.comp_apply _ _ φ).trans ?_
  refine (congrArg (S'.homPairShortComplex T').f.hom (S.tripleMap_apply q a b φ)).trans ?_
  refine (S'.homPairShortComplex_f_hom_apply T' (a.hom ≫ φ ≫ b.hom)).trans ?_
  refine Eq.trans ?_ (Rep.comp_apply (Rep.resMap q (S.homPairShortComplex T).f)
    (S.pairMap q a b) φ).symm
  refine Eq.trans ?_ (S.pairMap_apply q a b ((S.homPairShortComplex T).f.hom φ)).symm
  exact (congrArg (fun p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃) ↦
    (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃))
    (S.homPairShortComplex_f_hom_apply T φ)).symm

private lemma pairMap_g :
    S.pairMap q a b ≫ (S'.homPairShortComplex T').g =
      Rep.resMap q (S.homPairShortComplex T).g ≫ S.mixedMap q a b := by
  refine Rep.hom_ext (DFunLike.ext _ _ fun x ↦ ?_)
  refine (Rep.comp_apply _ _ x).trans ?_
  refine (congrArg (S'.homPairShortComplex T').g.hom (S.pairMap_apply q a b x)).trans ?_
  refine (S.homPairMap_diff q a b x).trans ?_
  exact (Rep.comp_apply (Rep.resMap q (S.homPairShortComplex T).g) (S.mixedMap q a b) x).trans
      (S.mixedMap_apply q a b ((S.homPairShortComplex T).g.hom x)) |>.symm

/-- Restrict the group along `q`, precompose by `a` and postcompose by `b` in the
sequence of compatible triples. Both maps must respect the restricted actions. -/
noncomputable def homPairShortComplexMap (q : G' →* G)
    (a : S' ⟶ (res _ q).obj S) (b : (res _ q).obj T ⟶ T') :
    (S.homPairShortComplex T).map (Rep.resFunctor q) ⟶ S'.homPairShortComplex T' where
  τ₁ := S.tripleMap q a b
  τ₂ := S.pairMap q a b
  τ₃ := S.mixedMap q a b
  comm₁₂ := S.tripleMap_f q a b
  comm₂₃ := S.pairMap_g q a b

-- Evaluate before ShortComplex.map_X₁, map_X₂ and map_X₃ simplify the restricted carriers.
/-- On triples the induced map composes the two morphisms of complexes with the triple. -/
@[simp↓]
lemma homPairShortComplexMap_τ₁_hom_apply (φ : S.V ⟶ T.V) :
    (S.homPairShortComplexMap q a b).τ₁.hom φ = a.hom ≫ φ ≫ b.hom :=
  -- The τ₁ projection reduces to tripleMap in the structure literal.
  S.tripleMap_apply q a b φ

/-- On pairs the induced map acts in each degree separately. -/
@[simp↓]
lemma homPairShortComplexMap_τ₂_hom_apply (p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    (S.homPairShortComplexMap q a b).τ₂.hom p =
      (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃) :=
  -- The τ₂ projection reduces to pairMap in the structure literal.
  S.pairMap_apply q a b p

/-- On the difference of composites the induced map uses degrees two and three. -/
@[simp↓]
lemma homPairShortComplexMap_τ₃_hom_apply (u : S.V.X₂ ⟶ T.V.X₃) :
    (S.homPairShortComplexMap q a b).τ₃.hom u = a.hom.τ₂ ≫ u ≫ b.hom.τ₃ :=
  -- The τ₃ projection reduces to mixedMap in the structure literal.
  S.mixedMap_apply q a b u

-- Restriction by the identity is definitionally the identity on the actions
-- and all three representations. See MonoidHom.actionRes_id and Rep.res_id.
/-- Identity maps induce the identity of the sequence of compatible triples. -/
@[simp]
lemma homPairShortComplexMap_id (S T : Action (ShortComplex C) G) :
    S.homPairShortComplexMap (T := T) (MonoidHom.id G) (𝟙 S) (𝟙 T) =
      𝟙 (S.homPairShortComplex T) := by
  apply ShortComplex.hom_ext
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : S.V ⟶ T.V ↦ ?_)
    refine (S.homPairShortComplexMap_τ₁_hom_apply (T := T)
      (MonoidHom.id G) (𝟙 S) (𝟙 T) x).trans ?_
    refine Eq.trans ?_ (Rep.id_apply (S.homPairShortComplex T).X₁ x).symm
    exact (Category.id_comp (x ≫ 𝟙 _)).trans (Category.comp_id x)
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃) ↦ ?_)
    refine (S.homPairShortComplexMap_τ₂_hom_apply (T := T)
      (MonoidHom.id G) (𝟙 S) (𝟙 T) x).trans ?_
    refine Eq.trans ?_ (Rep.id_apply (S.homPairShortComplex T).X₂ x).symm
    exact Prod.ext ((Category.id_comp (x.1 ≫ 𝟙 _)).trans (Category.comp_id x.1))
      ((Category.id_comp (x.2 ≫ 𝟙 _)).trans (Category.comp_id x.2))
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : S.V.X₂ ⟶ T.V.X₃ ↦ ?_)
    refine (S.homPairShortComplexMap_τ₃_hom_apply (T := T)
      (MonoidHom.id G) (𝟙 S) (𝟙 T) x).trans ?_
    refine Eq.trans ?_ (Rep.id_apply (S.homPairShortComplex T).X₃ x).symm
    exact (Category.id_comp (x ≫ 𝟙 _)).trans (Category.comp_id x)

/-- Two successive changes of group and complexes induce the composite map after restriction. -/
@[reassoc (attr := simp)]
lemma homPairShortComplexMap_comp {G'' : Type*} [Group G'']
    {S'' T'' : Action (ShortComplex C) G''} (r : G'' →* G')
    (c : S'' ⟶ (res _ r).obj S') (d : (res _ r).obj T' ⟶ T'') :
    (Rep.resFunctor r).mapShortComplex.map (S.homPairShortComplexMap q a b) ≫
      S'.homPairShortComplexMap r c d =
        S.homPairShortComplexMap (T := T) (q.comp r)
          (c ≫ (res _ r).map a) ((res _ r).map b ≫ d) := by
  -- Restricted carriers are definitionally unchanged. Thus the composite hom fields
  -- reduce to c.hom ≫ a.hom and b.hom ≫ d.hom, componentwise for τ₂ and τ₃.
  -- Rewriting those fields directly fails at the dependent restricted endpoints.
  -- Associativity is stated for free endpoints first, for triples and for components.
  have assoc₁ {U V W X Y Z : ShortComplex C} (i : U ⟶ V) (j : V ⟶ W) (x : W ⟶ X) (k : X ⟶ Y)
      (l : Y ⟶ Z) : i ≫ (j ≫ x ≫ k) ≫ l = (i ≫ j) ≫ x ≫ (k ≫ l) := by
    simp only [Category.assoc]
  have assoc {U V W X Y Z : C} (i : U ⟶ V) (j : V ⟶ W) (x : W ⟶ X) (k : X ⟶ Y) (l : Y ⟶ Z) :
      i ≫ (j ≫ x ≫ k) ≫ l = (i ≫ j) ≫ x ≫ (k ≫ l) := by simp only [Category.assoc]
  apply ShortComplex.hom_ext
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : S.V ⟶ T.V ↦ ?_)
    refine (Rep.comp_apply (Rep.resMap r (S.homPairShortComplexMap q a b).τ₁)
      (S'.homPairShortComplexMap r c d).τ₁ x).trans ?_
    refine (congrArg (S'.homPairShortComplexMap r c d).τ₁.hom
      (S.homPairShortComplexMap_τ₁_hom_apply q a b x)).trans ?_
    refine (S'.homPairShortComplexMap_τ₁_hom_apply r c d (a.hom ≫ x ≫ b.hom)).trans ?_
    refine Eq.trans ?_ (S.homPairShortComplexMap_τ₁_hom_apply (T := T) (q.comp r)
      (c ≫ (res _ r).map a) ((res _ r).map b ≫ d) x).symm
    exact assoc₁ c.hom a.hom x b.hom d.hom
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃) ↦ ?_)
    refine (Rep.comp_apply (Rep.resMap r (S.homPairShortComplexMap q a b).τ₂)
      (S'.homPairShortComplexMap r c d).τ₂ x).trans ?_
    refine (congrArg (S'.homPairShortComplexMap r c d).τ₂.hom
      (S.homPairShortComplexMap_τ₂_hom_apply q a b x)).trans ?_
    refine (S'.homPairShortComplexMap_τ₂_hom_apply r c d
      (a.hom.τ₂ ≫ x.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ x.2 ≫ b.hom.τ₃)).trans ?_
    refine Eq.trans ?_ (S.homPairShortComplexMap_τ₂_hom_apply (T := T) (q.comp r)
      (c ≫ (res _ r).map a) ((res _ r).map b ≫ d) x).symm
    exact Prod.ext (assoc c.hom.τ₂ a.hom.τ₂ x.1 b.hom.τ₂ d.hom.τ₂)
      (assoc c.hom.τ₃ a.hom.τ₃ x.2 b.hom.τ₃ d.hom.τ₃)
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : S.V.X₂ ⟶ T.V.X₃ ↦ ?_)
    refine (Rep.comp_apply (Rep.resMap r (S.homPairShortComplexMap q a b).τ₃)
      (S'.homPairShortComplexMap r c d).τ₃ x).trans ?_
    refine (congrArg (S'.homPairShortComplexMap r c d).τ₃.hom
      (S.homPairShortComplexMap_τ₃_hom_apply q a b x)).trans ?_
    refine (S'.homPairShortComplexMap_τ₃_hom_apply r c d (a.hom.τ₂ ≫ x ≫ b.hom.τ₃)).trans ?_
    refine Eq.trans ?_ (S.homPairShortComplexMap_τ₃_hom_apply (T := T) (q.comp r)
      (c ≫ (res _ r).map a) ((res _ r).map b ≫ d) x).symm
    exact assoc c.hom.τ₂ a.hom.τ₂ x b.hom.τ₃ d.hom.τ₃

end Map

end Action
