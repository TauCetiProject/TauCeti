/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.HomPair.Action
public import TauCeti.CategoryTheory.Action.MapAction
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Rep.ActionHom
public import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# The short exact sequence of representations for compatible triples

The two equivariant maps on compatible triples form a short complex of integral
representations, `Action.homPairShortComplex`. With a short exact target in a balanced
category and a projective middle source object, `Action.homPairShortComplex_shortExact`
proves short exactness. This gives the input for the long exact sequence
in group cohomology used in R. Kottwitz, *B(G) for all local and global fields*, §6.2.

The middle term is the biproduct of the representations on `S₂ ⟶ T₂` and `S₃ ⟶ T₃`
(`Action.homPairBicone`), and the two maps of the sequence are given by their components.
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

end Action
