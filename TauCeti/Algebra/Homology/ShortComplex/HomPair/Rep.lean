/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.HomPair.Action
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Rep.TensorShortExact
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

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

variable {G' : Type*} [Group G'] (S : Action (ShortComplex C) G) {T : Action (ShortComplex C) G}
  {S' T' : Action (ShortComplex C) G'} (q : G' →* G)
  (a : S' ⟶ (res _ q).obj S) (b : (res _ q).obj T ⟶ T')

/-- The second square is the naturality of the difference map on pairs. -/
private lemma homPairMap_diff (p : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    (S'.homPairShortComplex T').g.hom
        (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃) =
      a.hom.τ₂ ≫ (S.homPairShortComplex T).g.hom p ≫ b.hom.τ₃ := by
  refine (S'.homPairShortComplex_g_hom_apply T'
    (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃)).trans ?_
  refine Eq.trans ?_ (congrArg (fun u : S.V.X₂ ⟶ T.V.X₃ ↦ a.hom.τ₂ ≫ u ≫ b.hom.τ₃)
    (S.homPairShortComplex_g_hom_apply T p)).symm
  refine (S'.V.homPairDiff_apply T'.V
    (a.hom.τ₂ ≫ p.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ p.2 ≫ b.hom.τ₃)).symm.trans ?_
  exact (ShortComplex.Hom.homPairDiff_naturality a.hom b.hom p).trans
    (congrArg (fun u : S.V.X₂ ⟶ T.V.X₃ ↦ a.hom.τ₂ ≫ u ≫ b.hom.τ₃)
      (S.V.homPairDiff_apply T.V p))

open CategoryTheory.Preadditive

section Restricted

variable {K H : Type*} [Monoid K] [Monoid H] (M : Rep ℤ K) (N : Rep ℤ H)
  (r : H →* K) (L : M.V →ₗ[ℤ] N.V)
  {src : K → M.V → M.V} {tgt : H → N.V → N.V}
  (hs : ∀ g x, M.ρ g x = src g x) (ht : ∀ g x, N.ρ g x = tgt g x)
  (he : ∀ g x, L (src (r g) x) = tgt g (L x))

/-- Transport the conjugation formulas to the restricted representation. -/
private noncomputable def restrictedWhisker (hs : ∀ g x, M.ρ g x = src g x)
    (ht : ∀ g x, N.ρ g x = tgt g x) (he : ∀ g x, L (src (r g) x) = tgt g (L x)) :
    Rep.res r M ⟶ N :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ L fun g x ↦ by
    refine (congrArg L (LinearMap.congr_fun (Rep.coe_res_obj_ρ' r M g) x)).trans ?_
    exact (congrArg L (hs (r g) x)).trans ((he g x).trans (ht g (L x)).symm)

/-- The pointwise constructor keeps the supplied linear map as its first field. -/
private lemma restrictedWhisker_apply (x : M.V) :
    (restrictedWhisker M N r L hs ht he).hom x = L x := by
  -- Rep.hom_ofHom removes the outer wrapper. The constructor stores L definitionally.
  unfold restrictedWhisker
  rw [Rep.hom_ofHom]
  rfl

end Restricted

/-- Whisker triples after restriction. -/
private noncomputable def tripleMap (q : G' →* G)
    (a : S' ⟶ (res _ q).obj S) (b : (res _ q).obj T ⟶ T') :
    Rep.res q (S.homPairShortComplex T).X₁ ⟶ (S'.homPairShortComplex T').X₁ :=
  restrictedWhisker _ _ q (homWhisker a.hom b.hom)
    (S.homPairShortComplex_X₁_ρ_apply T) (S'.homPairShortComplex_X₁_ρ_apply T')
    (S.homWhisker_smul T S' T' q a b)

/-- Whisker pairs in their respective degrees. -/
private noncomputable def pairMap (q : G' →* G)
    (a : S' ⟶ (res _ q).obj S) (b : (res _ q).obj T ⟶ T') :
    Rep.res q (S.homPairShortComplex T).X₂ ⟶ (S'.homPairShortComplex T').X₂ :=
  restrictedWhisker _ _ q
    ((homWhisker a.hom.τ₂ b.hom.τ₂).prodMap (homWhisker a.hom.τ₃ b.hom.τ₃))
    (S.homPairShortComplex_X₂_ρ_apply T) (S'.homPairShortComplex_X₂_ρ_apply T') fun g x ↦
      -- Restriction and projection both act at q g, so the projected maps need no cast.
      Prod.ext
        (homWhisker_smul ((π₂.mapAction G).obj S) ((π₂.mapAction G).obj T)
          ((π₂.mapAction G').obj S') ((π₂.mapAction G').obj T') q
          ((π₂.mapAction G').map a) ((π₂.mapAction G').map b) g x.1)
        (homWhisker_smul ((π₃.mapAction G).obj S) ((π₃.mapAction G).obj T)
          ((π₃.mapAction G').obj S') ((π₃.mapAction G').obj T') q
          ((π₃.mapAction G').map a) ((π₃.mapAction G').map b) g x.2)

/-- Whisker the difference in degrees two and three. -/
private noncomputable def mixedMap (q : G' →* G)
    (a : S' ⟶ (res _ q).obj S) (b : (res _ q).obj T ⟶ T') :
    Rep.res q (S.homPairShortComplex T).X₃ ⟶ (S'.homPairShortComplex T').X₃ :=
  restrictedWhisker _ _ q (homWhisker a.hom.τ₂ b.hom.τ₃)
    (S.homPairShortComplex_X₃_ρ_apply T) (S'.homPairShortComplex_X₃_ρ_apply T')
    (homWhisker_smul ((π₂.mapAction G).obj S) ((π₃.mapAction G).obj T)
      ((π₂.mapAction G').obj S') ((π₃.mapAction G').obj T') q
      ((π₂.mapAction G').map a) ((π₃.mapAction G').map b))

-- Restriction leaves each underlying object unchanged. The three evaluations unfold
-- the restricted carrier to match the domain of the supplied linear map.
private lemma tripleMap_apply (x : S.V ⟶ T.V) :
    (S.tripleMap q a b).hom x = a.hom ≫ x ≫ b.hom := by
  unfold tripleMap
  erw [restrictedWhisker_apply]
  exact homWhisker_apply a.hom b.hom x

private lemma pairMap_apply (x : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃)) :
    (S.pairMap q a b).hom x =
      (a.hom.τ₂ ≫ x.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ x.2 ≫ b.hom.τ₃) := by
  unfold pairMap
  erw [restrictedWhisker_apply, LinearMap.prodMap_apply]
  exact Prod.ext (homWhisker_apply _ _ x.1) (homWhisker_apply _ _ x.2)

private lemma mixedMap_apply (x : S.V.X₂ ⟶ T.V.X₃) :
    (S.mixedMap q a b).hom x = a.hom.τ₂ ≫ x ≫ b.hom.τ₃ := by
  unfold mixedMap
  erw [restrictedWhisker_apply]
  exact homWhisker_apply a.hom.τ₂ b.hom.τ₃ x

private lemma tripleMap_f :
    S.tripleMap q a b ≫ (S'.homPairShortComplex T').f =
      Rep.resMap q (S.homPairShortComplex T).f ≫ S.pairMap q a b := by
  refine Rep.hom_ext (DFunLike.ext _ _ fun φ ↦ ?_)
  refine (Rep.comp_apply _ _ φ).trans ?_
  refine (congrArg (S'.homPairShortComplex T').f.hom (S.tripleMap_apply q a b φ)).trans ?_
  refine (S'.homPairShortComplex_f_hom_apply T' (a.hom ≫ φ ≫ b.hom)).trans ?_
  refine Eq.trans ?_ ((S.homPairShortComplex T).X₁.resMap_comp_hom_apply q
    (S.homPairShortComplex T).f (S.pairMap q a b) φ).symm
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
  exact ((S.homPairShortComplex T).X₂.resMap_comp_hom_apply q
    (S.homPairShortComplex T).g (S.mixedMap q a b) x).trans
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

private lemma whisker_assoc {D : Type*} [Category* D] {U V W X Y Z : D}
    (i : U ⟶ V) (j : V ⟶ W) (f : W ⟶ X) (k : X ⟶ Y) (l : Y ⟶ Z) :
    i ≫ (j ≫ f ≫ k) ≫ l = (i ≫ j) ≫ f ≫ (k ≫ l) := by
  simp only [Category.assoc]

/-- Evaluate two successive components and compare with the single composite component. -/
private lemma compEval {K H : Type*} [Monoid K] [Monoid H] (M : Rep ℤ K) {N : Rep ℤ K}
    {P : Rep ℤ H} (r : H →* K) (f : M ⟶ N) (g : Rep.res r N ⟶ P) (h : Rep.res r M ⟶ P)
    (x : M.V) {y : N.V} {z w : P.V} (hf : f.hom x = y) (hg : g.hom y = z)
    (hh : h.hom x = w) (e : z = w) : (Rep.resMap r f ≫ g).hom x = h.hom x :=
  (M.resMap_comp_hom_apply r f g x).trans
    ((congrArg g.hom hf).trans (hg.trans (e.trans hh.symm)))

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
  apply ShortComplex.hom_ext
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : S.V ⟶ T.V ↦ ?_)
    refine compEval (Rep.res q (S.homPairShortComplex T).X₁) r
      (S.homPairShortComplexMap q a b).τ₁ (S'.homPairShortComplexMap r c d).τ₁
      (S.homPairShortComplexMap (T := T) (q.comp r)
        (c ≫ (res _ r).map a) ((res _ r).map b ≫ d)).τ₁ x
      (S.homPairShortComplexMap_τ₁_hom_apply q a b x)
      (S'.homPairShortComplexMap_τ₁_hom_apply r c d
        (a.hom ≫ x ≫ b.hom))
      (S.homPairShortComplexMap_τ₁_hom_apply (T := T) (q.comp r)
        (c ≫ (res _ r).map a) ((res _ r).map b ≫ d) x) ?_
    exact whisker_assoc c.hom a.hom x b.hom d.hom
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : (S.V.X₂ ⟶ T.V.X₂) × (S.V.X₃ ⟶ T.V.X₃) ↦ ?_)
    refine compEval (Rep.res q (S.homPairShortComplex T).X₂) r
      (S.homPairShortComplexMap q a b).τ₂ (S'.homPairShortComplexMap r c d).τ₂
      (S.homPairShortComplexMap (T := T) (q.comp r)
        (c ≫ (res _ r).map a) ((res _ r).map b ≫ d)).τ₂ x
      (S.homPairShortComplexMap_τ₂_hom_apply q a b x)
      (S'.homPairShortComplexMap_τ₂_hom_apply r c d
        (a.hom.τ₂ ≫ x.1 ≫ b.hom.τ₂, a.hom.τ₃ ≫ x.2 ≫ b.hom.τ₃))
      (S.homPairShortComplexMap_τ₂_hom_apply (T := T) (q.comp r)
        (c ≫ (res _ r).map a) ((res _ r).map b ≫ d) x) ?_
    exact Prod.ext (whisker_assoc c.hom.τ₂ a.hom.τ₂ x.1 b.hom.τ₂ d.hom.τ₂)
      (whisker_assoc c.hom.τ₃ a.hom.τ₃ x.2 b.hom.τ₃ d.hom.τ₃)
  · refine Rep.hom_ext (DFunLike.ext _ _ fun x : S.V.X₂ ⟶ T.V.X₃ ↦ ?_)
    refine compEval (Rep.res q (S.homPairShortComplex T).X₃) r
      (S.homPairShortComplexMap q a b).τ₃ (S'.homPairShortComplexMap r c d).τ₃
      (S.homPairShortComplexMap (T := T) (q.comp r)
        (c ≫ (res _ r).map a) ((res _ r).map b ≫ d)).τ₃ x
      (S.homPairShortComplexMap_τ₃_hom_apply q a b x)
      (S'.homPairShortComplexMap_τ₃_hom_apply r c d
        (a.hom.τ₂ ≫ x ≫ b.hom.τ₃))
      (S.homPairShortComplexMap_τ₃_hom_apply (T := T) (q.comp r)
        (c ≫ (res _ r).map a) ((res _ r).map b ≫ d) x) ?_
    exact whisker_assoc c.hom.τ₂ a.hom.τ₂ x b.hom.τ₃ d.hom.τ₃

end Map

end Action
