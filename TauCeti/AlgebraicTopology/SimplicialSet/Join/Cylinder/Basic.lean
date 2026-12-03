/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# The join cylinder of a map of simplicial sets

Let `i : A ⟶ B` be a map of simplicial sets. The *join cylinder* of `i` is the relative join
`B ⋆_B A`: its `n`-simplices are the `n`-simplices of `B` together with a decomposition of the
vertices `{0, …, n}` into an initial and a final segment, and a lift to `A` along `i` of the face on
the final segment. It projects to `Δ[1]`, with fibres `B` and `A` over the vertices `0` and `1`, and
a map from a join `K ⋆ Y` to it over `Δ[1]` consists of a map `K ⋆ Y ⟶ B` and a lift to `A` of its
restriction to `Y`.

A map from the join cylinder to `C` restricts to maps `G : B ⟶ C` and `F : A ⟶ C`, and to a homotopy
from `i ≫ G` to `F` through the cylinder `A ⊗ Δ[1]` of `A`. For every vertex `b` of `B`, the
tautological cone with apex `b` over the comma simplicial set `A ×_B B_{b/}` lies in the join
cylinder in two ways, with base in `B` or in `A`. Both are ends of a cone over the cylinder of the
comma simplicial set. Thus the maps out of the join cylinder carry the cones appearing in the
pointwise formula for right Kan extensions.

Since a simplex of `B` is determined by its image in `Δ[0] ⋆ B` away from the cone point, the join
cylinder is constructed as the pullback of `Δ[0] ⋆ A ⟶ Δ[0] ⋆ B` along the map
`B ⊗ Δ[1] ⟶ Δ[0] ⋆ B` collapsing the initial end of the cylinder.

## Main definitions

* `SSet.join.ofCylinder Y`: the map `Y ⊗ Δ[1] ⟶ Δ[0] ⋆ Y` collapsing the initial end of the cylinder
  to the cone point.
* `SSet.joinCylinder i`: the join cylinder of `i : A ⟶ B`, with the projections
  `SSet.joinCylinder.toBase` to `B` and `SSet.joinCylinder.π` to `Δ[1]`.
* `SSet.joinCylinder.inl`, `SSet.joinCylinder.inr`, `SSet.joinCylinder.cyl`: the inclusions of `B`
  and `A`, and the map from the cylinder `A ⊗ Δ[1]` restricting to `i ≫ inl i` and `inr i`.
* `SSet.joinCylinder.ofJoin`: the maps from joins to the join cylinder.
* `SSet.joinCylinder.commaCone i b`: the cone with apex `b` over the diagram `A ×_B B_{b/} ⟶ A`.
* `SSet.joinCylinder.commaCylinder i b`: the cone with apex `b` over the cylinder of `A ×_B B_{b/}`.

## Main results

* `SSet.joinCylinder.hom_ext_of_comp_π`: maps from a join over `Δ[1]` are determined by their image
  in `B` and their restriction to the final factor.
* `SSet.joinCylinder.map_ι₀_commaCylinder`, `SSet.joinCylinder.map_ι₁_commaCylinder`: the
  restrictions of the cone over the cylinder to its ends.

## References

* J. Lurie, *Higher Topos Theory*, §4.3.2 (pointwise Kan extensions).
* J. Lurie, *Kerodon*, §5.2.3 (relative joins).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {A B K X Y : SSet.{u}}

namespace join

variable (Y) in
/-- The collapse `Y ⊗ Δ[1] ⟶ Δ[0] ⋆ Y` of the initial end of the cylinder of `Y` to the cone
point. -/
noncomputable def ofCylinder : Y ⊗ Δ[1] ⟶ join Δ[0] Y :=
  homEquiv.symm ⟨snd _ _, stdSimplex.isTerminalObj₀.from _, (joinFiber _ _).ι ≫ fst _ _⟩

variable (Y) in
/-- The collapse `Y ⊗ Δ[1] ⟶ Δ[0] ⋆ Y` lies over `Δ[1]`. -/
@[reassoc (attr := simp)]
lemma ofCylinder_π : ofCylinder Y ≫ π _ _ = snd _ _ := by
  simp [ofCylinder]

/-- A map to `Δ[0] ⋆ Y` over the vertex `0` is constant at the cone point. -/
lemma eq_from_comp_inl {F : X ⟶ join Δ[0] Y} (hF : F ≫ π _ _ = const (stdSimplex.const 1 0 _)) :
    F = stdSimplex.isTerminalObj₀.from X ≫ inl _ _ := by
  obtain ⟨a, rfl⟩ := exists_comp_inl_eq_iff.2 hF
  rw [stdSimplex.isTerminalObj₀.hom_ext a]

/-- The collapse `Y ⊗ Δ[1] ⟶ Δ[0] ⋆ Y` is constant at the cone point over the vertex `0`. -/
@[reassoc]
lemma lift_const_zero_ofCylinder (g : X ⟶ Y) :
    lift g (const (stdSimplex.const 1 0 _)) ≫ ofCylinder Y =
      stdSimplex.isTerminalObj₀.from X ≫ inl _ _ :=
  eq_from_comp_inl (by simp)

/-- The collapse `Y ⊗ Δ[1] ⟶ Δ[0] ⋆ Y` is the inclusion of `Y` over the vertex `1`. -/
@[reassoc]
lemma lift_const_one_ofCylinder (g : X ⟶ Y) :
    lift g (const (stdSimplex.const 1 1 _)) ≫ ofCylinder Y = g ≫ inr _ _ := by
  rw [ofCylinder, comp_homEquiv_symm_right _ ((range_le_joinFiber_iff _ _ _).2 (by simp)),
    ← Category.assoc, Subcomplex.lift_ι_assoc, lift_fst]

variable (Y) in
/-- The collapse `Y ⊗ Δ[1] ⟶ Δ[0] ⋆ Y` sends the initial end to the cone point. -/
@[reassoc]
lemma ι₀_ofCylinder :
    ι₀ ≫ ofCylinder Y = stdSimplex.isTerminalObj₀.from Y ≫ inl _ _ :=
  eq_from_comp_inl (by simp)

variable (Y) in
/-- The collapse `Y ⊗ Δ[1] ⟶ Δ[0] ⋆ Y` restricts to the inclusion of `Y` on the final end. -/
@[reassoc]
lemma ι₁_ofCylinder : ι₁ ≫ ofCylinder Y = inr _ _ := by
  have h : (ι₁ : Y ⟶ _) = lift (𝟙 Y) (const (stdSimplex.const 1 1 _)) := by
    ext : 1 <;> simp
  rw [h, lift_const_one_ofCylinder, Category.id_comp]

/-- Maps to `Δ[0] ⋆ Y` are equal when they have the same projection to `Δ[1]` and agree on the part
over the vertex `1`. -/
lemma hom_ext_joinFiber_one {F G : X ⟶ join Δ[0] Y} (h : F ≫ π _ _ = G ≫ π _ _)
    (h₁ : (joinFiber (F ≫ π _ _) 1).ι ≫ F = (joinFiber (F ≫ π _ _) 1).ι ≫ G) : F = G := by
  refine hom_ext_joinFiber (Fin.forall_fin_two.2 ⟨?_, h₁⟩)
  rw [eq_from_comp_inl (F := (joinFiber (F ≫ π _ _) 0).ι ≫ F) (by simp),
    eq_from_comp_inl (F := (joinFiber (F ≫ π _ _) 0).ι ≫ G) (by rw [Category.assoc, ← h]; simp)]

/-- The collapse `Y ⊗ Δ[1] ⟶ Δ[0] ⋆ Y` is natural in `Y`. -/
@[reassoc]
lemma ofCylinder_naturality (g : X ⟶ Y) :
    g ▷ Δ[1] ≫ ofCylinder Y = ofCylinder X ≫ map (𝟙 _) g := by
  refine hom_ext_joinFiber_one (by simp) ?_
  have h : (joinFiber ((g ▷ Δ[1] ≫ ofCylinder Y) ≫ π _ _) 1).ι ≫ snd X Δ[1] =
      const (stdSimplex.const 1 1 _) := by
    simpa using joinFiber_ι_comp ((g ▷ Δ[1] ≫ ofCylinder Y) ≫ π _ _) 1
  generalize (joinFiber ((g ▷ Δ[1] ≫ ofCylinder Y) ≫ π _ _) 1).ι = a at h ⊢
  have ha : a = lift (a ≫ fst _ _) (const (stdSimplex.const 1 1 _)) := by ext : 1 <;> simp [h]
  have hg : a ≫ g ▷ Δ[1] = lift ((a ≫ fst _ _) ≫ g) (const (stdSimplex.const 1 1 _)) := by
    ext : 1 <;> simp [h]
  rw [← Category.assoc, hg, lift_const_one_ofCylinder, ha, lift_const_one_ofCylinder_assoc]
  simp

/-- The map `K ⋆ Y ⟶ B ⊗ Δ[1]` with components a map `T` and the projection, followed by the
collapse, is the join of `K ⟶ Δ[0]` with the restriction of `T` to `Y`. -/
@[reassoc]
lemma lift_π_ofCylinder (T : join K Y ⟶ B) :
    lift T (π K Y) ≫ ofCylinder B = map (stdSimplex.isTerminalObj₀.from K) (inr _ _ ≫ T) := by
  refine hom_ext_of_comp_π (by simp) ?_ ?_
  · rw [comp_lift_assoc, inl_π, lift_const_zero_ofCylinder, inl_map]
  · rw [comp_lift_assoc, inr_π, lift_const_one_ofCylinder, inr_map]

end join

open join

/-- The join cylinder of `i : A ⟶ B`, that is the relative join `B ⋆_B A`. A simplex of it is a
simplex of `B` together with a lift to `A` of its face on a final segment of vertices, which may be
empty or everything. -/
noncomputable def joinCylinder (i : A ⟶ B) : SSet.{u} :=
  pullback (join.map (𝟙 Δ[0]) i) (ofCylinder B)

namespace joinCylinder

variable (i : A ⟶ B)

/-- The map to `Δ[0] ⋆ A` collapsing `B` to the cone point. -/
noncomputable def toCone : joinCylinder i ⟶ join Δ[0] A := pullback.fst _ _

/-- The map to the cylinder of `B`, whose components are the projections to `B` and to `Δ[1]`. -/
noncomputable def toCylinder : joinCylinder i ⟶ B ⊗ Δ[1] := pullback.snd _ _

/-- The defining square of the join cylinder. -/
lemma isPullback : IsPullback (toCone i) (toCylinder i) (join.map (𝟙 Δ[0]) i) (ofCylinder B) :=
  IsPullback.of_hasPullback _ _

/-- The projection of the join cylinder to `B`. -/
noncomputable def toBase : joinCylinder i ⟶ B := toCylinder i ≫ fst _ _

/-- The projection of the join cylinder to `Δ[1]`, with fibres `B` and `A` over `0` and `1`. -/
noncomputable def π : joinCylinder i ⟶ Δ[1] := toCylinder i ≫ snd _ _

@[reassoc (attr := simp)]
lemma toCone_π : toCone i ≫ join.π _ _ = π i := by
  rw [π, ← ofCylinder_π, ← (isPullback i).w_assoc, join.map_π]

variable {i}

/-- The map to the join cylinder given by compatible maps to `Δ[0] ⋆ A` and to `B`. -/
noncomputable def homMk (F : X ⟶ join Δ[0] A) (T : X ⟶ B)
    (h : F ≫ join.map (𝟙 _) i = lift T (F ≫ join.π _ _) ≫ ofCylinder B) : X ⟶ joinCylinder i :=
  (isPullback i).lift F (lift T (F ≫ join.π _ _)) h

@[reassoc (attr := simp)]
lemma homMk_toCone (F : X ⟶ join Δ[0] A) (T : X ⟶ B) (h) : homMk (i := i) F T h ≫ toCone i = F :=
  (isPullback i).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma homMk_toBase (F : X ⟶ join Δ[0] A) (T : X ⟶ B) (h) : homMk (i := i) F T h ≫ toBase i = T := by
  rw [toBase, homMk, IsPullback.lift_snd_assoc, lift_fst]

@[reassoc (attr := simp)]
lemma homMk_π (F : X ⟶ join Δ[0] A) (T : X ⟶ B) (h) :
    homMk (i := i) F T h ≫ π i = F ≫ join.π _ _ := by
  rw [← toCone_π, homMk_toCone_assoc]

/-- Maps to the join cylinder are determined by their components in `Δ[0] ⋆ A` and in `B`. -/
lemma hom_ext {F G : X ⟶ joinCylinder i} (hA : F ≫ toCone i = G ≫ toCone i)
    (hB : F ≫ toBase i = G ≫ toBase i) : F = G := by
  refine (isPullback i).hom_ext hA (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simpa [toBase] using hB
  · simpa [π] using congr($hA ≫ join.π _ _)

/-- The compatibility of the components of a map to the join cylinder. -/
lemma comp_toCone_map (F : X ⟶ joinCylinder i) :
    F ≫ toCone i ≫ join.map (𝟙 _) i = lift (F ≫ toBase i) (F ≫ π i) ≫ ofCylinder B := by
  have h : lift (F ≫ toBase i) (F ≫ π i) = F ≫ toCylinder i := by ext : 1 <;> simp [toBase, π]
  rw [h, (isPullback i).w, Category.assoc]

variable (i) in
/-- The inclusion of `B` in the join cylinder of `i : A ⟶ B`, as the fibre over the vertex `0`. -/
noncomputable def inl : B ⟶ joinCylinder i :=
  homMk (stdSimplex.isTerminalObj₀.from _ ≫ join.inl _ _) (𝟙 B) (by
    simp only [Category.assoc, inl_π, comp_const, inl_map, Category.id_comp,
      lift_const_zero_ofCylinder])

variable (i) in
/-- The map from the cylinder of `A` to the join cylinder of `i : A ⟶ B`, which restricts to `i` on
the initial end and to the inclusion of `A` on the final end. -/
noncomputable def cyl : A ⊗ Δ[1] ⟶ joinCylinder i :=
  homMk (ofCylinder A) (fst _ _ ≫ i) (by
    rw [← ofCylinder_naturality, ofCylinder_π]
    congr 1)

variable (i) in
/-- The inclusion of `A` in the join cylinder of `i : A ⟶ B`, as the fibre over the vertex `1`. -/
noncomputable def inr : A ⟶ joinCylinder i :=
  homMk (join.inr _ _) i (by rw [inr_π, inr_map, lift_const_one_ofCylinder])

@[reassoc (attr := simp)]
lemma ι₁_cyl : ι₁ ≫ cyl i = inr i := by
  refine hom_ext ?_ (by simp [cyl, inr])
  rw [cyl, inr, Category.assoc, homMk_toCone, homMk_toCone, ι₁_ofCylinder]

@[reassoc (attr := simp)]
lemma ι₀_cyl : ι₀ ≫ cyl i = i ≫ inl i := by
  refine hom_ext ?_ (by simp [cyl, inl])
  rw [cyl, inl, Category.assoc, Category.assoc, homMk_toCone, homMk_toCone, ι₀_ofCylinder,
    ← Category.assoc]
  congr 1

@[reassoc (attr := simp)]
lemma inr_toCone : inr i ≫ toCone i = join.inr _ _ := by simp [inr]

/-- The inclusion of `A` in the join cylinder is a monomorphism. -/
instance mono_inr : Mono (inr i) := by
  have : Mono (inr i ≫ toCone i) := by rw [inr_toCone]; infer_instance
  exact mono_of_mono _ (toCone i)

@[reassoc (attr := simp)]
lemma inr_π : inr i ≫ π i = const (stdSimplex.const 1 1 _) := by simp [inr]

@[reassoc (attr := simp)]
lemma inl_π : inl i ≫ π i = const (stdSimplex.const 1 0 _) := by simp [inl]

@[reassoc (attr := simp)]
lemma inl_toBase : inl i ≫ toBase i = 𝟙 B := by simp [inl]

@[reassoc (attr := simp)]
lemma inr_toBase : inr i ≫ toBase i = i := by simp [inr]

/-- A map to the join cylinder which lies over the vertex `1` factors through `A`. -/
lemma exists_comp_inr_eq {F : X ⟶ joinCylinder i}
    (hF : F ≫ π i = const (stdSimplex.const 1 1 _)) : ∃ a : X ⟶ A, a ≫ inr i = F := by
  obtain ⟨a, ha⟩ := exists_comp_inr_eq_iff.2
    (by simpa using hF : (F ≫ toCone i) ≫ join.π _ _ = _)
  refine ⟨a, hom_ext (by simp [inr, ha]) ?_⟩
  rw [← cancel_mono (join.inr Δ[0] B), ← lift_const_one_ofCylinder (F ≫ toBase i), ← hF,
    ← comp_toCone_map, ← Category.assoc F, ← ha]
  simp

/-- The map from a join `K ⋆ Y` to the join cylinder, over `Δ[1]`, given by a map `T : K ⋆ Y ⟶ B`
and a lift `a : Y ⟶ A` of its restriction to `Y`. -/
noncomputable def ofJoin (T : join K Y ⟶ B) (a : Y ⟶ A) (h : join.inr _ _ ≫ T = a ≫ i) :
    join K Y ⟶ joinCylinder i :=
  homMk (join.map (stdSimplex.isTerminalObj₀.from K) a) T (by
    rw [join.map_π, lift_π_ofCylinder, h, ← join.map_comp, Category.comp_id])

section

variable (T : join K Y ⟶ B) (a : Y ⟶ A) (h : join.inr _ _ ≫ T = a ≫ i)

@[reassoc (attr := simp)]
lemma ofJoin_toBase : ofJoin T a h ≫ toBase i = T := by simp [ofJoin]

@[reassoc (attr := simp)]
lemma ofJoin_π : ofJoin T a h ≫ π i = join.π K Y := by simp [ofJoin]

@[reassoc (attr := simp)]
lemma inr_ofJoin : join.inr _ _ ≫ ofJoin T a h = a ≫ inr i :=
  hom_ext (by simp [ofJoin, inr]) (by simp [h])

end

/-- Maps over `Δ[1]` from a join `K ⋆ Y` to the join cylinder are determined by their component in
`B` and their restriction to `Y`. -/
lemma hom_ext_of_comp_π {F G : join K Y ⟶ joinCylinder i} (hF : F ≫ π i = join.π K Y)
    (hG : G ≫ π i = join.π K Y) (hB : F ≫ toBase i = G ≫ toBase i)
    (h : join.inr _ _ ≫ F = join.inr _ _ ≫ G) : F = G := by
  refine hom_ext (join.hom_ext_of_comp_π (by simpa) ?_ (by simp [reassoc_of% h])) hB
  rw [eq_from_comp_inl (F := join.inl _ _ ≫ F ≫ toCone i) (by simp [hF]),
    eq_from_comp_inl (F := join.inl _ _ ≫ G ≫ toCone i) (by simp [hG])]

/-- For the map `Δ[0] ⋆ (K ⊗ Δ[1]) ⟶ Δ[0] ⋆ (Δ[0] ⋆ K) ≅ (Δ[0] ⋆ Δ[0]) ⋆ K` collapsing the initial
end of the cylinder, the part over `K` lifts the projection `Δ[0] ⋆ (K ⊗ Δ[1]) ⟶ Δ[0] ⋆ K`. This is
the universal case of the compatibility needed for `commaCylinder`. -/
private lemma map_ofCylinder_associator (K : SSet.{u}) :
    (join.map (𝟙 Δ[0]) (ofCylinder K) ≫ (join.associator Δ[0] Δ[0] K).inv) ≫
        join.map (stdSimplex.isTerminalObj₀.from _) (join.inr Δ[0] K) =
      lift (join.map (𝟙 Δ[0]) (fst K Δ[1])) ((join.map (𝟙 Δ[0]) (ofCylinder K) ≫
        (join.associator Δ[0] Δ[0] K).inv) ≫ join.π _ _) ≫ ofCylinder (join Δ[0] K) := by
  refine hom_ext_joinFiber_one (by simp) ?_
  rw [Category.assoc _ _ (join.π _ _), join.map_π]
  have ha := joinFiber_ι_comp ((join.map (𝟙 Δ[0]) (ofCylinder K) ≫
    (join.associator Δ[0] Δ[0] K).inv) ≫ join.π _ _) 1
  generalize (joinFiber ((join.map (𝟙 Δ[0]) (ofCylinder K) ≫
    (join.associator Δ[0] Δ[0] K).inv) ≫ join.π _ _) 1).ι = a at ha ⊢
  -- The part over `1` lies in the cylinder of `K`, and is there the final end.
  obtain ⟨b, rfl⟩ : ∃ b, b ≫ join.inr _ _ = a := by
    refine exists_comp_inr_eq_iff.2 (hom_ext_joinFiber_stdSimplex (a ≫ join.π _ _)
      (Fin.forall_fin_two.2 ⟨?_, by simp⟩))
    rw [← ha, joinFiber_ι_comp]
    have h := eq_from_comp_inl (F := (joinFiber (a ≫ join.π _ _) 0).ι ≫ a) (by simp)
    simp [reassoc_of% h]
  have hb : b ≫ snd _ _ = const (stdSimplex.const 1 1 _) := by
    simpa [join.inr_associator_inv_assoc] using ha
  obtain ⟨c, rfl⟩ : ∃ c, lift c (const (stdSimplex.const 1 1 _)) = b :=
    ⟨b ≫ fst _ _, by ext : 1 <;> simp [hb]⟩
  simp only [comp_lift_assoc, ha]
  rw [lift_const_one_ofCylinder]
  simp [lift_const_one_ofCylinder_assoc]

variable (i) (b : B _⦋0⦌)

/-- The cone with apex `b` in the join cylinder of `i : A ⟶ B`, over the diagram
`A ×_B B_{b/} ⟶ A`. -/
noncomputable def commaCone : join Δ[0] (comma i b) ⟶ joinCylinder i :=
  ofJoin (comma.coneMap i b) (comma.π i b) (comma.inr_coneMap i b)

@[reassoc (attr := simp)]
lemma commaCone_toBase : commaCone i b ≫ toBase i = comma.coneMap i b := by simp [commaCone]

@[reassoc (attr := simp)]
lemma commaCone_π : commaCone i b ≫ π i = join.π _ _ := by simp [commaCone]

@[reassoc (attr := simp)]
lemma inr_commaCone : join.inr _ _ ≫ commaCone i b = comma.π i b ≫ inr i := by simp [commaCone]

variable {i b} in
/-- A map to the comma simplicial set is determined by the induced cone in the join cylinder. -/
lemma map_comp_commaCone_injective {f g : X ⟶ comma i b}
    (h : join.map (𝟙 _) f ≫ commaCone i b = join.map (𝟙 _) g ≫ commaCone i b) : f = g := by
  apply comma.hom_ext
  · rw [← cancel_mono (inr i)]
    have := congr(join.inr _ _ ≫ $h)
    simpa only [Category.assoc, join.inr_map_assoc, inr_commaCone] using this
  · simpa using congr($h ≫ toBase i)

/-- The cone with apex `b` in the join cylinder of `i : A ⟶ B` over the cylinder of the diagram
`A ×_B B_{b/} ⟶ A`. It joins the tautological cone in `B` to the cone `commaCone i b` with base
in `A`. -/
noncomputable def commaCylinder : join Δ[0] (comma i b ⊗ Δ[1]) ⟶ joinCylinder i :=
  homMk ((join.map (𝟙 _) (ofCylinder _) ≫ (join.associator Δ[0] Δ[0] _).inv) ≫
      join.map (stdSimplex.isTerminalObj₀.from _) (comma.π i b))
    (join.map (𝟙 _) (fst _ _) ≫ comma.coneMap i b) (by
      have h := congr($(map_ofCylinder_associator (comma i b)) ≫
        join.map (𝟙 _) (comma.coneMap i b))
      rw [Category.assoc, ← join.map_comp, comma.inr_coneMap, Category.assoc (lift _ _),
        ← ofCylinder_naturality, lift_whiskerRight_assoc] at h
      simpa [← join.map_comp] using h)

@[reassoc (attr := simp)]
lemma commaCylinder_toBase :
    commaCylinder i b ≫ toBase i = join.map (𝟙 _) (fst _ _) ≫ comma.coneMap i b := by
  simp [commaCylinder]

/-- The cone over the cylinder extends the cylinder of the comma diagram. -/
@[reassoc (attr := simp)]
lemma inr_commaCylinder :
    join.inr _ _ ≫ commaCylinder i b = comma.π i b ▷ Δ[1] ≫ cyl i := by
  refine hom_ext ?_ (by simp [cyl])
  simp [commaCylinder, cyl, ofCylinder_naturality, join.inr_associator_inv_assoc,
    ← join.map_comp]

/-- On the initial end, the cone over the cylinder is the tautological cone in `B`. -/
@[reassoc (attr := simp)]
lemma map_ι₀_commaCylinder :
    join.map (𝟙 _) ι₀ ≫ commaCylinder i b = comma.coneMap i b ≫ inl i := by
  refine hom_ext ?_ (by simp [← join.map_comp_assoc])
  rw [eq_from_comp_inl (F := (comma.coneMap i b ≫ inl i) ≫ toCone i) (by simp)]
  refine eq_from_comp_inl ?_
  have h : join.map (𝟙 Δ[0]) (join.inl Δ[0] (comma i b)) ≫ (join.associator _ _ _).inv =
      join.inl _ _ := by rw [Iso.comp_inv_eq, join.inl_associator_hom]
  simp only [commaCylinder, Category.assoc, homMk_toCone, join.map_π, ← join.map_comp_assoc,
    ι₀_ofCylinder, Category.id_comp]
  rw [← Category.comp_id (𝟙 (Δ[0] : SSet.{u})), join.map_comp_assoc, reassoc_of% h, join.inl_π,
    comp_const]

/-- On the final end, the cone over the cylinder is the cone `commaCone i b`. -/
@[reassoc (attr := simp)]
lemma map_ι₁_commaCylinder : join.map (𝟙 _) ι₁ ≫ commaCylinder i b = commaCone i b := by
  refine hom_ext_of_comp_π ?_ (by simp) (by simp [← join.map_comp_assoc]) (by simp)
  have h : join.map (𝟙 Δ[0]) (join.inr Δ[0] (comma i b)) ≫ (join.associator _ _ _).inv =
      join.map (join.inl _ _) (𝟙 _) := by rw [Iso.comp_inv_eq, join.map_inl_id_associator_hom]
  simp only [commaCylinder, Category.assoc, homMk_π, join.map_π, ← join.map_comp_assoc,
    ι₁_ofCylinder, Category.id_comp, reassoc_of% h]

end joinCylinder

end SSet
