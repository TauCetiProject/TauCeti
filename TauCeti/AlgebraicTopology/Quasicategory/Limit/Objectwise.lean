/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Prism
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension
import TauCeti.CategoryTheory.Monoidal.Closed.Swap
import TauCeti.CategoryTheory.Subfunctor.Basic
import TauCeti.CategoryTheory.Subfunctor.Pushout

/-!
# Objectwise limits in functor quasicategories

A cone in a functor quasicategory `Fun(S, C)` whose value at every vertex of `S` is a limit cone
in `C` is a limit cone (`SSet.slice.isLimit_of_forall_evalAt`).

It follows from an extension lemma for prisms on joins
(`SSet.slice.IsLimit.exists_extension_unionProd`). Let `n` and `m` be natural numbers that are
not both zero. A map to a quasicategory `C` from the union of `(∂Δ[n] ⋆ K) × Δ[m]` and
`(Δ[n] ⋆ K) × ∂Δ[m]` extends to `(Δ[n] ⋆ K) × Δ[m]` as soon as its restriction to the corner
`({n} ⋆ K) × {m}` is a limit cone. The prism is filtered by `SSet.join.prism.stage`. Every
piece but the last is attached along a pushout-join with the left horn `K × Λ[j, 0]`, which is
inner anodyne. The last piece is attached along `(∂(Δ[n] × Δ[m])) ⋆ K`. Extending across it is
a lifting problem in the slice over `K`, and every new simplex of `Δ[n] × Δ[m]` ends at the
corner `(n, m)`, where the cone is terminal.

For `n ≥ 1` the lemma fills, simplex by simplex of `S`, the boundaries of the slice over a
diagram in `Fun(S, C)` that end at the given cone. This is the terminal vertex criterion
`SSet.isTerminalVertex_iff_last_vertex`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.1.2.2 and Corollary 5.1.2.3.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace SSet

open Subcomplex

variable {C K : SSet.{u}}

namespace join.prism

private lemma range_lastCornerMap_le {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) (K : SSet.{u}) :
    range (lift (map (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (Fin.last n))) (𝟙 K))
      (const (stdSimplex.obj₀Equiv.symm (Fin.last m)))) ≤
      unionProd (range (map ∂Δ[n].ι (𝟙 K))) ∂Δ[m] := by
  rcases hnm with hn | hm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h : lift (map (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) (𝟙 K))
        (const (stdSimplex.obj₀Equiv.symm (Fin.last m))) =
        lift (map (const (X := Δ[0]) (boundary.vertex n (Fin.last (n + 1)))) (𝟙 K) ≫
          toRange (map ∂Δ[n + 1].ι (𝟙 K))) (const (stdSimplex.obj₀Equiv.symm (Fin.last m))) ≫
          unionProd.ι₂ _ ∂Δ[m] ≫ (unionProd _ ∂Δ[m]).ι := by
      rw [unionProd.ι₂_ι, lift_whiskerRight, Category.assoc, toRange_ι, ← map_comp, const_comp,
        Category.id_comp]
      simp
    rw [h, ← Category.assoc]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have h : lift (map (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (Fin.last n))) (𝟙 K))
        (const (stdSimplex.obj₀Equiv.symm (Fin.last (m + 1)))) =
        lift (map (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (Fin.last n))) (𝟙 K))
          (const (boundary.vertex m (Fin.last (m + 1)))) ≫
          unionProd.ι₁ (range (map ∂Δ[n].ι (𝟙 K))) _ ≫ (unionProd _ _).ι := by
      rw [unionProd.ι₁_ι, lift_whiskerLeft, const_comp]
      simp
    rw [h, ← Category.assoc]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le

/-- The corner `({n} ⋆ K) × {m}` of the prism `(Δ[n] ⋆ K) × Δ[m]`, as a map to the union of
`(∂Δ[n] ⋆ K) × Δ[m]` and `(Δ[n] ⋆ K) × ∂Δ[m]`. It lands there unless `n` and `m` are both
zero. -/
noncomputable def lastCorner {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) (K : SSet.{u}) :
    join Δ[0] K ⟶ (unionProd (range (map ∂Δ[n].ι (𝟙 K))) ∂Δ[m] : SSet) :=
  Subcomplex.lift _ (range_lastCornerMap_le hnm K)

@[reassoc (attr := simp)]
lemma lastCorner_ι {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) (K : SSet.{u}) :
    lastCorner hnm K ≫ (unionProd _ _).ι =
      lift (map (const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (Fin.last n))) (𝟙 K))
        (const (stdSimplex.obj₀Equiv.symm (Fin.last m))) :=
  Subcomplex.lift_ι _ _

end join.prism

section Extension

open join join.prism

/-- A map on a subcomplex `U` extends to the union of `U` with the image of a monomorphism `u`
when its composite with `u` on the preimage of `U` extends along `u`. -/
private lemma exists_extension_sup_range {Y V : SSet.{u}} {U W : Y.Subcomplex} (u : V ⟶ Y)
    [Mono u] (hUW : U ≤ W) (hW : W ≤ U ⊔ range u) (g : (U : SSet) ⟶ C) (ψ : V ⟶ C)
    (hψ : ∀ (d : SimplexCategoryᵒᵖ) (x : V.obj d) (hx : u.app d x ∈ U.obj d),
      ψ.app d x = g.app d ⟨_, hx⟩) :
    ∃ g' : (W : SSet) ⟶ C, Subfunctor.homOfLe hUW ≫ g' = g := by
  have sq := Subfunctor.isPushout_preimage U u fun d ↦
    ((mono_iff_injective (u.app d)).1 inferInstance).injOn
  refine ⟨Subfunctor.homOfLe (hW.trans (sup_comm _ _).le) ≫ sq.desc ψ g ?_, ?_⟩
  · ext d ⟨x, hx⟩
    exact hψ d x hx
  · rw [← Category.assoc, Subfunctor.homOfLe_comp_homOfLe]
    exact sq.inr_desc _ _ _

/-- The relative boundary is contained in every stage of the prism filtration. -/
private lemma le_stage {X : SSet.{u}} (A : X.Subcomplex) (m i : ℕ) :
    unionProd (range (map A.ι (𝟙 K))) ∂Δ[m] ≤ stage A K m i :=
  (stage_zero A K m).ge.trans (stage_mono A K m (Nat.zero_le i))

/-- The inclusion of `K × Λ[j, 0]` in `K × Δ[j]` is left anodyne. -/
private lemma leftAnodyneExtensions_top_prod_horn {j : ℕ} (hj : 0 < j) :
    leftAnodyneExtensions ((⊤ : K.Subcomplex).prod Λ[j, 0]).ι := by
  have h : unionProd (⊥ : K.Subcomplex) Λ[j, 0] = (⊤ : K.Subcomplex).prod Λ[j, 0] := by
    ext d x
    refine ⟨fun h ↦ ?_, fun h ↦ (mem_unionProd_iff _ _ _).2 (Or.inl h.2)⟩
    rcases (mem_unionProd_iff _ _ _).1 h with h | h
    · exact ⟨Set.mem_univ _, h⟩
    · simp at h
  rw [← h]
  exact leftAnodyneExtensions_unionProd_ι _ _
    (leftAnodyneExtensions.horn_ι (Fin.lt_def.2 (by simpa using hj)))

/-- Every piece of the prism filtration but the last is attached along an inner anodyne map. -/
private lemma exists_extension_stage_succ [C.Quasicategory] {X : SSet.{u}} (A : X.Subcomplex)
    {m i j : ℕ} (hj : 0 < j) (hm : i + j = m) (g : (stage A K m i : SSet) ⟶ C) :
    ∃ g' : (stage A K m (i + 1) : SSet) ⟶ C,
      Subfunctor.homOfLe (stage_mono A K m i.le_succ) ≫ g' = g := by
  subst hm
  have hpre := preimage_stage_piece A K i j hj
  set A' := unionProd A ∂Δ[i]
  set B' := (⊤ : K.Subcomplex).prod Λ[j, 0]
  have hle : range ((unionJoin A' B').ι ≫ piece X K i j) ≤ stage A K (i + j) i := by
    rw [range_comp, image_le_iff, hpre]
    exact (Subfunctor.range_ι _).le
  have hlift : HasLiftingProperty (unionJoin A' B').ι (terminal.from C) :=
    (slice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout A'.ι B'.ι _
      (unionJoin.isPushout A' B') (unionJoin.ι₁_ι A' B') (unionJoin.ι₂_ι A' B')).1 fun σ ↦
        slice.rlp_restrictionMap B'.ι (leftAnodyneExtensions_top_prod_horn hj) _ σ A'.ι
          (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.lift _ hle ≫ g) (unionJoin A' B').ι (terminal.from C)
      (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  refine exists_extension_sup_range (piece X K i j) (stage_mono A K _ i.le_succ)
    (stage_succ A K i j).le g sq.lift fun d x hx ↦ ?_
  have hx' : x ∈ (unionJoin A' B').obj d := by rw [← hpre]; exact hx
  exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d) ⟨x, hx'⟩

/-- A map from the boundary `∂Δ[n] × Δ[m] ∪ Δ[n] × ∂Δ[m]` of `Δ[n] × Δ[m]` that sends the corner
`(n, m)` to a terminal vertex extends to `Δ[n] × Δ[m]`: every simplex outside the boundary
projects onto both factors, so its last vertex is the corner. -/
private lemma exists_extension_unionProd_of_isTerminalVertex {D : SSet.{u}} {n m : ℕ}
    (F : (unionProd ∂Δ[n] ∂Δ[m] : SSet) ⟶ D) {x : (unionProd ∂Δ[n] ∂Δ[m] : SSet) _⦋0⦌}
    (hx : x.val = (stdSimplex.obj₀Equiv.symm (Fin.last n), stdSimplex.obj₀Equiv.symm (Fin.last m)))
    (hF : D.IsTerminalVertex (F.app _ x)) :
    ∃ G : Δ[n] ⊗ Δ[m] ⟶ D, (unionProd ∂Δ[n] ∂Δ[m]).ι ≫ G = F := by
  refine exists_extension_of_boundary_at_vertex _ F (fun d ↦ Fin.last d) D.IsTerminalVertex
    (fun _ σ₀ h ↦ (isTerminalVertex_iff_last_vertex _).1 h σ₀ rfl) fun d e ↦ ⟨x, ?_, hF⟩
  have hz : e.simplex ∉ (unionProd ∂Δ[n] ∂Δ[m]).obj _ := fun h ↦ e.notMem ⟨⟨_, h⟩, rfl⟩
  rw [mem_unionProd_iff, not_or, mem_boundary_iff_notMem_range,
    mem_boundary_iff_notMem_range] at hz
  push Not at hz
  have hlast {k : ℕ} (s : (Δ[k] : SSet.{u}) _⦋d⦌) (hs : ∀ i, ∃ j, s j = i) :
      s (Fin.last d) = Fin.last k := by
    obtain ⟨j, hj⟩ := hs (Fin.last k)
    exact Fin.last_le_iff.mp (hj ▸ s.down.toOrderHom.monotone (Fin.le_last j))
  change x.val = _
  rw [hx, ← hlast _ hz.2, ← hlast _ hz.1]
  apply Prod.ext <;> ext a <;> simp

/-- The corner `(n, m)` of `Δ[n] × Δ[m]`, a vertex of its boundary unless `n` and `m` are both
zero. -/
private def cornerVertex {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) :
    (unionProd ∂Δ[n] ∂Δ[m] : SSet.{u}) _⦋0⦌ :=
  ⟨(stdSimplex.obj₀Equiv.symm (Fin.last n), stdSimplex.obj₀Equiv.symm (Fin.last m)), by
    rw [mem_unionProd_iff]
    rcases hnm with hn | hm
    · exact Or.inr (by rw [boundary_obj_eq_univ 0 n (Nat.pos_of_ne_zero hn)]; trivial)
    · exact Or.inl (by rw [boundary_obj_eq_univ 0 m (Nat.pos_of_ne_zero hm)]; trivial)⟩

/-- The last piece of the prism filtration sends the corner `(n, m)`, joined with `K × Δ[0]`, to
the corner `({n} ⋆ K) × {m}` of the prism. -/
private lemma map_cornerVertex_piece {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0) (K : SSet.{u}) :
    map (yonedaEquiv.symm (cornerVertex hnm) ≫ (unionProd ∂Δ[n] ∂Δ[m]).ι)
        (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)) ≫ piece Δ[n] K m 0 =
      lastCorner hnm K ≫ (unionProd _ _).ι := by
  have hx : yonedaEquiv.symm (cornerVertex hnm) ≫ (unionProd ∂Δ[n] ∂Δ[m]).ι =
      const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≫
        lift (𝟙 Δ[n]) (const (stdSimplex.obj₀Equiv.symm (Fin.last m))) := by
    rw [yonedaEquiv_symm_zero, const_comp, comp_lift, Category.comp_id, comp_const]
    exact CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  rw [hx, ← Category.id_comp (CartesianMonoidalCategory.lift (𝟙 K) _), map_comp_assoc,
    map_last_piece_last, lastCorner_ι, comp_lift, comp_const]
  rfl

/-- The last piece of the prism filtration is attached along the join of the boundary of
`Δ[n] × Δ[m]` with `K × Δ[0]`. A map on the preceding stage extends across it when the
restriction to the corner `({n} ⋆ K) × {m}` is a limit cone. -/
private lemma exists_extension_stage_last {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0)
    {p : K ⟶ C} {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c) (g : (stage ∂Δ[n] K m m : SSet) ⟶ C)
    (hcg : (slice.objEquiv c).val =
      lastCorner hnm K ≫ Subfunctor.homOfLe (le_stage ∂Δ[n] m m) ≫ g) :
    ∃ g' : (stage ∂Δ[n] K m (m + 1) : SSet) ⟶ C,
      Subfunctor.homOfLe (stage_mono ∂Δ[n] K m m.le_succ) ≫ g' = g := by
  have hpre := preimage_stage_piece_last ∂Δ[n] K m
  set A' := unionProd ∂Δ[n] ∂Δ[m]
  have hle : range (map A'.ι (𝟙 (K ⊗ Δ[0])) ≫ piece Δ[n] K m 0) ≤ stage ∂Δ[n] K m m := by
    rw [range_comp, image_le_iff, hpre]
  -- The restriction of `g` to the attaching locus, as a family of cones over `K × Δ[0]`.
  let τ : join (A' : SSet) (K ⊗ Δ[0]) ⟶ C := Subcomplex.lift _ hle ≫ g
  let F : (A' : SSet) ⟶ slice (join.inr _ _ ≫ τ) := slice.homEquiv.symm ⟨τ, rfl⟩
  let x := cornerVertex hnm
  -- The cone of `F` at the corner is `c`, up to the isomorphism `K ≅ K × Δ[0]`.
  let iK : K ⟶ K ⊗ Δ[0] := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)
  have : IsIso iK := ⟨⟨fst _ _, by simp [iK], CartesianMonoidalCategory.hom_ext _ _ (by simp [iK])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩
  have hval : map (𝟙 Δ[0]) iK ≫ (slice.objEquiv (F.app _ x)).val = (slice.objEquiv c).val := by
    rw [slice.homEquiv_symm_app_coe, hcg, ← Category.assoc, ← map_comp, Category.id_comp,
      Category.comp_id]
    simp only [τ, ← Category.assoc]
    congr 1
    rw [← cancel_mono (stage ∂Δ[n] K m m).ι]
    simp only [Category.assoc, Subcomplex.lift_ι, Subfunctor.homOfLe_ι]
    rw [← map_comp_assoc, Category.comp_id]
    exact map_cornerVertex_piece hnm K
  have hp : iK ≫ (join.inr _ _ ≫ τ) ≫ 𝟙 C = p := by
    rw [Category.comp_id, ← (slice.objEquiv c).property, ← hval, join.inr_map_assoc,
      (slice.objEquiv (F.app _ x)).property]
  have hFx : (slice.map iK (𝟙 C) hp).app _ (F.app _ x) = c :=
    slice.objEquiv.injective (Subtype.ext (by rw [slice.objEquiv_map_app_coe,
      Category.comp_id, hval]))
  -- Extend the family of cones over `Δ[n] × Δ[m]`, and glue the extension to `g`.
  obtain ⟨G, hG⟩ := exists_extension_unionProd_of_isTerminalVertex F rfl
    ((slice.isLimit_iff _).1 ((slice.isLimit_map_iff_of_isIso iK (𝟙 C) hp _).1 (hFx ▸ hc)))
  refine exists_extension_sup_range (piece Δ[n] K m 0) (stage_mono _ K _ m.le_succ)
    (stage_succ ∂Δ[n] K m 0).le g (slice.homEquiv G).val fun d y hy ↦ ?_
  have hy' : y ∈ (range (map A'.ι (𝟙 (K ⊗ Δ[0])))).obj d := by rw [← hpre]; exact hy
  obtain ⟨z, rfl⟩ := hy'
  have h := congrArg (fun F ↦ (slice.homEquiv F).val) hG
  simp only [slice.homEquiv_comp_coe] at h
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, h, Equiv.apply_symm_apply]
  rfl

/-- **Extension of prisms over a limit cone.** Let `C` be a quasicategory, and let `n` and `m`
be natural numbers that are not both zero. A map to `C` from the union of `(∂Δ[n] ⋆ K) × Δ[m]`
and `(Δ[n] ⋆ K) × ∂Δ[m]` extends to `(Δ[n] ⋆ K) × Δ[m]` when its restriction to the corner
`({n} ⋆ K) × {m}` is a limit cone. -/
theorem slice.IsLimit.exists_extension_unionProd [C.Quasicategory] {n m : ℕ}
    (hnm : n ≠ 0 ∨ m ≠ 0) (f : (unionProd (range (join.map ∂Δ[n].ι (𝟙 K))) ∂Δ[m] : SSet) ⟶ C)
    {p : K ⟶ C} {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c)
    (hcf : (slice.objEquiv c).val = lastCorner hnm K ≫ f) :
    ∃ g : join Δ[n] K ⊗ Δ[m] ⟶ C, (unionProd _ _).ι ≫ g = f := by
  have key : ∀ i ≤ m + 1, ∃ g : (stage ∂Δ[n] K m i : SSet) ⟶ C,
      Subfunctor.homOfLe (le_stage ∂Δ[n] m i) ≫ g = f := by
    intro i hi
    induction i with
    | zero => exact ⟨Subfunctor.homOfLe (stage_zero ∂Δ[n] K m).le ≫ f, by
        rw [← Category.assoc, Subfunctor.homOfLe_comp_homOfLe]
        exact Category.id_comp f⟩
    | succ i ih =>
      obtain ⟨g, hg⟩ := ih (by omega)
      obtain hi | rfl := Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi)
      · obtain ⟨g', hg'⟩ := exists_extension_stage_succ ∂Δ[n] (j := m - i) (by omega)
          (by omega) g
        exact ⟨g', by rw [← hg, ← hg', ← Category.assoc, Subfunctor.homOfLe_comp_homOfLe]⟩
      · obtain ⟨g', hg'⟩ := exists_extension_stage_last hnm hc g (by rw [hcf, hg])
        exact ⟨g', by rw [← hg, ← hg', ← Category.assoc, Subfunctor.homOfLe_comp_homOfLe]⟩
  obtain ⟨g, hg⟩ := key (m + 1) le_rfl
  refine ⟨(topIso _).inv ≫ Subfunctor.homOfLe (stage_last ∂Δ[n] K m).ge ≫ g, ?_⟩
  have h : (unionProd _ _).ι ≫ (topIso _).inv ≫ Subfunctor.homOfLe (stage_last ∂Δ[n] K m).ge =
      Subfunctor.homOfLe (le_stage ∂Δ[n] m (m + 1)) := by
    rw [← cancel_mono (Subfunctor.ι _)]
    simp
  rw [reassoc_of% h, hg]

end Extension

section Objectwise

open join join.prism

variable {S : SSet.{u}}

/-- A boundary lifting problem against the restriction
`Fun(Δ[n + 1] ⋆ K, C) ⟶ Fun(∂Δ[n + 1] ⋆ K, C)` is an extension problem for a prism. It has a
solution when the cone of the last vertex of `Δ[n + 1]` at the last vertex of `Δ[m]` is a limit
cone. -/
private lemma exists_lift_pre_join_boundary [C.Quasicategory] {n m : ℕ}
    (t : (∂Δ[m] : SSet) ⟶ (ihom (join Δ[n + 1] K)).obj C)
    (b : Δ[m] ⟶ (ihom (join ∂Δ[n + 1] K)).obj C)
    (w : t ≫ (pre (join.map ∂Δ[n + 1].ι (𝟙 K))).app C = ∂Δ[m].ι ≫ b)
    {q : K ⟶ C} {d : (slice q) _⦋0⦌} (hd : slice.IsLimit q d)
    (hdv : (slice.objEquiv d).val =
      join.map (yonedaEquiv.symm (boundary.vertex n (Fin.last (n + 1)))) (𝟙 K) ≫
        ihomObj₀Equiv _ C (b.app _ (stdSimplex.obj₀Equiv.symm (Fin.last m)))) :
    ∃ l, ∂Δ[m].ι ≫ l = t ∧ l ≫ (pre (join.map ∂Δ[n + 1].ι (𝟙 K))).app C = b := by
  let v : Δ[0] ⟶ (∂Δ[n + 1] : SSet) := yonedaEquiv.symm (boundary.vertex n (Fin.last (n + 1)))
  let R := range (join.map ∂Δ[n + 1].ι (𝟙 K))
  let e := toRange (join.map ∂Δ[n + 1].ι (𝟙 K))
  have sq := unionProd.isPushout R ∂Δ[m]
  have hw : R.ι ▷ (∂Δ[m] : SSet) ≫ uncurry t =
      (R : SSet) ◁ ∂Δ[m].ι ≫ inv e ▷ Δ[m] ≫ uncurry b := by
    rw [← cancel_epi (e ▷ (∂Δ[m] : SSet)), ← comp_whiskerRight_assoc, toRange_ι,
      ← uncurry_pre_app, w, uncurry_natural_left, whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]
  have hcorner : lastCorner (Or.inl n.succ_ne_zero) K =
      lift (join.map v (𝟙 K) ≫ e) (const (stdSimplex.obj₀Equiv.symm (Fin.last m))) ≫
        unionProd.ι₂ R ∂Δ[m] := by
    rw [← cancel_mono (unionProd R ∂Δ[m]).ι, lastCorner_ι, Category.assoc, unionProd.ι₂_ι,
      lift_whiskerRight, Category.assoc, toRange_ι, ← join.map_comp, Category.id_comp]
    simp [v, yonedaEquiv_symm_zero]
  obtain ⟨g, hg⟩ := hd.exists_extension_unionProd (Or.inl n.succ_ne_zero) (sq.desc _ _ hw) (by
    rw [hdv, ihomObj₀Equiv_app, hcorner, Category.assoc, sq.inr_desc, lift_whiskerRight_assoc,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, comp_lift_assoc, Category.comp_id,
      comp_const])
  refine ⟨curry g, ?_, ?_⟩
  · rw [← curry_natural_left, ← unionProd.ι₁_ι_assoc, hg, sq.inl_desc, curry_uncurry]
  · rw [curry_pre_app, ← toRange_ι (join.map ∂Δ[n + 1].ι (𝟙 K)), comp_whiskerRight_assoc,
      ← unionProd.ι₂_ι_assoc, hg, sq.inr_desc, ← comp_whiskerRight_assoc, IsIso.hom_inv_id,
      id_whiskerRight, Category.id_comp, curry_uncurry]

/-- **Limits in functor quasicategories are detected objectwise.** Let `C` be a quasicategory and
`p : K ⟶ Fun(S, C)` a diagram. A cone over `p` whose image under evaluation at every vertex `s`
of `S` is a limit cone over `p ≫ evalAt s C` is a limit cone. -/
theorem slice.isLimit_of_forall_evalAt [C.Quasicategory] {p : K ⟶ (ihom S).obj C}
    (c : (slice p) _⦋0⦌)
    (h : ∀ s : S _⦋0⦌, IsLimit (p ≫ evalAt s C)
      ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c)) :
    IsLimit p c := by
  rw [isLimit_iff, isTerminalVertex_iff_last_vertex]
  intro n σ₀ hlast
  let τ₀ := (homEquiv σ₀).val
  let v : Δ[0] ⟶ (∂Δ[n + 1] : SSet) := yonedaEquiv.symm (boundary.vertex n (Fin.last (n + 1)))
  let ρ := (pre (join.map ∂Δ[n + 1].ι (𝟙 K))).app C
  -- The vertices of `Fun(∂Δ[n + 1] ⋆ K, C)` whose restriction to the last cone is a limit cone.
  let P : ((ihom (join ∂Δ[n + 1] K)).obj C) _⦋0⦌ → Prop := fun z ↦
    ∃ (q : K ⟶ C) (d : (slice q) _⦋0⦌), IsLimit q d ∧
      (objEquiv d).val = join.map v (𝟙 K) ≫ ihomObj₀Equiv _ C z
  have hρ (m : ℕ) (t : (∂Δ[m] : SSet) ⟶ (ihom (join Δ[n + 1] K)).obj C)
      (b : Δ[m] ⟶ (ihom (join ∂Δ[n + 1] K)).obj C) (w : t ≫ ρ = ∂Δ[m].ι ≫ b)
      (hb : ∀ z, P (b.app _ z)) : ∃ l, ∂Δ[m].ι ≫ l = t ∧ l ≫ ρ = b := by
    obtain ⟨q, d, hd, hdv⟩ := hb (stdSimplex.obj₀Equiv.symm (Fin.last m))
    exact exists_lift_pre_join_boundary t b w hd hdv
  -- At every vertex of `S`, the last cone of the boundary is a limit cone.
  have hb (s : S _⦋0⦌) : P ((ihomSwapEquiv _ _ _ τ₀).app _ s) := by
    refine ⟨_, _, h s, ?_⟩
    rw [ihomObj₀Equiv_ihomSwapEquiv_app, objEquiv_map_app_coe, join.map_id, Category.id_comp,
      ← hlast, objEquiv_app_coe, Category.assoc]
  obtain ⟨l, -, hl⟩ := exists_lift_of_forall_boundary ρ P hρ (initial.to S) (initial.to _)
    (ihomSwapEquiv _ _ _ τ₀) (initial.hom_ext _ _) hb
  have hτ := comp_ihomSwapEquiv_eq_of_comp_pre (join.map ∂Δ[n + 1].ι (𝟙 K)) (g := τ₀) hl
  have hinr : join.inr _ _ ≫ ihomSwapEquiv _ _ _ l = p := by
    have := (homEquiv σ₀).property
    change join.inr _ _ ≫ τ₀ = p at this
    rwa [← hτ, ← Category.assoc, join.inr_map, Category.id_comp] at this
  refine ⟨homEquiv.symm ⟨ihomSwapEquiv _ _ _ l, hinr⟩, hom_ext ?_⟩
  rw [homEquiv_comp_coe, Equiv.apply_symm_apply]
  exact hτ.symm

/-- Over an empty simplicial set `S`, every cone in `Fun(S, C)` is a limit cone: `Fun(S, C)` is a
point. -/
theorem slice.isLimit_of_not_nonempty (hS : ¬ S.Nonempty) {p : K ⟶ (ihom S).obj C}
    (c : (slice p) _⦋0⦌) : IsLimit p c := by
  have hS' (W : SSet.{u}) : ¬ (S ⊗ W).Nonempty := fun ⟨x⟩ ↦ hS ⟨x.1⟩
  have hT : IsTerminal ((ihom S).obj C) := IsTerminal.ofUniqueHom
    (fun W ↦ curry ((isInitialOfNotNonempty (hS' W)).to C))
    fun W f ↦ uncurry_injective ((isInitialOfNotNonempty (hS' W)).hom_ext _ _)
  exact isLimit_of_isTerminal p hT c

/-- For `S = Δ[0]`, a cone in `Fun(Δ[0], C)` is a limit cone exactly when its value is a limit
cone in `C`: evaluation at the vertex is an isomorphism `Fun(Δ[0], C) ≅ C`. -/
theorem slice.isLimit_map_evalAt_iff_of_stdSimplex_zero {p : K ⟶ (ihom Δ[0]).obj C}
    (x : Δ[0] _⦋0⦌) (c : (slice p) _⦋0⦌) :
    IsLimit (p ≫ evalAt x C) ((map (𝟙 K) (evalAt x C) (Category.id_comp _)).app _ c) ↔
      IsLimit p c := by
  have hx : lift (const x) (snd Δ[0] ((ihom Δ[0]).obj C)) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  have : IsIso (evalAt x C) := ⟨⟨constMaps _ C, by
    rw [evalAt_constMaps, curry_eq_iff, uncurry_id_eq_ev, evalAt_eq, comp_lift_assoc, comp_const,
      Category.comp_id, hx, Category.id_comp], constMaps_evalAt _ x C⟩⟩
  exact isLimit_map_iff_of_isIso _ _ _ c

end Objectwise

end SSet
