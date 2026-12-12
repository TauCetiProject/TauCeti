/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Cancellation of Cartesian edges in a triangle

For a triangle in the source of an inner fibration over a quasicategory, if the
second and long edges are Cartesian, so is the first edge. Dually, if the first
and long edges are coCartesian, so is the second.

To test a Cartesian edge, fix a simplex in the source and consider the relative
coslice map restricting cocones on it to its boundary. The Cartesian property
is precisely the lifting of edges with prescribed target for every such test,
by transposing the defining lifting property on relative slices. More generally
the test map lifts last horns whose final edge projects to a Cartesian edge,
since joining a last horn with a boundary gives a last horn.

Extend the test for the first edge across the triangle. Starting at the prescribed
vertex over the middle vertex, lift the second edge forwards and the long edge
backwards. The resulting last horn lifts by the Cartesian property of the second
edge. Its missing face is the desired lift.

## Main results

* `SSet.Edge.isCartesian_iff_hasLift_coslice`: the relative coslice test for Cartesian edges.
* `SSet.Edge.IsCartesian.of_compStruct_of_isCartesian`: cancellation of Cartesian edges.
* `SSet.Edge.IsCoCartesian.of_compStruct_of_isCoCartesian`: the dual cancellation theorem.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.1.7.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- Transpose a family of lifting problems against relative coslice maps into
a lifting property for the relative slice map at a prescribed diagram. -/
theorem slice.hasLiftingProperty_restrictionMap_of_coslice {A B L K : SSet.{u}}
    (j : A ⟶ B) (i : L ⟶ K) (p : X ⟶ S) (σ : K ⟶ X)
    (H : ∀ (τ : B ⟶ X) ⦃a b⦄ (sq : CommSq a i (coslice.restrictionMap j p τ) b),
      b ≫ pullback.fst _ _ ≫ coslice.π _ = σ → sq.HasLift) :
    HasLiftingProperty j (slice.restrictionMap i p σ) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨b₁, b₂, w, rfl⟩ : ∃ b₁ b₂ w, b = pullback.lift b₁ b₂ w :=
    ⟨b ≫ pullback.fst _ _, b ≫ pullback.snd _ _, by simp [pullback.condition],
      pullback.hom_ext (by simp) (by simp)⟩
  let τ := join.inl B L ≫ (slice.homEquiv b₁).val
  have h₁ := congrArg (fun F ↦ (slice.homEquiv F).val) (sq.w =≫ pullback.fst _ _)
  have h₂ := congrArg (fun F ↦ (slice.homEquiv F).val) (sq.w =≫ pullback.snd _ _)
  have h₃ := congrArg (fun F ↦ (slice.homEquiv F).val) w
  simp only [Category.assoc, slice.restrictionMap_fst, slice.restrictionMap_snd,
    pullback.lift_fst, pullback.lift_snd, slice.homEquiv_comp_map_coe,
    join.map_id, Category.id_comp, Category.comp_id] at h₁ h₂ h₃
  rw [slice.homEquiv_comp_coe] at h₁ h₂
  have ha : join.inl A K ≫ (slice.homEquiv a).val = j ≫ τ := by
    rw [← Category.id_comp (join.inl A K), ← join.inl_map (𝟙 A) i,
      Category.assoc, h₁, join.inl_map_assoc]
  have hc : join.inl B K ≫ (slice.homEquiv b₂).val = τ ≫ p := by
    rw [← Category.id_comp (join.inl B K), ← join.inl_map (𝟙 B) i,
      Category.assoc, ← h₃, ← Category.assoc]
  have sq' : CommSq (coslice.homEquiv.symm ⟨(slice.homEquiv b₁).val, rfl⟩) i
      (coslice.restrictionMap j p τ)
      (pullback.lift (coslice.homEquiv.symm ⟨_, ha⟩) (coslice.homEquiv.symm ⟨_, hc⟩)
        (coslice.hom_ext (by simp [h₂]))) :=
    ⟨pullback.hom_ext (coslice.hom_ext (by simp [h₁])) (coslice.hom_ext (by simp [h₃]))⟩
  have := H τ sq' (by
    simp only [pullback.lift_fst_assoc]
    rw [coslice.comp_π, Equiv.apply_symm_apply]
    exact (slice.homEquiv a).property)
  have h₄ := congrArg (fun F ↦ (coslice.homEquiv F).val) sq'.fac_left
  have h₅ := congrArg (fun F ↦ (coslice.homEquiv F).val) (sq'.fac_right =≫ pullback.fst _ _)
  have h₆ := congrArg (fun F ↦ (coslice.homEquiv F).val) (sq'.fac_right =≫ pullback.snd _ _)
  simp only [Category.assoc, coslice.restrictionMap_fst, coslice.restrictionMap_snd,
    pullback.lift_fst, pullback.lift_snd, coslice.homEquiv_comp_map_coe, join.map_id,
    Category.id_comp, Category.comp_id, Equiv.apply_symm_apply] at h₅ h₆
  simp only [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h₄
  have hl : join.inr B K ≫ (coslice.homEquiv sq'.lift).val = σ := by
    simpa only [join.inr_map_assoc, Category.id_comp] using
      (congrArg (join.inr A K ≫ ·) h₅).trans (slice.homEquiv a).property
  exact ⟨⟨⟨slice.homEquiv.symm ⟨_, hl⟩, slice.hom_ext (by simp [h₅]),
    pullback.hom_ext (slice.hom_ext (by simp [h₄])) (slice.hom_ext (by simp [h₆]))⟩⟩⟩

/-- Lift a relative coslice square if the corresponding square for the pushout-join
lifts with the given diagram at the right end. -/
theorem coslice.hasLift_restrictionMap_of_unionJoin {B K : SSet.{u}}
    (A : B.Subcomplex) (L : K.Subcomplex) (τ : B ⟶ X) {a b}
    (sq : CommSq a L.ι (coslice.restrictionMap A.ι p τ) b)
    (H : ∀ ⦃t d⦄ (w : CommSq t (Subcomplex.unionJoin A L).ι p d),
      join.inr _ _ ≫ Subcomplex.unionJoin.ι₁ A L ≫ t =
        b ≫ pullback.fst _ _ ≫ coslice.π _ → w.HasLift) :
    sq.HasLift := by
  obtain ⟨b₁, b₂, w, rfl⟩ : ∃ b₁ b₂ w, b = pullback.lift b₁ b₂ w :=
    ⟨b ≫ pullback.fst _ _, b ≫ pullback.snd _ _, by simp [pullback.condition],
      pullback.hom_ext (by simp) (by simp)⟩
  have h₁ := congrArg (fun F ↦ (coslice.homEquiv F).val) (sq.w =≫ pullback.fst _ _)
  have h₂ := congrArg (fun F ↦ (coslice.homEquiv F).val) (sq.w =≫ pullback.snd _ _)
  have h₃ := congrArg (fun F ↦ (coslice.homEquiv F).val) w
  simp only [Category.assoc, coslice.restrictionMap_fst, coslice.restrictionMap_snd,
    pullback.lift_fst, pullback.lift_snd, coslice.homEquiv_comp_map_coe,
    join.map_id, Category.id_comp, Category.comp_id] at h₁ h₂ h₃
  rw [coslice.homEquiv_comp_coe] at h₁ h₂
  let P := Subcomplex.unionJoin.isPushout A L
  have sq' : CommSq (P.desc _ _ h₁.symm) (Subcomplex.unionJoin A L).ι p
      (coslice.homEquiv b₂).val :=
    ⟨P.hom_ext (by rw [P.inl_desc_assoc, h₃, Subcomplex.unionJoin.ι₁_ι_assoc])
      (by rw [P.inr_desc_assoc, h₂, Subcomplex.unionJoin.ι₂_ι_assoc])⟩
  have := H sq' (by rw [P.inl_desc, pullback.lift_fst_assoc, coslice.comp_π])
  have hl₁ : join.map A.ι (𝟙 K) ≫ sq'.lift = (coslice.homEquiv b₁).val := by
    rw [← Subcomplex.unionJoin.ι₁_ι, Category.assoc, sq'.fac_left, P.inl_desc]
  have hl₂ : join.map (𝟙 B) L.ι ≫ sq'.lift = (coslice.homEquiv a).val := by
    rw [← Subcomplex.unionJoin.ι₂_ι, Category.assoc, sq'.fac_left, P.inr_desc]
  have hl : join.inl B K ≫ sq'.lift = τ := by
    simpa only [join.inl_map_assoc, Category.id_comp] using
      (congrArg (join.inl B _ ≫ ·) hl₂).trans (coslice.homEquiv a).property
  exact ⟨⟨⟨coslice.homEquiv.symm ⟨_, hl⟩, coslice.hom_ext (by simp [hl₂]),
    pullback.hom_ext (coslice.hom_ext (by simp [hl₁]))
      (coslice.hom_ext (by simp [sq'.fac_right]))⟩⟩⟩

namespace Edge

variable {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}

private lemma lastEdge_unionJoin (n m : ℕ) :
    (Subcomplex.unionJoin ∂Δ[n] Λ[m + 1, Fin.last (m + 1)]).preimage
      (join.stdSimplexIso.{u} n (m + 1)).inv = Λ[n + m + 2, Fin.last (n + m + 2)] := by
  rw [join.preimage_unionJoin_boundary_horn n (by omega)]
  congr 1
  ext
  simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_last]
  omega

private lemma lastEdge_unionJoin_hom (n m : ℕ) :
    yonedaEquiv (yonedaEquiv.symm (stdSimplex.edge (m + 1) (Fin.last m).castSucc
        (Fin.last _) (Fin.le_last _)) ≫ join.inr _ _ ≫
        Subcomplex.unionJoin.ι₁ ∂Δ[n] Λ[m + 1, Fin.last (m + 1)] ≫
        (Subcomplex.isoOfPreimageEq _ (lastEdge_unionJoin.{u} n m)).hom) =
      horn.edge (n + m + 2) (Fin.last _) (Fin.last (n + m + 1)).castSucc (Fin.last _)
        (Fin.le_last _) (by simp) := by
  refine injective_of_mono (Subcomplex.ι.{u} Λ[n + m + 2, Fin.last _] |>.app _) ?_
  rw [← yonedaEquiv_comp, Category.assoc, Category.assoc, Category.assoc,
    Subcomplex.isoOfPreimageEq_hom_ι, Subcomplex.unionJoin.ι₁_ι_assoc, join.inr_map_assoc,
    Category.id_comp]
  refine stdSimplex.ext _ _ fun j ↦ ?_
  rw [stdSimplex.yonedaEquiv_comp_apply, Equiv.apply_symm_apply]
  refine Eq.trans (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n) (m := m + 1) _) ?_
  fin_cases j
  · change Fin.cast _ (Fin.natAdd (n + 1) (Fin.last m).castSucc) =
      (Fin.last (n + m + 1)).castSucc
    ext
    simp
    omega
  · change Fin.cast _ (Fin.natAdd (n + 1) (Fin.last (m + 1))) = Fin.last (n + m + 2)
    ext
    simp
    omega

/-- Relative coslices under a simplex, restricted to its boundary, lift last horns
whose final edge projects to a Cartesian edge. For dimension one the projected edge
is read on the bottom map of the square. -/
theorem IsCartesian.hasLift_horn_last_coslice (hf : f.IsCartesian p) {n m : ℕ}
    (τ : Δ[n] ⟶ X) {a b} (sq : CommSq a Λ[m + 1, Fin.last (m + 1)].ι
      (coslice.restrictionMap ∂Δ[n].ι p τ) b)
    (he : yonedaEquiv.symm (stdSimplex.edge (m + 1) (Fin.last m).castSucc (Fin.last _)
      (Fin.le_last _)) ≫ b ≫ pullback.fst _ _ ≫ coslice.π _ = yonedaEquiv.symm f.edge) :
    sq.HasLift := by
  refine coslice.hasLift_restrictionMap_of_unionJoin _ _ τ sq fun {t d} w h ↦ ?_
  let e := Subcomplex.isoOfPreimageEq _ (lastEdge_unionJoin.{u} n m)
  let r := join.stdSimplexIso.{u} n (m + 1)
  have he' : e.hom ≫ Λ[n + m + 2, Fin.last _].ι =
      (Subcomplex.unionJoin ∂Δ[n] Λ[m + 1, Fin.last _]).ι ≫ r.hom :=
    Subcomplex.isoOfPreimageEq_hom_ι _ _
  obtain ⟨l, hl, hlp⟩ := hf.exists_lift_horn_last (e.inv ≫ t) (by
      rw [← lastEdge_unionJoin_hom, ← yonedaEquiv_comp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, h, he, Equiv.apply_symm_apply, e])
    (r.inv ≫ d) (by
      rw [Category.assoc, w.w, ← cancel_epi e.hom, Iso.hom_inv_id_assoc,
        reassoc_of% he', Iso.hom_inv_id_assoc])
  exact ⟨⟨⟨r.hom ≫ l, by rw [← Category.assoc, ← he', Category.assoc, hl,
    Iso.hom_inv_id_assoc], by rw [Category.assoc, hlp, Iso.hom_inv_id_assoc]⟩⟩⟩

/-- Testing an edge on the relative coslices of all simplices restricted to their
boundaries detects Cartesian edges. Each test only asks for lifts with prescribed target. -/
theorem isCartesian_iff_hasLift_coslice (f : Edge x y) (p : X ⟶ S) :
    f.IsCartesian p ↔ ∀ ⦃n : ℕ⦄ (τ : Δ[n] ⟶ X) ⦃a b⦄
      (sq : CommSq a (stdSimplex.δ 0) (coslice.restrictionMap ∂Δ[n].ι p τ) b),
      b ≫ pullback.fst _ _ ≫ coslice.π _ = yonedaEquiv.symm f.edge → sq.HasLift := by
  constructor
  · intro hf n τ a b sq hb
    let e : Δ[0] ⟶ (Λ[1, 1] : SSet.{u}) := horn.ι 1 0 (by decide)
    have : IsIso e := horn.isIso_ι_one 1 0 (by decide)
    have h : e ≫ Λ[1, 1].ι = stdSimplex.δ 0 := horn.ι_ι _ _ _
    have w : CommSq (inv e ≫ a) Λ[1, 1].ι (coslice.restrictionMap ∂Δ[n].ι p τ) b :=
      ⟨by rw [Category.assoc, sq.w, ← h, Category.assoc, IsIso.inv_hom_id_assoc]⟩
    have hedge : yonedaEquiv.symm (stdSimplex.edge 1 (Fin.last 0).castSucc
        (Fin.last 1) (Fin.le_last _)) = 𝟙 Δ[1] := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext j
      fin_cases j <;> rfl
    have := hf.hasLift_horn_last_coslice (m := 0) τ w (by rw [hedge, Category.id_comp, hb])
    exact ⟨⟨⟨w.lift, by rw [← h, Category.assoc, w.fac_left, IsIso.hom_inv_id_assoc],
      w.fac_right⟩⟩⟩
  · intro H
    rw [isCartesian_iff, rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact slice.hasLiftingProperty_restrictionMap_of_coslice _ _ _ _ (@H n)

end Edge

/-- The inclusion of the initial vertex in the interval is left anodyne. -/
lemma leftAnodyneExtensions.δ_one_one :
    leftAnodyneExtensions (stdSimplex.{u}.δ (1 : Fin 2)) := by
  have := horn.isIso_ι_one 0 1 (by decide)
  rw [← horn.ι_ι 0 1 (by decide), leftAnodyneExtensions.cancel_left_of_respectsIso]
  exact leftAnodyneExtensions.horn_ι (by decide)

/-- The inclusion of the first edge into a triangle is left anodyne. -/
lemma leftAnodyneExtensions.δ_two_two :
    leftAnodyneExtensions (stdSimplex.{u}.δ (2 : Fin 3)) := by
  rw [← horn.ι_ι 1 2 (by decide)]
  exact leftAnodyneExtensions.comp_mem _ _
    (leftAnodyneExtensions.of_isPushout horn₂₁.isPushout leftAnodyneExtensions.δ_one_one)
    (leftAnodyneExtensions.horn_ι (by decide))

namespace Edge

variable [Quasicategory S] [InnerFibration p] {x y z : X _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z}

/-- In a composition triangle over a quasicategory, cancel a Cartesian second edge
from a Cartesian long edge (HTT Proposition 2.4.1.7). -/
theorem IsCartesian.of_compStruct_of_isCartesian (hg : g.IsCartesian p)
    (hh : h.IsCartesian p) (c : CompStruct f g h) : f.IsCartesian p := by
  refine (isCartesian_iff_hasLift_coslice _ _).mpr fun {n} τ {a b} sq hb ↦ ?_
  have := quasicategory_of_innerFibration p
  let q := coslice.restrictionMap ∂Δ[n].ι p τ
  let r := coslice.map (𝟙 _) p (p := ∂Δ[n].ι ≫ τ) (q := ∂Δ[n].ι ≫ τ ≫ p) (by simp)
  let s := coslice.map ∂Δ[n].ι (𝟙 S) (p := τ ≫ p) (q := ∂Δ[n].ι ≫ τ ≫ p) (by simp)
  let π := pullback.fst r s ≫ coslice.π _
  have : LeftFibration (pullback.fst r s) :=
    LeftFibration.of_isPullback (IsPullback.of_hasPullback r s).flip
  have := leftAnodyneExtensions.δ_two_two.hasLiftingProperty π
  -- Extend the test over the whole triangle, then lift its second edge out of the given target.
  have tri : CommSq b (stdSimplex.δ 2) π (yonedaEquiv.symm c.simplex) :=
    ⟨by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂]
      exact hb⟩
  have := leftAnodyneExtensions.δ_one_one.hasLiftingProperty q
  have w : CommSq a (stdSimplex.δ 1) q (stdSimplex.δ 0 ≫ tri.lift) := ⟨by
    rw [sq.w, ← dsimp% stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := 1) (by decide),
      tri.fac_left]⟩
  -- Lift the long edge into that target, then fill the resulting last horn.
  have v : CommSq (stdSimplex.δ 0 ≫ w.lift) (stdSimplex.δ 0) q (stdSimplex.δ 1 ≫ tri.lift) :=
    ⟨by rw [Category.assoc, w.fac_right, dsimp% stdSimplex.δ_comp_δ_self_assoc
      (i := (0 : Fin 2))]⟩
  have := (isCartesian_iff_hasLift_coslice _ _).mp hh τ v (by
    rw [Category.assoc, tri.fac_right, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁])
  let hornMap := horn₂₂.isPushout.desc _ _ v.fac_left
  have u : CommSq hornMap Λ[2, 2].ι q tri.lift := ⟨horn₂₂.isPushout.hom_ext
    (by rw [IsPushout.inl_desc_assoc, v.fac_right, horn.ι_ι_assoc])
    (by rw [IsPushout.inr_desc_assoc, w.fac_right, horn.ι_ι_assoc])⟩
  have hedge : yonedaEquiv.symm (stdSimplex.edge 2 (Fin.last 1).castSucc
      (Fin.last 2) (Fin.le_last _)) = stdSimplex.δ 0 := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext j
    fin_cases j <;> rfl
  have := hg.hasLift_horn_last_coslice (m := 1) τ u (by
    rw [hedge, tri.fac_right, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀])
  refine ⟨⟨⟨stdSimplex.δ 2 ≫ u.lift, ?_, by rw [Category.assoc, u.fac_right, tri.fac_left]⟩⟩⟩
  rw [dsimp% stdSimplex.δ_comp_δ_assoc (i := (0 : Fin 2)) (j := 1) (by decide),
    ← horn.ι_ι_assoc (n := 1) 2 0 (by decide), u.fac_left, IsPushout.inr_desc, w.fac_left]

/-- Dually, cancel a coCartesian first edge from a coCartesian long edge. -/
theorem IsCoCartesian.of_compStruct_of_isCoCartesian (hf : f.IsCoCartesian p)
    (hh : h.IsCoCartesian p) (c : CompStruct f g h) : g.IsCoCartesian p := by
  rw [isCoCartesian_iff_isCartesian_opEquiv] at hf hh ⊢
  exact hf.of_compStruct_of_isCartesian hh (CompStruct.opEquiv c)

end Edge

end SSet
