/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Cube.FaceTriangle
public import TauCeti.KnotTheory.Khovanov.Resolution.AdjoinCircle
public import TauCeti.KnotTheory.Khovanov.Resolution.Reindex
public import TauCeti.KnotTheory.Khovanov.Resolution.ResolveCrossing
public import TauCeti.KnotTheory.Khovanov.Resolution.VertexCancellation
public import TauCeti.KnotTheory.PDCode.ClaspInsertion.Planar
public import TauCeti.KnotTheory.PDCode.ClaspInsertion.ResolveCrossing
public import TauCeti.KnotTheory.PDCode.CrossingInsertion.ResolveCrossing
public import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar
public import TauCeti.KnotTheory.PDCode.Reidemeister.One.ResolveCrossing

/-!
# The unnormalized Khovanov complex under the second Reidemeister move

Let `D` be a PD-code and `C = D.insertClasp p q b hqp hqe` the code obtained by routing the arcs of
`D` ending at `p` and at `q` through a clasp, with first new crossing `(Fin.last n).castSucc` and
second new crossing `Fin.last (n + 1)`. This file shows that, when `C` is planar, its unnormalized
Khovanov complex is homotopy equivalent to a shift of that of `D`, in every quantum degree:
`⟦C⟧ʲ ≃ ⟦D⟧ʲ⁻¹⟦-1⟧`, that is, with the cochain degree and the quantum degree raised by one
(`TauCeti.PDCode.nonempty_homotopyEquiv_khovanovBracket_insertClasp`).

The two new crossings cut the cube of resolutions of `C` into a square of cubes. Write
`E = D.reconnect p q`. The corner where the first crossing has the smoothing `b` and the second one
the smoothing `!b` is `E` together with a circle `O` running between the two crossings; the opposite
corner is `D`; and the two other corners leave the same circles as `E`. At each new crossing, `O` is
merged into another circle, or split off from it. Hence:

* the edges leaving the corner `E ⊔ O` are isomorphisms on the summand where `O` has the label `1`,
  since a birth followed by a merge relabels the circles
  (`TauCeti.PDCode.isIso_comp_resolutionCube_map_of_insertCircle`);
* the edges entering it are isomorphisms onto the summand where `O` has the label `X`, since a
  split followed by a death relabels the circles
  (`TauCeti.PDCode.isIso_resolutionCube_map_comp_of_deleteCircle`).

Exactly one edge of the square at `E ⊔ O` is of each kind. So the two summands cancel against the
two corners `E`, and the corner `D` remains. In which order the edges occur depends on `b`: when
`b = true` the corner `E ⊔ O` lies in the target of the saddles at the second crossing
(`CategoryTheory.NatTrans.nonempty_homotopyEquiv_mappingCone_of_splitting_cubeFaceZeroAt`), and
when `b = false` in their source
(`CategoryTheory.NatTrans.nonempty_homotopyEquiv_mappingCone_of_splitting_cubeFaceOneAt`).

## Main results

* `TauCeti.PDCode.nonempty_homotopyEquiv_khovanovBracket_insertClasp`: the unnormalized Khovanov
  complex under the insertion of a clasp between two arcs.

## References

* M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), §5.3
  (invariance under the second Reidemeister move).
* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*,
  Algebr. Geom. Topol. 2 (2002), §3.5.
-/

public section

noncomputable section

open CategoryTheory Limits Finset PiTensorProduct DualNumber CochainComplex

namespace TauCeti.PDCode

universe u

variable {n : ℕ}

/-! ### The corners of a square of resolutions -/

section Corner

/-- The vertex of the cube of a code with `n + 2` crossings over the vertex `S` of the cube of a
code with `n` crossings, when the crossing `c₂` has the smoothing `t₂` and the crossing numbered
`c₁` among the others has the smoothing `t₁`. -/
private abbrev cornerVertex (c₁ : Fin (n + 1)) (t₁ : Bool) (c₂ : Fin (n + 2)) (t₂ : Bool)
    (S : Finset (Fin n)) : Finset (Fin (n + 2)) :=
  resolveCrossingVertex c₂ t₂ (resolveCrossingVertex c₁ t₁ S)

variable {A : PDCode n} {K : PDCode (n + 1)} {C : PDCode (n + 2)} {c₁ : Fin (n + 1)}
  {c₂ : Fin (n + 2)} {t₁ t₂ : Bool} (EA : A.ResolutionEquiv (K.resolveCrossing c₁ t₁))
  (hEA : EA.crossingEquiv = Equiv.refl _) (EK : K.ResolutionEquiv (C.resolveCrossing c₂ t₂))
  (hEK : EK.crossingEquiv = Equiv.refl _)

/-- The circles of `A` at the vertex `S`, as the circles of `C` at the vertex over `S`. -/
private def cornerCircleEquiv (S : Finset (Fin n)) :
    A.ResolvedCircle (cubeState S) ≃ C.ResolvedCircle (cubeState (cornerVertex c₁ t₁ c₂ t₂ S)) :=
  (EA.smoothingEquiv fun i ↦ by rw [hEA, Equiv.refl_apply]).resolvedCircleCongr.trans <|
    (K.resolveCrossingCubeCircleEquiv c₁ t₁ S).trans <|
    ((EK.smoothingEquiv fun i ↦ by rw [hEK, Equiv.refl_apply]).resolvedCircleCongr.trans
      (C.resolveCrossingCubeCircleEquiv c₂ t₂ (resolveCrossingVertex c₁ t₁ S)))

variable (hA : A.IsPlanar) (hK : K.IsPlanar) (hC : C.IsPlanar) (R : Type u) [CommRing R]
  {j k l : ℤ} (hl : l + (bif t₁ then 0 else 1) = k) (hk : k + (bif t₂ then 0 else 1) = j)

/-- The cube of `A`, as the corner of the cube of `C` where the crossings `c₁` and `c₂` have the
smoothings `t₁` and `t₂`. -/
private def cornerIso : A.resolutionCube hA R l ≅
    (monotone_resolveCrossingVertex c₁ t₁).functor ⋙
      (monotone_resolveCrossingVertex c₂ t₂).functor ⋙ C.resolutionCube hC R j :=
  EA.resolutionCubeNatIso hEA hA (hK.resolveCrossing _ c₁ t₁) R l ≪≫
    K.resolveCrossingCubeIso c₁ t₁ hK (hK.resolveCrossing _ c₁ t₁) R hl ≪≫
      Functor.isoWhiskerLeft _ (EK.resolutionCubeNatIso hEK hK (hC.resolveCrossing _ c₂ t₂) R k ≪≫
        C.resolveCrossingCubeIso c₂ t₂ hC (hC.resolveCrossing _ c₂ t₂) R hk)

@[reassoc]
private theorem cornerIso_hom_app_comp_resolutionCubeι (S : Finset (Fin n)) :
    (cornerIso EA hEA EK hEK hA hK hC R hl hk).hom.app S ≫
        C.resolutionCubeι hC R j (cornerVertex c₁ t₁ c₂ t₂ S) =
      A.resolutionCubeι hA R l S ≫ ModuleCat.ofHom
        (reindex R (fun _ ↦ R[ε]) (cornerCircleEquiv EA hEA EK hEK S)).toLinearMap := by
  have h₂ := C.resolveCrossingCubeIso_hom_app_comp_resolutionCubeι c₂ t₂ hC
    (hC.resolveCrossing _ c₂ t₂) R hk (resolveCrossingVertex c₁ t₁ S)
  have hK₂ := EK.resolutionCubeNatIso_hom_app_comp_resolutionCubeι hEK hK
    (hC.resolveCrossing _ c₂ t₂) R k (resolveCrossingVertex c₁ t₁ S)
    (fun i ↦ by rw [hEK, Equiv.refl_apply])
  have h₁ := K.resolveCrossingCubeIso_hom_app_comp_resolutionCubeι c₁ t₁ hK
    (hK.resolveCrossing _ c₁ t₁) R hl S
  simp only [cornerIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Monotone.functor_obj, Category.assoc]
  rw [h₂, reassoc_of% hK₂, reassoc_of% h₁,
    EA.resolutionCubeNatIso_hom_app_comp_resolutionCubeι_assoc hEA hA
    (hK.resolveCrossing _ c₁ t₁) R l S (fun i ↦ by rw [hEA, Equiv.refl_apply])]
  congr 1
  ext x
  simp [cornerCircleEquiv]

@[reassoc]
private theorem cornerIso_inv_app_comp_resolutionCubeι (S : Finset (Fin n)) :
    (cornerIso EA hEA EK hEK hA hK hC R hl hk).inv.app S ≫ A.resolutionCubeι hA R l S =
      C.resolutionCubeι hC R j (cornerVertex c₁ t₁ c₂ t₂ S) ≫ ModuleCat.ofHom
        (reindex R (fun _ ↦ R[ε]) (cornerCircleEquiv EA hEA EK hEK S).symm).toLinearMap := by
  rw [← cancel_epi ((cornerIso EA hEA EK hEK hA hK hC R hl hk).hom.app S),
    Iso.hom_inv_id_app_assoc, cornerIso_hom_app_comp_resolutionCubeι_assoc]
  ext x
  simp

end Corner

/-! ### The clasp -/

section Clasp

variable (D : PDCode n) {p q : Fin (4 * n)} (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p)

/-- At a state which cuts off the circle between the two crossings of the clasp, two circles pass
through each of them. -/
private theorem card_circlesAt_insertClasp {s : Fin (n + 2) → Bool}
    (h₁ : s (Fin.last n).castSucc = b) (h₂ : s (Fin.last (n + 1)) = !b) {a : Fin (n + 2)}
    (ha : a = (Fin.last n).castSucc ∨ a = Fin.last (n + 1)) :
    #((D.insertClasp p q b hqp hqe).circlesAt s a) = 2 := by
  rw [card_circlesAt_eq_two_iff_stateLoopCount_add_one (t := Function.update s a !(s a)) _
    (fun j hj ↦ by simp [hj]) (by simp), stateLoopCount_insertClasp, stateLoopCount_insertClasp]
  have hne : (Fin.last n).castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
  have hinit : Fin.init (Fin.init (Function.update s a !(s a))) = Fin.init (Fin.init s) := by
    funext i
    have h₁ : i.castSucc.castSucc ≠ (Fin.last n).castSucc := by simp [Fin.ext_iff, i.isLt.ne]
    have h₂ : i.castSucc.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
    rcases ha with rfl | rfl <;> simp [Fin.init, h₁, h₂]
  rw [hinit]
  rcases ha with rfl | rfl <;> cases b <;> simp_all [hne.symm]

/-- The corner of the clasp which cuts off the circle between its two crossings is
`D.reconnect p q` with an adjoined circle. -/
private abbrev claspCircleEquiv (S : Finset (Fin n)) :
    (D.reconnect p q).ResolvedCircle (cubeState S) ⊕ Unit ≃
      (D.insertClasp p q b hqp hqe).ResolvedCircle
        (cubeState (cornerVertex (Fin.last n) b (Fin.last (n + 1)) (!b) S)) :=
  ((D.reconnect p q).adjoinCircleResolvedCircleEquiv (cubeState S)).symm.trans
    (cornerCircleEquiv (ResolutionEquiv.resolveCrossingReidemeisterOneSelf (D.reconnect p q) p b)
      (by simp) (ResolutionEquiv.resolveCrossingInsertClaspNot D b hqp hqe) (by simp) S)

/-- The circle cut off by the corner passes through slot `2` of the first crossing. -/
private theorem claspCircleEquiv_inr (S : Finset (Fin n)) :
    D.claspCircleEquiv b hqp hqe S (.inr ()) =
      .inl ⟦(D.insertClasp p q b hqp hqe).crossing (Fin.last n).castSucc 2⟧ := by
  have hk : (ResolutionEquiv.resolveCrossingReidemeisterOneSelf (D.reconnect p q) p
      b).crossinglessEquiv (Fin.cast (adjoinCircle_crossinglessComponentCount _).symm
        (Fin.last (D.reconnect p q).crossinglessComponentCount)) =
      (Fin.natAdd ((D.reconnect p q).reidemeisterOne p b).crossinglessComponentCount
        ⟨0, by simp [detachedCircleCount_reidemeisterOne_last]⟩).cast
        (((D.reconnect p q).reidemeisterOne p b).resolveCrossing_crossinglessComponentCount
          (Fin.last n) b).symm := by
    ext
    simp
  dsimp only [claspCircleEquiv, cornerCircleEquiv]
  simp only [Equiv.trans_apply, adjoinCircleResolvedCircleEquiv_symm_inr,
    SmoothingEquiv.resolvedCircleCongr_inr, ResolutionEquiv.smoothingEquiv_crossinglessEquiv, hk,
    resolveCrossingCubeCircleEquiv_inr_natAdd]
  have hslot : ((D.reconnect p q).reidemeisterOne p b).halfEdge.symm
      (halfEdgeSuccEquiv n (.inr 2)) = crossingSlotEquiv (n + 1) (Fin.last n, 2) := by
    rw [Equiv.symm_apply_eq, crossingSlotEquiv_succ_last, reidemeisterOne_crossing_last]
  -- The loop of the kink is the detached circle, through slot `2`.
  simpa [hslot] using (D.insertClasp p q b hqp hqe).resolveCrossingCubeCircleEquiv_inl_mk
    (Fin.last (n + 1)) (!b) (resolveCrossingVertex (Fin.last n) b S) (Fin.last n) 2

/-- The circle cut off by the corner passes through both crossings of the clasp. -/
private theorem exists_claspCircleEquiv_inr (S : Finset (Fin n)) {a : Fin (n + 2)}
    (ha : a = (Fin.last n).castSucc ∨ a = Fin.last (n + 1)) :
    ∃ k, D.claspCircleEquiv b hqp hqe S (.inr ()) =
      .inl ⟦(D.insertClasp p q b hqp hqe).crossing a k⟧ := by
  rw [claspCircleEquiv_inr]
  obtain rfl | rfl := ha
  · exact ⟨2, rfl⟩
  · -- One of the two short arcs of the clasp joins the two crossings.
    refine ⟨1, congrArg Sum.inl (Quotient.sound (.rel _ _ (.inl ?_)))⟩
    simp [crossing_apply, crossingSlotEquiv_succ_castSucc]

include hqp hqe in
/-- Cutting along the clasp of a planar code keeps it planar. -/
private theorem isPlanar_reconnect_of_insertClasp (hC : (D.insertClasp p q b hqp hqe).IsPlanar) :
    (D.reconnect p q).IsPlanar := by
  have h := hC.resolveCrossing _ (Fin.last (n + 1)) (!b)
  rwa [resolveCrossing_insertClasp_last_not, isPlanar_relabel, isPlanar_reidemeisterOne] at h

variable (hC : (D.insertClasp p q b hqp hqe).IsPlanar) (R : Type u) [CommRing R] (j : ℤ)

/-- The cube of `D.reconnect p q` with an adjoined circle, as the corner of the cube of the clasp
which cuts off the circle between the two crossings. -/
private def claspCircleIso :
    (D.reconnect p q).adjoinCircle.resolutionCube (((D.reconnect p q).isPlanar_adjoinCircle_iff).2
        (D.isPlanar_reconnect_of_insertClasp b hqp hqe hC)) R (j - 1) ≅
      (monotone_resolveCrossingVertex (Fin.last n) b).functor ⋙
        (monotone_resolveCrossingVertex (Fin.last (n + 1)) (!b)).functor ⋙
          (D.insertClasp p q b hqp hqe).resolutionCube hC R j :=
  cornerIso (k := j - bif b then 1 else 0)
    (ResolutionEquiv.resolveCrossingReidemeisterOneSelf (D.reconnect p q) p b)
    (by simp) (ResolutionEquiv.resolveCrossingInsertClaspNot D b hqp hqe) (by simp) _
    ((isPlanar_reidemeisterOne _ _ _).2 (D.isPlanar_reconnect_of_insertClasp b hqp hqe hC)) hC R
    (by cases b <;> simp) (by cases b <;> simp)

/-- The cube of `D.reconnect p q`, included in the corner cutting off the circle by giving that
circle the label `1`. -/
private abbrev claspBirth :=
  (D.reconnect p q).adjoinCircleCubeInsert (D.isPlanar_reconnect_of_insertClasp b hqp hqe hC) R
    false (j := j - 1) (j' := j - 1 - 1) (by simp)

/-- The coefficient of the label `X` on the circle, as a map from the corner cutting it off to the
cube of `D.reconnect p q`. -/
private abbrev claspDeath :=
  (D.reconnect p q).adjoinCircleCubeDelete (D.isPlanar_reconnect_of_insertClasp b hqp hqe hC) R
    true (j := j - 1) (j' := j - 1 + 1) (by simp [sub_eq_add_neg])

variable {V : Finset (Fin n) ⥤ Finset (Fin (n + 2))} {a : Fin (n + 2)}
  (ha : a = (Fin.last n).castSucc ∨ a = Fin.last (n + 1))

include ha in
/-- Along the edges at a crossing of the clasp which leave the corner cutting off the circle, the
saddles are invertible on the summand where that circle has the label `1`. -/
private theorem isIso_claspBirth_comp
    (haV : ∀ S, a ∉ cornerVertex (Fin.last n) b (Fin.last (n + 1)) (!b) S)
    (hV : ∀ S, insert a (cornerVertex (Fin.last n) b (Fin.last (n + 1)) (!b) S) = V.obj S)
    (τ : (D.reconnect p q).adjoinCircle.resolutionCube _ R (j - 1) ⟶
      V ⋙ (D.insertClasp p q b hqp hqe).resolutionCube hC R j)
    (hτ : ∀ S, ∃ i, τ.app S = (D.claspCircleIso b hqp hqe hC R j).hom.app S ≫
      ((D.insertClasp p q b hqp hqe).resolutionCube hC R j).map i) :
    IsIso (D.claspBirth b hqp hqe hC R j ≫ τ) := by
  have (S : Finset (Fin n)) : IsIso ((D.claspBirth b hqp hqe hC R j ≫ τ).app S) := by
    obtain ⟨i, hi⟩ := hτ S
    rw [NatTrans.comp_app, hi, ← Category.assoc]
    refine isIso_comp_resolutionCube_map_of_insertCircle (haV S) (hV S) i
      (D.claspCircleEquiv b hqp hqe S) (D.exists_claspCircleEquiv_inr b hqp hqe S ha)
      (D.card_circlesAt_insertClasp b hqp hqe ?_ ?_ ha) ?_ _ ?_
    · simp [← Fin.succAbove_last]
    · simp
    · rw [← hV, card_insert_of_notMem (haV S), card_resolveCrossingVertex,
        card_resolveCrossingVertex]
      cases b <;> simp <;> ring
    · rw [Category.assoc, claspCircleIso, cornerIso_hom_app_comp_resolutionCubeι,
        adjoinCircleCubeInsert_app_comp_resolutionCubeι_assoc]
      ext x
      simp [adjoinCircleInsert_apply, claspCircleEquiv, ← reindex_reindex]
  exact NatIso.isIso_of_isIso_app _

include ha in
/-- Along the edges at a crossing of the clasp which enter the corner cutting off the circle, the
saddles are invertible onto the summand where that circle has the label `X`. -/
private theorem isIso_comp_claspDeath (haV : ∀ S, a ∉ V.obj S)
    (hV : ∀ S, insert a (V.obj S) = cornerVertex (Fin.last n) b (Fin.last (n + 1)) (!b) S)
    (τ : V ⋙ (D.insertClasp p q b hqp hqe).resolutionCube hC R j ⟶
      (D.reconnect p q).adjoinCircle.resolutionCube _ R (j - 1))
    (hτ : ∀ S, ∃ i, τ.app S = ((D.insertClasp p q b hqp hqe).resolutionCube hC R j).map i ≫
      (D.claspCircleIso b hqp hqe hC R j).inv.app S) :
    IsIso (τ ≫ D.claspDeath b hqp hqe hC R j) := by
  have (S : Finset (Fin n)) : IsIso ((τ ≫ D.claspDeath b hqp hqe hC R j).app S) := by
    obtain ⟨i, hi⟩ := hτ S
    rw [NatTrans.comp_app, hi, Category.assoc]
    refine isIso_resolutionCube_map_comp_of_deleteCircle (haV S) (hV S) i
      (D.claspCircleEquiv b hqp hqe S) (D.exists_claspCircleEquiv_inr b hqp hqe S ha)
      (D.card_circlesAt_insertClasp b hqp hqe ?_ ?_ ha) ?_ _ ?_
    · simp [← Fin.succAbove_last]
    · simp
    · have hcard := congrArg card (hV S)
      rw [card_insert_of_notMem (haV S), card_resolveCrossingVertex,
        card_resolveCrossingVertex] at hcard
      cases b <;> simp at hcard <;> omega
    · rw [Category.assoc, adjoinCircleCubeDelete_app_comp_resolutionCubeι, claspCircleIso,
        cornerIso_inv_app_comp_resolutionCubeι_assoc]
      ext x
      simp [adjoinCircleDelete_apply, claspCircleEquiv, ← reindex_reindex]
  exact NatIso.isIso_of_isIso_app _

/-- The cube of `D`, as the corner of the cube of the clasp where both crossings are smoothed back
into the two cut arcs. -/
private def claspIso :
    D.resolutionCube hC.of_insertClasp R (j - 1) ≅
      (monotone_resolveCrossingVertex (Fin.last n) (!b)).functor ⋙
        (monotone_resolveCrossingVertex (Fin.last (n + 1)) b).functor ⋙
          (D.insertClasp p q b hqp hqe).resolutionCube hC R j :=
  have hq : q ≠ (D.reconnect p (D.edgePair.val q)).edgePair.val p := by
    rw [D.reconnect_edgePair_val_self (D.edgePair.apply_ne_of_ne_apply hqe)]
    exact (D.edgePair.apply_ne q).symm
  have hD : D = (D.reconnect p (D.edgePair.val q)).reconnect p
      ((D.reconnect p (D.edgePair.val q)).edgePair.val q) := by
    rw [D.reconnect_edgePair_val_edgePair_val_of_ne hqe, reconnect_reconnect_edgePair_val]
  cornerIso (k := j - bif b then 0 else 1)
    ((ResolutionEquiv.ofEq hD).trans (ResolutionEquiv.resolveCrossingInsertCrossingNot
      (D.reconnect p (D.edgePair.val q)) b hqp hq))
    (by simp) (ResolutionEquiv.resolveCrossingInsertClaspSelf D b hqp hqe) (by simp) _
    (by
      have h := hC.resolveCrossing _ (Fin.last (n + 1)) b
      rwa [resolveCrossing_insertClasp_last_self, isPlanar_relabel] at h) hC R
    (by cases b <;> simp) (by cases b <;> simp)

/-- The restrictions of a cube along two functors with the same values are isomorphic, through the
identifications of equal vertices. -/
private def restrictIso {m : ℕ} {H : Finset (Fin m) ⥤ ModuleCat.{u} R}
    (V W : Finset (Fin n) ⥤ Finset (Fin m)) (h : ∀ S, V.obj S = W.obj S) : V ⋙ H ≅ W ⋙ H :=
  Functor.isoWhiskerRight (NatIso.ofComponents fun S ↦ eqToIso (h S)) H

/-- The cone of the saddles at the second crossing when the `A`-smoothing of the first crossing and
the `B`-smoothing of the second one cut off the circle. The corner cutting it off is then the
`0`-face, at the first crossing, of the target of these saddles. -/
private theorem nonempty_homotopyEquiv_mappingCone_insertClasp_true
    (hC : (D.insertClasp p q true hqp hqe).IsPlanar) :
    Nonempty (HomotopyEquiv (mappingCone (NatTrans.cubeComplexMap
      (((D.insertClasp p q true hqp hqe).resolutionCube hC R j).cubeFaceMapAt (Fin.last (n + 1)))))
      (D.resolutionCube hC.of_insertClasp R (j - 1)).cubeComplex) := by
  let H := (D.insertClasp p q true hqp hqe).resolutionCube hC R j
  let e : (D.reconnect p q).adjoinCircle.resolutionCube _ R (j - 1) ≅
      (H.cubeFaceOneAt (Fin.last (n + 1))).cubeFaceZeroAt (Fin.last n) :=
    D.claspCircleIso true hqp hqe hC R j ≪≫ restrictIso R (H := H)
      ((monotone_resolveCrossingVertex (Fin.last n) true).functor ⋙
        (monotone_resolveCrossingVertex (Fin.last (n + 1)) false).functor)
      (((𝟭 _).cubeFaceOneAt (Fin.last (n + 1))).cubeFaceZeroAt (Fin.last n)) (fun S ↦ by simp)
  let e' : D.resolutionCube hC.of_insertClasp R (j - 1) ≅
      (H.cubeFaceZeroAt (Fin.last (n + 1))).cubeFaceOneAt (Fin.last n) :=
    D.claspIso true hqp hqe hC R j ≪≫ restrictIso R (H := H)
      ((monotone_resolveCrossingVertex (Fin.last n) false).functor ⋙
        (monotone_resolveCrossingVertex (Fin.last (n + 1)) true).functor)
      (((𝟭 _).cubeFaceZeroAt (Fin.last (n + 1))).cubeFaceOneAt (Fin.last n)) (fun S ↦ by simp)
  have h₁ : IsIso (D.claspBirth true hqp hqe hC R j ≫ e.hom ≫
      (H.cubeFaceOneAt (Fin.last (n + 1))).cubeFaceMapAt (Fin.last n)) :=
    D.isIso_claspBirth_comp true hqp hqe hC R j (.inl rfl)
      (V := ((𝟭 _).cubeFaceOneAt (Fin.last (n + 1))).cubeFaceOneAt (Fin.last n))
      (fun S ↦ by simp) (fun S ↦ by simp [insert_comm]) _ fun S ↦
        ⟨_, (Category.assoc _ _ _).trans (congrArg _ (by
          simp only [Functor.cubeFaceMapAt_app]
          exact (H.map_comp _ _).symm))⟩
  have h₃ : IsIso ((H.cubeFaceMapAt (Fin.last (n + 1))).cubeFaceZeroAt (Fin.last n) ≫ e.inv ≫
      D.claspDeath true hqp hqe hC R j) := by
    rw [← Category.assoc]
    exact D.isIso_comp_claspDeath true hqp hqe hC R j (.inr rfl)
      (V := ((𝟭 _).cubeFaceZeroAt (Fin.last (n + 1))).cubeFaceZeroAt (Fin.last n))
      (fun S ↦ by simp) (fun S ↦ by simp) _ fun S ↦
        ⟨_, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (by
          simp only [Functor.whiskerLeft_app, Functor.cubeFaceMapAt_app]
          exact (H.map_comp _ _).symm))⟩
  obtain ⟨E⟩ := NatTrans.nonempty_homotopyEquiv_mappingCone_of_splitting_cubeFaceZeroAt
    (H.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n)
    ((D.reconnect p q).adjoinCircleCubeSplitting
      (D.isPlanar_reconnect_of_insertClasp true hqp hqe hC) R (j - 1)) e
  exact ⟨E.trans (HomotopyEquiv.ofIso ((cubeComplexFunctor _ _).mapIso e'.symm))⟩

/-- The cone of the saddles at the second crossing when the `B`-smoothing of the first crossing and
the `A`-smoothing of the second one cut off the circle. The corner cutting it off is then the
`1`-face, at the first crossing, of the source of these saddles. -/
private theorem nonempty_homotopyEquiv_mappingCone_insertClasp_false
    (hC : (D.insertClasp p q false hqp hqe).IsPlanar) :
    Nonempty (HomotopyEquiv (mappingCone (NatTrans.cubeComplexMap
      (((D.insertClasp p q false hqp hqe).resolutionCube hC R j).cubeFaceMapAt (Fin.last (n + 1)))))
      (D.resolutionCube hC.of_insertClasp R (j - 1)).cubeComplex) := by
  let H := (D.insertClasp p q false hqp hqe).resolutionCube hC R j
  let e : (D.reconnect p q).adjoinCircle.resolutionCube _ R (j - 1) ≅
      (H.cubeFaceZeroAt (Fin.last (n + 1))).cubeFaceOneAt (Fin.last n) :=
    D.claspCircleIso false hqp hqe hC R j ≪≫ restrictIso R (H := H)
      ((monotone_resolveCrossingVertex (Fin.last n) false).functor ⋙
        (monotone_resolveCrossingVertex (Fin.last (n + 1)) true).functor)
      (((𝟭 _).cubeFaceZeroAt (Fin.last (n + 1))).cubeFaceOneAt (Fin.last n)) (fun S ↦ by simp)
  let e' : D.resolutionCube hC.of_insertClasp R (j - 1) ≅
      (H.cubeFaceOneAt (Fin.last (n + 1))).cubeFaceZeroAt (Fin.last n) :=
    D.claspIso false hqp hqe hC R j ≪≫ restrictIso R (H := H)
      ((monotone_resolveCrossingVertex (Fin.last n) true).functor ⋙
        (monotone_resolveCrossingVertex (Fin.last (n + 1)) false).functor)
      (((𝟭 _).cubeFaceOneAt (Fin.last (n + 1))).cubeFaceZeroAt (Fin.last n)) (fun S ↦ by simp)
  have h₁ : IsIso (D.claspBirth false hqp hqe hC R j ≫ e.hom ≫
      (H.cubeFaceMapAt (Fin.last (n + 1))).cubeFaceOneAt (Fin.last n)) :=
    D.isIso_claspBirth_comp false hqp hqe hC R j (.inr rfl)
      (V := ((𝟭 _).cubeFaceOneAt (Fin.last (n + 1))).cubeFaceOneAt (Fin.last n))
      (fun S ↦ by simp [(Fin.castSucc_lt_last _).ne']) (fun S ↦ by simp) _ fun S ↦
        ⟨_, (Category.assoc _ _ _).trans (congrArg _ (by
          simp only [Functor.whiskerLeft_app, Functor.cubeFaceMapAt_app]
          exact (H.map_comp _ _).symm))⟩
  have h₃ : IsIso ((H.cubeFaceZeroAt (Fin.last (n + 1))).cubeFaceMapAt (Fin.last n) ≫ e.inv ≫
      D.claspDeath false hqp hqe hC R j) := by
    rw [← Category.assoc]
    exact D.isIso_comp_claspDeath false hqp hqe hC R j (.inl rfl)
      (V := ((𝟭 _).cubeFaceZeroAt (Fin.last (n + 1))).cubeFaceZeroAt (Fin.last n))
      (fun S ↦ by simp) (fun S ↦ by simp) _ fun S ↦
        ⟨_, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (by
          simp only [Functor.cubeFaceMapAt_app]
          exact (H.map_comp _ _).symm))⟩
  obtain ⟨E⟩ := NatTrans.nonempty_homotopyEquiv_mappingCone_of_splitting_cubeFaceOneAt
    (H.cubeFaceMapAt (Fin.last (n + 1))) (Fin.last n)
    ((D.reconnect p q).adjoinCircleCubeSplitting
      (D.isPlanar_reconnect_of_insertClasp false hqp hqe hC) R (j - 1)) e
  exact ⟨E.trans (HomotopyEquiv.ofIso ((cubeComplexFunctor _ _).mapIso e'.symm))⟩

/-- **The unnormalized Khovanov complex under the second Reidemeister move.** Inserting a clasp
between two arcs of a planar code `D`, with a planar result, shifts the unnormalized Khovanov
complex of `D`, up to homotopy equivalence: the cochain degree and the quantum degree both go up by
one. -/
theorem nonempty_homotopyEquiv_khovanovBracket_insertClasp :
    Nonempty (HomotopyEquiv ((D.insertClasp p q b hqp hqe).khovanovBracket hC R j)
      ((D.khovanovBracket hC.of_insertClasp R (j - 1))⟦(-1 : ℤ)⟧)) := by
  rw [khovanovBracket_apply, khovanovBracket_apply]
  cases b
  · exact (D.nonempty_homotopyEquiv_mappingCone_insertClasp_false hqp hqe R j hC).map
      (Functor.cubeComplexHomotopyEquivOfMappingCone _ _)
  · exact (D.nonempty_homotopyEquiv_mappingCone_insertClasp_true hqp hqe R j hC).map
      (Functor.cubeComplexHomotopyEquivOfMappingCone _ _)

end Clasp

end TauCeti.PDCode
