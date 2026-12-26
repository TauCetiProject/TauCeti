/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
public import TauCeti.Algebra.Homology.HomotopyCofiber
public import TauCeti.Algebra.Homology.ShortComplex.Splitting
public import TauCeti.KnotTheory.Khovanov.Resolution.AdjoinCircle
public import TauCeti.KnotTheory.Khovanov.Resolution.Reindex
public import TauCeti.KnotTheory.Khovanov.Resolution.Skein
public import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar
public import TauCeti.KnotTheory.PDCode.Reidemeister.One.ResolveCrossing

/-!
# The unnormalized Khovanov complex under the first Reidemeister move

Let `D` be a planar PD-code and `D' = D.reidemeisterOne h b` the code obtained by inserting a kink
into the arc of `D` ending at the half-edge `h`, with new crossing `c = Fin.last n`. The smoothing
`b` of `c` cuts off the loop of the kink, so the two resolutions of `D'` at `c` are `D` and `D`
with an adjoined crossing-free circle `O` (`TauCeti.PDCode.resolveCrossing_reidemeisterOne_last_not`
and `TauCeti.PDCode.resolveCrossing_reidemeisterOne_last_self`). This file shows that, in every
quantum degree, the unnormalized Khovanov complex `⟦D'⟧` is homotopy equivalent to a shift of
`⟦D⟧`:

* for `b = true`, `⟦D'⟧ʲ ≃ ⟦D⟧ʲ⁺¹`
  (`TauCeti.PDCode.khovanovBracketReidemeisterOneTrueHomotopyEquiv`);
* for `b = false`, `⟦D'⟧ʲ ≃ ⟦D⟧ʲ⁻²⟦-1⟧`, that is, with the cochain degree raised by one
  (`TauCeti.PDCode.khovanovBracketReidemeisterOneFalseHomotopyEquiv`).

The same cancellation applies to an isolated kink `D.adjoinKink b`. Its two faces are
`D.adjoinCircle` and `D.adjoinCircle.adjoinCircle`, so the surviving complex is that of
`D.adjoinCircle`, with the same shifts. This includes diagrams without any crossings.

By the skein mapping cone (`TauCeti.PDCode.khovanovBracketMappingConeIso`), `⟦D'⟧ʲ⟦1⟧` is the
mapping cone of the saddle map `⟦D'_A⟧ʲ ⟶ ⟦D'_B⟧ʲ⁻¹` at `c`. The complex of the resolution with
the loop splits as the direct sum of two copies of the complex of `D`, for the labels `1` and `X`
of the loop (`TauCeti.PDCode.khovanovBracketAdjoinCircleIso`). The loop passes through `c`, so the
saddle merges it into the other circle through the crossing, or splits it off that circle, and is
a relabelling of circles on every other circle.

* For `b = true` the saddle is the merge from the `A`-resolution `D ⊔ O` to `D`. A birth labelled
  `1` followed by this merge relabels the circles, so the saddle is an isomorphism on the summand
  with the loop labelled `1`. By Gaussian elimination
  (`CategoryTheory.ShortComplex.Splitting.ofIsIsoInlComp`) the saddle is a split epimorphism whose
  kernel is the summand with the loop labelled `X`, and its mapping cone is that summand shifted by
  one (`CategoryTheory.ShortComplex.Splitting.mappingConeGHomotopyEquiv`).
* For `b = false` the saddle is the split from `D` to the `B`-resolution `D ⊔ O`. This split
  followed by the death of the loop, reading off the coefficient of `X`, relabels the circles. By
  Gaussian elimination (`CategoryTheory.ShortComplex.Splitting.ofIsIsoCompSnd`) the saddle is a
  split monomorphism whose cokernel is the summand with the loop labelled `1`, and its mapping cone
  is that summand (`CategoryTheory.ShortComplex.Splitting.homotopyCofiberHomotopyEquiv`).

The splittings are constructed on the cubes of resolutions and carried to the complexes by the
additive totalization functor. The identifications of the cubes of the resolutions of `D'` with
those of `D` and `D ⊔ O` keep the crossings
(`TauCeti.PDCode.ResolutionEquiv.resolutionCubeNatIso`). The combinatorial input is that the
saddle correspondence at `c`, restricted to the circles of `D`, is injective, since the loop of the
kink passes through `c` and two circles pass through `c` on the face where it is cut off.

## Main definitions

* `TauCeti.PDCode.khovanovBracketReidemeisterOneTrueHomotopyEquiv`: `⟦D.reidemeisterOne h true⟧ʲ`
  is homotopy equivalent to `⟦D⟧ʲ⁺¹`.
* `TauCeti.PDCode.khovanovBracketReidemeisterOneFalseHomotopyEquiv`:
  `⟦D.reidemeisterOne h false⟧ʲ` is homotopy equivalent to `⟦D⟧ʲ⁻²⟦-1⟧`.

* `TauCeti.PDCode.khovanovBracketAdjoinKinkTrueHomotopyEquiv` and
  `TauCeti.PDCode.khovanovBracketAdjoinKinkFalseHomotopyEquiv`: the corresponding cancellation
  for an isolated kink adjoined to `D`, with surviving diagram `D.adjoinCircle`.

## References

* M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), §§5.1–5.2
  (invariance under the first Reidemeister move).
* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*,
  Algebr. Geom. Topol. 2 (2002), §3.5.
* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications 16 (2007),
  243--255, Lemma 4.2 (Gaussian elimination).
-/

public section

noncomputable section

open CategoryTheory Limits Finset PiTensorProduct DualNumber CochainComplex

namespace TauCeti.PDCode

universe u

/-- The two resolutions and their crossing orders, shared by arc and isolated kinks. -/
private structure KinkFaces {n : ℕ} (D : PDCode n) where
  code : Bool → PDCode (n + 1)
  planar : ∀ b, D.IsPlanar → (code b).IsPlanar
  notEquiv : ∀ b, D.ResolutionEquiv ((code b).resolveCrossing (Fin.last n) (!b))
  selfEquiv : ∀ b, D.adjoinCircle.ResolutionEquiv ((code b).resolveCrossing (Fin.last n) b)
  not_crossing : ∀ b, (notEquiv b).crossingEquiv = Equiv.refl _
  self_crossing : ∀ b, (selfEquiv b).crossingEquiv = Equiv.refl _

attribute [local simp] KinkFaces.not_crossing KinkFaces.self_crossing

variable {n : ℕ} (D : PDCode n)

/-! ### The circles of the two faces of the kink -/

/-- The circles of `D` smoothed at the vertex `S`, together with the loop of the kink, as the
circles of the kink diagram at the vertex over `S` on the face `b`, where the smoothing of the new
crossing cuts off the loop. -/
private def kinkLoopCircleEquiv (A : KinkFaces D) (b : Bool) (S : Finset (Fin n)) :
    D.ResolvedCircle (cubeState S) ⊕ Unit ≃
      (A.code b).ResolvedCircle
        (cubeState (resolveCrossingVertex (Fin.last n) b S)) :=
  (D.adjoinCircleResolvedCircleEquiv (cubeState S)).symm.trans
    ((((A.selfEquiv b).smoothingEquiv
      (fun i ↦ by simp)).resolvedCircleCongr).trans
      ((A.code b).resolveCrossingCubeCircleEquiv (Fin.last n) b S))

/-- The circles of `D` smoothed at the vertex `S`, as the circles of the kink diagram at the vertex
over `S` on the face `!b`, where the smoothing of the new crossing runs along the kink. -/
private def kinkCircleEquiv (A : KinkFaces D) (b : Bool) (S : Finset (Fin n)) :
    D.ResolvedCircle (cubeState S) ≃
      (A.code b).ResolvedCircle
        (cubeState (resolveCrossingVertex (Fin.last n) (!b) S)) :=
  (((A.notEquiv b).smoothingEquiv fun i ↦ by
      simp).resolvedCircleCongr).trans
    ((A.code b).resolveCrossingCubeCircleEquiv (Fin.last n) (!b) S)

/-- The extra loop meets the new crossing. -/
private def KinkFaces.loopAt (A : KinkFaces D) : Prop :=
  ∀ b S, D.kinkLoopCircleEquiv A b S (.inr ()) =
      .inl ⟦(A.code b).crossing (Fin.last n) 0⟧ ∨
    D.kinkLoopCircleEquiv A b S (.inr ()) =
      .inl ⟦(A.code b).crossing (Fin.last n) 2⟧

/-- On the face `b`, where the loop of the kink is cut off, two circles pass through the new
crossing: the loop and the other circle meeting the new crossing. -/
private theorem card_circlesAt_kink (A : KinkFaces D) (b : Bool) (S : Finset (Fin n)) :
    #((A.code b).circlesAt (cubeState (resolveCrossingVertex (Fin.last n) b S))
      (Fin.last n)) = 2 := by
  have hloop := (A.code b).stateLoopCount_add_card_circlesAt
    (cubeState_resolveCrossingVertex_of_ne (Fin.last n) b S (!b))
  have h₁ := Fintype.card_congr (D.kinkLoopCircleEquiv A b S)
  have h₂ := Fintype.card_congr (D.kinkCircleEquiv A b S)
  have e : Fintype.card (D.ResolvedCircle (cubeState S) ⊕ Unit) =
      D.stateLoopCount (cubeState S) + 1 := by
    rw [Fintype.card_sum, card_resolvedCircle, Fintype.card_unit]
  rw [e, card_resolvedCircle] at h₁
  rw [card_resolvedCircle, card_resolvedCircle] at h₂
  have := (A.code b).card_circlesAt_le_two
    (cubeState (resolveCrossingVertex (Fin.last n) b S)) (Fin.last n)
  have := ((A.code b).circlesAt_nonempty
    (cubeState (resolveCrossingVertex (Fin.last n) (!b) S)) (Fin.last n)).card_pos
  omega

/-- The saddle correspondence at the new crossing, from the face `b` to the face `!b`, is
injective on the circles of `D`: it only merges the extra loop into the other circle
through that crossing. -/
private theorem injective_saddleResolvedCircleMap_kinkLoopCircleEquiv_inl (A : KinkFaces D)
    (hloop : KinkFaces.loopAt D A) (b : Bool) (S : Finset (Fin n))
    (hst : ∀ j, j ≠ Fin.last n → cubeState (resolveCrossingVertex (Fin.last n) b S) j =
      cubeState (resolveCrossingVertex (Fin.last n) (!b) S) j)
    (ht : #((A.code b).circlesAt
      (cubeState (resolveCrossingVertex (Fin.last n) (!b) S)) (Fin.last n)) = 1) :
    Function.Injective ((A.code b).saddleResolvedCircleMap hst ht ∘
      D.kinkLoopCircleEquiv A b S ∘ Sum.inl) := by
  intro x y hxy
  set e := D.kinkLoopCircleEquiv A b S
  refine Sum.inl_injective (e.injective ?_)
  rcases ((A.code b).saddleResolvedCircleMap_eq_iff hst ht _ _).1 hxy with
    hxy | ⟨hx, hy⟩
  · exact hxy
  have hox : e (.inl x) ≠ e (.inr ()) := e.injective.ne Sum.inl_ne_inr
  have hoy : e (.inl y) ≠ e (.inr ()) := e.injective.ne Sum.inl_ne_inr
  rcases hloop b S with ho | ho <;> rw [ho] at hox hoy <;>
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    first | exact absurd hx hox | exact absurd hy hoy | exact hx.trans hy.symm

/-- The circles of `D` at `S`, carried across the saddle at the new crossing and back. -/
private def kinkSaddleCircleMap (A : KinkFaces D) (b : Bool) (S : Finset (Fin n))
    (hst : ∀ j, j ≠ Fin.last n → cubeState (resolveCrossingVertex (Fin.last n) b S) j =
      cubeState (resolveCrossingVertex (Fin.last n) (!b) S) j)
    (ht : #((A.code b).circlesAt
      (cubeState (resolveCrossingVertex (Fin.last n) (!b) S)) (Fin.last n)) = 1) :
    D.ResolvedCircle (cubeState S) → D.ResolvedCircle (cubeState S) :=
  (D.kinkCircleEquiv A b S).symm ∘ (A.code b).saddleResolvedCircleMap hst ht ∘
    D.kinkLoopCircleEquiv A b S ∘ Sum.inl

private theorem bijective_kinkSaddleCircleMap (A : KinkFaces D)
    (hloop : KinkFaces.loopAt D A) (b : Bool) (S : Finset (Fin n))
    (hst : ∀ j, j ≠ Fin.last n → cubeState (resolveCrossingVertex (Fin.last n) b S) j =
      cubeState (resolveCrossingVertex (Fin.last n) (!b) S) j)
    (ht : #((A.code b).circlesAt
      (cubeState (resolveCrossingVertex (Fin.last n) (!b) S)) (Fin.last n)) = 1) :
    Function.Bijective (D.kinkSaddleCircleMap A b S hst ht) :=
  Finite.injective_iff_bijective.1 <| (D.kinkCircleEquiv A b S).symm.injective.comp
    (D.injective_saddleResolvedCircleMap_kinkLoopCircleEquiv_inl A hloop b S hst ht)

/-! ### The resolution of the kink which cuts off the loop -/

section Kink

/-- On the face `!b`, where the smoothing of the new crossing runs along the kink, one circle
passes through the new crossing. -/
private theorem card_circlesAt_kinkNot (A : KinkFaces D) (b : Bool) (S : Finset (Fin n)) :
    #((A.code b).circlesAt (cubeState (resolveCrossingVertex (Fin.last n) (!b) S))
      (Fin.last n)) = 1 :=
  (A.code b).card_circlesAt_eq_one_of_card_circlesAt_eq_two
    (cubeState_resolveCrossingVertex_of_ne (Fin.last n) b S (!b))
    (cubeState_resolveCrossingVertex_self_ne (Fin.last n) b S) (D.card_circlesAt_kink A b S)

/-- The cube of the surviving diagram as the cube of the face `!b` of `A.code b`. -/
private def kinkNotIso (A : KinkFaces D) (b : Bool)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (k : ℤ) :
    D.resolutionCube hD R k ≅
      ((A.code b).resolveCrossing (Fin.last n) (!b)).resolutionCube
        ((A.planar b hD).resolveCrossing _ _ (!b)) R k :=
  (A.notEquiv b).resolutionCubeNatIso (by simp) hD _ R k

/-- The cube of `D` with an adjoined circle as the cube of the resolution `b` of the kink
`A.code b`, which cuts off the loop. -/
private def kinkSelfIso (A : KinkFaces D) (b : Bool)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (k : ℤ) :
    D.adjoinCircle.resolutionCube ((isPlanar_adjoinCircle_iff D).2 hD) R k ≅
      ((A.code b).resolveCrossing (Fin.last n) b).resolutionCube
        ((A.planar b hD).resolveCrossing _ _ b) R k :=
  (A.selfEquiv b).resolutionCubeNatIso (by simp) _ _
    R k

/-- The cube of the resolution `b` of the kink `A.code b`, which cuts off the loop, is
the biproduct of two copies of the cube of `D`, for the labels `1` and `X` of the loop: the
biproduct decomposition of the cube of `D.adjoinCircle`, transported along `kinkSelfIso`.
It is reducible so that its point is reducibly the target of the saddle map of the kink when
`b = false`, which instance search needs for the invertibility of the saddle followed by `snd`. -/
@[reducible] private def kinkBicone (A : KinkFaces D) (b : Bool)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] {k k₀ k₁ : ℤ} (h₀ : k = k₀ + 1) (h₁ : k = k₁ - 1) :
    BinaryBicone (D.resolutionCube hD R k₀) (D.resolutionCube hD R k₁) where
  pt := ((A.code b).resolveCrossing (Fin.last n) b).resolutionCube
    ((A.planar b hD).resolveCrossing _ _ b) R k
  fst := (D.kinkSelfIso A b hD R k).inv ≫ D.adjoinCircleCubeDelete hD R false (by simpa using h₀)
  snd := (D.kinkSelfIso A b hD R k).inv ≫
    D.adjoinCircleCubeDelete hD R true (by simpa [← sub_eq_add_neg] using h₁)
  inl := D.adjoinCircleCubeInsert hD R false (by simpa using h₀) ≫ (D.kinkSelfIso A b hD R k).hom
  inr := D.adjoinCircleCubeInsert hD R true (by simpa [← sub_eq_add_neg] using h₁) ≫
    (D.kinkSelfIso A b hD R k).hom
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp

private theorem kinkBicone_total (A : KinkFaces D) (b : Bool)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] {k k₀ k₁ : ℤ} (h₀ : k = k₀ + 1) (h₁ : k = k₁ - 1) :
    (D.kinkBicone A b hD R h₀ h₁).fst ≫ (D.kinkBicone A b hD R h₀ h₁).inl +
      (D.kinkBicone A b hD R h₀ h₁).snd ≫ (D.kinkBicone A b hD R h₀ h₁).inr = 𝟙 _ := by
  have key := (D.kinkSelfIso A b hD R k).inv ≫=
    D.adjoinCircleCubeDelete_comp_adjoinCircleCubeInsert_add hD R h₀ h₁ =≫
      (D.kinkSelfIso A b hD R k).hom
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
    Iso.inv_hom_id] at key
  -- Unfolded, the goal is `key` up to the proofs of the degree equations.
  simp only [kinkBicone, Category.assoc]
  exact key

end Kink

/-! ### The merge at a kink whose `A`-smoothing cuts off the loop -/

section Merge

/-- The saddle at the kink, restricted to the summand with the loop labelled `1` and read on the
cube of `D`. -/
private def kinkMergeTrue (A : KinkFaces D)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    D.resolutionCube hD R (j - 1) ⟶ D.resolutionCube hD R (j - 1) :=
  D.adjoinCircleCubeInsert hD R false (j := j) (j' := j - 1) (by simp) ≫
    (D.kinkSelfIso A true hD R j).hom ≫
      (A.code true).resolveCrossingSaddle (Fin.last n)
        (A.planar true hD) R j ≫ (D.kinkNotIso A true hD R (j - 1)).inv

private theorem kinkMergeTrue_app_comp_resolutionCubeι (A : KinkFaces D)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) (S : Finset (Fin n)) :
    (D.kinkMergeTrue A hD R j).app S ≫ D.resolutionCubeι hD R (j - 1) S =
      D.resolutionCubeι hD R (j - 1) S ≫ ModuleCat.ofHom
        (fiberwiseMul (A := fun _ ↦ R[ε]) (D.kinkSaddleCircleMap A true S
          (cubeState_resolveCrossingVertex_of_ne (Fin.last n) true S false)
          (D.card_circlesAt_kinkNot A true S))).toLinearMap := by
  have hs := D.card_circlesAt_kink A true S
  -- The saddle lands in the resolution `false`, which `kinkNotIso` writes as `!true`.
  have hsad : ((A.code true).resolveCrossingSaddle (Fin.last n)
      (A.planar true hD) R j).app S ≫
        ((A.code true).resolveCrossing (Fin.last n) (!true)).resolutionCubeι
          ((A.planar true hD).resolveCrossing _ _ (!true)) R (j - 1) S ≫
          ModuleCat.ofHom (reindex R (fun _ ↦ R[ε])
            ((A.code true).resolveCrossingCubeCircleEquiv (Fin.last n) (!true)
              S)).toLinearMap = _ :=
    (A.code true).resolveCrossingSaddle_app_comp_resolutionCubeι
      (Fin.last n) (A.planar true hD) R j S
      (cubeState_resolveCrossingVertex_of_ne (Fin.last n) true S false)
      (cubeState_resolveCrossingVertex_self_ne (Fin.last n) true S) (Or.inl hs)
  rw [resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ hs, resolutionMergeMap_def] at hsad
  unfold kinkMergeTrue
  simp only [NatTrans.comp_app, Category.assoc]
  rw [kinkNotIso, ResolutionEquiv.resolutionCubeNatIso_inv_app_comp_resolutionCubeι _ _ _ _ _ _
    _ (by simp), Khovanov.ofHom_reindex_eq_comp
      ((A.code true).resolveCrossingCubeCircleEquiv (Fin.last n) (!true) S)]
  rw [reassoc_of% hsad, kinkSelfIso,
    ResolutionEquiv.resolutionCubeNatIso_hom_app_comp_resolutionCubeι_assoc _ _ _ _ _ _ _
      (by simp), adjoinCircleCubeInsert_app_comp_resolutionCubeι_assoc]
  congr 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]
  rw [kinkSaddleCircleMap, ← Khovanov.reindex_fiberwiseMul_reindex_insertCircle]
  simp [kinkCircleEquiv, kinkLoopCircleEquiv, adjoinCircleInsert_apply, ← reindex_reindex]

private theorem isIso_kinkMergeTrue (A : KinkFaces D) (hloop : KinkFaces.loopAt D A)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) : IsIso (D.kinkMergeTrue A hD R j) :=
  isIso_of_app_comp_resolutionCubeι _
    (fun S ↦ Equiv.ofBijective _ (D.bijective_kinkSaddleCircleMap A hloop true S
      (cubeState_resolveCrossingVertex_of_ne (Fin.last n) true S false)
      (D.card_circlesAt_kinkNot A true S)))
    fun S ↦ by
      rw [kinkMergeTrue_app_comp_resolutionCubeι, ← toLinearMap_fiberwiseMul_equiv]

/-- On the summand with the loop labelled `1`, the saddle at the kink is `kinkMergeTrue`. -/
private theorem kinkBicone_inl_comp_resolveCrossingSaddle_true (A : KinkFaces D)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    (D.kinkBicone A true hD R (sub_add_cancel j 1).symm (add_sub_cancel_right j 1).symm).inl ≫
        (A.code true).resolveCrossingSaddle (Fin.last n)
          (A.planar true hD) R j =
      D.kinkMergeTrue A hD R j ≫ (D.kinkNotIso A true hD R (j - 1)).hom := by
  simp [kinkBicone, kinkMergeTrue]

private theorem isIso_kinkBicone_inl_comp_resolveCrossingSaddle_true (A : KinkFaces D)
    (hloop : KinkFaces.loopAt D A)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    IsIso ((D.kinkBicone A true hD R (sub_add_cancel j 1).symm
        (add_sub_cancel_right j 1).symm).inl ≫
      (A.code true).resolveCrossingSaddle (Fin.last n)
        (A.planar true hD) R j) := by
  let := D.isIso_kinkMergeTrue A hloop hD R j
  rw [kinkBicone_inl_comp_resolveCrossingSaddle_true]
  infer_instance

/-- The skein sequence at the kink, split at the cube level by the summand with the loop
labelled `1`. -/
private def kinkSplittingTrue (A : KinkFaces D) (hloop : KinkFaces.loopAt D A)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :=
  letI := D.isIso_kinkBicone_inl_comp_resolveCrossingSaddle_true A hloop hD R j
  ShortComplex.Splitting.ofIsIsoInlComp
    (D.kinkBicone A true hD R (sub_add_cancel j 1).symm (add_sub_cancel_right j 1).symm)
    (D.kinkBicone_total A true hD R _ _)
    ((A.code true).resolveCrossingSaddle (Fin.last n)
      (A.planar true hD) R j)

/-- If the `A`-smoothing cuts off the loop, the bracket in quantum degree `j` is homotopy
equivalent to the surviving bracket in quantum degree `j + 1`. -/
private def khovanovBracketKinkTrueHomotopyEquiv (A : KinkFaces D) (hloop : KinkFaces.loopAt D A)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    HomotopyEquiv
      ((A.code true).khovanovBracket (A.planar true hD) R j)
      (D.khovanovBracket hD R (j + 1)) :=
  let e : HomotopyEquiv
      (((A.code true).khovanovBracket (A.planar true hD) R
        j)⟦(1 : ℤ)⟧) ((D.khovanovBracket hD R (j + 1))⟦(1 : ℤ)⟧) :=
    (HomotopyEquiv.ofIso ((A.code true).khovanovBracketMappingConeIso (Fin.last n)
      _ R j).symm).trans
      (((D.kinkSplittingTrue A hloop hD R j).map (cubeComplexFunctor (ModuleCat.{u} R) (Fin n))
        ).mappingConeGHomotopyEquiv.trans (HomotopyEquiv.ofIso
          ((CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso
            (eqToIso (D.khovanovBracket_apply hD R (j + 1)).symm))))
  (HomotopyEquiv.ofIso ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)).app _).symm).trans
    ((e.shift (-1)).trans
      (HomotopyEquiv.ofIso ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)).app _)))

end Merge

/-! ### The split at a kink whose `B`-smoothing cuts off the loop -/

private theorem sub_one_eq_sub_two_add_one (j : ℤ) : j - 1 = j - 2 + 1 := by
  ring

section Split

/-- The saddle at the kink, followed by the coefficient of the label `X` on the loop, read on the
cube of `D`. -/
private def kinkSplitFalse (A : KinkFaces D)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    D.resolutionCube hD R j ⟶ D.resolutionCube hD R j :=
  (D.kinkNotIso A false hD R j).hom ≫
    (A.code false).resolveCrossingSaddle (Fin.last n)
      (A.planar false hD) R j ≫
      (D.kinkSelfIso A false hD R (j - 1)).inv ≫
        D.adjoinCircleCubeDelete hD R true (j := j - 1) (j' := j) (by simp [sub_eq_add_neg])

private theorem kinkSplitFalse_app_comp_resolutionCubeι (A : KinkFaces D)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) (S : Finset (Fin n)) :
    (D.kinkSplitFalse A hD R j).app S ≫ D.resolutionCubeι hD R j S =
      D.resolutionCubeι hD R j S ≫ ModuleCat.ofHom
        (Khovanov.fiberwiseSplit (D.kinkSaddleCircleMap A false S
          (cubeState_resolveCrossingVertex_of_ne (Fin.last n) false S true)
          (D.card_circlesAt_kinkNot A false S))) := by
  have hs := D.card_circlesAt_kink A false S
  -- The saddle starts from the resolution `true`, which `kinkNotIso` writes as `!false`.
  have hsad : _ =
      ((A.code false).resolveCrossing (Fin.last n) (!false)).resolutionCubeι
          ((A.planar false hD).resolveCrossing _ _ (!false)) R j S ≫
        ModuleCat.ofHom (reindex R (fun _ ↦ R[ε])
          ((A.code false).resolveCrossingCubeCircleEquiv (Fin.last n) (!false)
            S)).toLinearMap ≫
          ModuleCat.ofHom ((A.code false).resolutionEdgeMap _ _ _ R) :=
    (A.code false).resolveCrossingSaddle_app_comp_resolutionCubeι
      (Fin.last n) (A.planar false hD) R j S
      (cubeState_resolveCrossingVertex_of_ne (Fin.last n) true S false)
      (cubeState_resolveCrossingVertex_self_ne (Fin.last n) true S) (Or.inr hs)
  rw [resolutionEdgeMap_eq_resolutionSplitMap _ _ _ _ _ hs, resolutionSplitMap_def] at hsad
  unfold kinkSplitFalse
  simp only [NatTrans.comp_app, Category.assoc]
  rw [adjoinCircleCubeDelete_app_comp_resolutionCubeι, kinkSelfIso,
    ResolutionEquiv.resolutionCubeNatIso_inv_app_comp_resolutionCubeι_assoc _ _ _ _ _ _ _
      (by simp), Khovanov.ofHom_reindex_eq_comp
      ((A.code false).resolveCrossingCubeCircleEquiv (Fin.last n) false S),
    Category.assoc, reassoc_of% hsad, kinkNotIso,
    ResolutionEquiv.resolutionCubeNatIso_hom_app_comp_resolutionCubeι_assoc _ _ _ _ _ _ _
      (by simp)]
  congr 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
  rw [kinkSaddleCircleMap, ← Khovanov.deleteCircle_reindex_fiberwiseSplit_reindex]
  simp [kinkCircleEquiv, kinkLoopCircleEquiv, adjoinCircleDelete_apply, ← reindex_reindex]

private theorem isIso_kinkSplitFalse (A : KinkFaces D) (hloop : KinkFaces.loopAt D A)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) : IsIso (D.kinkSplitFalse A hD R j) :=
  isIso_of_app_comp_resolutionCubeι _
    (fun S ↦ (Equiv.ofBijective _ (D.bijective_kinkSaddleCircleMap A hloop false S
      (cubeState_resolveCrossingVertex_of_ne (Fin.last n) false S true)
      (D.card_circlesAt_kinkNot A false S))).symm)
    fun S ↦ by
      rw [kinkSplitFalse_app_comp_resolutionCubeι, ← Khovanov.fiberwiseSplit_equiv]

/-- On the summand with the loop labelled `X`, the saddle at the kink is `kinkSplitFalse`. -/
private theorem kinkNotIso_hom_comp_resolveCrossingSaddle_comp_kinkBicone_snd (A : KinkFaces D)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    (D.kinkNotIso A false hD R j).hom ≫
        (A.code false).resolveCrossingSaddle (Fin.last n)
          (A.planar false hD) R j ≫
            (D.kinkBicone A false hD R (sub_one_eq_sub_two_add_one j) rfl).snd =
      D.kinkSplitFalse A hD R j := by
  simp [kinkSplitFalse]

private theorem isIso_resolveCrossingSaddle_comp_kinkBicone_snd_false (A : KinkFaces D)
    (hloop : KinkFaces.loopAt D A)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    IsIso ((A.code false).resolveCrossingSaddle (Fin.last n)
      (A.planar false hD) R j ≫
        (D.kinkBicone A false hD R (sub_one_eq_sub_two_add_one j) rfl).snd) := by
  let := D.isIso_kinkSplitFalse A hloop hD R j
  have : IsIso ((D.kinkNotIso A false hD R j).hom ≫
      (A.code false).resolveCrossingSaddle (Fin.last n)
        (A.planar false hD) R j ≫
          (D.kinkBicone A false hD R (sub_one_eq_sub_two_add_one j) rfl).snd) := by
    rw [kinkNotIso_hom_comp_resolveCrossingSaddle_comp_kinkBicone_snd]
    infer_instance
  exact IsIso.of_isIso_comp_left (D.kinkNotIso A false hD R j).hom _

/-- The skein sequence at the kink, split at the cube level by the summand with the loop
labelled `X`. -/
private def kinkSplittingFalse (A : KinkFaces D) (hloop : KinkFaces.loopAt D A)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :=
  letI := D.isIso_resolveCrossingSaddle_comp_kinkBicone_snd_false A hloop hD R j
  ShortComplex.Splitting.ofIsIsoCompSnd
    (D.kinkBicone A false hD R (sub_one_eq_sub_two_add_one j) rfl)
    (D.kinkBicone_total A false hD R _ _)
    ((A.code false).resolveCrossingSaddle (Fin.last n)
      (A.planar false hD) R j)

/-- If the `B`-smoothing cuts off the loop, the bracket in quantum degree `j` is homotopy
equivalent to the surviving bracket in quantum degree `j - 2`, with native shift `-1`. -/
private def khovanovBracketKinkFalseHomotopyEquiv (A : KinkFaces D) (hloop : KinkFaces.loopAt D A)
    (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) :
    HomotopyEquiv
      ((A.code false).khovanovBracket (A.planar false hD) R j)
      ((D.khovanovBracket hD R (j - 2))⟦(-1 : ℤ)⟧) :=
  let e : HomotopyEquiv
      (((A.code false).khovanovBracket (A.planar false hD) R
        j)⟦(1 : ℤ)⟧) (D.khovanovBracket hD R (j - 2)) :=
    (HomotopyEquiv.ofIso ((A.code false).khovanovBracketMappingConeIso (Fin.last n)
      _ R j).symm).trans
      ((((D.kinkSplittingFalse A hloop hD R j).map (cubeComplexFunctor (ModuleCat.{u} R) (Fin n))
        ).homotopyCofiberHomotopyEquiv fun k ↦ ⟨k - 1, by simp⟩).trans
        (HomotopyEquiv.ofIso (eqToIso (D.khovanovBracket_apply hD R (j - 2)).symm)))
  (HomotopyEquiv.ofIso ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by norm_num)).app _).symm).trans
    (e.shift (-1))

end Split

/-! ### The arc and isolated-circle instances of the cancellation -/

private abbrev reidemeisterOneFaces (h : Fin (4 * n)) : KinkFaces D where
  code b := D.reidemeisterOne h b
  planar b := (isPlanar_reidemeisterOne D h b).2
  notEquiv b := ResolutionEquiv.resolveCrossingReidemeisterOneNot D h b
  selfEquiv b := ResolutionEquiv.resolveCrossingReidemeisterOneSelf D h b
  not_crossing b := by simp
  self_crossing b := by simp

private theorem reidemeisterOneFaces_loopAt (h : Fin (4 * n)) :
    KinkFaces.loopAt D (D.reidemeisterOneFaces h) := by
  intro b S
  have hk : (ResolutionEquiv.resolveCrossingReidemeisterOneSelf D h b).crossinglessEquiv
      (Fin.cast (adjoinCircle_crossinglessComponentCount D).symm
        (Fin.last D.crossinglessComponentCount)) =
      (Fin.natAdd (D.reidemeisterOne h b).crossinglessComponentCount
        ⟨0, by simp [detachedCircleCount_reidemeisterOne_last]⟩).cast
        ((D.reidemeisterOne h b).resolveCrossing_crossinglessComponentCount (Fin.last n)
          b).symm := by
    ext
    simp
  dsimp only [kinkLoopCircleEquiv, reidemeisterOneFaces]
  simp only [Equiv.trans_apply,
    adjoinCircleResolvedCircleEquiv_symm_inr, SmoothingEquiv.resolvedCircleCongr_inr,
    ResolutionEquiv.smoothingEquiv_crossinglessEquiv, hk,
    resolveCrossingCubeCircleEquiv_inr_natAdd]
  split_ifs <;> simp

-- Both faces use the same surviving circle; the second detached circle is the extra loop.
private abbrev adjoinKinkFaces : KinkFaces D.adjoinCircle where
  code b := D.adjoinKink b
  planar b hD := (isPlanar_adjoinKink_iff D b).2 ((isPlanar_adjoinCircle_iff D).1 hD)
  notEquiv b := ResolutionEquiv.resolveCrossingAdjoinKinkNot D b
  selfEquiv b := ResolutionEquiv.resolveCrossingAdjoinKinkSelf D b
  not_crossing b := by simp
  self_crossing b := by simp

private theorem adjoinKinkFaces_loopAt :
    KinkFaces.loopAt D.adjoinCircle D.adjoinKinkFaces := by
  intro b S
  have hk : (ResolutionEquiv.resolveCrossingAdjoinKinkSelf D b).crossinglessEquiv
      (Fin.cast (adjoinCircle_crossinglessComponentCount D.adjoinCircle).symm
        (Fin.last D.adjoinCircle.crossinglessComponentCount)) =
      (Fin.natAdd (D.adjoinKink b).crossinglessComponentCount
        ⟨1, by simp [detachedCircleCount_adjoinKink_last]⟩).cast
        ((D.adjoinKink b).resolveCrossing_crossinglessComponentCount (Fin.last n) b).symm := by
    ext
    simp
  dsimp only [kinkLoopCircleEquiv, adjoinKinkFaces]
  simp only [Equiv.trans_apply,
    adjoinCircleResolvedCircleEquiv_symm_inr, SmoothingEquiv.resolvedCircleCongr_inr,
    ResolutionEquiv.smoothingEquiv_crossinglessEquiv, hk,
    resolveCrossingCubeCircleEquiv_inr_natAdd]
  simp

variable (h : Fin (4 * n)) (hD : D.IsPlanar) (R : Type u) [CommRing R] (j : ℤ)

/-- The degree-`j` bracket of a kink inserted into an arc whose `A`-smoothing cuts off its
loop is homotopy equivalent to the degree-`j + 1` bracket of the original diagram. -/
def khovanovBracketReidemeisterOneTrueHomotopyEquiv :
    HomotopyEquiv
      ((D.reidemeisterOne h true).khovanovBracket ((isPlanar_reidemeisterOne D h true).2 hD) R j)
      (D.khovanovBracket hD R (j + 1)) :=
  D.khovanovBracketKinkTrueHomotopyEquiv (D.reidemeisterOneFaces h)
    (D.reidemeisterOneFaces_loopAt h) hD R j

/-- The degree-`j` bracket of a kink inserted into an arc whose `B`-smoothing cuts off its
loop is homotopy equivalent to the degree-`j - 2` bracket of the original diagram
shifted by `-1`. -/
def khovanovBracketReidemeisterOneFalseHomotopyEquiv :
    HomotopyEquiv
      ((D.reidemeisterOne h false).khovanovBracket ((isPlanar_reidemeisterOne D h false).2 hD) R j)
      ((D.khovanovBracket hD R (j - 2))⟦(-1 : ℤ)⟧) :=
  D.khovanovBracketKinkFalseHomotopyEquiv (D.reidemeisterOneFaces h)
    (D.reidemeisterOneFaces_loopAt h) hD R j

/-- The degree-`j` bracket of an isolated kink whose `A`-smoothing cuts off its loop is homotopy
equivalent to the degree-`j + 1` bracket of the original diagram with an adjoined circle. -/
def khovanovBracketAdjoinKinkTrueHomotopyEquiv :
    HomotopyEquiv
      ((D.adjoinKink true).khovanovBracket ((isPlanar_adjoinKink_iff D true).2 hD) R j)
      (D.adjoinCircle.khovanovBracket ((isPlanar_adjoinCircle_iff D).2 hD) R (j + 1)) :=
  D.adjoinCircle.khovanovBracketKinkTrueHomotopyEquiv D.adjoinKinkFaces
    D.adjoinKinkFaces_loopAt ((isPlanar_adjoinCircle_iff D).2 hD) R j

/-- The degree-`j` bracket of an isolated kink whose `B`-smoothing cuts off its loop is homotopy
equivalent to the degree-`j - 2` bracket of the original diagram with an adjoined circle, shifted
by `-1`. -/
def khovanovBracketAdjoinKinkFalseHomotopyEquiv :
    HomotopyEquiv
      ((D.adjoinKink false).khovanovBracket ((isPlanar_adjoinKink_iff D false).2 hD) R j)
      ((D.adjoinCircle.khovanovBracket ((isPlanar_adjoinCircle_iff D).2 hD) R (j - 2))⟦(-1 : ℤ)⟧) :=
  D.adjoinCircle.khovanovBracketKinkFalseHomotopyEquiv D.adjoinKinkFaces
    D.adjoinKinkFaces_loopAt ((isPlanar_adjoinCircle_iff D).2 hD) R j

end TauCeti.PDCode
