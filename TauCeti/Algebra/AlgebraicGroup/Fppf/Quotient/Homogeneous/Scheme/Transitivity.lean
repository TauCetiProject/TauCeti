/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Equivariant
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Basic
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Torsor
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Universal closedness in stages for homogeneous quotients

For closed subgroups `B ⊆ P' ⊆ P ⊆ G`, if `P' ⟶ P` is surjective and `P'/B` is universally
closed over the base, then `G/B ⟶ G/P` is universally closed provided the projection
`G ⟶ G/P` is faithfully flat and quasi-compact. This allows `P'` to be the reduction of `P`
over a perfect field. After pullback to `G`, the surjection from `G × P'/B` is induced by
`(g, pB) ↦ (g, gpB)`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§10.4 and 11.1.
* J. S. Milne, *Algebraic Groups* (2017), Proposition 5.22 and Theorem 17.9.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry Opposite TauCeti TauCeti.CommHopfAlgCat MonObj ModObj
open scoped CategoryTheory.MonObj

namespace CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R}
  {I J K : HopfIdeal R H} {X Y Z : Over (Spec (.of R))}

attribute [local instance] ModObj.regular

private theorem exists_comp_projection_of_map
    (eI : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)
    (eZ : fppfHomogeneousQuotient (quotient H K) (I.map (mkQuotient H K).hom) ≅
      CommAlgCat.pointsSheaf Z) :
    ∃ j : Z ⟶ X, representedQuotientProjection (quotient H K) _ eZ ≫ j =
      (quotientSpecι H K).hom.hom ≫ representedQuotientProjection H I eI := by
  let q := (quotientSpecι H K).hom.hom ≫ representedQuotientProjection H I eI
  have hinv (A : CommAlgCat R) (g : HopfAlgebra.points (R := R) (H := quotient H K) A)
      (n : quotientPointsSubgroup (quotient H K) (I.map (mkQuotient H K).hom) A) :
      Spec.mapMulEquiv (g * n.val) ≫ q = Spec.mapMulEquiv g ≫ q := by
    let φ := BialgHom.mapDomain (A := A) (mkQuotient H K).hom
    have hn := mapDomain_mem_quotientPointsSubgroup_of_map_le (mkQuotient H K) le_rfl A n.property
    have h := mapMulEquiv_mul_comp_representedQuotientProjection H I eI (φ g) ⟨φ n.val, hn⟩
    rw [← map_mul φ] at h
    simpa only [φ, mapMulEquiv_mapDomain, Category.assoc, quotientSpecι_hom_hom, q] using! h
  exact ⟨representedQuotientDesc _ _ eZ q hinv, representedQuotientProjection_comp_desc ..⟩

private theorem specMap_comp_representedQuotientProjection
    (eJ : fppfHomogeneousQuotient H J ≅ CommAlgCat.pointsSheaf Y) :
    (Spec.map (CommRingCat.ofHom (mkQuotient H J).hom.toAlgHom.toRingHom)).asOver (Spec (.of R)) ≫
        representedQuotientProjection H J eJ =
      toUnit _ ≫ η[(Spec (.of H)).asOver (Spec (.of R))] ≫
        representedQuotientProjection H J eJ := by
  let P := (Spec (.of (quotient H J))).asOver (Spec (.of R))
  let p := lift (1 : P ⟶ (Spec (.of H)).asOver (Spec (.of R))) (𝟙 P)
  have h := congrArg (p ≫ ·)
    (representedQuotientRightAction_comp_representedQuotientProjection H J eJ)
  dsimp only [p] at h
  rw [lift_comp_representedQuotientRightAction_assoc, Category.id_comp, _root_.one_mul] at h
  -- `P` is the quotient object of the action, whose coordinate ring `H ⧸ J` is the carrier of
  -- `quotient H J`; naming it lets `lift_fst_assoc` match.
  rw [lift_fst_assoc (Y := P)] at h
  rw [Hom.one_def, Category.assoc] at h
  exact h

private theorem exists_surjective_pullback_from_torsor (hJI : J ≤ I)
    (eI : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)
    (eJ : fppfHomogeneousQuotient H J ≅ CommAlgCat.pointsSheaf Y) :
    let qI := representedQuotientProjection H I eI
    let qJ := representedQuotientProjection H J eJ
    let f := fppfHomogeneousQuotientSchemeMap H hJI eI eJ
    let G := (Spec (.of H)).asOver (Spec (.of R))
    let P := (Spec (.of (quotient H J))).asOver (Spec (.of R))
    ∃ v : G ⊗ P ⟶ pullback qJ f, Surjective v.left ∧
      v ≫ pullback.fst qJ f = fst G P ∧
      v ≫ pullback.snd qJ f = representedQuotientRightAction H J ≫ qI := by
  dsimp only
  let qI := representedQuotientProjection H I eI
  let qJ := representedQuotientProjection H J eJ
  let f := fppfHomogeneousQuotientSchemeMap H hJI eI eJ
  let a := representedQuotientRightAction H J
  let v : _ ⟶ pullback qJ f := pullback.lift (fst _ _) (a ≫ qI) (by simp [a, qI, qJ, f])
  have hfst : v ≫ pullback.fst qJ f = fst _ _ := pullback.lift_fst _ _ _
  have hsnd : v ≫ pullback.snd qJ f = a ≫ qI := pullback.lift_snd _ _ _
  have h := IsPullback.of_right (h₁₁ := v) (v₁₁ := a) (h₂₁ := qI)
    (by simpa only [hfst, qI, f,
      representedQuotientProjection_comp_fppfHomogeneousQuotientSchemeMap]
      using isPullback_representedQuotientTorsor H J eJ)
    hsnd (IsPullback.of_hasPullback qJ f)
  exact ⟨v, MorphismProperty.of_isPullback (P := @Surjective)
    ((h.map (Over.forget _)).flip) (inferInstanceAs (Surjective qI.left)), hfst, hsnd⟩

/-- For the regular action of `G` on itself, morphisms into `G` act by multiplication. -/
private theorem regular_smul_eq_mul {W : Over (Spec (.of R))}
    (a b : W ⟶ (Spec (.of H)).asOver (Spec (.of R))) : a • b = a * b := by
  rw [Hom.smul_def, ModObj.smul_eq_mul, ← Hom.mul_def]

/-- An equivariant map `q` out of `G` satisfies `g • q(1) = q(g)`. -/
private theorem smul_toUnit_comp_one_comp {W : Over (Spec (.of R))}
    [ModObj ((Spec (.of H)).asOver (Spec (.of R))) Y] (q : (Spec (.of H)).asOver (Spec (.of R)) ⟶ Y)
    [IsModHom ((Spec (.of H)).asOver (Spec (.of R))) q]
    (g : W ⟶ (Spec (.of H)).asOver (Spec (.of R))) :
    g • (toUnit W ≫ η[(Spec (.of H)).asOver (Spec (.of R))] ≫ q) = g ≫ q := by
  rw [← Category.assoc, ← Hom.one_def, ← IsModHom.map_smul, regular_smul_eq_mul, _root_.mul_one]

private theorem exists_lift_to_quotient_pullback
    (eJ : fppfHomogeneousQuotient H J ≅ CommAlgCat.pointsSheaf Y)
    [ModObj ((Spec (.of H)).asOver (Spec (.of R))) X]
    [ModObj ((Spec (.of H)).asOver (Spec (.of R))) Y]
    [IsModHom ((Spec (.of H)).asOver (Spec (.of R))) (representedQuotientProjection H J eJ)]
    (f : X ⟶ Y) [IsModHom ((Spec (.of H)).asOver (Spec (.of R))) f] (j : Z ⟶ X)
    (hbase : j ≫ f = toUnit _ ≫ η[(Spec (.of H)).asOver (Spec (.of R))] ≫
      representedQuotientProjection H J eJ) :
    let G := (Spec (.of H)).asOver (Spec (.of R))
    let qJ := representedQuotientProjection H J eJ
    ∃ w : G ⊗ Z ⟶ pullback qJ f,
      w ≫ pullback.fst qJ f = fst G Z ∧
      w ≫ pullback.snd qJ f = fst G Z • (snd G Z ≫ j) := by
  let G := (Spec (.of H)).asOver (Spec (.of R))
  let qJ := representedQuotientProjection H J eJ
  have h : fst G Z ≫ qJ = (fst G Z • (snd G Z ≫ j)) ≫ f := by
    rw [IsModHom.map_smul, Category.assoc, hbase, ← Category.assoc (snd G Z),
      toUnit_unique (snd G Z ≫ toUnit Z) (toUnit (G ⊗ Z)), smul_toUnit_comp_one_comp]
  exact ⟨pullback.lift _ _ h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

private theorem exists_surjective_quotient_pullback
    (hJK : J ≤ K) (hKI : K ≤ I)
    (eI : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)
    (eJ : fppfHomogeneousQuotient H J ≅ CommAlgCat.pointsSheaf Y)
    (eZ : fppfHomogeneousQuotient (quotient H K) (I.map (mkQuotient H K).hom) ≅
      CommAlgCat.pointsSheaf Z)
    [Surjective (quotientSpecMapOfLe H hJK).hom.hom.left] :
    let G := (Spec (.of H)).asOver (Spec (.of R))
    let qJ := representedQuotientProjection H J eJ
    let f := fppfHomogeneousQuotientSchemeMap H (hJK.trans hKI) eI eJ
    ∃ w : G ⊗ Z ⟶ pullback qJ f, Surjective w.left ∧ w ≫ pullback.fst qJ f = fst G Z := by
  let G := (Spec (.of H)).asOver (Spec (.of R))
  let qI := representedQuotientProjection H I eI
  let qJ := representedQuotientProjection H J eJ
  let qZ := representedQuotientProjection (quotient H K) _ eZ
  let P := (Spec (.of (quotient H J))).asOver (Spec (.of R))
  let P' := (Spec (.of (quotient H K))).asOver (Spec (.of R))
  let i : P' ⟶ P := (quotientSpecMapOfLe H hJK).hom.hom
  let inclusion (L : HopfIdeal R H) :=
    (Spec.map (CommRingCat.ofHom (mkQuotient H L).hom.toAlgHom.toRingHom)).asOver (Spec (.of R))
  let f := fppfHomogeneousQuotientSchemeMap H (hJK.trans hKI) eI eJ
  have hq : qI ≫ f = qJ := by simp [qI, qJ, f]
  obtain ⟨v, hv, hvfst, hvsnd⟩ := exists_surjective_pullback_from_torsor (hJK.trans hKI) eI eJ
  obtain ⟨j, hj⟩ := exists_comp_projection_of_map eI eZ
  let : ModObj G X := representedQuotientModObj H I eI
  let : ModObj G Y := representedQuotientModObj H J eJ
  have := isModHom_representedQuotientProjection H I eI
  have := isModHom_representedQuotientProjection H J eJ
  have := isModHom_fppfHomogeneousQuotientSchemeMap eI eJ (hJK.trans hKI)
  have hi : i ≫ inclusion J = inclusion K := by
    simpa only [Grp.comp_hom_hom, quotientSpecι_hom_hom, i, inclusion] using!
      congrArg (fun g ↦ g.hom.hom) (quotientSpecMapOfLe_comp_quotientSpecι H hJK)
  have hj' : qZ ≫ j = inclusion K ≫ qI := by
    simpa only [quotientSpecι_hom_hom, inclusion] using! hj
  have hbase : j ≫ f = toUnit _ ≫ η[G] ≫ qJ := by
    apply (cancel_epi qZ).mp
    rw [← Category.assoc, hj', Category.assoc, hq, ← hi, Category.assoc]
    have hP : inclusion J ≫ qJ = toUnit P ≫ η ≫ qJ := specMap_comp_representedQuotientProjection eJ
    rw [hP, ← Category.assoc i, toUnit_unique (i ≫ toUnit P) (toUnit P'), ← Category.assoc qZ,
      toUnit_unique (qZ ≫ toUnit Z) (toUnit P')]
  obtain ⟨w, hwfst, hwsnd⟩ := exists_lift_to_quotient_pullback eJ f j hbase
  have hact : (G ◁ i) ≫ representedQuotientRightAction H J =
      fst G P' * (snd G P' ≫ inclusion K) := by
    rw [← lift_comp_fst_snd (G ◁ i), whiskerLeft_fst, whiskerLeft_snd,
      lift_comp_representedQuotientRightAction, Category.assoc]
    exact congrArg (fun a ↦ fst G P' * (snd G P' ≫ a)) hi
  have hw : (G ◁ qZ) ≫ w = (G ◁ i) ≫ v := by
    apply pullback.hom_ext
    · rw [Category.assoc, hwfst, Category.assoc, hvfst]
      exact (whiskerLeft_fst G qZ).trans (whiskerLeft_fst G i).symm
    · rw [Category.assoc, hwsnd, Category.assoc, hvsnd, ← Category.assoc (G ◁ i),
        hact, ModObj.comp_smul, whiskerLeft_fst, whiskerLeft_snd_assoc, hj',
        ← Category.assoc (snd G P'), ← IsModHom.map_smul qI, regular_smul_eq_mul]
  have hiG : Surjective (G ◁ i).left :=
    MorphismProperty.of_isPullback (Over.isPullback_whiskerLeft G i)
      (inferInstanceAs (Surjective (quotientSpecMapOfLe H hJK).hom.hom.left))
  have : Surjective ((G ◁ qZ).left ≫ w.left) := by
    rw [← Over.comp_left, hw, Over.comp_left]
    exact ⟨hv.surj.comp hiG.surj⟩
  exact ⟨w, Surjective.of_comp (G ◁ qZ).left w.left, hwfst⟩

/-- Universal closedness of the map `G/B ⟶ G/P` can be checked on `P'/B` when
`B ⊆ P' ⊆ P`, the inclusion `P' ⟶ P` is surjective, and the projection `G ⟶ G/P`
is flat and quasi-compact. Here `I`, `K`, and `J` define `B`, `P'`, and `P`, respectively. -/
theorem universallyClosed_fppfHomogeneousQuotientSchemeMap_of_subgroup
    (hJK : J ≤ K) (hKI : K ≤ I)
    (eI : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)
    (eJ : fppfHomogeneousQuotient H J ≅ CommAlgCat.pointsSheaf Y)
    (eZ : fppfHomogeneousQuotient (quotient H K) (I.map (mkQuotient H K).hom) ≅
      CommAlgCat.pointsSheaf Z)
    [Surjective (quotientSpecMapOfLe H hJK).hom.hom.left]
    [Flat (representedQuotientProjection H J eJ).left]
    [QuasiCompact (representedQuotientProjection H J eJ).left] [UniversallyClosed Z.hom] :
    UniversallyClosed (fppfHomogeneousQuotientSchemeMap H (hJK.trans hKI) eI eJ).left := by
  let G := (Spec (.of H)).asOver (Spec (.of R))
  let qJ := representedQuotientProjection H J eJ
  let f := fppfHomogeneousQuotientSchemeMap H (hJK.trans hKI) eI eJ
  obtain ⟨w, hw, hwfst⟩ := exists_surjective_quotient_pullback hJK hKI eI eJ eZ
  have hpb : IsPullback (pullback.fst qJ f).left (pullback.snd qJ f).left qJ.left f.left :=
    (IsPullback.of_hasPullback qJ f).map (Over.forget _)
  refine MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb
    ⟨⟨inferInstanceAs (Surjective (representedQuotientProjection H J eJ).left), ‹_›⟩, ‹_›⟩ ?_
  have : UniversallyClosed (w.left ≫ (pullback.fst qJ f).left) := by
    rw [← Over.comp_left, hwfst]
    exact inferInstanceAs (UniversallyClosed (pullback.fst G.hom Z.hom))
  exact UniversallyClosed.of_comp_surjective w.left _

end CommHopfAlgCat
