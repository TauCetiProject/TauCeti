/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Centralizer.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.Dimension
import TauCeti.Algebra.AlgebraicGroup.Product.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Product
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# Maximal tori among those centralized by a group of points

Let `G` be an affine group of finite type over a field `k`, and let `Γ` be a subgroup of `G(k)`.
This file studies the tori of `G` that are maximal among the tori centralized by `Γ`, in other words
the maximal tori of the centralizer of `Γ` in `G`, which is the closed subgroup defined by
`TauCeti.HopfIdeal.pointCentralizer`.

That `Γ` centralizes a torus `S` is a condition on `S` as a group scheme. Over a finite field it can
be stronger than the condition that `Γ` commutes with the rational points of `S`, which is the one
tested by `TauCeti.HopfIdeal.IsMaximalTorusIn` for the centralizer of `Γ` in `G(k)`.

## Main definitions

* `TauCeti.HopfIdeal.IsMaximalTorusCentralizedBy`: maximality among the tori centralized by `Γ`.

## Main results

* `TauCeti.HopfIdeal.isMaximalTorusCentralizedBy_iff_isMaximalTorus_map`: these are the maximal tori
  of the centralizer of `Γ`.
* `TauCeti.HopfIdeal.isMaximalTorusCentralizedBy_bot_iff`: for trivial `Γ` these are the maximal
  tori of `G`.
* `TauCeti.HopfIdeal.isMaximalTorusCentralizedBy_map_conj_conjugate_iff`: invariance under
  conjugation.
* `TauCeti.HopfIdeal.exists_isMaximalTorusCentralizedBy_le` and
  `TauCeti.HopfIdeal.exists_isMaximalTorusCentralizedBy`: each torus centralized by `Γ` lies in a
  maximal one, and maximal ones exist.
* `TauCeti.HopfIdeal.IsMaximalTorusCentralizedBy.isCentralPoint`: let `S` be such a torus and `L` a
  closed subgroup of `G` in which `S` is central. Then each cocharacter of `L` that `Γ` centralizes
  is central in `L`.

## References

* R. W. Richardson, *Conjugacy classes of n-tuples in Lie algebras and algebraic groups*, Duke Math.
  J. 57 (1988), §16.
-/

public section

open WithConv BialgHom TauCeti.Cocharacter TensorProduct
open TauCeti.Bialgebra.TensorProduct TauCeti.AffineGroup.Product

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The closed subgroup defined by `I` is a torus, `Γ` centralizes it, and it is maximal with these
two properties. Hopf ideals reverse inclusions, so maximality of the torus is minimality of `I`. -/
def IsMaximalTorusCentralizedBy (Γ : Subgroup (WithConv (H →ₐ[k] k))) (I : HopfIdeal k H) : Prop :=
  Minimal (fun J : HopfIdeal k H ↦
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) ∧
      Γ ≤ J.centralizerPoints) I

variable {Γ : Subgroup (WithConv (H →ₐ[k] k))} {I J : HopfIdeal k H}

/-- The definition of a maximal torus among those centralized by `Γ`, with the conditions
separated. -/
theorem isMaximalTorusCentralizedBy_iff :
    IsMaximalTorusCentralizedBy Γ I ↔
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) ∧
      Γ ≤ I.centralizerPoints ∧
      ∀ J : HopfIdeal k H, torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) →
        Γ ≤ J.centralizerPoints → J ≤ I → I ≤ J :=
  ⟨fun h ↦ ⟨h.prop.1, h.prop.2, fun _ hJ hΓ ↦ h.le_of_le ⟨hJ, hΓ⟩⟩,
    fun h ↦ ⟨⟨h.1, h.2.1⟩, fun J hJ ↦ h.2.2 J hJ.1 hJ.2⟩⟩

namespace IsMaximalTorusCentralizedBy

/-- A maximal torus among those centralized by `Γ` is a torus. -/
theorem torus (h : IsMaximalTorusCentralizedBy Γ I) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) :=
  h.prop.1

/-- A maximal torus among those centralized by `Γ` is centralized by `Γ`. -/
theorem le_centralizerPoints (h : IsMaximalTorusCentralizedBy Γ I) : Γ ≤ I.centralizerPoints :=
  h.prop.2

/-- A torus that is centralized by `Γ` and contains a maximal one is contained in it. -/
theorem le_of_le (h : IsMaximalTorusCentralizedBy Γ I)
    (hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hΓ : Γ ≤ J.centralizerPoints) (hJI : J ≤ I) : I ≤ J :=
  Minimal.le_of_le h ⟨hJ, hΓ⟩ hJI

end IsMaximalTorusCentralizedBy

/-- The maximal tori among those centralized by the trivial subgroup are the maximal tori of `G`. -/
@[simp]
theorem isMaximalTorusCentralizedBy_bot_iff :
    IsMaximalTorusCentralizedBy ⊥ I ↔ IsMaximalTorus k H.obj I := by
  simp only [isMaximalTorusCentralizedBy_iff, isMaximalTorus_iff, bot_le, true_and, forall_const]

/-- **The maximal tori among those centralized by `Γ` are the maximal tori of the centralizer of
`Γ`.** Here the centralizer is the closed subgroup of `G` defined by the Hopf ideal
`TauCeti.HopfIdeal.pointCentralizer`. -/
theorem isMaximalTorusCentralizedBy_iff_isMaximalTorus_map :
    IsMaximalTorusCentralizedBy Γ I ↔
      pointCentralizer (Γ : Set (WithConv (H →ₐ[k] k))) ≤ I ∧
        IsMaximalTorus k (FiniteTypeCommHopfAlgCat.quotient H (pointCentralizer Γ)).obj
          (I.map (Bialgebra.Quotient.mkBialgHom (pointCentralizer
            (Γ : Set (WithConv (H →ₐ[k] k)))).toIdeal)) := by
  let Z := pointCentralizer (Γ : Set (WithConv (H →ₐ[k] k)))
  let q := Bialgebra.Quotient.mkBialgHom (R := k) Z.toIdeal
  have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective _
  have hΓ (J : HopfIdeal k H) : Γ ≤ J.centralizerPoints ↔ Z ≤ J := pointCentralizer_le_iff.symm
  -- The tori of the centralizer are the tori of `G` that it contains.
  have htorus (J : HopfIdeal k (H ⧸ Z.toIdeal)) :
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H (J.comapOfSurjective q hq)) ↔
        torusCommHopfAlgProperty k
          (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.quotient H Z) J) :=
    (torusCommHopfAlgProperty k).prop_iff_of_iso
      (CategoryTheory.ObjectProperty.isoMk _
        ((FiniteTypeCommHopfAlgCat.mkQuotient H Z).hom.quotientIsoOfSurjective hq J))
  have hZ (J : HopfIdeal k (H ⧸ Z.toIdeal)) : Z ≤ J.comapOfSurjective q hq := by
    conv_lhs => rw [← kerOfSurjective_mkBialgHom Z, ← comapOfSurjective_bot]
    exact comapOfSurjective_mono q hq bot_le
  rw [isMaximalTorusCentralizedBy_iff, isMaximalTorus_iff, hΓ, and_left_comm]
  refine and_congr_right fun hZI ↦ ?_
  obtain ⟨I', rfl⟩ : ∃ I', I = comapOfSurjective I' q hq :=
    ⟨_, (comapOfSurjective_map_mkBialgHom hZI).symm⟩
  rw [map_comapOfSurjective, htorus]
  refine and_congr_right fun _ ↦ ⟨fun h J hJ hJI ↦ ?_, fun h J hJ hJΓ hJI ↦ ?_⟩
  · exact (comapOfSurjective_le_comapOfSurjective_iff q hq).mp
      (h _ ((htorus J).mpr hJ) ((hΓ _).mpr (hZ J)) (comapOfSurjective_mono q hq hJI))
  · obtain ⟨J', rfl⟩ : ∃ J', J = comapOfSurjective J' q hq :=
      ⟨_, (comapOfSurjective_map_mkBialgHom ((hΓ J).mp hJΓ)).symm⟩
    exact comapOfSurjective_mono q hq
      (h J' ((htorus J').mp hJ) ((comapOfSurjective_le_comapOfSurjective_iff q hq).mp hJI))

/-- **Conjugation by `g` maps the maximal tori among those centralized by `Γ` to the maximal tori
among those centralized by `g Γ g⁻¹`.** -/
@[simp]
theorem isMaximalTorusCentralizedBy_map_conj_conjugate_iff (g : WithConv (H →ₐ[k] k)) :
    IsMaximalTorusCentralizedBy
        (Γ.map (MulAut.conj g : WithConv (H →ₐ[k] k) →* WithConv (H →ₐ[k] k))) (I.conjugate g) ↔
      IsMaximalTorusCentralizedBy Γ I := by
  have htorus (J : HopfIdeal k H) :
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H (J.conjugate g)) ↔
        torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) :=
    (torusCommHopfAlgProperty k).prop_iff_of_iso (J.quotientConjugationIso (J.conjugate g) g rfl)
  have hΓ (J : HopfIdeal k H) :
      Γ.map (MulAut.conj g : WithConv (H →ₐ[k] k) →* WithConv (H →ₐ[k] k)) ≤
        (J.conjugate g).centralizerPoints ↔ Γ ≤ J.centralizerPoints :=
    Subgroup.map_le_iff_le_comap.trans <|
      forall₂_congr fun _ _ ↦ conj_mem_centralizerPoints_conjugate_iff
  have hsurj : Function.Surjective fun J : HopfIdeal k H ↦ J.conjugate g :=
    fun J ↦ ⟨_, conjugate_conjugate_inv J g⟩
  rw [isMaximalTorusCentralizedBy_iff, isMaximalTorusCentralizedBy_iff, hsurj.forall]
  simp only [htorus, hΓ, conjugate_le_conjugate_iff]

/-- **Each torus centralized by `Γ` lies in a maximal one.** Hopf ideals reverse inclusions, so the
torus defined by `J` contains the torus defined by `I`. -/
theorem exists_isMaximalTorusCentralizedBy_le
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hΓ : Γ ≤ I.centralizerPoints) :
    ∃ J : HopfIdeal k H, J ≤ I ∧ IsMaximalTorusCentralizedBy Γ J := by
  obtain ⟨J, ⟨hJ, hJΓ, hJI⟩, hJmin⟩ := exists_minimal_of_smooth_of_connected
    (fun J : HopfIdeal k H ↦
      torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J) ∧
        Γ ≤ J.centralizerPoints ∧ J ≤ I)
    (fun h ↦ h.1.smooth k _) (fun h ↦ (h.1.geometricallyConnected k _).connectedSpace)
    ⟨I, hI, hΓ, le_rfl⟩
  exact ⟨J, hJI, isMaximalTorusCentralizedBy_iff.mpr
    ⟨hJ, hJΓ, fun _ hK hKΓ hKJ ↦ hJmin ⟨hK, hKΓ, hKJ.trans hJI⟩ hKJ⟩⟩

variable (Γ) in
/-- **There is a maximal torus among those centralized by `Γ`.** It may be trivial. -/
theorem exists_isMaximalTorusCentralizedBy :
    ∃ I : HopfIdeal k H, IsMaximalTorusCentralizedBy Γ I :=
  have ⟨J, _, hJ⟩ := exists_isMaximalTorusCentralizedBy_le (Γ := Γ)
    (torusCommHopfAlgProperty_quotient_augmentation H) (by simp)
  ⟨J, hJ⟩

section Central

variable {L : Type*} [CommRing L] [Bialgebra k L] {q : H →ₐc[k] L} {f : L →ₐc[k] H ⧸ I.toIdeal}

/-- Let `L` be a group over `G` in which the torus `S` of `G` is central, and let `l` be a
cocharacter of `L`. The image of `S × 𝔾ₘ` in `G` is a torus that contains `S` and the image of `l`.
Each point of `G` that centralizes `S` and `l` centralizes it. -/
private theorem exists_torus_of_isCentralPoint
    (hI : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    (hf : HopfAlgebra.IsCentralPoint (toConv f.toAlgHom))
    (hfq : f.comp q = Bialgebra.Quotient.mkBialgHom I.toIdeal) (l : L →ₐc[k] LaurentPolynomial k) :
    ∃ D : HopfIdeal k H, torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H D) ∧
      D ≤ I ∧ D ≤ HopfIdeal.ker (l.comp q) ∧
      I.centralizerPoints ⊓ levi k (l.comp q) ≤ D.centralizerPoints := by
  have hc := commute_includeLeft_includeRight_of_isCentralPoint_left hf l
  let F := (liftOfCommute f l hc).comp q
  have hF₁ : projectLeft.comp F = Bialgebra.Quotient.mkBialgHom I.toIdeal := by
    rw [← BialgHom.comp_assoc, projectLeft_comp_liftOfCommute, hfq]
  have hF₂ : projectRight.comp F = l.comp q := by
    rw [← BialgHom.comp_assoc, projectRight_comp_liftOfCommute]
  refine ⟨HopfIdeal.ker F, ?_, ?_, ?_, ?_⟩
  · exact (torusCommHopfAlgProperty.tensorProduct k _ _ hI
      (splitTorusCommHopfAlgProperty.torus k (FiniteTypeCommHopfAlgCat.of k (LaurentPolynomial k))
        (splitTorusCommHopfAlgProperty_laurentPolynomial k))).quotient_ker
      (CommHopfAlgCat.ofHom F)
  · conv_rhs => rw [← HopfIdeal.ker_mkBialgHom I]
    simpa only [hF₁] using HopfIdeal.ker_le_ker_comp F projectLeft
  · simpa only [hF₂] using HopfIdeal.ker_le_ker_comp F projectRight
  · rintro g ⟨hg, hgl⟩
    have hF : toConv F.toAlgHom =
        toConv (includeLeft.comp (Bialgebra.Quotient.mkBialgHom I.toIdeal)).toAlgHom *
          toConv (includeRight.comp (l.comp q)).toAlgHom := by
      rw [← BialgHom.mapDomain_toConv_toAlgHom, toConv_toAlgHom_liftOfCommute, map_mul,
        BialgHom.mapDomain_toConv_toAlgHom, BialgHom.mapDomain_toConv_toAlgHom,
        BialgHom.comp_assoc, BialgHom.comp_assoc, hfq]
    let j : H ⧸ I.toIdeal →ₐc[k] (H ⧸ I.toIdeal) ⊗[k] LaurentPolynomial k := includeLeft
    have h₁ : Commute (AlgHom.mapValue (Algebra.ofId k _) g)
        (toConv (j.comp (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)).toAlgHom) :=
      commute_mapValue_of_mem_centralizerPoints hg <|
        (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun y hy ↦ by
          rw [ofConv_toConv, BialgHom.coe_toAlgHom, BialgHom.comp_apply,
            Bialgebra.Quotient.mkBialgHom_apply,
            Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hy), map_zero]
    let j' : LaurentPolynomial k →ₐc[k] (H ⧸ I.toIdeal) ⊗[k] LaurentPolynomial k := includeRight
    have h₂ : Commute (AlgHom.mapValue (Algebra.ofId k _) g)
        (toConv (j'.comp (l.comp q)).toAlgHom) := by
      have h := commute_pointsHom_of_mem_levi (l.comp q) (levi_le_comap (Algebra.ofId k _) hgl)
        (laurentEvalEquiv.symm j'.toAlgHom)
      rwa [pointsHom_apply, laurentEval_laurentEvalEquiv_symm,
        BialgHom.mapDomain_toConv_toAlgHom] at h
    exact HopfIdeal.mem_centralizerPoints_ker_iff_commute.mpr (hF ▸ h₁.mul_right h₂)

/-- Let `L` be a closed subgroup of `G` in which the torus `S` is central, and let `l` be a
cocharacter of `L`. Suppose that `S` is maximal among the tori centralized by `Γ`, and that `Γ`
centralizes `l`. Then `l` is central in `L`, because it takes values in `S`. -/
theorem IsMaximalTorusCentralizedBy.isCentralPoint (hI : IsMaximalTorusCentralizedBy Γ I)
    (hq : Function.Surjective q)
    (hf : HopfAlgebra.IsCentralPoint (toConv f.toAlgHom))
    (hfq : f.comp q = Bialgebra.Quotient.mkBialgHom I.toIdeal) {l : L →ₐc[k] LaurentPolynomial k}
    (hΓ : Γ ≤ levi k (l.comp q)) : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) := by
  obtain ⟨D, hD, hDI, hDl, hDc⟩ := exists_torus_of_isCentralPoint hI.torus hf hfq l
  have hID : I ≤ D := hI.le_of_le hD ((le_inf hI.le_centralizerPoints hΓ).trans hDc) hDI
  -- So `l` is the composite of `f` with a cocharacter of `S`.
  let l' := Bialgebra.Quotient.liftBialgHom I.toIdeal (l.comp q) <|
    (HopfIdeal.toIdeal_le_toIdeal.mpr (hID.trans hDl)).trans_eq (HopfIdeal.ker_toIdeal _)
  have hl : l = l'.comp f := by
    refine BialgHom.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hq y
    have h : (l'.comp f).comp q = l.comp q := by
      rw [BialgHom.comp_assoc, hfq]
      exact Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom ..
    rw [← BialgHom.comp_apply, ← BialgHom.comp_apply, h]
  rw [hl]
  exact hf.bialgHom_comp l'

end Central

end TauCeti.HopfIdeal
