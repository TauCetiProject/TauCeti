/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.GroupTheory.Automorphism.CyclicQuotient

/-!
# Weyl action of the centralizer of a character kernel

For a split maximal torus `T = D(X)` in a finite-type affine group and a character
`α ∈ X`, we consider the image of the rational points of `N_G(T) ∩ Z_G(ker α)` in the Weyl
group of `T`. It acts trivially on the character group `X / ℤα` of the scheme-theoretic
kernel of the character.

Over a field, this image is a group of order at most two. For a nonzero character, any
nonidentity element acts by a reflection `χ ↦ χ - c(χ) • α`, for a unique integral
homomorphism `c` with `c(α) = 2`. This is the upper bound used in the construction of
rank-one root subgroups.

## References

* J. S. Milne, *Algebraic Groups*, online notes v2.00, Lemmas 21.41 and 21.42.
-/

public section

open CategoryTheory WithConv Multiplicative

namespace TauCeti.SplitMaximalTorus

universe u

noncomputable section

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  {r : ℕ} (T : SplitMaximalTorus R H r)

/-- The rational normalizer points of the split maximal torus that centralize the
scheme-theoretic kernel of the character. -/
abbrev centralizerKerNormalizerPoints (α : ULift.{u} (Fin r) →₀ ℤ) :
    Subgroup (BialgHom.normalizerPoints T.coordinateMap.hom T.surjective) :=
  (CommHopfAlgCat.quotientPointsSubgroup H (T.centralizerKerHopfIdeal α)
    (CommAlgCat.of R R)).subgroupOf (BialgHom.normalizerPoints T.coordinateMap.hom T.surjective)

/-- A normalizer point centralizes the character kernel exactly when its conjugation
fixes the coordinate map of the kernel. -/
theorem mem_centralizerKerNormalizerPoints_iff (α : ULift.{u} (Fin r) →₀ ℤ)
    (g : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective) :
    g ∈ T.centralizerKerNormalizerPoints α ↔
      (T.kerCoordinateMap α).toAlgHom.comp
        (HopfAlgebra.pointConjugationAlgHom (g : WithConv (H →ₐ[R] R))) =
          (T.kerCoordinateMap α).toAlgHom := by
  rw [centralizerKerNormalizerPoints, Subgroup.mem_subgroupOf,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
    T.centralizerKerHopfIdeal_def]
  exact BialgHom.centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq
    (T.kerCoordinateMap α) _

variable [ConnectedSpace (PrimeSpectrum R)]

/-- The image of the normalizer points in the character-kernel centralizer under the
character action of the normalizer. -/
def centralizerKerWeylGroup (α : ULift.{u} (Fin r) →₀ ℤ) :
    Subgroup (MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :=
  (T.centralizerKerNormalizerPoints α).map
    (BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective)

/-- An automorphism belongs to the Weyl image of the centralizer precisely when it is
induced by a rational normalizer point centralizing the character kernel. -/
theorem mem_centralizerKerWeylGroup_iff (α : ULift.{u} (Fin r) →₀ ℤ)
    (w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :
    w ∈ T.centralizerKerWeylGroup α ↔
      ∃ g : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective,
        g ∈ T.centralizerKerNormalizerPoints α ∧
        BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective g = w :=
  Subgroup.mem_map

/-- The Weyl image of the centralizer is a subgroup of the ambient Weyl group. -/
theorem centralizerKerWeylGroup_le_weylGroup (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.centralizerKerWeylGroup α ≤ BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
  rintro w ⟨g, _, rfl⟩
  rw [← BialgHom.coe_normalizerQuotientCentralizerEquiv_mk T.coordinateMap.hom T.surjective g]
  exact Subtype.property _

omit [ConnectedSpace (PrimeSpectrum R)] in
/-- The torus centralizer lies in the normalizer of the torus inside every character-kernel
centralizer. -/
theorem centralizerPointsSubgroup_le_centralizerKerNormalizerPoints
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    ((BialgHom.centralizerPointsSubgroup T.coordinateMap.hom
      (CommAlgCat.of R R)).subgroupOf
        (BialgHom.normalizerPoints T.coordinateMap.hom T.surjective)) ≤
      T.centralizerKerNormalizerPoints α :=
  Subgroup.subgroupOf_mono _ (CommHopfAlgCat.quotientPointsSubgroup_antitone H _
    (T.centralizerKerHopfIdeal_le_centralizerHopfIdeal α))

/-- The normalizer inside the character-kernel centralizer, modulo the torus centralizer,
is its Weyl image. -/
def centralizerKerNormalizerQuotientEquiv (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.centralizerKerNormalizerPoints α ⧸ ((BialgHom.centralizerPointsSubgroup T.coordinateMap.hom
      (CommAlgCat.of R R)).subgroupOf
        (BialgHom.normalizerPoints T.coordinateMap.hom T.surjective)).subgroupOf
        (T.centralizerKerNormalizerPoints α) ≃*
      T.centralizerKerWeylGroup α := by
  let f := (BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective).subgroupMap
    (T.centralizerKerNormalizerPoints α)
  have hk : f.ker = ((BialgHom.centralizerPointsSubgroup T.coordinateMap.hom
      (CommAlgCat.of R R)).subgroupOf
        (BialgHom.normalizerPoints T.coordinateMap.hom T.surjective)).subgroupOf
        (T.centralizerKerNormalizerPoints α) := by
    rw [Subgroup.ker_subgroupMap, BialgHom.ker_normalizerCharacterHom]
  exact (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f (MonoidHom.subgroupMap_surjective _ _))

/-- The restricted quotient isomorphism sends a rational normalizer representative to
its character automorphism. -/
@[simp]
theorem coe_centralizerKerNormalizerQuotientEquiv_mk (α : ULift.{u} (Fin r) →₀ ℤ)
    (g : T.centralizerKerNormalizerPoints α) :
    (T.centralizerKerNormalizerQuotientEquiv α g :
      MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) =
      BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective
        (g : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective) := by
  -- The quotient equivalence first preserves the representative and then applies the
  -- kernel lift of the restricted character homomorphism. This reduces to its subgroup map;
  -- the coercion of the image subgroup reduces to the value of the original homomorphism.
  exact MonoidHom.subgroupMap_apply_coe _ _ g

/-- Each element of the Weyl image fixes the restriction of every character to the
scheme-theoretic character kernel. -/
theorem quotient_mk_apply_of_mem_centralizerKerWeylGroup (α : ULift.{u} (Fin r) →₀ ℤ)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ T.centralizerKerWeylGroup α)
    (χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) : (w χ : KerCharacterGroup α) = χ := by
  obtain ⟨g, hg, rfl⟩ := (T.mem_centralizerKerWeylGroup_iff α w).1 hw
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  -- The point `g⁻¹` acts trivially on `ker α` and through the automorphism of `g` on the torus.
  have hk : (T.kerCoordinateMap α).ConjugatesBy (g : WithConv (H →ₐ[R] R))⁻¹ (.id _) :=
    BialgHom.conjugatesBy_iff_comp_pointConjugationAlgHom.mpr <| by
      rw [MonoidAlgebra.mapDomainAlgHom_id, AlgHom.id_comp, ← Subgroup.coe_inv]
      exact (T.mem_centralizerKerNormalizerPoints_iff α g⁻¹).1 (inv_mem hg)
  have hn := BialgHom.conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mpr
    (BialgHom.normalizerCharacterHom_comp T.coordinateMap.hom T.surjective g)
  have h := hk.comp_eq_comp_of_mapDomain T.surjective (σ := .id R H)
    (by rw [BialgHom.comp_id, T.kerCoordinateMap_def])
    (by rwa [BialgHom.mapDomain_id, MonoidHom.id_apply])
  simpa only [MonoidHom.comp_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using (DFunLike.congr_fun h χ).symm

/-- The generator of the character kernel's character relation is sent to itself
or its inverse. -/
theorem apply_eq_self_or_inv_of_mem_centralizerKerWeylGroup (α : ULift.{u} (Fin r) →₀ ℤ)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ T.centralizerKerWeylGroup α) :
    w (ofAdd α) = ofAdd α ∨ w (ofAdd α) = ofAdd (-α) :=
  MulAut.apply_eq_self_or_inv_of_quotient_zpowers
    (T.quotient_mk_apply_of_mem_centralizerKerWeylGroup α hw)

/-- The Weyl image of the character-kernel centralizer is finite when the ambient Weyl
group is finite, in particular over a field. -/
instance finite_centralizerKerWeylGroup (α : ULift.{u} (Fin r) →₀ ℤ)
    [Finite (BialgHom.weylGroup T.coordinateMap.hom T.surjective)] :
    Finite (T.centralizerKerWeylGroup α) :=
  Finite.of_injective _ (Subgroup.inclusion_injective
    (T.centralizerKerWeylGroup_le_weylGroup α))

/-- Evaluation at the character is injective on the Weyl image of its kernel centralizer. -/
theorem injective_eval_centralizerKerWeylGroup (α : ULift.{u} (Fin r) →₀ ℤ)
    [Finite (T.centralizerKerWeylGroup α)] :
    Function.Injective (fun w : T.centralizerKerWeylGroup α ↦
      (w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) (ofAdd α)) :=
  Subgroup.injective_eval_of_quotient_zpowers _ _
    (fun w ↦ T.quotient_mk_apply_of_mem_centralizerKerWeylGroup α w.property)

/-- The rational normalizer points centralizing the character kernel induce at most two
automorphisms of the character lattice. -/
theorem enatCard_centralizerKerWeylGroup_le_two (α : ULift.{u} (Fin r) →₀ ℤ)
    [Finite (T.centralizerKerWeylGroup α)] :
    ENat.card (T.centralizerKerWeylGroup α) ≤ 2 :=
  Subgroup.enatCard_le_two_of_quotient_zpowers (T.centralizerKerWeylGroup α)
    (fun w ↦ T.quotient_mk_apply_of_mem_centralizerKerWeylGroup α w.property)

/-- The rational normalizer inside the character-kernel centralizer has at most two
cosets modulo the torus centralizer. -/
theorem enatCard_centralizerKerNormalizerQuotient_le_two (α : ULift.{u} (Fin r) →₀ ℤ)
    [Finite (T.centralizerKerWeylGroup α)] :
    ENat.card (T.centralizerKerNormalizerPoints α ⧸
      ((BialgHom.centralizerPointsSubgroup T.coordinateMap.hom
        (CommAlgCat.of R R)).subgroupOf
          (BialgHom.normalizerPoints T.coordinateMap.hom T.surjective)).subgroupOf
          (T.centralizerKerNormalizerPoints α)) ≤ 2 := by
  rw [ENat.card_congr (T.centralizerKerNormalizerQuotientEquiv α).toEquiv]
  exact T.enatCard_centralizerKerWeylGroup_le_two α

/-- The image in the Weyl group acts trivially if it fixes the character. -/
theorem eq_one_of_apply_eq_self_of_mem_centralizerKerWeylGroup (α : ULift.{u} (Fin r) →₀ ℤ)
    [Finite (T.centralizerKerWeylGroup α)]
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ T.centralizerKerWeylGroup α)
    (hα : w (ofAdd α) = ofAdd α) : w = 1 := by
  have h : (⟨w, hw⟩ : T.centralizerKerWeylGroup α) = 1 :=
    T.injective_eval_centralizerKerWeylGroup α hα
  exact congrArg Subtype.val h

/-- A nonidentity element of the Weyl image of the kernel centralizer reverses the
character and is an integral reflection, with a uniquely determined coefficient functional
taking value two on that character. -/
theorem existsUnique_reflection_of_mem_centralizerKerWeylGroup (α : ULift.{u} (Fin r) →₀ ℤ)
    [Finite (T.centralizerKerWeylGroup α)]
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ T.centralizerKerWeylGroup α)
    (hne : w ≠ 1) :
    ∃! c : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ,
      c α = 2 ∧ ∀ χ : ULift.{u} (Fin r) →₀ ℤ,
        (w (ofAdd χ)).toAdd = χ - c χ • α := by
  have hneg : w (ofAdd α) = ofAdd (-α) :=
    (T.apply_eq_self_or_inv_of_mem_centralizerKerWeylGroup α hw).resolve_left
      (fun h ↦ hne (T.eq_one_of_apply_eq_self_of_mem_centralizerKerWeylGroup α hw h))
  have ha : α ≠ 0 := by
    intro h
    apply hne (T.eq_one_of_apply_eq_self_of_mem_centralizerKerWeylGroup α hw _)
    simp [h]
  have hneg' : (AddEquiv.toMultiplicative.symm w).toAddMonoidHom α = -α := by
    simpa only [AddEquiv.coe_toAddMonoidHom, AddEquiv.toMultiplicative_symm_apply_apply,
      toAdd_ofAdd] using
      congrArg toAdd hneg
  have hmem (χ : ULift.{u} (Fin r) →₀ ℤ) :
      χ - (AddEquiv.toMultiplicative.symm w).toAddMonoidHom χ ∈ AddSubgroup.zmultiples α := by
    rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.toMultiplicative_symm_apply_apply,
      ← SetLike.mem_coe, ← ofAdd.injective.mem_set_image, ofAdd_image_zmultiples_eq_zpowers_ofAdd,
      SetLike.mem_coe, ofAdd_sub, ofAdd_toAdd]
    exact QuotientGroup.eq_iff_div_mem.mp
      (T.quotient_mk_apply_of_mem_centralizerKerWeylGroup α hw (ofAdd χ)).symm
  simpa only [AddEquiv.coe_toAddMonoidHom, AddEquiv.toMultiplicative_symm_apply_apply] using
    AddMonoidHom.existsUnique_reflection_of_sub_mem_zmultiples
      (AddEquiv.toMultiplicative.symm w).toAddMonoidHom
      (not_isOfFinAddOrder_of_isAddTorsionFree ha) hmem hneg'

end

end TauCeti.SplitMaximalTorus
