/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.LocalModel.Drinfeld.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.Etale.Torsor.Basic
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.LocalModel.Drinfeld.Splitting
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.GenericFiber
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Rank.One
import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.SemistableChart
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.AlgebraicGeometry.SpecialFiber.Normal
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Smooth.Regular

/-!
# Flatness, normality and regularity of the Drinfeld local model

Let `O' / O` be a finite étale torsor under a cyclic group of order `n` with generator `g`, and let
`D` be the order `O' ⊕ O' Π ⊕ ⋯ ⊕ O' Π ^ (n - 1)` with `Π c = g(c) Π` and `Π ^ n = π`. The Drinfeld
local model of `D` (`TauCeti.AlgebraicGeometry.drinfeldDatum`) becomes over `O'` the incidence
scheme of the complete periodic lattice chain in quotient rank one
(`TauCeti.AlgebraicGeometry.isPullback_drinfeldSplittingHom`). This file descends the geometry of
that scheme along the faithfully flat map `O → O'`.

For the ring of integers `O` of a nonarchimedean local field, its unramified extension `O'` of
degree `n` and a uniformizer `π`, the order `D` is the maximal order of the division algebra of
invariant `1 / n`, and the results say that the Drinfeld local model is flat with geometrically
reduced special fibre, and regular. After a ramified extension of the base it is usually no longer
regular, but it stays normal.

## Main results

* `TauCeti.AlgebraicGeometry.flat_drinfeldDatum_scheme_hom`: the Drinfeld local model is flat.
* `TauCeti.AlgebraicGeometry.geometricallyReduced_drinfeldDatum_scheme_hom`: its geometric fibres
  are reduced.
* `TauCeti.AlgebraicGeometry.smooth_pullback_snd_drinfeldDatum_scheme_hom`: it is smooth where `π`
  is invertible.
* `TauCeti.AlgebraicGeometry.isRegular_drinfeldDatum_scheme_left`: it is regular if `O` and
  `O ⧸ (π)` are regular and `π` is a nonzerodivisor.
* `TauCeti.AlgebraicGeometry.isRegular_drinfeldDatum_scheme_left_of_irreducible`: it is regular over
  a discrete valuation ring with uniformizer `π`.
* `TauCeti.AlgebraicGeometry.isNormalScheme_pullback_drinfeldDatum_scheme_hom`: its base change to
  a discrete valuation ring in which `π` is not zero is normal.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), Corollaries 5.4 and 5.6 of [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2).
-/

public section

universe u

open CategoryTheory Limits MorphismProperty _root_.AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry

/-- A faithfully flat algebra gives a surjective flat cover. -/
private theorem surjective_and_flat_Spec_algebraMap (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] :
    (@Surjective ⊓ @Flat) (Spec.algebraMap R S) :=
  ⟨inferInstance, inferInstance⟩

variable {O O' D : Type u} [CommRing O] [CommRing O'] [Algebra O O'] [Ring D] [Algebra O D]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G O'] [SMulCommClass G O O']
  [Algebra.IsFiniteEtaleTorsor G O O'] {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
  {π : O} {n : ℕ} (hn : orderOf g = n)
  (h : CyclicAlgebraPresentation (MulSemiringAction.toAlgHom O O' g) π n D)
  {κ : Type*} [Fintype κ] {b : κ → O'} (hb : Submodule.span O (Set.range b) = ⊤)
  [Module.Finite O O'] [Module.Projective O O']

include hg hn hb

/-- The splitting, without a choice of the instance that `n` is not zero. -/
private theorem exists_isPullback : ∃ _ : NeZero n, ∃ f,
    IsPullback f (standardChainScheme O' (algebraMap O O' π) 1 (id : Fin n → Fin n)).hom
      (drinfeldDatum h b).scheme.hom (Spec.algebraMap O O') := by
  have : NeZero n := ⟨hn ▸ (orderOf_pos g).ne'⟩
  exact ⟨this, _, isPullback_drinfeldSplittingHom hg hn h hb⟩

/-- **The Drinfeld local model is flat** over the base, for every `π`. -/
theorem flat_drinfeldDatum_scheme_hom : Flat (drinfeldDatum h b).scheme.hom := by
  obtain ⟨_, f, hf⟩ := exists_isPullback hg hn h hb
  have := (inferInstance : Algebra.IsFiniteEtaleTorsor G O O').faithfullyFlat
  exact of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat) hf.flip
    (surjective_and_flat_Spec_algebraMap O O') (flat_standardChainScheme_one_hom _ strictMono_id)

/-- **The geometric fibres of the Drinfeld local model are reduced.** In particular its geometric
special fibre over a discrete valuation ring is reduced. -/
theorem geometricallyReduced_drinfeldDatum_scheme_hom :
    GeometricallyReduced (drinfeldDatum h b).scheme.hom := by
  obtain ⟨_, f, hf⟩ := exists_isPullback hg hn h hb
  have := (inferInstance : Algebra.IsFiniteEtaleTorsor G O O').faithfullyFlat
  exact of_isPullback_of_descendsAlong (Q := @Surjective) hf.flip
    (surjective_and_flat_Spec_algebraMap O O').1
    (geometricallyReduced_standardChainScheme_one_hom _ strictMono_id)

/-- **Regularity of the Drinfeld local model.** It is regular if `O` and `O ⧸ (π)` are regular and
`π` is a nonzerodivisor. -/
theorem isRegular_drinfeldDatum_scheme_left [IsRegularRing O]
    [IsRegularRing (O ⧸ Ideal.span {π})] (hπ : π ∈ nonZeroDivisors O) :
    IsRegular (drinfeldDatum h b).scheme.left := by
  obtain ⟨_, f, hf⟩ := exists_isPullback hg hn h hb
  have := (inferInstance : Algebra.IsFiniteEtaleTorsor G O O').etale
  have := (inferInstance : Algebra.IsFiniteEtaleTorsor G O O').faithfullyFlat
  have := h.moduleFinite
  have : IsRegularRing O' := TauCeti.IsRegularRing.of_smooth (R := O)
  have : IsRegularRing (O' ⧸ Ideal.span {algebraMap O O' π}) := by
    have := isRegularRing_quotient_map_of_smooth (S := O') (Ideal.span {π})
    rwa [Ideal.map_span, Set.image_singleton] at this
  have hπ' : algebraMap O O' π ∈ nonZeroDivisors O' :=
    Module.Flat.algebraMap_mem_nonZeroDivisors hπ
  have := isRegular_standardChainScheme_one_left (h := n) (a := id) strictMono_id hπ'
  have : IsLocallyNoetherian (drinfeldDatum h b).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (drinfeldDatum h b).scheme.hom
  have hfs : Surjective f := of_isPullback hf.flip (surjective_and_flat_Spec_algebraMap O O').1
  have hff : Flat f := of_isPullback hf.flip (surjective_and_flat_Spec_algebraMap O O').2
  exact .of_flat_of_surjective f

/-- **The Drinfeld local model is smooth where `π` is invertible**, for instance over the fraction
field of a discrete valuation ring with uniformizer `π`. -/
theorem smooth_pullback_snd_drinfeldDatum_scheme_hom {K : Type u} [CommRing K] [Algebra O K]
    (hπ : IsUnit (algebraMap O K π)) :
    Smooth (pullback.snd (drinfeldDatum h b).scheme.hom (Spec.algebraMap O K)) := by
  obtain ⟨_, f, hf⟩ := exists_isPullback hg hn h hb
  have := (inferInstance : Algebra.IsFiniteEtaleTorsor G O O').faithfullyFlat
  -- the base change to `K ⊗ O'` is a base change of the chain model over `O'`
  let e : O' →+* K ⊗[O] O' := (Algebra.TensorProduct.includeRight : O' →ₐ[O] K ⊗[O] O')
  let _ : Algebra O' (K ⊗[O] O') := e.toAlgebra
  have he : e.comp (algebraMap O O') = (algebraMap K (K ⊗[O] O')).comp (algebraMap O K) :=
    RingHom.ext fun x ↦ by
      simp [e, ← IsScalarTower.algebraMap_apply O K (K ⊗[O] O')]
  have hsq : Spec.algebraMap O' (K ⊗[O] O') ≫ Spec.algebraMap O O' =
      Spec.algebraMap K (K ⊗[O] O') ≫ Spec.algebraMap O K := by
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) he
  have hbig := (IsPullback.of_hasPullback _ (Spec.algebraMap O' (K ⊗[O] O'))).paste_horiz hf
  rw [hsq] at hbig
  have hπ' : IsUnit (algebraMap O' (K ⊗[O] O') (algebraMap O O' π)) :=
    (congrArg IsUnit (RingHom.congr_fun he π)).mpr
      (hπ.map (algebraMap K (K ⊗[O] O')))
  have hK := IsPullback.of_hasPullback (drinfeldDatum h b).scheme.hom (Spec.algebraMap O K)
  let k := hK.lift _ (pullback.snd _ _ ≫ Spec.algebraMap K (K ⊗[O] O'))
    (hbig.w.trans (Category.assoc _ _ _).symm)
  have hleft := IsPullback.of_right (h₁₁ := k) (by rwa [hK.lift_fst]) (hK.lift_snd _ _ _) hK
  exact of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hleft.flip
    ⟨surjective_and_flat_Spec_algebraMap K (K ⊗[O] O'), inferInstance⟩
    (smooth_pullback_snd_standardChainScheme_hom _ _ hπ' 1)

/-- For a uniformizer `π` of a discrete valuation ring, the Drinfeld local model is regular. -/
theorem isRegular_drinfeldDatum_scheme_left_of_irreducible [IsDomain O] [IsDiscreteValuationRing O]
    (hπ : Irreducible π) : IsRegular (drinfeldDatum h b).scheme.left := by
  have := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let := Ideal.Quotient.field (Ideal.span {π})
  exact isRegular_drinfeldDatum_scheme_left hg hn h hb (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)

/-- **Normality of the Drinfeld local model, after base change.** Its base change to a discrete
valuation ring `S` over `O` is normal if `π` is not zero in `S`. Here `S` may be ramified
over `O`. -/
theorem isNormalScheme_pullback_drinfeldDatum_scheme_hom
    (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra O S]
    (hπ : algebraMap O S π ≠ 0) :
    IsNormalScheme (pullback (drinfeldDatum h b).scheme.hom (Spec.algebraMap O S)) := by
  let X := (drinfeldDatum h b).scheme.hom
  let L := FractionRing S
  have := h.moduleFinite
  have := flat_drinfeldDatum_scheme_hom hg hn h hb
  have := geometricallyReduced_drinfeldDatum_scheme_hom hg hn h hb
  have : IsLocallyNoetherian (genericFiber O S X).left :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd X _)
  have hL : IsUnit (algebraMap O L π) := by
    rw [IsScalarTower.algebraMap_apply O S L, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective S L)).2 hπ
  have := smooth_pullback_snd_drinfeldDatum_scheme_hom hg hn h hb hL
  have : IsNormalScheme (genericFiber O L X).left := .of_smooth (pullback.snd X _)
  exact Scheme.Hom.isNormalScheme_genericFiber_of_geometricallyReduced X S L

end TauCeti.AlgebraicGeometry
