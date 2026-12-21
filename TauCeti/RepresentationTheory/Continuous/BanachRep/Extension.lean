/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.BanachRep.AlmostIso
import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Almost-split extensions of Banach representations

In Fontaine's terminology an extension is almost split if, after dividing the middle term
by a finite-dimensional invariant subspace of the kernel, the projection admits a continuous
equivariant section. This condition only involves the projection, so we define
`TauCeti.BanachRep.IsAlmostSplit` for a morphism.

For such an extension the middle term is almost isomorphic to the product of the end terms,
with height zero. Together with additivity of heights under products of almost isomorphisms,
this allows one to assemble a presentation of the middle term from presentations of the ends.

## References

* J.-M. Fontaine, *Presque C_p-représentations*, Documenta Mathematica, Extra Volume Kato
  (2003), Théorème D and §5.2.
* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II: The
  C_st-conjecture* (2025), §2.2.1.
-/

public section

universe w u v

open CategoryTheory Module

namespace TauCeti.BanachRep

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {G : Type v} [Monoid G] [TopologicalSpace G] {X Y Z : BanachRep.{w} 𝕜 G}

/-- A morphism is **almost split** in Fontaine's sense if it admits a continuous equivariant
section after quotienting its source by a finite-dimensional invariant subspace of its kernel. -/
def IsAlmostSplit (q : Y ⟶ Z) : Prop :=
  ∃ (W : Submodule 𝕜 Y) (_ : FiniteDimensional 𝕜 W)
    (hW : ∀ g, ∀ y ∈ W, Y.ρ g y ∈ W) (h : ∀ y ∈ W, q.hom y = 0),
    IsSplitEpi (quotientDesc Y W hW W.isClosed_of_finiteDimensional q h)

variable {q : Y ⟶ Z}

/-- An almost splitting amounts to an equivariant section with values in a quotient. -/
theorem isAlmostSplit_iff :
    IsAlmostSplit q ↔ ∃ (W : Submodule 𝕜 Y) (_ : FiniteDimensional 𝕜 W)
      (hW : ∀ g, ∀ y ∈ W, Y.ρ g y ∈ W) (h : ∀ y ∈ W, q.hom y = 0)
      (s : Z ⟶ quotient Y W hW W.isClosed_of_finiteDimensional),
      s ≫ quotientDesc Y W hW W.isClosed_of_finiteDimensional q h = 𝟙 Z := by
  constructor
  · rintro ⟨W, hfin, hW, h, hs⟩
    exact ⟨W, hfin, hW, h, section_ _, IsSplitEpi.id _⟩
  · rintro ⟨W, hfin, hW, h, s, hs⟩
    exact ⟨W, hfin, hW, h, IsSplitEpi.mk' ⟨s, hs⟩⟩

/-- A split epimorphism is almost split, taking the zero subspace. -/
theorem isAlmostSplit_of_isSplitEpi (q : Y ⟶ Z) [IsSplitEpi q] : IsAlmostSplit q := by
  refine isAlmostSplit_iff.mpr ⟨⊥, inferInstance, bot_invariant Y, by simp,
    section_ q ≫ quotientπ Y _ _ _, ?_⟩
  rw [Category.assoc, quotientπ_comp_quotientDesc, IsSplitEpi.id]

/-- An almost-split morphism is surjective. -/
theorem IsAlmostSplit.surjective (hq : IsAlmostSplit q) : Function.Surjective q.hom := by
  obtain ⟨W, hfin, hW, h, s, hs⟩ := isAlmostSplit_iff.mp hq
  intro z
  obtain ⟨y, hy⟩ := quotientπ_surjective Y W hW W.isClosed_of_finiteDimensional (s.hom z)
  refine ⟨y, ?_⟩
  rw [← quotientDesc_hom_quotientπ_hom Y W hW W.isClosed_of_finiteDimensional q h, hy]
  exact congr(($hs).hom z)

/-- For a morphism with finite-dimensional kernel, almost splitting is equivalent to
surjectivity, since we may divide out the entire kernel. -/
theorem isAlmostSplit_iff_surjective_of_finiteDimensional_ker
    [FiniteDimensional 𝕜 (LinearMap.ker q.hom.toLinearMap)] :
    IsAlmostSplit q ↔ Function.Surjective q.hom := by
  refine ⟨IsAlmostSplit.surjective, fun hq => ?_⟩
  have := isIso_quotientDesc_ker q hq
  exact ⟨_, inferInstance, ker_invariant q, fun _ hx => hx, IsSplitEpi.of_iso _⟩

open _root_.LinearMap in
/-- The middle term of an almost-split extension is almost isomorphic to the product of its
ends, with height zero. The finite-dimensional subspace killed in the middle term is matched
by its inverse image in the first term. -/
theorem IsAlmostSplit.exists_almostIso_prod (hq : IsAlmostSplit q) {i : X ⟶ Y}
    (hi : Function.Injective i.hom) (hex : Function.Exact i.hom q.hom) :
    ∃ e : AlmostIso Y (prod X Z), e.height = 0 := by
  obtain ⟨W, hfin, hW, h, s, hs⟩ := isAlmostSplit_iff.mp hq
  let π := quotientπ Y W hW W.isClosed_of_finiteDimensional
  let r := quotientDesc Y W hW W.isClosed_of_finiteDimensional q h
  let j := i ≫ π
  have hleft : Function.LeftInverse r.hom.toLinearMap s.hom.toLinearMap :=
    fun z => congr(($hs).hom z)
  -- The image of X in Y/W is the kernel of the descended projection.
  have hrange : range j.hom.toLinearMap = ker r.hom.toLinearMap := by
    have he : ker q.hom.toLinearMap = range i.hom.toLinearMap := hex.linearMap_ker_eq
    simp only [j, π, r, hom_comp, ContinuousLinearMap.toLinearMap_comp, range_comp,
      quotientπ_hom, Submodule.toLinearMap_mkQL, quotientDesc_hom, ← he]
    rw [Submodule.toLinearMap_liftQL W q.hom h]
    exact (W.ker_liftQ q.hom.toLinearMap h).symm
  have hc : IsCompl (range j.hom.toLinearMap) (range s.hom.toLinearMap) := by
    rw [hrange]
    exact (isCompl_range_ker_of_leftInverse hleft).symm
  let F : prod X Z ⟶ quotient Y W hW W.isClosed_of_finiteDimensional :=
    ⟨j.hom.coprod s.hom, fun σ x => by
      simp [ContinuousRep.prod_apply, j.hom_comm_apply, s.hom_comm_apply]⟩
  have hsurj : Function.Surjective F.hom :=
    range_eq_top.mp ((range_coprod j.hom.toLinearMap s.hom.toLinearMap).trans hc.sup_eq_top)
  have hk : ker F.hom.toLinearMap = (W.comap i.hom.toLinearMap).prod (⊥ : Submodule 𝕜 Z) := by
    have hj : ker j.hom.toLinearMap = W.comap i.hom.toLinearMap := by
      rw [hom_comp, ContinuousLinearMap.toLinearMap_comp, ker_comp, ker_quotientπ]
    refine (ker_coprod_of_disjoint_range _ _ hc.disjoint).trans ?_
    rw [hj, ker_eq_bot.mpr hleft.injective]
  have hi' : ker i.hom.toLinearMap = ⊥ := ker_eq_bot.mpr hi
  have : FiniteDimensional 𝕜 (ker i.hom.toLinearMap) := by rw [hi']; infer_instance
  have : FiniteDimensional 𝕜 (ker F.hom.toLinearMap) := by
    rw [hk]
    exact Module.Finite.equiv (Submodule.prodEquiv _ _).symm
  refine ⟨(AlmostIso.ofSurjective W hW F hsurj).symm, ?_⟩
  have hle : W ≤ range i.hom.toLinearMap := fun y hy => (hex y).mp (h y hy)
  rw [AlmostIso.height_symm, AlmostIso.height_ofSurjective, hk, Submodule.finrank_prod,
    finrank_comap, inf_eq_right.mpr hle, hi']
  simp

end TauCeti.BanachRep
