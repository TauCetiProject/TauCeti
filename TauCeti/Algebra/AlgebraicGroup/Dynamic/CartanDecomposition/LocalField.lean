/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Over
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.RelativePosition.Basic
public import TauCeti.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Dominance
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.NumberTheory.LocalField.Unramified.Torus.ReductiveModel
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.ZariskiDense

/-!
# The Cartan decomposition with cocharacters over a local field

Let `E` be a nonarchimedean local field, let `G` be a smooth affine group over `𝒪[E]` with connected
fibres, for instance a reductive group, and let `λ` be a cocharacter of `G` such that `P(λ)` and
`P(-λ)` are parabolic subgroups and the centralizer `Z(λ)` is a torus over `𝒪[E]`. For a reductive
group `G` this means that `P(λ)` and `P(-λ)` are opposite Borel subgroups. The torus `Z(λ)` need not
be split, so this covers unramified groups, with the hyperspecial subgroup `G(𝒪[E])`.

The Cartan decomposition says that `G(E)` is the union of the double cosets
`G(𝒪[E]) ν(ϖ) G(𝒪[E])`, for a uniformizer `ϖ` and the cocharacters `ν` of `Z(λ)` over `𝒪[E]` which
are dominant, in the sense that `P(λ) ≤ P(ν)` and `P(-λ) ≤ P(-ν)`.

The proof starts from the decomposition `G(E) = G(𝒪[E]) Z(λ)⁺ G(𝒪[E])` of
`TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Parabolic`. A point of `Z(λ)(E)` is the
product of a value `ν(ϖ)` and an integral point, and `ν` is dominant if `ν(ϖ)` is positive, because
the points of `U(±λ)(𝒪[E])`, an open subgroup of `U(±λ)(E)`, are Zariski dense. The file does not
prove that different dominant `ν` give different double cosets.

## Main results

* `TauCeti.Cocharacter.mem_unipotentDefiningHopfIdeal_of_forall_mem_unipotent`: the integral points
  of `U(λ)` are dense in `U(λ)`.
* `TauCeti.Cocharacter.exists_hasRelativePosition_of_isParabolicOver`: every point of `G(E)` has the
  relative position of a dominant cocharacter of `Z(λ)`.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972),
  Proposition 4.4.3.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), §3.3.
-/

public section

open IsLocalRing TauCeti.Cocharacter ValuativeRel WithConv
open scoped TensorProduct

universe u

namespace TauCeti.Cocharacter

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type u} [CommRing H] [HopfAlgebra 𝒪[E] H]
  [Algebra.Smooth 𝒪[E] H] {l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]}

/-- **The integral points of `U(l)` are dense.** Let `l` be a cocharacter of a smooth affine group
over the ring of integers of a nonarchimedean local field. A function that vanishes on `U(l)(𝒪[E])`
lies in the ideal of `U(l)`. -/
theorem mem_unipotentDefiningHopfIdeal_of_forall_mem_unipotent {x : H}
    (hx : ∀ g ∈ unipotent 𝒪[E] l, g.ofConv x = 0) : x ∈ l.unipotentDefiningHopfIdeal := by
  -- The integral points are open in the points over `E` of the smooth connected group `U(l)_E`.
  have hdens := HopfIdeal.vanishingIdeal_eq_bot_iff.mp <|
    HopfIdeal.vanishingIdeal_eq_bot_of_isOpen_of_isNonarchimedeanLocalField <|
      IntegralModel.isOpen_integralPoints (O := 𝒪[E]) (K := E)
        (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) isOpenEmbedding_ofId_integer.isOpen_range
  refine HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  refine Algebra.TensorProduct.includeRight_injective (R := 𝒪[E]) (A := E)
    (IsFractionRing.injective 𝒪[E] E) ((hdens _ fun g hg ↦ ?_).trans (map_zero _).symm)
  obtain ⟨y, rfl⟩ := IntegralModel.mem_integralPoints_iff_exists.mp hg
  have h0 := hx (toConv (y.ofConv.comp (Ideal.Quotient.mkₐ 𝒪[E] _))) <|
    (l.mem_unipotent_iff_toIdeal_le_ker _).mpr fun a ha ↦ by
      have : Ideal.Quotient.mk l.unipotentDefiningHopfIdeal.toIdeal a = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr ha
      simp [RingHom.mem_ker, this]
  simpa using h0

/-- **Cartan decomposition.** Let `G` be a smooth affine group with connected fibres over the ring
of integers of a nonarchimedean local field `E`, and let `l` be a cocharacter of `G` such that
`P(l)` and `P(-l)` are parabolic subgroups and the centralizer `Z(l)` is a torus, not necessarily
split. Every point `g` of `G(E)` lies in `G(𝒪[E]) ν(ϖ) G(𝒪[E])` for a cocharacter `ν` of `Z(l)` over
`𝒪[E]` which is dominant for `P(l)`: `P(l) ≤ P(ν)` and `P(-l) ≤ P(-ν)`. -/
theorem exists_hasRelativePosition_of_isParabolicOver
    [ConnectedSpace (PrimeSpectrum (ResidueField 𝒪[E] ⊗[𝒪[E]] H))]
    [ConnectedSpace (PrimeSpectrum (E ⊗[𝒪[E]] H))]
    (hl : HopfIdeal.IsParabolicOver 𝒪[E] (.of 𝒪[E] H) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolicOver 𝒪[E] (.of 𝒪[E] H)
      (parabolicDefiningHopfIdeal l.oppositeCocharacter))
    [Coalgebra.IsCocomm 𝒪[E] (H ⧸ (leviDefiningHopfIdeal l).toIdeal)]
    (hZ : reductiveCommHopfAlgPropertyOver 𝒪[E]
      (.of 𝒪[E] (H ⧸ (leviDefiningHopfIdeal l).toIdeal)))
    (g : WithConv (H →ₐ[𝒪[E]] E)) :
    ∃ ν : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E],
      (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker ν.toAlgHom.toRingHom ∧
      parabolicDefiningHopfIdeal ν ≤ parabolicDefiningHopfIdeal l ∧
      parabolicDefiningHopfIdeal ν.oppositeCocharacter ≤
        parabolicDefiningHopfIdeal l.oppositeCocharacter ∧
      HasRelativePosition 𝒪[E] ν g := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  let π : Eˣ := Units.mk0 (ϖ : E) fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hπ : IsUniformizer E π := (isUniformizer_iff_exists_irreducible E π).mpr ⟨ϖ, hϖ, rfl⟩
  have : IsHausdorff (Ideal.span {ϖ}) 𝒪[E] :=
    hϖ.maximalIdeal_eq ▸ (inferInstance : IsHausdorff (maximalIdeal 𝒪[E]) 𝒪[E])
  obtain ⟨x, z, hz, y, rfl⟩ := exists_mapValue_ofId_mul_mul_mapValue_ofId_eq hl hl' g
  let I := (leviDefiningHopfIdeal l).toIdeal
  let q := Bialgebra.Quotient.mkBialgHom (R := 𝒪[E]) I
  obtain ⟨t, ht⟩ := (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff (leviDefiningHopfIdeal l)).mpr
    ((l.mem_levi_iff_toIdeal_le_ker _).mp z.property)
  obtain ⟨ν, s, hs⟩ := hZ.exists_pointsHom_mul_mapValue_eq hπ t
  have hker : I ≤ RingHom.ker (ν.comp q).toAlgHom.toRingHom := fun a ha ↦ by
    have : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    simp [RingHom.mem_ker, this]
  -- The middle factor is `ν(ϖ)` up to an integral point of `Z(l)`.
  let w : levi E l := ⟨BialgHom.mapDomain q (AlgHom.mapValue (Algebra.ofId 𝒪[E] E) s),
    (l.mem_levi_iff_toIdeal_le_ker _).mpr
      ((HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).mp ⟨_, rfl⟩)⟩
  have hw : (w : WithConv (H →ₐ[𝒪[E]] E)) =
      AlgHom.mapValue (Algebra.ofId 𝒪[E] E) (BialgHom.mapDomain q s) :=
    BialgHom.mapDomain_mapValue_apply ..
  have hzw : (z : WithConv (H →ₐ[𝒪[E]] E)) = pointsHom E (ν.comp q) π * w := by
    rw [pointsHom_comp, ← ht, ← hs, map_mul]
  -- Integral points of `Z(l)` are positive, so `ν(ϖ)` is positive too.
  have hwK : w ∈ (AlgHom.mapValue (H := H) (Algebra.ofId 𝒪[E] E)).range.comap (levi E l).subtype :=
    MonoidHom.mem_range.mpr ⟨_, hw.symm⟩
  have hpos := mul_mem hz <| Subgroup.comap_le_positiveSubmonoid
    l.range_subtype_levi_le_normalizer_unipotent
    l.range_subtype_levi_le_normalizer_unipotent_oppositeCocharacter (Subgroup.inv_mem _ hwK)
  have hdom := parabolicDefiningHopfIdeal_le_and_oppositeCocharacter_le_of_mem_positiveSubmonoid
    (m := ν.comp q) (u := π) (ϖ := ϖ) rfl
    (fun _ ↦ mem_unipotentDefiningHopfIdeal_of_forall_mem_unipotent)
    (fun _ ↦ mem_unipotentDefiningHopfIdeal_of_forall_mem_unipotent) (by simp [hzw]) hpos
  refine ⟨ν.comp q, hker, hdom.1, hdom.2, ?_⟩
  rw [hzw, hw, mul_assoc, mul_assoc, ← map_mul]
  exact (hasRelativePosition_mapValue_mul_iff x).mpr <|
    (hasRelativePosition_mul_mapValue_iff _).mpr (hasRelativePosition_pointsHom _ hϖ rfl)

end TauCeti.Cocharacter
