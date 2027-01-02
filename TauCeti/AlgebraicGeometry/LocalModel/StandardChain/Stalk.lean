/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.BaseChange
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.SemistableChart
public import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.BaseAlgebra
import TauCeti.RingTheory.MvPolynomial.Quotient.Polystable.LocalRing

/-!
# Local rings of a rank-one lattice chain model

For a nonempty standard periodic lattice chain in rank `h` with one-dimensional quotients,
after any base change to `K`, every local ring is a localization of
`K[X₁, …, Xₕ] / (X₁ ⋯ Xₕ - π)`, with `π` mapped to `K`. In particular, on the geometric
special fibre the product is zero. The same equation works for every partial period
and every point, although the number of vanishing coordinates can vary.

For the full period this gives the local equation used in the comparison of the Drinfeld
special fibre with the Iwahori local model. The pivot charts of
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.SemistableChart` have a product relation
on only some coordinates. The remaining coordinates can be translated to units at the point.

## References

* M. Rapoport and Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*,
  Corollary 5.2 and Remark 5.3, [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2).
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry IsLocalRing

namespace TauCeti.AlgebraicGeometry

variable {h r : ℕ} {K : Type u} [CommRing K]

/-- Every local ring of a pivot chart is a localization of the block on `h` coordinates
with the same parameter. -/
theorem exists_algEquiv_localization_atPrime_standardChainChartRing
    {s : Fin h → Fin r} {κ : Fin r → Fin h}
    {π : K} (hκ : IsStandardChainPivot s κ) (x : PrimeSpectrum (StandardChainChartRing π s κ)) :
    ∃ p : PrimeSpectrum (PolystableBlock K (Fin h) π),
      Nonempty (Localization.AtPrime x.asIdeal ≃ₐ[K] Localization.AtPrime p.asIdeal) := by
  classical
  let e : Fin h ≃ {k : Fin h // k ∉ Set.range κ} ⊕ {i : Fin r // s (κ i) = i} :=
    Fintype.equivOfCardEq <| by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin,
        Nat.card_sum, add_comm]
      exact hκ.ncard_add_ncard_compl_range.symm
  let f := (standardChainChartRingEquiv π s κ).symm
  let y := PrimeSpectrum.comap f.toRingHom x
  cases isEmpty_or_nonempty (Fin r) with
  | inl hr =>
    have : IsEmpty (Fin h) := Function.isEmpty s
    let b : PolystableBlock K (Fin h) π ≃ₐ[K] PolystableBlock K {i : Fin r // s (κ i) = i} π :=
      Ideal.quotientEquivAlg _ _ (MvPolynomial.renameEquiv K (Equiv.equivOfIsEmpty _ _)) (by
        simp [Ideal.map_span])
    let b' := MvPolynomial.isEmptyAlgEquiv (PolystableBlock K {i : Fin r // s (κ i) = i} π)
      {k : Fin h // k ∉ Set.range κ}
    let c := b.trans (b'.restrictScalars K).symm
    let d := c.trans f
    exact ⟨PrimeSpectrum.comap d.toRingHom x,
      ⟨(Localization.localAlgEquiv _ x.asIdeal d rfl).symm⟩⟩
  | inr hr =>
    obtain ⟨i⟩ := hr
    have : Nonempty {i : Fin r // s (κ i) = i} := ⟨⟨s (κ i), congrArg s (hκ.apply_step i)⟩⟩
    obtain ⟨p, ⟨g⟩⟩ := PolystableBlock.exists_algEquiv_localization_atPrime_mvPolynomial e y
    exact ⟨p, ⟨(Localization.localAlgEquiv y.asIdeal x.asIdeal f rfl).symm.trans g⟩⟩

variable [NeZero r] {a : Fin r → Fin h} {O : Type u} [CommRing O] {π : O}

/-- **Local rings in quotient rank one.** After any base change to `K`, the stalk at
every point is a localization of the block on `h` coordinates with parameter the image
of `π` in `K`. -/
theorem exists_algEquiv_stalk_localization_atPrime_of_isPullback_standardChainScheme_one
    [Algebra O K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    {f : Y ⟶ (standardChainScheme O π 1 a).left}
    (hY : IsPullback f (Y ↘ Spec (.of K)) (standardChainScheme O π 1 a).hom
      (Spec.map (CommRingCat.ofHom (algebraMap O K)))) (ha : StrictMono a) (x : Y) :
    ∃ p : PrimeSpectrum (PolystableBlock K (Fin h) (algebraMap O K π)),
      Nonempty (Y.presheaf.stalk x ≃ₐ[K] Localization.AtPrime p.asIdeal) := by
  let π' := algebraMap O K π
  let Z := standardChainScheme K π' 1 a
  let : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
  let e := hY.isoIsPullback _ _ (isPullback_standardChainSchemeBaseChangeHom 1 a
    (rfl : algebraMap O K π = π'))
  have : e.hom.IsOver (Spec (.of K)) := ⟨hY.isoIsPullback_hom_snd _ _ _⟩
  obtain ⟨s, hs⟩ := exists_forall_mem_standardChainStep_iff_eq ha
  obtain ⟨κ, hκ, hx⟩ := exists_mem_standardChainPivotOpen π' hs (e.hom x)
  rw [← opensRange_standardChainChart_left π' hs hκ] at hx
  obtain ⟨y, hy⟩ := hx
  let c := standardChainChart π' hs hκ
  have : c.left.IsOver (Spec (.of K)) := ⟨Over.w c⟩
  let A := StandardChainChartRing π' s κ
  let z : PrimeSpectrum A := y
  have : IsLocalization.AtPrime ((Spec (.of A)).presheaf.stalk y) z.asIdeal :=
    StructureSheaf.isLocalization_atPrime_stalk_Spec (.of A) y
  let g := IsLocalization.algEquiv z.asIdeal.primeCompl
    ((Spec (.of A)).presheaf.stalk y) (Localization.AtPrime z.asIdeal)
  obtain ⟨p, ⟨b⟩⟩ := exists_algEquiv_localization_atPrime_standardChainChartRing hκ y
  let d := AlgEquiv.ofBijective (c.left.stalkAlgHom K hy)
    (c.left.stalkAlgHom_bijective K hy)
  exact ⟨p, ⟨(e.hom.stalkAlgEquivOfIsOpenImmersion K x).symm.trans <|
    d.trans <| (g.restrictScalars K).trans b⟩⟩

/-- **Local equation of the special fibre.** Over a local base with `π` in the maximal ideal,
the local rings of the rank-one quotient model's special fibre are localizations of
`k[X₁, …, Xₕ] / (X₁ ⋯ Xₕ)` over the residue field `k`. -/
theorem exists_algEquiv_stalk_localization_atPrime_specialFiber_standardChainScheme_one
    [IsLocalRing O] (hπ : π ∈ maximalIdeal O) (ha : StrictMono a)
    (x : (specialFiber O (standardChainScheme O π 1 a).hom).left) :
    ∃ p : PrimeSpectrum (PolystableBlock (ResidueField O) (Fin h) 0),
      Nonempty (((specialFiber O (standardChainScheme O π 1 a).hom).left.presheaf.stalk x)
        ≃ₐ[ResidueField O] Localization.AtPrime p.asIdeal) := by
  have h : algebraMap O (ResidueField O) π = 0 := (residue_eq_zero_iff π).2 hπ
  rw [← h]
  exact exists_algEquiv_stalk_localization_atPrime_of_isPullback_standardChainScheme_one
    (isPullback_specialFiber _ _) ha x

end TauCeti.AlgebraicGeometry
