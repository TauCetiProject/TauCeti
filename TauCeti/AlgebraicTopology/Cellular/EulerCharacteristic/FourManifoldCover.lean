/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.CapDuality
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Topology.Covering.Quotient

/-!
# The middle Betti number of a finite cover of closed four-manifolds

Capping with an actual fundamental class and field universal coefficients gives
`b₀ = b₄ = 1` and `b₃ = b₁` on a connected closed four-manifold. Its native Euler
characteristic is therefore `2 - 2 * b₁ + b₂`. For a finite cover `p : X → Y` with
`d` sheets, Euler multiplicativity gives the integral identity
`b₂(X) - 2 * b₁(X) = d * (b₂(Y) - 2 * b₁(Y)) + 2 * (d - 1)`.

The native homological transfer is injective over a characteristic-zero field:
projection after transfer is `d` times the identity. This uses no deck action or
regularity. In particular, vanishing first Betti number descends. With two sheets,
source Euler characteristic 24 and source first Betti number zero, the base has
second Betti number 10. Marked quotient coverings use their existing native fibre
cardinality and covering map, without another covering representation.

The explicit Enriques model and its source invariants, and the integral lattice
parity, unimodularity and signature, remain independent inputs.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapters 20–21, pp. 152, 165.
* A. Hatcher, *Algebraic Topology*, Theorem 2.44 and Section 3.G, pp. 321–322.
* I. Dolgachev, *A Brief Introduction to Enriques Surfaces*, arXiv:1412.7744v2, pp. 6, 8–9.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits MonoidalCategory Module

universe u

namespace TauCeti

section FourManifold

variable {M E : Type u} [TopologicalSpace M] [T2Space M]
  [ConnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E M] {k : Type u} [Field k]
  {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of k k) 4 : ModuleCat k)}

/-- **The complementary Betti numbers of a closed connected four-manifold.**
The actual cap product with the fundamental class, followed by field universal
coefficients, computes the zeroth, fourth and third native singular Betti numbers. -/
theorem IsFundamentalClass.bettiNumbers_four (hμ : IsFundamentalClass μ)
    (hE : finrank ℝ E = 4) :
    bettiNumber k M 0 = 1 ∧ bettiNumber k M 4 = 1 ∧
      bettiNumber k M 3 = bettiNumber k M 1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have : CompactSpace M := compactSpace_of_not_isZero_singularHomology (k := 4)
    (ModuleCat.of k k) hE (by omega) fun hz ↦ by
      have hz' : IsZero ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of k k) 4) := by
        rw [← singularHomologyFunctor_obj_obj_eq_toSSet_homology]
        exact hz
      have hzero : μ = 0 := (ModuleCat.subsingleton_of_isZero hz').elim _ _
      exact not_isFundamentalClass_zero (M := M) (E := E) hE (ModuleCat.of k k)
        (hzero ▸ hμ)
  have := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have h₀ := finrank_singularHomology₀_eq_one (k := k) (TopCat.of M)
  have h₄ := (TopCat.of M).finrank_singularHomology_eq_of_bijective_singularCapLinearMap
    k (p := 0) (q := 4) rfl μ (hμ.bijective_singularCapLinearMap hE rfl)
  have h₃ := (TopCat.of M).finrank_singularHomology_eq_of_bijective_singularCapLinearMap
    k (p := 1) (q := 3) rfl μ (hμ.bijective_singularCapLinearMap hE rfl)
  have hunit : 𝟙_ (ModuleCat k) = ModuleCat.of k k := rfl
  rw [hunit] at h₄ h₃
  refine ⟨?_, ?_, ?_⟩
  · simpa only [bettiNumber_def] using h₀
  · simpa only [bettiNumber_def] using h₄.trans h₀
  · simpa only [bettiNumber_def] using h₃

/-- **Euler characteristic of a connected closed four-manifold.** The equality is
in the integers; the Betti numbers are native singular dimensions over the field `k`. -/
theorem IsFundamentalClass.eulerChar_eq_two_sub_two_mul_bettiNumber_one_add_two
    [FiniteCWType M] (hμ : IsFundamentalClass μ) (hE : finrank ℝ E = 4) :
    eulerChar M = 2 - 2 * (bettiNumber k M 1 : ℤ) + bettiNumber k M 2 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨h₀, h₄, h₃⟩ := hμ.bettiNumbers_four hE
  rw [eulerChar_eq_sum_range_finrank_singularHomology (E := E) M k, hE]
  simp only [← bettiNumber_def, Finset.sum_range_succ]
  simp [h₀, h₄, h₃]
  ring

end FourManifold

end TauCeti

namespace IsCoveringMap

variable {X Y : TopCat.{u}} {p : X ⟶ Y} {k : Type u} [Field k] [CharZero k]

/-- **The native homological transfer of a positive finite cover is injective.**
Projection after transfer is multiplication by the positive number of sheets,
which is a nonzero scalar in the characteristic-zero coefficient field. -/
theorem injective_homologyMap_singularTransfer (hp : IsCoveringMap p)
    (hfin : ∀ y, Finite ↥(p ⁻¹' {y})) {d : ℕ}
    (hd : ∀ y, Nat.card ↥(p ⁻¹' {y}) = d) (hdpos : 0 < d) (n : ℕ) :
    Function.Injective
      (HomologicalComplex.homologyMap (hp.singularTransfer hfin (ModuleCat.of k k)) n).hom := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hp.homologyMap_singularTransfer_comp_homologyMap hfin (ModuleCat.of k k) hd n
  have he := congrArg (fun f ↦ f.hom a) h
  have he' : d • a = 0 := by
    simpa [ModuleCat.comp_apply, ha] using he.symm
  have he'' : (d : k) • a = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact he'
  exact (smul_eq_zero.mp he'').resolve_left (by exact_mod_cast hdpos.ne')

end IsCoveringMap

namespace TauCeti

section FiniteCover

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
  {k : Type u} [Field k] [CharZero k]

/-- **A finite cover has at least the Betti numbers of its base in characteristic zero.**
The source has finite CW type so its singular dimensions are genuine finite dimensions;
no regularity or deck group is assumed. -/
theorem bettiNumber_le_of_isCoveringMap [FiniteCWType X] (hp : IsCoveringMap p)
    {d : ℕ} (hd : ∀ y, Nat.card ↥(p ⁻¹' {y}) = d) (hdpos : 0 < d) (n : ℕ) :
    bettiNumber k Y n ≤ bettiNumber k X n := by
  have hfin (y : Y) : Finite ↥(p ⁻¹' {y}) :=
    Nat.finite_of_card_ne_zero (by rw [hd y]; omega)
  have := finite_singularHomology_of_finiteCWType X (ModuleCat.of k k) n
  let eX : (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of X)) ≅ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex
        (ModuleCat.of k k)).homology n := eqToIso (by rfl)
  let eY : (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of Y)) ≅ ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex
        (ModuleCat.of k k)).homology n := eqToIso (by rfl)
  have := Module.Finite.equiv eX.toLinearEquiv
  let q : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom ⟨p, hp.continuous⟩
  have hq : IsCoveringMap q := hp
  rw [bettiNumber_def, bettiNumber_def, eY.toLinearEquiv.finrank_eq,
    eX.toLinearEquiv.finrank_eq]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (HomologicalComplex.homologyMap (hq.singularTransfer hfin (ModuleCat.of k k)) n).hom)
    (hq.injective_homologyMap_singularTransfer (k := k) hfin hd hdpos n)

/-- **Vanishing Betti numbers descend through a positive finite cover.** This uses
homological transfer, not a quotient action or a regular covering hypothesis. -/
theorem bettiNumber_eq_zero_of_isCoveringMap [FiniteCWType X] (hp : IsCoveringMap p)
    {d : ℕ} (hd : ∀ y, Nat.card ↥(p ⁻¹' {y}) = d) (hdpos : 0 < d) {n : ℕ}
    (hX : bettiNumber k X n = 0) : bettiNumber k Y n = 0 := by
  have := bettiNumber_le_of_isCoveringMap (k := k) hp hd hdpos n
  omega

end FiniteCover

section MiddleBetti

variable {X Y E F : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y]
  [ConnectedSpace X] [ConnectedSpace Y] [FiniteCWType Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
  {k : Type u} [Field k] {p : X → Y}
  {μX : ((TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of k k) 4 : ModuleCat k)}
  {μY : ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of k k) 4 : ModuleCat k)}

omit [ConnectedSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y] in
/-- **The middle Betti comparison for an actual finite cover of closed four-manifolds.**
Euler multiplicativity and actual cap duality give this integral identity. Positivity is
only needed for the subsequent transfer consequence, not for this identity. -/
theorem middleBetti_eq_of_isCoveringMap (hp : IsCoveringMap p)
    {d : ℕ}
    (hd : ∀ y, Nat.card ↥(p ⁻¹' {y}) = d)
    (hX : IsFundamentalClass μX) (hY : IsFundamentalClass μY)
    (hE : finrank ℝ E = 4) :
    (bettiNumber k X 2 : ℤ) - 2 * bettiNumber k X 1 =
      d * ((bettiNumber k Y 2 : ℤ) - 2 * bettiNumber k Y 1) + 2 * ((d : ℤ) - 1) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have h₄ := (hX.bettiNumbers_four hE).2.1
  have : Nontrivial (((singularHomologyFunctor (ModuleCat.{u} k) 4).obj
      (ModuleCat.of k k)).obj (TopCat.of X)) :=
    Module.nontrivial_of_finrank_pos (R := k) (by simpa only [← bettiNumber_def, h₄] using
      (show 0 < (1 : ℕ) by decide))
  have : CompactSpace X := compactSpace_of_nontrivial_singularHomology
    (ModuleCat.of k k) hE le_rfl
  have hfin (y : Y) : Finite ↥(p ⁻¹' {y}) :=
    ((isClosed_singleton.preimage hp.continuous).isCompact.finite
      ⟨(hp y).discreteTopology_fiber⟩).to_subtype
  have hdpos : 0 < d := by
    let x : X := Classical.arbitrary X
    have := hfin (p x)
    have : Nonempty ↥(p ⁻¹' {p x}) := ⟨⟨x, rfl⟩⟩
    rw [← hd (p x)]
    exact Nat.card_pos
  have hsurj : Function.Surjective p := fun y ↦ by
    obtain ⟨x, hx⟩ := (Nat.card_pos_iff.mp (by rw [hd y]; exact hdpos)).1
    exact ⟨x, hx⟩
  have : ConnectedSpace Y := hsurj.connectedSpace hp.continuous
  let c (y : Y) : OpenPartialHomeomorph Y E :=
    (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hsurj y)).trans
      (chartAt E (Function.surjInv hsurj y))
  have hc (y : Y) : y ∈ (c y).source := by
    have hy := Function.surjInv_eq hsurj y
    change y ∈ (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hsurj y)).source ∧
      hp.isLocalHomeomorph.localInverseAt (Function.surjInv hsurj y) y ∈
        (chartAt E (Function.surjInv hsurj y)).source
    constructor
    · simpa only [hy] using hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
        (x := Function.surjInv hsurj y)
    · have hi : hp.isLocalHomeomorph.localInverseAt (Function.surjInv hsurj y) y =
          Function.surjInv hsurj y := by
        simpa only [hy] using hp.isLocalHomeomorph.localInverseAt_apply_self
          (x := Function.surjInv hsurj y)
      rw [hi]
      exact mem_chart_source E _
  let : ChartedSpace E Y :=
    { atlas := Set.range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := fun y ↦ Set.mem_range_self y }
  have := hp.finiteCWType hfin
  have hχ := eulerChar_eq_mul_of_isCoveringMap hp hfin hd
  have hχX := hX.eulerChar_eq_two_sub_two_mul_bettiNumber_one_add_two hE
  have hχY := hY.eulerChar_eq_two_sub_two_mul_bettiNumber_one_add_two (E := E) hE
  rw [hχX, hχY] at hχ
  nlinarith

omit [T2Space X] [ConnectedSpace X] in
/-- **A two-sheeted cover with source Euler characteristic 24 and first Betti number
zero has base second Betti number 10.** Source values are hypotheses, not an implicit
claim to have constructed the Enriques model. -/
theorem bettiNumber_two_eq_ten_of_doubleCover [CharZero k] (hp : IsCoveringMap p)
    (hd : ∀ y, Nat.card ↥(p ⁻¹' {y}) = 2)
    (hY : IsFundamentalClass μY) (hF : finrank ℝ F = 4)
    (hχX : letI := hp.finiteCWType (fun y ↦ Nat.finite_of_card_ne_zero
      (by rw [hd y]; decide)); eulerChar X = 24)
    (h₁X : bettiNumber k X 1 = 0) :
    bettiNumber k Y 1 = 0 ∧ bettiNumber k Y 2 = 10 := by
  have hfin (y : Y) : Finite ↥(p ⁻¹' {y}) :=
    Nat.finite_of_card_ne_zero (by rw [hd y]; decide)
  have := hp.finiteCWType hfin
  have h₁Y := bettiNumber_eq_zero_of_isCoveringMap hp hd (by decide) h₁X
  have hχ := eulerChar_eq_mul_of_isCoveringMap hp hfin hd
  have hχY := hY.eulerChar_eq_two_sub_two_mul_bettiNumber_one_add_two hF
  rw [hχX, hχY, h₁Y] at hχ
  exact ⟨h₁Y, by omega⟩

end MiddleBetti

end TauCeti
