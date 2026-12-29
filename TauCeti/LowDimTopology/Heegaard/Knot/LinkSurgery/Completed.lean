/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery
public import TauCeti.RingTheory.MvPowerSeries.LinearMap
import Mathlib.Algebra.Field.ZMod
import TauCeti.RingTheory.MvPowerSeries.Basic

/-!
# The completed complexes `𝔄⁻(H, s)` of the link surgery formula over `𝔽₂⟦U_q⟧`

Let `H` be a multi-pointed Heegaard diagram of a link whose components are indexed by a finite type
`K`, with an Alexander multigrading `A`. The complexes `A⁻(H, s)` of
`TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery`, with one variable for each component, are free
over the polynomial ring `𝔽₂[U_q | q ∈ K]`. This file constructs their completions `𝔄⁻(H, s)` over
the power series ring `𝔽₂⟦U_q | q ∈ K⟧`, with their vertical and inclusion maps. The link surgery
formula of Manolescu and Ozsváth, and the maps of its surgery hypercube, are stated over power
series. When every component carries exactly one `w` and one `z`, and `H` has no further basepoints,
`𝔄⁻(H, s)` has the form of their description of the generalized Floer complex by a free module. For
a diagram with several `w`'s on a component it is in general not the generalized Floer complex. A
`w` that belongs to no component gets no variable, which amounts to setting its variable equal to
`1`. See `TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery`.

A completed chain is a function `c : H.Generator → 𝔽₂⟦U_q⟧`, an arbitrary power series at each
generator. Every map is the polynomial map read over power series
(`LinearMap.toMvPowerSeries`): the same matrix, with its polynomial entries read as power series.

* **The differential.** The completed differential `∂̂_s` of `𝔄⁻(H, s)` is
  `(∂̂_s c) y = ∑ x, c_s(x, y) c x`, with the polynomial coefficients
  `TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient`
  (`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryDifferential_apply`). It squares to zero
  exactly when the completed minus differential of the diagram pointed at the `w`'s does
  (`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero_iff`),
  in particular when the full differential squares to zero
  (`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero`).
* **The vertical map.** The completed vertical map multiplies the coordinate at `x` by
  `U^{a(x)} = ∏_q U_q ^ max(A_q(x) - s_q, 0)`
  (`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_apply`). It is an
  injective chain map into the completed minus complex
  (`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_injective`,
  `TauCeti.HeegaardRegionSystem.toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap`),
  onto exactly when `s` is at least every Alexander grading
  (`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_surjective_iff`): over
  power series as over polynomials, a monomial `U^{a(x)}` is invertible only when it is `1`. For
  such `s` it is therefore a quasi-isomorphism
  (`TauCeti.HeegaardRegionSystem.homologyMap_toMvPowerSeries_linkSurgeryVerticalMap_bijective`).
* **The horizontal map.** The completed vertical map for `-A` and `-s`, which multiplies the
  coordinate at `x` by `U^{b(x)} = ∏_q U_q ^ max(s_q - A_q(x), 0)`, is a chain map into the
  completed minus complex of the diagram pointed at the `z`'s
  (`toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap_neg`),
  onto exactly when `s` is at most every Alexander grading
  (`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_neg_surjective_iff`), and
  then a quasi-isomorphism (`homologyMap_toMvPowerSeries_linkSurgeryVerticalMap_neg_bijective`).
  The completed minus differentials pointed at the `w`'s and at the `z`'s square to zero together
  (`toMvPowerSeries_aevalFullDifferential_comp_self_eq_zero_comm`).
* **Inclusions.** For `s ≤ s'`, the completed inclusion `𝔄⁻(H, s) → 𝔄⁻(H, s')` multiplies the
  coordinate at `x` by `U^{a_s(x) - a_{s'}(x)}`
  (`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryInclusion_apply`). It is an injective
  chain map (`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryInclusion_injective`,
  `TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryDifferential_comp_linkSurgeryInclusion`),
  the vertical map of `s` factors through it
  (`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_comp_linkSurgeryInclusion`),
  and these inclusions compose
  (`TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryInclusion_comp`), so they form a
  commuting diagram of completed complexes.

All these maps are continuous for the product topology on `𝔽₂⟦U_q⟧`
(`LinearMap.continuous_toMvPowerSeries`), and each is the unique continuous map extending the
polynomial one (`LinearMap.eq_toMvPowerSeries_of_continuous`). They are also the adic completions
of the polynomial maps along the ideal `(U_q | q ∈ K)`
(`MvPolynomial.adicCompletionFinsuppEquiv_map`). The polynomial identities transfer because
reading over power series is functorial and injective (`LinearMap.toMvPowerSeries_comp`,
`LinearMap.toMvPowerSeries_inj`); injectivity and surjectivity are proved separately, since a power
series need not be a polynomial.

**Homology.** When `∂_s ∘ ∂_s = 0`, the homology of `𝔄⁻(H, s)` is the `(U_q)`-adic completion of
the homology of `A⁻(H, s)`, by `LinearMap.toMvPowerSeriesHomologyEquiv` applied to the differential
of `A⁻(H, s)`: the complex `A⁻(H, s)` has finitely many generators over the Noetherian ring
`𝔽₂[U_q | q ∈ K]`. This is the passage from the polynomial complexes to the completed ones. When
every component carries exactly one `w` and one `z`, and `H` has no further basepoints, the latter
have the form of the complexes in the link surgery formula.

As in `TauCeti.LowDimTopology.Heegaard.Knot.LinkSurgery`, the coefficients count nonnegative
domains rather than holomorphic disks, and `∂ ∘ ∂ = 0` is a hypothesis.

## Main results

* `TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero_iff`:
  the completed differential squares to zero exactly when the completed minus differential does.
* `TauCeti.HeegaardRegionSystem.toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap`
  and `TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_injective`: the
  completed vertical map is an injective chain map.
* `TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryVerticalMap_surjective_iff`: it is onto
  exactly for large `s`.
* `TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryDifferential_comp_linkSurgeryInclusion`
  and `TauCeti.HeegaardRegionSystem.toMvPowerSeries_linkSurgeryInclusion_comp`: the completed
  inclusions are chain maps and compose.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317), §3.6 (the free modules over power
  series that describe the generalized Floer complexes of a link-minimal diagram) and §3.8 (their
  inclusion maps).
-/

public section

open MvPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {K : Type*} [Fintype K]

/-! ### The completed vertical map -/

section VerticalMap

variable {A : K → H.Generator → ℤ} {s : K → ℤ}

/-- **The completed vertical map** multiplies the coordinate at each generator `x` by the monomial
`U^{a(x)} = ∏_q U_q ^ max(A_q(x) - s_q, 0)`. -/
theorem toMvPowerSeries_linkSurgeryVerticalMap_apply (c : H.Generator → MvPowerSeries K (ZMod 2)) :
    (H.linkSurgeryVerticalMap A s).toMvPowerSeries c =
      fun x => (H.linkSurgeryShift A s x : MvPowerSeries K (ZMod 2)) * c x :=
  LinearMap.toMvPowerSeries_apply_of_map_single
    (fun x => by rw [linkSurgeryVerticalMap_single, one_mul]) c

/-- The completed vertical map is injective: the monomials `U^{a(x)}` are not zero divisors in
`𝔽₂⟦U_q⟧`. -/
theorem toMvPowerSeries_linkSurgeryVerticalMap_injective :
    Function.Injective (H.linkSurgeryVerticalMap A s).toMvPowerSeries :=
  LinearMap.toMvPowerSeries_injective_of_map_single
    (fun x => by rw [linkSurgeryVerticalMap_single, one_mul]) fun _ => linkSurgeryShift_ne_zero _

/-- The monomial `U^{a(x)}` is a unit in `𝔽₂⟦U_q⟧` exactly when `s` is at least every Alexander
grading of `x`. -/
theorem isUnit_coe_linkSurgeryShift_iff {x : H.Generator} :
    IsUnit (H.linkSurgeryShift A s x : MvPowerSeries K (ZMod 2)) ↔ ∀ q, A q x ≤ s q := by
  rw [linkSurgeryShift_def, isUnit_coe_prod_X_pow_iff]
  exact forall_congr' fun q => Int.toNat_eq_zero.trans sub_nonpos

/-- **Large `s`.** The completed vertical map is onto exactly when `s` is at least every Alexander
grading. -/
theorem toMvPowerSeries_linkSurgeryVerticalMap_surjective_iff :
    Function.Surjective (H.linkSurgeryVerticalMap A s).toMvPowerSeries ↔
      ∀ q x, A q x ≤ s q := by
  classical
  refine ⟨fun h q x => ?_, fun h => ?_⟩
  · obtain ⟨c, hc⟩ := h (Pi.single x 1)
    have hx := congr_fun hc x
    rw [toMvPowerSeries_linkSurgeryVerticalMap_apply, Pi.single_eq_same] at hx
    exact isUnit_coe_linkSurgeryShift_iff.mp (IsUnit.of_mul_eq_one _ hx) q
  · rw [linkSurgeryVerticalMap_eq_id h, LinearMap.toMvPowerSeries_id]
    exact Function.surjective_id

/-- **Small `s`.** The completed horizontal map, the completed vertical map for `-A` and `-s`, is
onto exactly when `s` is at most every Alexander grading. -/
theorem toMvPowerSeries_linkSurgeryVerticalMap_neg_surjective_iff :
    Function.Surjective (H.linkSurgeryVerticalMap (-A) (-s)).toMvPowerSeries ↔
      ∀ q x, s q ≤ A q x := by
  simp [toMvPowerSeries_linkSurgeryVerticalMap_surjective_iff]

end VerticalMap

/-! ### The completed inclusions -/

section Inclusion

variable {A : K → H.Generator → ℤ} {s s' s'' : K → ℤ}

/-- **The completed inclusion** `𝔄⁻(H, s) → 𝔄⁻(H, s')` multiplies the coordinate at each generator
`x` by the monomial `U^{a_s(x) - a_{s'}(x)}`. -/
theorem toMvPowerSeries_linkSurgeryInclusion_apply (c : H.Generator → MvPowerSeries K (ZMod 2)) :
    (H.linkSurgeryInclusion A s s').toMvPowerSeries c =
      fun x => (H.linkSurgeryInclusionShift A s s' x : MvPowerSeries K (ZMod 2)) * c x :=
  LinearMap.toMvPowerSeries_apply_of_map_single
    (fun x => by rw [linkSurgeryInclusion_single, one_mul]) c

/-- The completed inclusion is injective. -/
theorem toMvPowerSeries_linkSurgeryInclusion_injective :
    Function.Injective (H.linkSurgeryInclusion A s s').toMvPowerSeries :=
  LinearMap.toMvPowerSeries_injective_of_map_single
    (fun x => by rw [linkSurgeryInclusion_single, one_mul])
    fun _ => linkSurgeryInclusionShift_ne_zero _

/-- **The completed vertical map factors through the completed inclusions.** For `s ≤ s'`, the
completed vertical map of `𝔄⁻(H, s)` is the completed inclusion into `𝔄⁻(H, s')` followed by the
completed vertical map of `𝔄⁻(H, s')`. -/
theorem toMvPowerSeries_linkSurgeryVerticalMap_comp_linkSurgeryInclusion (h : s ≤ s') :
    (H.linkSurgeryVerticalMap A s').toMvPowerSeries ∘ₗ
        (H.linkSurgeryInclusion A s s').toMvPowerSeries =
      (H.linkSurgeryVerticalMap A s).toMvPowerSeries := by
  rw [← LinearMap.toMvPowerSeries_comp, linkSurgeryVerticalMap_comp_linkSurgeryInclusion h]

/-- **The completed inclusions compose.** For `s ≤ s' ≤ s''`, the completed inclusion of
`𝔄⁻(H, s)` into `𝔄⁻(H, s'')` is the composite of the completed inclusions through `𝔄⁻(H, s')`. -/
theorem toMvPowerSeries_linkSurgeryInclusion_comp (h : s ≤ s') (h' : s' ≤ s'') :
    (H.linkSurgeryInclusion A s' s'').toMvPowerSeries ∘ₗ
        (H.linkSurgeryInclusion A s s').toMvPowerSeries =
      (H.linkSurgeryInclusion A s s'').toMvPowerSeries := by
  rw [← LinearMap.toMvPowerSeries_comp, linkSurgeryInclusion_comp h h']

end Inclusion

/-! ### The completed differential -/

variable [Fintype Point] [DecidableEq Region] [Fintype Region]
  {χ : Region → ℤ} {ws zs : K → Finset Basepoint} {A : K → H.Generator → ℤ} {s s' : K → ℤ}

/-- **The completed differential of `𝔄⁻(H, s)`.** The coordinate at `y` of the completed
differential of `c` is the sum over the generators `x` of the coefficient
`TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient` from `x` to `y`, read as a power series,
times the coordinate of `c` at `x`. -/
theorem toMvPowerSeries_linkSurgeryDifferential_apply (c : H.Generator → MvPowerSeries K (ZMod 2))
    (y : H.Generator) :
    (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries c y =
      ∑ x, (H.linkSurgeryCoefficient χ ws A s x y : MvPowerSeries K (ZMod 2)) * c x := by
  simp only [LinearMap.toMvPowerSeries_apply, linkSurgeryDifferential_single_apply, one_mul]

section ChainMap

variable [Fintype Basepoint] [DecidableEq Basepoint]

/-- The completed minus differential of the diagram pointed at the basepoints `vs q` of each
component `q`, the variables of these basepoints identified with `U_q`: the coordinate at `y` is the
sum over `x` of the full coefficient evaluated at the component variables, read as a power series,
times the coordinate at `x`. -/
theorem toMvPowerSeries_aevalFullDifferential_componentVariable_apply
    (vs : K → Finset Basepoint) (c : H.Generator → MvPowerSeries K (ZMod 2)) (y : H.Generator) :
    (H.aevalFullDifferential χ (componentVariable vs)).toMvPowerSeries c y =
      ∑ x, (aeval (componentVariable vs) (H.fullCoefficient χ x y) : MvPowerSeries K (ZMod 2)) *
        c x := by
  simp only [LinearMap.toMvPowerSeries_apply, aevalFullDifferential_single_apply, one_mul]

/-- **The completed vertical map is a chain map.** For an Alexander multigrading `A`, the completed
vertical map intertwines the completed differential of `𝔄⁻(H, s)` with the completed minus
differential of the diagram pointed at the `w`'s, the variables of the `w`'s of each component `q`
identified with `U_q`. -/
theorem toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) :
    (H.aevalFullDifferential χ (componentVariable ws)).toMvPowerSeries ∘ₗ
        (H.linkSurgeryVerticalMap A s).toMvPowerSeries =
      (H.linkSurgeryVerticalMap A s).toMvPowerSeries ∘ₗ
        (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries := by
  rw [← LinearMap.toMvPowerSeries_comp, ← LinearMap.toMvPowerSeries_comp,
    aevalFullDifferential_comp_linkSurgeryVerticalMap hA]

/-- **The completed horizontal map is a chain map.** For an Alexander multigrading `A`, the
completed horizontal map, the completed vertical map for `-A` and `-s`, intertwines the completed
differential of `𝔄⁻(H, s)` with the completed minus differential of the diagram pointed at the
`z`'s, the variables of the `z`'s of each component `q` identified with `U_q`. -/
theorem toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap_neg
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) :
    (H.aevalFullDifferential χ (componentVariable zs)).toMvPowerSeries ∘ₗ
        (H.linkSurgeryVerticalMap (-A) (-s)).toMvPowerSeries =
      (H.linkSurgeryVerticalMap (-A) (-s)).toMvPowerSeries ∘ₗ
        (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries := by
  rw [← LinearMap.toMvPowerSeries_comp, ← LinearMap.toMvPowerSeries_comp,
    aevalFullDifferential_comp_linkSurgeryVerticalMap_neg hA]

/-- **The completed differential squares to zero exactly when the completed minus differential
does.** For an Alexander multigrading `A`, the completed differential of `𝔄⁻(H, s)` squares to zero
exactly when the completed minus differential of the diagram pointed at the `w`'s does. -/
theorem toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero_iff
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) :
    (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries ∘ₗ
        (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries = 0 ↔
      (H.aevalFullDifferential χ (componentVariable ws)).toMvPowerSeries ∘ₗ
        (H.aevalFullDifferential χ (componentVariable ws)).toMvPowerSeries = 0 := by
  rw [← LinearMap.toMvPowerSeries_comp, ← LinearMap.toMvPowerSeries_comp,
    LinearMap.toMvPowerSeries_eq_zero_iff, LinearMap.toMvPowerSeries_eq_zero_iff]
  exact linkSurgeryDifferential_comp_self_eq_zero_iff hA

/-- **The completed minus differentials pointed at the `z`'s and at the `w`'s square to zero
together.** For an Alexander multigrading `A`, the completed minus differential of the diagram
pointed at the `z`'s squares to zero exactly when that of the diagram pointed at the `w`'s does. -/
theorem toMvPowerSeries_aevalFullDifferential_comp_self_eq_zero_comm
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) :
    (H.aevalFullDifferential χ (componentVariable zs)).toMvPowerSeries ∘ₗ
        (H.aevalFullDifferential χ (componentVariable zs)).toMvPowerSeries = 0 ↔
      (H.aevalFullDifferential χ (componentVariable ws)).toMvPowerSeries ∘ₗ
        (H.aevalFullDifferential χ (componentVariable ws)).toMvPowerSeries = 0 := by
  rw [← LinearMap.toMvPowerSeries_comp, ← LinearMap.toMvPowerSeries_comp,
    LinearMap.toMvPowerSeries_eq_zero_iff, LinearMap.toMvPowerSeries_eq_zero_iff]
  exact aevalFullDifferential_comp_self_eq_zero_comm hA

omit [DecidableEq Basepoint] in
/-- **The completed differential squares to zero** whenever the full differential does. -/
theorem toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q)
    (h : H.fullDifferential χ ∘ₗ H.fullDifferential χ = 0) :
    (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries ∘ₗ
        (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries = 0 :=
  LinearMap.toMvPowerSeries_comp_self_eq_zero (linkSurgeryDifferential_comp_self_eq_zero hA h)

omit [Fintype Basepoint] [DecidableEq Basepoint] in
/-- **The completed inclusions are chain maps.** For an Alexander multigrading `A` and `s ≤ s'`,
the completed inclusion `𝔄⁻(H, s) → 𝔄⁻(H, s')` intertwines the completed differentials. -/
theorem toMvPowerSeries_linkSurgeryDifferential_comp_linkSurgeryInclusion [Finite Basepoint]
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) (h : s ≤ s') :
    (H.linkSurgeryDifferential χ ws A s').toMvPowerSeries ∘ₗ
        (H.linkSurgeryInclusion A s s').toMvPowerSeries =
      (H.linkSurgeryInclusion A s s').toMvPowerSeries ∘ₗ
        (H.linkSurgeryDifferential χ ws A s).toMvPowerSeries := by
  rw [← LinearMap.toMvPowerSeries_comp, ← LinearMap.toMvPowerSeries_comp,
    linkSurgeryDifferential_comp_linkSurgeryInclusion hA h]

/-- **The completed vertical map is a quasi-isomorphism for large `s`.** For an Alexander
multigrading `A` with the completed minus differential of the diagram pointed at the `w`'s squaring
to zero, and `s` at least every Alexander grading, the completed vertical map from `𝔄⁻(H, s)` to
the completed minus complex induces a bijection on homology: it is an isomorphism of complexes. -/
theorem homologyMap_toMvPowerSeries_linkSurgeryVerticalMap_bijective
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q)
    (hd : (H.aevalFullDifferential χ (componentVariable ws)).toMvPowerSeries ∘ₗ
      (H.aevalFullDifferential χ (componentVariable ws)).toMvPowerSeries = 0)
    (hs : ∀ q x, A q x ≤ s q) :
    Function.Bijective (LinearMap.homologyMap (H.linkSurgeryVerticalMap A s).toMvPowerSeries
      ((toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero_iff hA).mpr hd) hd
      (toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap hA).symm) :=
  LinearMap.homologyMap_bijective_of_bijective _ _ _ _
    ⟨toMvPowerSeries_linkSurgeryVerticalMap_injective,
      toMvPowerSeries_linkSurgeryVerticalMap_surjective_iff.mpr hs⟩

/-- **The completed horizontal map is a quasi-isomorphism for small `s`.** For an Alexander
multigrading `A` with the completed minus differential of the diagram pointed at the `w`'s squaring
to zero (so that the one pointed at the `z`'s does too), and `s` at most every Alexander grading,
the completed horizontal map from `𝔄⁻(H, s)` to the completed minus complex of the diagram pointed
at the `z`'s induces a bijection on homology: it is an isomorphism of complexes. -/
theorem homologyMap_toMvPowerSeries_linkSurgeryVerticalMap_neg_bijective
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q)
    (hd : (H.aevalFullDifferential χ (componentVariable ws)).toMvPowerSeries ∘ₗ
      (H.aevalFullDifferential χ (componentVariable ws)).toMvPowerSeries = 0)
    (hs : ∀ q x, s q ≤ A q x) :
    Function.Bijective (LinearMap.homologyMap (H.linkSurgeryVerticalMap (-A) (-s)).toMvPowerSeries
      ((toMvPowerSeries_linkSurgeryDifferential_comp_self_eq_zero_iff hA).mpr hd)
      ((toMvPowerSeries_aevalFullDifferential_comp_self_eq_zero_comm hA).mpr hd)
      (toMvPowerSeries_aevalFullDifferential_comp_linkSurgeryVerticalMap_neg hA).symm) :=
  LinearMap.homologyMap_bijective_of_bijective _ _ _ _
    ⟨toMvPowerSeries_linkSurgeryVerticalMap_injective,
      toMvPowerSeries_linkSurgeryVerticalMap_neg_surjective_iff.mpr hs⟩

end ChainMap

end HeegaardRegionSystem

end TauCeti
