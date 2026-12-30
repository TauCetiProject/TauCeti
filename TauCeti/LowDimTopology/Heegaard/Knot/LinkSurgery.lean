/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AlexanderGrading
public import TauCeti.LowDimTopology.Heegaard.Knot.Full.Basic
import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# The complexes `A⁻(H, s)` of the link surgery formula and their inclusion maps

Let `L = L₁ ∪ ⋯ ∪ L_ℓ` be a link, with components indexed by a finite type `K`, presented by a
multi-pointed Heegaard diagram `H` in which the component `q` carries the basepoints `ws q` (the
`w`'s) and `zs q` (the `z`'s), and let `A : K → H.Generator → ℤ` be an Alexander multigrading:
for every domain `D` from `x` to `y`,

`A_q(x) - A_q(y) = ∑_{z ∈ zs q} n_z(D) - ∑_{w ∈ ws q} n_w(D)`

(`TauCeti.HeegaardRegionSystem.componentAlexanderMultiplicity`). The link surgery formula of
Manolescu and Ozsváth computes the Heegaard Floer homology of the surgeries on `L` from a hypercube
of chain complexes whose vertices are generalized Floer complexes, one for each `s : K → ℤ`. This
file constructs a complex with one variable `U_q` for each component, written `A⁻(H, s)` here: the
free `𝔽₂[U_q | q ∈ K]`-module on the generators, with differential

`∂_s x = ∑_y ∑_D ∏_q U_q ^ E_q(D) y`,  `E_q(D) = ∑_{w ∈ ws q} n_w(D) + a_q(x) - a_q(y)`,

the sum over the nonnegative domains `D` of Maslov index one from `x` to `y`, where
`a_q(x) = max(A_q(x) - s_q, 0)`. The exponents are nonnegative because `n_z(D) ≥ 0`
(`TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient`,
`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential`).

**Relation to the generalized Floer complexes.** Suppose that `H` is link-minimal, that is, every
component carries exactly one `w` and one `z`, and that `H` has no further basepoints. Then
`A⁻(H, s)` has the form of the description of the **generalized Floer complex** as a free module in
§3.6 of Manolescu and Ozsváth. For other diagrams this is not in general their generalized Floer
complex, which is defined in their §3.2 as a subcomplex of `CFL⁻(H)`, over a ring with one variable
for each `w`, and which is not free in general. If a component carries several `w`'s, and every
`w` belongs to a component, then `A⁻(H, s)` has the form of the complex of their Remark 3.19, where
the variables of the `w`'s of each component are set equal. They point out that this complex is not
well behaved under index zero/three link stabilization, which turns it into the direct sum of two
such complexes, for two values of `s`. A `w` that belongs to no component (a free basepoint) gets
no variable here: its multiplicities do not enter the exponents, which amounts to setting its
variable equal to `1` (`TauCeti.HeegaardRegionSystem.componentVariable_eq_one`). With free
basepoints, `A⁻(H, s)` is therefore a further specialization, and not the complex of their
Remark 3.19 itself. The constructions below make sense for all diagrams, but the comparisons with
the maps of Manolescu and Ozsváth are for link-minimal ones.

For a knot, the basis element `U^k x` corresponds to the cell
`[x, -a(x) - k, A(x) - a(x) - k]` of the subcomplex
`A_s = C{max(i, j - s) ≤ 0}` of `CFK^∞` in `TauCeti.LowDimTopology.Heegaard.Knot.Surgery`, which
is how Manolescu and Ozsváth relate the two descriptions; that comparison, with the vertical,
horizontal and inclusion maps, is `TauCeti.LowDimTopology.Heegaard.Knot.Surgery.LinkSurgery`.

* **The vertical map.** Multiplying each generator `x` by `U^{a(x)} = ∏_q U_q ^ a_q(x)`
  (`TauCeti.HeegaardRegionSystem.linkSurgeryVerticalMap`) is an injective chain map from
  `A⁻(H, s)` to the minus complex of the diagram pointed at the `w`'s with the variables of the
  `w`'s of each component identified, the full differential evaluated at
  `X_b ↦ ∏_{q | b ∈ ws q} U_q` (`TauCeti.HeegaardRegionSystem.componentVariable`). This rests on
  the matrix identity `U^{a(y)} c_s(x, y) = U^{a(x)} c(x, y)`
  (`linkSurgeryShift_mul_linkSurgeryCoefficient`). Since multiplication by a monomial is injective,
  `∂_s` squares to zero exactly when that minus differential does
  (`linkSurgeryDifferential_comp_self_eq_zero_iff`), in particular when the full differential does
  (`linkSurgeryDifferential_comp_self_eq_zero`). The vertical map is onto exactly when `s` is at
  least every Alexander grading (`linkSurgeryVerticalMap_surjective_iff`). Its image consists of
  the chains whose coefficient of each `x` is divisible by `U^{a(x)}`
  (`mem_range_linkSurgeryVerticalMap_iff`).
* **Inclusions.** For `s ≤ s'`, multiplying `x` by `U^{a_s(x) - a_{s'}(x)}`
  (`TauCeti.HeegaardRegionSystem.linkSurgeryInclusion`) is an injective chain map
  `A⁻(H, s) → A⁻(H, s')` (`linkSurgeryDifferential_comp_linkSurgeryInclusion`), through which the
  vertical map of `s` factors (`linkSurgeryVerticalMap_comp_linkSurgeryInclusion`). These maps
  compose (`linkSurgeryInclusion_comp`, `linkSurgeryInclusion_self`), so for every family of values
  of `s` they form a commuting diagram. For a knot they correspond to the inclusions
  `A_s ⊆ A_{s'}`, and the vertical map to the map `v_s`. For a link, the inclusion that raises `s`
  beyond every Alexander grading on a sublink `M` is the first step of the map of Manolescu and
  Ozsváth along an edge of the surgery hypercube that increases `M`. Their map then identifies the
  target with a complex of the sublink `L - M`; that identification is not formalized here, except
  when `M` is the whole link, where the inclusion is the vertical map
  (`linkSurgeryInclusion_eq_linkSurgeryVerticalMap`).
* **Horizontal maps.** Exchanging the roles of the `w`'s and the `z`'s and negating `A` and `s`
  does not change the complex: `A⁻(H, s)` is the complex `A⁻(H, -s)` of the diagram with the
  basepoints exchanged and the Alexander multigrading `-A` (`linkSurgeryDifferential_neg`),
  because `a_q - b_q = A_q - s_q` for `b_q(x) = max(s_q - A_q(x), 0)`. In particular the minus
  differentials of the diagrams pointed at the `w`'s and at the `z`'s square to zero together
  (`aevalFullDifferential_comp_self_eq_zero_comm`). So the vertical map and the inclusions for `-A`
  give the other half of the maps. The **horizontal map** `x ↦ U^{b(x)} x`,
  the vertical map for `-A` and `-s` (`linkSurgeryShift_neg`), is an injective chain map from
  `A⁻(H, s)` to the minus complex of the diagram pointed at the `z`'s
  (`aevalFullDifferential_comp_linkSurgeryVerticalMap_neg`), onto exactly when `s` is at most every
  Alexander grading (`linkSurgeryVerticalMap_neg_surjective_iff`). For `s' ≤ s`, multiplying `x` by
  `U^{b_s(x) - b_{s'}(x)}` (`linkSurgeryInclusionShift_neg`) is an injective chain map
  `A⁻(H, s) → A⁻(H, s')` (`linkSurgeryDifferential_comp_linkSurgeryInclusion_neg`). Lowering `s`
  below every Alexander grading on a sublink `M` is the first step of the map of Manolescu and
  Ozsváth along an edge of the surgery hypercube for `M` with the opposite orientation; for a knot
  the horizontal map is the map of `A_s` to the chains of `CF⁻` of the diagram pointed at `z`.
* **Truncation.** On the components where `s` is at least every Alexander grading the complex no
  longer depends on `s`, and on the components where it is at most every Alexander grading the
  exponent of `U_q` counts the `z`'s instead of the `w`'s. Precisely, `A⁻(H, s) = A⁻(H, s')`
  whenever `s` and `s'` differ only on components where both are at least every Alexander grading
  (`linkSurgeryDifferential_eq_of_forall`), and if every component is beyond the Alexander gradings
  on one side, `A⁻(H, s)` is the minus complex of the diagram pointed, on each component, at its
  `w`'s or at its `z`'s (`linkSurgeryDifferential_eq_aevalFullDifferential`).

As for the other differentials of `TauCeti.HeegaardRegionSystem`, the coefficients count
nonnegative domains rather than holomorphic disks, and `∂ ∘ ∂ = 0` is a hypothesis rather than a
theorem. Manolescu and Ozsváth work over the power series ring `𝔽₂[[U_q]]`; the complexes here are
the polynomial ones, over `𝔽₂[U_q]`, as for the minus complex.

## Main definitions

* `TauCeti.HeegaardRegionSystem.componentVariable`: the value `∏_{q | b ∈ ws q} U_q` of the variable
  of the basepoint `b`.
* `TauCeti.HeegaardRegionSystem.linkSurgeryShift`: the monomial `U^{a(x)}`.
* `TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient` and
  `TauCeti.HeegaardRegionSystem.linkSurgeryDifferential`: the differential of `A⁻(H, s)`.
* `TauCeti.HeegaardRegionSystem.linkSurgeryVerticalMap`: the vertical map `x ↦ U^{a(x)} x`.
* `TauCeti.HeegaardRegionSystem.linkSurgeryInclusionShift`: the monomial `U^{a_s(x) - a_{s'}(x)}`.
* `TauCeti.HeegaardRegionSystem.linkSurgeryInclusion`: the inclusion `A⁻(H, s) → A⁻(H, s')`.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  [arXiv:1011.1317](https://arxiv.org/abs/1011.1317), §3.2 (the generalized Floer complexes), §3.6
  (their description by free modules for a link-minimal diagram, with the exponents `E_s(φ)`, and
  Remark 3.19 on other diagrams) and §3.8 (the inclusion maps).
* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), [arXiv:math/0410300](https://arxiv.org/abs/math/0410300) (the case of a knot).
-/

public section

open MvPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} {K : Type*}

section Variable

variable [Fintype K] [DecidableEq Basepoint]

/-- The value of the variable of the basepoint `b` in `𝔽₂[U_q | q ∈ K]` when the variables of the
basepoints `vs q` of each component `q` are identified with `U_q`: the product of the `U_q` over
the components `q` with `b ∈ vs q`. For a link diagram, in which every basepoint is a `w` of at
most one component, this is `U_q` for a `w` of the component `q` and `1` for the other
basepoints. -/
noncomputable def componentVariable (vs : K → Finset Basepoint) (b : Basepoint) :
    MvPolynomial K (ZMod 2) :=
  ∏ q ∈ Finset.univ.filter fun q => b ∈ vs q, X q

theorem componentVariable_def (vs : K → Finset Basepoint) (b : Basepoint) :
    componentVariable vs b = ∏ q ∈ Finset.univ.filter fun q => b ∈ vs q, X q :=
  (rfl)

/-- The variable of a basepoint lying in none of the sets `vs q` is `1`. -/
theorem componentVariable_eq_one {vs : K → Finset Basepoint} {b : Basepoint}
    (h : ∀ q, b ∉ vs q) : componentVariable vs b = 1 := by
  rw [componentVariable_def, Finset.filter_false_of_mem fun q _ => h q, Finset.prod_empty]

/-- The variable of a basepoint lying in `vs q` and in no other `vs q'` is `U_q`. -/
theorem componentVariable_eq_X {vs : K → Finset Basepoint} {b : Basepoint} {q : K}
    (hq : b ∈ vs q) (h : ∀ q', b ∈ vs q' → q' = q) : componentVariable vs b = X q := by
  have : Finset.univ.filter (fun q' => b ∈ vs q') = {q} := by
    ext q'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨h q', fun e => e ▸ hq⟩
  rw [componentVariable_def, this, Finset.prod_singleton]

/-- The monomial `∏_b X_b ^ m b` evaluated at the component variables is
`∏_q U_q ^ (∑_{b ∈ vs q} m b)`. -/
theorem prod_componentVariable_pow [Fintype Basepoint] (vs : K → Finset Basepoint)
    (m : Basepoint → ℕ) :
    ∏ b, componentVariable vs b ^ m b = ∏ q, X q ^ ∑ b ∈ vs q, m b := by
  simp_rw [componentVariable_def, ← Finset.prod_pow, Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- No product of powers of the component variables vanishes. -/
theorem prod_componentVariable_pow_ne_zero [Fintype Basepoint] (vs : K → Finset Basepoint)
    (m : Basepoint → ℕ) : ∏ b, componentVariable vs b ^ m b ≠ 0 := by
  rw [prod_componentVariable_pow]
  exact prod_X_pow_ne_zero _

end Variable

section Shift

variable [Fintype K]

variable (H) in
/-- The monomial `U^{a(x)} = ∏_q U_q ^ max(A_q(x) - s_q, 0)` of a generator `x`: the power of the
variables by which the vertical map of `A⁻(H, s)` multiplies `x`. -/
noncomputable def linkSurgeryShift (A : K → H.Generator → ℤ) (s : K → ℤ) (x : H.Generator) :
    MvPolynomial K (ZMod 2) :=
  ∏ q, X q ^ (A q x - s q).toNat

variable {A : K → H.Generator → ℤ} {s s' : K → ℤ}

theorem linkSurgeryShift_def (x : H.Generator) :
    H.linkSurgeryShift A s x = ∏ q, X q ^ (A q x - s q).toNat :=
  (rfl)

theorem linkSurgeryShift_ne_zero (x : H.Generator) : H.linkSurgeryShift A s x ≠ 0 :=
  prod_X_pow_ne_zero _

/-- `U^{a(x)} = 1` exactly when `s` is at least every Alexander grading of `x`. -/
theorem linkSurgeryShift_eq_one_iff {x : H.Generator} :
    H.linkSurgeryShift A s x = 1 ↔ ∀ q, A q x ≤ s q := by
  rw [linkSurgeryShift_def, prod_X_pow_eq_one_iff]
  exact forall_congr' fun q => by omega

/-- `U^{a(x)}` is a unit exactly when it is `1`, that is, when `s` is at least every Alexander
grading of `x`. -/
theorem isUnit_linkSurgeryShift_iff {x : H.Generator} :
    IsUnit (H.linkSurgeryShift A s x) ↔ ∀ q, A q x ≤ s q := by
  rw [← linkSurgeryShift_eq_one_iff]
  exact isUnit_prod_X_pow_iff

variable (H) in
/-- The monomial `U^{a_s(x) - a_{s'}(x)} = ∏_q U_q ^ (max(A_q(x) - s_q, 0) - max(A_q(x) - s'_q, 0))`
of a generator `x`, the exponents being subtracted in `ℕ`: the power of the variables by which the
inclusion of `A⁻(H, s)` into `A⁻(H, s')` multiplies `x`. -/
noncomputable def linkSurgeryInclusionShift (A : K → H.Generator → ℤ) (s s' : K → ℤ)
    (x : H.Generator) : MvPolynomial K (ZMod 2) :=
  ∏ q, X q ^ ((A q x - s q).toNat - (A q x - s' q).toNat)

theorem linkSurgeryInclusionShift_def (x : H.Generator) :
    H.linkSurgeryInclusionShift A s s' x =
      ∏ q, X q ^ ((A q x - s q).toNat - (A q x - s' q).toNat) :=
  (rfl)

theorem linkSurgeryInclusionShift_ne_zero (x : H.Generator) :
    H.linkSurgeryInclusionShift A s s' x ≠ 0 :=
  prod_X_pow_ne_zero _

/-- `U^{a_s(x) - a_{s'}(x)} = 1` exactly when, on every component, `s` is at least the Alexander
grading of `x` or at least `s'`. -/
theorem linkSurgeryInclusionShift_eq_one_iff {x : H.Generator} :
    H.linkSurgeryInclusionShift A s s' x = 1 ↔ ∀ q, A q x ≤ s q ∨ s' q ≤ s q := by
  rw [linkSurgeryInclusionShift_def, prod_X_pow_eq_one_iff]
  exact forall_congr' fun q => by omega

/-- `U^{a_s(x) - a_{s'}(x)} U^{a_{s'}(x)} = U^{a_s(x)} U^{a_{s'}(x) - a_s(x)}`: both are
`∏_q U_q ^ max(a_{s,q}(x), a_{s',q}(x))`. For `s ≤ s'` the right-hand factor
`U^{a_{s'}(x) - a_s(x)}` is `1` (`linkSurgeryInclusionShift_eq_one_iff`). -/
theorem linkSurgeryInclusionShift_mul_linkSurgeryShift (x : H.Generator) :
    H.linkSurgeryInclusionShift A s s' x * H.linkSurgeryShift A s' x =
      H.linkSurgeryShift A s x * H.linkSurgeryInclusionShift A s' s x := by
  rw [linkSurgeryInclusionShift_def, linkSurgeryInclusionShift_def, linkSurgeryShift_def,
    linkSurgeryShift_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← pow_add, ← pow_add]
  congr 1
  omega

end Shift

section VerticalMap

variable [Fintype K] {A : K → H.Generator → ℤ} {s : K → ℤ}

variable (H) in
/-- The **vertical map** of the complex `A⁻(H, s)`: the
`𝔽₂[U_q | q ∈ K]`-linear map of free modules on the generators sending `x` to `U^{a(x)} x`, with
`a_q(x) = max(A_q(x) - s_q, 0)`. It is a chain map to the minus complex of the diagram pointed at
the `w`'s (`TauCeti.HeegaardRegionSystem.aevalFullDifferential_comp_linkSurgeryVerticalMap`). -/
noncomputable def linkSurgeryVerticalMap (A : K → H.Generator → ℤ) (s : K → ℤ) :
    (H.Generator →₀ MvPolynomial K (ZMod 2)) →ₗ[MvPolynomial K (ZMod 2)]
      H.Generator →₀ MvPolynomial K (ZMod 2) :=
  Finsupp.linearCombination _ fun x => Finsupp.single x (H.linkSurgeryShift A s x)

@[simp]
theorem linkSurgeryVerticalMap_single (x : H.Generator) (a : MvPolynomial K (ZMod 2)) :
    H.linkSurgeryVerticalMap A s (Finsupp.single x a) =
      Finsupp.single x (a * H.linkSurgeryShift A s x) := by
  rw [linkSurgeryVerticalMap, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- The vertical map sends the generator `x` to `U^{a(x)} x`. -/
theorem linkSurgeryVerticalMap_single_one (x : H.Generator) :
    H.linkSurgeryVerticalMap A s (Finsupp.single x 1) =
      H.linkSurgeryShift A s x • Finsupp.single x 1 := by
  rw [linkSurgeryVerticalMap_single, one_mul, Finsupp.smul_single_one]

/-- The vertical map multiplies the coefficient of each generator `x` by `U^{a(x)}`. -/
theorem linkSurgeryVerticalMap_apply (c : H.Generator →₀ MvPolynomial K (ZMod 2))
    (x : H.Generator) : H.linkSurgeryVerticalMap A s c x = c x * H.linkSurgeryShift A s x :=
  Finsupp.linearCombination_single_apply_eq_mul _ c x

/-- The vertical map is injective: the monomials `U^{a(x)}` are not zero divisors. -/
theorem linkSurgeryVerticalMap_injective : Function.Injective (H.linkSurgeryVerticalMap A s) :=
  Finsupp.linearCombination_single_injective fun x =>
    (IsRegular.of_ne_zero (linkSurgeryShift_ne_zero x)).right

/-- When `s` is at least every Alexander grading, the vertical map is the identity. -/
theorem linkSurgeryVerticalMap_eq_id (h : ∀ q x, A q x ≤ s q) :
    H.linkSurgeryVerticalMap A s = LinearMap.id :=
  Finsupp.lhom_ext fun x a => by
    rw [linkSurgeryVerticalMap_single, linkSurgeryShift_eq_one_iff.mpr fun q => h q x, mul_one,
      LinearMap.id_apply]

/-- **Large `s`.** The vertical map is onto exactly when `s` is at least every Alexander grading. -/
theorem linkSurgeryVerticalMap_surjective_iff :
    Function.Surjective (H.linkSurgeryVerticalMap A s) ↔ ∀ q x, A q x ≤ s q := by
  refine ⟨fun h q x => ?_, fun h => by
    rw [linkSurgeryVerticalMap_eq_id h]
    exact Function.surjective_id⟩
  obtain ⟨c, hc⟩ := h (Finsupp.single x 1)
  have hx := congr($hc x)
  rw [linkSurgeryVerticalMap_apply, Finsupp.single_eq_same] at hx
  exact isUnit_linkSurgeryShift_iff.mp (IsUnit.of_mul_eq_one_right _ hx) q

/-- **The image of the vertical map** consists of the chains whose coefficient of each generator
`x` is divisible by `U^{a(x)}`. -/
theorem mem_range_linkSurgeryVerticalMap_iff {d : H.Generator →₀ MvPolynomial K (ZMod 2)} :
    d ∈ LinearMap.range (H.linkSurgeryVerticalMap A s) ↔
      ∀ x, H.linkSurgeryShift A s x ∣ d x :=
  Finsupp.mem_range_linearCombination_single_iff

end VerticalMap

section Inclusion

variable [Fintype K] {A : K → H.Generator → ℤ} {s s' s'' : K → ℤ}

variable (H) in
/-- The **inclusion** `A⁻(H, s) → A⁻(H, s')`, for `s ≤ s'`: the
`𝔽₂[U_q | q ∈ K]`-linear map sending `x` to `U^{a_s(x) - a_{s'}(x)} x`. For a knot it corresponds
to the inclusion `A_s ⊆ A_{s'}` of subcomplexes of `CFK^∞`. It is a chain map for `s ≤ s'`
(`TauCeti.HeegaardRegionSystem.linkSurgeryDifferential_comp_linkSurgeryInclusion`). -/
noncomputable def linkSurgeryInclusion (A : K → H.Generator → ℤ) (s s' : K → ℤ) :
    (H.Generator →₀ MvPolynomial K (ZMod 2)) →ₗ[MvPolynomial K (ZMod 2)]
      H.Generator →₀ MvPolynomial K (ZMod 2) :=
  Finsupp.linearCombination _ fun x => Finsupp.single x (H.linkSurgeryInclusionShift A s s' x)

@[simp]
theorem linkSurgeryInclusion_single (x : H.Generator) (a : MvPolynomial K (ZMod 2)) :
    H.linkSurgeryInclusion A s s' (Finsupp.single x a) =
      Finsupp.single x (a * H.linkSurgeryInclusionShift A s s' x) := by
  rw [linkSurgeryInclusion, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- The inclusion multiplies the coefficient of each generator `x` by `U^{a_s(x) - a_{s'}(x)}`. -/
theorem linkSurgeryInclusion_apply (c : H.Generator →₀ MvPolynomial K (ZMod 2))
    (x : H.Generator) :
    H.linkSurgeryInclusion A s s' c x = c x * H.linkSurgeryInclusionShift A s s' x :=
  Finsupp.linearCombination_single_apply_eq_mul _ c x

/-- The inclusion is injective. -/
theorem linkSurgeryInclusion_injective : Function.Injective (H.linkSurgeryInclusion A s s') :=
  Finsupp.linearCombination_single_injective fun _ =>
    (IsRegular.of_ne_zero (linkSurgeryInclusionShift_ne_zero _)).right

/-- **The vertical map factors through the inclusions.** For `s ≤ s'`, the vertical map of
`A⁻(H, s)` is the inclusion into `A⁻(H, s')` followed by the vertical map of `A⁻(H, s')`. -/
theorem linkSurgeryVerticalMap_comp_linkSurgeryInclusion (h : s ≤ s') :
    H.linkSurgeryVerticalMap A s' ∘ₗ H.linkSurgeryInclusion A s s' =
      H.linkSurgeryVerticalMap A s :=
  Finsupp.lhom_ext fun x a => by
    rw [LinearMap.comp_apply, linkSurgeryInclusion_single, linkSurgeryVerticalMap_single,
      linkSurgeryVerticalMap_single, mul_assoc, linkSurgeryInclusionShift_mul_linkSurgeryShift,
      linkSurgeryInclusionShift_eq_one_iff.mpr fun q => .inr (h q), mul_one]

/-- **The inclusions compose.** For `s ≤ s' ≤ s''`, the inclusion of `A⁻(H, s)` into
`A⁻(H, s'')` is the composite of the inclusions through `A⁻(H, s')`. -/
theorem linkSurgeryInclusion_comp (h : s ≤ s') (h' : s' ≤ s'') :
    H.linkSurgeryInclusion A s' s'' ∘ₗ H.linkSurgeryInclusion A s s' =
      H.linkSurgeryInclusion A s s'' :=
  LinearMap.ext fun c => linkSurgeryVerticalMap_injective (s := s'') <| by
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (H.linkSurgeryVerticalMap A s''),
      linkSurgeryVerticalMap_comp_linkSurgeryInclusion h', ← LinearMap.comp_apply,
      linkSurgeryVerticalMap_comp_linkSurgeryInclusion h, ← LinearMap.comp_apply,
      linkSurgeryVerticalMap_comp_linkSurgeryInclusion (h.trans h')]

/-- **Inclusion into large `s'`.** When `s'` is at least every Alexander grading, the inclusion of
`A⁻(H, s)` into `A⁻(H, s')` is the vertical map of `A⁻(H, s)`. -/
theorem linkSurgeryInclusion_eq_linkSurgeryVerticalMap (h : ∀ q x, A q x ≤ s' q) :
    H.linkSurgeryInclusion A s s' = H.linkSurgeryVerticalMap A s :=
  Finsupp.lhom_ext fun x a => by
    have hx := linkSurgeryInclusionShift_mul_linkSurgeryShift (H := H) (A := A) (s := s)
      (s' := s') x
    rw [linkSurgeryShift_eq_one_iff.mpr fun q => h q x,
      linkSurgeryInclusionShift_eq_one_iff.mpr fun q => .inl (h q x), mul_one, mul_one] at hx
    rw [linkSurgeryInclusion_single, linkSurgeryVerticalMap_single, hx]

/-- **Independence of `s` on saturated components.** If `s` and `s'` agree except on components
where `s` is at least every Alexander grading, the inclusion of `A⁻(H, s)` into `A⁻(H, s')` is the
identity. This is not the sublink localization of Manolescu and Ozsváth, which is not formalized
here. -/
theorem linkSurgeryInclusion_eq_id (h : ∀ q, s q = s' q ∨ ∀ x, A q x ≤ s q) :
    H.linkSurgeryInclusion A s s' = LinearMap.id :=
  Finsupp.lhom_ext fun x a => by
    rw [linkSurgeryInclusion_single, LinearMap.id_apply,
      linkSurgeryInclusionShift_eq_one_iff.mpr fun q => (h q).symm.imp (· x) Eq.ge, mul_one]

/-- The inclusion of `A⁻(H, s)` into itself is the identity. -/
@[simp]
theorem linkSurgeryInclusion_self : H.linkSurgeryInclusion A s s = LinearMap.id :=
  linkSurgeryInclusion_eq_id fun _ => .inl rfl

end Inclusion

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype K]

section Coefficient

variable (H) in
/-- The coefficient of the generator `y` in the differential of `x` in the complex `A⁻(H, s)` with
one variable for each component: the sum of the monomials `∏_q U_q ^ E_q(D)`, with
`E_q(D) = ∑_{w ∈ ws q} n_w(D) + a_q(x) - a_q(y)` and `a_q(x) = max(A_q(x) - s_q, 0)`, over the
nonnegative domains `D` of Maslov index one from `x` to `y`. For an Alexander multigrading `A` the
exponents `E_q(D)` are nonnegative. As for the full coefficient, this is meaningful when finitely
many domains are counted; for an infinite set the coefficient is `0`. -/
noncomputable def linkSurgeryCoefficient (χ : Region → ℤ) (ws : K → Finset Basepoint)
    (A : K → H.Generator → ℤ) (s : K → ℤ) (x y : H.Generator) : MvPolynomial K (ZMod 2) :=
  ∑ᶠ D ∈ H.minusDomains χ x y,
    ∏ q, X q ^ (∑ b ∈ ws q, D (H.basepoint b) + (A q x - s q).toNat - (A q y - s q).toNat).toNat

variable {χ : Region → ℤ} {ws zs : K → Finset Basepoint} {A : K → H.Generator → ℤ}
  {s s' s'' : K → ℤ} {x y : H.Generator}

theorem linkSurgeryCoefficient_def : H.linkSurgeryCoefficient χ ws A s x y =
    ∑ᶠ D ∈ H.minusDomains χ x y, ∏ q,
      X q ^ (∑ b ∈ ws q, D (H.basepoint b) + (A q x - s q).toNat - (A q y - s q).toNat).toNat :=
  (rfl)

/-- When infinitely many domains are counted, the coefficient is `0`. -/
theorem linkSurgeryCoefficient_eq_zero_of_infinite (h : (H.minusDomains χ x y).Infinite) :
    H.linkSurgeryCoefficient χ ws A s x y = 0 :=
  finsum_mem_eq_zero_of_infinite <| by
    rwa [Set.inter_eq_left.mpr fun D _ => Function.mem_support.mpr <| prod_X_pow_ne_zero _]

omit [Fintype K] in
/-- The multiplicities of a nonnegative domain at a set of basepoints are nonnegative, so their sum
is the sum of their truncations to `ℕ`. -/
private theorem cast_sum_toNat_basepoint_of_mem_minusDomains
    {D : Region → ℤ} (hD : D ∈ H.minusDomains χ x y) (vs : Finset Basepoint) :
    ((∑ b ∈ vs, (D (H.basepoint b)).toNat : ℕ) : ℤ) = ∑ b ∈ vs, D (H.basepoint b) := by
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun b _ =>
    Int.toNat_of_nonneg (basepoint_nonneg_of_mem_minusDomains hD b)

omit [Fintype K] in
/-- **The exponents of the differential of `A⁻(H, s)`.** For an Alexander multigrading `A` and
a nonnegative domain `D` from `x` to `y`, `a_q(y) + E_q(D) = a_q(x) + ∑_{w ∈ ws q} n_w(D)`: the
integer `E_q(D)` is nonnegative because `n_z(D) ≥ 0` for the `z`'s of `q`. -/
private theorem toNat_add_toNat_eq
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q)
    {D : Region → ℤ} (hD : D ∈ H.minusDomains χ x y) (q : K) :
    (A q y - s q).toNat +
        (∑ b ∈ ws q, D (H.basepoint b) + (A q x - s q).toNat - (A q y - s q).toNat).toNat =
      (A q x - s q).toNat + ∑ b ∈ ws q, (D (H.basepoint b)).toNat := by
  have hxy := hA (mem_minusDomains_iff.mp hD).1 q
  rw [componentAlexanderMultiplicity_apply] at hxy
  have hz : 0 ≤ ∑ b ∈ zs q, D (H.basepoint b) :=
    Finset.sum_nonneg fun b _ => basepoint_nonneg_of_mem_minusDomains hD b
  have hw := cast_sum_toNat_basepoint_of_mem_minusDomains hD (ws q)
  omega

/-- **The coefficients of `A⁻(H, s)` are conjugate to the minus coefficients.** For an
Alexander multigrading `A`, `U^{a(y)} c_s(x, y) = U^{a(x)} c(x, y)`, where `c_s` is the coefficient
of `A⁻(H, s)` and `c` is the full coefficient with each variable `X_b` evaluated at
`∏_{q | b ∈ ws q} U_q`. -/
theorem linkSurgeryShift_mul_linkSurgeryCoefficient [Fintype Basepoint] [DecidableEq Basepoint]
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) (x y : H.Generator) :
    H.linkSurgeryShift A s y * H.linkSurgeryCoefficient χ ws A s x y =
      H.linkSurgeryShift A s x * aeval (componentVariable ws) (H.fullCoefficient χ x y) := by
  by_cases hfin : (H.minusDomains χ x y).Finite
  · rw [linkSurgeryCoefficient_def, aeval_fullCoefficient_of_finite _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [Set.Finite.mem_toFinset] at hD
    rw [prod_componentVariable_pow, linkSurgeryShift_def, linkSurgeryShift_def,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← pow_add, ← pow_add, toNat_add_toNat_eq hA hD q]
  · rw [linkSurgeryCoefficient_eq_zero_of_infinite hfin, fullCoefficient_eq_zero_of_infinite hfin,
      map_zero, mul_zero, mul_zero]

end Coefficient

variable {χ : Region → ℤ} {ws zs : K → Finset Basepoint} {A : K → H.Generator → ℤ}
  {s s' s'' : K → ℤ}

section Differential

variable (H) in
/-- The differential of the complex `A⁻(H, s)` of a link diagram with one variable for each
component: the `𝔽₂[U_q | q ∈ K]`-linear endomorphism of the free module on the generators whose
coefficient from `x` to `y` is `TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient`.

If `H` is link-minimal, with one `w` and one `z` on each component, and has no further basepoints,
this has the form of the differential of the **generalized Floer complex** in its description as a
free module by Manolescu and Ozsváth (arXiv:1011.1317, §3.6). If a component has several `w`'s,
their variables are set equal, as in Remark 3.19 there, and the complex is in general not the
generalized Floer complex. The variable of a `w` that belongs to no component (a free basepoint)
is set equal to `1`, so with free basepoints this is a further specialization of the complex of
that remark. -/
noncomputable def linkSurgeryDifferential (χ : Region → ℤ) (ws : K → Finset Basepoint)
    (A : K → H.Generator → ℤ) (s : K → ℤ) :
    (H.Generator →₀ MvPolynomial K (ZMod 2)) →ₗ[MvPolynomial K (ZMod 2)]
      H.Generator →₀ MvPolynomial K (ZMod 2) :=
  Finsupp.linearCombination _ fun x =>
    Finsupp.equivFunOnFinite.symm (H.linkSurgeryCoefficient χ ws A s x)

/-- The matrix coefficients of the differential of `A⁻(H, s)` are the polynomials
`TauCeti.HeegaardRegionSystem.linkSurgeryCoefficient`. -/
@[simp]
theorem linkSurgeryDifferential_single_apply (x y : H.Generator) (a : MvPolynomial K (ZMod 2)) :
    H.linkSurgeryDifferential χ ws A s (Finsupp.single x a) y =
      a * H.linkSurgeryCoefficient χ ws A s x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_single_apply _ x y a

/-- The coefficient of `y` in the differential of `A⁻(H, s)` applied to a chain `c`. -/
theorem linkSurgeryDifferential_apply (c : H.Generator →₀ MvPolynomial K (ZMod 2))
    (y : H.Generator) :
    H.linkSurgeryDifferential χ ws A s c y =
      c.sum fun x a => a * H.linkSurgeryCoefficient χ ws A s x y :=
  Finsupp.linearCombination_equivFunOnFinite_symm_apply _ c y

end Differential


section ChainMap

variable [Fintype Basepoint] [DecidableEq Basepoint]

/-- **The vertical map is a chain map.** For an Alexander multigrading `A`, the vertical map
`x ↦ U^{a(x)} x` intertwines the differential of `A⁻(H, s)` with the minus differential of the
diagram pointed at the `w`'s, the full differential with each variable `X_b` evaluated at
`∏_{q | b ∈ ws q} U_q`. -/
theorem aevalFullDifferential_comp_linkSurgeryVerticalMap
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) :
    H.aevalFullDifferential χ (componentVariable ws) ∘ₗ H.linkSurgeryVerticalMap A s =
      H.linkSurgeryVerticalMap A s ∘ₗ H.linkSurgeryDifferential χ ws A s := by
  refine Finsupp.lhom_ext fun x a => Finsupp.ext fun y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, linkSurgeryVerticalMap_single,
    aevalFullDifferential_single_apply, linkSurgeryVerticalMap_apply,
    linkSurgeryDifferential_single_apply, mul_assoc, mul_assoc,
    mul_comm (H.linkSurgeryCoefficient χ ws A s x y),
    linkSurgeryShift_mul_linkSurgeryCoefficient hA]

/-- **`∂_s ∘ ∂_s = 0` exactly when the minus differential squares to zero.** For an Alexander
multigrading `A`, the differential of the complex `A⁻(H, s)` squares to zero
exactly when the minus differential of the diagram pointed at the `w`'s, with the variables of
the `w`'s of each component identified, does. -/
theorem linkSurgeryDifferential_comp_self_eq_zero_iff
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) :
    H.linkSurgeryDifferential χ ws A s ∘ₗ H.linkSurgeryDifferential χ ws A s = 0 ↔
      H.aevalFullDifferential χ (componentVariable ws) ∘ₗ
        H.aevalFullDifferential χ (componentVariable ws) = 0 := by
  -- The vertical map intertwines the two differentials and is injective, and every chain becomes
  -- a chain in its image after multiplication by a monomial.
  have hV := aevalFullDifferential_comp_linkSurgeryVerticalMap (χ := χ) (s := s) hA
  -- The vertical map intertwines the squares of the two differentials.
  have key (c : H.Generator →₀ MvPolynomial K (ZMod 2)) :
      H.aevalFullDifferential χ (componentVariable ws)
          (H.aevalFullDifferential χ (componentVariable ws) (H.linkSurgeryVerticalMap A s c)) =
        H.linkSurgeryVerticalMap A s
          (H.linkSurgeryDifferential χ ws A s (H.linkSurgeryDifferential χ ws A s c)) := by
    rw [← LinearMap.comp_apply _ (H.linkSurgeryVerticalMap A s), hV, LinearMap.comp_apply,
      ← LinearMap.comp_apply _ (H.linkSurgeryVerticalMap A s), hV, LinearMap.comp_apply]
  refine ⟨fun hd => Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_, fun he => ?_⟩
  · -- `U^{a(x)} x` is in the image of the vertical map, and chains have no torsion.
    have h := key (Finsupp.single x 1)
    rw [← LinearMap.comp_apply (H.linkSurgeryDifferential χ ws A s), hd, LinearMap.zero_apply,
      map_zero, linkSurgeryVerticalMap_single_one, map_smul, map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (linkSurgeryShift_ne_zero x)
  · refine LinearMap.ext fun c => linkSurgeryVerticalMap_injective (A := A) (s := s) ?_
    rw [LinearMap.comp_apply, ← key, ← LinearMap.comp_apply, he, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]

omit [DecidableEq Basepoint] in
/-- **`∂_s ∘ ∂_s = 0` when the full differential squares to zero**, for an Alexander
multigrading `A`. -/
theorem linkSurgeryDifferential_comp_self_eq_zero
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q)
    (h : H.fullDifferential χ ∘ₗ H.fullDifferential χ = 0) :
    H.linkSurgeryDifferential χ ws A s ∘ₗ H.linkSurgeryDifferential χ ws A s = 0 := by
  classical
  exact (linkSurgeryDifferential_comp_self_eq_zero_iff hA).mpr
    (aevalFullDifferential_comp_self_eq_zero _ h)

omit [Fintype Basepoint] [DecidableEq Basepoint] in
/-- **The inclusions are chain maps.** For an Alexander multigrading `A` and `s ≤ s'`, the
inclusion of `A⁻(H, s)` into `A⁻(H, s')` intertwines their differentials. -/
theorem linkSurgeryDifferential_comp_linkSurgeryInclusion [Finite Basepoint]
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) (h : s ≤ s') :
    H.linkSurgeryDifferential χ ws A s' ∘ₗ H.linkSurgeryInclusion A s s' =
      H.linkSurgeryInclusion A s s' ∘ₗ H.linkSurgeryDifferential χ ws A s := by
  classical
  have := Fintype.ofFinite Basepoint
  -- Both sides agree after the injective vertical map of `A⁻(H, s')`.
  have hcomp : H.linkSurgeryVerticalMap A s' ∘ₗ
      (H.linkSurgeryDifferential χ ws A s' ∘ₗ H.linkSurgeryInclusion A s s') =
      H.linkSurgeryVerticalMap A s' ∘ₗ
        (H.linkSurgeryInclusion A s s' ∘ₗ H.linkSurgeryDifferential χ ws A s) := by
    rw [← LinearMap.comp_assoc, ← aevalFullDifferential_comp_linkSurgeryVerticalMap hA,
      LinearMap.comp_assoc, linkSurgeryVerticalMap_comp_linkSurgeryInclusion h,
      aevalFullDifferential_comp_linkSurgeryVerticalMap hA,
      ← linkSurgeryVerticalMap_comp_linkSurgeryInclusion h, LinearMap.comp_assoc]
  exact LinearMap.ext fun c => linkSurgeryVerticalMap_injective congr($hcomp c)

end ChainMap

section Truncation

/-- **Independence of `s` on saturated components.** The complex `A⁻(H, s)` depends on `s`
only through the components where `s` is not at least every Alexander grading: if `s` and `s'`
differ only on components where both are at least every Alexander grading, then
`A⁻(H, s) = A⁻(H, s')`. This is not the sublink localization of Manolescu and Ozsváth, which is not
formalized here. -/
theorem linkSurgeryDifferential_eq_of_forall
    (h : ∀ q, s q = s' q ∨ ∀ x, A q x ≤ s q ∧ A q x ≤ s' q) :
    H.linkSurgeryDifferential χ ws A s = H.linkSurgeryDifferential χ ws A s' := by
  have hx (q : K) (x : H.Generator) : (A q x - s q).toNat = (A q x - s' q).toNat := by
    rcases h q with hq | hq
    · rw [hq]
    · have := hq x
      omega
  have hc : H.linkSurgeryCoefficient χ ws A s = H.linkSurgeryCoefficient χ ws A s' := by
    funext x y
    simp only [linkSurgeryCoefficient_def, hx]
  simp only [linkSurgeryDifferential, hc]

variable [Fintype Basepoint] [DecidableEq Basepoint] [DecidableEq K]

/-- **Truncation.** Let `S` be a set of components on which `s` is at most every Alexander grading,
`s` being at least every Alexander grading on the other components. Then the exponent of `U_q` in
the differential of `A⁻(H, s)` counts the `z`'s of `q` for `q ∈ S` and its `w`'s otherwise:
`A⁻(H, s)` is the minus complex of the diagram pointed at the `z`'s of the components of `S` and
the `w`'s of the others, the full differential with each variable `X_b` evaluated at the product of
the `U_q` over these components containing `b`. Only the Alexander relations of the components of
`S` are used. -/
theorem linkSurgeryDifferential_eq_aevalFullDifferential (S : Finset K)
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q ∈ S, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q)
    (hS : ∀ q ∈ S, ∀ x, s q ≤ A q x) (hSc : ∀ q ∉ S, ∀ x, A q x ≤ s q) :
    H.linkSurgeryDifferential χ ws A s =
      H.aevalFullDifferential χ (componentVariable fun q => if q ∈ S then zs q else ws q) := by
  refine Finsupp.lhom_ext fun x a => Finsupp.ext fun y => ?_
  rw [linkSurgeryDifferential_single_apply, aevalFullDifferential_single_apply,
    aeval_fullCoefficient _ (prod_componentVariable_pow_ne_zero _), linkSurgeryCoefficient_def]
  congr 1
  refine finsum_mem_congr rfl fun D hD => ?_
  rw [prod_componentVariable_pow]
  refine Finset.prod_congr rfl fun q _ => ?_
  congr 1
  have hw := cast_sum_toNat_basepoint_of_mem_minusDomains hD (ws q)
  split_ifs with hq
  · have hz := cast_sum_toNat_basepoint_of_mem_minusDomains hD (zs q)
    have hxy := hA (mem_minusDomains_iff.mp hD).1 q hq
    rw [componentAlexanderMultiplicity_apply] at hxy
    have := hS q hq x
    have := hS q hq y
    omega
  · have := hSc q hq x
    have := hSc q hq y
    omega

omit [DecidableEq K] in
/-- **Large `s`.** When `s` is at least every Alexander grading, `A⁻(H, s)` is the minus complex of
the diagram pointed at the `w`'s, with the variables of the `w`'s of each component identified. -/
theorem linkSurgeryDifferential_eq_aevalFullDifferential_of_forall_le
    (h : ∀ q x, A q x ≤ s q) :
    H.linkSurgeryDifferential χ ws A s = H.aevalFullDifferential χ (componentVariable ws) := by
  classical
  simpa using linkSurgeryDifferential_eq_aevalFullDifferential (zs := ws) ∅
    (fun _ q hq => absurd hq (Finset.notMem_empty q))
    (fun q hq => absurd hq (Finset.notMem_empty q)) fun q _ => h q

omit [Fintype Basepoint] [DecidableEq Basepoint] [DecidableEq K] in
/-- **The vertical map into large `s'` is a chain map.** For an Alexander multigrading `A` and `s'`
at least every Alexander grading, the vertical map `x ↦ U^{a_s(x)} x` intertwines the differential
of `A⁻(H, s)` with the one of `A⁻(H, s')`, the minus complex of the diagram pointed at the `w`'s. -/
theorem linkSurgeryDifferential_comp_linkSurgeryVerticalMap_of_forall_le [Finite Basepoint]
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q)
    (h : ∀ q x, A q x ≤ s' q) :
    H.linkSurgeryDifferential χ ws A s' ∘ₗ H.linkSurgeryVerticalMap A s =
      H.linkSurgeryVerticalMap A s ∘ₗ H.linkSurgeryDifferential χ ws A s := by
  classical
  have := Fintype.ofFinite Basepoint
  rw [linkSurgeryDifferential_eq_aevalFullDifferential_of_forall_le h]
  exact aevalFullDifferential_comp_linkSurgeryVerticalMap hA

omit [DecidableEq K] in
/-- **Small `s`.** For an Alexander multigrading `A` and `s` at most every Alexander grading,
`A⁻(H, s)` is the minus complex of the diagram pointed at the `z`'s, with the variables of the
`z`'s of each component identified. -/
theorem linkSurgeryDifferential_eq_aevalFullDifferential_of_forall_ge
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q)
    (h : ∀ q x, s q ≤ A q x) :
    H.linkSurgeryDifferential χ ws A s = H.aevalFullDifferential χ (componentVariable zs) := by
  classical
  simpa using linkSurgeryDifferential_eq_aevalFullDifferential Finset.univ
    (fun hD q _ => hA hD q) (fun q _ => h q) fun q hq => absurd (Finset.mem_univ q) hq

end Truncation

section Horizontal

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- `U^{a(x)}` for the multigrading `-A` and `-s` is `U^{b(x)} = ∏_q U_q ^ max(s_q - A_q(x), 0)`,
the monomial by which the horizontal map of `A⁻(H, s)` multiplies `x`. -/
theorem linkSurgeryShift_neg (x : H.Generator) :
    H.linkSurgeryShift (-A) (-s) x = ∏ q, X q ^ (s q - A q x).toNat := by
  simp only [linkSurgeryShift_def, Pi.neg_apply, neg_sub_neg]

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- The monomial of the inclusion for the multigrading `-A` from `-s` to `-s'` is
`∏_q U_q ^ (max(s_q - A_q(x), 0) - max(s'_q - A_q(x), 0))`. -/
theorem linkSurgeryInclusionShift_neg (x : H.Generator) :
    H.linkSurgeryInclusionShift (-A) (-s) (-s') x =
      ∏ q, X q ^ ((s q - A q x).toNat - (s' q - A q x).toNat) := by
  simp only [linkSurgeryInclusionShift_def, Pi.neg_apply, neg_sub_neg]

omit [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype K] in
/-- `-A` is an Alexander multigrading for the diagram with the `w`'s and the `z`'s exchanged. -/
private theorem neg_sub_neg_eq_componentAlexanderMultiplicity
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q)
    {x y : H.Generator} {D : Region → ℤ} (hD : H.IsDomainBetween x y D) (q : K) :
    (-A) q x - (-A) q y = H.componentAlexanderMultiplicity zs ws D q := by
  have := hA hD q
  simp only [componentAlexanderMultiplicity_apply, Pi.neg_apply] at this ⊢
  omega

/-- **Exchanging the `w`'s and the `z`'s.** For an Alexander multigrading `A`, the
complex `A⁻(H, s)` is the complex `A⁻(H, -s)` of the same diagram with the roles of the
`w`'s and the `z`'s exchanged and the Alexander multigrading `-A`. With
`b_q(x) = max(s_q - A_q(x), 0)`, the exponent `E_q(D) = ∑_{w ∈ ws q} n_w(D) + a_q(x) - a_q(y)` is
also `∑_{z ∈ zs q} n_z(D) + b_q(x) - b_q(y)`, because `a_q - b_q = A_q - s_q`. -/
theorem linkSurgeryDifferential_neg
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) :
    H.linkSurgeryDifferential χ zs (-A) (-s) = H.linkSurgeryDifferential χ ws A s := by
  have hc : H.linkSurgeryCoefficient χ zs (-A) (-s) = H.linkSurgeryCoefficient χ ws A s := by
    funext x y
    rw [linkSurgeryCoefficient_def, linkSurgeryCoefficient_def]
    refine finsum_mem_congr rfl fun D hD => Finset.prod_congr rfl fun q _ => ?_
    have hxy := hA (mem_minusDomains_iff.mp hD).1 q
    rw [componentAlexanderMultiplicity_apply] at hxy
    simp only [Pi.neg_apply]
    congr 2
    omega
  simp only [linkSurgeryDifferential, hc]

/-- **The horizontal map is a chain map.** For an Alexander multigrading `A`, the horizontal map
`x ↦ U^{b(x)} x` of `A⁻(H, s)`, with `b_q(x) = max(s_q - A_q(x), 0)` (the vertical map for the
multigrading `-A` and `-s`), intertwines the differential of `A⁻(H, s)` with the minus differential
of the diagram pointed at the `z`'s, the full differential with each variable `X_b` evaluated at
`∏_{q | b ∈ zs q} U_q`. -/
theorem aevalFullDifferential_comp_linkSurgeryVerticalMap_neg [Fintype Basepoint]
    [DecidableEq Basepoint]
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) :
    H.aevalFullDifferential χ (componentVariable zs) ∘ₗ H.linkSurgeryVerticalMap (-A) (-s) =
      H.linkSurgeryVerticalMap (-A) (-s) ∘ₗ H.linkSurgeryDifferential χ ws A s := by
  rw [← linkSurgeryDifferential_neg hA]
  exact aevalFullDifferential_comp_linkSurgeryVerticalMap
    (neg_sub_neg_eq_componentAlexanderMultiplicity hA)

/-- **Exchanging the `w`'s and the `z`'s preserves `∂ ∘ ∂ = 0`.** For an Alexander multigrading
`A`, the minus differential of the diagram pointed at the `z`'s squares to zero exactly when that of
the diagram pointed at the `w`'s does: both are equivalent to `∂_s ∘ ∂_s = 0` for `A⁻(H, s)`. -/
theorem aevalFullDifferential_comp_self_eq_zero_comm [Fintype Basepoint] [DecidableEq Basepoint]
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) :
    H.aevalFullDifferential χ (componentVariable zs) ∘ₗ
        H.aevalFullDifferential χ (componentVariable zs) = 0 ↔
      H.aevalFullDifferential χ (componentVariable ws) ∘ₗ
        H.aevalFullDifferential χ (componentVariable ws) = 0 := by
  rw [← linkSurgeryDifferential_comp_self_eq_zero_iff (s := -0)
    (neg_sub_neg_eq_componentAlexanderMultiplicity hA), linkSurgeryDifferential_neg hA]
  exact linkSurgeryDifferential_comp_self_eq_zero_iff hA

/-- **The horizontal map into small `s'` is a chain map.** For an Alexander multigrading `A` and
`s'` at most every Alexander grading, the horizontal map `x ↦ U^{b_s(x)} x` of `A⁻(H, s)`, with
`b_{s,q}(x) = max(s_q - A_q(x), 0)`, intertwines the differential of `A⁻(H, s)` with the one of
`A⁻(H, s')`, the minus complex of the diagram pointed at the `z`'s. -/
theorem linkSurgeryDifferential_comp_linkSurgeryVerticalMap_neg_of_forall_ge [Finite Basepoint]
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q)
    (h : ∀ q x, s' q ≤ A q x) :
    H.linkSurgeryDifferential χ ws A s' ∘ₗ H.linkSurgeryVerticalMap (-A) (-s) =
      H.linkSurgeryVerticalMap (-A) (-s) ∘ₗ H.linkSurgeryDifferential χ ws A s := by
  classical
  have := Fintype.ofFinite Basepoint
  rw [linkSurgeryDifferential_eq_aevalFullDifferential_of_forall_ge hA h]
  exact aevalFullDifferential_comp_linkSurgeryVerticalMap_neg hA

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- **Small `s`.** The horizontal map is onto exactly when `s` is at most every Alexander
grading. -/
theorem linkSurgeryVerticalMap_neg_surjective_iff :
    Function.Surjective (H.linkSurgeryVerticalMap (-A) (-s)) ↔ ∀ q x, s q ≤ A q x := by
  simp [linkSurgeryVerticalMap_surjective_iff]

/-- **The descending inclusions are chain maps.** For an Alexander multigrading `A` and `s' ≤ s`,
the map `A⁻(H, s) → A⁻(H, s')` sending `x` to `U^{b_s(x) - b_{s'}(x)} x`, with
`b_{s,q}(x) = max(s_q - A_q(x), 0)` (the inclusion for the multigrading `-A` from `-s` to `-s'`),
intertwines their differentials. Through it the horizontal map of `A⁻(H, s)` factors as the one of
`A⁻(H, s')` (`linkSurgeryVerticalMap_comp_linkSurgeryInclusion`), and into `s'` at most every
Alexander grading it is the horizontal map (`linkSurgeryInclusion_eq_linkSurgeryVerticalMap`). -/
theorem linkSurgeryDifferential_comp_linkSurgeryInclusion_neg [Finite Basepoint]
    (hA : ∀ {x y : H.Generator} {D : Region → ℤ}, H.IsDomainBetween x y D →
      ∀ q, A q x - A q y = H.componentAlexanderMultiplicity ws zs D q) (h : s' ≤ s) :
    H.linkSurgeryDifferential χ ws A s' ∘ₗ H.linkSurgeryInclusion (-A) (-s) (-s') =
      H.linkSurgeryInclusion (-A) (-s) (-s') ∘ₗ H.linkSurgeryDifferential χ ws A s := by
  rw [← linkSurgeryDifferential_neg (s := s') hA, ← linkSurgeryDifferential_neg (s := s) hA]
  exact linkSurgeryDifferential_comp_linkSurgeryInclusion
    (neg_sub_neg_eq_componentAlexanderMultiplicity hA) (neg_le_neg h)

end Horizontal

end HeegaardRegionSystem

end TauCeti
