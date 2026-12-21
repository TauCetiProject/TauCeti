/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Arced.Grading
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Opposite.RefinedGrading
import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# The gradings of the type `D` sides of arced bordered Heegaard diagrams

An arced bordered Heegaard diagram `H` with boundary circles parametrized by the pointed matched
circles `Z_L` and `Z_R`, on `l` and `r` points, has three bimodules: `CFAA(H)`, of type `A` on both
sides, over `A(Z_L)` and `A(Z_R)`; `CFDA(H)`, of type `D` over `A(-Z_L)` on the left and of type `A`
over `A(Z_R)` on the right; and `CFDD(H)`, of type `D` over `A(-Z_L)` and `A(-Z_R)`. The gradings
of domains of `H` lie in `G'(l) ×_λ G'(r)`, and the gradings of generators are the right cosets
`P(x₀) g'(B)` of the periodic gradings `P(x₀)`
(`TauCeti.LowDimTopology.Bordered.Arced.Grading`), which is the grading of `CFAA(H)`. Lipshitz,
Ozsváth and Thurston grade the type `D` sides by reading the corresponding factor in the grading
group of the reversed matched circle through the anti-isomorphism `R : G'(Z) → G'(-Z)` keeping
classes as chains (`TauCeti.StrandGradingGroup.gPrimeRevChain`), as for the type `D` structure of
a bordered diagram with one boundary circle
(`TauCeti.LowDimTopology.Bordered.Grading.Reverse`). This file constructs these gradings.

Since a grading `g'(B) = castAdd r g * natAdd l h` determines the pair `(g, h)` only up to moving a
power of `λ` from one factor to the other, the constructions take place in `G'(l) × G'(r)`, on the
preimage `Q(x₀)` of `P(x₀)` (`TauCeti.BorderedHeegaardRegionSystem.arcedPeriodicGradingPairs`),
which contains the kernel `⟨(λ, λ⁻¹)⟩` of `G'(l) × G'(r) → G'(l + r)`. The type `D` sides turn the
right action of the domains into a left action, so they are read through an anti-homomorphism
`Θ : G'(l) × G'(r) → Kᵐᵒᵖ` into the group `K` acting on the grading set:

* for `CFDD(H)`, `Θ(g, h) = (R g, R h)` into `G'(-Z_L) × G'(-Z_R)`
  (`TauCeti.StrandGradingGroup.typeDDRevChain`), whose two factors act on the left;
* for `CFDA(H)`, `Θ(g, h) = (R g, h)` into `G'(-Z_L) × G'(Z_R)ᵐᵒᵖ`
  (`TauCeti.StrandGradingGroup.typeDARevChain`), so that `G'(-Z_L)` acts on the left and `G'(Z_R)`
  on the right, the convention of the graded type `DA` bimodules
  (`TauCeti.LowDimTopology.Bordered.Grading.TypeDA.Basic`).

Here `G'(-Z) = G'(Z)` as groups, since `G'` does not see the matching. For such `Θ` the periodic
gradings become the subgroup `Θ(Q(x₀))` of `K`
(`TauCeti.BorderedHeegaardRegionSystem.arcedTypeDPeriodicGradings`), which a domain from `x` to `y`
conjugates into `Θ(Q(y))`, and the grading of a generator `x` joined to `x₀` by a domain `B`
avoiding both basepoints is the left coset `Θ(p) Θ(Q(x₀))` for any `p` with `append p = g'(B)`
(`TauCeti.BorderedHeegaardRegionSystem.arcedTypeDGeneratorGrading`). It is the image of the grading
`P(x₀) g'(B)` of `CFAA(H)`, does not depend on the domain or on the splitting `p`, and a domain `B`
from `x` to `y` avoiding both basepoints acts by `gr(y) = Θ(p) · gr(x)`, that is
`gr(y) = (R g, R h) · gr(x)` for `CFDD(H)` and `gr(y) = R g · gr(x) · h` for `CFDA(H)`.
Since `Θ(λ, λ⁻¹)` lies in `Θ(Q(x₀))` and is central, the two central elements `λ` act in the same
way on the grading sets, as they do on the grading sets of bimodules over `G'(-Z_L) ×_λ G'(-Z_R)`
and `G'(-Z_L) ×_λ G'(Z_R)`
(`TauCeti.BorderedHeegaardRegionSystem.lambda_one_smul_eq_one_lambda_smul_typeDD`,
`TauCeti.BorderedHeegaardRegionSystem.lambda_one_smul_eq_one_op_lambda_smul_typeDA`).

## Main definitions

* `TauCeti.StrandGradingGroup.typeDDRevChain`, `TauCeti.StrandGradingGroup.typeDARevChain`: the
  anti-homomorphisms `(g, h) ↦ (R g, R h)` and `(g, h) ↦ (R g, h)`.
* `TauCeti.BorderedHeegaardRegionSystem.arcedPeriodicGradingPairs`: the preimage `Q(x)` of the
  periodic gradings in `G'(l) × G'(r)`.
* `TauCeti.BorderedHeegaardRegionSystem.arcedTypeDPeriodicGradings`: the subgroup `Θ(Q(x))`.
* `TauCeti.BorderedHeegaardRegionSystem.arcedTypeDGeneratorGrading`: the grading `Θ(p) Θ(Q(x₀))`
  of a generator.

## Main results

In the namespace `TauCeti.BorderedHeegaardRegionSystem`:

* `IsDomainBetween.arcedTypeDPeriodicGradings_eq`: a domain from `x` to `y` conjugates
  `Θ(Q(x))` into `Θ(Q(y))`.
* `IsDomainBetween.arcedTypeDGeneratorGrading_eq`: the grading of a generator is the coset of
  `Θ(p)` for any domain avoiding both basepoints and any splitting `p` of its grading.
* `arcedTypeDGeneratorGrading_eq_of_arcedGeneratorGrading_eq`: it is the image of the grading of
  the generator in `CFAA(H)`.
* `IsDomainBetween.arcedTypeDGeneratorGrading_eq_smul`: a domain acts on the left through `Θ`.
* `lambda_one_smul_eq_one_lambda_smul_typeDD`,
  `lambda_one_smul_eq_one_op_lambda_smul_typeDA`: the two central elements act alike.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.5
  (gradings of bimodules by `G_1 ×_λ G_2`-sets) and §6 (the gradings of the bimodules of arced
  bordered Heegaard diagrams).
* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §10.4 (the
  anti-homomorphism `R` (10.19) and the grading of `CFD` through it).
-/

public section

open MulOpposite

open scoped Pointwise

namespace TauCeti

namespace StrandGradingGroup

variable (l r : ℕ)

/-! ### The anti-homomorphisms of the type `D` sides -/

/-- The anti-homomorphism `(g, h) ↦ (R g, R h)` from `G'(l) × G'(r)` to `G'(-Z_L) × G'(-Z_R)`,
reading both factors in the grading groups of the reversed matched circles through the reversal
`R` keeping classes as chains. It turns the gradings of domains of an arced bordered Heegaard
diagram into the gradings of its type `DD` bimodule. -/
def typeDDRevChain :
    ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r)) →*
      (↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r)))ᵐᵒᵖ where
  toFun p := op ((gPrimeRevChain l p.1).unop, (gPrimeRevChain r p.2).unop)
  map_one' := by simp
  map_mul' p q := unop_injective <| by simp

@[simp]
theorem unop_typeDDRevChain_apply (p : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))) :
    (typeDDRevChain l r p).unop = ((gPrimeRevChain l p.1).unop, (gPrimeRevChain r p.2).unop) :=
  (rfl)

/-- The anti-homomorphism `(g, h) ↦ (R g, h)` from `G'(l) × G'(r)` to `G'(-Z_L) × G'(Z_R)ᵐᵒᵖ`,
reading the first factor in the grading group of the reversed matched circle through the reversal
`R` keeping classes as chains, and the second factor as acting on the right. It turns the gradings
of domains of an arced bordered Heegaard diagram into the gradings of its type `DA` bimodule. -/
def typeDARevChain :
    ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r)) →*
      (↥(gPrime (α := Fin l)) × (↥(gPrime (α := Fin r)))ᵐᵒᵖ)ᵐᵒᵖ where
  toFun p := op ((gPrimeRevChain l p.1).unop, op p.2)
  map_one' := by simp
  map_mul' p q := unop_injective <| by simp

@[simp]
theorem unop_typeDARevChain_apply (p : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))) :
    (typeDARevChain l r p).unop = ((gPrimeRevChain l p.1).unop, op p.2) :=
  (rfl)

end StrandGradingGroup

namespace BorderedHeegaardRegionSystem

open StrandGradingGroup

variable {g l r : ℕ} {Arc AlphaCircle Point Region : Type*}
  {H : BorderedHeegaardRegionSystem g (l + r) Arc AlphaCircle Point Region}
  [Fintype Point] [DecidableEq Region] [Fintype Region] (χ : Region → ℤ)

/-! ### The periodic gradings as pairs -/

section Pairs

variable (H) in
/-- The **periodic gradings of an arced diagram as pairs**: the preimage `Q(x)` in
`G'(l) × G'(r)` of the gradings `P(x)` of the periodic domains of the arced diagram at the
generator `x`. -/
def arcedPeriodicGradingPairs (x : H.Generator) :
    Subgroup (↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))) :=
  (H.arcedPeriodicGradings χ x).comap (append l r)

variable {x : H.Generator}

theorem mem_arcedPeriodicGradingPairs_iff {p : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))} :
    p ∈ H.arcedPeriodicGradingPairs χ x ↔ append l r p ∈ H.arcedPeriodicGradings χ x :=
  Subgroup.mem_comap

/-- The pairs `(λᵏ, λ⁻ᵏ)` identified by `G'(l) × G'(r) → G'(l + r)` are periodic gradings as
pairs. -/
theorem ker_append_le_arcedPeriodicGradingPairs :
    (append l r).ker ≤ H.arcedPeriodicGradingPairs χ x :=
  Subgroup.ker_le_comap _ _

end Pairs

/-! ### The periodic gradings of the type `D` sides -/

section Periodic

variable {K : Type*} [Group K]
  (Θ : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r)) →* Kᵐᵒᵖ)

variable (H) in
/-- The **periodic gradings of a type `D` side** of an arced diagram at the generator `x`: the
image `Θ(Q(x))` of the periodic gradings as pairs under an anti-homomorphism `Θ` into the group
`K` acting on the grading set, such as `TauCeti.StrandGradingGroup.typeDDRevChain` or
`TauCeti.StrandGradingGroup.typeDARevChain`. -/
def arcedTypeDPeriodicGradings (x : H.Generator) : Subgroup K :=
  ((H.arcedPeriodicGradingPairs χ x).map Θ).unop

variable {x : H.Generator}

theorem mem_arcedTypeDPeriodicGradings_iff {k : K} :
    k ∈ H.arcedTypeDPeriodicGradings χ Θ x ↔
      ∃ p ∈ H.arcedPeriodicGradingPairs χ x, (Θ p).unop = k := by
  simp only [arcedTypeDPeriodicGradings, Subgroup.mem_unop, Subgroup.mem_map]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ ⟨fun h ↦ by rw [h, unop_op],
    fun h ↦ by rw [← h, op_unop]⟩

/-- The images of the pairs `(λᵏ, λ⁻ᵏ)` are periodic gradings of the type `D` sides. -/
theorem unop_apply_mem_arcedTypeDPeriodicGradings_of_mem_ker
    {p : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))} (hp : p ∈ (append l r).ker) :
    (Θ p).unop ∈ H.arcedTypeDPeriodicGradings χ Θ x :=
  (mem_arcedTypeDPeriodicGradings_iff χ Θ).2
    ⟨p, ker_append_le_arcedPeriodicGradingPairs χ hp, rfl⟩

/-- Pairs differing by a periodic grading on the right have the same image modulo the periodic
gradings of a type `D` side, which acts on the left. -/
theorem mk_unop_apply_eq_of_mul_inv_mem
    {p q : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))}
    (h : q * p⁻¹ ∈ H.arcedPeriodicGradingPairs χ x) :
    ((Θ p).unop : K ⧸ H.arcedTypeDPeriodicGradings χ Θ x) = (Θ q).unop := by
  refine QuotientGroup.eq.2 ((mem_arcedTypeDPeriodicGradings_iff χ Θ).2 ⟨q * p⁻¹, h, ?_⟩)
  rw [map_mul, map_inv, unop_mul, unop_inv]

/-- **Changing the generator conjugates the periodic gradings of a type `D` side.** For a domain
`D` from `x` to `y` and a pair `p` with `append p = g'(D)`,
`Θ(Q(y)) = Θ(p) Θ(Q(x)) Θ(p)⁻¹`. -/
theorem IsDomainBetween.arcedTypeDPeriodicGradings_eq {y : H.Generator} {D : Region → ℤ}
    (hD : H.IsDomainBetween x y D) {p : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))}
    (hp : append l r p = H.domainGrading χ x y D) :
    H.arcedTypeDPeriodicGradings χ Θ y =
      MulAut.conj (Θ p).unop • H.arcedTypeDPeriodicGradings χ Θ x := by
  -- `q ∈ Q(y)` exactly when `p q p⁻¹ ∈ Q(x)`, and `Θ` turns this conjugation into conjugation
  -- by `Θ(p)⁻¹`.
  have hconj (q : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))) :
      q ∈ H.arcedPeriodicGradingPairs χ y ↔ p * q * p⁻¹ ∈ H.arcedPeriodicGradingPairs χ x := by
    rw [mem_arcedPeriodicGradingPairs_iff, mem_arcedPeriodicGradingPairs_iff,
      hD.arcedPeriodicGradings_eq, mem_conj_smul, inv_inv, map_mul, map_mul, map_inv, hp]
  have hΘ (q : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))) :
      (Θ (p * q * p⁻¹)).unop = ((Θ p).unop)⁻¹ * (Θ q).unop * (Θ p).unop := by
    simp [mul_assoc]
  ext k
  rw [mem_conj_smul, mem_arcedTypeDPeriodicGradings_iff, mem_arcedTypeDPeriodicGradings_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨p * q * p⁻¹, (hconj q).1 hq, hΘ q⟩
  · rintro ⟨q, hq, hqk⟩
    refine ⟨p⁻¹ * q * p, (hconj _).2 (by simpa [mul_assoc] using hq), ?_⟩
    have h := congrArg (fun a ↦ (Θ p).unop * a * ((Θ p).unop)⁻¹) hqk
    simpa [mul_assoc] using h

end Periodic

/-! ### The gradings of generators on the type `D` sides -/

section Generator

variable {K : Type*} [Group K]
  (Θ : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r)) →* Kᵐᵒᵖ)
  {x₀ x y : H.Generator} {D B : Region → ℤ}

variable (H) in
/-- The **grading of a generator on a type `D` side** of an arced diagram, relative to the base
generator `x₀` and read through an anti-homomorphism `Θ`, for a generator `x` joined to `x₀` by a
domain avoiding both basepoints: the left coset `Θ(p) Θ(Q(x₀))` for a domain `B` from `x₀` to `x`
avoiding both basepoints and a pair `p` with `append p = g'(B)`. By
`IsDomainBetween.arcedTypeDGeneratorGrading_eq` every such domain and pair give the same coset. -/
noncomputable def arcedTypeDGeneratorGrading (x₀ x : H.Generator)
    (h : ∃ B, H.IsDomainBetween x₀ x B ∧ B (H.borderRegion 0) = 0 ∧ B H.junctionRegion = 0) :
    K ⧸ H.arcedTypeDPeriodicGradings χ Θ x₀ :=
  (Θ (MonoidHom.mem_range.1 (h.choose_spec.1.domainGrading_mem_range_append χ
    (h.choose_spec.2.2.trans h.choose_spec.2.1.symm))).choose).unop

/-- **The grading of a generator on a type `D` side is the class of `Θ(p)`** for any domain `D`
from the base generator to it avoiding both basepoints and any pair `p` with `append p = g'(D)`. -/
theorem IsDomainBetween.arcedTypeDGeneratorGrading_eq (hD : H.IsDomainBetween x₀ x D)
    (h₀ : D (H.borderRegion 0) = 0) (h₁ : D H.junctionRegion = 0)
    {p : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))}
    (hp : append l r p = H.domainGrading χ x₀ x D)
    (h : ∃ B, H.IsDomainBetween x₀ x B ∧ B (H.borderRegion 0) = 0 ∧ B H.junctionRegion = 0) :
    H.arcedTypeDGeneratorGrading χ Θ x₀ x h = (Θ p).unop := by
  obtain ⟨hB, hB₀, hB₁⟩ := h.choose_spec
  have hq := (MonoidHom.mem_range.1
    (hB.domainGrading_mem_range_append χ (hB₁.trans hB₀.symm))).choose_spec
  refine mk_unop_apply_eq_of_mul_inv_mem χ Θ ((mem_arcedPeriodicGradingPairs_iff χ).2 ?_)
  rw [map_mul, map_inv, hp, hq, ← QuotientGroup.rightRel_apply]
  exact hB.rightRel_arcedPeriodicGradings_domainGrading χ hD (h₀.trans hB₀.symm)
    (h₁.trans hB₁.symm)

/-- **The grading of a generator on a type `D` side is the image of its grading in `CFAA(H)`.** If
the generator `x` has grading `P(x₀) append(p)` in `CFAA(H)`, it has grading `Θ(p) Θ(Q(x₀))` on the
type `D` side read through `Θ`. -/
theorem arcedTypeDGeneratorGrading_eq_of_arcedGeneratorGrading_eq
    {h : ∃ B, H.IsDomainBetween x₀ x B ∧ B (H.borderRegion 0) = 0 ∧ B H.junctionRegion = 0}
    {p : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))}
    (hp : H.arcedGeneratorGrading χ x₀ x h = Quotient.mk _ (append l r p)) :
    H.arcedTypeDGeneratorGrading χ Θ x₀ x h = (Θ p).unop := by
  obtain ⟨D, hD, hD₀, hD₁⟩ := h
  obtain ⟨q, hq⟩ := hD.domainGrading_mem_range_append χ (hD₁.trans hD₀.symm)
  rw [hD.arcedTypeDGeneratorGrading_eq χ Θ hD₀ hD₁ hq]
  refine mk_unop_apply_eq_of_mul_inv_mem χ Θ ((mem_arcedPeriodicGradingPairs_iff χ).2 ?_)
  rw [hD.arcedGeneratorGrading_eq χ hD₀ hD₁, ← hq] at hp
  rw [map_mul, map_inv, ← QuotientGroup.rightRel_apply]
  exact Quotient.exact hp

/-- The base generator has the grading of the trivial coset on a type `D` side. -/
@[simp]
theorem arcedTypeDGeneratorGrading_self (x₀ : H.Generator)
    (h : ∃ B, H.IsDomainBetween x₀ x₀ B ∧ B (H.borderRegion 0) = 0 ∧ B H.junctionRegion = 0) :
    H.arcedTypeDGeneratorGrading χ Θ x₀ x₀ h = ((1 : K) : K ⧸ _) := by
  rw [(isDomainBetween_zero x₀).arcedTypeDGeneratorGrading_eq χ Θ rfl rfl
    (p := 1) (by rw [map_one, domainGrading_zero]), map_one, unop_one]

/-- **A domain acts on the gradings of a type `D` side on the left.** If `B` connects `x` to `y`
avoiding both basepoints and `append p = g'(B)`, then `gr(y) = Θ(p) · gr(x)` for the gradings
relative to any base generator `x₀`. -/
theorem IsDomainBetween.arcedTypeDGeneratorGrading_eq_smul (hB : H.IsDomainBetween x y B)
    (h₀ : B (H.borderRegion 0) = 0) (h₁ : B H.junctionRegion = 0)
    {p : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))}
    (hp : append l r p = H.domainGrading χ x y B)
    (hx : ∃ D, H.IsDomainBetween x₀ x D ∧ D (H.borderRegion 0) = 0 ∧ D H.junctionRegion = 0)
    (hy : ∃ D, H.IsDomainBetween x₀ y D ∧ D (H.borderRegion 0) = 0 ∧ D H.junctionRegion = 0) :
    H.arcedTypeDGeneratorGrading χ Θ x₀ y hy =
      (Θ p).unop • H.arcedTypeDGeneratorGrading χ Θ x₀ x hx := by
  obtain ⟨E, hE, hE₀, hE₁⟩ := hx
  obtain ⟨q, hq⟩ := hE.domainGrading_mem_range_append χ (hE₁.trans hE₀.symm)
  rw [hE.arcedTypeDGeneratorGrading_eq χ Θ hE₀ hE₁ hq, MulAction.Quotient.smul_mk,
    (hE.add hB).arcedTypeDGeneratorGrading_eq χ Θ (by simp [hE₀, h₀]) (by simp [hE₁, h₁])
      (p := q * p) (by rw [map_mul, hq, hp, hE.domainGrading_add χ hB]),
    map_mul, unop_mul, smul_eq_mul]

/-- The images of the pairs `(λᵏ, λ⁻ᵏ)`, when central, act trivially on the gradings of a type `D`
side. -/
theorem unop_apply_smul_eq_of_mem_ker {p : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))}
    (hp : p ∈ (append l r).ker) (hc : (Θ p).unop ∈ Subgroup.center K)
    (u : K ⧸ H.arcedTypeDPeriodicGradings χ Θ x₀) :
    (Θ p).unop • u = u := by
  induction u using QuotientGroup.induction_on with | H k => ?_
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq,
    ← Subgroup.mem_center_iff.1 hc k, mul_inv_rev, inv_mul_cancel_right]
  exact inv_mem (unop_apply_mem_arcedTypeDPeriodicGradings_of_mem_ker χ Θ hp)

end Generator

/-! ### The central elements on the type `DD` and type `DA` sides -/

section Lambda

variable {x₀ : H.Generator}

/-- `λ` as an element of `G'(n)`. -/
private abbrev lambdaG (n : ℕ) : ↥(gPrime (α := Fin n)) := ⟨lambda, lambda_mem_gPrime⟩

private theorem lambdaG_mem_center (n : ℕ) : lambdaG n ∈ Subgroup.center ↥(gPrime (α := Fin n)) :=
  Subgroup.mem_center_iff.2 fun a ↦ Subtype.ext
    ((Subgroup.mem_center_iff.1 (lambda_mem_center (α := Fin n))) a)

private theorem lambdaG_mem_ker_append :
    (lambdaG l, (lambdaG r)⁻¹) ∈ (append l r).ker := by
  rw [ker_append]
  exact Subgroup.mem_zpowers _

/-- **The two central elements act alike on the type `DD` gradings.** On the grading set of
the type `DD` side of an arced diagram, `(λ, 1)` and `(1, λ)` act in the same way, so it is a set
with an action of `G'(-Z_L) ×_λ G'(-Z_R)`. -/
theorem lambda_one_smul_eq_one_lambda_smul_typeDD
    (u : (↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))) ⧸
      H.arcedTypeDPeriodicGradings χ (typeDDRevChain l r) x₀) :
    ((⟨lambda, lambda_mem_gPrime⟩, 1) : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))) • u =
      ((1, ⟨lambda, lambda_mem_gPrime⟩) : ↥(gPrime (α := Fin l)) × ↥(gPrime (α := Fin r))) •
        u := by
  have hval :
      (typeDDRevChain l r (lambdaG l, (lambdaG r)⁻¹)).unop = (lambdaG l, (lambdaG r)⁻¹) := by
    simp [lambdaG]
  have h := unop_apply_smul_eq_of_mem_ker χ (typeDDRevChain l r) lambdaG_mem_ker_append
    (by rw [hval, Subgroup.center_prod]
        exact Subgroup.mem_prod.2 ⟨lambdaG_mem_center l,
          Subgroup.inv_mem _ (lambdaG_mem_center r)⟩) u
  rw [hval] at h
  conv_rhs => rw [← h]
  rw [smul_smul, Prod.mk_mul_mk, one_mul, mul_inv_cancel]

/-- **The two central elements act alike on the type `DA` gradings.** On the grading set of the
type `DA` side of an arced diagram, `λ` acting on the left through `G'(-Z_L)` and on the right
through `G'(Z_R)` act in the same way. -/
theorem lambda_one_smul_eq_one_op_lambda_smul_typeDA
    (u : (↥(gPrime (α := Fin l)) × (↥(gPrime (α := Fin r)))ᵐᵒᵖ) ⧸
      H.arcedTypeDPeriodicGradings χ (typeDARevChain l r) x₀) :
    ((⟨lambda, lambda_mem_gPrime⟩, 1) :
        ↥(gPrime (α := Fin l)) × (↥(gPrime (α := Fin r)))ᵐᵒᵖ) • u =
      ((1, op ⟨lambda, lambda_mem_gPrime⟩) :
        ↥(gPrime (α := Fin l)) × (↥(gPrime (α := Fin r)))ᵐᵒᵖ) • u := by
  have hval : (typeDARevChain l r (lambdaG l, (lambdaG r)⁻¹)).unop =
      (lambdaG l, (op (lambdaG r))⁻¹) := by
    simp [lambdaG]
  have h := unop_apply_smul_eq_of_mem_ker χ (typeDARevChain l r) lambdaG_mem_ker_append
    (by rw [hval, Subgroup.center_prod]
        exact Subgroup.mem_prod.2 ⟨lambdaG_mem_center l,
          Subgroup.inv_mem _ (MulOpposite.op_mem_center_iff.2 (lambdaG_mem_center r))⟩) u
  rw [hval] at h
  conv_rhs => rw [← h]
  rw [smul_smul, Prod.mk_mul_mk, one_mul, mul_inv_cancel]

end Lambda

end BorderedHeegaardRegionSystem

end TauCeti
