/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Arced.Domain
public import TauCeti.LowDimTopology.Bordered.Grading.Generator
public import TauCeti.LowDimTopology.Bordered.StrandsAlgebra.Grading.Append
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# The gradings of domains of arced bordered Heegaard diagrams

An arced bordered Heegaard diagram `H` with boundary circles parametrized by the pointed matched
circles `Z_L` and `Z_R`, with `l` and `r` points, is studied through its drilled diagram `H_dr`, a
bordered diagram with one boundary circle parametrized by `Z_L # Z_R`, on `l + r` points, and with
two basepoints `z₊` and `z₋` (`TauCeti.LowDimTopology.Bordered.Arced.Domain`). The domains of `H`
are the domains of `H_dr` avoiding both basepoints. Lipshitz, Ozsváth and Thurston grade the
bimodules of `H` by sets with actions of `G'(Z_L) ×_λ G'(Z_R)`, through the gradings of these
domains in the drilled diagram. This file shows that those gradings lie in that group.

For a domain `D` of `H_dr` from `x` to `y`, the grading
`g'(D) = (-e(D) - n_x(D) - n_y(D), ∂^∂ D)` of `TauCeti.LowDimTopology.Bordered.Grading.Domain`
lies in `G'(l + r)`. Its boundary has total sum `n_{z₊}(D) - n_{z₋}(D)` over the `l` left points
(`TauCeti.BorderedHeegaardRegionSystem.sum_leftBorderClass`), and the copy of `G'(l) ×_λ G'(r)` in
`G'(l + r)`, the range of `TauCeti.StrandGradingGroup.append`, consists of the elements of
`G'(l + r)` whose boundary has total sum zero over the left points
(`TauCeti.StrandGradingGroup.mem_range_append_iff`). Hence `g'(D)` lies in `G'(l) ×_λ G'(r)`
exactly when `D` has the same multiplicity at the two basepoints, in particular when it avoids
both (`TauCeti.BorderedHeegaardRegionSystem.IsDomainBetween.domainGrading_mem_range_append_iff`).
Writing `g'(D) = castAdd r g * natAdd l h` with `g` in `G'(l)` and `h` in `G'(r)`, the boundaries
of `g` and `h` are the classes `∂^∂_L D` and `∂^∂_R D` at the two boundary circles
(`TauCeti.StrandGradingGroup.append_boundary`), and the pair `(g, h)` is determined up to moving a
power of `λ` from one factor to the other (`TauCeti.StrandGradingGroup.ker_append`).

The gradings of the periodic domains of `H`, the periodic domains of `H_dr` avoiding both
basepoints, at a generator `x₀` form a subgroup `P(x₀)` of `G'(l) ×_λ G'(r)`
(`TauCeti.BorderedHeegaardRegionSystem.arcedPeriodicGradings`,
`TauCeti.BorderedHeegaardRegionSystem.arcedPeriodicGradings_le_range_append`), and changing the
generator conjugates it. Two domains from `x₀` to `x` with the same multiplicities at both
basepoints have gradings in the same right coset of `P(x₀)`
(`IsDomainBetween.rightRel_arcedPeriodicGradings_domainGrading`, in the namespace
`TauCeti.BorderedHeegaardRegionSystem`). These are the cases of the gradings relative to a subgroup
of the periodic domains (`TauCeti.BorderedHeegaardRegionSystem.periodicGradingsOf`,
`TauCeti.BorderedHeegaardRegionSystem.generatorGradingOf`) for the periodic domains avoiding both
basepoints.
So a generator `x` joined to `x₀` by a domain avoiding both basepoints has a well-defined grading,
the coset `P(x₀) g'(B)` for any such domain `B`
(`TauCeti.BorderedHeegaardRegionSystem.arcedGeneratorGrading`), and a domain `B` avoiding both
basepoints from `x` to `y` multiplies the grading by `g'(B)` on the right. Lipshitz, Ozsváth and
Thurston build the grading sets of the bimodules `CFAA(H)`, `CFDA(H)` and `CFDD(H)` from these
cosets; the passage to the grading groups of the reversed pointed matched circles on the type `D`
sides is not made here.

## Main definitions

In the namespace `TauCeti.BorderedHeegaardRegionSystem`:

* `arcedPeriodicGradings`: the subgroup `P(x₀)` of gradings of the periodic domains of the arced
  diagram at a generator.
* `arcedGeneratorGrading`: the grading `P(x₀) g'(B)` of a generator joined to `x₀` by a domain `B`
  avoiding both basepoints.

## Main results

In the namespace `TauCeti.BorderedHeegaardRegionSystem`:

* `IsDomainBetween.domainGrading_mem_range_append_iff`: the grading of a domain lies in
  `G'(l) ×_λ G'(r)` exactly when the domain has the same multiplicity at the two basepoints.
* `arcedPeriodicGradings_le_range_append`: `P(x₀)` is a subgroup of `G'(l) ×_λ G'(r)`.
* `IsDomainBetween.arcedPeriodicGradings_eq`: a domain `D` from `x` to `y` conjugates `P(x)` into
  `P(y)`.
* `IsDomainBetween.rightRel_arcedPeriodicGradings_domainGrading`: domains with the same
  multiplicities at both basepoints have gradings in the same coset of `P(x₀)`.
* `IsDomainBetween.arcedGeneratorGrading_eq`, `IsDomainBetween.arcedGeneratorGrading_eq_mk_mul`:
  the grading of a generator is the class of the grading of any domain avoiding both basepoints,
  and such a domain multiplies it by its own grading.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.5
  (gradings of bimodules by `G_1 ×_λ G_2`-sets), §5 (arced bordered Heegaard diagrams and their
  drilled diagrams) and §6 (the gradings of the bimodules of arced diagrams).
* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Chapter 10:
  the grading `g'` of domains and the grading sets as cosets of the gradings of periodic domains.
-/

public section

open scoped Pointwise

namespace TauCeti

namespace BorderedHeegaardRegionSystem

variable {g l r : ℕ} {Arc AlphaCircle Point Region : Type*}
  {H : BorderedHeegaardRegionSystem g (l + r) Arc AlphaCircle Point Region}
  [Fintype Point] [DecidableEq Region] [Fintype Region] (χ : Region → ℤ)

/-! ### The gradings of domains avoiding both basepoints -/

section Domain

variable {x y : H.Generator} {D : Region → ℤ}

/-- **The grading of a domain of an arced diagram lies in `G'(l) ×_λ G'(r)`.** For a domain `D`
of the drilled diagram from `x` to `y`, the grading `g'(D)` lies in the range of
`G'(l) × G'(r) → G'(l + r)` exactly when `D` has the same multiplicity at the two basepoints `z₊`
and `z₋`, as the domains of the arced diagram, which avoid both, do. -/
theorem IsDomainBetween.domainGrading_mem_range_append_iff (hD : H.IsDomainBetween x y D) :
    H.domainGrading χ x y D ∈ (StrandGradingGroup.append l r).range ↔
      D H.junctionRegion = D (H.borderRegion 0) := by
  have hsum := H.sum_leftBorderClass D
  simp only [leftBorderClass_apply] at hsum
  rw [StrandGradingGroup.mem_range_append_iff, domainGrading_boundary, hsum, sub_eq_zero, eq_comm]
  exact and_iff_right (hD.domainGrading_mem_gPrime χ)

/-- The grading of a domain with the same multiplicity at the two basepoints lies in
`G'(l) ×_λ G'(r)`. -/
theorem IsDomainBetween.domainGrading_mem_range_append (hD : H.IsDomainBetween x y D)
    (h : D H.junctionRegion = D (H.borderRegion 0)) :
    H.domainGrading χ x y D ∈ (StrandGradingGroup.append l r).range :=
  (hD.domainGrading_mem_range_append_iff χ).2 h

end Domain

/-! ### The gradings of periodic domains -/

section Periodic

variable (H) in
/-- The subgroup `P(x)` of the grading group formed by the gradings of the periodic domains of the
arced diagram at the generator `x`: the gradings of the periodic domains of the drilled diagram
avoiding both basepoints. -/
def arcedPeriodicGradings (x : H.Generator) : Subgroup (StrandGradingGroup (Fin (l + r))) :=
  H.periodicGradingsOf χ H.arcedPeriodicDomains H.arcedPeriodicDomains_le_periodicDomains x

variable {x y : H.Generator} {D : Region → ℤ}

theorem mem_arcedPeriodicGradings_iff {a : StrandGradingGroup (Fin (l + r))} :
    a ∈ H.arcedPeriodicGradings χ x ↔
      ∃ P ∈ H.arcedPeriodicDomains, H.domainGrading χ x x P = a :=
  mem_periodicGradingsOf_iff

/-- The periodic domains of the arced diagram are periodic domains of the drilled diagram, so
their gradings are among the periodic gradings of the drilled diagram. -/
theorem arcedPeriodicGradings_le_periodicGradings (x : H.Generator) :
    H.arcedPeriodicGradings χ x ≤ H.periodicGradings χ x :=
  periodicGradingsOf_mono H.arcedPeriodicDomains_le_periodicDomains x

/-- **The periodic gradings of an arced diagram lie in `G'(l) ×_λ G'(r)`.** -/
theorem arcedPeriodicGradings_le_range_append (x : H.Generator) :
    H.arcedPeriodicGradings χ x ≤ (StrandGradingGroup.append l r).range := by
  intro a ha
  obtain ⟨P, hP, rfl⟩ := (mem_arcedPeriodicGradings_iff χ).1 ha
  rw [mem_arcedPeriodicDomains_iff, ← isDomainBetween_self_iff (x := x)] at hP
  exact hP.1.1.domainGrading_mem_range_append χ (hP.2.trans hP.1.2.symm)

/-- **Changing the generator conjugates the periodic gradings.** For a domain `D` from `x` to
`y`, `P(y) = g'(D)⁻¹ P(x) g'(D)`. -/
theorem IsDomainBetween.arcedPeriodicGradings_eq (hD : H.IsDomainBetween x y D) :
    H.arcedPeriodicGradings χ y =
      MulAut.conj (H.domainGrading χ x y D)⁻¹ • H.arcedPeriodicGradings χ x :=
  hD.periodicGradingsOf_eq χ

/-- **The relative grading of an arced diagram is well defined.** Two domains from `x` to `y`
with the same multiplicities at both basepoints have gradings in the same right coset of the
periodic gradings `P(x)` of the arced diagram. -/
theorem IsDomainBetween.rightRel_arcedPeriodicGradings_domainGrading {D' : Region → ℤ}
    (hD : H.IsDomainBetween x y D) (hD' : H.IsDomainBetween x y D')
    (h₀ : D' (H.borderRegion 0) = D (H.borderRegion 0))
    (h₁ : D' H.junctionRegion = D H.junctionRegion) :
    QuotientGroup.rightRel (H.arcedPeriodicGradings χ x) (H.domainGrading χ x y D)
      (H.domainGrading χ x y D') :=
  hD.rightRel_periodicGradingsOf_domainGrading χ
    (hD.sub_mem_arcedPeriodicDomains_iff.mpr ⟨hD', h₀, h₁⟩)

end Periodic

/-! ### The gradings of generators -/

section Generator

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- A domain lies in the kernels of evaluation at both basepoints exactly when it avoids both
basepoints. -/
private theorem mem_ker_inf_ker_iff {P : Region → ℤ} :
    P ∈ (Pi.evalAddMonoidHom (fun _ => ℤ) (H.borderRegion 0)).ker ⊓
      (Pi.evalAddMonoidHom (fun _ => ℤ) H.junctionRegion).ker ↔
      P (H.borderRegion 0) = 0 ∧ P H.junctionRegion = 0 := by
  rw [AddSubgroup.mem_inf, AddMonoidHom.mem_ker_evalAddMonoidHom,
    AddMonoidHom.mem_ker_evalAddMonoidHom]

variable (H) in
/-- The **grading of a generator** `x` of an arced diagram joined to the base generator `x₀` by a
domain avoiding both basepoints: the right coset `P(x₀) g'(B)` of the grading of such a domain `B`
from `x₀` to `x`, modulo the gradings `P(x₀)` of the periodic domains of the arced diagram at
`x₀`. By `IsDomainBetween.arcedGeneratorGrading_eq` every such domain gives the same coset, and by
`IsDomainBetween.domainGrading_mem_range_append` it is a coset of an element of
`G'(l) ×_λ G'(r)`. -/
noncomputable def arcedGeneratorGrading (x₀ x : H.Generator)
    (h : ∃ B, H.IsDomainBetween x₀ x B ∧ B (H.borderRegion 0) = 0 ∧ B H.junctionRegion = 0) :
    Quotient (QuotientGroup.rightRel (H.arcedPeriodicGradings χ x₀)) :=
  H.generatorGradingOf χ H.arcedPeriodicDomains H.arcedPeriodicDomains_le_periodicDomains
    ((Pi.evalAddMonoidHom (fun _ => ℤ) (H.borderRegion 0)).ker ⊓
      (Pi.evalAddMonoidHom (fun _ => ℤ) H.junctionRegion).ker) x₀ x
    (have ⟨B, hB, hB₀, hB₁⟩ := h; ⟨B, mem_ker_inf_ker_iff.mpr ⟨hB₀, hB₁⟩, hB⟩)

variable {x₀ x y : H.Generator} {D B : Region → ℤ}

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- A domain from a generator to itself avoiding both basepoints is a periodic domain of the arced
diagram. -/
private theorem mem_arcedPeriodicDomains_of_mem_ker_inf_ker [Finite Point] :
    ∀ P ∈ (Pi.evalAddMonoidHom (fun _ => ℤ) (H.borderRegion 0)).ker ⊓
      (Pi.evalAddMonoidHom (fun _ => ℤ) H.junctionRegion).ker,
      H.IsDomainBetween x₀ x₀ P → P ∈ H.arcedPeriodicDomains :=
  fun _ hP hPx =>
    have ⟨hP₀, hP₁⟩ := mem_ker_inf_ker_iff.mp hP
    H.mem_arcedPeriodicDomains_iff.mpr ⟨isDomainBetween_self_iff.mp ⟨hPx, hP₀⟩, hP₁⟩

/-- **The grading of a generator of an arced diagram is the class of the grading of any domain**
from the base generator to it avoiding both basepoints. -/
theorem IsDomainBetween.arcedGeneratorGrading_eq (hD : H.IsDomainBetween x₀ x D)
    (h₀ : D (H.borderRegion 0) = 0) (h₁ : D H.junctionRegion = 0)
    (h : ∃ B, H.IsDomainBetween x₀ x B ∧ B (H.borderRegion 0) = 0 ∧ B H.junctionRegion = 0) :
    H.arcedGeneratorGrading χ x₀ x h = Quotient.mk _ (H.domainGrading χ x₀ x D) := by
  unfold arcedGeneratorGrading
  exact hD.generatorGradingOf_eq χ mem_arcedPeriodicDomains_of_mem_ker_inf_ker
    (mem_ker_inf_ker_iff.mpr ⟨h₀, h₁⟩) _

/-- The base generator has the grading of the trivial coset. -/
@[simp]
theorem arcedGeneratorGrading_self (x₀ : H.Generator)
    (h : ∃ B, H.IsDomainBetween x₀ x₀ B ∧ B (H.borderRegion 0) = 0 ∧ B H.junctionRegion = 0) :
    H.arcedGeneratorGrading χ x₀ x₀ h = Quotient.mk _ 1 := by
  unfold arcedGeneratorGrading
  exact generatorGradingOf_self χ mem_arcedPeriodicDomains_of_mem_ker_inf_ker _

/-- **A domain multiplies the grading by its own grading.** If `B` connects `x` to `y` avoiding
both basepoints, then `gr(y) = gr(x) g'(B)` for the gradings of the arced diagram relative to any
base generator `x₀`: whenever `gr(x)` is the coset of `a`, `gr(y)` is the coset of `a g'(B)`. -/
theorem IsDomainBetween.arcedGeneratorGrading_eq_mk_mul (hB : H.IsDomainBetween x y B)
    (h₀ : B (H.borderRegion 0) = 0) (h₁ : B H.junctionRegion = 0)
    {hx : ∃ D, H.IsDomainBetween x₀ x D ∧ D (H.borderRegion 0) = 0 ∧ D H.junctionRegion = 0}
    {a : StrandGradingGroup (Fin (l + r))}
    (ha : H.arcedGeneratorGrading χ x₀ x hx = Quotient.mk _ a)
    (hy : ∃ D, H.IsDomainBetween x₀ y D ∧ D (H.borderRegion 0) = 0 ∧ D H.junctionRegion = 0) :
    H.arcedGeneratorGrading χ x₀ y hy = Quotient.mk _ (a * H.domainGrading χ x y B) := by
  unfold arcedGeneratorGrading at ha ⊢
  exact hB.generatorGradingOf_eq_mk_mul χ mem_arcedPeriodicDomains_of_mem_ker_inf_ker
    (mem_ker_inf_ker_iff.mpr ⟨h₀, h₁⟩) ha _

end Generator

end BorderedHeegaardRegionSystem

end TauCeti
