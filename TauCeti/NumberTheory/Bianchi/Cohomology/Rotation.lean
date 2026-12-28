/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Cusp.Stabilizer
public import TauCeti.NumberTheory.Bianchi.Cohomology.Cuspidal

/-!
# Rotating cusps carry no boundary cohomology

Let `𝒪` be an integrally closed domain with fraction field `K` and finitely many units, such as
the ring of integers of an imaginary quadratic field, and let `Γ` be a subgroup of a component group
`Γ₀(𝔫, 𝔞) ≤ GL₂(K)`. An element `γ` of the stabilizer `Γ_c` of a cusp `c` has a diagonal ratio
`Subgroup.cuspDiagRatio Γ c γ`, a unit of `𝒪` by which it rotates the translations at `c`
(`TauCeti.Gamma0Component.range_cuspDiagRatio_le`). Call `c` *rotating* when some element of `Γ_c`
has diagonal ratio `≠ 1`; otherwise every element of `Γ_c` is a scalar multiple of a translation
(`Subgroup.cuspDiagRatio_eq_one_iff_exists_scalar`), and the image of `Γ_c` in `PGL₂(K)` is a
group of translations.

At a rotating cusp, `H¹(Γ_c, A)` vanishes for every torsion-free trivial representation `A`: a
rotation `x ↦ u x` with `u ≠ 1` of finite order forces every character of `Γ_c` to vanish on the
translations, which have finite index in `Γ_c`
(`Subgroup.eq_zero_of_cuspDiagRatio_ne_one`). So the cuspidality condition on `H¹(Γ, A)` is
vacuous at rotating cusps, and only the cusps whose stabilizer consists of translations up to
scalars can contribute to the Eisenstein quotient `H¹ / H¹_cusp`. For the component groups
themselves the cusps `∞` and `0` are rotating as soon as `𝒪` has a unit other than `1`
(`TauCeti.Gamma0Component.range_cuspDiagRatio_infty`,
`TauCeti.Gamma0Component.range_cuspDiagRatio_zero`).

## Main results

* `TauCeti.Bianchi.subsingleton_H1_of_cuspDiagRatio_ne_one`: at a rotating cusp, the first
  cohomology of the cusp stabilizer with torsion-free trivial coefficients vanishes.
* `TauCeti.Bianchi.mem_cuspidalHom_iff_forall_cuspDiagRatio_eq_one` and
  `TauCeti.Bianchi.mem_cuspidalH1_iff_forall_cuspDiagRatio_eq_one`: cuspidality only needs to be
  tested at the cusps that are not rotating.

## References

* M. H. Sengun, *Arithmetic aspects of Bianchi groups*, in *Computations with Modular Forms*,
  Contrib. Math. Comput. Sci. 6, Springer, 2014, §3.
* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups acting on hyperbolic space*, Springer, 1998,
  Chapter 7, §2.
-/

public section

universe u v w

open groupCohomology CategoryTheory MulAction
open scoped LinearAlgebra.Projectivization nonZeroDivisors

namespace TauCeti.Bianchi

variable {K : Type u} [Field K] {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [Algebra 𝒪 K]
  [IsFractionRing 𝒪 K] [IsIntegrallyClosed 𝒪] [Finite 𝒪ˣ] {𝔫 : Ideal 𝒪}
  {𝔞 : FractionalIdeal 𝒪⁰ K} {Γ : Subgroup (GL (Fin 2) K)}

/-- **A rotating cusp has no boundary cohomology.** For `Γ` a subgroup of `Γ₀(𝔫, 𝔞)` over an
integrally closed domain with finitely many units and `A` a torsion-free trivial representation, if
some element of the stabilizer `Γ_c` has diagonal ratio `≠ 1`, then `H¹(Γ_c, A) = 0`. -/
theorem subsingleton_H1_of_cuspDiagRatio_ne_one (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞)
    {c : ℙ K (Fin 2 → K)} {γ₀ : stabilizer Γ c} (hγ₀ : Γ.cuspDiagRatio c γ₀ ≠ 1) {k : Type u}
    [CommRing k] (A : Rep k Γ) [A.IsTrivial] [IsAddTorsionFree A] :
    Subsingleton (H1 (Rep.res (stabilizer Γ c).subtype A)) := by
  have : Subsingleton (Additive (stabilizer Γ c) →+ Rep.res (stabilizer Γ c).subtype A) :=
    ⟨fun φ ψ ↦ by
      have hzero := Subgroup.eq_zero_of_cuspDiagRatio_ne_one (M := A)
        (Gamma0Component.relIndex_map_toGL_lineStab_ne_zero hΓ c) hγ₀
      exact (hzero φ).trans (hzero ψ).symm⟩
  exact (H1IsoOfIsTrivial (Rep.res (stabilizer Γ c).subtype A)).toLinearEquiv.toEquiv
    |>.subsingleton

/-- **Cuspidality is tested at the non-rotating cusps.** For `Γ` a subgroup of `Γ₀(𝔫, 𝔞)` over an
integrally closed domain with finitely many units and `A` torsion-free, a character `Γ → A` is
cuspidal iff it vanishes on the stabilizer of every cusp at which every diagonal ratio is `1`. -/
theorem mem_cuspidalHom_iff_forall_cuspDiagRatio_eq_one (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞)
    {R : Type v} {A : Type w} [Semiring R] [AddCommMonoid A] [Module R A] [IsAddTorsionFree A]
    {φ : Additive Γ →+ A} :
    φ ∈ cuspidalHom K Γ R A ↔
      ∀ c : ℙ K (Fin 2 → K), Γ.cuspDiagRatio c = 1 →
        ∀ γ ∈ stabilizer Γ c, φ (Additive.ofMul γ) = 0 := by
  rw [mem_cuspidalHom_iff]
  refine ⟨fun h c _ ↦ h c, fun h c γ hγ ↦ ?_⟩
  by_cases hc : Γ.cuspDiagRatio c = 1
  · exact h c hc γ hγ
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀, Γ.cuspDiagRatio c γ₀ ≠ 1 := by
    by_contra! H
    exact hc (MonoidHom.ext H)
  have hzero := Subgroup.eq_zero_of_cuspDiagRatio_ne_one
    (Gamma0Component.relIndex_map_toGL_lineStab_ne_zero hΓ c) hγ₀
    (φ.comp (MonoidHom.toAdditive (stabilizer Γ c).subtype))
  exact DFunLike.congr_fun hzero (Additive.ofMul ⟨γ, hγ⟩)

/-- **Cuspidal cohomology is tested at the non-rotating cusps.** For `Γ` a subgroup of
`Γ₀(𝔫, 𝔞)` over an integrally closed domain with finitely many units and `A` a torsion-free
trivial representation, a class in `H¹(Γ, A)` is cuspidal iff its restriction to the stabilizer of
every cusp at which every diagonal ratio is `1` vanishes. -/
theorem mem_cuspidalH1_iff_forall_cuspDiagRatio_eq_one (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞)
    {k : Type u} [CommRing k] {A : Rep k Γ} [A.IsTrivial] [IsAddTorsionFree A] {x : H1 A} :
    x ∈ cuspidalH1 K A ↔
      ∀ c : ℙ K (Fin 2 → K), Γ.cuspDiagRatio c = 1 →
        map (stabilizer Γ c).subtype (𝟙 (Rep.res _ A)) 1 x = 0 := by
  simp only [mem_cuspidalH1_iff, mem_cuspidalHom_iff_forall_cuspDiagRatio_eq_one hΓ,
    map₁_eq_zero_iff_of_isTrivial, Subtype.forall, Subgroup.coe_subtype]

end TauCeti.Bianchi
