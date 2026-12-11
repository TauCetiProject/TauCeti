/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Cusp.Stabilizer
public import TauCeti.NumberTheory.Bianchi.Cohomology.Cuspidal

/-!
# Cuspidal cohomology is detected by the translation subgroups

Let `𝒪` be an integrally closed domain with fraction field `K` and finitely many units, such as
the ring of integers of an imaginary quadratic field, and let `Γ` be a subgroup of a component group
`Γ₀(𝔫, 𝔞) ≤ GL₂(K)`. At every cusp `c` the translations of `Γ` at `c`, its elements in the image in
`GL₂(K)` of the unipotent radical `Matrix.SpecialLinearGroup.lineStab` of the line `c` (the
conjugate `σ N(K) σ⁻¹` of the upper unipotent group by any `σ` with `σ ∞ = c`), have finite index
in the cusp stabilizer `Γ_c`
(`TauCeti.Gamma0Component.relIndex_map_toGL_lineStab_ne_zero`). A character with values in a
torsion-free group vanishes on `Γ_c` once it vanishes on a subgroup of finite index, so for
torsion-free trivial coefficients the cuspidal part of `H¹(Γ, A)` is the common kernel of the
restrictions to the translation subgroups alone: the cusp stabilizers may be replaced by their
translation lattices, which is how cuspidality is computed for Bianchi groups.

## Main results

* `TauCeti.Bianchi.mem_cuspidalHom_iff_lineStab`: a character is cuspidal iff it
  vanishes on the translations at every cusp.
* `TauCeti.Bianchi.mem_cuspidalH1_iff_lineStab`: a class of `H¹(Γ, A)` is cuspidal iff
  its restriction to the translations at every cusp vanishes.

## References

* M. H. Sengun, *Arithmetic aspects of Bianchi groups*, in *Computations with Modular Forms*,
  Contrib. Math. Comput. Sci. 6, Springer, 2014, §3.
-/

public section

universe u v w

open groupCohomology CategoryTheory MulAction Matrix
open scoped LinearAlgebra.Projectivization nonZeroDivisors
open Matrix.SpecialLinearGroup (lineStab toGL)

namespace TauCeti.Bianchi

variable {K : Type u} [Field K] {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [Algebra 𝒪 K]
  [IsFractionRing 𝒪 K] [IsIntegrallyClosed 𝒪] [Finite 𝒪ˣ] {𝔫 : Ideal 𝒪}
  {𝔞 : FractionalIdeal 𝒪⁰ K} {Γ : Subgroup (GL (Fin 2) K)}

/-- **Cuspidal characters are detected by translations.** For `Γ` a subgroup of `Γ₀(𝔫, 𝔞)` over
an integrally closed domain with finitely many units and `A` torsion-free, a character `Γ → A` is
cuspidal iff it vanishes on the translations of `Γ` at every cusp. -/
theorem mem_cuspidalHom_iff_lineStab (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) {R : Type v}
    {A : Type w} [Semiring R] [AddCommMonoid A] [Module R A] [IsAddTorsionFree A]
    {φ : Additive Γ →+ A} :
    φ ∈ cuspidalHom K Γ R A ↔
      ∀ c : ℙ K (Fin 2 → K), ∀ γ ∈ ((lineStab c.submodule).map toGL).subgroupOf Γ,
        φ (Additive.ofMul γ) = 0 :=
  mem_cuspidalHom_iff_of_relIndex_ne_zero
    (SpecialLinearGroup.map_toGL_lineStab_subgroupOf_le_stabilizer Γ)
    (Gamma0Component.relIndex_map_toGL_lineStab_ne_zero hΓ)

/-- **Cuspidal cohomology is the kernel of restriction to the translations.** For `Γ` a subgroup
of `Γ₀(𝔫, 𝔞)` over an integrally closed domain with finitely many units and `A` a torsion-free
trivial representation, a class in `H¹(Γ, A)` is cuspidal iff its restriction to the translations of
`Γ` at every cusp vanishes. -/
theorem mem_cuspidalH1_iff_lineStab (hΓ : Γ ≤ Gamma0Component 𝔫 𝔞) {k : Type u}
    [CommRing k] {A : Rep k Γ} [A.IsTrivial] [IsAddTorsionFree A] {x : H1 A} :
    x ∈ cuspidalH1 K A ↔
      ∀ c : ℙ K (Fin 2 → K),
        map (((lineStab c.submodule).map toGL).subgroupOf Γ).subtype (𝟙 (Rep.res _ A)) 1 x = 0 :=
  mem_cuspidalH1_iff_of_relIndex_ne_zero
    (SpecialLinearGroup.map_toGL_lineStab_subgroupOf_le_stabilizer Γ)
    (Gamma0Component.relIndex_map_toGL_lineStab_ne_zero hΓ)

end TauCeti.Bianchi
