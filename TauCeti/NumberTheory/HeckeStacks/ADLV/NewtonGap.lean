/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance.SmoothAverage
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Levi.Kottwitz
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Levi.ParabolicAlcove
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
public import TauCeti.NumberTheory.HeckeStacks.ADLV.DoubleFlat.Basic
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.ConvexHull

/-!
# The strict Newton gap and proper Levi subgroups

Let `b` be a base of a finite reduced crystallographic root pairing `P` over an ordered field, with
coweight space `N`, and let a compact group `Γ` act on `P` through automorphisms preserving `b`, for
instance the finite Galois group of a splitting field. For a coweight `λ` let `λ^◇` be its average
over `Γ`. Let `ν` be a dominant coweight, such as the Newton point of a `σ`-conjugacy class `[b]`.
This file studies the **strict Newton gap** `ν ≪ λ^◇`: every simple coroot occurs in `λ^◇ - ν` with
a positive coefficient (`RootPairing.rootConeStrongLT`).

As in the files this one builds on, a cocharacter `λ` acts on the apartment by `-λ`, so `t^λ` is the
translation by `-λ`, and an element with Newton point `ν` has among its twisted powers a translation
by `-n u ν`, for some `n ≠ 0` and some `u` in the Weyl group.

**Proper Levi subgroups.** Let `J` be a proper `Γ`-stable set of simple roots, with standard Levi
subgroup `M_J`, and let `f` be an element of its extended affine Weyl group `P∨ ⋊ W_J` with
translation part `-λ`. Under a strict gap, `f` has a different Kottwitz invariant for `M_J` than
every `z ∈ P∨ ⋊ W_J` whose Newton point is conjugate to that of `[b]` under the Weyl group of `P`
(`RootPairing.Base.leviKottwitz_ne_of_rootConeStrongLT`). So `f` is separated from all the classes
of `M_J` which map to `[b]`, not only from one of them; if `[b]` is not basic there can be several.
The root pairing need not be irreducible here. For irreducible `P` and an element `w = x t^λ y` in
normal form with `σ⁻¹(y) x ∈ W_J`, the element `x⁻¹ w σ(x)` has this form and `w` is a
`(J, x, σ)`-alcove element (`RootPairing.Base.exists_isParabolicAlcove_forall_leviKottwitz_ne`).
This is the combinatorial part of the proof that the affine Deligne–Lusztig variety `X_w(b)` is
empty when the finite part of `w` has proper `σ`-support.

The argument projects to the centre of `M_J`. Since a twisted power of `z` is the translation by
`-n u ν`, the averages of the translation part of `z` and of `-u ν` have the same image in the
quotient of `N` by the span of the coroots of `M_J`. The translation part of `f` is `-λ`. So if the
invariants of `f` and `z` agreed, `λ^◇` and `(u ν)^◇` would agree in that quotient. But
`(u ν)^◇ ≤ ν^◇ ≪ λ^◇`, so every simple coroot occurs in their difference.

Strictness is needed. For `A₁` and `J = ∅`, let `λ = ν = n α^∨` and let `f = z` be the translation
by `-λ`. Then the gap is zero and the invariants agree.

**Large translations.** The strict gap holds if `λ^◇ ≥ ν + 2ρ^∨`
(`RootPairing.rootConeStrongLT_of_add_twoWeylVector_rootConeLE`, for `P.flip`). For a root system
over an archimedean field the double-flat coweight then satisfies `(λ_w^♭♭)^◇ ≥ ν`. For basic `[b]`
in a semisimple group `ν` is zero. If moreover `Γ` permutes the irreducible components transitively,
the strict gap holds for every nonzero dominant `λ`
(`RootPairing.rootConeStrongLT_zero_smoothAverage`).

## Main results

* `RootPairing.Base.leviKottwitz_ne_of_rootConeStrongLT` and
  `RootPairing.Base.exists_isParabolicAlcove_forall_leviKottwitz_ne`: a strict gap excludes every
  class of a proper Levi subgroup with Newton point conjugate to `ν`. The second is for irreducible
  `P`.
* `RootPairing.Base.rootConeLE_smoothAverage_doubleFlatOfWeyl`: if `λ^◇ ≥ ν + 2ρ^∨`, then
  `(λ_w^♭♭)^◇ ≥ ν`.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §6.2 and §6.4.
* U. Görtz, X. He and S. Nie, *P-alcoves and nonemptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, Theorem 3.3.1 and §3.6.
* U. Görtz, X. He and S. Nie, *Erratum: P-alcoves and nonemptiness of affine Deligne–Lusztig
  varieties*, Proposition 0.0.2. It corrects Proposition 3.5.1 of the paper: the intersection of
  `[b]` with `M_J` is known to contain at most one class of `M_J` only if `[b]` is basic. This is
  why the results here exclude all the classes of `M_J` with Newton point conjugate to `ν`.
-/

public section

open Representation Submodule TauCeti

namespace RootPairing.Base

variable {ι R M N Γ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [Group Γ] [TopologicalSpace Γ]
  [SeparatelyContinuousMul Γ] [CompactSpace Γ] {P : RootPairing ι R M N} {b : P.Base}
  {μ : Γ →* P.Aut} [IsSmooth (P.dualGaloisRepresentation μ)] (hΓ : HasUnitProOrder R Γ)
  (hμ : ∀ γ, μ γ ∈ b.basedAut)

/-! ### The Kottwitz homomorphism of a proper Levi subgroup -/

section Levi

variable {J : Set b.support} (hJ : ∀ γ, b.basedAutSupportPerm ⟨μ γ, hμ γ⟩ '' J = J)

include hJ

/-- **A strict Newton gap excludes every class of a proper Levi subgroup with Newton point conjugate
to `ν`.** Let `J` be a proper `Γ`-stable set of simple roots, `ν` a dominant coweight and
`ν ≪ λ^◇`. Let `f` and `z` lie in `P∨ ⋊ W_J`, where `f` has translation part `-λ` and some
power `(z γ)ⁿ` with `n ≠ 0` is the translation by `-n (u ν)` for an element `u` of the Weyl group.
Then `z` and `f` have different Kottwitz invariants for the Levi subgroup of `J`. -/
theorem leviKottwitz_ne_of_rootConeStrongLT [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    (hJ' : J ≠ Set.univ) {ν lam : N} (hν : ν ∈ dominantChamber P.flip b.flip)
    (hgap : P.flip.rootConeStrongLT b.flip ν ((P.dualGaloisRepresentation μ).smoothAverage hΓ lam))
    {f z : b.leviExtendedAffineWeylGroup J} (hf : (f : N ≃ᵃ[R] N) 0 = -lam) {γ : Γ} {n : ℕ}
    (hn : n ≠ 0) (u : P.flip.weylGroup)
    (hz : ((z : N ≃ᵃ[R] N) * P.coweightAffineHom (μ γ)) ^ n =
      AffineEquiv.constVAdd R N (-(n • u • ν))) :
    b.leviKottwitz J μ z ≠ b.leviKottwitz J μ f := by
  intro h
  obtain ⟨hp, hpow⟩ := exists_mk_leviKottwitzKer_pow_apply_zero (μ := μ) z γ n
  rw [h, leviKottwitz_apply, toAdd_ofAdd, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq] at hpow
  have hmem := smoothAverage_mem_span_of_mem_leviKottwitzKer hΓ hμ hJ hpow
  -- The average of `λ - u ν` lies in the span of the simple coroots of `J`.
  have hsub : (((z : N ≃ᵃ[R] N) * P.coweightAffineHom (μ γ)) ^ n) 0 - n • (f : N ≃ᵃ[R] N) 0 =
      (n : R) • (lam - u • ν) := by
    simp only [hz, hf, AffineEquiv.constVAdd_apply, vadd_eq_add]
    generalize u • ν = ν'
    module
  rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_nsmul, hsub, map_smul,
    smul_mem_iff _ (Nat.cast_ne_zero.mpr hn), map_sub] at hmem
  -- This contradicts `(u ν)^◇ ≤ ν^◇ ≪ λ^◇`, where the second relation is the average of `ν ≪ λ^◇`.
  have := b.flip.isReduced
  have hle := rootConeLE_smoothAverage hΓ hμ
    (P.flip.rootConeLE_weylGroup_smul_of_mem_dominantChamber b.flip hν u)
  have hlt := rootConeStrongLT_smoothAverage hΓ hμ hgap
  rw [smoothAverage_smoothAverage] at hlt
  -- By definition of the flip, `b.flip` has the support of `b`, and `P.flip.root` is `P.coroot`. So
  -- `J` is also a set of simple roots of `b.flip`, and `hJ'` and `hmem` apply to `P.flip`.
  exact sub_notMem_span_of_rootConeStrongLT
    (P.flip.rootConeStrongLT_of_rootConeLE_of_rootConeStrongLT b.flip hle hlt) hJ' hmem

/-- **P-alcove elements with a strict Newton gap**, for an irreducible root pairing. Let `λ ∈ P∨` be
dominant and not orthogonal to any positive root made negative by `y⁻¹`, let `σ` be the action of an
element of `Γ`, and let
`σ⁻¹(y) x ∈ W_J` for a proper `Γ`-stable `J`. If `ν ≪ λ^◇`, then `w = x t_{-λ} y` is a
`(J, x, σ)`-alcove element, and `x⁻¹ w σ(x)` has a different Kottwitz invariant for the Levi
subgroup of `J` than every `z ∈ P∨ ⋊ W_J` some power `(z σ)ⁿ` of which, with `n ≠ 0`, is the
translation by `-n (u ν)` for an element `u` of the Weyl group. -/
theorem exists_isParabolicAlcove_forall_leviKottwitz_ne [Finite ι] [Nonempty ι]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (hJ' : J ≠ Set.univ) {ν lam : N}
    (hν : ν ∈ dominantChamber P.flip b.flip)
    (hgap : P.flip.rootConeStrongLT b.flip ν ((P.dualGaloisRepresentation μ).smoothAverage hΓ lam))
    (hlam : lam ∈ P.coweightLattice) (hdom : lam ∈ dominantChamber P.flip b.flip)
    {x y : P.weylGroup} (hy : ∀ i ∈ inversions P b y⁻¹, P.root' i lam ≠ 0) {γ : Γ}
    (hxy : b.conjWeylGroup ⟨μ γ, hμ γ⟩⁻¹ y * x ∈ (weylCoxeterSystem P b).parabolic J) :
    ∃ h : b.IsParabolicAlcove J ⟨μ γ, hμ γ⟩ x
        (P.coweightAffineHom x * (AffineEquiv.constVAdd R N (-lam) * P.coweightAffineHom y)),
      ∀ (z : b.leviExtendedAffineWeylGroup J) (n : ℕ) (u : P.flip.weylGroup), n ≠ 0 →
        ((z : N ≃ᵃ[R] N) * P.coweightAffineHom (μ γ)) ^ n =
          AffineEquiv.constVAdd R N (-(n • u • ν)) →
        b.leviKottwitz J μ z ≠ b.leviKottwitz J μ ⟨_, h.conj_mem⟩ := by
  refine ⟨(isParabolicAlcove_iff_of_mem_dominantChamber hlam hdom hy (hJ γ)).mpr hxy,
    fun z n u hn hz ↦ leviKottwitz_ne_of_rootConeStrongLT hΓ hμ hJ hJ' hν hgap ?_ hn u hz⟩
  rw [Subtype.coe_mk, inv_mul_cancel_left]
  simp

end Levi

/-! ### The range of large translations -/

section Range

variable [Finite ι] [P.IsCrystallographic] [Archimedean R] [P.IsReduced] [P.flip.IsReduced]
  [P.IsRootSystem]

include hμ in
/-- **The double-flat Newton inequality in the range `λ^◇ ≥ ν + 2ρ^∨`**: the average of `λ_w^♭♭` is
at least `ν`. -/
theorem rootConeLE_smoothAverage_doubleFlatOfWeyl (σ : P.Aut) (y : P.weylGroup) {ν lam : N}
    (h : P.flip.rootConeLE b.flip (ν + twoWeylVector P.flip b.flip)
      ((P.dualGaloisRepresentation μ).smoothAverage hΓ lam)) :
    P.flip.rootConeLE b.flip ν
      ((P.dualGaloisRepresentation μ).smoothAverage hΓ (b.doubleFlatOfWeyl σ y lam)) := by
  have hav := rootConeLE_smoothAverage hΓ hμ
    (b.rootConeLE_sub_twoWeylVector_doubleFlatOfWeyl σ y lam)
  have hinv : twoWeylVector P.flip b.flip ∈ invariants (P.dualGaloisRepresentation μ) := fun γ ↦ by
    rw [dualGaloisRepresentation_apply]
    exact smul_twoWeylVector_of_mem_basedAut (dualGaloisAction_preserves_dualBase hμ γ)
  rw [map_sub, smoothAverage_apply_of_mem_invariants _ hΓ hinv] at hav
  refine P.flip.rootConeLE_trans b.flip ?_ hav
  rwa [← P.flip.rootConeLE_add_right_iff b.flip _ _ (twoWeylVector P.flip b.flip), sub_add_cancel]

end Range

end RootPairing.Base
