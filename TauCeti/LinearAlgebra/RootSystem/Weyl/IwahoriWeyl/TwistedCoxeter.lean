/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Hecke.TwistedCocenter
public import TauCeti.GroupTheory.Coxeter.TwistedCoxeterElement.Basic
public import TauCeti.LinearAlgebra.RootSystem.Component.Basic
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NormalForm
import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism.Length
import TauCeti.GroupTheory.Coxeter.TwistedCoxeterElement.Reduction
import TauCeti.LinearAlgebra.RootSystem.Coxeter.BasedAut
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.AlcoveShift
import TauCeti.LinearAlgebra.RootSystem.Weyl.MinimalCosetRep

/-!
# Reduction of `a t_λ` to a twisted Coxeter element

Let `b` be a base of a finite reduced root datum `P` with cocharacter lattice `N` and Weyl group
`W`, and let the based automorphism `σ` be the action of Frobenius for an unramified reductive
group. It acts on the Iwahori–Weyl group `N ⋊ W` by conjugation. Let `λ ∈ N` be dominant, and let
`a ∈ W` have full `σ`-support, that is, `a` lies in no proper `σ`-stable standard parabolic
subgroup. If `λ` is not orthogonal to any nonempty `σ`-stable union of components of `P`, this file
constructs a `σ`-twisted Coxeter element `c` of `W` and a reduction path from `a t_λ` to `t_λ c`,
all of whose steps are `σ`-conjugations by simple reflections of `W`
(`RootPairing.Base.exists_hasReductionPath_isTwistedCoxeterElement`).

In the Iwahori–Hecke algebra this gives He's comparison

`T_{a t_λ} ≡ z ^ (ℓ(a) - ℓ(c)) T_{t_λ c} + (a combination of the T_w with coefficients in ℕ[z])`

modulo the `σ`-twisted commutators, for the quadratic relations `T_s² = z T_s + 1`
(`RootPairing.Base.exists_Tw_sModEq_isTwistedCoxeterElement`).

## Implementation notes

The Hecke algebra in this library belongs to a Coxeter system, so the comparison is stated in the
Hecke algebra of the affine Weyl group `Q∨ ⋊ W`. The elements `a t_λ` and `t_λ c` have the same
component `ω` in the length-zero subgroup `Ω`. Write them as `v ω` and `x ω`. In the coset
`(Q∨ ⋊ W) ω` the `σ`-conjugation becomes the twisted conjugation of `Q∨ ⋊ W` for `Ad(ω) ∘ σ`, which
is a diagram automorphism (`RootPairing.Base.exists_diagramAut_eq_conj`).

As in `TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NormalForm`, the fundamental alcove lies in
the dominant chamber and `t_λ` is the translation by `λ`.

## Main results

* `RootPairing.Base.exists_hasReductionPath_isTwistedCoxeterElement`: the reduction path from
  `a t_λ` to `t_λ c`.
* `RootPairing.Base.exists_diagramAut_eq_conj`: `Ad(ω) ∘ σ` acts on the affine Weyl group as a
  diagram automorphism.
* `RootPairing.Base.exists_Tw_sModEq_isTwistedCoxeterElement`: the comparison in the Hecke algebra.
* `RootPairing.Base.exists_mem_root'_ne_zero_of_reachable`: the hypothesis on `λ` holds if `σ`
  permutes the components transitively and `λ` is not orthogonal to all roots.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Proposition 11.6.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §6.3.
-/

public section

open CoxeterMatrix.HeckeAlgebra Module Polynomial Set TauCeti

namespace RootPairing.Base

section Component

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} {b : P.Base}

/-- **Transitive action on the components.** Suppose that `σ` permutes the connected components of
the graph of nonorthogonal simple roots, the underlying graph of the Dynkin diagram, transitively.
If `λ` is not orthogonal to all roots, then every nonempty
`σ`-stable set `J` of simple roots that is orthogonal to its complement contains a simple root that
does not vanish on `λ`. -/
theorem exists_mem_root'_ne_zero_of_reachable {σ : b.basedAut}
    (hσ : ∀ i k : b.support, ∃ n : ℕ,
      (P.nonorthogonalGraph.comap (↑)).Reachable ((b.basedAutSupportPerm σ ^ n) i) k)
    {lam : N} (h0 : ∃ i, P.root' i lam ≠ 0) {J : Set b.support} (hJ : J.Nonempty)
    (hJσ : b.basedAutSupportPerm σ '' J = J) (hJJ : ∀ i ∈ J, ∀ k ∉ J, P.IsOrthogonal i k) :
    ∃ i ∈ J, P.root' i lam ≠ 0 := by
  -- The set `J` is a union of components, so it contains all simple roots.
  have hreach {i k : b.support} (hik : (P.nonorthogonalGraph.comap (↑)).Reachable i k)
      (hi : i ∈ J) : k ∈ J := by
    obtain ⟨p⟩ := hik
    induction p with
    | nil => exact hi
    | cons hadj _ ih =>
      exact ih (by_contra fun hk ↦ (P.nonorthogonalGraph_adj.mp hadj).2 (hJJ _ hi _ hk))
  have hpow (n : ℕ) {i} (hi : i ∈ J) : (b.basedAutSupportPerm σ ^ n) i ∈ J := by
    induction n with
    | zero => exact hi
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hJσ]; exact mem_image_of_mem _ ih
  obtain ⟨i, hi⟩ := hJ
  by_contra! h
  -- The roots are combinations of simple roots, so they all vanish on `λ`.
  obtain ⟨k, hk⟩ := h0
  have hle : Submodule.span R (P.root '' b.support) ≤ LinearMap.ker (P.toLinearMap.flip lam) := by
    rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨n, hn⟩ := hσ i ⟨m, hm⟩
    exact h ⟨m, hm⟩ (hreach hn (hpow n hi))
  exact hk (hle (b.span_root_support.ge (Submodule.subset_span (mem_range_self k))))

end Component

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base}
variable [Finite ι] [Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] [DecidableEq ι]
  [Fintype P.rationalRootSystem.Component] [DecidableEq P.rationalRootSystem.Component]

/-- **Reduction of `a t_λ` to a twisted Coxeter element.** Let `λ` be dominant and let `σ` be a
based automorphism, such that every nonempty `σ`-stable set of simple roots that is orthogonal to
its complement contains a simple root that does not vanish on `λ`. Let `a` be an element of the Weyl
group that lies in no proper `σ`-stable standard parabolic subgroup. Then there is a `σ`-twisted
Coxeter element `c` such that `t_λ c` has minimal length in `W t_λ c`, and a reduction path from
`a t_λ` to `t_λ c` with `ℓ(a) - ℓ(c)` multiplication steps that only uses the simple reflections of
the finite Weyl group. -/
theorem exists_hasReductionPath_isTwistedCoxeterElement (σ : b.basedAut) {lam : N}
    (hlam : lam ∈ dominantChamber P.flip b.flip)
    (hσ : ∀ J : Set b.support, J.Nonempty → b.basedAutSupportPerm σ '' J = J →
      (∀ i ∈ J, ∀ k ∉ J, P.IsOrthogonal i k) → ∃ i ∈ J, P.root' i lam ≠ 0)
    {a : P.weylGroup} (ha : ∀ J, b.basedAutSupportPerm σ '' J = J →
      a ∈ (weylCoxeterSystem P b).parabolic J → J = univ) :
    ∃ c n, (weylCoxeterSystem P b).IsTwistedCoxeterElement (b.basedAutSupportPerm σ) c ∧
      b.IsMinimalInFiniteCoset
        (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine c) ∧
      n + (weylCoxeterSystem P b).length c = (weylCoxeterSystem P b).length a ∧
      (P.conjExtendedAffineWeylGroup σ).toMonoidHom.HasReductionPath b.iwahoriWeylLength
        (fun i : b.support ↦ P.weylGroupToExtendedAffine (weylGroup.ofIdx P i)) n
        (P.weylGroupToExtendedAffine a * P.cocharacterTranslation (.ofAdd lam))
        (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine c) := by
  have hmin {y : P.weylGroup}
      (hy : (weylCoxeterSystem P b).IsMinimalCosetRep {i | P.root' i lam = 0} y⁻¹) :
      b.IsMinimalInFiniteCoset
        (P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine y) :=
    b.isMinimalInFiniteCoset_cocharacterTranslation_mul_weylGroupToExtendedAffine_iff.mpr
      ⟨hlam, (isMinimalCosetRep_iff_forall_mem_inversions_root'_ne_zero hlam).mp hy⟩
  have key := (weylCoxeterSystem P b).exists_hasReductionPath_isTwistedCoxeterElement
    (τ := (P.conjExtendedAffineWeylGroup σ).toMonoidHom) (ℓ' := b.iwahoriWeylLength)
    (j := P.weylGroupToExtendedAffine) (u := P.cocharacterTranslation (.ofAdd lam))
    (I := {i | P.root' i lam = 0})
    (fun i ↦ ?_) (fun x y hy ↦ ?_) (fun i hi ↦ ?_) (fun J hJ hJσ hM ↦ ?_) ha
  · obtain ⟨c, n, hc, hcmin, hn, hpath⟩ := key
    exact ⟨c, n, hc, hmin hcmin, hn, by simpa only [weylCoxeterSystem_simple] using hpath⟩
  · rw [MulEquiv.coe_toMonoidHom, ← weylGroupToExtendedAffine_conjWeylGroup]
    simp
  · rw [mul_assoc, length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq]
    exact (hmin hy).iwahoriWeylLength_mul_add_ncard_inversions x
  · -- A simple reflection fixing `λ` commutes with `t_λ`.
    rw [weylCoxeterSystem_simple, commute_iff_eq,
      weylGroupToExtendedAffine_mul_cocharacterTranslation]
    congr 3
    rw [weylGroup.coe_ofIdx, Equiv.reflection_coweightEquiv, LinearEquiv.symm_apply_eq,
      coreflection_apply, show P.root' i lam = 0 from hi, zero_smul, sub_zero]
  · by_contra hne
    obtain ⟨i, hi, h⟩ := hσ J (ne_empty_iff_nonempty.mp hne) hJσ fun i hi k hk ↦
      (coxeterMatrixOfBase_eq_two_iff P b i k).mp (hM i hi k hk)
    exact h (hJ hi)

/-- **`Ad(ω) ∘ σ` is a diagram automorphism of the affine Weyl group**, for a based automorphism `σ`
and an element `ω` of the length-zero subgroup `Ω`. -/
theorem exists_diagramAut_eq_conj (σ : b.basedAut) (ω : P.componentAlcoveStabilizer b) :
    ∃ e he, ∀ x : P.affineWeylGroup,
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.diagramAut e he x) =
        Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω *
          P.conjExtendedAffineWeylGroup σ
            (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup x) *
          (Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω)⁻¹ := by
  let ψ : P.affineWeylGroup ≃* P.affineWeylGroup := P.affineWeylGroup.normalizerMonoidHom
    ⟨ω * P.coweightAffineHom σ, mul_mem
      (componentAlcoveStabilizer_le_normalizer_affineWeylGroup b ω.property)
      (P.range_coweightAffineHom_le_normalizer_affineWeylGroup ⟨_, rfl⟩)⟩
  have hψ (x : P.affineWeylGroup) :
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup (ψ x) =
        Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω *
          P.conjExtendedAffineWeylGroup σ
            (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup x) *
          (Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω)⁻¹ :=
    Subtype.ext (by simp [ψ, mul_assoc])
  obtain ⟨e, he, h⟩ := b.componentAffineWeylCoxeterSystem.exists_eq_diagramAut_of_forall_length_eq
    ψ fun x ↦ by
      rw [← iwahoriWeylLength_inclusion_affineWeylGroup, hψ, ← map_inv,
        iwahoriWeylLength_mul_inclusion_componentAlcoveStabilizer,
        iwahoriWeylLength_inclusion_componentAlcoveStabilizer_mul,
        b.iwahoriWeylLength_conjExtendedAffineWeylGroup σ.property,
        iwahoriWeylLength_inclusion_affineWeylGroup]
  exact ⟨e, he, fun x ↦ by rw [← h, hψ]⟩

/-- **He's comparison in the twisted cocenter of the affine Hecke algebra.** Let `λ`, `σ` and `a` be
as in `RootPairing.Base.exists_hasReductionPath_isTwistedCoxeterElement`, and write `a t_λ = v ω`
with `v` in the affine Weyl group and `ω` in the length-zero subgroup `Ω`. Let `e` be the diagram
automorphism by which `Ad(ω) ∘ σ` acts on the affine Weyl group. Then there is a `σ`-twisted Coxeter
element `c` of the finite Weyl group with `t_λ c = x ω` for some `x` in the affine Weyl group, such
that `T_v` is congruent to the sum of `z ^ (ℓ(a) - ℓ(c)) T_x` and of a combination of the `T_w`
whose coefficients are polynomials in `z` with coefficients in `ℕ`, modulo twisted commutators for
`e`.
Here `T_s ^ 2 = z T_s + 1` for the simple reflections `s`. -/
theorem exists_Tw_sModEq_isTwistedCoxeterElement {R : Type*} [CommRing R] (z : R) (σ : b.basedAut)
    {lam : N} (hlam : lam ∈ dominantChamber P.flip b.flip)
    (hσ : ∀ J : Set b.support, J.Nonempty → b.basedAutSupportPerm σ '' J = J →
      (∀ i ∈ J, ∀ k ∉ J, P.IsOrthogonal i k) → ∃ i ∈ J, P.root' i lam ≠ 0)
    {a : P.weylGroup} (ha : ∀ J, b.basedAutSupportPerm σ '' J = J →
      a ∈ (weylCoxeterSystem P b).parabolic J → J = univ)
    {v : P.affineWeylGroup} {ω : P.componentAlcoveStabilizer b}
    (hv : Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup v *
        Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω =
      P.weylGroupToExtendedAffine a * P.cocharacterTranslation (.ofAdd lam))
    (e : b.AffineDynkinNode ≃ b.AffineDynkinNode) (he)
    (hω : ∀ x : P.affineWeylGroup,
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup
          (b.componentAffineWeylCoxeterSystem.diagramAut e he x) =
        Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω *
          P.conjExtendedAffineWeylGroup σ
            (Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup x) *
          (Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω)⁻¹) :
    ∃ c x, ∃ p : P.affineWeylGroup →₀ ℕ[X],
      (weylCoxeterSystem P b).IsTwistedCoxeterElement (b.basedAutSupportPerm σ) c ∧
      Subgroup.inclusion P.affineWeylGroup_le_extendedAffineWeylGroup x *
          Subgroup.inclusion (P.componentAlcoveStabilizer_le_extendedAffineWeylGroup b) ω =
        P.cocharacterTranslation (.ofAdd lam) * P.weylGroupToExtendedAffine c ∧
      Tw z b.componentAffineWeylCoxeterSystem v ≡
        z ^ ((weylCoxeterSystem P b).length a - (weylCoxeterSystem P b).length c) •
            Tw z b.componentAffineWeylCoxeterSystem x +
          p.sum fun w q ↦ aeval z q • Tw z b.componentAffineWeylCoxeterSystem w
        [SMOD twistedCommutatorSubmodule R (RingHomClass.toRingHom (diagramAut z e he))] := by
  obtain ⟨c, n, hc, -, hn, hpath⟩ :=
    exists_hasReductionPath_isTwistedCoxeterElement σ hlam hσ ha
  -- The simple reflections of the finite Weyl group are among those of the affine Weyl group.
  have hsimple (i : b.support) : ∃ s, Subgroup.inclusion
      P.affineWeylGroup_le_extendedAffineWeylGroup (b.componentAffineWeylCoxeterSystem.simple s) =
        P.weylGroupToExtendedAffine (weylGroup.ofIdx P i) := by
    refine ⟨⟨P.rationalRootSystem.componentOf i, some ⟨⟨i, rfl⟩, by simp⟩⟩, Subtype.ext ?_⟩
    simp
  rw [← hv] at hpath
  obtain ⟨x, hx, hpath⟩ := (hpath.of_forall_exists_eq hsimple).exists_of_mul_right
    (τ' := (b.componentAffineWeylCoxeterSystem.diagramAut e he).toMonoidHom)
    (ℓ' := b.componentAffineWeylCoxeterSystem.length)
    (t := b.componentAffineWeylCoxeterSystem.simple) hω (fun x ↦ by
      rw [iwahoriWeylLength_mul_inclusion_componentAlcoveStabilizer,
        iwahoriWeylLength_inclusion_affineWeylGroup]) fun _ ↦ rfl
  obtain ⟨p, hp⟩ := exists_Tw_sModEq_of_hasReductionPath z _ e he hpath
  exact ⟨c, x, p, hc, hx, by rwa [← hn, Nat.add_sub_cancel]⟩

end RootPairing.Base
