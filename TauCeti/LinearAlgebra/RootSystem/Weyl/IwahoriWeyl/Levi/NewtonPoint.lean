/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Levi.Pairing
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Acceptable
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.HodgeInvariants
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.ConvexHull
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Dominance

/-!
# Newton points for a standard Levi subgroup

Let `P` be a root datum with cocharacter lattice `N` and base `b`, and let `J` be a set of simple
roots. The Iwahori–Weyl group `N ⋊ W_J` of the standard Levi subgroup `M_J` embeds in the group
`N ⋊ W` of `P` (`RootPairing.Base.leviInclusion`). Let `σ` and `τ` be endomorphisms of `N ⋊ W` and
`N ⋊ W_J` which are compatible with this inclusion, for instance the actions of Frobenius for a
Frobenius-stable `J`. An element `f` of `N ⋊ W_J` has an `M_J`-dominant Newton point `ν_M`, and its
image in `N ⋊ W` has a dominant Newton point `ν_G`. Both are elements of `ℚ ⊗ N`. This file compares
them with each other, and compares `ν_M` with the rational Hodge invariant `x^◇` of a cocharacter
`x`. The element `f` need not be basic in `M_J` or in the whole group.

* The Newton points of `f` and of its image agree before passing to dominant representatives. So
  `ν_G` is the dominant element of the Weyl orbit of `ν_M`, and `ν_G - ν_M` is a nonnegative
  rational combination of the simple coroots of `P`.
* Let `x` be a dominant cocharacter of `P` with the same Kottwitz class for `M_J` as `f`. Then
  `x^◇ - ν_M` is a rational combination of the coroots of `J`. The Kottwitz class of `f` is that of
  its translation part, so if `f` is the product of the translation by `x` and an element of `W_J`,
  the hypothesis holds.
* If `f` is basic in `M_J`, this determines `ν_M`: it is the component of `x^◇` central in `M_J`.

Finally, the dominant representative of an acceptable Newton point of `M_J` for `x` is an acceptable
Newton point of `P` for `x`. In terms of Kottwitz sets, the map `B(M_J) → B(G)` carries `B(M_J, x)`
to `B(G, x)`; here only the classes represented in the Iwahori–Weyl group are
considered.

## Main results

* `RootPairing.Base.newtonPoint_leviInclusion`: functoriality of the Newton point.
* `RootPairing.Base.dominantNewtonPoint_leviInclusion` and
  `RootPairing.Base.rootConeLE_dominantNewtonPoint_leviInclusion`: `ν_G` is the dominant
  representative of `ν_M`, and `ν_M ≤ ν_G`.
* `RootPairing.Base.hodgeDiamond_sub_dominantNewtonPoint_leviBase_mem_span_coroot`: `x^◇ - ν_M` lies
  in the rational span of the coroots of `J` if the Kottwitz classes for `M_J` agree.
  `RootPairing.Base.hodgeDiamond_sub_dominantNewtonPoint_leviBase_mem_span_coroot_iff` is the
  criterion, in which the classes need only agree up to torsion.
* `RootPairing.Base.dominantNewtonPoint_leviBase_eq_sub_rootSpanProj`: the Newton point of an
  element basic in `M_J`.
* `RootPairing.Base.dominantRepresentative_mem_acceptableNewtonPoints_of_leviBase`: acceptable
  Newton points of `M_J` give acceptable Newton points of `P`. In particular basic elements of `M_J`
  do (`RootPairing.Base.dominantNewtonPoint_leviInclusion_mem_acceptableNewtonPoints`).

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), §6.2.
* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math. J.
  171 (2022), §1.1 (basic elements of Levi subgroups).
* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§4, 6.
-/

public section

open MulAction Representation Set TauCeti TensorProduct

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} {b : P.Base}
  {J : Set b.support}
  {τ : (b.leviPairing J).extendedAffineWeylGroup →* (b.leviPairing J).extendedAffineWeylGroup}
  {f : (b.leviPairing J).extendedAffineWeylGroup}

/-! ### The image of a Newton point -/

section Inclusion

variable {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
  (hτσ : ∀ u, b.leviInclusion J (τ u) = σ (b.leviInclusion J u))
include hτσ

/-- The `n`-th twisted norm of `f` is the translation by `x`, for an admissible exponent `n`,
exactly when the same holds for the image of `f` in `N ⋊ W`. -/
theorem isNormTranslation_leviInclusion_iff {n : ℕ} {x : N} :
    P.extendedAffineWeylGroup.subtype.IsNormTranslation σ (b.leviInclusion J f) n x ↔
      (b.leviPairing J).extendedAffineWeylGroup.subtype.IsNormTranslation τ f n x :=
  MonoidHom.isNormTranslation_map_iff (e := LinearEquiv.refl ℤ N) (b.leviInclusion_injective J) hτσ
    fun g y ↦ by simp

/-- **Functoriality of the Newton point**: `f` and its image in `N ⋊ W` have the same Newton point
in `ℚ ⊗ N`. -/
theorem newtonPoint_leviInclusion :
    P.extendedAffineWeylGroup.subtype.newtonPoint σ (b.leviInclusion J f) =
      (b.leviPairing J).extendedAffineWeylGroup.subtype.newtonPoint τ f := by
  simpa using MonoidHom.newtonPoint_map_of_injective
    (b.leviPairing J).extendedAffineWeylGroup.subtype τ f (e := LinearEquiv.refl ℤ N)
    (ρ' := P.extendedAffineWeylGroup.subtype) (b.leviInclusion_injective J) hτσ fun g y ↦ by simp

variable [Finite ι] [P.flip.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **The dominant Newton points for `M_J` and for `P` are conjugate under the Weyl group**: the
dominant Newton point of the image of `f` in `N ⋊ W` is the dominant representative of the
`M_J`-dominant Newton point of `f`. -/
theorem dominantNewtonPoint_leviInclusion :
    b.dominantNewtonPoint σ (b.leviInclusion J f) =
      (P.flip.baseChange ℚ).dominantRepresentative (b.flip.baseChange ℚ)
        ((b.leviBase J).dominantNewtonPoint τ f) := by
  rw [dominantNewtonPoint_def, dominantNewtonPoint_def, newtonPoint_leviInclusion hτσ,
    dominantRepresentative_dominantRepresentative_leviBase]

/-- **The dominant Newton point for `P` is at least that for `M_J`**: the difference is a
nonnegative rational combination of the simple coroots of `P`. -/
theorem rootConeLE_dominantNewtonPoint_leviInclusion :
    (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ)
      ((b.leviBase J).dominantNewtonPoint τ f) (b.dominantNewtonPoint σ (b.leviInclusion J f)) := by
  rw [dominantNewtonPoint_leviInclusion hτσ]
  exact rootConeLE_dominantRepresentative _ _

end Inclusion

/-! ### Comparison with a Hodge invariant -/

section Hodge

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]
  {μ : Γ →* P.Aut} {φ : Γ} [IsSmooth (P.dualGaloisRepresentation μ)]
  (hμ : ∀ γ i, (μ γ).indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J)
  [Finite ι] [P.flip.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M]

section Kottwitz

variable (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
  (hτ : ∀ u, (τ u).val 0 - (μ φ).coweightEquiv.symm (u.val 0) ∈ (b.leviPairing J).corootSpan ℤ)
  (hf : ∃ n x, (b.leviPairing J).extendedAffineWeylGroup.subtype.IsNormTranslation τ f n x)
  {x : N} (hx : x ∈ dominantChamber P.flip b.flip)
include hφ hτ hf hx

/-- **The rational Hodge invariant and the Newton point for a Levi subgroup.** Let `x` be a dominant
cocharacter of `P`. The difference between `x^◇` and the `M_J`-dominant Newton point of `f` is a
rational combination of the coroots of `J` exactly when the Kottwitz class of `f` for `M_J` is that
of `x`, up to torsion. -/
theorem hodgeDiamond_sub_dominantNewtonPoint_leviBase_mem_span_coroot_iff :
    b.hodgeDiamond μ x - (b.leviBase J).dominantNewtonPoint τ f ∈
        Submodule.span ℚ ((fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] P.coroot j) '' (Subtype.val '' J)) ↔
      IsOfFinAddOrder ((b.leviPairing J).hodgeSharp (leviAutHom hμ) x -
        (b.leviPairing J).hodgeSharp (leviAutHom hμ) (f.val 0)) := by
  rw [← b.rootSpan_baseChange_flip_leviPairing J ℚ,
    ← hodgeDiamond_leviBase_of_mem_dominantChamber hμ hx]
  exact hodgeDiamond_sub_dominantNewtonPoint_mem_rootSpan_iff _
    (fun γ ↦ leviAutHom_mem_zpowers hμ (hφ γ)) (by simpa using hτ) hf

/-- **Equal Kottwitz classes for a Levi subgroup.** Let `x` be a dominant cocharacter of `P`. If `f`
and `x` have the same Kottwitz class for `M_J`, the difference between `x^◇` and the `M_J`-dominant
Newton point of `f` is a rational combination of the coroots of `J`. -/
theorem hodgeDiamond_sub_dominantNewtonPoint_leviBase_mem_span_coroot
    (hκ : (b.leviPairing J).hodgeSharp (leviAutHom hμ) (f.val 0) =
      (b.leviPairing J).hodgeSharp (leviAutHom hμ) x) :
    b.hodgeDiamond μ x - (b.leviBase J).dominantNewtonPoint τ f ∈
      Submodule.span ℚ ((fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] P.coroot j) '' (Subtype.val '' J)) := by
  rw [hodgeDiamond_sub_dominantNewtonPoint_leviBase_mem_span_coroot_iff hμ hφ hτ hf hx, hκ,
    sub_self]
  exact .zero

/-- **The Newton point of a basic element of a Levi subgroup.** Let `x` be a dominant cocharacter of
`P`. If `f` is basic in `M_J`, that is, all roots of `M_J` vanish on its `M_J`-dominant Newton
point, and `f` and `x` have the same Kottwitz class for `M_J` up to torsion, then this Newton point
is the component of `x^◇` central in `M_J`. -/
theorem dominantNewtonPoint_leviBase_eq_sub_rootSpanProj
    (hκ : IsOfFinAddOrder ((b.leviPairing J).hodgeSharp (leviAutHom hμ) x -
      (b.leviPairing J).hodgeSharp (leviAutHom hμ) (f.val 0)))
    (hν : (b.leviBase J).dominantNewtonPoint τ f ∈
      ((b.leviPairing J).flip.baseChange ℚ).corootKer) :
    (b.leviBase J).dominantNewtonPoint τ f = b.hodgeDiamond μ x -
      ((b.leviPairing J).flip.baseChange ℚ).rootSpanProj (b.hodgeDiamond μ x) := by
  rw [← hodgeDiamond_leviBase_of_mem_dominantChamber hμ hx]
  exact dominantNewtonPoint_eq_sub_rootSpanProj _ (fun γ ↦ leviAutHom_mem_zpowers hμ (hφ γ))
    (by simpa using hτ) hf hκ hν

end Kottwitz

/-! ### Acceptable Newton points -/

/-- **Acceptable Newton points for a Levi subgroup.** Let `Γ` preserve the base and let `x` be a
cocharacter. If `ν` is an acceptable Newton point of `M_J` for `x`, its dominant representative is
an acceptable Newton point of `P` for `x`. -/
theorem dominantRepresentative_mem_acceptableNewtonPoints_of_leviBase
    {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
    (hτσ : ∀ u, b.leviInclusion J (τ u) = σ (b.leviInclusion J u)) (hb : ∀ γ, μ γ ∈ b.basedAut)
    {x : N} {ν : ℚ ⊗[ℤ] N}
    (hν : ν ∈ (b.leviBase J).acceptableNewtonPoints (leviAutHom hμ) τ x) :
    (P.flip.baseChange ℚ).dominantRepresentative (b.flip.baseChange ℚ) ν ∈
      b.acceptableNewtonPoints μ σ x := by
  obtain ⟨hle, w, hw, rfl⟩ := mem_acceptableNewtonPoints.mp hν
  refine mem_acceptableNewtonPoints.mpr ⟨?_, b.leviInclusion J w, ?_,
    dominantNewtonPoint_leviInclusion hτσ⟩
  · -- So `ν` lies in the convex hull of the orbit of the invariant for `M_J` under its Weyl group.
    have hmem := mem_convexHull_orbit_weylGroup_of_rootConeLE _ _
      (dominantNewtonPoint_mem_dominantChamber _ _ _) hle
    refine rootConeLE_trans _ _ ?_ (rootConeLE_dominantRepresentative_hodgeDiamond_leviBase hμ hb x)
    exact (rootConeLE_dominantRepresentative_iff _).mpr <| convexHull_mono
      (orbit_weylGroup_subset_of_range_reflection_subset
        (b.range_reflection_baseChange_flip_leviPairing_subset J ℚ) _) hmem
  · rw [coe_leviInclusion]
    exact hodgeSharp_eq_of_hodgeSharp_leviPairing_eq hμ hw

/-- **Basic elements of a Levi subgroup have acceptable Newton points.** If `f` is basic in `M_J`
and has the same Kottwitz class for `M_J` as the cocharacter `x`, the dominant Newton point of the
image of `f` in `N ⋊ W` is an acceptable Newton point of `P` for `x`. -/
theorem dominantNewtonPoint_leviInclusion_mem_acceptableNewtonPoints
    {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
    (hτσ : ∀ u, b.leviInclusion J (τ u) = σ (b.leviInclusion J u))
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut)
    (hτ : ∀ u, (τ u).val 0 - (μ φ).coweightEquiv.symm (u.val 0) ∈ (b.leviPairing J).corootSpan ℤ)
    (hf : ∃ n x, (b.leviPairing J).extendedAffineWeylGroup.subtype.IsNormTranslation τ f n x)
    {x : N} (hκ : (b.leviPairing J).hodgeSharp (leviAutHom hμ) (f.val 0) =
      (b.leviPairing J).hodgeSharp (leviAutHom hμ) x)
    (hν : (b.leviBase J).dominantNewtonPoint τ f ∈
      ((b.leviPairing J).flip.baseChange ℚ).corootKer) :
    b.dominantNewtonPoint σ (b.leviInclusion J f) ∈ b.acceptableNewtonPoints μ σ x := by
  rw [dominantNewtonPoint_leviInclusion hτσ]
  refine dominantRepresentative_mem_acceptableNewtonPoints_of_leviBase hμ hτσ
    (fun γ ↦ Subgroup.zpowers_le.mpr hb (hφ γ)) ?_
  exact dominantNewtonPoint_mem_acceptableNewtonPoints_of_mem_corootKer
    (fun γ ↦ leviAutHom_mem_zpowers hμ (hφ γ)) (leviAutHom_mem_basedAut hμ hb) (by simpa using hτ)
    hf hκ hν

end Hodge

end RootPairing.Base
