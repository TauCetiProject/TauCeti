/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi.Pairing
import TauCeti.LinearAlgebra.RootSystem.RootSpan

/-!
# Hodge invariants for a standard Levi subgroup

Let `P` be a root datum with cocharacter lattice `N` and base `b`, and let a group `Γ` act on `P` by
`μ`. Let `J` be a set of simple roots such that `Γ` permutes the roots of the standard Levi subgroup
`M_J`. Then `Γ` acts on the root pairing of `M_J` (`RootPairing.Base.leviAutHom`), which has the
same cocharacter lattice. This file compares the two Hodge invariants of a cocharacter `x` for `M_J`
and for `P`.

* The integral invariant for `M_J` is the class of `x` in the coinvariants `(N ⧸ Q_J^∨)_Γ`, for the
  coroot lattice `Q_J^∨` of `M_J`. It determines the invariant `x^♯` for `P`, in
  `(N ⧸ ℤΦ^∨)_Γ`, but not conversely.
* The rational invariant `x^◇` is the `Γ`-average of the dominant representative of `x`. If `x` is
  dominant for `P`, it is dominant for `M_J`, and the two rational invariants agree.

The dominant representatives in `ℚ ⊗ N` are compared too: the Weyl group `W_J` of `M_J` is a
subgroup of that of `P`, so a vector and its `M_J`-dominant representative have the same dominant
representative for `P`.

The kernel of the map `(N ⧸ Q_J^∨)_Γ → (N ⧸ ℤΦ^∨)_Γ` is studied in
`TauCeti.LinearAlgebra.RootSystem.DualAction.LeviKernel`.

## Main results

* `RootPairing.Base.hodgeSharp_eq_of_hodgeSharp_leviPairing_eq`: the integral Hodge invariant for
  `M_J` determines that for `P`.
* `RootPairing.Base.hodgeDiamond_leviBase_of_mem_dominantChamber`: the rational Hodge invariants of
  a dominant cocharacter agree.
* `RootPairing.Base.rootConeLE_dominantRepresentative_hodgeDiamond_leviBase`: for an arbitrary
  cocharacter, the one for `M_J` has dominant representative at most the one for `P`.
* `RootPairing.Base.dominantRepresentative_dominantRepresentative_leviBase`: the dominant
  representative for `P` can be computed after passing to the one for `M_J`.

## References

* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§4, 7.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), §6.2.
-/

public section

open MulAction Representation Set TauCeti TensorProduct

namespace RootPairing.Base

/-! ### The action on cocharacters -/

section Action

variable {ι R M N Γ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} {b : P.Base} {J : Set b.support}

/-- The action on the root pairing of `M_J` is the given one on cocharacters. -/
@[simp]
theorem dualGaloisRepresentation_leviAutHom [Monoid Γ] {μ : Γ →* P.Aut}
    (hμ : ∀ γ i, (μ γ).indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J) :
    (b.leviPairing J).dualGaloisRepresentation (leviAutHom hμ) = P.dualGaloisRepresentation μ :=
  MonoidHom.ext fun γ ↦ LinearMap.ext fun x ↦ by
    simp only [dualGaloisRepresentation_apply_eq_coweightEquiv_symm, leviAutHom_apply,
      coweightEquiv_leviAut]

/-- If the action on the cocharacters of `P` is smooth, so is that on the cocharacters of `M_J`. -/
instance isSmooth_dualGaloisRepresentation_leviAutHom [Group Γ] [TopologicalSpace Γ]
    {μ : Γ →* P.Aut} (hμ : ∀ γ i, (μ γ).indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J)
    [IsSmooth (P.dualGaloisRepresentation μ)] :
    IsSmooth ((b.leviPairing J).dualGaloisRepresentation (leviAutHom hμ)) := by
  rwa [dualGaloisRepresentation_leviAutHom]

end Action

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} {b : P.Base}
  {J : Set b.support}

/-! ### The integral invariant -/

section Sharp

variable {Γ : Type*} [Monoid Γ] {μ : Γ →* P.Aut}
  (hμ : ∀ γ i, (μ γ).indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J)

/-- A cocharacter with trivial integral Hodge invariant for `M_J` has trivial integral Hodge
invariant for `P`. -/
theorem ker_hodgeSharp_leviPairing_le :
    LinearMap.ker ((b.leviPairing J).hodgeSharp (leviAutHom hμ)) ≤
      LinearMap.ker (P.hodgeSharp μ) := by
  rw [ker_hodgeSharp, ker_hodgeSharp, dualGaloisRepresentation_leviAutHom]
  exact sup_le_sup_right (b.corootSpan_leviPairing_le_corootSpan J ℤ) _

/-- **The integral Hodge invariant for `M_J` determines that for `P`.** -/
theorem hodgeSharp_eq_of_hodgeSharp_leviPairing_eq {x y : N}
    (h : (b.leviPairing J).hodgeSharp (leviAutHom hμ) x =
      (b.leviPairing J).hodgeSharp (leviAutHom hμ) y) :
    P.hodgeSharp μ x = P.hodgeSharp μ y :=
  LinearMap.sub_mem_ker_iff.mp <| ker_hodgeSharp_leviPairing_le hμ <|
    LinearMap.sub_mem_ker_iff.mpr h

end Sharp

/-! ### The rational invariant -/

/-- **The rational Hodge invariants of a dominant cocharacter** for `M_J` and for `P` agree. -/
theorem hodgeDiamond_leviBase_of_mem_dominantChamber {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [CompactSpace Γ] {μ : Γ →* P.Aut}
    (hμ : ∀ γ i, (μ γ).indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J)
    [IsSmooth (P.dualGaloisRepresentation μ)] [Finite ι] [P.flip.IsReduced] {x : N}
    (hx : x ∈ dominantChamber P.flip b.flip) :
    (b.leviBase J).hodgeDiamond (leviAutHom hμ) x = b.hodgeDiamond μ x := by
  rw [hodgeDiamond_of_mem_dominantChamber _ _
      (b.dominantChamber_flip_subset_dominantChamber_flip_leviBase J hx),
    hodgeDiamond_of_mem_dominantChamber _ _ hx]
  simp only [dualGaloisRepresentation_leviAutHom]

/-! ### Rational cocharacters -/

section BaseChange

variable (b J) (S : Type*) [CommRing S] [FaithfulSMul ℤ S] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The span of the coroots of `M_J` in `S ⊗ N`, for instance in `ℚ ⊗ N`, is spanned by the simple
coroots of `J`. -/
theorem rootSpan_baseChange_flip_leviPairing [Finite ι] :
    ((b.leviPairing J).flip.baseChange S).rootSpan S =
      Submodule.span S ((fun j ↦ (1 : S) ⊗ₜ[ℤ] P.coroot j) '' (Subtype.val '' J)) := by
  rw [rootSpan_baseChange, rootSpan_flip, corootSpan_leviPairing, Submodule.baseChange_span,
    image_image]
  simp only [TensorProduct.mk_apply]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The reflections of `N` in the roots of `M_J` are among those in the roots of `P`. -/
theorem range_reflection_flip_leviPairing_subset :
    range (b.leviPairing J).flip.reflection ⊆ range P.flip.reflection := by
  rintro _ ⟨i, rfl⟩
  exact ⟨i, by rw [← coreflection_eq_flip_reflection, ← coreflection_eq_flip_reflection,
    leviPairing_coreflection]⟩

/-- The reflections of `S ⊗ N` in the roots of `M_J` are among those in the roots of `P`. -/
theorem range_reflection_baseChange_flip_leviPairing_subset :
    range ((b.leviPairing J).flip.baseChange S).reflection ⊆
      range (P.flip.baseChange S).reflection := by
  rintro _ ⟨i, rfl⟩
  refine ⟨i, LinearEquiv.toLinearMap_injective <| TensorProduct.AlgebraTensorModule.ext
    fun a x ↦ ?_⟩
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, baseChange_reflection_tmul,
    baseChange_reflection_tmul, ← coreflection_eq_flip_reflection,
    ← coreflection_eq_flip_reflection, leviPairing_coreflection]

end BaseChange

/-- **Passing through the Levi subgroup**: a rational cocharacter and its `M_J`-dominant
representative have the same dominant representative for `P`. -/
@[simp]
theorem dominantRepresentative_dominantRepresentative_leviBase [Finite ι] [Module.Free ℤ M]
    [Module.Finite ℤ M] [P.flip.IsReduced] (x : ℚ ⊗[ℤ] N) :
    (P.flip.baseChange ℚ).dominantRepresentative (b.flip.baseChange ℚ)
        (((b.leviPairing J).flip.baseChange ℚ).dominantRepresentative
          ((b.leviBase J).flip.baseChange ℚ) x) =
      (P.flip.baseChange ℚ).dominantRepresentative (b.flip.baseChange ℚ) x :=
  dominantRepresentative_dominantRepresentative_of_range_reflection_subset _ _
    (b.range_reflection_baseChange_flip_leviPairing_subset J ℚ) _ x

/-- **The rational Hodge invariants of a cocharacter `x`** for `M_J` and for `P`, if `Γ` preserves
the base: the dominant representative for `P` of the invariant for `M_J` is at most the invariant
for `P`. For a dominant `x` the two invariants are equal
(`RootPairing.Base.hodgeDiamond_leviBase_of_mem_dominantChamber`). -/
theorem rootConeLE_dominantRepresentative_hodgeDiamond_leviBase {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ] {μ : Γ →* P.Aut}
    (hμ : ∀ γ i, (μ γ).indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J)
    [IsSmooth (P.dualGaloisRepresentation μ)] [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M]
    [P.flip.IsReduced] (hb : ∀ γ, μ γ ∈ b.basedAut) (x : N) :
    (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ)
      ((P.flip.baseChange ℚ).dominantRepresentative (b.flip.baseChange ℚ)
        ((b.leviBase J).hodgeDiamond (leviAutHom hμ) x)) (b.hodgeDiamond μ x) := by
  -- The `M_J`-dominant representative `y` of `x` lies in the Weyl orbit of `x`.
  set y := (b.leviPairing J).flip.dominantRepresentative (b.leviBase J).flip x
  have hy : y ∈ orbit P.flip.weylGroup x :=
    orbit_weylGroup_subset_of_range_reflection_subset
      (b.range_reflection_flip_leviPairing_subset J) x (dominantRepresentative_mem_orbit _ _ x)
  obtain ⟨w, hw⟩ := hy
  have h := b.rootConeLE_dominantRepresentative_smoothAverage_hodgeDiamond hb y
  rw [← hodgeDiamond_dominantRepresentative, hodgeDiamond_of_mem_dominantChamber _ _
    (dominantRepresentative_mem_dominantChamber _ _ x)]
  simp only [dualGaloisRepresentation_leviAutHom]
  rwa [← hw, hodgeDiamond_weylGroup_smul, hw] at h

end RootPairing.Base
