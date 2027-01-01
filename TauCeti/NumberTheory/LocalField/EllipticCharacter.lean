/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CharacterValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Analysis.Complex.Cardinality
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.NumberTheory.LocalField.QuasiCharacter
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.CentralCharacter.Points
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Orthogonality
import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CompactMatrixCoefficients
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.EllipticConjugacy

/-!
# Elliptic character values of the cuspidal representations of `GL n`

Let `K` be a nonarchimedean local field and `π` a smooth representation of `GL n K` that is compact
modulo the centre. By a theorem of Harish-Chandra the irreducible complex ones are the irreducible
cuspidal representations. This file expresses the character of `π` at the elements `g` with
irreducible characteristic polynomial by a finite sum of values of a matrix coefficient.

Let `π` be complex, irreducible and admissible. For every smooth linear form `l ≠ 0` there are an
open subgroup `H`, which contains the centre and is compact modulo the centre, and a vector `v` with
the normalized Schur orthogonality relation

`∑_{x ∈ GL n K ⧸ H} l(π(x⁻¹) w) π(x) v = w` for all `w`.

Now let `π` have coefficients in a commutative ring `A` such that the compact open subgroups of
`GL n K` of pro-order invertible in `A` form a neighbourhood basis of `1`
(`TauCeti.HasCofinalUnitProOrder`), for instance `ℂ`. Suppose that `π` has finite projective
invariants (`Representation.HasFiniteProjectiveInvariants`), so that its character is defined. For
every open subgroup `H` that contains the centre and every pair `l`, `v` with this relation, the
character of `π` has the value

`Θ_π(g) = ∑_{x ∈ GL n K ⧸ H} φ(x⁻¹ g x)`

at all `g` with irreducible characteristic polynomial, where `φ(y) = l(π(y) v)`.

This combines the general theorems for representations that are compact modulo the centre with two
facts about `GL n K`. A power of `|det|` twists a complex irreducible `π` into a representation with
unitary central character, so that Schur orthogonality applies. And the conjugates `x⁻¹ h x` of
elements `h` near `g` leave every compact set modulo the centre as `x` does.

## Main results

* `TauCeti.tendsto_mk_conj_cocompact_of_irreducible_charpoly`: conjugates of elliptic elements tend
  to infinity modulo the centre.

In the namespace `Representation.HasCompactMatrixCoefficientsModCenter`:

* `exists_openSubgroup_forall_finsum_smul_eq`: the existence of `H` and `v`.
* `hasCharacterValueAt_finsum_matrixCoefficient_of_irreducible_charpoly`: the formula for the
  character of `π`.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §7.
* Harish-Chandra, *Harmonic analysis on reductive p-adic groups*, notes by G. van Dijk, Lecture
  Notes in Mathematics 162, Springer (1970).
-/

public section

open Filter Matrix Module Representation Topology

namespace TauCeti

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Conjugates of elliptic elements leave every compact set modulo the centre**, over a
nonarchimedean local field: if `g ∈ GL n K` has irreducible characteristic polynomial, `h` tends to
`g` and `x` tends to infinity modulo the centre, then `x⁻¹ h x` tends to infinity modulo the
centre. -/
theorem tendsto_mk_conj_cocompact_of_irreducible_charpoly {g : GL n K}
    (hg : Irreducible g.val.charpoly) :
    Tendsto (fun p : GL n K × GL n K ↦
        ((p.2⁻¹ * p.1 * p.2 : GL n K) : GL n K ⧸ Subgroup.center (GL n K)))
      (𝓝 g ×ˢ comap (↑) (cocompact (GL n K ⧸ Subgroup.center (GL n K))))
      (cocompact (GL n K ⧸ Subgroup.center (GL n K))) := by
  -- The topology of the normalized absolute value is the given one only propositionally.
  have h : letI := normalizedNormedFieldTopology K
      Tendsto (fun p : GL n K × GL n K ↦
          ((p.2⁻¹ * p.1 * p.2 : GL n K) : GL n K ⧸ Subgroup.center (GL n K)))
        (𝓝 g ×ˢ comap (↑) (cocompact (GL n K ⧸ Subgroup.center (GL n K))))
        (cocompact (GL n K ⧸ Subgroup.center (GL n K))) := by
    let _ := normalizedNontriviallyNormedField K
    have := normalizedNontriviallyNormedField_properSpace K
    exact GeneralLinearGroup.tendsto_mk_conj_cocompact_of_irreducible_charpoly hg
  rwa [normalizedNormedField_topology_eq] at h

end TauCeti

namespace Representation.HasCompactMatrixCoefficientsModCenter

open TauCeti

variable {n K V : Type*} [Fintype n] [DecidableEq n] [Field K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K] [AddCommGroup V]

/-- **Schur orthogonality for the cuspidal representations of `GL n K`.** Let `π` be an irreducible
admissible complex representation that is compact modulo the centre, and let `l ≠ 0` be a smooth
linear form. There are an open subgroup `H`, which contains the centre and is compact modulo the
centre, and a vector `v` such that `∑_x l(π(x⁻¹) w) π(x) v = w` for all `w`, where `x` runs over
`GL n K ⧸ H`. Moreover, every `h ∈ H` has a scalar `a` with `l ∘ π(h) = a l` and `π(h) v = a v`. So
the matrix coefficient `y ↦ l(π(y) v)` is invariant under conjugation by `H`
(`Representation.matrixCoefficient_conj_of_eq_smul`). -/
theorem exists_openSubgroup_forall_finsum_smul_eq [Module ℂ V]
    {π : Representation ℂ (GL n K) V} [π.HasCompactMatrixCoefficientsModCenter] [π.IsAdmissible]
    [π.IsIrreducible] {l : Dual ℂ V} (hl : l ∈ π.dual.smoothVectors) (hl0 : l ≠ 0) :
    ∃ (H : OpenSubgroup (GL n K)) (v : V), Subgroup.center (GL n K) ≤ H ∧
      IsCompact ((↑) '' (H : Set (GL n K)) : Set (GL n K ⧸ Subgroup.center (GL n K))) ∧
      (∀ h ∈ H, ∃ a : ℂ, (∀ w, l (π h w) = a * l w) ∧ π h v = a • v) ∧
      ∀ w, ∑ᶠ x : GL n K ⧸ (H : Subgroup (GL n K)), l (π x.out⁻¹ w) • π x.out v = w := by
  obtain ⟨ω, ⟨hω, hπω⟩, -⟩ := IsIrreducible.existsUnique_character_scalar (ρ := π)
  -- Some power `χ` of `|det|` makes the central character `ω` unitary.
  obtain ⟨χ, hχ, hχω⟩ : ∃ χ : GL n K →* ℂˣ, IsSmoothCharacter χ ∧
      ∀ z, ‖(χ (GeneralLinearGroup.scalar n z) * ω z : ℂ)‖ = 1 := by
    cases isEmpty_or_nonempty n
    · obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hl0
      refine ⟨1, isSmoothCharacter_one, fun z ↦ ?_⟩
      have h := congrArg l (hπω z w)
      rw [Subsingleton.elim (GeneralLinearGroup.scalar n z) 1, map_one, one_apply_eq_self,
        Units.smul_def, map_smul, smul_eq_mul, eq_comm, mul_eq_right₀ hw] at h
      simp [h]
    · let ω' : Kˣ →ₜ* ℂˣ := ⟨ω, (isSmoothCharacter_iff_isLocallyConstant.1 hω).continuous⟩
      refine ⟨_, (normalizedAbsCpowCharacter K (-(characterExponent K ω' / Fintype.card n)))
        |>.isSmoothCharacter.comp GeneralLinearGroup.continuous_det, fun z ↦ ?_⟩
      rw [MonoidHom.comp_apply, GeneralLinearGroup.det_scalar]
      exact norm_coe_normalizedAbsCpowCharacter_pow_mul_eq_one ω' Fintype.card_ne_zero z
  obtain ⟨U, hUl⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 hl
  obtain ⟨K₀, hK₀, -, hK₀U⟩ := (GeneralLinear.hasCofinalUnitProOrder (A := ℂ) K n
    (Nat.cast_ne_zero.2 Nat.card_pos.ne').isUnit).exists_le U
  have : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀
  let H : OpenSubgroup (GL n K) := ⟨(K₀ : Subgroup (GL n K)) ⊔ Subgroup.center (GL n K),
    Subgroup.isOpen_mono le_sup_left K₀.isOpen⟩
  -- An element `k z` of `H` multiplies `l` by the value of the central character at `z`.
  have hlH (h : GL n K) (hh : h ∈ H) : ∃ a : ℂ, ‖χ h * a‖ = 1 ∧ ∀ w, l (π h w) = a * l w := by
    obtain ⟨k, hk, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hh
    rw [GeneralLinearGroup.center_eq_range_scalar] at hc
    obtain ⟨z, rfl⟩ := hc
    have hk1 : ‖(χ k : ℂ)‖ = 1 := ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace
      ⟨χ.comp (K₀ : Subgroup (GL n K)).subtype,
        (isSmoothCharacter_iff_isLocallyConstant.1 hχ).continuous.comp continuous_subtypeVal⟩
      ⟨k, hk⟩
    refine ⟨ω z, by rw [map_mul, Units.val_mul, mul_assoc, norm_mul, hk1, hχω, one_mul],
      fun w ↦ ?_⟩
    rw [map_mul, mul_apply_eq_comp, mem_stabilizer_dual_iff.1 (hUl (hK₀U hk)), hπω]
    simp [Units.smul_def]
  open scoped ComplexOrder in
  obtain ⟨v, hv, hsum⟩ := exists_forall_finsum_smul_eq (ρ := π) K₀ H le_sup_right hχ hl hl0
    fun h hh ↦ by
      obtain ⟨a, ha, hla⟩ := hlH h hh
      refine ⟨χ h * a, ?_, fun w ↦ by rw [hla, mul_assoc]⟩
      rw [Complex.star_def, Complex.conj_mul', ha]
      simp
  refine ⟨H, v, le_sup_right, QuotientGroup.isCompact_image_mk_sup _ hK₀, fun h hh ↦ ?_, hsum⟩
  obtain ⟨a, -, hla⟩ := hlH h hh
  exact ⟨a, hla, hv h hh a hla⟩

/-- **The character of a cuspidal representation of `GL n K` at elliptic elements.** Let `π` be a
smooth representation over a commutative ring `A` that is compact modulo the centre, with finite
projective invariants. Suppose that the compact open subgroups of `GL n K` of pro-order invertible
in `A` form a neighbourhood basis of `1`; this is so if the order of the residue field is a unit in
`A` (`TauCeti.GeneralLinear.hasCofinalUnitProOrder`). Let `H` be an open subgroup that contains the
centre, and let the smooth linear form `l` and the vector `v` satisfy the normalized orthogonality
relation `∑_x l(π(x⁻¹) w) π(x) v = w`, where `x` runs over `GL n K ⧸ H`. If `π` is complex,
irreducible and admissible, then every `l ≠ 0` belongs to such a triple, by
`exists_openSubgroup_forall_finsum_smul_eq`. Then the character of `π` has the value
`∑_x l(π(x⁻¹ g x) v)` at every `g` with irreducible characteristic polynomial. -/
theorem hasCharacterValueAt_finsum_matrixCoefficient_of_irreducible_charpoly
    {A : Type*} [CommRing A] [Module A V] {π : Representation A (GL n K) V}
    [π.HasCompactMatrixCoefficientsModCenter] [π.HasFiniteProjectiveInvariants]
    (hG : HasCofinalUnitProOrder A (GL n K)) (H : OpenSubgroup (GL n K))
    (hH : Subgroup.center (GL n K) ≤ H) {l : Dual A V}
    (hl : l ∈ π.dual.smoothVectors) {v : V}
    (hv : ∀ w, ∑ᶠ x : GL n K ⧸ (H : Subgroup (GL n K)), l (π x.out⁻¹ w) • π x.out v = w)
    {g : GL n K} (hg : Irreducible g.val.charpoly) :
    π.HasCharacterValueAt hG g (∑ᶠ x : GL n K ⧸ (H : Subgroup (GL n K)),
      π.matrixCoefficient l v (x.out⁻¹ * g * x.out)) :=
  hasCharacterValueAt_finsum_matrixCoefficient hG H hH hl hv
    (tendsto_mk_conj_cocompact_of_irreducible_charpoly hg)

end Representation.HasCompactMatrixCoefficientsModCenter
