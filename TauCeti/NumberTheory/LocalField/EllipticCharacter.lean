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
import TauCeti.Analysis.Complex.Cardinality
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.NumberTheory.LocalField.QuasiCharacter
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.CentralCharacter.Points
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Orthogonality
import TauCeti.RepresentationTheory.Smooth.TraceDistribution.CompactMatrixCoefficients
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.EllipticConjugacy

/-!
# Elliptic character values of the cuspidal representations of `GL n`

Let `K` be a nonarchimedean local field and `π` an irreducible smooth complex representation of
`GL n K` that is compact modulo the centre, with finite-dimensional spaces of vectors fixed by
compact open subgroups. By a theorem of Harish-Chandra these are the irreducible cuspidal
representations. This file shows that the character of `π` has a value at every `g` with irreducible
characteristic polynomial, and that this value is a finite sum of values of a matrix coefficient:
for every smooth linear form `l ≠ 0` there are an open subgroup `H` containing the centre and a
vector `v` such that, for `φ(y) = l(π(y) v)`,

`Θ_π(g) = ∑_{x ∈ GL n K ⧸ H} φ(x⁻¹ g x)`

for all such `g`.

This combines the general formula for the character of a representation that is compact modulo the
centre with two facts about `GL n K`. The conjugates `x⁻¹ h x` of elements `h` near `g` leave every
compact set modulo the centre as `x` does. And a power of `|det|` twists `π` into a representation
with unitary central character, so that Schur orthogonality applies.

## Main results

* `TauCeti.tendsto_mk_conj_cocompact_of_irreducible_charpoly`: conjugates of elliptic elements tend
  to infinity modulo the centre.
* `TauCeti.exists_forall_hasCharacterValueAt_finsum_matrixCoefficient`: the formula for the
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

variable {n K V : Type*} [Fintype n] [DecidableEq n] [Field K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K] [AddCommGroup V] [Module ℂ V]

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
    have : @WeaklyLocallyCompactSpace K (normalizedNormedFieldTopology K) := by
      rw [normalizedNormedField_topology_eq]
      infer_instance
    have : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    exact GeneralLinearGroup.tendsto_mk_conj_cocompact_of_irreducible_charpoly hg
  rwa [normalizedNormedField_topology_eq] at h

/-- Every smooth character `ω` of `Kˣ` becomes unitary on the scalar matrices after
multiplication by a smooth character of `GL n K`, namely by a power of `|det|`. -/
private theorem exists_isSmoothCharacter_norm_mul_eq_one [Nonempty n] {ω : Kˣ →* ℂˣ}
    (hω : IsSmoothCharacter ω) :
    ∃ χ : GL n K →* ℂˣ, IsSmoothCharacter χ ∧
      ∀ z, ‖(χ (GeneralLinearGroup.scalar n z) * ω z : ℂ)‖ = 1 := by
  let ω' : Kˣ →ₜ* ℂˣ := ⟨ω, (isSmoothCharacter_iff_isLocallyConstant.1 hω).continuous⟩
  let s : ℂ := (-(characterExponent K ω' / Fintype.card n) : ℝ)
  have hs : IsSmoothCharacter (normalizedAbsCpowCharacter K s).toMonoidHom :=
    isSmoothCharacter_iff.2 (Subgroup.isOpen_mono
      (unitFiltration_zero_le_ker_normalizedAbsCpowCharacter K s) (isOpen_unitFiltration 0))
  refine ⟨_, hs.comp (GeneralLinearGroup.continuous_det (n := n)), fun z ↦ ?_⟩
  have hz := norm_coe_apply_eq_rpow_characterExponent ω' z
  have hz0 : (0 : ℝ) < (normalizedAbsoluteValue K (z : K) : ℚ≥0) :=
    coe_normalizedAbsoluteValue_pos z
  have hχ := norm_coe_normalizedAbsCpowCharacter_apply s (z ^ Fintype.card n)
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [norm_mul, MonoidHom.comp_apply, GeneralLinearGroup.det_scalar]
  refine (congrArg₂ (· * ·) hχ hz).trans ?_
  rw [Units.val_pow_eq_pow_val, map_pow, NNRat.cast_pow, ← Real.rpow_natCast_mul hz0.le,
    ← Real.rpow_add hz0]
  simp [s, mul_div_cancel₀, hn]

/-- **The character of a cuspidal representation of `GL n K` at elliptic elements.** Let `π` be an
irreducible smooth complex representation that is compact modulo the centre, with finite-dimensional
invariants, and let `l ≠ 0` be a smooth linear form. There are an open subgroup `H` containing the
centre and a vector `v` such that the matrix coefficient `φ(y) = l(π(y) v)` is invariant under
conjugation by `H`, and the character of `π` has the value `∑_x φ(x⁻¹ g x)`, where `x` runs over
`GL n K ⧸ H`, at every `g` with irreducible characteristic polynomial. -/
theorem exists_forall_hasCharacterValueAt_finsum_matrixCoefficient
    (π : Representation ℂ (GL n K) V) [π.HasCompactMatrixCoefficientsModCenter] [π.IsIrreducible]
    [π.HasFiniteProjectiveInvariants] (hG : HasCofinalUnitProOrder ℂ (GL n K)) {l : Dual ℂ V}
    (hl : l ∈ π.dual.smoothVectors) (hl0 : l ≠ 0) :
    ∃ (H : OpenSubgroup (GL n K)) (v : V), Subgroup.center (GL n K) ≤ H ∧
      (∀ h ∈ H, ∀ y, π.matrixCoefficient l v (h * y * h⁻¹) = π.matrixCoefficient l v y) ∧
      ∀ g : GL n K, Irreducible g.val.charpoly → π.HasCharacterValueAt hG g
        (∑ᶠ x : GL n K ⧸ (H : Subgroup (GL n K)),
          π.matrixCoefficient l v (x.out⁻¹ * g * x.out)) := by
  cases isEmpty_or_nonempty n
  · exact ⟨⊤, 0, le_top, by simp, fun g hg ↦ (hg.not_isUnit (by simp [charpoly])).elim⟩
  obtain ⟨ω, ⟨hω, hπω⟩, -⟩ := IsIrreducible.existsUnique_character_scalar (ρ := π)
  obtain ⟨χ, hχ, hχω⟩ := exists_isSmoothCharacter_norm_mul_eq_one (n := n) hω
  obtain ⟨U, hUl⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 hl
  obtain ⟨K₀, hK₀, -, hK₀U⟩ := hG.exists_le U
  have : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀
  have : IsAdmissible π := ⟨fun W hW ↦ have : CompactSpace W := isCompact_iff_compactSpace.1 hW
    HasFiniteProjectiveInvariants.finite_invariants W hW (hasUnitProOrder_of_algebra ℂ)⟩
  let H : OpenSubgroup (GL n K) := ⟨(K₀ : Subgroup (GL n K)) ⊔ Subgroup.center (GL n K),
    Subgroup.isOpen_mono le_sup_left K₀.isOpen⟩
  have hH : Subgroup.center (GL n K) ≤ H := le_sup_right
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
  obtain ⟨v, hv, hsum⟩ := HasCompactMatrixCoefficientsModCenter.exists_forall_finsum_smul_eq
    (ρ := π) K₀ H hH hχ hl hl0 fun h hh ↦ by
      obtain ⟨a, ha, hla⟩ := hlH h hh
      refine ⟨χ h * a, ?_, fun w ↦ by rw [hla, mul_assoc]⟩
      rw [Complex.star_def, Complex.conj_mul', ha]
      simp
  refine ⟨H, v, hH, fun h hh y ↦ ?_, fun g hg ↦
    HasCompactMatrixCoefficientsModCenter.hasCharacterValueAt_finsum_matrixCoefficient hG H hH hl
      hsum (tendsto_mk_conj_cocompact_of_irreducible_charpoly hg)⟩
  obtain ⟨a, -, hla⟩ := hlH h hh
  exact π.matrixCoefficient_conj_of_eq_smul (LinearMap.ext hla) (hv h hh a hla) y

end TauCeti
