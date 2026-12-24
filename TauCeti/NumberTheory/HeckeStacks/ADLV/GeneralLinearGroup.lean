/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
public import TauCeti.RingTheory.Isocrystal.DecentBasis.GeneralLinearGroup
public import TauCeti.RingTheory.Isocrystal.DecentBasis.LocalField
public import TauCeti.RingTheory.Isocrystal.DecentBasis.WittVector
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Isocrystal.DecentBasis.Companion
import TauCeti.RingTheory.Isocrystal.MazurInequality
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# Nonemptiness of affine Deligne–Lusztig sets for `GL_n` at hyperspecial level

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, let `σ` be a lift of a nontrivial power of the Frobenius which
fixes the uniformizer `π`, and put `K = GL_n(O)`. For `b ∈ GL_n(L)` and a decreasing integral
vector `w`, the affine Deligne–Lusztig set `X_w(b) = {g K | g⁻¹ b σ(g) ∈ K π ^ w K}` is the set of
lattices whose relative position to their image under `b σ` is `w`. This file proves that `X_w(b)`
is nonempty if and only if `ν_b ≼ w` in the dominance order, where `ν_b` is the decreasing vector of
Newton slopes of `b`: the leading partial sums of `ν_b` are at most those of `w`, and the totals
agree. For `GL_n` the equality of the totals is the condition that `b` and `π ^ w` have the same
image under the Kottwitz map, which is the valuation of the determinant. In other words the classes
`[b]` with `X_w(b) ≠ ∅` form the set `B(GL_n, w)` of `TauCeti.admissibleNewtonVectors`.

* If `g⁻¹ b σ(g) = x π ^ w y` with `x, y ∈ K`, then `ν_b ≼ w` by Mazur's inequality
  (`LinearMap.HasNewtonSlopes.dominates_of_toMatrix_eq`).
* If `ν_b ≼ w`, there is an integral companion matrix `k ∈ K` such that `k π ^ w` has the Newton
  slopes `ν_b` (`TauCeti.exists_companion_mul_diagonal_hasNewtonSlopes`). The Newton slopes
  determine the `σ`-conjugacy class, so `k π ^ w = g⁻¹ b σ(g)` for some `g`.

The union of the sets `X_{w'}(b)` over the decreasing integral `w' ≼ w` satisfies the same
criterion, and the class of `π ^ w` is the greatest one that meets `K π ^ w K`. The results hold for
the fraction field of the Witt vectors of an algebraically closed field, and for the completion
`Breve E` of the maximal unramified extension of a nonarchimedean local field `E` of any
characteristic.

## Main results

* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_of_hasNewtonSlopes`: `X_w(b)` is nonempty if
  and only if `ν ≼ w`, for the decreasing vector `ν` of Newton slopes of `x ↦ b σ(x)`.
* `TauCeti.ADLV.iUnion_affineDeligneLusztigPoints_nonempty_iff_of_hasNewtonSlopes`: the same for the
  union of the `X_{w'}(b)` over `w' ≼ w`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_mem_admissibleNewtonVectors`: `X_w(b)` is
  nonempty if and only if the class of `b` lies in `B(GL_n, w)`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_dominates_mk_diagonal`: `X_w(b)` is
  nonempty if and only if the Newton vector of `b` is dominated by that of `π ^ w`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_wittVector` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_breve`: the criterion over the fraction
  field of the Witt vectors, and over `Breve E`.

## References

* [He14] X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*,
  Ann. of Math. 179 (2014), 367–404, Theorem 7.1.
* [He21] X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*,
  Forum Math. Pi 9 (2021), e9, Theorem 4.4.
* R. Kottwitz and M. Rapoport, *On the existence of F-crystals*, Comment. Math. Helv. 78 (2003),
  153–184.
* M. Rapoport and M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), 153–181.
-/

public section

open Function IsLocalRing Matrix Module MonoidHom
open scoped Isocrystal MatrixGroups

namespace TauCeti.ADLV

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
  {n : ℕ} {b : GL (Fin n) L} {u : Lˣ} (hu : (u : L) = algebraMap O L π) {w : Fin n → ℤ}

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O L] in
include hu in
/-- The underlying matrix of `π ^ w`. -/
private theorem coe_diagonal_zpow (w : Fin n → ℤ) :
    ((GeneralLinearGroup.diagonal fun i ↦ u ^ w i : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      Matrix.diagonal fun i ↦ algebraMap O L π ^ w i := by
  ext i j
  simp only [GeneralLinearGroup.coe_diagonal_apply, Units.val_zpow_eq_zpow_val, hu]

include hσ hf hφ hπ hφπ hu

/-- **Nonemptiness of affine Deligne–Lusztig sets for `GL_n`.** Let `ν` be the decreasing vector
of Newton slopes of `x ↦ b σ(x)`, and let `w` be a decreasing integral vector. There is
`g ∈ GL_n(L)` with `g⁻¹ b σ(g) ∈ GL_n(O) π ^ w GL_n(O)` if and only if `ν ≼ w`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_of_hasNewtonSlopes {ν : Fin n → ℚ}
    (hν : Antitone ν)
    (hb : ((b : Matrix (Fin n) (Fin n) L).mulVecSemilinear σ).HasNewtonSlopes (algebraMap O L π) ν)
    (hw : Antitone w) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ)
      (GeneralLinearGroup.map (algebraMap O L)).range b
        (GeneralLinearGroup.diagonal fun i ↦ u ^ w i)).Nonempty ↔
      Dominates ν fun i ↦ (w i : ℚ) := by
  have hv := IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ
    (hφπ.symm ▸ hπ : Irreducible (φ π))
  have hvπ := IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ
  have hint := IsDiscreteValuationRing.integers_valuation_maximalIdeal (R := O) L
  have hν := hb.isNewtonVector hv
    (IsDiscreteValuationRing.isUniformizer_algebraMap_of_irreducible L hπ) hν
  -- the matrices in the class of `b` are those with Newton slopes `ν`
  have hmk (c : GL (Fin n) L) : TwistedConjClasses.mk (GeneralLinearGroup.map σ) c = .mk _ b ↔
      ((c : Matrix (Fin n) (Fin n) L).mulVecSemilinear σ).HasNewtonSlopes (algebraMap O L π) ν := by
    have h (c : GL (Fin n) L) := IsDiscreteValuationRing.newtonVectorEquiv_mk_eq_iff
      hσ hf hφ hπ hφπ (b := c) (ν := ⟨ν, hν⟩)
    rw [← h, ← (h b).2 hb, Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨_, hq⟩
    obtain ⟨g, hg, -⟩ := mem_affineDeligneLusztigPoints_iff.1 hq
    obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.1 hg
    obtain ⟨hx, hdx⟩ := hint.mem_range_map_algebraMap_iff.1 hx
    obtain ⟨hy, hdy⟩ := hint.mem_range_map_algebraMap_iff.1 hy
    refine ((hmk _).1 (TwistedConjClasses.mk_inv_mul_mul g b)).dominates_of_toMatrix_eq hv hvπ
      hw (Pi.basisFun L _) hx hy hdx hdy ?_
    rw [toMatrix_basisFun_mulVecSemilinear, ← twistedConjugate_apply, hxy, Units.val_mul,
      Units.val_mul, coe_diagonal_zpow hu]
  · intro h
    obtain ⟨a, ha, hda, hs⟩ := exists_companion_mul_diagonal_hasNewtonSlopes
      (by simpa using hπ.ne_zero) (hvπ.trans_lt (by simp)) (by rw [hσ, hφπ]) hν h
    let k : GL (Fin n) L := GeneralLinearGroup.mk'' (Matrix.companion a)
      (isUnit_iff_ne_zero.2 fun h0 ↦ by simp [h0] at hda)
    have hk : k ∈ (GeneralLinearGroup.map (algebraMap O L)).range := by
      refine hint.mem_range_map_algebraMap_iff.2 ⟨fun i j ↦ ?_, hda⟩
      rw [GeneralLinearGroup.val_mk'', Matrix.companion_apply]
      split_ifs <;> simp [ha]
    obtain ⟨g, hg⟩ := TwistedConjClasses.mk_eq_mk_iff.1
      ((hmk (k * GeneralLinearGroup.diagonal fun i ↦ u ^ w i)).2
        (by rwa [Units.val_mul, coe_diagonal_zpow hu])).symm
    refine ⟨g, mem_affineDeligneLusztigPoints_iff.2
      ⟨g, DoubleCoset.mem_doubleCoset.2 ⟨k, hk, 1, one_mem _, ?_⟩, rfl⟩⟩
    rw [twistedConjugate_apply, ← hg]
    group

/-- **Nonemptiness of the bounded sets.** Let `ν` be the decreasing vector of Newton slopes of
`x ↦ b σ(x)`, and let `w` be a decreasing integral vector. The union of the affine Deligne–Lusztig
sets of `b` over the decreasing integral vectors `w' ≼ w` is nonempty if and only if `ν ≼ w`, that
is, if and only if the set for `w` itself is nonempty. -/
theorem iUnion_affineDeligneLusztigPoints_nonempty_iff_of_hasNewtonSlopes {ν : Fin n → ℚ}
    (hν : Antitone ν)
    (hb : ((b : Matrix (Fin n) (Fin n) L).mulVecSemilinear σ).HasNewtonSlopes (algebraMap O L π) ν)
    (hw : Antitone w) :
    (⋃ w' ∈ {w' : Fin n → ℤ | Antitone w' ∧ Dominates w' w},
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ)
        (GeneralLinearGroup.map (algebraMap O L)).range b
          (GeneralLinearGroup.diagonal fun i ↦ u ^ w' i)).Nonempty ↔
      Dominates ν fun i ↦ (w i : ℚ) := by
  have h {w : Fin n → ℤ} (hw : Antitone w) :=
    affineDeligneLusztigPoints_nonempty_iff_of_hasNewtonSlopes hσ hf hφ hπ hφπ hu hν hb hw
  rw [Set.nonempty_biUnion]
  refine ⟨fun ⟨w', ⟨hw', hle⟩, hne⟩ ↦ ((h hw').1 hne).trans ?_, fun hle ↦
    ⟨w, ⟨hw, .refl w⟩, (h hw).2 hle⟩⟩
  exact dominates_def.2 (mod_cast dominates_def.1 hle)

/-- **The classes with a nonempty affine Deligne–Lusztig set.** For a decreasing integral vector
`w`, the set of `b` and `w` is nonempty if and only if the Newton vector of the `σ`-conjugacy class
of `b` lies in `B(GL_n, w)`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_mem_admissibleNewtonVectors (hw : Antitone w) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ)
      (GeneralLinearGroup.map (algebraMap O L)).range b
        (GeneralLinearGroup.diagonal fun i ↦ u ^ w i)).Nonempty ↔
      (IsDiscreteValuationRing.newtonVectorEquiv hσ hf hφ hπ hφπ n (.mk _ b) : Fin n → ℚ) ∈
        admissibleNewtonVectors w := by
  rw [affineDeligneLusztigPoints_nonempty_iff_of_hasNewtonSlopes hσ hf hφ hπ hφπ hu
    (IsNewtonVector.antitone (Subtype.property _))
    ((IsDiscreteValuationRing.newtonVectorEquiv_mk_eq_iff ..).1 rfl) hw,
    mem_admissibleNewtonVectors, and_iff_right (Subtype.property _)]

/-- **The greatest class.** For a decreasing integral vector `w`, the affine Deligne–Lusztig set of
`b` and `w` is nonempty if and only if the Newton vector of `b` is dominated by that of `π ^ w`. So
the class of `π ^ w` is the greatest one that meets `GL_n(O) π ^ w GL_n(O)`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_dominates_mk_diagonal (hw : Antitone w) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map σ)
      (GeneralLinearGroup.map (algebraMap O L)).range b
        (GeneralLinearGroup.diagonal fun i ↦ u ^ w i)).Nonempty ↔
      Dominates (IsDiscreteValuationRing.newtonVectorEquiv hσ hf hφ hπ hφπ n (.mk _ b) : Fin n → ℚ)
        (IsDiscreteValuationRing.newtonVectorEquiv hσ hf hφ hπ hφπ n
          (.mk _ (GeneralLinearGroup.diagonal fun i ↦ u ^ w i)) : Fin n → ℚ) := by
  have h := (IsDiscreteValuationRing.newtonVectorEquiv_mk_eq_iff hσ hf hφ hπ hφπ
    (b := GeneralLinearGroup.diagonal fun i ↦ u ^ w i)
    (ν := ⟨fun i ↦ (w i : ℚ), isNewtonVector_intCast hw⟩)).2 <| by
      rw [coe_diagonal_zpow hu]
      exact LinearMap.hasNewtonSlopes_mulVecSemilinear_diagonal_zpow σ _ w
  rw [h, affineDeligneLusztigPoints_nonempty_iff_mem_admissibleNewtonVectors hσ hf hφ hπ hφπ hu hw,
    mem_admissibleNewtonVectors, and_iff_right (Subtype.property _)]

end DiscreteValuationRing

/-- **Nonemptiness over the Witt vectors.** Let `k` be an algebraically closed field of
characteristic `p`, let `b` be an invertible matrix over `K(p, k)`, and let `w` be a decreasing
integral vector. There is `g` with `g⁻¹ b φ(g) ∈ GL_n(W(k)) p ^ w GL_n(W(k))` if and only if the
Newton vector of the class of `b` lies in `B(GL_n, w)`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_wittVector {p : ℕ} [Fact p.Prime] {k : Type*}
    [Field k] [IsAlgClosed k] [CharP k p] {n : ℕ} {b : GL (Fin n) K(p, k)} {u : K(p, k)ˣ}
    (hu : (u : K(p, k)) = p) {w : Fin n → ℤ} (hw : Antitone w) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map φ(p, k))
      (GeneralLinearGroup.map (algebraMap (_root_.WittVector p k) K(p, k))).range b
        (GeneralLinearGroup.diagonal fun i ↦ u ^ w i)).Nonempty ↔
      (WittVector.newtonVectorEquiv p k n (.mk _ b) : Fin n → ℚ) ∈ admissibleNewtonVectors w := by
  have hb := (WittVector.newtonVectorEquiv_mk_eq_iff_mulVecSemilinear (b := b)).1 rfl
  rw [affineDeligneLusztigPoints_nonempty_iff_of_hasNewtonSlopes (O := _root_.WittVector p k)
    (φ := _root_.WittVector.frobenius) (f := 1)
    (_root_.WittVector.FractionRing.frobenius_algebraMap p k) one_ne_zero
    (fun x ↦ by rw [_root_.WittVector.residue_frobenius, pow_one])
    (_root_.WittVector.irreducible p) (map_natCast _ p) (by rw [hu, map_natCast])
    (IsNewtonVector.antitone (Subtype.property _)) (by rwa [map_natCast]) hw,
    mem_admissibleNewtonVectors, and_iff_right (Subtype.property _)]

section LocalField

open MaxUnramifiedCompletion _root_.ValuativeRel

/-- **Nonemptiness over `Breve E`.** Let `π` be a uniformizer of the nonarchimedean local field `E`,
let `b` be an invertible matrix over the completion `Breve E` of the maximal unramified extension of
`E`, with arithmetic Frobenius `σ` and ring of integers `O`, and let `w` be a decreasing integral
vector. There is `g` with `g⁻¹ b σ(g) ∈ GL_n(O) π ^ w GL_n(O)` if and only if the Newton vector of
the class of `b` lies in `B(GL_n, w)`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_breve {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] {π : 𝒪[E]} (hπ : Irreducible π) {n : ℕ}
    {b : GL (Fin n) (Breve E)} {u : (Breve E)ˣ} (hu : (u : Breve E) = algebraMap E (Breve E) π)
    {w : Fin n → ℤ} (hw : Antitone w) :
    (affineDeligneLusztigPoints (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
      (GeneralLinearGroup.map (algebraMap 𝒪[Breve E] (Breve E))).range b
        (GeneralLinearGroup.diagonal fun i ↦ u ^ w i)).Nonempty ↔
      (newtonVectorEquiv hπ n (.mk _ b) : Fin n → ℚ) ∈ admissibleNewtonVectors w := by
  have := breveIsDiscreteValuationRing E
  have := breveIsAdicComplete E
  obtain ⟨p, f, hp, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  have : Fact p.Prime := ⟨hp⟩
  have hb := (newtonVectorEquiv_mk_eq_iff hπ (b := b)).1 rfl
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Algebra.algebraMap_ofSubsemiring_apply] at hb hu
  rw [affineDeligneLusztigPoints_nonempty_iff_of_hasNewtonSlopes (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ hπ.algebraMap_integer_breve (by simp)
    hu (IsNewtonVector.antitone (Subtype.property _)) hb hw,
    mem_admissibleNewtonVectors, and_iff_right (Subtype.property _)]

end LocalField

end TauCeti.ADLV
