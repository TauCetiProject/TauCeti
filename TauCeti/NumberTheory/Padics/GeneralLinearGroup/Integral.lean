/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `ℤ_[p]`, `ℚ_[p]` and the inclusion `PadicInt.Coe.ringHom` occur in the statements below.
public import Mathlib.NumberTheory.Padics.PadicIntegers
-- The reduction `PadicInt.toZModPow` occurs in the statement of
-- `PadicInt.exists_eq_one_add_pow_smul_of_mem_ker`.
public import Mathlib.NumberTheory.Padics.RingHoms
-- `Matrix.GeneralLinearGroup.map` and the `GL` notation occur in the statements below.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- The topology of `GL n ℚ_[p]` as the unit group of the matrix ring occurs in the statements of
-- `TauCeti.GLPadicInt.isOpen` and `TauCeti.GLPadicInt.isCompact`.
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
-- `TauCeti.CompactOpenSubgroup` packages `GLₙ(ℤ_p)` as a compact open subgroup below.
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
-- Non-public: the compactness of `ℤ_[p]` is used only in the compactness proof, and the
-- ultrametric determinant bound only in `TauCeti.GLPadicInt.mem_iff_inv`.
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.Analysis.Matrix.Ultra.Basic
-- Non-public: injectivity of `Matrix.GeneralLinearGroup.map` along an injective ring hom, used only
-- to build `TauCeti.GLPadicInt.mulEquiv`.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
-- Non-public: `PadicInt.toZModPow_eq_iff_dvd_sub`, used only in the proof of
-- `PadicInt.exists_eq_one_add_pow_smul_of_mem_ker`.
import TauCeti.NumberTheory.Padics.RingHoms
-- Non-public: the surjectivity of `SLₙ(ℤ) → SLₙ(ℤ/p^N)`, used only in the proof of
-- `PadicInt.exists_mapGL_inv_mul_mem_ker_toZModPow`.
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The integral subgroup `GLₙ(ℤ_p)` of `GLₙ(ℚ_p)`

The group `GLₙ(ℤ_p)` of invertible matrices over the `p`-adic integers is a subgroup of
`GLₙ(ℚ_p)` through the entrywise inclusion `ℤ_p ⊆ ℚ_p`. For `n = 2` it is the maximal compact
subgroup `K = GL₂(ℤ_p)` of `GL₂(ℚ_p)`, whose product `KZ` with the centre is the stabiliser of
the standard vertex of the Bruhat–Tits tree, and from which the representations
`c-Ind_{KZ}^G σ` of `GL₂(ℚ_p)` are compactly induced.

The subgroup is defined as the image of `Matrix.GeneralLinearGroup.map PadicInt.Coe.ringHom`; the
main result describes it intrinsically. An invertible matrix over `ℚ_p` comes from `GLₙ(ℤ_p)`
exactly when all of its entries have norm at most `1` and its determinant has norm `1`. Integrality
of the entries alone is not enough: `!![p, 0; 0, 1]` has integral entries, but its inverse does not.

## Main definitions

* `TauCeti.GLPadicInt n p`: the subgroup `GLₙ(ℤ_p)` of `GL n ℚ_[p]`.
* `TauCeti.GLPadicInt.mulEquiv`: the isomorphism `GL n ℤ_[p] ≃* GLPadicInt n p`.
* `HeckeRing.GLn.padicOpenSubgroup p`: the subgroup `GLₙ(ℤ_p)` of `GL n ℚ_[p]`, packaged
  as an open subgroup, and `HeckeRing.GLn.padicCompactOpenSubgroup p`: the same subgroup
  packaged as a compact open subgroup.

## Main results

* `TauCeti.GLPadicInt.mem_iff`: `g ∈ GLₙ(ℤ_p)` if and only if every entry of `g` has norm at most
  `1` and `‖det g‖ = 1`.
* `TauCeti.GLPadicInt.mem_iff_inv`: `g ∈ GLₙ(ℤ_p)` if and only if `g` and `g⁻¹` have integral
  entries.
* `TauCeti.GLPadicInt.isOpen`, `TauCeti.GLPadicInt.isCompact`: `GLₙ(ℤ_p)` is open and compact.
* `HeckeRing.GLn.isCompact_padicOpenSubgroup`: the set underlying `padicOpenSubgroup p`
  is compact, projected from the packaged compact open subgroup.
* `PadicInt.exists_eq_one_add_pow_smul_of_mem_ker`: an invertible matrix over `ℤ_p` that reduces
  to `1` modulo `p ^ m` is `1 + p ^ m C` for a matrix `C` over `ℤ_p`.
* `PadicInt.exists_mapGL_inv_mul_mem_ker_toZModPow`: strong approximation for `SLₙ`, every
  element of `GLₙ(ℤ_p)` of determinant one is congruent modulo `p ^ N` to an element of `SLₙ(ℤ)`.

## References

* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010), §III.1.1.
-/

universe u

public section

namespace TauCeti

open Matrix

variable (n : Type*) [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]

/-- The subgroup `GLₙ(ℤ_p)` of `GLₙ(ℚ_p)`: the image of the invertible matrices over `ℤ_p` under
the entrywise inclusion `ℤ_p ⊆ ℚ_p`. -/
noncomputable def GLPadicInt : Subgroup (GL n ℚ_[p]) :=
  (GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := p))).range

namespace GLPadicInt

variable {n p}

/-- Membership in `GLₙ(ℤ_p)` is coming from an invertible matrix over `ℤ_p`. -/
theorem mem_iff_exists_map {g : GL n ℚ_[p]} :
    g ∈ GLPadicInt n p ↔ ∃ γ : GL n ℤ_[p], GeneralLinearGroup.map PadicInt.Coe.ringHom γ = g :=
  Iff.rfl

/-- An invertible matrix over `ℤ_p` lies in `GLₙ(ℤ_p)`. -/
theorem map_mem (γ : GL n ℤ_[p]) :
    GeneralLinearGroup.map PadicInt.Coe.ringHom γ ∈ GLPadicInt n p :=
  ⟨γ, rfl⟩

/-- **The integral subgroup, intrinsically.** An invertible matrix over `ℚ_p` lies in `GLₙ(ℤ_p)`
exactly when all of its entries have norm at most `1` and its determinant has norm `1`. -/
theorem mem_iff {g : GL n ℚ_[p]} :
    g ∈ GLPadicInt n p ↔
      (∀ i j, ‖(g : Matrix n n ℚ_[p]) i j‖ ≤ 1) ∧ ‖(g : Matrix n n ℚ_[p]).det‖ = 1 := by
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨fun i j ↦ ?_, ?_⟩
    · rw [GeneralLinearGroup.map_apply, PadicInt.Coe.ringHom_apply, PadicInt.norm_coe]
      exact PadicInt.norm_le_one _
    · rw [← GeneralLinearGroup.val_det_apply, GeneralLinearGroup.map_det]
      simpa [PadicInt.norm_coe] using PadicInt.isUnit_iff.mp (GeneralLinearGroup.det γ).isUnit
  · rintro ⟨h, hdet⟩
    -- The entries of `g` lift to `ℤ_p`, and the lifted matrix has a unit determinant.
    let A : Matrix n n ℤ_[p] := Matrix.of fun i j ↦ Padic.lift ((g : Matrix n n ℚ_[p]) i j) (h i j)
    have hA : PadicInt.Coe.ringHom.mapMatrix A = g := by
      ext i j
      simp [A]
    have hu : IsUnit A.det := by
      rw [PadicInt.isUnit_iff, ← PadicInt.norm_coe, ← PadicInt.Coe.ringHom_apply,
        RingHom.map_det, hA, hdet]
    refine ⟨GeneralLinearGroup.mk'' A hu, ?_⟩
    ext i j
    simp [A]

/-- **`GLₙ(ℤ_p)` is the stabiliser of the standard lattice**: an element of `GLₙ(ℚ_p)` lies in
`GLₙ(ℤ_p)` exactly when it and its inverse have integral entries. -/
theorem mem_iff_inv {g : GL n ℚ_[p]} :
    g ∈ GLPadicInt n p ↔ (∀ i j, ‖(g : Matrix n n ℚ_[p]) i j‖ ≤ 1) ∧
      ∀ i j, ‖((g⁻¹ : GL n ℚ_[p]) : Matrix n n ℚ_[p]) i j‖ ≤ 1 := by
  refine ⟨fun hg ↦ ⟨(mem_iff.mp hg).1, (mem_iff.mp (Subgroup.inv_mem _ hg)).1⟩, ?_⟩
  rintro ⟨hg, hg'⟩
  refine mem_iff.mpr ⟨hg, ?_⟩
  -- `det g * det g⁻¹ = 1` with both factors integral forces `‖det g‖ = 1`.
  have h1 : ‖(g : Matrix n n ℚ_[p]).det‖ * ‖((g⁻¹ : GL n ℚ_[p]) : Matrix n n ℚ_[p]).det‖ = 1 := by
    simp [(Matrix.isUnits_det_units g).ne_zero]
  -- By the ultrametric inequality an integral matrix has integral determinant.
  have h2 : ‖(g : Matrix n n ℚ_[p]).det‖ ≤ 1 := by
    simpa using Matrix.norm_det_le_prod_of_norm_le (c := fun _ ↦ 1) hg
  have h3 : ‖((g⁻¹ : GL n ℚ_[p]) : Matrix n n ℚ_[p]).det‖ ≤ 1 := by
    simpa using Matrix.norm_det_le_prod_of_norm_le (c := fun _ ↦ 1) hg'
  nlinarith [norm_nonneg ((g : Matrix n n ℚ_[p]).det),
    norm_nonneg (((g⁻¹ : GL n ℚ_[p]) : Matrix n n ℚ_[p]).det)]

variable (n p) in
/-- `GLₙ(ℤ_p)` is open in `GLₙ(ℚ_p)`. -/
theorem isOpen : IsOpen (GLPadicInt n p : Set (GL n ℚ_[p])) := by
  have hball : IsOpen (Metric.closedBall (0 : ℚ_[p]) 1) :=
    IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hset : (GLPadicInt n p : Set (GL n ℚ_[p])) =
      (⋂ (i : n) (j : n), (fun g : GL n ℚ_[p] ↦
        (g : Matrix n n ℚ_[p]) i j) ⁻¹' Metric.closedBall 0 1) ∩
      ⋂ (i : n) (j : n), (fun g : GL n ℚ_[p] ↦
        ((g⁻¹ : GL n ℚ_[p]) : Matrix n n ℚ_[p]) i j) ⁻¹' Metric.closedBall 0 1 := by
    ext g
    simp [mem_iff_inv]
  rw [hset]
  refine IsOpen.inter
    (isOpen_iInter_of_finite (ι := n) fun i ↦ isOpen_iInter_of_finite (ι := n) fun j ↦
      hball.preimage ?_)
    (isOpen_iInter_of_finite (ι := n) fun i ↦ isOpen_iInter_of_finite (ι := n) fun j ↦
      hball.preimage ?_)
  · exact Units.continuous_val.matrix_elem i j
  · exact (Units.continuous_val.comp continuous_inv).matrix_elem i j

variable (n p) in
/-- `GLₙ(ℤ_p)` is compact: it is the continuous image of the compact group `GLₙ(ℤ_p)`. -/
theorem isCompact : IsCompact (GLPadicInt n p : Set (GL n ℚ_[p])) := by
  have hcont : Continuous
      (GeneralLinearGroup.map (n := n) (PadicInt.Coe.ringHom (p := p))) :=
    Continuous.units_map _ (continuous_id.matrix_map continuous_subtypeVal)
  -- `Matrix` is a type synonym for a function type, so instance search does not find its
  -- compactness, which the compactness instance of the unit group `GL n ℤ_[p]` needs.
  have : CompactSpace (Matrix n n ℤ_[p]) := inferInstanceAs (CompactSpace (n → n → ℤ_[p]))
  exact isCompact_range hcont

variable (n p) in
/-- `GLₙ(ℤ_p)` is isomorphic to its image in `GLₙ(ℚ_p)`: the entrywise inclusion `ℤ_p ⊆ ℚ_p` is
injective. -/
noncomputable def mulEquiv : GL n ℤ_[p] ≃* GLPadicInt n p :=
  MonoidHom.ofInjective (GeneralLinearGroup.map_injective (f := PadicInt.Coe.ringHom (p := p))
    Subtype.val_injective)

@[simp]
theorem coe_mulEquiv_apply (γ : GL n ℤ_[p]) :
    ((mulEquiv n p γ : GLPadicInt n p) : GL n ℚ_[p]) =
      GeneralLinearGroup.map PadicInt.Coe.ringHom γ :=
  (rfl)

end GLPadicInt

end TauCeti

namespace HeckeRing.GLn

open Matrix

/-- The subgroup `GL n ℤ_[p]` of `GL n ℚ_[p]`, packaged as an open subgroup. -/
noncomputable def padicOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] : OpenSubgroup (GL n ℚ_[p]) where
  toSubgroup := TauCeti.GLPadicInt n p
  isOpen' := TauCeti.GLPadicInt.isOpen n p

/-- The subgroup underlying `padicOpenSubgroup p` is `TauCeti.GLPadicInt n p`. -/
theorem toSubgroup_padicOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] :
    (padicOpenSubgroup (n := n) p).toSubgroup = TauCeti.GLPadicInt n p := (rfl)

/-- The subgroup `GL n ℤ_[p]` of `GL n ℚ_[p]`, packaged as a compact open subgroup:
`padicOpenSubgroup p` together with its compactness. Its underlying open subgroup is
`padicOpenSubgroup p`, its compactness is `TauCeti.CompactOpenSubgroup.isCompact`, and the
subtype of its underlying subgroup is a compact space by
`TauCeti.CompactOpenSubgroup.compactSpace_toSubgroup`. The definitional equality between
the packaged subgroup and `padicOpenSubgroup p` is recorded by
`toOpenSubgroup_padicCompactOpenSubgroup`, and `isCompact_padicOpenSubgroup` transports
its compactness to the open subgroup. -/
noncomputable def padicCompactOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] : TauCeti.CompactOpenSubgroup (GL n ℚ_[p]) where
  toOpenSubgroup := padicOpenSubgroup (n := n) p
  isCompact' := by exact TauCeti.GLPadicInt.isCompact n p

/-- The open subgroup underlying `padicCompactOpenSubgroup p` is `padicOpenSubgroup p`. -/
@[simp]
theorem toOpenSubgroup_padicCompactOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] :
    (padicCompactOpenSubgroup (n := n) p).toOpenSubgroup = padicOpenSubgroup p := (rfl)

/-- The subgroup `GL n ℤ_[p]` of `GL n ℚ_[p]`, as the set underlying `padicOpenSubgroup p`,
is compact: this is the compactness of the packaged compact open subgroup
`padicCompactOpenSubgroup p`, projected from the package. -/
theorem isCompact_padicOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] :
    IsCompact (padicOpenSubgroup (n := n) p : Set (GL n ℚ_[p])) :=
  (padicCompactOpenSubgroup (n := n) p).isCompact

/-- The subtype of `padicOpenSubgroup p` is a compact space, from
`isCompact_padicOpenSubgroup` via `isCompact_iff_compactSpace`: the packaged subgroup's
compact-space instance is stated for the subtype of the underlying *subgroup*, and
typeclass resolution does not fire it for the open subgroup's subtype, although the two
subtypes are definitionally equal. -/
instance instCompactSpacePadicOpenSubgroup {n : Type u} [Fintype n]
    [DecidableEq n] (p : ℕ) [Fact p.Prime] :
    CompactSpace ↥(padicOpenSubgroup (n := n) p) :=
  isCompact_iff_compactSpace.mp (isCompact_padicOpenSubgroup (p := p))

end HeckeRing.GLn

namespace PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- An invertible matrix over `ℤ_[p]` that reduces to `1` modulo `p ^ m`, that is, an element of
the principal congruence subgroup of level `p ^ m`, is `1 + p ^ m C` for a matrix `C` over
`ℤ_[p]`. -/
theorem exists_eq_one_add_pow_smul_of_mem_ker {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {γ : GL n ℤ_[p]} (hγ : γ ∈ (Matrix.GeneralLinearGroup.map (toZModPow (p := p) m)).ker) :
    ∃ C : Matrix n n ℤ_[p], (γ : Matrix n n ℤ_[p]) = 1 + (p : ℤ_[p]) ^ m • C := by
  have hentry (i j : n) :
      (p : ℤ_[p]) ^ m ∣ (γ : Matrix n n ℤ_[p]) i j - (1 : Matrix n n ℤ_[p]) i j := by
    have h := congrArg (fun x : GL n (ZMod (p ^ m)) ↦ (x : Matrix n n (ZMod (p ^ m))) i j)
      (MonoidHom.mem_ker.mp hγ)
    simp only [Matrix.GeneralLinearGroup.map_apply, Units.val_one] at h
    refine (toZModPow_eq_iff_dvd_sub m).mp ?_
    rw [h, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  choose C hC using hentry
  refine ⟨Matrix.of C, ?_⟩
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hC, add_sub_cancel]

/-- **Strong approximation for `SLₙ`**: every element of `GLₙ(ℤ_p)` of determinant one is
congruent modulo `p ^ N` to an element of `SLₙ(ℤ)`. -/
theorem exists_mapGL_inv_mul_mem_ker_toZModPow {n : Type*} [Fintype n] [DecidableEq n]
    {V : GL n ℤ_[p]} (hV : Matrix.GeneralLinearGroup.det V = 1) (N : ℕ) :
    ∃ σ : Matrix.SpecialLinearGroup n ℤ, (Matrix.SpecialLinearGroup.mapGL ℤ_[p] σ)⁻¹ * V ∈
      (Matrix.GeneralLinearGroup.map (toZModPow (p := p) N)).ker := by
  let V' : Matrix.SpecialLinearGroup n (ZMod (p ^ N)) :=
    ⟨(toZModPow N).mapMatrix (V : Matrix n n ℤ_[p]), by
      rw [← RingHom.map_det, ← Matrix.GeneralLinearGroup.val_det_apply, hV, Units.val_one,
        map_one]⟩
  obtain ⟨σ, hσ⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective V'
  have h (i j : n) : (((σ : Matrix n n ℤ) i j : ℤ) : ZMod (p ^ N)) =
      toZModPow N ((V : Matrix n n ℤ_[p]) i j) := by
    simpa [V'] using congrArg (fun M : Matrix.SpecialLinearGroup n (ZMod (p ^ N)) ↦
      (M : Matrix n n (ZMod (p ^ N))) i j) hσ
  refine ⟨σ, ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  ext i j
  simp [Matrix.GeneralLinearGroup.map_apply, Matrix.SpecialLinearGroup.mapGL_coe_matrix, h]

end PadicInt
