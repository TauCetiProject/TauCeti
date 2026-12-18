/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Gram
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DegreeComponentGram
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Iwasawa

/-!
# Iwasawa decomposition for the flag of the grades

Let `V = (J, x)` be a hermitian space with an adelic frame over a CM field `E` containing a
primitive seventh root of unity, and let `Y` be a grading of `J`. For every finite point `g`
there is a finite point `u` such that `(1, u)` lies in the unipotent group of the grading
(its finite graded coordinates `x_f u x_f⁻¹` lie in `TauCeti.gradedUnipotent`) and the lattice
`Λ_{u g} = (x_f u g) Ôⁿ` is graded: it contains the part in each grade of each of its vectors.

## Main results

* `TauCeti.FramedHermitianSpace.exists_raisesDegree_and_conjTranspose_mul_mul_eq`: a basis `b` of
  the lattice of a finite point that does not lower the grades is corrected by `n ∈ GL_n(Ô)`,
  with `n - 1` raising the grades, so that `b n` has the Gram matrix of the part `b₀` of `b`
  between equal grades.
* `TauCeti.FramedHermitianSpace.exists_coe_frame_mul_mul_inv_eq_and_mem_gradedUnipotent`: an
  isometry `v` of `J` over `𝔸_f` with `v - 1` raising the grades is `x_f u x_f⁻¹` for a finite
  point `u` such that `(1, u)` is unipotent for the grading.
* `TauCeti.FramedHermitianSpace.exists_mem_gradedUnipotent_mapsTo_indicator_finiteLattice_mul`:
  every lattice of a finite point is moved to a graded lattice by a unipotent finite point.

## Method

`IsDedekindDomain.FiniteAdeleRing.exists_raisesDegree_mul_integralGL` gives a basis `b` of
`Λ_g` such that `b` and `b⁻¹` do not lower the grades. Its Gram matrix `bᴴ J b` lies in `GL_n(Ô)`,
and `Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_degreeComponent_of_isPrimitiveRoot`
corrects `b` by `n ∈ GL_n(Ô)`. Then `v = b n b'₀`, with `b'₀` the part of `b⁻¹` between equal
grades, is an isometry of `J` with `v - 1` raising the grades
(`Matrix.RaisesDegree.conjTranspose_mul_mul_eq_and_raisesDegree`), and `v⁻¹` carries `Λ_g` to
`b₀ Ôⁿ`, which is graded since `b₀` preserves each grade.

## Attribution

The statement is adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), through its
continuation leanprover-community/riemann-hypothesis at commit bc0e48a9c6, file
`src/Lib/Weil/Periods/GradedLattice.lean`, declaration `New.Grading.exists_isGraded`. There the
root of unity has order `5040`; here a primitive seventh root suffices. The first two results
follow the steps `New.Grading.exists_gram_mul_eq_gram_degreeZeroPart` and
`New.Grading.exists_mem_unipotent_lattice_iff` of the same file.

## References

* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), 3.3.2.
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- **The Gram matrix of a basis of the lattice of a finite point.** For a finite point `g` and
`k ∈ GL_n(Ô)`, the Gram matrix for `J` of the basis `x_f g k` of `Λ_g` is the image of `kᴴ k`. -/
theorem conjTranspose_mul_gram_map_mul_eq_map (g : finiteAdelicUnitaryGroup E ι)
    (k : GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) :
    ((V.frame.2 * g * FiniteAdeleRing.integralGL E ι k : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])ᴴ *
        V.gram.map (algebraMap E 𝔸ᶠ[E]) *
        ((V.frame.2 * g * FiniteAdeleRing.integralGL E ι k : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) =
      ((k : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E))ᴴ * k).map
        (FiniteAdeleRing.integralAdeles (𝓞 E) E).val.toRingHom := by
  set ρ : FiniteAdeleRing.integralAdeles (𝓞 E) E →+* 𝔸ᶠ[E] :=
    (FiniteAdeleRing.integralAdeles (𝓞 E) E).val.toRingHom
  have hkI : ((FiniteAdeleRing.integralGL E ι k : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) =
      (k : Matrix _ _ _).map ρ := by
    ext i j
    simp [ρ]
  -- the frame `x_f g` is orthonormal for `J`
  have : ((V.frame.2 * g * FiniteAdeleRing.integralGL E ι k : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])ᴴ *
        V.gram.map (algebraMap E 𝔸ᶠ[E]) *
        ((V.frame.2 * g * FiniteAdeleRing.integralGL E ι k : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) =
      ((FiniteAdeleRing.integralGL E ι k : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])ᴴ *
        (star ((V.frame.2 * g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) * V.gram.map (algebraMap E 𝔸ᶠ[E]) *
          ((V.frame.2 * g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])) *
        ((FiniteAdeleRing.integralGL E ι k : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) := by
    rw [Units.val_mul _ (FiniteAdeleRing.integralGL E ι k)]
    simp only [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
  rw [this, V.star_mul_gram_mul_finiteFrame g, Matrix.mul_one, hkI,
    ← conjTranspose_map ρ IsCMField.coe_star_integralAdeles, ← Matrix.map_mul]

omit [Fintype X] in
/-- **Correcting a basis to the Gram matrix of its part between equal grades.** Let `E` contain a
primitive seventh root of unity, and let `b = x_f g k`, with `k ∈ GL_n(Ô)`, be a basis of the
lattice of the finite point `g` such that `b` does not lower the grades of `Y`. Then some
`n ∈ GL_n(Ô)` with `n - 1` raising the grades by at least `1` gives `b n` the Gram matrix for `J`
of the part `b₀` of `b` between equal grades: `(b n)ᴴ J (b n) = b₀ᴴ J b₀`. -/
theorem exists_raisesDegree_and_conjTranspose_mul_mul_eq {ζ : E} (hζ : IsPrimitiveRoot ζ 7)
    (g : finiteAdelicUnitaryGroup E ι)
    (k : GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) {b : GL ι 𝔸ᶠ[E]}
    (hbk : b = V.frame.2 * g * FiniteAdeleRing.integralGL E ι k)
    (hb : RaisesDegree Y.grade 0 (b : Matrix ι ι 𝔸ᶠ[E])) :
    ∃ n : GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E),
      RaisesDegree Y.grade 1 ((FiniteAdeleRing.integralGL E ι n : Matrix ι ι 𝔸ᶠ[E]) - 1) ∧
      ((b : Matrix ι ι 𝔸ᶠ[E]) * (FiniteAdeleRing.integralGL E ι n : Matrix ι ι 𝔸ᶠ[E]))ᴴ *
          V.gram.map (algebraMap E 𝔸ᶠ[E]) *
          ((b : Matrix ι ι 𝔸ᶠ[E]) * (FiniteAdeleRing.integralGL E ι n : Matrix ι ι 𝔸ᶠ[E])) =
        (Matrix.degreeComponent (b : Matrix ι ι 𝔸ᶠ[E]) Y.grade Y.grade 0)ᴴ *
          V.gram.map (algebraMap E 𝔸ᶠ[E]) *
          Matrix.degreeComponent (b : Matrix ι ι 𝔸ᶠ[E]) Y.grade Y.grade 0 := by
  -- `X` is finite, as it embeds in `ι`
  have : Finite X := .of_injective _ (Y.indexEquiv.symm.injective.comp Sum.inl_injective)
  have : Fintype X := .ofFinite X
  set w := Y.grade
  set ρ : FiniteAdeleRing.integralAdeles (𝓞 E) E →+* 𝔸ᶠ[E] :=
    (FiniteAdeleRing.integralAdeles (𝓞 E) E).val.toRingHom
  set J : Matrix ι ι 𝔸ᶠ[E] := V.gram.map (algebraMap E 𝔸ᶠ[E])
  -- `J` and `J⁻¹` pair only opposite grades
  have hJ (i j : ι) (h : w i + w j ≠ 0) : J i j = 0 :=
    (Y.map (algebraMap E 𝔸ᶠ[E])).gram_apply_eq_zero_of_grade_add_ne_zero
      (by rwa [Grading.grade_map])
  have hJinv (i j : ι) (h : w i + w j ≠ 0) : J⁻¹ i j = 0 := by
    rw [show J = _ from (Y.map (algebraMap E 𝔸ᶠ[E])).gram_eq, inv_submatrix_equiv]
    exact inv_gradedGram_apply_eq_zero_of_add_ne_zero (by simpa [w, Grading.grade_def] using h)
  -- the Gram matrix `bᴴ J b` is the image of `G = kᴴ k` over `Ô`
  set G : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E) := (star k * k).val
  have hGmap : G.map ρ = (b : Matrix ι ι 𝔸ᶠ[E])ᴴ * J * b := by
    rw [hbk, V.conjTranspose_mul_gram_map_mul_eq_map g k]
    simp [G, ρ, Units.coe_star, star_eq_conjTranspose]
  have hG : G.IsHermitian := by
    simpa [G, Units.coe_star, star_eq_conjTranspose] using
      isHermitian_conjTranspose_mul_self (k : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E))
  have hG_zero (i j : ι) (h : 0 < w i + w j) : G i j = 0 :=
    Subtype.ext ((congrFun (congrFun hGmap i) j).trans
      (hb.conjTranspose_mul_mul_apply_eq_zero hJ h))
  have hGinv_map : G⁻¹.map ρ =
      ((b⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) * J⁻¹ * ((b⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])ᴴ := by
    rw [← inv_eq_left_inv (GeneralLinearGroup.coe_map_inv_mul_map ρ (star k * k)), hGmap,
      Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← conjTranspose_nonsing_inv, coe_units_inv,
      Matrix.mul_assoc]
  have hb' : RaisesDegree w 0 ((b⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) := by
    rw [coe_units_inv]; exact hb.inv
  have hG_inv_zero (i j : ι) (h : w i + w j < 0) : G⁻¹ i j = 0 :=
    Subtype.ext ((congrFun (congrFun hGinv_map i) j).trans
      (hb'.mul_mul_conjTranspose_apply_eq_zero hJinv h))
  -- correct `b` over `Ô`
  obtain ⟨n, hn_unit, hn_deg, hn⟩ :=
    hG.exists_conjTranspose_mul_mul_eq_degreeComponent_of_isPrimitiveRoot
      ((isUnit_iff_isUnit_det G).1 (star k * k).isUnit) hζ hG_zero hG_inv_zero
  have hnI : ((FiniteAdeleRing.integralGL E ι hn_unit.unit : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) =
      n.map ρ := by ext; simp [ρ]
  refine ⟨hn_unit.unit, ?_, ?_⟩
  · rw [hnI]
    refine raisesDegree_iff.2 fun r s h ↦ raisesDegree_iff.1 hn_deg r s fun h0 ↦ h ?_
    simpa [Matrix.sub_apply, Matrix.one_apply, apply_ite ρ] using congrArg ρ h0
  · have : ((b : Matrix ι ι 𝔸ᶠ[E]) * n.map ρ)ᴴ * J * ((b : Matrix ι ι 𝔸ᶠ[E]) * n.map ρ) =
        (n.map ρ)ᴴ * ((b : Matrix ι ι 𝔸ᶠ[E])ᴴ * J * b) * n.map ρ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hnI, this, ← hGmap, ← conjTranspose_map ρ IsCMField.coe_star_integralAdeles,
      ← Matrix.map_mul, ← Matrix.map_mul, hn, ← degreeComponent_map, hGmap,
      hb.degreeComponent_conjTranspose_mul_mul hJ]

/-- **Finite points from unipotent isometries.** Every isometry `v` of `J` over `𝔸_f` with
`v - 1` raising the grades of `Y` by at least `1` is `x_f u x_f⁻¹` for a finite point `u` such
that `(1, u)` lies in the unipotent group of `Y`. -/
theorem exists_coe_frame_mul_mul_inv_eq_and_mem_gradedUnipotent {v : Matrix ι ι 𝔸ᶠ[E]}
    (hv : vᴴ * V.gram.map (algebraMap E 𝔸ᶠ[E]) * v = V.gram.map (algebraMap E 𝔸ᶠ[E]))
    (hv_deg : RaisesDegree Y.grade 1 (v - 1)) :
    ∃ u : finiteAdelicUnitaryGroup E ι,
      ((V.frame.2 * u * V.frame.2⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) = v ∧
        V.finiteGradedCoords Y (adelicUnitaryGroup.ofFinite E s u) ∈ gradedUnipotent X m _ := by
  have hvU : IsUnit v := by
    simpa only [add_sub_cancel] using (hv_deg.isNilpotent one_pos).isUnit_one_add
  have hv_mem : hvU.unit ∈ unitaryGroupOf (V.gram.map (algebraMap E 𝔸ᶠ[E])) := by
    rw [mem_unitaryGroupOf_iff, IsUnit.unit_spec, star_eq_conjTranspose, hv]
  -- an adelic point with finite graded coordinates `v`; its finite part is `u`
  obtain ⟨a, -, ha⟩ := V.exists_gradedCoords_eq Y 1
    ((Y.map (algebraMap E 𝔸ᶠ[E])).unitaryGroupEquiv ⟨hvU.unit, hv_mem⟩)
  have hu : V.finiteGradedCoords Y
      (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s a)) =
      V.finiteGradedCoords Y a := by
    ext : 3
    simp
  refine ⟨adelicUnitaryGroup.finitePart E s a, ?_, ?_⟩
  · have := congrArg (fun h : unitaryGroupOf (gradedGram X m (algebraMap E 𝔸ᶠ[E] N)) ↦
      h.val.val.submatrix Y.indexEquiv Y.indexEquiv) ha
    simpa using this
  · rw [hu, ha, mem_gradedUnipotent_iff_raisesDegree, Grading.coe_unitaryGroupEquiv]
    have hgr : Y.grade ∘ Y.indexEquiv.symm = gradedGrade X m := by
      funext i; simp [Grading.grade_def]
    have hsub : (v - 1).submatrix Y.indexEquiv.symm Y.indexEquiv.symm =
        v.submatrix Y.indexEquiv.symm Y.indexEquiv.symm - 1 := by
      ext i j; simp [Matrix.one_apply]
    have := hv_deg.submatrix Y.indexEquiv.symm
    rw [hsub, hgr] at this
    simpa only [IsUnit.unit_spec, Grading.map_indexEquiv] using this

/-- **Iwasawa decomposition for the flag of the grades.** Let `E` contain a primitive seventh root
of unity and let `Y` be a grading of `V`. For every finite point `g` there is a finite point `u`
such that `(1, u)` lies in the unipotent group of `Y` (its finite graded coordinates
`x_f u x_f⁻¹` lie in `TauCeti.gradedUnipotent`) and the lattice `Λ_{u g}` is graded: it contains
the part in each grade of each of its vectors. -/
theorem exists_mem_gradedUnipotent_mapsTo_indicator_finiteLattice_mul {ζ : E}
    (hζ : IsPrimitiveRoot ζ 7) (g : finiteAdelicUnitaryGroup E ι) :
    ∃ u : finiteAdelicUnitaryGroup E ι,
      V.finiteGradedCoords Y (adelicUnitaryGroup.ofFinite E s u) ∈ gradedUnipotent X m _ ∧
      ∀ p : ℤ, Set.MapsTo (fun y ↦ (Y.grade ⁻¹' {p}).indicator y)
        (V.finiteLattice (u * g) : Set (ι → 𝔸ᶠ[E])) (V.finiteLattice (u * g)) := by
  -- a basis `b = x_f g k` of the lattice of `g` that does not lower grades
  set Z : GL ι 𝔸ᶠ[E] := V.frame.2 * g
  obtain ⟨k, hb, -⟩ := FiniteAdeleRing.exists_raisesDegree_mul_integralGL E Y.grade
    (Z : Matrix ι ι 𝔸ᶠ[E])
  set b : GL ι 𝔸ᶠ[E] := Z * FiniteAdeleRing.integralGL E ι k
  rw [← Units.val_mul] at hb
  -- the corrected basis `b n`, the unipotent isometry `v = b n d'`, with `d'` the part of `b⁻¹`
  -- between equal grades, and the finite point `u₀` with `x_f u₀ x_f⁻¹ = v`
  obtain ⟨n, hn, hbn⟩ :=
    V.exists_raisesDegree_and_conjTranspose_mul_mul_eq Y hζ g k (b := b) rfl hb
  obtain ⟨hv, hv_deg⟩ := hb.conjTranspose_mul_mul_eq_and_raisesDegree
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) hn hbn
  set d' := Matrix.degreeComponent ((b⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) Y.grade Y.grade 0
  obtain ⟨u₀, hu₀v, hu₀⟩ := V.exists_coe_frame_mul_mul_inv_eq_and_mem_gradedUnipotent Y hv hv_deg
  refine ⟨u₀⁻¹, by simpa only [map_inv] using inv_mem hu₀, fun p y hy ↦ ?_⟩
  -- `y` lies in the lattice of `u₀⁻¹ g` exactly when `d' y` is integral, since
  -- `(x_f u₀⁻¹ g)⁻¹ = (x_f g)⁻¹ v = k n d'`
  have hmat : ((V.frame.2 * ↑(u₀⁻¹ * g))⁻¹ : GL ι 𝔸ᶠ[E]).val =
      ((FiniteAdeleRing.integralGL E ι (k * n) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) * d' := by
    have : (V.frame.2 * ↑(u₀⁻¹ * g))⁻¹ = Z⁻¹ * (V.frame.2 * u₀ * V.frame.2⁻¹) := by
      simp only [Z, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [this, Units.val_mul, hu₀v, map_mul, Units.val_mul (FiniteAdeleRing.integralGL E ι k),
      Units.val_mul Z, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul,
      Matrix.one_mul]
  have hlat (y : ι → 𝔸ᶠ[E]) : y ∈ V.finiteLattice (u₀⁻¹ * g) ↔
      ∀ i, (d' *ᵥ y) i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
    rw [mem_finiteLattice_iff, hmat, ← mulVec_mulVec,
      FiniteAdeleRing.forall_mulVec_mem_integralAdeles_iff ⟨_, rfl⟩]
  -- `d'` preserves each grade, so the lattice is graded
  rw [SetLike.mem_coe, hlat] at hy
  rw [SetLike.mem_coe, hlat, degreeComponent_mulVec_indicator, add_zero]
  intro i
  by_cases hi : i ∈ Y.grade ⁻¹' {p}
  · rw [Set.indicator_of_mem hi]; exact hy i
  · rw [Set.indicator_of_notMem hi]; exact zero_mem _

end TauCeti.FramedHermitianSpace
