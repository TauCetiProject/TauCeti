/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Similitude

/-!
# The similitudes of a bilinear form, as a closed subgroup of `GLₙ`

Let `k` be a field and `G : Matrix (Fin n) (Fin n) k` the Gram matrix of a nondegenerate bilinear
form. The similitude group scheme of `TauCeti.ConstantFormSimilitude` is a closed subgroup of
`GLₙ × 𝔾_m`, whose second coordinate is the multiplier. This file constructs its image in `GLₙ`,
the closed subgroup `GSim(G)` of matrices `h` with `hᵀ G h = r G` for some unit `r`, as a Hopf
ideal `TauCeti.GeneralLinear.similitudeHopfIdeal` of `O(GLₙ)`. It is what an equality such as
`MT(V) = GSp(V, ψ)` between closed subgroups of `GL(V)` refers to.

The Hopf ideal is the kernel of `O(GLₙ) → O(GLₙ × 𝔾_m) → O(GSim)`. The group scheme
`ConstantFormSimilitude` uses the row convention `h C hᵀ = r C`, and the group of a form uses the
column convention `hᵀ G h = r G`, so the construction is applied to `C = G⁻¹`: for invertible `C`
the two conditions `h C hᵀ = r C` and `hᵀ C⁻¹ h = r C⁻¹` are equivalent
(`Matrix.mul_mul_transpose_eq_smul_iff`).

The main result, `TauCeti.GeneralLinear.similitudeHopfIdeal_toIdeal_le_ker_iff`, describes the
functor of points: a point of `GLₙ` with values in any commutative `k`-algebra lies in `GSim(G)`
exactly when its matrix `h` satisfies `hᵀ G h = r G` for some unit `r`. The multiplier is not an
extra datum, because it is recovered from `h` through a nonzero entry of `G`.

## Main declarations

* `TauCeti.GeneralLinear.similitudeHopfIdeal`: the Hopf ideal of `GSim(G)` in `O(GLₙ)`.
* `TauCeti.GeneralLinear.similitudeHopfIdeal_toIdeal_le_ker_iff`: its points.
* `TauCeti.GeneralLinear.similitudeHopfIdeal_smul`: `GSim(c G) = GSim(G)` for `c ≠ 0`.
* `TauCeti.GeneralLinear.similitudeHopfIdeal_conjugate`: `P GSim(Pᵀ G P) P⁻¹ = GSim(G)`, the
  change of basis.
* `TauCeti.GeneralLinear.similitudeHopfIdeal_eq_bot_of_transpose_eq_neg`: in rank two, every
  matrix is a similitude of an alternating form, so that `GSim(G) = GL₂`.
* `TauCeti.GeneralLinear.similitudeHopfIdeal_eq_bot_iff`: in rank two and characteristic zero,
  `GSim(G) = GL₂` only for alternating forms.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10, for the group-valued functors cut out of `GLₙ`
  by a constant form.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.GeneralLinear

universe u

/-! ### The Hopf ideal -/

variable {k : Type u} [Field k] {n : ℕ}

/-- **The group `GSim(G)` of similitudes of a bilinear form with invertible Gram matrix `G`**, as
the Hopf ideal of `O(GLₙ)` cutting it out: the kernel of `O(GLₙ) → O(GSim)`, for the similitude
group scheme `TauCeti.ConstantFormSimilitude` of the constant matrix `G⁻¹`. Its points are the
matrices `h` with `hᵀ G h = r G` for some unit `r`
(`TauCeti.GeneralLinear.similitudeHopfIdeal_toIdeal_le_ker_iff`). When `G` is alternating this is
`GSp(G)`. The definition is meant for invertible `G`. -/
noncomputable def similitudeHopfIdeal (G : Matrix (Fin n) (Fin n) k) :
    HopfIdeal k (coordinateHopfAlgebra k n) :=
  HopfIdeal.ker (ConstantFormSimilitude.inl k n ≫ ConstantFormSimilitude.coordinateMap k n G⁻¹).hom

/-- A coordinate function of `GLₙ` lies in the ideal of `GSim(G)` exactly when it vanishes in the
coordinate algebra of the similitude group scheme. -/
theorem mem_similitudeHopfIdeal {G : Matrix (Fin n) (Fin n) k} {x : coordinateHopfAlgebra k n} :
    x ∈ similitudeHopfIdeal G ↔
      (ConstantFormSimilitude.coordinateMap k n G⁻¹).hom
        ((ConstantFormSimilitude.inl k n).hom x) = 0 := by
  rw [similitudeHopfIdeal, HopfIdeal.mem_ker, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]

/-- In the coordinate algebra of the similitude group scheme of `C`, the generic matrix `X`
satisfies `X C Xᵀ = T C`. -/
private theorem coordinateMap_generic (C : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (ConstantFormSimilitude.coordinateMap k n C).hom ((ConstantFormSimilitude.inl k n).hom
        ((genericMatrix k n * C.map (algebraMap k (coordinateHopfAlgebra k n)) *
          (genericMatrix k n)ᵀ) i j)) =
      (ConstantFormSimilitude.coordinateMap k n C).hom
          (ConstantFormSimilitude.multiplierCoord k n) *
        algebraMap k _ (C i j) := by
  have h := ConstantFormSimilitude.coordinateMap_relationMatrix k n C i j
  rw [ConstantFormSimilitude.relationMatrix_def, Matrix.sub_apply, map_sub, sub_eq_zero,
    Matrix.smul_apply, smul_eq_mul, map_mul] at h
  have hX : (genericMatrix k n * C.map (algebraMap k (coordinateHopfAlgebra k n)) *
        (genericMatrix k n)ᵀ).map
      (ConstantFormSimilitude.inl k n).hom =
      ConstantFormSimilitude.matrixCoord k n * C.map (algebraMap k _) *
        (ConstantFormSimilitude.matrixCoord k n)ᵀ := by
    rw [ConstantFormSimilitude.matrixCoord_def, Matrix.map_mul, Matrix.map_mul,
      Matrix.transpose_map]
    congr 2
    ext a b
    exact AlgHomClass.commutes (ConstantFormSimilitude.inl k n).hom _
  rw [← Matrix.map_apply (f := (ConstantFormSimilitude.inl k n).hom), hX, h, Matrix.map_apply]
  congr 1
  exact AlgHomClass.commutes _ _

/-- A point `φ` of `GLₙ` killing the ideal of `GSim(G)` satisfies `X G⁻¹ Xᵀ = r G⁻¹` for some unit
`r`. -/
private theorem exists_mul_mul_transpose_eq_smul_of_le_ker {G : Matrix (Fin n) (Fin n) k}
    {B : Type*} [CommRing B] [Algebra k B] {φ : coordinateHopfAlgebra k n →ₐ[k] B}
    (h : (similitudeHopfIdeal G).toIdeal ≤ RingHom.ker (φ : coordinateHopfAlgebra k n →+* B)) :
    ∃ r : Bˣ, (genericMatrix k n).map φ * G⁻¹.map (algebraMap k B) * ((genericMatrix k n).map φ)ᵀ =
      (r : B) • G⁻¹.map (algebraMap k B) := by
  have hmap (C : Matrix (Fin n) (Fin n) k) :
      (genericMatrix k n * C.map (algebraMap k (coordinateHopfAlgebra k n)) *
        (genericMatrix k n)ᵀ).map φ = (genericMatrix k n).map φ * C.map (algebraMap k B) *
          ((genericMatrix k n).map φ)ᵀ := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    congr 2
    ext a b
    exact φ.commutes _
  have hker {x : coordinateHopfAlgebra k n} (hx : (ConstantFormSimilitude.coordinateMap k n
      G⁻¹).hom ((ConstantFormSimilitude.inl k n).hom x) = 0) : φ x = 0 :=
    h (HopfIdeal.mem_toIdeal.mpr (mem_similitudeHopfIdeal.mpr hx))
  by_cases hC0 : G⁻¹ = 0
  · exact ⟨1, by simp [hC0]⟩
  -- the multiplier is the quotient of an entry of `X C Xᵀ` by a nonzero entry of `C`
  obtain ⟨i, j, hij⟩ : ∃ i j, G⁻¹ i j ≠ 0 := by
    by_contra! h0
    exact hC0 (Matrix.ext h0)
  let t : coordinateHopfAlgebra k n := (genericMatrix k n *
    G⁻¹.map (algebraMap k (coordinateHopfAlgebra k n)) * (genericMatrix k n)ᵀ) i j *
      algebraMap k _ (G⁻¹ i j)⁻¹
  have ht : (ConstantFormSimilitude.coordinateMap k n G⁻¹).hom
      ((ConstantFormSimilitude.inl k n).hom t) =
        (ConstantFormSimilitude.coordinateMap k n G⁻¹).hom
          (ConstantFormSimilitude.multiplierCoord k n) := by
    rw [map_mul, map_mul, coordinateMap_generic, AlgHomClass.commutes, AlgHomClass.commutes,
      _root_.mul_assoc, ← map_mul (algebraMap k _), mul_inv_cancel₀ hij, map_one, mul_one]
  have hunit : φ (HopfAlgebra.antipode k t) * φ t = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one φ, ← map_sub]
    refine hker ?_
    rw [map_sub, map_sub, map_mul, map_mul, map_one, map_one, BialgHomClass.map_antipode,
      BialgHomClass.map_antipode, ht, ← BialgHomClass.map_antipode, ← map_mul,
      ← HopfAlgebra.antipodeAlgHom_apply, ConstantFormSimilitude.antipode_multiplierCoord_mul,
      map_one, sub_self]
  refine ⟨⟨φ t, φ (HopfAlgebra.antipode k t), by rw [mul_comm, hunit], hunit⟩, ?_⟩
  rw [← hmap]
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← sub_eq_zero,
    ← φ.commutes, ← map_mul, ← map_sub]
  refine hker ?_
  rw [map_sub, map_sub, coordinateMap_generic, map_mul, map_mul, ht, sub_eq_zero]
  simp only [AlgHomClass.commutes]

/-- A point of `GLₙ` with `X G⁻¹ Xᵀ = r G⁻¹` for a unit `r` kills the ideal of `GSim(G)`. -/
private theorem le_ker_of_mul_mul_transpose_eq_smul {G : Matrix (Fin n) (Fin n) k}
    {B : Type*} [CommRing B] [Algebra k B] {φ : coordinateHopfAlgebra k n →ₐ[k] B} {r : Bˣ}
    (hr : (genericMatrix k n).map φ * G⁻¹.map (algebraMap k B) * ((genericMatrix k n).map φ)ᵀ =
      (r : B) • G⁻¹.map (algebraMap k B)) :
    (similitudeHopfIdeal G).toIdeal ≤ RingHom.ker (φ : coordinateHopfAlgebra k n →+* B) := by
  intro x hx
  let p := (ConstantFormSimilitude.ambientPointsMulEquiv k n B).symm
    (pointsMulEquiv n (toConv φ), r)
  have hp := (ConstantFormSimilitude.ambientPointsMulEquiv k n B).apply_symm_apply
    (pointsMulEquiv n (toConv φ), r)
  have hp1 :
      (ConstantFormSimilitude.matrixCoord k n).map p.ofConv = (genericMatrix k n).map φ := by
    rw [← ConstantFormSimilitude.coe_ambientPointsMulEquiv_fst, hp, pointsMulEquiv_apply,
      ← map_genericMatrix_eq_coe_pointToGeneralLinear]
  have hp2 : p.ofConv (ConstantFormSimilitude.multiplierCoord k n) = r := by
    rw [← ConstantFormSimilitude.coe_ambientPointsMulEquiv_snd, hp]
  have hker := (ConstantFormSimilitude.definingHopfIdeal_toIdeal_le_ker_iff k n G⁻¹ p.ofConv).mpr
    (by rw [hp1, hp2, hr])
  have hφ : p.ofConv.comp (ConstantFormSimilitude.inl k n).hom.toAlgHom = φ := by
    refine coordinateHopfAlgebra_algHom_ext k n fun i j ↦ ?_
    have := congrFun (congrFun hp1 i) j
    rw [ConstantFormSimilitude.matrixCoord_def] at this
    simpa [genericMatrix_apply] using this
  have hx := mem_similitudeHopfIdeal.mp (HopfIdeal.mem_toIdeal.mp hx)
  rw [ConstantFormSimilitude.coordinateMap_apply] at hx
  rw [RingHom.mem_ker, ← hφ]
  exact hker (Ideal.Quotient.eq_zero_iff_mem.mp hx)

/-- **The points of `GSim(G)`.** For an invertible Gram matrix `G`, a point `φ` of `GLₙ` with
values in a commutative `k`-algebra `B` kills the Hopf ideal of `GSim(G)` exactly when its matrix
`h` satisfies `hᵀ G h = r G` for some unit `r` of `B`. -/
theorem similitudeHopfIdeal_toIdeal_le_ker_iff {G : Matrix (Fin n) (Fin n) k} (hG : IsUnit G.det)
    {B : Type*} [CommRing B] [Algebra k B] (φ : coordinateHopfAlgebra k n →ₐ[k] B) :
    (similitudeHopfIdeal G).toIdeal ≤ RingHom.ker (φ : coordinateHopfAlgebra k n →+* B) ↔
      ∃ r : Bˣ, ((genericMatrix k n).map φ)ᵀ * G.map (algebraMap k B) * (genericMatrix k n).map φ =
        (r : B) • G.map (algebraMap k B) := by
  have hC : IsUnit (G⁻¹.map (algebraMap k B)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (Matrix.isUnit_nonsing_inv_det G hG).map _
  have hinv : (G⁻¹.map (algebraMap k B))⁻¹ = G.map (algebraMap k B) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hG, Matrix.map_one _ (map_zero _) (map_one _)]
  have hconv (r : Bˣ) := mul_mul_transpose_eq_smul_iff hC ((genericMatrix k n).map φ) r
  simp only [hinv] at hconv
  simp only [← hconv]
  exact ⟨exists_mul_mul_transpose_eq_smul_of_le_ker,
    fun ⟨_, hr⟩ ↦ le_ker_of_mul_mul_transpose_eq_smul hr⟩

/-- A rational matrix `M` with `Mᵀ G M = r G` is a rational point of `GSim(G)`. -/
theorem similitudeHopfIdeal_toIdeal_le_ker_generalLinearToPoint
    {G : Matrix (Fin n) (Fin n) k} (hG : IsUnit G.det)
    (M : GL (Fin n) k) (r : kˣ) (h : M.valᵀ * G * M.val = (r : k) • G) :
    (similitudeHopfIdeal G).toIdeal ≤
      RingHom.ker ((generalLinearToPoint (R := k) n M).ofConv : coordinateHopfAlgebra k n →+* k) :=
  (similitudeHopfIdeal_toIdeal_le_ker_iff hG _).mpr ⟨r, by
    simpa only [map_genericMatrix_generalLinearToPoint, Algebra.algebraMap_self, RingHom.coe_id,
      Matrix.map_id] using h⟩

/-- **Hopf ideals of similitudes are compared on points.** If every similitude of `G`, over every
commutative `k`-algebra, is a similitude of `G'`, then `GSim(G)` is contained in `GSim(G')`. -/
theorem similitudeHopfIdeal_le_of_forall {G G' : Matrix (Fin n) (Fin n) k} (hG : IsUnit G.det)
    (hG' : IsUnit G'.det)
    (h : ∀ (B : Type u) [CommRing B] [Algebra k B] (M : Matrix (Fin n) (Fin n) B) (r : Bˣ),
      Mᵀ * G.map (algebraMap k B) * M = (r : B) • G.map (algebraMap k B) →
        ∃ s : Bˣ, Mᵀ * G'.map (algebraMap k B) * M = (s : B) • G'.map (algebraMap k B)) :
    similitudeHopfIdeal G' ≤ similitudeHopfIdeal G := by
  let π := Ideal.Quotient.mkₐ k (similitudeHopfIdeal G).toIdeal
  have hπ : RingHom.ker (π : coordinateHopfAlgebra k n →+*
      coordinateHopfAlgebra k n ⧸ (similitudeHopfIdeal G).toIdeal) =
      (similitudeHopfIdeal G).toIdeal := Ideal.Quotient.mkₐ_ker k _
  obtain ⟨r, hr⟩ := (similitudeHopfIdeal_toIdeal_le_ker_iff hG π).mp hπ.ge
  have := (similitudeHopfIdeal_toIdeal_le_ker_iff hG' π).mpr (h _ _ r hr)
  rwa [hπ] at this

/-- **Scaling the form does not change its group of similitudes.** -/
theorem similitudeHopfIdeal_smul {G : Matrix (Fin n) (Fin n) k} (hG : IsUnit G.det) {c : k}
    (hc : c ≠ 0) : similitudeHopfIdeal (c • G) = similitudeHopfIdeal G := by
  have hcG : IsUnit (c • G).det := by
    rw [Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr hc).pow _).mul hG
  have key (B : Type u) [CommRing B] [Algebra k B] (M : Matrix (Fin n) (Fin n) B) (r : Bˣ) :
      Mᵀ * (c • G).map (algebraMap k B) * M = (r : B) • (c • G).map (algebraMap k B) ↔
        Mᵀ * G.map (algebraMap k B) * M = (r : B) • G.map (algebraMap k B) := by
    have hu : IsUnit (algebraMap k B c) := (isUnit_iff_ne_zero.mpr hc).map _
    rw [Matrix.map_smul' _ _ _ (map_mul (algebraMap k B)), Matrix.mul_smul, Matrix.smul_mul,
      smul_comm (r : B)]
    exact hu.smul_left_cancel
  exact le_antisymm
    (similitudeHopfIdeal_le_of_forall hG hcG fun B _ _ M r h ↦ ⟨r, (key B M r).mpr h⟩)
    (similitudeHopfIdeal_le_of_forall hcG hG fun B _ _ M r h ↦ ⟨r, (key B M r).mp h⟩)

/-- The Gram matrix in another basis is invertible when the original one is. -/
private theorem isUnit_det_transpose_mul_mul {G : Matrix (Fin n) (Fin n) k} (hG : IsUnit G.det)
    (P : GL (Fin n) k) : IsUnit (P.valᵀ * G * P.val).det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact ((Matrix.isUnits_det_units P).mul hG).mul (Matrix.isUnits_det_units P)

/-- The transposes of an invertible matrix and of its inverse are inverse to each other. -/
private theorem transpose_inv_mul_transpose {A : Type*} [CommRing A] (P : GL (Fin n) A) :
    (P⁻¹).valᵀ * P.valᵀ = 1 := by
  rw [← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one]

/-- One inclusion of the change of basis, valid for every `G` and `P`. -/
private theorem similitudeHopfIdeal_le_conjugate {G : Matrix (Fin n) (Fin n) k}
    (hG : IsUnit G.det) (P : GL (Fin n) k) :
    similitudeHopfIdeal G ≤ (similitudeHopfIdeal (P.valᵀ * G * P.val)).conjugate
      ((pointsMulEquiv (R := k) (A := k) n).symm P) := by
  have hG' := isUnit_det_transpose_mul_mul hG P
  let I := (similitudeHopfIdeal (P.valᵀ * G * P.val)).toIdeal
  let π : coordinateHopfAlgebra k n →ₐ[k] coordinateHopfAlgebra k n ⧸ I := Ideal.Quotient.mkₐ k I
  have hπ : RingHom.ker (π : coordinateHopfAlgebra k n →+* coordinateHopfAlgebra k n ⧸ I) = I :=
    Ideal.Quotient.mkₐ_ker k I
  obtain ⟨r, hr⟩ := (similitudeHopfIdeal_toIdeal_le_ker_iff hG' π).mp hπ.ge
  -- the matrix of the generic point of the right-hand side, conjugated by `P`
  let ψ := π.comp (HopfAlgebra.pointConjugationAlgHom
    ((pointsMulEquiv (R := k) (A := k) n).symm P))
  let Q := Matrix.GeneralLinearGroup.map (algebraMap k (coordinateHopfAlgebra k n ⧸ I)) P
  have hψ : (genericMatrix k n).map ψ = Q.val * (genericMatrix k n).map π * (Q⁻¹).val := by
    have h := congrArg Units.val (pointsMulEquiv_toConv_comp_pointConjugationAlgHom P _ (toConv π))
    rwa [pointsMulEquiv_apply, pointsMulEquiv_apply, Units.val_mul, Units.val_mul,
      ← map_genericMatrix_eq_coe_pointToGeneralLinear,
      ← map_genericMatrix_eq_coe_pointToGeneralLinear] at h
  have hle : (similitudeHopfIdeal G).toIdeal ≤ RingHom.ker
      (ψ : coordinateHopfAlgebra k n →+* coordinateHopfAlgebra k n ⧸ I) := by
    refine (similitudeHopfIdeal_toIdeal_le_ker_iff hG ψ).mpr ⟨r, ?_⟩
    have hQval : Q.val = P.val.map (algebraMap k _) :=
      Matrix.ext fun i j ↦ Matrix.GeneralLinearGroup.map_apply _ i j P
    have hQ : (P.valᵀ * G * P.val).map (algebraMap k (coordinateHopfAlgebra k n ⧸ I)) =
        Q.valᵀ * G.map (algebraMap k _) * Q.val := by
      rw [hQval, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    rw [hQ] at hr
    calc ((genericMatrix k n).map ψ)ᵀ * G.map (algebraMap k _) * (genericMatrix k n).map ψ
        = (Q⁻¹).valᵀ * (((genericMatrix k n).map π)ᵀ * (Q.valᵀ * G.map (algebraMap k _) * Q.val) *
            (genericMatrix k n).map π) * (Q⁻¹).val := by
          rw [hψ]
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (r : coordinateHopfAlgebra k n ⧸ I) •
            (((Q⁻¹).valᵀ * Q.valᵀ) * G.map (algebraMap k _) * (Q.val * (Q⁻¹).val)) := by
          rw [hr]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [Q.mul_inv, transpose_inv_mul_transpose, Matrix.one_mul, Matrix.mul_one]
  intro x hx
  rw [HopfIdeal.mem_conjugate, ← HopfIdeal.mem_toIdeal]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hle hx)

/-- **Change of basis.** For an invertible matrix `P`, conjugation by `P` carries the group of
similitudes of `Pᵀ G P` onto that of `G`. -/
theorem similitudeHopfIdeal_conjugate {G : Matrix (Fin n) (Fin n) k} (hG : IsUnit G.det)
    (P : GL (Fin n) k) :
    (similitudeHopfIdeal (P.valᵀ * G * P.val)).conjugate
        ((pointsMulEquiv (R := k) (A := k) n).symm P) = similitudeHopfIdeal G := by
  refine le_antisymm ?_ (similitudeHopfIdeal_le_conjugate hG P)
  have hG' := isUnit_det_transpose_mul_mul hG P
  have h := similitudeHopfIdeal_le_conjugate hG' P⁻¹
  have hback : (P⁻¹).valᵀ * (P.valᵀ * G * P.val) * (P⁻¹).val = G := by
    calc _ = ((P⁻¹).valᵀ * P.valᵀ) * G * (P.val * (P⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = G := by rw [P.mul_inv, transpose_inv_mul_transpose, Matrix.one_mul, Matrix.mul_one]
  rw [hback, map_inv] at h
  simpa using HopfIdeal.conjugate_mono ((pointsMulEquiv (R := k) (A := k) n).symm P) h

/-- **In rank two, `GSp₂ = GL₂`.** Every matrix `h` is a similitude of an alternating form on a
plane, with multiplier `det h`. -/
theorem similitudeHopfIdeal_eq_bot_of_transpose_eq_neg {G : Matrix (Fin 2) (Fin 2) k}
    (hG : IsUnit G.det)
    (hdiag : ∀ i, G i i = 0) (hskew : Gᵀ = -G) : similitudeHopfIdeal G = ⊥ := by
  have h00 : G 0 0 = 0 := hdiag 0
  have h11 : G 1 1 = 0 := hdiag 1
  have h10 : G 1 0 = -G 0 1 := congrFun (congrFun hskew 0) 1
  refine le_bot_iff.mp fun x hx ↦ HopfIdeal.mem_bot.mpr ?_
  refine (similitudeHopfIdeal_toIdeal_le_ker_iff hG (AlgHom.id k _)).mpr
    ⟨(isUnit_det_genericMatrix k 2).unit, ?_⟩ (HopfIdeal.mem_toIdeal.mpr hx)
  rw [IsUnit.unit_spec, AlgHom.coe_id, Matrix.map_id]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h00, h11, h10] <;> ring

/-- **In rank two and characteristic zero, `GSim(G) = GL₂` exactly when `G` is antisymmetric.** -/
theorem similitudeHopfIdeal_eq_bot_iff [CharZero k] {G : Matrix (Fin 2) (Fin 2) k}
    (hG : IsUnit G.det) : similitudeHopfIdeal G = ⊥ ↔ Gᵀ = -G := by
  refine ⟨fun h ↦ ?_, fun h ↦ similitudeHopfIdeal_eq_bot_of_transpose_eq_neg hG
    (fun i ↦ self_eq_neg.mp (congrFun₂ h i i)) h⟩
  have key (A : Matrix (Fin 2) (Fin 2) k) (hA : A.det ≠ 0) :
      ∃ r : k, ∀ i j, (Aᵀ * G * A) i j = r * G i j := by
    obtain ⟨r, hr⟩ := (similitudeHopfIdeal_toIdeal_le_ker_iff hG (generalLinearToPoint (R := k) 2
      (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA)).ofConv).mp fun x hx ↦ by
        rw [HopfIdeal.mem_toIdeal, h, HopfIdeal.mem_bot] at hx
        rw [hx]
        exact zero_mem _
    rw [map_genericMatrix_generalLinearToPoint, Algebra.algebraMap_self, RingHom.coe_id,
      Matrix.map_id] at hr
    exact ⟨r, congrFun₂ hr⟩
  -- `diag(1, 2)` being a similitude forces the diagonal of `G` to vanish,
  obtain ⟨r, hr⟩ := key !![1, 0; 0, 2] (by simp)
  -- and then the unipotent matrix being one forces `G` to be antisymmetric
  obtain ⟨s, hs⟩ := key !![1, 1; 0, 1] (by simp)
  have hdet := hG.ne_zero
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Fin.forall_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, zero_mul,
    mul_zero, add_zero, zero_add] at hr hs
  obtain ⟨⟨h00, h01⟩, h10, h11⟩ := hr
  have hdiag : G 0 0 = 0 ∧ G 1 1 = 0 := by
    by_cases hr2 : r = 2
    · subst hr2
      exact ⟨by linear_combination -h00, by linear_combination h11 / 2⟩
    · have hb : G 0 1 = 0 := (mul_eq_zero.mp (by linear_combination h01 :
        (2 - r) * G 0 1 = 0)).resolve_left (sub_ne_zero.mpr (Ne.symm hr2))
      rw [hb, zero_mul, sub_zero] at hdet
      have h1 : r = 1 := mul_right_cancel₀ (left_ne_zero_of_mul hdet) (by rw [← h00, one_mul])
      have h3 : (3 : k) * G 1 1 = 0 := by rw [h1] at h11; linear_combination h11
      exact absurd ((mul_eq_zero.mp h3).resolve_left (by norm_num)) (right_ne_zero_of_mul hdet)
  have hskew : G 1 0 + G 0 1 = 0 := by
    linear_combination hs.2.2 - hdiag.1 + (s - 1) * hdiag.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hdiag, eq_neg_of_add_eq_zero_left hskew]

end TauCeti.GeneralLinear
