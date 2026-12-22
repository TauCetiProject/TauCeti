/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
import TauCeti.LinearAlgebra.Matrix.Congruence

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
* `TauCeti.GeneralLinear.similitudeHopfIdeal_toIdeal_le_ker_iff`: its points, and
  `TauCeti.GeneralLinear.similitudeHopfIdeal_toIdeal_le_ker_generalLinearToPoint_iff`: its rational
  points.
* `TauCeti.GeneralLinear.similitudeHopfIdeal_smul`: `GSim(c G) = GSim(G)` for `c ≠ 0`.
* `TauCeti.GeneralLinear.conjugate_similitudeHopfIdeal`: `P GSim(Pᵀ G P) P⁻¹ = GSim(G)`, the
  change of basis.
* `TauCeti.GeneralLinear.similitudeHopfIdeal_eq_bot_iff`: in rank two, `GSim(G) = GL₂` exactly for
  alternating forms.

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
  -- the multiplier is a unit, with inverse its antipode, so the same holds for `φ t`
  have hone := congrArg (ConstantFormSimilitude.coordinateMap k n G⁻¹).hom
    (ConstantFormSimilitude.antipode_multiplierCoord_mul k n)
  simp only [map_mul, map_one, HopfAlgebra.antipodeAlgHom_apply,
    BialgHomClass.map_antipode] at hone
  have hunit : φ (HopfAlgebra.antipode k t) * φ t = 1 := by
    rw [← map_mul, ← sub_eq_zero, ← map_one φ, ← map_sub]
    exact hker (by simp only [map_sub, map_mul, map_one, BialgHomClass.map_antipode, ht, hone,
      sub_self])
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

/-- **The rational points of `GSim(G)`**: an invertible matrix `M` over `k` is a point of `GSim(G)`
exactly when `Mᵀ G M = r G` for some unit `r`. -/
theorem similitudeHopfIdeal_toIdeal_le_ker_generalLinearToPoint_iff
    {G : Matrix (Fin n) (Fin n) k} (hG : IsUnit G.det) (M : GL (Fin n) k) :
    (similitudeHopfIdeal G).toIdeal ≤
        RingHom.ker ((generalLinearToPoint (R := k) n M).ofConv : coordinateHopfAlgebra k n →+* k) ↔
      ∃ r : kˣ, M.valᵀ * G * M.val = (r : k) • G := by
  simpa only [map_genericMatrix_generalLinearToPoint, Algebra.algebraMap_self, RingHom.coe_id,
    Matrix.map_id] using
    similitudeHopfIdeal_toIdeal_le_ker_iff hG (generalLinearToPoint (R := k) n M).ofConv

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

/-- A change of basis keeps the Gram matrix invertible. -/
private theorem isUnit_det_transpose_mul_mul {G : Matrix (Fin n) (Fin n) k} (hG : IsUnit G.det)
    (P : GL (Fin n) k) : IsUnit (P.valᵀ * G * P.val).det := by
  simpa only [Matrix.det_mul, Matrix.det_transpose, IsUnit.mul_iff, Matrix.isUnits_det_units,
    true_and, and_true] using hG

/-- One inclusion of the change of basis. -/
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
      _ = _ := by
          rw [← Matrix.transpose_mul, Q.mul_inv, Matrix.transpose_one, Matrix.one_mul,
            Matrix.mul_one]
  intro x hx
  rw [HopfIdeal.mem_conjugate, ← HopfIdeal.mem_toIdeal]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hle hx)

/-- **Change of basis.** For an invertible matrix `P`, conjugation by `P` carries the group of
similitudes of `Pᵀ G P` onto that of `G`. -/
theorem conjugate_similitudeHopfIdeal {G : Matrix (Fin n) (Fin n) k} (hG : IsUnit G.det)
    (P : GL (Fin n) k) :
    (similitudeHopfIdeal (P.valᵀ * G * P.val)).conjugate
        ((pointsMulEquiv (R := k) (A := k) n).symm P) = similitudeHopfIdeal G := by
  refine le_antisymm ?_ (similitudeHopfIdeal_le_conjugate hG P)
  have hG' := isUnit_det_transpose_mul_mul hG P
  have h := similitudeHopfIdeal_le_conjugate hG' P⁻¹
  have hback : (P⁻¹).valᵀ * (P.valᵀ * G * P.val) * (P⁻¹).val = G := by
    calc _ = ((P⁻¹).valᵀ * P.valᵀ) * G * (P.val * (P⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = G := by
        rw [← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one, Matrix.one_mul,
          Matrix.mul_one]
  rw [hback, map_inv] at h
  simpa using HopfIdeal.conjugate_mono ((pointsMulEquiv (R := k) (A := k) n).symm P) h

/-- **In rank two, `GSim(G) = GL₂` exactly when the form is alternating.** Every matrix `h` is a
similitude of an alternating form on a plane, with multiplier `det h`; conversely, the two standard
unipotent matrices are similitudes only of alternating forms. -/
theorem similitudeHopfIdeal_eq_bot_iff {G : Matrix (Fin 2) (Fin 2) k} (hG : IsUnit G.det) :
    similitudeHopfIdeal G = ⊥ ↔ (Matrix.toBilin' G).IsAlt := by
  refine ⟨fun h ↦ ?_, fun halt ↦ ?_⟩
  · have key (A : Matrix (Fin 2) (Fin 2) k) (hA : A.det ≠ 0) :
        ∃ r : k, Aᵀ * G * A = r • G := by
      obtain ⟨r, hr⟩ := (similitudeHopfIdeal_toIdeal_le_ker_generalLinearToPoint_iff hG
        (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA)).mp fun x hx ↦ by
          rw [HopfIdeal.mem_toIdeal, h, HopfIdeal.mem_bot] at hx
          rw [hx]
          exact zero_mem _
      rw [Matrix.GeneralLinearGroup.val_mkOfDetNeZero] at hr
      exact ⟨r, hr⟩
    obtain ⟨r, hr⟩ := key !![1, 1; 0, 1] (by simp)
    obtain ⟨s, hs⟩ := key !![1, 0; 1, 1] (by simp)
    have hdet := hG.ne_zero
    rw [Matrix.det_fin_two] at hdet
    simp only [← Matrix.ext_iff, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add] at hr hs
    obtain ⟨⟨hr00, hr01⟩, -, hr11⟩ := hr
    obtain ⟨⟨-, hs01⟩, -, hs11⟩ := hs
    have h00 : G 0 0 = 0 := by
      by_contra hne
      have hr1 : r = 1 := mul_right_cancel₀ hne (by linear_combination -hr00)
      exact hne (by linear_combination hr01 + G 0 1 * hr1)
    have h11 : G 1 1 = 0 := by
      by_contra hne
      have hs1 : s = 1 := mul_right_cancel₀ hne (by linear_combination -hs11)
      exact hne (by linear_combination hs01 + G 0 1 * hs1)
    have hskew : G 0 1 + G 1 0 = 0 := by
      linear_combination hr11 - h00 + (r - 1) * h11
    intro x
    simp only [Matrix.toBilin'_apply, Fin.sum_univ_two, h00, h11]
    linear_combination x 0 * x 1 * hskew
  · have h00 : G 0 0 = 0 := by simpa using halt.self_eq_zero (Pi.single 0 1)
    have h11 : G 1 1 = 0 := by simpa using halt.self_eq_zero (Pi.single 1 1)
    have h10 : G 1 0 = -G 0 1 := by simpa using (halt.neg_eq (Pi.single 0 1) (Pi.single 1 1)).symm
    refine le_bot_iff.mp fun x hx ↦ HopfIdeal.mem_bot.mpr ?_
    refine (similitudeHopfIdeal_toIdeal_le_ker_iff hG (AlgHom.id k _)).mpr
      ⟨(isUnit_det_genericMatrix k 2).unit, ?_⟩ (HopfIdeal.mem_toIdeal.mpr hx)
    rw [IsUnit.unit_spec, AlgHom.coe_id, Matrix.map_id]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h00, h11, h10] <;> ring

end TauCeti.GeneralLinear
