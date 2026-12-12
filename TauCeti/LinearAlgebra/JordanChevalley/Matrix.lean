/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.LinearAlgebra.JordanChevalley.Prod

/-!
# Multiplicative Jordan–Chevalley decomposition for invertible matrices

Over a perfect field, every invertible matrix `g : GL ι K` factors uniquely as a commuting product
`g = semisimplePart g * unipotentPart g` where `semisimplePart g` acts semisimply and
`unipotentPart g` acts unipotently on `ι → K`, transported from
`TauCeti.LinearAlgebra.JordanChevalley.Multiplicative` via `Matrix.GeneralLinearGroup.toLin`.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

namespace Matrix.GeneralLinearGroup

open LinearMap.GeneralLinearGroup

section Field

variable {K : Type*} [Field K] [PerfectField K]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The semisimple factor of an invertible matrix over a perfect field. -/
noncomputable def semisimplePart (g : GL ι K) : GL ι K :=
  toLin.symm (LinearMap.GeneralLinearGroup.semisimplePart (toLin g))

/-- The unipotent factor of an invertible matrix over a perfect field. -/
noncomputable def unipotentPart (g : GL ι K) : GL ι K :=
  toLin.symm (LinearMap.GeneralLinearGroup.unipotentPart (toLin g))

/-- Applying `toLin` to `semisimplePart g` gives the semisimple factor of `toLin g`. -/
@[simp]
theorem toLin_semisimplePart (g : GL ι K) :
    toLin (semisimplePart g) = LinearMap.GeneralLinearGroup.semisimplePart (toLin g) :=
  toLin.apply_symm_apply _

/-- Applying `toLin` to `unipotentPart g` gives the unipotent factor of `toLin g`. -/
@[simp]
theorem toLin_unipotentPart (g : GL ι K) :
    toLin (unipotentPart g) = LinearMap.GeneralLinearGroup.unipotentPart (toLin g) :=
  toLin.apply_symm_apply _

/-- The linear automorphism of `semisimplePart g` is semisimple. -/
theorem isSemisimple_toLin_semisimplePart (g : GL ι K) :
    IsSemisimple (toLin (semisimplePart g)) :=
  (toLin_semisimplePart g).symm ▸ isSemisimple_semisimplePart (toLin g)

/-- The linear automorphism of `unipotentPart g` is unipotent. -/
theorem isUnipotent_toLin_unipotentPart (g : GL ι K) :
    IsUnipotent (toLin (unipotentPart g)) :=
  (toLin_unipotentPart g).symm ▸ isUnipotent_unipotentPart (toLin g)

/-- `unipotentPart g - 1` is a nilpotent matrix. -/
theorem isNilpotent_unipotentPart_sub_one (g : GL ι K) :
    _root_.IsNilpotent ((unipotentPart g : Matrix ι ι K) - 1) :=
  (isUnipotent_toLin_iff ι K (unipotentPart g)).mp (isUnipotent_toLin_unipotentPart g)

/-- The semisimple and unipotent factors of `g` commute. -/
theorem commute_semisimplePart_unipotentPart (g : GL ι K) :
    Commute (semisimplePart g) (unipotentPart g) :=
  toLin.injective <| by
    simp only [map_mul, toLin_semisimplePart, toLin_unipotentPart]
    exact LinearMap.GeneralLinearGroup.commute_semisimplePart_unipotentPart (toLin g)

/-- The product of the semisimple and unipotent factors of `g` is `g`. -/
theorem semisimplePart_mul_unipotentPart (g : GL ι K) :
    semisimplePart g * unipotentPart g = g :=
  toLin.injective <| by
    rw [map_mul, toLin_semisimplePart, toLin_unipotentPart]
    exact LinearMap.GeneralLinearGroup.semisimplePart_mul_unipotentPart (toLin g)

/-- `(s, u)` is the multiplicative Jordan decomposition of `g` iff `s` is semisimple, `u` is
unipotent, they commute, and `g = s * u`. -/
theorem eq_semisimplePart_and_unipotentPart_iff {g s u : GL ι K} :
    (s = semisimplePart g ∧ u = unipotentPart g) ↔
      IsSemisimple (toLin s) ∧ IsUnipotent (toLin u) ∧ Commute s u ∧ g = s * u := by
  refine ⟨?_, fun ⟨hs, hu, hsu, hmul⟩ ↦ ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨isSemisimple_toLin_semisimplePart g, isUnipotent_toLin_unipotentPart g,
      commute_semisimplePart_unipotentPart g, (semisimplePart_mul_unipotentPart g).symm⟩
  · have h := (eq_jordanDecomposition_iff (toLin g) (toLin s) (toLin u)).mpr
      ⟨hs, hu, hsu.map toLin.toMonoidHom, by rw [← map_mul, ← hmul]⟩
    exact ⟨toLin.injective <| by
        simpa [toLin_semisimplePart, LinearMap.GeneralLinearGroup.semisimplePart_def] using
          congrArg Prod.fst h,
      toLin.injective <| by
        simpa [toLin_unipotentPart, LinearMap.GeneralLinearGroup.unipotentPart_def] using
          congrArg Prod.snd h⟩

/-- A semisimple invertible matrix is its own semisimple factor. -/
theorem semisimplePart_eq_self {g : GL ι K} (hg : IsSemisimple (toLin g)) :
    semisimplePart g = g :=
  toLin.injective <| (toLin_semisimplePart g).trans
    (LinearMap.GeneralLinearGroup.semisimplePart_eq_self hg)

/-- A semisimple invertible matrix has trivial unipotent factor. -/
theorem unipotentPart_eq_one_of_isSemisimple {g : GL ι K} (hg : IsSemisimple (toLin g)) :
    unipotentPart g = 1 :=
  toLin.injective <| (toLin_unipotentPart g).trans <|
    (LinearMap.GeneralLinearGroup.unipotentPart_eq_one_of_isSemisimple hg).trans
      (map_one toLin).symm

/-- A unipotent invertible matrix has trivial semisimple factor. -/
theorem semisimplePart_eq_one_of_isUnipotent {g : GL ι K} (hg : IsUnipotent (toLin g)) :
    semisimplePart g = 1 :=
  toLin.injective <| (toLin_semisimplePart g).trans <|
    (LinearMap.GeneralLinearGroup.semisimplePart_eq_one_of_isUnipotent hg).trans
      (map_one toLin).symm

/-- A unipotent invertible matrix is its own unipotent factor. -/
theorem unipotentPart_eq_self {g : GL ι K} (hg : IsUnipotent (toLin g)) :
    unipotentPart g = g :=
  toLin.injective <| (toLin_unipotentPart g).trans
    (LinearMap.GeneralLinearGroup.unipotentPart_eq_self hg)

/-- The semisimple factor of the identity matrix is the identity. -/
@[simp]
theorem semisimplePart_one : semisimplePart (1 : GL ι K) = 1 :=
  semisimplePart_eq_self
    (by simpa only [map_one] using LinearMap.GeneralLinearGroup.isSemisimple_one)

/-- The unipotent factor of the identity matrix is the identity. -/
@[simp]
theorem unipotentPart_one : unipotentPart (1 : GL ι K) = 1 :=
  unipotentPart_eq_self
    (by simpa only [map_one] using LinearMap.GeneralLinearGroup.isUnipotent_one)

section Intertwining

omit [PerfectField K] in
private theorem mulVecLin_comp_toLin_eq {H : Matrix κ ι K} {g : GL ι K} {h : GL κ K}
    (hH : H * (g : Matrix ι ι K) = (h : Matrix κ κ K) * H) :
    H.mulVecLin.comp (toLin g : Module.End K (ι → K)) =
      (toLin h : Module.End K (κ → K)).comp H.mulVecLin :=
  LinearMap.ext fun v ↦ by
    simpa only [LinearMap.comp_apply, coe_toLin, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using
      congrArg (· *ᵥ v) hH

/-- Any matrix intertwining two invertible matrices also intertwines their semisimple factors. -/
theorem mul_semisimplePart_eq_of_mul_eq {H : Matrix κ ι K} {g : GL ι K} {h : GL κ K}
    (hH : H * (g : Matrix ι ι K) = (h : Matrix κ κ K) * H) :
    H * (semisimplePart g : Matrix ι ι K) = (semisimplePart h : Matrix κ κ K) * H := by
  simpa only [← toLin_semisimplePart, coe_toLin, LinearMap.toMatrix'_comp,
    Matrix.toMatrix'_mulVecLin] using congrArg LinearMap.toMatrix'
    (comp_semisimplePart_eq_of_comp_eq H.mulVecLin (toLin g) (toLin h)
      (mulVecLin_comp_toLin_eq hH))

/-- Any matrix intertwining two invertible matrices also intertwines their unipotent factors. -/
theorem mul_unipotentPart_eq_of_mul_eq {H : Matrix κ ι K} {g : GL ι K} {h : GL κ K}
    (hH : H * (g : Matrix ι ι K) = (h : Matrix κ κ K) * H) :
    H * (unipotentPart g : Matrix ι ι K) = (unipotentPart h : Matrix κ κ K) * H := by
  simpa only [← toLin_unipotentPart, coe_toLin, LinearMap.toMatrix'_comp,
    Matrix.toMatrix'_mulVecLin] using congrArg LinearMap.toMatrix'
    (comp_unipotentPart_eq_of_comp_eq H.mulVecLin (toLin g) (toLin h)
      (mulVecLin_comp_toLin_eq hH))

/-- The semisimple factor commutes with conjugation. -/
theorem semisimplePart_conj (p g : GL ι K) :
    semisimplePart (p * g * p⁻¹) = p * semisimplePart g * p⁻¹ :=
  eq_mul_inv_iff_mul_eq.mpr <| Units.ext <|
    (mul_semisimplePart_eq_of_mul_eq (H := (p : Matrix ι ι K)) (g := g) (h := p * g * p⁻¹)
      (by simp [Matrix.mul_assoc])).symm

/-- The unipotent factor commutes with conjugation. -/
theorem unipotentPart_conj (p g : GL ι K) :
    unipotentPart (p * g * p⁻¹) = p * unipotentPart g * p⁻¹ :=
  eq_mul_inv_iff_mul_eq.mpr <| Units.ext <|
    (mul_unipotentPart_eq_of_mul_eq (H := (p : Matrix ι ι K)) (g := g) (h := p * g * p⁻¹)
      (by simp [Matrix.mul_assoc])).symm

end Intertwining

section Operations

omit [PerfectField K] in
private theorem toLin_fromBlocksGL (a : GL ι K) (b : GL κ K) :
    congrLinearEquiv (LinearEquiv.sumArrowLequivProdArrow ι κ K K)
      (toLin (TauCeti.fromBlocksGL (a, b))) = prodMap (toLin a) (toLin b) := by
  refine Units.ext <| LinearMap.ext fun ⟨u, v⟩ ↦ ?_
  have hsymm : (LinearEquiv.sumArrowLequivProdArrow ι κ K K).symm (u, v) = Sum.elim u v := by
    ext (i | k)
    · exact LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl u v i
    · exact LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr u v k
  ext i
  · simp [congrLinearEquiv_apply, coe_prodMap, hsymm, Matrix.fromBlocks_mulVec,
      LinearEquiv.sumArrowLequivProdArrow_apply_fst]
  · simp [congrLinearEquiv_apply, coe_prodMap, hsymm, Matrix.fromBlocks_mulVec,
      LinearEquiv.sumArrowLequivProdArrow_apply_snd]

private theorem jordanDecomposition_fromBlocksGL (g : GL ι K) (h : GL κ K) :
    TauCeti.fromBlocksGL (semisimplePart g, semisimplePart h) =
        semisimplePart (TauCeti.fromBlocksGL (g, h)) ∧
      TauCeti.fromBlocksGL (unipotentPart g, unipotentPart h) =
        unipotentPart (TauCeti.fromBlocksGL (g, h)) := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ K K
  refine eq_semisimplePart_and_unipotentPart_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← isSemisimple_congrLinearEquiv_iff e, ← congrLinearEquiv_apply, toLin_fromBlocksGL]
    exact IsSemisimple.prodMap (isSemisimple_toLin_semisimplePart g)
      (isSemisimple_toLin_semisimplePart h)
  · rw [← isUnipotent_congrLinearEquiv_iff e, toLin_fromBlocksGL]
    exact IsUnipotent.prodMap (isUnipotent_toLin_unipotentPart g)
      (isUnipotent_toLin_unipotentPart h)
  · have hc : Commute (semisimplePart g, semisimplePart h) (unipotentPart g, unipotentPart h) :=
      Prod.ext (commute_semisimplePart_unipotentPart g) (commute_semisimplePart_unipotentPart h)
    exact hc.map TauCeti.fromBlocksGL
  · rw [← map_mul, Prod.mk_mul_mk, semisimplePart_mul_unipotentPart,
      semisimplePart_mul_unipotentPart]

/-- The semisimple factor of a block diagonal matrix is computed blockwise. -/
theorem semisimplePart_fromBlocksGL (g : GL ι K) (h : GL κ K) :
    semisimplePart (TauCeti.fromBlocksGL (g, h)) =
      TauCeti.fromBlocksGL (semisimplePart g, semisimplePart h) :=
  (jordanDecomposition_fromBlocksGL g h).1.symm

/-- The unipotent factor of a block diagonal matrix is computed blockwise. -/
theorem unipotentPart_fromBlocksGL (g : GL ι K) (h : GL κ K) :
    unipotentPart (TauCeti.fromBlocksGL (g, h)) =
      TauCeti.fromBlocksGL (unipotentPart g, unipotentPart h) :=
  (jordanDecomposition_fromBlocksGL g h).2.symm

end Operations

end Field

end Matrix.GeneralLinearGroup
