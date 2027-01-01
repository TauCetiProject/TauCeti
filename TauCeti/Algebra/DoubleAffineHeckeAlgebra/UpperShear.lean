/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DoubleAffineHeckeAlgebra.YElements
import Mathlib.Algebra.Group.AddChar
import TauCeti.Algebra.Algebra.Units.Hom
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.Group.Units.Basic

/-!
# Upper shears of the cyclic GL double affine Hecke algebra

The upper shear fixes the `X` and finite Hecke generators. In the cyclic presentation it is
therefore enough to modify the rotation: replace `π` by `(c X₀)⁻¹ π`. Since the normalized
`Y₀` ends in `π⁻¹`, it goes to `Y₀ (c X₀)`, with the order of the factors significant.
We retain the scalar unit `c` explicitly: for instance the convention `q^(-1/2) Y₀ X₀` uses
`c = v⁻¹` over a coefficient ring with `v² = q`.

`TauCeti.DoubleAffineHeckeAlgebra.upperShear` gives all integral powers, including the inverse.
They fix every Laurent color in the `X` variables, as required for changing a first-column
completion by a right upper shear. This does not assert descent of a braid action to `SL₂`.
For the elementary automorphisms in the slope construction see I. Cherednik,
*Jones polynomials of torus knots via DAHA*, §2.1.
-/

public section

noncomputable section

namespace TauCeti.DoubleAffineHeckeAlgebra

variable {k A : Type*} [CommRing k] [Semiring A] [Algebra k A] {q t : kˣ} {n : ℕ}

namespace CyclicData

variable (d : CyclicData k A q t n) (c : kˣ) (m : ℤ)

-- Squaring the modified rotation introduces the product of the first two coordinates,
-- which commutes with the first crossing even though neither coordinate need do so.
private theorem shear_wrap_T (s : Aˣ) (hs : ∀ x, Commute s x)
    (i j : Fin n) (hi : i.val + 1 = n) (hj : j.val = 0) :
    ((s * d.X 0) ^ m * d.π) ^ 2 * d.T i = d.T j * ((s * d.X 0) ^ m * d.π) ^ 2 := by
  have h0 : j.castSucc = 0 := Fin.ext hj
  have hπ : SemiconjBy d.π (s * d.X 0) (s * d.X j.succ) := by
    rw [← h0]
    exact SemiconjBy.mul_right (hs d.π).symm (d.cyclic_X j)
  have hX : Commute (s * d.X 0) (s * d.X j.succ) :=
    (hs _).mul_left ((hs _).symm.mul_right (d.commute_X _ _))
  have hT : Commute (d.T j) (s * d.X 0 * (s * d.X j.succ)) := by
    rw [(hs _).symm.mul_mul_mul_comm, ← h0, ← sq]
    exact ((hs _).symm.pow_right 2).mul_right (d.commute_T_X_mul_X j)
  have hsq : ((s * d.X 0) ^ m * d.π) ^ 2 = (s * d.X 0 * (s * d.X j.succ)) ^ m * d.π ^ 2 := by
    rw [sq, sq, hX.mul_zpow, mul_assoc, ← mul_assoc d.π, (hπ.zpow_right m).eq]
    simp only [mul_assoc]
  rw [hsq, mul_assoc, d.wrap_T i j hi hj, (hT.zpow_right m).left_comm]

private def shearData : CyclicData k A q t n :=
  let s := Units.map (algebraMap k A) c
  have hs (x : Aˣ) : Commute s x := Algebra.commute_unitsMap_algebraMap_left c x
  have hx (j) := ((hs _).mul_left (d.commute_X 0 j)).zpow_left m
  { d with
    π := (s * d.X 0) ^ m * d.π
    cyclic_X i := SemiconjBy.mul_left (hx _) (d.cyclic_X i)
    wrap_X := by
      rw [Units.val_mul, mul_assoc, d.wrap_X]
      rw [(Algebra.commute_algebraMap_right _ _ |>.mul_right (hx 0).units_val).left_comm,
        mul_assoc]
    cyclic_T i j hij := by
      have h := d.cross_distant j 0 (by simp [Fin.ext_iff]; omega) (Fin.succ_ne_zero _).symm
      exact SemiconjBy.mul_left (((hs _).mul_left h.symm).zpow_left m) (d.cyclic_T i j hij)
    wrap_T := d.shear_wrap_T m s hs }

end CyclicData

variable (q t n) (c : kˣ) (m l : ℤ)

local notation "H" => DoubleAffineHeckeAlgebra k q t n
local notation "D" => generators q t n
local notation "U" => Units.map (algebraMap k H : k →* H) c * CyclicData.X D 0

private def shearHom : H →ₐ[k] H := lift ((D).shearData c (-m))

private theorem shearHom_π : shearHom q t n c m (D).π = ↑(U ^ (-m)) * ((D).π : H) := by
  simp only [shearHom, lift_π, CyclicData.shearData, Units.val_mul]

private theorem shearHom_zpow_algebraMap_mul_X (b : kˣ) (i : Fin (n + 1)) (r : ℤ) :
    shearHom q t n c m ↑((Units.map (algebraMap k H : k →* H) b * (D).X i) ^ r) =
      ↑((Units.map (algebraMap k H : k →* H) b * (D).X i) ^ r) := by
  apply Units.map_val_zpow
  simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, map_mul,
    AlgHom.commutes, shearHom, lift_X, CyclicData.shearData]

private theorem shearHom_comp :
    (shearHom q t n c m).comp (shearHom q t n c l) = shearHom q t n c (m + l) := by
  apply hom_ext
  · simp [shearHom, CyclicData.shearData]
  · simp [shearHom, CyclicData.shearData]
  · simp only [AlgHom.comp_apply, shearHom_π, map_mul, shearHom_zpow_algebraMap_mul_X]
    rw [neg_add_rev, zpow_add, Units.val_mul, mul_assoc]

private theorem shearHom_zero : shearHom q t n c 0 = AlgHom.id k H := by
  apply hom_ext <;> simp [shearHom, CyclicData.shearData]

/-- The upper shear of parameter `m`, with scalar normalization `c`. It fixes the coordinates
and finite generators, and sends the rotation to `(c X₀)⁻ᵐ π`. -/
def upperShear : H ≃ₐ[k] H :=
  AlgEquiv.ofAlgHom (shearHom q t n c m) (shearHom q t n c (-m))
    (by rw [shearHom_comp, add_neg_cancel, shearHom_zero])
    (by rw [shearHom_comp, neg_add_cancel, shearHom_zero])

private theorem upperShear_apply (x : H) : upperShear q t n c m x = shearHom q t n c m x := by
  rw [← AlgEquiv.toAlgHom_apply, upperShear, AlgEquiv.toAlgHom_ofAlgHom]

/-- Shear parameters add under composition. -/
theorem upperShear_add :
    upperShear q t n c (m + l) = upperShear q t n c m * upperShear q t n c l := by
  ext x
  simp only [AlgEquiv.mul_apply, upperShear_apply]
  rw [← AlgHom.comp_apply, shearHom_comp]

/-- The zero shear is the identity. -/
@[simp]
theorem upperShear_zero : upperShear q t n c 0 = 1 := by
  ext x
  rw [AlgEquiv.one_apply, upperShear_apply, shearHom_zero, AlgHom.id_apply]

/-- Inversion in the automorphism group negates the shear parameter. -/
@[simp]
theorem upperShear_inv : (upperShear q t n c m)⁻¹ = upperShear q t n c (-m) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← upperShear_add, add_neg_cancel, upperShear_zero]

/-- The inverse equivalence is the shear with the opposite parameter. -/
@[simp]
theorem upperShear_symm : (upperShear q t n c m).symm = upperShear q t n c (-m) := by
  rw [← AlgEquiv.aut_inv, upperShear_inv]

/-- Integral powers of the shear scale its parameter. -/
@[simp]
theorem upperShear_zpow : upperShear q t n c m ^ l = upperShear q t n c (l * m) := by
  let ψ : AddChar ℤ (H ≃ₐ[k] H) :=
    ⟨upperShear q t n c, upperShear_zero q t n c, upperShear_add q t n c⟩
  simpa only [ψ, AddChar.coe_mk, smul_eq_mul] using (ψ.map_zsmul_eq_zpow l m).symm

/-- The shear fixes each Laurent generator. -/
@[simp]
theorem upperShear_X (i : Fin (n + 1)) : upperShear q t n c m ((D).X i) = (D).X i := by
  simp only [upperShear_apply, shearHom, lift_X, CyclicData.shearData]

/-- The shear fixes the finite generators in the normalization `(T - t)(T + 1) = 0`. -/
@[simp]
theorem upperShear_T (i : Fin n) : upperShear q t n c m ((D).T i) = (D).T i := by
  simp only [upperShear_apply, shearHom, lift_T, CyclicData.shearData]

/-- The rotation picks up a left factor. -/
@[simp]
theorem upperShear_π : upperShear q t n c m (D).π = ↑(U ^ (-m)) * ((D).π : H) := by
  rw [upperShear_apply, shearHom_π]

/-- All integral powers of the coordinates are fixed. -/
@[simp]
theorem upperShear_zpow_X (i : Fin (n + 1)) (r : ℤ) :
    upperShear q t n c m ↑((D).X i ^ r) = ↑((D).X i ^ r) :=
  Units.map_val_zpow (upperShear_X q t n c m i) r

/-- The shear fixes every integral power of a coordinate scaled by any scalar unit. -/
@[simp]
theorem upperShear_zpow_algebraMap_mul_X (b : kˣ) (i : Fin (n + 1)) (r : ℤ) :
    upperShear q t n c m ↑((Units.map (algebraMap k H : k →* H) b * (D).X i) ^ r) =
      ↑((Units.map (algebraMap k H : k →* H) b * (D).X i) ^ r) := by
  rw [upperShear_apply, shearHom_zpow_algebraMap_mul_X]

/-- The shear fixes the inverse of a power, the simp normal form of the factor in `upperShear_π`. -/
@[simp]
theorem upperShear_inv_zpow_algebraMap_mul_X (b : kˣ) (i : Fin (n + 1)) (r : ℤ) :
    upperShear q t n c m ↑((Units.map (algebraMap k H : k →* H) b * (D).X i) ^ r)⁻¹ =
      ↑((Units.map (algebraMap k H : k →* H) b * (D).X i) ^ r)⁻¹ := by
  simpa only [zpow_neg] using upperShear_zpow_algebraMap_mul_X q t n c m b i (-r)

/-- All integral powers of the finite generators are fixed. -/
@[simp]
theorem upperShear_zpow_T (i : Fin n) (r : ℤ) :
    upperShear q t n c m ↑((D).T i ^ r) = ↑((D).T i ^ r) :=
  Units.map_val_zpow (upperShear_T q t n c m i) r

/-- The shear sends integral powers of the rotation to powers of the modified rotation. -/
@[simp]
theorem upperShear_zpow_π (r : ℤ) :
    upperShear q t n c m ↑((D).π ^ r) = ↑((U ^ (-m) * (D).π) ^ r) := by
  apply Units.map_val_zpow
  rw [Units.val_mul, upperShear_π]

/-- The inverse coordinates are fixed. -/
@[simp]
theorem upperShear_inv_X (i : Fin (n + 1)) :
    upperShear q t n c m ↑((D).X i)⁻¹ = ↑((D).X i)⁻¹ := by
  simpa only [zpow_neg_one] using upperShear_zpow_X q t n c m i (-1)

/-- The inverse finite generators are fixed. -/
@[simp]
theorem upperShear_inv_T (i : Fin n) :
    upperShear q t n c m ↑((D).T i)⁻¹ = ↑((D).T i)⁻¹ := by
  simpa only [zpow_neg_one] using upperShear_zpow_T q t n c m i (-1)

/-- The inverse rotation picks up a right factor. -/
@[simp]
theorem upperShear_inv_π :
    upperShear q t n c m ↑(D).π⁻¹ = (↑(D).π⁻¹ : H) * ↑(U ^ m) := by
  simpa only [zpow_neg, zpow_one, mul_inv_rev, inv_inv, Units.val_mul] using
    upperShear_zpow_π q t n c m (-1)

/-- The first normalized `Y` picks up a right factor, with no change in its `t` power. -/
@[simp]
theorem upperShear_Y_zero : upperShear q t n c m ((D).Y 0) = (D).Y 0 * (↑(U ^ m) : H) := by
  rw [CyclicData.Y_zero]
  simp only [map_mul, AlgEquiv.commutes, Units.val_list_prod_map, map_list_prod, List.map_map,
    Function.comp_def, upperShear_T, upperShear_inv_π, mul_assoc]

/-- All integral powers of the first normalized `Y` go to powers of its image. -/
@[simp]
theorem upperShear_zpow_unitY_zero (r : ℤ) :
    upperShear q t n c m ↑((D).unitY 0 ^ r) = ↑(((D).unitY 0 * U ^ m) ^ r) := by
  apply Units.map_val_zpow
  rw [Units.val_mul, CyclicData.val_unitY, upperShear_Y_zero]

/-- The inverse of the first normalized `Y` picks up a left factor. -/
@[simp]
theorem upperShear_inv_unitY_zero :
    upperShear q t n c m ↑((D).unitY 0)⁻¹ = (↑(U ^ (-m)) : H) * ↑((D).unitY 0)⁻¹ := by
  simpa only [zpow_neg_one, mul_inv_rev, ← zpow_neg, Units.val_mul] using
    upperShear_zpow_unitY_zero q t n c m (-1)

/-- The upper shear fixes the whole subalgebra generated by the Laurent coordinates and
finite crossings. In particular it fixes symmetric Laurent colors and their products with
finite Hecke symmetrizers, without needing any symmetry hypothesis. -/
theorem upperShear_eq_self_of_mem_adjoin {x : H}
    (hx : x ∈ Algebra.adjoin k
      (Set.range (fun p : Fin (n + 1) × ℤ ↦ (↑((D).X p.1 ^ p.2) : H)) ∪
       Set.range (fun p : Fin n × ℤ ↦ (↑((D).T p.1 ^ p.2) : H)))) :
    upperShear q t n c m x = x := by
  refine (AlgHom.eqOn_adjoin_iff (φ := (upperShear q t n c m).toAlgHom)
    (ψ := AlgHom.id k H)).mpr ?_ hx
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩) <;> simp

end TauCeti.DoubleAffineHeckeAlgebra
