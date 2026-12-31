/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DoubleAffineHeckeAlgebra.Duality
public import TauCeti.Algebra.DoubleAffineHeckeAlgebra.UpperShear
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.Group.Units.Basic

/-!
# Lower shears of the cyclic GL double affine Hecke algebra

The lower shear fixes the `Y`-elements, the finite Hecke generators and the rotation, and sends
the first coordinate `X₀` to `X₀ (c Y₀)ᵐ`. It is the conjugate of the upper shear
`TauCeti.DoubleAffineHeckeAlgebra.upperShear` by the anti-involution
`TauCeti.DoubleAffineHeckeAlgebra.duality`, which exchanges `Xᵢ` with `Yᵢ⁻¹`; the scalar
normalization is inverted by this exchange (`duality_upperShear`).

In the cyclic presentation the images of the other coordinates are determined by the crossings,
and their commutativity is the image under duality of the commutativity of the `Y`-elements.

For the elementary automorphisms in the slope construction see I. Cherednik,
*Jones polynomials of torus knots via DAHA*, §2.1.
-/

public section

noncomputable section

namespace TauCeti.DoubleAffineHeckeAlgebra

variable {k : Type*} [CommRing k] (q t : kˣ) (n : ℕ) (c : kˣ) (m l : ℤ)

local notation "H" => DoubleAffineHeckeAlgebra k q t n
local notation "D" => generators q t n
local notation "V" => Units.map (algebraMap k H : k →* H) c * CyclicData.unitY D 0

/-- The lower shear of parameter `m`, with scalar normalization `c`. It fixes the `Y`-elements,
the finite generators and the rotation, and sends `X₀` to `X₀ (c Y₀)ᵐ`. -/
def lowerShear : H ≃ₐ[k] H :=
  (dualityEquiv q t n).trans
    ((AlgEquiv.op (upperShear q t n c⁻¹ m)).trans (dualityEquiv q t n).symm)

/-- The lower shear is the conjugate of an upper shear by duality. -/
theorem lowerShear_apply (x : H) :
    lowerShear q t n c m x = duality q t n (upperShear q t n c⁻¹ m (duality q t n x)) := by
  simp [lowerShear]

/-- Duality carries upper shears to lower shears, inverting the scalar normalization. -/
theorem duality_upperShear (x : H) :
    duality q t n (upperShear q t n c m x) = lowerShear q t n c⁻¹ m (duality q t n x) := by
  rw [lowerShear_apply, inv_inv, duality_duality]

/-- Duality carries lower shears to upper shears, inverting the scalar normalization. -/
theorem duality_lowerShear (x : H) :
    duality q t n (lowerShear q t n c m x) = upperShear q t n c⁻¹ m (duality q t n x) := by
  rw [lowerShear_apply, duality_duality]

/-- Shear parameters add under composition. -/
theorem lowerShear_add :
    lowerShear q t n c (m + l) = lowerShear q t n c m * lowerShear q t n c l := by
  ext x
  simp only [AlgEquiv.mul_apply, lowerShear_apply, duality_duality, upperShear_add]

/-- The zero shear is the identity. -/
@[simp]
theorem lowerShear_zero : lowerShear q t n c 0 = 1 := by
  ext x
  simp only [lowerShear_apply, upperShear_zero, AlgEquiv.one_apply, duality_duality]

/-- Inversion in the automorphism group negates the shear parameter. -/
@[simp]
theorem lowerShear_inv : (lowerShear q t n c m)⁻¹ = lowerShear q t n c (-m) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← lowerShear_add, add_neg_cancel, lowerShear_zero]

/-- The inverse equivalence is the shear with the opposite parameter. -/
@[simp]
theorem lowerShear_symm : (lowerShear q t n c m).symm = lowerShear q t n c (-m) := by
  rw [← AlgEquiv.aut_inv, lowerShear_inv]

/-- Integral powers of the shear scale its parameter. -/
@[simp]
theorem lowerShear_zpow : lowerShear q t n c m ^ l = lowerShear q t n c (l * m) := by
  let f : Multiplicative ℤ →* (H ≃ₐ[k] H) :=
    { toFun := fun a ↦ lowerShear q t n c a.toAdd
      map_one' := lowerShear_zero q t n c
      map_mul' := fun a b ↦ lowerShear_add q t n c a.toAdd b.toAdd }
  simpa [f] using (map_zpow f (Multiplicative.ofAdd m) l).symm

/-- All integral powers of the `Y`-elements are fixed. -/
@[simp]
theorem lowerShear_zpow_unitY (i : Fin (n + 1)) (r : ℤ) :
    lowerShear q t n c m ↑((D).unitY i ^ r) = ↑((D).unitY i ^ r) := by
  rw [lowerShear_apply, duality_zpow_unitY, upperShear_zpow_X, duality_zpow_X, neg_neg]

/-- The shear fixes each `Y`-element. -/
@[simp]
theorem lowerShear_Y (i : Fin (n + 1)) : lowerShear q t n c m ((D).Y i) = (D).Y i := by
  simpa using lowerShear_zpow_unitY q t n c m i 1

/-- The inverse `Y`-elements are fixed. -/
@[simp]
theorem lowerShear_inv_unitY (i : Fin (n + 1)) :
    lowerShear q t n c m ↑((D).unitY i)⁻¹ = ↑((D).unitY i)⁻¹ := by
  simpa only [zpow_neg_one] using lowerShear_zpow_unitY q t n c m i (-1)

/-- The shear fixes every integral power of a `Y`-element scaled by any scalar unit. -/
@[simp]
theorem lowerShear_zpow_algebraMap_mul_unitY (b : kˣ) (i : Fin (n + 1)) (r : ℤ) :
    lowerShear q t n c m ↑((Units.map (algebraMap k H : k →* H) b * (D).unitY i) ^ r) =
      ↑((Units.map (algebraMap k H : k →* H) b * (D).unitY i) ^ r) := by
  apply Units.map_val_zpow
  rw [Units.val_mul, map_mul, Units.coe_map, MonoidHom.coe_ofClass, AlgEquiv.commutes,
    CyclicData.val_unitY, lowerShear_Y]

/-- The shear fixes the inverse of a power, the simp normal form of the factor in
`lowerShear_inv_X_zero`. -/
@[simp]
theorem lowerShear_inv_zpow_algebraMap_mul_unitY (b : kˣ) (i : Fin (n + 1)) (r : ℤ) :
    lowerShear q t n c m ↑((Units.map (algebraMap k H : k →* H) b * (D).unitY i) ^ r)⁻¹ =
      ↑((Units.map (algebraMap k H : k →* H) b * (D).unitY i) ^ r)⁻¹ := by
  simpa only [zpow_neg] using lowerShear_zpow_algebraMap_mul_unitY q t n c m b i (-r)

/-- All integral powers of the finite generators are fixed. -/
@[simp]
theorem lowerShear_zpow_T (i : Fin n) (r : ℤ) :
    lowerShear q t n c m ↑((D).T i ^ r) = ↑((D).T i ^ r) := by
  rw [lowerShear_apply, duality_zpow_T, upperShear_zpow_T, duality_zpow_T]

/-- The shear fixes the finite generators in the normalization `(T - t)(T + 1) = 0`. -/
@[simp]
theorem lowerShear_T (i : Fin n) : lowerShear q t n c m ((D).T i) = (D).T i := by
  simpa using lowerShear_zpow_T q t n c m i 1

/-- The inverse finite generators are fixed. -/
@[simp]
theorem lowerShear_inv_T (i : Fin n) :
    lowerShear q t n c m ↑((D).T i)⁻¹ = ↑((D).T i)⁻¹ := by
  simpa only [zpow_neg_one] using lowerShear_zpow_T q t n c m i (-1)

/-- The shear fixes the rotation. -/
@[simp]
theorem lowerShear_π : lowerShear q t n c m (D).π = (D).π := by
  have h : upperShear q t n c⁻¹ m ↑(D).dualRotation = ↑(D).dualRotation := by
    rw [CyclicData.dualRotation_eq_mul_X_zero, ← List.map_reverse]
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, map_mul, AlgEquiv.commutes,
      Units.val_list_prod_map, map_list_prod, List.map_map, Function.comp_def, upperShear_T,
      upperShear_X]
  rw [lowerShear_apply, duality_π, h, duality_dualRotation]

/-- All integral powers of the rotation are fixed. -/
@[simp]
theorem lowerShear_zpow_π (r : ℤ) : lowerShear q t n c m ↑((D).π ^ r) = ↑((D).π ^ r) :=
  Units.map_val_zpow (lowerShear_π q t n c m) r

/-- The inverse rotation is fixed. -/
@[simp]
theorem lowerShear_inv_π : lowerShear q t n c m ↑(D).π⁻¹ = ↑(D).π⁻¹ := by
  simpa only [zpow_neg_one] using lowerShear_zpow_π q t n c m (-1)

/-- The first coordinate picks up a right factor. -/
@[simp]
theorem lowerShear_X_zero : lowerShear q t n c m ((D).X 0) = (D).X 0 * (↑(V ^ m) : H) := by
  have hV : duality q t n ↑(Units.map (algebraMap k H : k →* H) c⁻¹ * (D).X 0) = ↑(V)⁻¹ := by
    simp [← map_inv]
  have h := upperShear_zpow_unitY_zero q t n c⁻¹ m (-1)
  rw [zpow_neg_one, zpow_neg_one, mul_inv_rev, ← zpow_neg] at h
  rw [lowerShear_apply, duality_X, h, Units.val_mul, duality_mul, duality_inv_unitY,
    duality_val_zpow q t n hV, inv_zpow', neg_neg]

/-- Integral powers of the first coordinate go to powers of its image. -/
@[simp]
theorem lowerShear_zpow_X_zero (r : ℤ) :
    lowerShear q t n c m ↑((D).X 0 ^ r) = ↑(((D).X 0 * V ^ m) ^ r) := by
  apply Units.map_val_zpow
  rw [Units.val_mul, lowerShear_X_zero]

/-- The inverse of the first coordinate picks up a left factor. -/
@[simp]
theorem lowerShear_inv_X_zero :
    lowerShear q t n c m ↑((D).X 0)⁻¹ = (↑(V ^ (-m)) : H) * ↑((D).X 0)⁻¹ := by
  simpa only [zpow_neg, zpow_one, mul_inv_rev, Units.val_mul] using
    lowerShear_zpow_X_zero q t n c m (-1)

/-- The lower shear fixes the whole subalgebra generated by the `Y`-elements and finite
crossings. In particular it fixes symmetric Laurent polynomials in the `Y`-elements and their
products with finite Hecke symmetrizers. -/
theorem lowerShear_eq_self_of_mem_adjoin {x : H}
    (hx : x ∈ Algebra.adjoin k
      (Set.range (fun p : Fin (n + 1) × ℤ ↦ (↑((D).unitY p.1 ^ p.2) : H)) ∪
       Set.range (fun p : Fin n × ℤ ↦ (↑((D).T p.1 ^ p.2) : H)))) :
    lowerShear q t n c m x = x := by
  refine (AlgHom.eqOn_adjoin_iff (φ := (lowerShear q t n c m).toAlgHom)
    (ψ := AlgHom.id k H)).mpr ?_ hx
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩) <;> simp

end TauCeti.DoubleAffineHeckeAlgebra
