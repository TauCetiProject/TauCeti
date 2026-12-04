/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.CoveringRadius
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.HyperbolicPlane
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Transvection
import TauCeti.LinearAlgebra.QuadraticForm.LightCone

/-!
# The Enriques lattice `U ⊕ E₈(-1)` and its positive-cone decomposition

The numerical lattice `Num(Y)` of an Enriques surface `Y` over an algebraically closed field is
isometric to the even unimodular lattice `U ⊕ E₈(-1)` of signature `(1, 9)`: the orthogonal sum
of the hyperbolic plane `U`, with Gram matrix `!![0, 1; 1, 0]`, and the `E₈` root lattice with
its form negated. This file defines that lattice,
`TauCeti.IntegralLattice.enriquesNumericalLattice`, on the ambient space `ℚ² × ℚ⁸`, and proves
Lang's decomposition of positive-square classes.

**Theorem** (Lang). Let `h` and `d` be vectors of `U ⊕ E₈(-1)` with `h² > 0`, `d² > 0` and
`d · h > 0`. Then `d = d₁ + d₂` with `d₁, d₂` nonzero, `dᵢ² ≥ 0` and `dᵢ · h > 0`.

So every class in the positive cone through `h` is a sum of two nonzero classes of its closure.
This is the lattice-theoretic input to the reducibility of effective divisors of positive square on
an Enriques surface.

## Proof

Write a vector as `x = (p, q, u)` with `(p, q)` its hyperbolic coordinates and `u ∈ E₈`, so that
`x² = 2pq - ⟨u, u⟩`. The proof finds an isotropic lattice vector `x` with `0 < x · d ≤ d² / 2`;
then `d₁ = x` and `d₂ = d - x` work, since `(d - x)² = d² - 2 x · d ≥ 0`.

* **Descent.** Pairing with the isotropic vector `e = (1, 0, 0)` reads off `q`. If `2q ≤ d²`, take
  `x = e`. Otherwise use that the covering radius of `E₈` is at most one to choose `w ∈ E₈` with
  `⟨u - q w, u - q w⟩ ≤ q²`. The lattice isometry
  `(p, q, u) ↦ (q, p + q ⟨w, w⟩ / 2 - ⟨u, w⟩, u - q w)`, an Eichler transvection followed by the
  swap of `U`, sends `d` to a vector whose `q`-coordinate `q'` satisfies
  `2 q q' = d² + ⟨u - q w, u - q w⟩`. As `d²` is even and `2q > d²`, this gives `0 < q' < q`, and
  one concludes by induction on `q`.
* **Light cone.** The form is nonpositive on the hyperplane `p + q = 0`, so its positive index is
  one and the lattice has signature `(1, 0, 9)`. By the light-cone lemma
  `QuadraticForm.sign_polar_eq_sign_polar`, for a nonzero `x` with `x² ≥ 0` the sign of `x · y` is
  the same for all `y` in one component of the positive cone; applied to `y = d` and `y = h`, the
  positivity of `d₁ · d` and `d₂ · d` gives that of `d₁ · h` and `d₂ · h`.

## Main definitions

* `TauCeti.IntegralLattice.enriquesNumericalLattice`: the lattice `U ⊕ E₈(-1)` on `ℚ² × ℚ⁸`.
* `TauCeti.IntegralLattice.enriquesHyperbolicVector`: the isotropic basis vectors `e`, `f` of `U`.

## Main results

* `TauCeti.IntegralLattice.enriquesNumericalLattice_form_apply`: the form in coordinates,
  `x · y = x₀ y₁ + x₁ y₀ - ⟨x_{E₈}, y_{E₈}⟩`.
* `TauCeti.IntegralLattice.mem_enriquesNumericalLattice_carrier_iff`: the carrier is `ℤ² × E₈`.
* `TauCeti.IntegralLattice.integralForm_enriquesHyperbolicVector`: `e² = f² = 0` and `e · f = 1`.
* `TauCeti.IntegralLattice.isEven_enriquesNumericalLattice`,
  `TauCeti.IntegralLattice.isUnimodular_enriquesNumericalLattice`,
  `TauCeti.IntegralLattice.signature_enriquesNumericalLattice`: the lattice is even, unimodular and
  of signature `(1, 0, 9)`.
* `TauCeti.IntegralLattice.exists_eq_add_enriquesNumericalLattice`: **Lang's positive-cone
  decomposition**.

## References

* W. E. Lang, *On Enriques surfaces in characteristic p. I*, Math. Ann. 265 (1983), 45–65,
  Theorem 4.2.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §8.1 (the
  covering radius of `E₈`).
-/

public section

namespace TauCeti.IntegralLattice

/-- **The Enriques lattice `U ⊕ E₈(-1)`**: the orthogonal sum of the hyperbolic plane and the
`E₈` root lattice with its form negated, on the ambient space `ℚ² × ℚ⁸`. It is even and
unimodular; the numerical lattice of an Enriques surface is isometric to it. -/
noncomputable def enriquesNumericalLattice : IntegralLattice ((Fin 2 → ℚ) × (Fin 8 → ℚ)) :=
  hyperbolicPlane.orthogonalSum (-typeE₈RootLattice)

/-- `U ⊕ E₈(-1)` is the orthogonal sum of the hyperbolic plane and the negated `E₈` lattice. -/
theorem enriquesNumericalLattice_def :
    enriquesNumericalLattice = hyperbolicPlane.orthogonalSum (-typeE₈RootLattice) :=
  (rfl)

/-- The form of `U ⊕ E₈(-1)` in coordinates: the hyperbolic pairing of the first two coordinates
minus the `E₈` pairing of the last eight. -/
@[simp]
theorem enriquesNumericalLattice_form_apply (x y : (Fin 2 → ℚ) × (Fin 8 → ℚ)) :
    enriquesNumericalLattice.form x y =
      x.1 0 * y.1 1 + x.1 1 * y.1 0 - typeE₈RootLattice.form x.2 y.2 := by
  rw [enriquesNumericalLattice, orthogonalSum_form, LinearMap.BilinForm.prod_apply, neg_form,
    hyperbolicPlane_form_apply, LinearMap.neg_apply, LinearMap.neg_apply, sub_eq_add_neg]

/-- The carrier of `U ⊕ E₈(-1)` is `ℤ² × E₈`. -/
@[simp]
theorem mem_enriquesNumericalLattice_carrier_iff (x : (Fin 2 → ℚ) × (Fin 8 → ℚ)) :
    x ∈ enriquesNumericalLattice.carrier ↔
      (∀ i, ∃ z : ℤ, (z : ℚ) = x.1 i) ∧ x.2 ∈ typeE₈RootLattice.carrier := by
  rw [enriquesNumericalLattice, orthogonalSum_carrier, Submodule.mem_prod, neg_carrier,
    mem_hyperbolicPlane_carrier_iff]

/-- The lattice `U ⊕ E₈(-1)` is even. -/
theorem isEven_enriquesNumericalLattice : enriquesNumericalLattice.IsEven := by
  rw [enriquesNumericalLattice, isEven_orthogonalSum_iff, isEven_neg_iff]
  exact ⟨isEven_hyperbolicPlane, isEven_typeE₈RootLattice⟩

/-- The lattice `U ⊕ E₈(-1)` is unimodular. -/
theorem isUnimodular_enriquesNumericalLattice : enriquesNumericalLattice.IsUnimodular := by
  rw [enriquesNumericalLattice, isUnimodular_orthogonalSum_iff, isUnimodular_neg_iff]
  exact ⟨isUnimodular_hyperbolicPlane, isUnimodular_typeE₈RootLattice⟩

/-! ## The signature and the light cone -/

/-- The lattice `U ⊕ E₈(-1)` has signature `(1, 0, 9)`. -/
theorem signature_enriquesNumericalLattice : enriquesNumericalLattice.signature = (1, 0, 9) := by
  have hdim : Module.finrank ℚ ((Fin 2 → ℚ) × (Fin 8 → ℚ)) = 10 := by
    simp [Module.finrank_prod]
  -- The form is nonpositive on the hyperplane `x₀ + x₁ = 0`, so `n₊ ≤ 1`.
  let φ : ((Fin 2 → ℚ) × (Fin 8 → ℚ)) →ₗ[ℚ] ℚ :=
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0 + LinearMap.proj 1) ∘ₗ
      LinearMap.fst ℚ _ _
  have hker : Module.finrank ℚ (LinearMap.ker φ) = 9 := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 fun c ↦ ⟨(![c, 0], 0), by simp [φ]⟩, finrank_top,
      Module.finrank_self, hdim] at h
    omega
  have hle := QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (Q := enriquesNumericalLattice.form.toQuadraticMap) (V := LinearMap.ker φ) fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx
      simp only [φ, LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
        LinearMap.add_apply, LinearMap.proj_apply] at hx
      rw [LinearMap.BilinMap.toQuadraticMap_apply, enriquesNumericalLattice_form_apply,
        show x.1 1 = -x.1 0 by linarith]
      nlinarith [(isPosSemidef_iff _).1 isPosDef_typeE₈RootLattice.isPosSemidef x.2,
        sq_nonneg (x.1 0)]
  rw [hker, hdim] at hle
  have hle' : enriquesNumericalLattice.sigPos ≤ 1 := Nat.le_of_add_le_add_right hle
  -- The vector `(1, 1, 0)` has norm `2`, so `n₊ ≥ 1`.
  have hpos : enriquesNumericalLattice.sigPos ≠ 0 := by
    rw [Ne, ← isNegSemidef_iff_sigPos_eq_zero, isNegSemidef_iff]
    intro h
    have := h (![1, 1], 0)
    norm_num at this
  -- The form is nondegenerate, so `n₀ = 0`.
  have hnull : enriquesNumericalLattice.sigNull = 0 :=
    Nat.eq_zero_of_not_pos fun h ↦ (isDegenerate_iff_not_nondegenerate _).1
      ((isDegenerate_iff_sigNull_pos _).2 h) isUnimodular_enriquesNumericalLattice.nondegenerate
  have hsum := signature_sum_eq_finrank enriquesNumericalLattice
  rw [hdim] at hsum
  simp only [signature, Prod.mk.injEq]
  omega

/-- **The light-cone lemma.** If `h` and `z` have positive square and `z · h > 0`, then every
nonzero `x` of nonnegative square with `x · z > 0` also has `x · h > 0`. -/
private theorem form_pos_of_form_pos {x z h : (Fin 2 → ℚ) × (Fin 8 → ℚ)}
    (hh : 0 < enriquesNumericalLattice.form h h)
    (hx : 0 ≤ enriquesNumericalLattice.form x x) (hx' : x ≠ 0)
    (hz : 0 < enriquesNumericalLattice.form z z) (hxz : 0 < enriquesNumericalLattice.form x z)
    (hzh : 0 < enriquesNumericalLattice.form z h) : 0 < enriquesNumericalLattice.form x h := by
  have hpolar (a b : (Fin 2 → ℚ) × (Fin 8 → ℚ)) :
      QuadraticMap.polar enriquesNumericalLattice.form.toQuadraticMap a b =
        2 * enriquesNumericalLattice.form a b := by
    rw [LinearMap.BilinMap.polar_toQuadraticMap, enriquesNumericalLattice.isSymm.eq b a]
    ring
  have hsig : enriquesNumericalLattice.sigPos ≤ 1 :=
    (congrArg Prod.fst signature_enriquesNumericalLattice).le
  have hsign := QuadraticForm.sign_polar_eq_sign_polar (x := x) (y := z) (z := h)
    ((LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff enriquesNumericalLattice.isSymm).2
      isUnimodular_enriquesNumericalLattice.nondegenerate) hsig
    (by rwa [LinearMap.BilinMap.toQuadraticMap_apply]) hx'
    (by rwa [LinearMap.BilinMap.toQuadraticMap_apply])
    (by rwa [LinearMap.BilinMap.toQuadraticMap_apply]) (by rw [hpolar]; linarith)
  rw [hpolar, hpolar, sign_pos (by linarith), eq_comm, sign_eq_one_iff] at hsign
  linarith

private theorem form_neg_neg (x y : (Fin 2 → ℚ) × (Fin 8 → ℚ)) :
    enriquesNumericalLattice.form (-x) (-y) = enriquesNumericalLattice.form x y := by
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

/-! ## The isotropic basis of `U` -/

/-- The isotropic basis vectors `e = (1, 0, 0)` and `f = (0, 1, 0)` of the hyperbolic plane `U`
inside `U ⊕ E₈(-1)`, indexed by `Fin 2`. -/
noncomputable def enriquesHyperbolicVector (i : Fin 2) : enriquesNumericalLattice :=
  orthogonalSumInl _ _ (hyperbolicPlaneBasis i)

/-- In coordinates, `e = (1, 0, 0)` and `f = (0, 1, 0)`. -/
@[simp]
theorem coe_enriquesHyperbolicVector (i : Fin 2) :
    (enriquesHyperbolicVector i : (Fin 2 → ℚ) × (Fin 8 → ℚ)) = (Pi.single i 1, 0) := by
  rw [enriquesHyperbolicVector, orthogonalSumInl_apply, coe_hyperbolicPlaneBasis]

/-- The basis vectors `e` and `f` of `U` are isotropic and `e · f = 1`. -/
@[simp]
theorem integralForm_enriquesHyperbolicVector (i j : Fin 2) :
    enriquesNumericalLattice.integralForm (enriquesHyperbolicVector i)
      (enriquesHyperbolicVector j) = if i = j then 0 else 1 := by
  apply Int.cast_injective (α := ℚ)
  rw [integralForm_cast, coe_enriquesHyperbolicVector, coe_enriquesHyperbolicVector,
    enriquesNumericalLattice_form_apply]
  fin_cases i <;> fin_cases j <;> simp

/-! ## The descent -/

private theorem integralNorm_enriquesHyperbolicVector_zero :
    enriquesNumericalLattice.integralNorm (enriquesHyperbolicVector 0) = 0 := by
  simp [integralNorm_apply]

/-- The swap `(p, q, u) ↦ (q, p, u)` of `U`, as an isometry of `U ⊕ E₈(-1)`. -/
private noncomputable def hyperbolicSwap :
    Isometry enriquesNumericalLattice enriquesNumericalLattice :=
  hyperbolicPlaneSwap.orthogonalSum (Isometry.refl _)

private theorem hyperbolicSwap_apply (x : (Fin 2 → ℚ) × (Fin 8 → ℚ)) :
    hyperbolicSwap x = (![x.1 1, x.1 0], x.2) :=
  (Isometry.orthogonalSum_apply _ _ x).trans
    (by rw [hyperbolicPlaneSwap_apply, Isometry.refl_apply])

/-- The isometry `(p, q, u) ↦ (q, p + q ⟨w, w⟩ / 2 - ⟨u, w⟩, u - q w)` of `U ⊕ E₈(-1)`: the
Eichler transvection along `e` with parameter `(0, -w)`, followed by the swap of `U`. -/
private noncomputable def eichlerIsometry (w : typeE₈RootLattice) :
    Isometry enriquesNumericalLattice enriquesNumericalLattice :=
  (eichlerTransvection integralNorm_enriquesHyperbolicVector_zero
    ⟨⟨(0, -(w : Fin 8 → ℚ)), by simp⟩, mem_evenOrthogonal_iff.2
      ⟨by rw [← Int.cast_inj (α := ℚ), integralForm_cast]; simp,
        (even_integralNorm_iff _ _).2
          (isEven_enriquesNumericalLattice.exists_norm_eq_two_mul _)⟩⟩).trans hyperbolicSwap

/-- The `q`-coordinate of the image: `2 q q' = d² + ⟨u - q w, u - q w⟩`. -/
private theorem two_mul_mul_eichlerIsometry_one (w : typeE₈RootLattice)
    (x : (Fin 2 → ℚ) × (Fin 8 → ℚ)) :
    2 * x.1 1 * (eichlerIsometry w x).1 1 = enriquesNumericalLattice.form x x +
      typeE₈RootLattice.form (x.2 - x.1 1 • w) (x.2 - x.1 1 • w) := by
  rw [eichlerIsometry, Isometry.trans_apply, hyperbolicSwap_apply, eichlerTransvection_apply]
  simp only [coe_enriquesHyperbolicVector, enriquesNumericalLattice_form_apply, Fin.isValue,
    Nat.succ_eq_add_one, Nat.reduceAdd, ne_eq, one_ne_zero, not_false_eq_true,
    Pi.single_eq_of_ne, mul_zero, Pi.single_eq_same, mul_one, zero_add, map_zero, sub_zero,
    Prod.smul_mk, smul_zero, smul_neg, Pi.zero_apply, add_zero, map_neg, sub_neg_eq_add,
    LinearMap.neg_apply, coe_form_apply, neg_neg, zero_sub, Prod.fst_sub, Prod.fst_add,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [typeE₈RootLattice.isSymm.eq (w : Fin 8 → ℚ) x.2]
  ring

/-- One step of the descent: if `d` has `q`-coordinate `b > 0` and `d² < 2b`, then for a suitable
`w ∈ E₈` the image `eichlerIsometry w d` has `q`-coordinate strictly between `0` and `b`. -/
private theorem exists_eichlerIsometry_one_lt {d : (Fin 2 → ℚ) × (Fin 8 → ℚ)}
    (hd : d ∈ enriquesNumericalLattice.carrier) (hdd : 0 < enriquesNumericalLattice.form d d)
    {b : ℕ} (hb : d.1 1 = b) (hb0 : (0 : ℚ) < b) (hle : enriquesNumericalLattice.form d d < 2 * b) :
    ∃ w : typeE₈RootLattice,
      0 < (eichlerIsometry w d).1 1 ∧ (eichlerIsometry w d).1 1 < b := by
  obtain ⟨m, hm⟩ := isEven_enriquesNumericalLattice.exists_norm_eq_two_mul ⟨d, hd⟩
  rw [norm_apply] at hm
  -- Choose `w ∈ E₈` with `⟨u - b w, u - b w⟩ ≤ b²`.
  obtain ⟨w, hw, hwle⟩ := exists_norm_sub_le_one_typeE₈RootLattice ((b : ℚ)⁻¹ • d.2)
  rw [norm_apply] at hwle
  have hE : typeE₈RootLattice.form (d.2 - (b : ℚ) • w) (d.2 - (b : ℚ) • w) ≤ (b : ℚ) ^ 2 := by
    have h : d.2 - (b : ℚ) • w = (b : ℚ) • ((b : ℚ)⁻¹ • d.2 - w) := by
      rw [smul_sub, smul_inv_smul₀ hb0.ne']
    rw [h]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hwle (sq_nonneg (b : ℚ))]
  have hkey := two_mul_mul_eichlerIsometry_one ⟨w, hw⟩ d
  rw [hb] at hkey
  have hE0 :=
    (isPosSemidef_iff _).1 isPosDef_typeE₈RootLattice.isPosSemidef (d.2 - (b : ℚ) • w)
  -- `2 b q' = d² + ⟨u - b w, u - b w⟩ ∈ (0, 2m + b²]`, and `2m < b²` since `m < b`.
  have hmb : (m : ℚ) + 1 ≤ b := by
    have : m < (b : ℤ) := by exact_mod_cast (show (m : ℚ) < b by linarith)
    exact_mod_cast this
  exact ⟨⟨w, hw⟩, by nlinarith, by nlinarith⟩

/-- The descent, by induction on the `q`-coordinate `b` of `d`. -/
private theorem exists_isotropic_of_eq_natCast (b : ℕ) :
    ∀ d ∈ enriquesNumericalLattice.carrier, 0 < enriquesNumericalLattice.form d d →
      d.1 1 = b → ∃ x ∈ enriquesNumericalLattice.carrier,
        enriquesNumericalLattice.form x x = 0 ∧ 0 < enriquesNumericalLattice.form x d ∧
          2 * enriquesNumericalLattice.form x d ≤ enriquesNumericalLattice.form d d := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro d hd hdd hb
  have hb0 : (0 : ℚ) < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · rw [enriquesNumericalLattice_form_apply, hb, Nat.cast_zero] at hdd
      linarith [(isPosSemidef_iff _).1 isPosDef_typeE₈RootLattice.isPosSemidef d.2]
    · exact_mod_cast h
  have hed : enriquesNumericalLattice.form (enriquesHyperbolicVector 0) d = b := by
    simp [hb]
  by_cases hle : 2 * (b : ℚ) ≤ enriquesNumericalLattice.form d d
  · refine ⟨enriquesHyperbolicVector 0, (enriquesHyperbolicVector 0).property, ?_, hed ▸ hb0,
      hed ▸ hle⟩
    simp
  obtain ⟨w, hpos, hlt⟩ := exists_eichlerIsometry_one_lt hd hdd hb hb0 (not_le.1 hle)
  -- Apply the induction hypothesis to `d' = eichlerIsometry w d` and pull the result back.
  set φ := eichlerIsometry w
  have hφd : φ d ∈ enriquesNumericalLattice.carrier := (φ.apply_mem_carrier_iff d).2 hd
  have hd'd' := φ.map_app d d
  obtain ⟨z, hz⟩ := ((mem_enriquesNumericalLattice_carrier_iff _).1 hφd).1 1
  have hz0 : 0 ≤ z := by exact_mod_cast (hz ▸ hpos).le
  have hzb : z.toNat < b := by
    have : z < (b : ℤ) := by exact_mod_cast (hz ▸ hlt)
    omega
  obtain ⟨x', hx', hx'x', hx'd', hx'le⟩ := ih z.toNat hzb _ hφd
    (hd'd' ▸ hdd) (by rw [← hz]; exact_mod_cast (Int.toNat_of_nonneg hz0).symm)
  have hpair : enriquesNumericalLattice.form (φ.symm x') d =
      enriquesNumericalLattice.form x' (φ d) := by
    rw [← φ.map_app, φ.apply_symm_apply]
  refine ⟨φ.symm x', (φ.symm.apply_mem_carrier_iff x').2 hx', ?_, hpair ▸ hx'd', ?_⟩
  · rw [← φ.map_app, φ.apply_symm_apply, hx'x']
  · rw [hpair, ← hd'd']
    exact hx'le

/-- Every lattice vector `d` of positive square pairs with some isotropic lattice vector `x` with
`0 < x · d ≤ d² / 2`. -/
private theorem exists_isotropic_of_form_self_pos {d : (Fin 2 → ℚ) × (Fin 8 → ℚ)}
    (hd : d ∈ enriquesNumericalLattice.carrier) (hdd : 0 < enriquesNumericalLattice.form d d) :
    ∃ x ∈ enriquesNumericalLattice.carrier,
      enriquesNumericalLattice.form x x = 0 ∧ 0 < enriquesNumericalLattice.form x d ∧
        2 * enriquesNumericalLattice.form x d ≤ enriquesNumericalLattice.form d d := by
  obtain ⟨z, hz⟩ := ((mem_enriquesNumericalLattice_carrier_iff _).1 hd).1 1
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · have hdd' : 0 < enriquesNumericalLattice.form (-d) (-d) := by rwa [form_neg_neg]
    obtain ⟨x, hx, hxx, hxd, hle⟩ := exists_isotropic_of_eq_natCast (-z).toNat (-d)
      (Submodule.neg_mem _ hd) hdd' (by
        rw [Prod.fst_neg, Pi.neg_apply, ← hz]
        have : (((-z).toNat : ℤ) : ℚ) = ((-z : ℤ) : ℚ) := by
          rw [Int.toNat_of_nonneg (by omega)]
        exact_mod_cast this.symm)
    refine ⟨-x, Submodule.neg_mem _ hx, by rw [form_neg_neg, hxx], ?_, ?_⟩
    · simpa only [map_neg, LinearMap.neg_apply] using hxd
    · rw [form_neg_neg] at hle
      simpa only [map_neg, LinearMap.neg_apply] using hle
  · exfalso
    have := (isPosSemidef_iff _).1 isPosDef_typeE₈RootLattice.isPosSemidef d.2
    rw [enriquesNumericalLattice_form_apply, ← hz] at hdd
    simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hdd
    linarith
  · exact exists_isotropic_of_eq_natCast z.toNat d hd hdd (by
      rw [← hz]
      exact_mod_cast (Int.toNat_of_nonneg hpos.le).symm)

/-! ## Lang's decomposition -/

/-- **Lang's positive-cone decomposition in `U ⊕ E₈(-1)`.** If `h` and `d` have positive square and
`d · h > 0`, then `d = d₁ + d₂` with `d₁` and `d₂` nonzero, of nonnegative square, and pairing
positively with `h`: both summands lie in the closure of the positive cone of `h`. -/
theorem exists_eq_add_enriquesNumericalLattice (h d : enriquesNumericalLattice)
    (hh : 0 < enriquesNumericalLattice.integralForm h h)
    (hd : 0 < enriquesNumericalLattice.integralForm d d)
    (hdh : 0 < enriquesNumericalLattice.integralForm d h) :
    ∃ d₁ d₂ : enriquesNumericalLattice,
      d = d₁ + d₂ ∧ d₁ ≠ 0 ∧ d₂ ≠ 0 ∧
      0 ≤ enriquesNumericalLattice.integralForm d₁ d₁ ∧
      0 ≤ enriquesNumericalLattice.integralForm d₂ d₂ ∧
      0 < enriquesNumericalLattice.integralForm d₁ h ∧
      0 < enriquesNumericalLattice.integralForm d₂ h := by
  have hpos (a b : enriquesNumericalLattice) :
      0 < enriquesNumericalLattice.integralForm a b ↔ 0 < enriquesNumericalLattice.form a b := by
    rw [← integralForm_cast]
    norm_cast
  have hnonneg (a b : enriquesNumericalLattice) :
      0 ≤ enriquesNumericalLattice.integralForm a b ↔ 0 ≤ enriquesNumericalLattice.form a b := by
    rw [← integralForm_cast]
    norm_cast
  rw [hpos] at hh hd hdh
  obtain ⟨x, hx, hxx, hxd, hle⟩ := exists_isotropic_of_form_self_pos d.property hd
  have hsymm : enriquesNumericalLattice.form (d : (Fin 2 → ℚ) × (Fin 8 → ℚ)) x =
      enriquesNumericalLattice.form x d := by
    simpa using enriquesNumericalLattice.isSymm.eq (d : (Fin 2 → ℚ) × (Fin 8 → ℚ)) x
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxd
  have hdx : (d : (Fin 2 → ℚ) × (Fin 8 → ℚ)) - x ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0] at hd
    exact hd.ne' hxx
  have hdxdx : enriquesNumericalLattice.form (d - x) (d - x) =
      enriquesNumericalLattice.form d d - 2 * enriquesNumericalLattice.form x d := by
    simp only [map_sub, LinearMap.sub_apply, hsymm, hxx]
    ring
  have hdxd : enriquesNumericalLattice.form (d - x) d =
      enriquesNumericalLattice.form d d - enriquesNumericalLattice.form x d := by
    simp only [map_sub, LinearMap.sub_apply]
  refine ⟨⟨x, hx⟩, d - ⟨x, hx⟩, (add_sub_cancel _ d).symm,
    fun h0 ↦ hx0 (congrArg Subtype.val h0), fun h0 ↦ hdx (congrArg Subtype.val h0),
    (hnonneg _ _).2 hxx.ge, (hnonneg _ _).2 ?_, (hpos _ _).2 ?_, (hpos _ _).2 ?_⟩
  · simp only [Submodule.coe_sub]
    rw [hdxdx]
    linarith
  · exact form_pos_of_form_pos hh hxx.ge hx0 hd hxd hdh
  · simp only [Submodule.coe_sub]
    exact form_pos_of_form_pos hh (by rw [hdxdx]; linarith) hdx hd (by rw [hdxd]; linarith) hdh

end TauCeti.IntegralLattice
