/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import TauCeti.AlgebraicGeometry.AffineSpace.PolynomialGraph.MarkedComponent

/-!
# Example: the mark chooses the branch

Let `k` be a field in which `2 ≠ 0`, for instance `𝔽_3`. The chart
`π : V = Spec k[x, z, z⁻¹] ⟶ 𝔸² = Spec k[X₀, X₁]`, `(x, z) ↦ (x, z² - 1 - 2x)`, is étale, because
its Jacobian determinant `2z` is a unit, and `V` is integral. The `k`-point `y = (0, 1)` of `V` lies
over the origin. Pulling back the Kronecker graph `a_2 : 𝔸¹ ⟶ 𝔸²`, `T ↦ (T, T²)`, along `π` gives
the fibre product `W = V ×_{𝔸²} 𝔸¹`, cut out by `T² = z² - 1 - 2T`, that is `z² = (T + 1)²`. As
`z` and `2` are units, the global function `e = (z + T + 1) / 2z` of `W` is idempotent: it is `1` on
the branch `z = T + 1` and `0` on the branch `z = -(T + 1)`. So `W` is disconnected although `V` is
integral, and the marked component through `(y, 0)` (`AlgebraicGeometry.Scheme.Hom.markedComponent`)
does not contain the point `((0, -1), 0)` of the other branch. This is why the marked étale curve
through `y` is the connected component of `W` through the mark, rather than all of `W`.

`V` is the spectrum of the standard étale `k[X₀, X₁]`-algebra of the pair `f = Z² - (X₁ + 2X₀ + 1)`,
`g = 2Z` (`pair`), so the chart is étale by Mathlib's `StandardEtalePair`. Eliminating `X₁`, this
algebra embeds in the domain `k[x, z][1/2z]`, which gives integrality. The fibre product is the
spectrum of a tensor product by `AlgebraicGeometry.pullbackSpecIso`, and `e` is an element of it.

## Main results

* `TauCeti.AlgebraicGeometry.MarkedComponentExample.etale_chart`: the chart is étale.
* `TauCeti.AlgebraicGeometry.MarkedComponentExample.isDomain_ring`: its coordinate ring is a
  domain when `2 ≠ 0` in the domain `k`, so `V` is integral.
* `TauCeti.AlgebraicGeometry.MarkedComponentExample.point_comp_chart`: the points `(0, ±1)` of `V`
  lie over the origin.
* `TauCeti.AlgebraicGeometry.MarkedComponentExample.otherBranchPoint_notMem_markedComponent`: the
  point `((0, -1), 0)` of `W` is not in the marked component through `((0, 1), 0)`.
* `TauCeti.AlgebraicGeometry.MarkedComponentExample.not_connectedSpace_pullback`: `W` is not
  connected, over every field.
-/

public section

noncomputable section

open CategoryTheory Limits TensorProduct _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.MarkedComponentExample

section CommRing

variable {k : Type u} [CommRing k]

/-- The standard étale pair `f = Z² - (X₁ + 2X₀ + 1)`, `g = 2Z` over `k[X₀, X₁]`. Its algebra
`k[X₀, X₁][Z][1/g]/(f)` is the coordinate ring of `V`, with `x = X₀` and `z = Z`, mapping to the
plane by `(x, z) ↦ (x, z² - 1 - 2x)`. -/
def pair : StandardEtalePair (MvPolynomial (Fin 2) k) where
  f := Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X 1 + 2 * MvPolynomial.X 0 + 1)
  monic_f := Polynomial.monic_X_pow_sub_C _ two_ne_zero
  g := 2 * Polynomial.X
  cond := ⟨1, 0, 1, by simp; ring⟩

/-- The monic polynomial of `pair`. -/
theorem pair_f : (pair (k := k)).f =
    Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X 1 + 2 * MvPolynomial.X 0 + 1) :=
  (rfl)

/-- The localizing polynomial of `pair`. -/
theorem pair_g : (pair (k := k)).g = 2 * Polynomial.X :=
  (rfl)

/-- The chart `π : V ⟶ 𝔸²`, `(x, z) ↦ (x, z² - 1 - 2x)`. -/
abbrev chart : Spec (.of (pair (k := k)).Ring) ⟶ Spec (.of (MvPolynomial (Fin 2) k)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k) (pair (k := k)).Ring))

/-- The chart is étale: its algebra is standard étale over `k[X₀, X₁]`. -/
instance etale_chart : Etale (chart (k := k)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr inferInstance

/-- On `V`, `z² = X₁ + 2X₀ + 1`. -/
theorem X_sq : (pair (k := k)).X ^ 2 =
    algebraMap _ _ (MvPolynomial.X 1 + 2 * MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) k) := by
  have h := (pair (k := k)).hasMap_X.1
  rw [pair_f] at h
  simpa [sub_eq_zero] using h

/-- On `V`, `2z` is a unit. -/
theorem isUnit_two_mul_X : IsUnit (2 * (pair (k := k)).X) := by
  have h := (pair (k := k)).hasMap_X.2
  rwa [pair_g, map_mul, map_ofNat, Polynomial.aeval_X] at h

section IsDomain

/-- The ring `k[x, z][1/2z]`, isomorphic to the coordinate ring of the chart. -/
private abbrev L (k : Type u) [CommRing k] :=
  Localization.Away (Polynomial.C (Polynomial.C 2) * Polynomial.X : Polynomial (Polynomial k))

/-- The coordinate `x` of `L`. -/
private abbrev xL : L k := algebraMap (Polynomial (Polynomial k)) (L k) (Polynomial.C Polynomial.X)

/-- The coordinate `z` of `L`. -/
private abbrev zL : L k := algebraMap (Polynomial (Polynomial k)) (L k) Polynomial.X

/-- The chart `(x, z) ↦ (x, z² - 2x - 1)` on `L`. -/
private def φL : MvPolynomial (Fin 2) k →+* L k :=
  MvPolynomial.eval₂Hom ((algebraMap (Polynomial (Polynomial k)) (L k)).comp
    (Polynomial.C.comp Polynomial.C))
    ![xL, zL ^ 2 - 2 * xL - 1]

private theorem hasMap_zL :
    letI : Algebra (MvPolynomial (Fin 2) k) (L k) := (φL (k := k)).toAlgebra
    (pair (k := k)).HasMap (zL (k := k)) := by
  let : Algebra (MvPolynomial (Fin 2) k) (L k) := (φL (k := k)).toAlgebra
  refine ⟨?_, ?_⟩
  · simp [pair_f, RingHom.algebraMap_toAlgebra, φL]
    ring
  · rw [pair_g]
    convert IsLocalization.Away.algebraMap_isUnit (S := L k)
      (Polynomial.C (Polynomial.C 2) * Polynomial.X : Polynomial (Polynomial k)) using 1
    -- `C (C 2)` occurs in the type `L k`, so it is rewritten to `2` only under `congrArg`
    rw [map_mul, map_mul, Polynomial.aeval_X,
      (map_ofNat _ 2).trans ((map_ofNat (algebraMap (Polynomial (Polynomial k)) (L k)) 2).symm.trans
        (congrArg (algebraMap (Polynomial (Polynomial k)) (L k))
          (by rw [map_ofNat, map_ofNat] :
            (2 : Polynomial (Polynomial k)) = Polynomial.C (Polynomial.C 2))))]

/-- The map from the coordinate ring of the chart to `L`. -/
private def toL : (pair (k := k)).Ring →+* L k :=
  letI : Algebra (MvPolynomial (Fin 2) k) (L k) := (φL (k := k)).toAlgebra
  ((pair (k := k)).lift zL hasMap_zL).toRingHom

private theorem toL_X : toL (pair (k := k)).X = zL :=
  letI : Algebra (MvPolynomial (Fin 2) k) (L k) := (φL (k := k)).toAlgebra
  (pair (k := k)).lift_X _ hasMap_zL

private theorem toL_comp_algebraMap :
    (toL (k := k)).comp (algebraMap (MvPolynomial (Fin 2) k) (pair (k := k)).Ring) = φL :=
  letI : Algebra (MvPolynomial (Fin 2) k) (L k) := (φL (k := k)).toAlgebra
  ((pair (k := k)).lift _ hasMap_zL).comp_algebraMap

/-- The map from `L` back to the coordinate ring of the chart. -/
private def ofL : L k →+* (pair (k := k)).Ring :=
  IsLocalization.Away.lift (S := L k)
    (Polynomial.C (Polynomial.C 2) * Polynomial.X : Polynomial (Polynomial k))
    (g := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
      ((algebraMap (MvPolynomial (Fin 2) k) (pair (k := k)).Ring).comp MvPolynomial.C)
      (algebraMap (MvPolynomial (Fin 2) k) (pair (k := k)).Ring (MvPolynomial.X 0)))
      (pair (k := k)).X)
    (by
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
        map_ofNat, map_ofNat]
      exact isUnit_two_mul_X)

private theorem ofL_comp_toL : (ofL (k := k)).comp toL = RingHom.id _ := by
  have hcomm : ((ofL (k := k)).comp toL).comp
      (algebraMap (MvPolynomial (Fin 2) k) (pair (k := k)).Ring) = algebraMap _ _ := by
    rw [RingHom.comp_assoc, toL_comp_algebraMap]
    refine MvPolynomial.ringHom_ext (fun a ↦ by simp [φL, ofL]) fun i ↦ ?_
    fin_cases i
    · simp [φL, ofL]
    · have h := X_sq (k := k)
      simp only [map_add, map_mul, map_ofNat, map_one] at h
      simp [φL, ofL, map_ofNat]
      linear_combination h
  have := (pair (k := k)).hom_ext
    (f := { toRingHom := (ofL (k := k)).comp toL, commutes' := RingHom.congr_fun hcomm })
    (g := AlgHom.id _ _) (by simp [toL_X, ofL])
  exact congrArg AlgHom.toRingHom this

/-- For a domain `k` in which `2 ≠ 0`, the coordinate ring of `V` is a domain, since it embeds
in `k[x, z][1/2z]`. So `V` is integral. -/
theorem isDomain_ring [IsDomain k] (h2 : (2 : k) ≠ 0) : IsDomain (pair (k := k)).Ring :=
  have : IsDomain (L k) := Localization.Away.isDomain
    (mul_ne_zero (by simpa using h2) Polynomial.X_ne_zero)
  Function.Injective.isDomain toL
    (Function.LeftInverse.injective (g := ofL) (RingHom.congr_fun ofL_comp_toL))

end IsDomain

end CommRing

section Field

variable {k : Type u} [Field k]

/-- For `s² = 1` and `2 ≠ 0`, the equations of `pair` hold at `z = s` over the origin. -/
private theorem hasMap_point {s : k} (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    letI : Algebra (MvPolynomial (Fin 2) k) k := MvPolynomial.constantCoeff.toAlgebra
    (pair (k := k)).HasMap s := by
  let : Algebra (MvPolynomial (Fin 2) k) k := MvPolynomial.constantCoeff.toAlgebra
  refine ⟨by simp [pair_f, hs, RingHom.algebraMap_toAlgebra], ?_⟩
  rw [pair_g, map_mul, map_ofNat, Polynomial.aeval_X]
  exact (mul_ne_zero h2 (by rintro rfl; simp at hs)).isUnit

/-- The ring map `k[x, z, z⁻¹] → k` of the point `(0, s)`, for `s² = 1`. -/
private def pointHom (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) : (pair (k := k)).Ring →+* k :=
  letI : Algebra (MvPolynomial (Fin 2) k) k := MvPolynomial.constantCoeff.toAlgebra
  ((pair (k := k)).lift s (hasMap_point hs h2)).toRingHom

private theorem pointHom_X (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    pointHom s hs h2 (pair (k := k)).X = s :=
  letI : Algebra (MvPolynomial (Fin 2) k) k := MvPolynomial.constantCoeff.toAlgebra
  (pair (k := k)).lift_X s (hasMap_point hs h2)

private theorem pointHom_comp_algebraMap (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    (pointHom s hs h2).comp (algebraMap (MvPolynomial (Fin 2) k) (pair (k := k)).Ring) =
      MvPolynomial.constantCoeff :=
  letI : Algebra (MvPolynomial (Fin 2) k) k := MvPolynomial.constantCoeff.toAlgebra
  ((pair (k := k)).lift s (hasMap_point hs h2)).comp_algebraMap

/-- The `k`-point `(x, z) = (0, s)` of `V`, for `s² = 1`. -/
def point (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    Spec (.of k) ⟶ Spec (.of (pair (k := k)).Ring) :=
  Spec.map (CommRingCat.ofHom (pointHom s hs h2))

/-- The point `(0, s)` lies over the origin of the plane. -/
theorem point_comp_chart (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    point s hs h2 ≫ chart = Spec.map (CommRingCat.ofHom MvPolynomial.constantCoeff) := by
  rw [point, chart, ← Spec.map_comp, ← CommRingCat.ofHom_comp, pointHom_comp_algebraMap]

/-- The `k`-point `((0, -1), 0)` of the fibre product of the chart with the graph `T ↦ (T, T²)`,
on the branch `z = -(T + 1)`. -/
def otherBranchPoint (h2 : (2 : k) ≠ 0) : Spec (.of k) ⟶
    pullback (chart (k := k)) (Spec.map (CommRingCat.ofHom (MvPolynomial.polynomialGraph k 2 2))) :=
  pullback.lift (point (-1) (by simp) h2) (Spec.map (CommRingCat.ofHom Polynomial.constantCoeff))
    (by rw [point_comp_chart, SpecMap_constantCoeff_comp_SpecMap_polynomialGraph two_ne_zero])

/-- `k[T]` as a `k[X₀, X₁]`-algebra through the graph `T ↦ (T, T²)`. -/
private abbrev graphAlgebra : Algebra (MvPolynomial (Fin 2) k) (Polynomial k) :=
  (MvPolynomial.polynomialGraph k 2 2).toAlgebra

attribute [local instance] graphAlgebra

/-- `z ⊗ 1`. -/
private abbrev zT : (pair (k := k)).Ring ⊗[MvPolynomial (Fin 2) k] Polynomial k :=
  Algebra.TensorProduct.includeLeftRingHom (pair (k := k)).X

/-- `(2z)⁻¹ ⊗ 1`. -/
private abbrev wT : (pair (k := k)).Ring ⊗[MvPolynomial (Fin 2) k] Polynomial k :=
  Algebra.TensorProduct.includeLeftRingHom
    (↑(isUnit_two_mul_X (k := k)).unit⁻¹ : (pair (k := k)).Ring)

/-- `1 ⊗ (T + 1)`. -/
private abbrev uT : (pair (k := k)).Ring ⊗[MvPolynomial (Fin 2) k] Polynomial k :=
  Algebra.TensorProduct.includeRight (Polynomial.X + 1 : Polynomial k)

private theorem two_mul_zT_mul_wT : 2 * zT (k := k) * wT = 1 := by
  rw [zT, wT, ← map_ofNat (Algebra.TensorProduct.includeLeftRingHom (R := MvPolynomial (Fin 2) k)
    (A := (pair (k := k)).Ring) (B := Polynomial k)) 2, ← map_mul, ← map_mul,
    IsUnit.mul_val_inv, map_one]

private theorem zT_sq : zT (k := k) ^ 2 = uT ^ 2 := by
  have h : (Polynomial.X + 1 : Polynomial k) ^ 2 =
      algebraMap (MvPolynomial (Fin 2) k) (Polynomial k)
        (MvPolynomial.X 1 + 2 * MvPolynomial.X 0 + 1) := by
    rw [RingHom.algebraMap_toAlgebra]
    simp only [map_add, map_mul, map_one, map_ofNat, MvPolynomial.polynomialGraph_X, Fin.val_one,
      Fin.val_zero, pow_one, pow_zero]
    ring
  rw [zT, uT, ← map_pow, ← map_pow, X_sq, h]
  exact (Algebra.TensorProduct.includeLeft (S := MvPolynomial (Fin 2) k)).commutes _ |>.trans
    (Algebra.TensorProduct.includeRight.commutes _).symm

/-- The idempotent `(z + T + 1) / 2z` of the fibre product. -/
private abbrev idem : (pair (k := k)).Ring ⊗[MvPolynomial (Fin 2) k] Polynomial k := (zT + uT) * wT

private theorem isIdempotentElem_idem : IsIdempotentElem (idem (k := k)) := by
  have h₁ := two_mul_zT_mul_wT (k := k)
  have h₂ := zT_sq (k := k)
  unfold IsIdempotentElem idem
  linear_combination ((zT + uT) * wT) * h₁ - wT ^ 2 * h₂

/-- The ring map of the point `((0, s), 0)` of the fibre product. -/
private def evalTens (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    (pair (k := k)).Ring ⊗[MvPolynomial (Fin 2) k] Polynomial k →+* k :=
  letI : Algebra (MvPolynomial (Fin 2) k) k := MvPolynomial.constantCoeff.toAlgebra
  (Algebra.TensorProduct.lift (S := MvPolynomial (Fin 2) k)
    ({ toRingHom := pointHom s hs h2
       commutes' := RingHom.congr_fun (pointHom_comp_algebraMap s hs h2) } :
      (pair (k := k)).Ring →ₐ[MvPolynomial (Fin 2) k] k)
    ({ toRingHom := Polynomial.constantCoeff
       commutes' := RingHom.congr_fun
        (MvPolynomial.constantCoeff_comp_polynomialGraph (R := k) (m := 2) two_ne_zero) } :
      Polynomial k →ₐ[MvPolynomial (Fin 2) k] k)
    fun _ _ ↦ .all _ _).toRingHom

private theorem evalTens_comp_includeLeftRingHom (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    (evalTens s hs h2).comp Algebra.TensorProduct.includeLeftRingHom = pointHom s hs h2 := by
  ext x
  simp [evalTens]

private theorem evalTens_comp_includeRight (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    (evalTens s hs h2).comp
      (Algebra.TensorProduct.includeRight (R := MvPolynomial (Fin 2) k)
        (A := (pair (k := k)).Ring) (B := Polynomial k) : Polynomial k →+* _) =
      Polynomial.constantCoeff := by
  ext x <;> simp [evalTens, AlgHom.coe_mk]

private theorem evalTens_idem_mul (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    evalTens s hs h2 idem * (2 * s) = s + 1 := by
  have hz : evalTens s hs h2 zT = s := by
    rw [zT, ← RingHom.comp_apply, evalTens_comp_includeLeftRingHom, pointHom_X]
  have hu : evalTens s hs h2 uT = 1 := by
    rw [uT, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply, evalTens_comp_includeRight]
    simp
  have hw := congrArg (evalTens s hs h2) two_mul_zT_mul_wT
  rw [map_mul, map_mul, map_ofNat, map_one, hz] at hw
  rw [idem, map_mul, map_add, hz, hu]
  linear_combination (s + 1) * hw

/-- The fibre product `W` of the chart with the graph `T ↦ (T, T²)`. -/
private abbrev W : Scheme.{u} :=
  pullback (chart (k := k)) (Spec.map (CommRingCat.ofHom (MvPolynomial.polynomialGraph k 2 2)))

private theorem comp_pullbackSpecIso_hom {s : k} {hs : s ^ 2 = 1} {h2 : (2 : k) ≠ 0}
    (p : Spec (.of k) ⟶ W (k := k)) (h₁ : p ≫ pullback.fst _ _ = point s hs h2)
    (h₂ : p ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom Polynomial.constantCoeff)) :
    p ≫ (pullbackSpecIso (MvPolynomial (Fin 2) k) (pair (k := k)).Ring (Polynomial k)).hom =
      Spec.map (CommRingCat.ofHom (evalTens s hs h2)) := by
  rw [← Iso.eq_comp_inv]
  apply pullback.hom_ext
  · rw [h₁, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      evalTens_comp_includeLeftRingHom, point]
  · rw [h₂, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      evalTens_comp_includeRight]

private theorem mem_preimage_basicOpen_idem_iff {s : k} {hs : s ^ 2 = 1} {h2 : (2 : k) ≠ 0}
    (p : Spec (.of k) ⟶ W (k := k)) (h₁ : p ≫ pullback.fst _ _ = point s hs h2)
    (h₂ : p ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom Polynomial.constantCoeff)) :
    p default ∈
        (pullbackSpecIso (MvPolynomial (Fin 2) k) (pair (k := k)).Ring (Polynomial k)).hom ⁻¹'
          SetLike.coe (PrimeSpectrum.basicOpen (idem (k := k))) ↔
      evalTens s hs h2 idem ≠ 0 := by
  rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, comp_pullbackSpecIso_hom p h₁ h₂]
  have key (x : PrimeSpectrum k) (a : k) : a ∈ x.asIdeal ↔ a = 0 := by
    rw [Ideal.eq_bot_of_prime x.asIdeal, Ideal.mem_bot]
  exact (PrimeSpectrum.mem_basicOpen _ _).trans (not_congr (Ideal.mem_comap.trans (key _ _)))

/-- **The mark chooses the branch.** For a field `k` with `2 ≠ 0`, the marked component of the
fibre product of the chart with the graph `T ↦ (T, T²)`, through the point `((0, 1), 0)`, does not
contain the point `((0, -1), 0)` on the other branch. -/
theorem otherBranchPoint_notMem_markedComponent (h2 : (2 : k) ≠ 0) :
    otherBranchPoint h2 default ∉
      (chart (k := k)).markedComponent two_ne_zero (point 1 (one_pow 2) h2)
        (point_comp_chart 1 (one_pow 2) h2) := by
  have hy := point_comp_chart 1 (one_pow 2) h2
  have hS : IsClopen ((pullbackSpecIso (MvPolynomial (Fin 2) k) (pair (k := k)).Ring
      (Polynomial k)).hom ⁻¹' SetLike.coe (PrimeSpectrum.basicOpen (idem (k := k)))) :=
    (PrimeSpectrum.isClopen_iff.mpr ⟨_, isIdempotentElem_idem, rfl⟩).preimage
      (pullbackSpecIso _ _ _).hom.continuous
  have hmark := (mem_preimage_basicOpen_idem_iff (s := 1) (hs := one_pow 2) (h2 := h2) _
    (by rw [Category.assoc]; exact (chart (k := k)).markedComponentPoint_ι_fst two_ne_zero _ hy)
    (by rw [Category.assoc]; exact (chart (k := k)).markedComponentPoint_ι_snd two_ne_zero _ hy))
    |>.mpr (left_ne_zero_of_mul (by rw [evalTens_idem_mul, one_add_one_eq_two]; exact h2))
  rw [← SetLike.mem_coe, Scheme.Hom.coe_markedComponent]
  intro h
  refine (mem_preimage_basicOpen_idem_iff (otherBranchPoint h2) (pullback.lift_fst ..)
    (pullback.lift_snd ..)).mp (hS.connectedComponent_subset ?_ h) ?_
  · rwa [← Scheme.Hom.comp_apply]
  · have := evalTens_idem_mul (-1) (by simp) h2
    rw [neg_add_cancel, mul_neg_one, mul_neg, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_right h2

/-- The fibre product of the chart with the graph `T ↦ (T, T²)` is **not connected**, over every
field `k`, although `V` is integral when `2 ≠ 0`. When `2 = 0` the chart is empty, since `g = 2Z`
vanishes. -/
theorem not_connectedSpace_pullback :
    ¬ ConnectedSpace (pullback (chart (k := k))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.polynomialGraph k 2 2))) : Scheme) := by
  by_cases h2 : (2 : k) = 0
  · have : Subsingleton (pair (k := k)).Ring := by
      have h := isUnit_two_mul_X (k := k)
      rw [← map_ofNat (algebraMap (MvPolynomial (Fin 2) k) (pair (k := k)).Ring) 2,
        ← map_ofNat (MvPolynomial.C (σ := Fin 2)) 2, h2, map_zero, map_zero, zero_mul,
        isUnit_zero_iff] at h
      exact subsingleton_of_zero_eq_one h
    intro h
    exact IsEmpty.elim (inferInstanceAs (IsEmpty (PrimeSpectrum (pair (k := k)).Ring)))
      (pullback.fst (chart (k := k))
        (Spec.map (CommRingCat.ofHom (MvPolynomial.polynomialGraph k 2 2))) h.toNonempty.some)
  rw [← (chart (k := k)).markedComponent_eq_top_iff two_ne_zero (point 1 (one_pow 2) h2)
    (point_comp_chart 1 (one_pow 2) h2)]
  intro h
  exact otherBranchPoint_notMem_markedComponent h2 (h ▸ trivial)

end Field

end TauCeti.AlgebraicGeometry.MarkedComponentExample
