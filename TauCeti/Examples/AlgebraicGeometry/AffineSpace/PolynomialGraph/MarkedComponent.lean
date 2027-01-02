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
  connected, over every commutative ring.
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
  Localization.Away (2 * Polynomial.X : Polynomial (Polynomial k))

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
  · rw [pair_g, map_mul, map_ofNat, Polynomial.aeval_X,
      ← map_ofNat (algebraMap (Polynomial (Polynomial k)) (L k)) 2, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit _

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
  IsLocalization.Away.lift (S := L k) (2 * Polynomial.X : Polynomial (Polynomial k))
    (g := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
      ((algebraMap (MvPolynomial (Fin 2) k) (pair (k := k)).Ring).comp MvPolynomial.C)
      (algebraMap (MvPolynomial (Fin 2) k) (pair (k := k)).Ring (MvPolynomial.X 0)))
      (pair (k := k)).X)
    (by rw [map_mul, map_ofNat, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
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
    (mul_ne_zero (by simpa [← Polynomial.C_ofNat] using h2) Polynomial.X_ne_zero)
  Function.Injective.isDomain toL
    (Function.LeftInverse.injective (g := ofL) (RingHom.congr_fun ofL_comp_toL))

end IsDomain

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

section Eval

variable {B : Type*} [CommRing B] (ψ : k →+* B)

/-- For `s² = 1` in a `k`-algebra `B` in which `2` is a unit, the equations of `pair` hold at
`z = s` over the origin. -/
private theorem hasMap_eval {s : B} (hs : s ^ 2 = 1) (h2 : IsUnit (2 : B)) :
    letI : Algebra (MvPolynomial (Fin 2) k) B := (ψ.comp MvPolynomial.constantCoeff).toAlgebra
    (pair (k := k)).HasMap s := by
  let : Algebra (MvPolynomial (Fin 2) k) B := (ψ.comp MvPolynomial.constantCoeff).toAlgebra
  refine ⟨by simp [pair_f, hs, RingHom.algebraMap_toAlgebra], ?_⟩
  rw [pair_g, map_mul, map_ofNat, Polynomial.aeval_X]
  exact h2.mul (IsUnit.of_mul_eq_one s (by rw [← sq, hs]))

/-- The ring map to `B` of the point `(0, s)`, for `s² = 1` in a `k`-algebra `B` in which `2` is a
unit. Its source is the coordinate ring `k[x, z][1/2z]` of `V`, in which `2` is inverted too. -/
private def evalHom (s : B) (hs : s ^ 2 = 1) (h2 : IsUnit (2 : B)) :
    (pair (k := k)).Ring →+* B :=
  letI : Algebra (MvPolynomial (Fin 2) k) B := (ψ.comp MvPolynomial.constantCoeff).toAlgebra
  ((pair (k := k)).lift s (hasMap_eval ψ hs h2)).toRingHom

private theorem evalHom_X (s : B) (hs : s ^ 2 = 1) (h2 : IsUnit (2 : B)) :
    evalHom ψ s hs h2 (pair (k := k)).X = s :=
  letI : Algebra (MvPolynomial (Fin 2) k) B := (ψ.comp MvPolynomial.constantCoeff).toAlgebra
  (pair (k := k)).lift_X s (hasMap_eval ψ hs h2)

private theorem evalHom_comp_algebraMap (s : B) (hs : s ^ 2 = 1) (h2 : IsUnit (2 : B)) :
    (evalHom ψ s hs h2).comp (algebraMap (MvPolynomial (Fin 2) k) (pair (k := k)).Ring) =
      ψ.comp MvPolynomial.constantCoeff :=
  letI : Algebra (MvPolynomial (Fin 2) k) B := (ψ.comp MvPolynomial.constantCoeff).toAlgebra
  ((pair (k := k)).lift s (hasMap_eval ψ hs h2)).comp_algebraMap

/-- The ring map of the point `((0, s), 0)` of the fibre product. -/
private def evalTens (s : B) (hs : s ^ 2 = 1) (h2 : IsUnit (2 : B)) :
    (pair (k := k)).Ring ⊗[MvPolynomial (Fin 2) k] Polynomial k →+* B :=
  letI : Algebra (MvPolynomial (Fin 2) k) B := (ψ.comp MvPolynomial.constantCoeff).toAlgebra
  (Algebra.TensorProduct.lift (S := MvPolynomial (Fin 2) k)
    ({ toRingHom := evalHom ψ s hs h2
       commutes' := RingHom.congr_fun (evalHom_comp_algebraMap ψ s hs h2) } :
      (pair (k := k)).Ring →ₐ[MvPolynomial (Fin 2) k] B)
    ({ toRingHom := ψ.comp Polynomial.constantCoeff
       commutes' := fun p ↦ congrArg ψ (RingHom.congr_fun
        (MvPolynomial.constantCoeff_comp_polynomialGraph (R := k) (m := 2) two_ne_zero) p) } :
      Polynomial k →ₐ[MvPolynomial (Fin 2) k] B)
    fun _ _ ↦ .all _ _).toRingHom

private theorem evalTens_comp_includeLeftRingHom (s : B) (hs : s ^ 2 = 1) (h2 : IsUnit (2 : B)) :
    (evalTens ψ s hs h2).comp Algebra.TensorProduct.includeLeftRingHom = evalHom ψ s hs h2 := by
  ext x
  simp [evalTens]

private theorem evalTens_comp_includeRight (s : B) (hs : s ^ 2 = 1) (h2 : IsUnit (2 : B)) :
    (evalTens ψ s hs h2).comp
      (Algebra.TensorProduct.includeRight (R := MvPolynomial (Fin 2) k)
        (A := (pair (k := k)).Ring) (B := Polynomial k) : Polynomial k →+* _) =
      ψ.comp Polynomial.constantCoeff := by
  ext x <;> simp [evalTens, AlgHom.coe_mk]

private theorem evalTens_idem_mul (s : B) (hs : s ^ 2 = 1) (h2 : IsUnit (2 : B)) :
    evalTens ψ s hs h2 idem * (2 * s) = s + 1 := by
  have hz : evalTens ψ s hs h2 zT = s := by
    rw [zT, ← RingHom.comp_apply, evalTens_comp_includeLeftRingHom, evalHom_X]
  have hu : evalTens ψ s hs h2 uT = 1 := by
    rw [uT, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply, evalTens_comp_includeRight]
    simp
  have hw := congrArg (evalTens ψ s hs h2) two_mul_zT_mul_wT
  rw [map_mul, map_mul, map_ofNat, map_one, hz] at hw
  rw [idem, map_mul, map_add, hz, hu]
  linear_combination (s + 1) * hw

end Eval

/-- A point of `Spec A` coming from a field lies in `D(a)` exactly when `a` does not vanish
there. -/
private theorem comap_mem_basicOpen_iff {A F : Type*} [CommRing A] [Field F] (f : A →+* F)
    (x : PrimeSpectrum F) (a : A) :
    PrimeSpectrum.comap f x ∈ PrimeSpectrum.basicOpen a ↔ f a ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    Ideal.eq_bot_of_prime x.asIdeal, Ideal.mem_bot]

/-- The fibre product of the chart with the graph `T ↦ (T, T²)` is **not connected**, over every
commutative ring `k`, although `V` is integral when `k` is a domain with `2 ≠ 0`. When `2` is
nilpotent the fibre product is empty, since `g = 2Z` is a unit on it. -/
theorem not_connectedSpace_pullback :
    ¬ ConnectedSpace (pullback (chart (k := k))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.polynomialGraph k 2 2))) : Scheme) := by
  intro h
  have hA : ConnectedSpace
      (PrimeSpectrum ((pair (k := k)).Ring ⊗[MvPolynomial (Fin 2) k] Polynomial k)) :=
    (pullbackSpecIso (MvPolynomial (Fin 2) k) (pair (k := k)).Ring
      (Polynomial k)).hom.homeomorph.connectedSpace_iff.mp h
  -- a residue field `K` of the fibre product, in which `2` is a unit
  obtain ⟨p⟩ := hA.toNonempty
  let ρ := algebraMap ((pair (k := k)).Ring ⊗[MvPolynomial (Fin 2) k] Polynomial k)
    p.asIdeal.ResidueField
  let ψ : k →+* p.asIdeal.ResidueField := ρ.comp (Algebra.TensorProduct.includeLeftRingHom.comp
    ((algebraMap (MvPolynomial (Fin 2) k) (pair (k := k)).Ring).comp MvPolynomial.C))
  have h2 : IsUnit (2 : p.asIdeal.ResidueField) := by
    have := congrArg ρ (two_mul_zT_mul_wT (k := k))
    rw [mul_assoc, map_mul, map_ofNat, map_one] at this
    exact IsUnit.of_mul_eq_one _ this
  have hS : IsClopen (SetLike.coe (PrimeSpectrum.basicOpen (idem (k := k)))) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨_, isIdempotentElem_idem, rfl⟩
  -- the points `((0, 1), 0)` and `((0, -1), 0)` over `K` lie in and outside `D(e)`
  rcases isClopen_iff.mp hS with hS | hS
  · have hmem := (comap_mem_basicOpen_iff (evalTens ψ 1 (one_pow 2) h2) ⊥ idem).mpr
      (left_ne_zero_of_mul (by rw [evalTens_idem_mul, one_add_one_eq_two]; exact h2.ne_zero))
    rw [← SetLike.mem_coe, hS] at hmem
    exact hmem
  · have hmem := (comap_mem_basicOpen_iff (evalTens ψ (-1) (by simp) h2) ⊥ idem).mp
      (by rw [← SetLike.mem_coe, hS]; exact Set.mem_univ _)
    exact hmem (by simpa [h2.ne_zero] using evalTens_idem_mul ψ (-1) (by simp) h2)

end CommRing

section Field

variable {k : Type u} [Field k]

/-- The ring map `k[x, z, z⁻¹] → k` of the point `(0, s)`, for `s² = 1` in a field `k` with
`2 ≠ 0`. -/
def pointHom (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) : (pair (k := k)).Ring →+* k :=
  evalHom (RingHom.id k) s hs h2.isUnit

/-- The ring map of the point `(0, s)` sends `z` to `s`. -/
@[simp]
theorem pointHom_X (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    pointHom s hs h2 (pair (k := k)).X = s :=
  evalHom_X _ s hs h2.isUnit

/-- The ring map of the point `(0, s)` restricts to evaluation at the origin of the plane. -/
theorem pointHom_comp_algebraMap (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    (pointHom s hs h2).comp (algebraMap (MvPolynomial (Fin 2) k) (pair (k := k)).Ring) =
      MvPolynomial.constantCoeff :=
  evalHom_comp_algebraMap _ s hs h2.isUnit

/-- The `k`-point `(x, z) = (0, s)` of `V`, for `s² = 1`. -/
def point (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    Spec (.of k) ⟶ Spec (.of (pair (k := k)).Ring) :=
  Spec.map (CommRingCat.ofHom (pointHom s hs h2))

/-- The point `(0, s)` is the spectrum of `pointHom`. -/
theorem point_def (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    point s hs h2 = Spec.map (CommRingCat.ofHom (pointHom s hs h2)) :=
  (rfl)

/-- The point `(0, s)` lies over the origin of the plane. -/
theorem point_comp_chart (s : k) (hs : s ^ 2 = 1) (h2 : (2 : k) ≠ 0) :
    point s hs h2 ≫ chart = Spec.map (CommRingCat.ofHom MvPolynomial.constantCoeff) := by
  rw [point_def, chart, ← Spec.map_comp, ← CommRingCat.ofHom_comp, pointHom_comp_algebraMap]

/-- The `k`-point `((0, -1), 0)` of the fibre product of the chart with the graph `T ↦ (T, T²)`,
on the branch `z = -(T + 1)`. -/
def otherBranchPoint (h2 : (2 : k) ≠ 0) : Spec (.of k) ⟶
    pullback (chart (k := k)) (Spec.map (CommRingCat.ofHom (MvPolynomial.polynomialGraph k 2 2))) :=
  pullback.lift (point (-1) (by simp) h2) (Spec.map (CommRingCat.ofHom Polynomial.constantCoeff))
    (by rw [point_comp_chart, SpecMap_constantCoeff_comp_SpecMap_polynomialGraph two_ne_zero])

/-- The point `((0, -1), 0)` maps to the point `(0, -1)` of `V`. -/
@[reassoc (attr := simp)]
theorem otherBranchPoint_fst (h2 : (2 : k) ≠ 0) :
    otherBranchPoint h2 ≫ pullback.fst _ _ = point (-1) (by simp) h2 :=
  pullback.lift_fst ..

/-- The point `((0, -1), 0)` maps to the origin of the line. -/
@[reassoc (attr := simp)]
theorem otherBranchPoint_snd (h2 : (2 : k) ≠ 0) :
    otherBranchPoint h2 ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom Polynomial.constantCoeff) :=
  pullback.lift_snd ..

attribute [local instance] graphAlgebra

/-- The fibre product `W` of the chart with the graph `T ↦ (T, T²)`. -/
private abbrev W : Scheme.{u} :=
  pullback (chart (k := k)) (Spec.map (CommRingCat.ofHom (MvPolynomial.polynomialGraph k 2 2)))

private theorem comp_pullbackSpecIso_hom {s : k} {hs : s ^ 2 = 1} {h2 : (2 : k) ≠ 0}
    (p : Spec (.of k) ⟶ W (k := k)) (h₁ : p ≫ pullback.fst _ _ = point s hs h2)
    (h₂ : p ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom Polynomial.constantCoeff)) :
    p ≫ (pullbackSpecIso (MvPolynomial (Fin 2) k) (pair (k := k)).Ring (Polynomial k)).hom =
      Spec.map (CommRingCat.ofHom (evalTens (RingHom.id k) s hs h2.isUnit)) := by
  rw [← Iso.eq_comp_inv]
  apply pullback.hom_ext
  · rw [h₁, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      evalTens_comp_includeLeftRingHom, point_def, pointHom]
  · rw [h₂, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      evalTens_comp_includeRight, RingHom.id_comp]

private theorem mem_preimage_basicOpen_idem_iff {s : k} {hs : s ^ 2 = 1} {h2 : (2 : k) ≠ 0}
    (p : Spec (.of k) ⟶ W (k := k)) (h₁ : p ≫ pullback.fst _ _ = point s hs h2)
    (h₂ : p ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom Polynomial.constantCoeff)) :
    p default ∈
        (pullbackSpecIso (MvPolynomial (Fin 2) k) (pair (k := k)).Ring (Polynomial k)).hom ⁻¹'
          SetLike.coe (PrimeSpectrum.basicOpen (idem (k := k))) ↔
      evalTens (RingHom.id k) s hs h2.isUnit idem ≠ 0 := by
  rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, comp_pullbackSpecIso_hom p h₁ h₂]
  exact comap_mem_basicOpen_iff _ _ _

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
  refine (mem_preimage_basicOpen_idem_iff (otherBranchPoint h2) (otherBranchPoint_fst h2)
    (otherBranchPoint_snd h2)).mp (hS.connectedComponent_subset ?_ h) ?_
  · rwa [← Scheme.Hom.comp_apply]
  · simpa [h2] using evalTens_idem_mul (RingHom.id k) (-1) (by simp) h2.isUnit

end Field

end TauCeti.AlgebraicGeometry.MarkedComponentExample
