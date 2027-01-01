/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Twist
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Restrict
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.PolynomialPresentation
import TauCeti.Algebra.CharP.Interval
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Comp
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.RingTheory.MvPolynomial.Homogeneous.SubOne

/-!
# Homogeneous polynomials as functions on `SLₙ`

Let `P_d` be the finite free coalgebra of homogeneous polynomials of degree `d` in the entries of an
`n × n` matrix, over an arbitrary commutative ring. Restricting such polynomials to `SLₙ` gives a
map of coalgebras from `P_d` to the coordinate ring of `SLₙ`. Since the determinant is `1` on `SLₙ`,
multiplication by it shows that the image of `P_d` is contained in the image of `P_(d + n)`. This is
the only relation between different degrees: the maps from the `P_d` are jointly injective for
degrees `d` which are pairwise distinct modulo `n`. It follows that every finitely generated
submodule of the coordinate ring lies in the image of the injective map from the product of the
`P_d` with `N - n < d ≤ N`, for some `N`; for `n = 0` it is the product of all `P_d` with `d ≤ N`.

## Main definitions

* `TauCeti.SpecialLinear.homogeneousCoalgHom`: the restriction of homogeneous polynomials to `SLₙ`,
  as a coalgebra map.
* `TauCeti.SpecialLinear.homogeneousComodule`: the representation of `SLₙ` on `P_d` by right
  translation.
* `TauCeti.SpecialLinear.restrictTwistedPolynomialComoduleIso`: it is the restriction of the
  representation of `GLₙ` on `P_d`, twisted by any power of the determinant.

## Main results

* `TauCeti.SpecialLinear.coalgHomDesc_homogeneousCoalgHom_injective`: joint injectivity for degrees
  which are distinct modulo `n`.
* `TauCeti.SpecialLinear.natCast_window_injective`: the degrees `d ≤ N` with `N - n < d` or
  `n = 0` are pairwise distinct modulo `n`.
* `TauCeti.SpecialLinear.coalgHomDesc_homogeneousCoalgHom_window_injective`: joint injectivity for
  these degrees.
* `TauCeti.SpecialLinear.exists_le_range_coalgHomDesc_homogeneousCoalgHom`: finitely many coordinate
  functions come from polynomials with degrees in such a window.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §§1–2.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §2.2.
-/

public section

open CategoryTheory MvPolynomial

namespace TauCeti.SpecialLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The restriction to `SLₙ` of homogeneous polynomials of degree `d` in the matrix entries, as a
coalgebra map to the coordinate ring of `SLₙ`. -/
noncomputable def homogeneousCoalgHom (d : ℕ) :
    (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule →ₗc[R]
      coordinateHopfAlgebra R n :=
  (coordinateMap R n).hom.toCoalgHom.comp
    ((GeneralLinear.polynomialCoordinateBialgHom R n).toCoalgHom.comp
      (MatrixMonoid.homogeneousSubcoalgebraInclusion R (Fin n) d))

/-- The map `homogeneousCoalgHom` regards a polynomial as a function on `GLₙ` and restricts it to
`SLₙ`. -/
-- `simp↓` because `simp` does not apply this lemma after it has visited the subterms.
@[simp↓]
theorem homogeneousCoalgHom_apply (d : ℕ)
    (p : (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    homogeneousCoalgHom R n d p =
      (coordinateMap R n).hom (GeneralLinear.polynomialCoordinateBialgHom R n p) := by
  simp [homogeneousCoalgHom]

/-- The functions `p · det ^ m` and `p` on `GLₙ` have the same restriction to `SLₙ`. -/
-- `simp↓` because `simp` would otherwise first unfold `coordinateMap` to a quotient map.
@[simp↓]
theorem coordinateMap_comp_twistedPolynomialCoalgHom (d : ℕ) (m : ℤ) :
    (coordinateMap R n).hom.toCoalgHom.comp (GeneralLinear.twistedPolynomialCoalgHom R n d m) =
      homogeneousCoalgHom R n d := by
  refine CoalgHom.ext fun p ↦ ?_
  have h := congrArg GroupLike.val (mapGroupLike_coordinateMap_determinantGroupLike_zpow R n m)
  rw [BialgHom.val_mapGroupLike, GroupLike.val_one] at h
  rw [CoalgHom.comp_apply, homogeneousCoalgHom_apply, GeneralLinear.twistedPolynomialCoalgHom_apply]
  refine (map_mul (coordinateMap R n).hom _ _).trans ?_
  rw [h, mul_one]

variable {n} in
/-- For degrees `d i` which are pairwise distinct modulo `n`, the restriction maps from the
homogeneous polynomials of degree `d i` to functions on `SLₙ` are jointly injective: if a sum of
homogeneous polynomials of these degrees vanishes on `SLₙ`, then every summand is zero. -/
theorem coalgHomDesc_homogeneousCoalgHom_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (hd : Function.Injective fun i ↦ (d i : ZMod n)) :
    Function.Injective (Pi.coalgHomDesc fun i ↦ homogeneousCoalgHom R n (d i)) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp ↦ funext fun i ↦ ?_
  let q (j : ι) := (MatrixMonoid.homogeneousSubcoalgebraEquiv R (Fin n) (d j)).symm (p j)
  have hq (j : ι) : (p j : MatrixMonoid.coordinateBialgebra R (Fin n)) =
      MatrixMonoid.coordinateBialgebraAlgEquiv R (Fin n) (q j) := by simp [q]
  simp only [Pi.coalgHomDesc_apply, homogeneousCoalgHom_apply R n, hq, ← map_sum] at hp
  rw [coordinateMap_polynomialCoordinateBialgHom_eq_zero_iff] at hp
  suffices h : (q i : MvPolynomial (Fin n × Fin n) R) = 0 by simpa [q] using h
  refine IsHomogeneous.eq_zero_of_sub_one_dvd_sum
    (by simpa using Matrix.isHomogeneous_det_mvPolynomialX (R := R) (n := Fin n))
    Matrix.det_mvPolynomialX_mem_nonZeroDivisors (fun hn ↦ ?_) hd (fun j ↦ (q j).property) hp i
  subst hn
  exact Matrix.det_fin_zero

/-- The degrees `d` in a window `N - n < d ≤ N` of length `n` are pairwise distinct modulo `n`. For
`n = 0` the window is `d ≤ N`. -/
theorem natCast_window_injective (N : ℕ) :
    Function.Injective fun d : {d : Fin (N + 1) // n = 0 ∨ N < d + n} ↦ ((d : ℕ) : ZMod n) := by
  refine fun d e h ↦ Subtype.ext (Fin.ext ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · exact Nat.cast_injective (R := ZMod 0) h
  · have : NeZero n := ⟨hn⟩
    have hd := d.property.resolve_left hn
    have he := e.property.resolve_left hn
    exact Nat.cast_injective <| (CharP.intCast_injOn_Ioc_iff (ZMod n) n (N - n) N).mpr (by omega)
      (x₁ := (d : ℕ)) ⟨by omega, by omega⟩ (x₂ := (e : ℕ)) ⟨by omega, by omega⟩ (by simpa using h)

/-- The restriction maps from the homogeneous polynomials with degrees `d` in a window
`N - n < d ≤ N` of length `n` to functions on `SLₙ` are jointly injective. For `n = 0` the window is
`d ≤ N`. -/
theorem coalgHomDesc_homogeneousCoalgHom_window_injective (N : ℕ) :
    Function.Injective (Pi.coalgHomDesc
      fun d : {d : Fin (N + 1) // n = 0 ∨ N < d + n} ↦ homogeneousCoalgHom R n d) :=
  coalgHomDesc_homogeneousCoalgHom_injective R (natCast_window_injective n N)

/-- As functions on `SLₙ`, the homogeneous polynomials of degree `d` are among those of degree
`d + n * k`, because `p` and `p · det ^ k` have the same restriction. -/
theorem range_homogeneousCoalgHom_le (d k : ℕ) :
    LinearMap.range (homogeneousCoalgHom R n d).toLinearMap ≤
      LinearMap.range (homogeneousCoalgHom R n (d + n * k)).toLinearMap := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨⟨p, hp⟩, rfl⟩ := (MatrixMonoid.homogeneousSubcoalgebraEquiv R (Fin n) d).surjective p
  let D := Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R)
  have hD : D.IsHomogeneous n := by
    simpa using Matrix.isHomogeneous_det_mvPolynomialX (R := R) (n := Fin n)
  refine ⟨MatrixMonoid.homogeneousSubcoalgebraEquiv R (Fin n) (d + n * k)
    ⟨p * D ^ k, hp.mul (hD.pow k)⟩, sub_eq_zero.mp ?_⟩
  simp only [CoalgHom.coe_toLinearMap, homogeneousCoalgHom_apply R n,
    MatrixMonoid.coe_homogeneousSubcoalgebraEquiv, ← map_sub]
  rw [coordinateMap_polynomialCoordinateBialgHom_eq_zero_iff, ← mul_sub_one]
  exact (sub_one_dvd_pow_sub_one D k).mul_left p

/-- Every finitely generated submodule of the coordinate ring of `SLₙ` consists of restrictions of
sums of homogeneous polynomials with degrees `d` in a window `N - n < d ≤ N`, for some `N`. For
`n = 0` the window is `d ≤ N`. By `coalgHomDesc_homogeneousCoalgHom_window_injective` these
polynomials are unique. -/
theorem exists_le_range_coalgHomDesc_homogeneousCoalgHom
    {P : Submodule R (coordinateHopfAlgebra R n)} (hP : P.FG) :
    ∃ N : ℕ, P ≤ LinearMap.range (Pi.coalgHomDesc
      fun d : {d : Fin (N + 1) // n = 0 ∨ N < d + n} ↦ homogeneousCoalgHom R n d).toLinearMap := by
  obtain ⟨Q, hQ, rfl⟩ := hP.exists_fg_map_eq_of_le_range
    (f := (coordinateMap R n).hom.toCoalgHom.toLinearMap) <|
      le_top.trans_eq (LinearMap.range_eq_top.mpr (CommHopfAlgCat.mkQuotient_surjective _ _)).symm
  obtain ⟨N, k, hN⟩ := GeneralLinear.exists_le_range_coalgHomDesc_twistedPolynomialCoalgHom R n hQ
  refine ⟨N, (Submodule.map_mono hN).trans ?_⟩
  rw [Pi.range_coalgHomDesc, Pi.range_coalgHomDesc, Submodule.map_iSup]
  refine iSup_le fun d ↦ ?_
  have h : (coordinateMap R n).hom.toCoalgHom.toLinearMap ∘ₗ
      (GeneralLinear.twistedPolynomialCoalgHom R n d (-k)).toLinearMap =
        (homogeneousCoalgHom R n d).toLinearMap :=
    LinearMap.ext fun p ↦
      DFunLike.congr_fun (coordinateMap_comp_twistedPolynomialCoalgHom R n d (-k)) p
  rw [← LinearMap.range_comp, h]
  -- Raise the degree by a multiple of `n`, so that it lies in the window.
  obtain ⟨m, hm, hm'⟩ : ∃ m, d + n * m ≤ N ∧ (n = 0 ∨ N < d + n * m + n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by omega, .inl rfl⟩
    · have h₁ := Nat.div_add_mod (N - d) n
      have h₂ := Nat.mod_lt (N - d) hn
      exact ⟨(N - d) / n, by omega, .inr (by omega)⟩
  exact (range_homogeneousCoalgHom_le R n d m).trans <|
    le_iSup (fun d : {d : Fin (N + 1) // n = 0 ∨ N < d + n} ↦
      LinearMap.range (homogeneousCoalgHom R n d).toLinearMap) ⟨⟨d + n * m, by omega⟩, hm'⟩

/-- The homogeneous polynomials of degree `d` in the matrix entries, with the coaction of the
coordinate ring of `SLₙ` for which `A` acts by `(A • p)(X) = p(X A)`. -/
noncomputable abbrev homogeneousComodule (d : ℕ) :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R n) :=
  (FGComoduleCat.corestrict (homogeneousCoalgHom R n d)).obj
    (.of (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule)

instance (d : ℕ) : Module.Projective R (homogeneousComodule R n d) :=
  -- Corestriction keeps the underlying module (`FGComoduleCat.corestrict_obj_coe`).
  inferInstanceAs <| Module.Projective R
    (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule

/-- The restriction to `SLₙ` of the representation of `GLₙ` on homogeneous polynomials of degree `d`
twisted by `det ^ m` is the representation of `SLₙ` on these polynomials, for every `m`. -/
noncomputable def restrictTwistedPolynomialComoduleIso (d : ℕ) (m : ℤ) :
    (GeneralLinear.restrictSpecialLinear R n).obj
        (GeneralLinear.twistedPolynomialComodule R n d m) ≅ homogeneousComodule R n d :=
  ((GeneralLinear.twistedPolynomialCoalgHom R n d m).corestrictCompIsoOfEq
    (coordinateMap R n).hom.toCoalgHom
      (coordinateMap_comp_twistedPolynomialCoalgHom R n d m)).app _

-- The next two lemmas are `simp↓` because `simp` would otherwise first rewrite the carriers of the
-- two comodules in their left-hand sides (`FGComoduleCat.corestrict_obj_coe`). As this lemma holds
-- by definition, `p` is an element of both comodules.

/-- On elements, `restrictTwistedPolynomialComoduleIso` is the identity. -/
@[simp↓]
theorem restrictTwistedPolynomialComoduleIso_hom_apply (d : ℕ) (m : ℤ)
    (p : (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    (restrictTwistedPolynomialComoduleIso R n d m).hom p = p :=
  (FGComoduleCat.hom_toLinearMap_apply _ _).symm.trans <| LinearMap.congr_fun
    (CoalgHom.corestrictCompIsoOfEq_hom_app_toLinearMap _ _
      (coordinateMap_comp_twistedPolynomialCoalgHom R n d m)
        (.of (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule)) p

/-- On elements, the inverse of `restrictTwistedPolynomialComoduleIso` is the identity. -/
@[simp↓]
theorem restrictTwistedPolynomialComoduleIso_inv_apply (d : ℕ) (m : ℤ)
    (p : (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule) :
    (restrictTwistedPolynomialComoduleIso R n d m).inv p = p :=
  (FGComoduleCat.hom_toLinearMap_apply _ _).symm.trans <| LinearMap.congr_fun
    (CoalgHom.corestrictCompIsoOfEq_inv_app_toLinearMap _ _
      (coordinateMap_comp_twistedPolynomialCoalgHom R n d m)
        (.of (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule)) p

end TauCeti.SpecialLinear
