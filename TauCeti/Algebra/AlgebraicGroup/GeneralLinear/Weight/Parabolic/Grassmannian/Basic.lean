/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.BlockWeight
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.GrassmannianOrbit.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.Algebra.Category.CommAlgCat.Fppf
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import TauCeti.LinearAlgebra.Pi.Kernel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.Data.Matrix.Mul
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# `GL_N` modulo the stabilizer of a coordinate subspace is a Grassmannian

Let `R` be a commutative ring and `S` a set of coordinates of `Rᴺ`. Write `F_S` for the coordinate
subspace of the vectors supported on `S`, and let `w` be a weight whose weight parabolic `P_w` is
the stabilizer of `F_S`: `w i < w j` exactly when `i ∉ S` and `j ∈ S`. This file proves that the
orbit map `g ↦ g · F_S` identifies the fppf homogeneous quotient `GL_N / P_w` with the
Grassmannian scheme `Module.Grassmannian.scheme R Rᴺ #Sᶜ` of quotients of rank `#Sᶜ` of `Rᴺ`:

```text
GL_N / P_w ≅ Gr(#Sᶜ, Rᴺ).
```

In particular, the quotient of `GL_(n+1)` by the maximal standard parabolic `P_({a}ᶜ)`, the
stabilizer of the span of `e₀, …, e_a`, is the Grassmannian of direct summands of rank `a + 1`.

The isomorphism comes from the recognition criterion
`TauCeti.CommHopfAlgCat.isIso_fppfHomogeneousQuotientHomEquiv_symm`, not from a bijection on
points over a field. Over an `R`-algebra `A`, the orbit point `g · F_S`
(`TauCeti.GeneralLinear.grassmannianOrbitPoint`) is the translate of `F_S` by `g` for the standard
representation of `GL_N`, in the sense of `TauCeti.Comodule.grassmannianOrbitPoint`. It is the
kernel of `v ↦ (g⁻¹ v)|_(Sᶜ)` (`TauCeti.GeneralLinear.mem_grassmannianOrbitPoint_iff`). Two
matrices give the same point exactly when they differ by a point of the stabilizer
(`TauCeti.GeneralLinear.grassmannianOrbitPoint_eq_iff`). The orbit map is not surjective on points:
a point of the Grassmannian is an orbit point only when its kernel is free with a free complement.
It is so on each standard chart, the open where the images of `#Sᶜ` standard basis vectors form a
basis of the quotient. On such a chart, given by a map `φ` with `φ (e_(σ i)) = eᵢ`, an explicit
automorphism of `Aᴺ` carries `ker φ` onto `F_S`. The standard charts cover `Spec A`
(`Module.Grassmannian.iSup_chartLocus_eq_top`), so every point becomes an orbit point over the
product of the localizations of a finite Zariski cover. That extension is faithfully flat and
finitely presented (`TauCeti.GeneralLinear.exists_faithfullyFlat_grassmannianOrbitPoint_eq`).

The lifting is proved in a relative form, used for flags in
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Flag`: given an invertible `g` and
`U ⊆ S`, a point containing the vectors `g eⱼ`, `j ∈ U`, becomes `g h · F_S` with `h` fixing these
`eⱼ` (`TauCeti.GeneralLinear.exists_faithfullyFlat_grassmannianOrbitPoint_mul_eq`). The charts
used are those at the vectors `g e_(σ i)` with `σ i ∉ U`.

## Main declarations

Unless qualified, the declarations below are in the `TauCeti.GeneralLinear` namespace.

* `coordinateSubspacePoint R S`: the coordinate subspace `F_S`, as an `R`-point of the Grassmannian.
* `grassmannianOrbitPoint R S g`: the point `g · F_S` of the Grassmannian over `A`.
* `grassmannianOrbitPoint_eq_iff`: `g · F_S = g' · F_S` exactly when `g⁻¹ g'` stabilizes `F_S`.
* `map_grassmannianOrbitPoint`: naturality in the value algebra.
* `grassmannianOrbitPoint_mono`: `g · F_S ⊆ g · F_T` for `S ⊆ T`.
* `grassmannianOrbitPoint_mul_of_forall_mulVec_single`: a matrix fixing the `eⱼ`, `j ∈ S`, does
  not move `F_S`.
* `Module.Basis.exists_grassmannianOrbitPoint_eq_of_mem_chart`: a point of a chart at basis
  vectors is `g · F_S` for some invertible matrix `g`.
* `exists_faithfullyFlat_grassmannianOrbitPoint_mul_eq`: a point of the Grassmannian containing
  the vectors `g eⱼ`, `j ∈ U`, becomes `g h · F_S` with `h` fixing these `eⱼ`, after a faithfully
  flat, finitely presented extension.
* `exists_faithfullyFlat_grassmannianOrbitPoint_eq`: every point of the Grassmannian becomes an
  orbit point after a faithfully flat, finitely presented extension.
* `grassmannianOrbitPoints`: the orbit map on functors of points, locally surjective for the fppf
  topology (`isLocallySurjective_grassmannianOrbitPoints`).
* `fppfHomogeneousQuotientIsoGrassmannian`: **`GL_N / P_w` is represented by the Grassmannian
  scheme.**
* `fppfHomogeneousQuotientStandardWeightIsoGrassmannian`: `GL_(n+1)/P_({a}ᶜ)` is the Grassmannian
  of quotients of rank `n - a`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c and Proposition 5.22 for homogeneous quotients.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its standard charts.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §30.1, for the standard parabolics.
-/

public section

open CategoryTheory AlgebraicGeometry Matrix Module Module.Grassmannian TensorProduct

namespace TauCeti.GeneralLinear

universe u v

section OrbitPoint

variable (R : Type u) [CommRing R] {N : ℕ} (S : Finset (Fin N)) {A B : Type v} [CommRing A]
  [Algebra R A] [CommRing B] [Algebra R B]

private theorem rankAtStalk_fun_compl (p : PrimeSpectrum R) :
    rankAtStalk (R := R) ({i // i ∉ S} → R) p = Sᶜ.card := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨p⟩
  rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_compl, Nat.cast_id]

/-- The coordinate subspace `F_S ⊆ Rᴺ` of the vectors supported on `S`, as a point of the
Grassmannian of quotients of rank `#Sᶜ` of `Rᴺ`: the kernel of the restriction to `Sᶜ`. -/
noncomputable def coordinateSubspacePoint : G(Sᶜ.card, Fin N → R; R) :=
  ofSurjective (LinearMap.funLeft R R (Subtype.val : {i // i ∉ S} → Fin N))
    (LinearMap.funLeft_surjective_of_injective R R _ Subtype.val_injective)
    (rankAtStalk_fun_compl R S)

variable {R S} in
/-- A vector lies in `F_S` exactly when it is supported on `S`. -/
@[simp]
theorem mem_coordinateSubspacePoint_iff (v : Fin N → R) :
    v ∈ (coordinateSubspacePoint R S).toSubmodule ↔ ∀ i ∉ S, v i = 0 := by
  simp [coordinateSubspacePoint, funext_iff]

variable {R S} in
/-- A vector of `A ⊗[R] Rᴺ ≅ Aᴺ` lies in the base change of `F_S` exactly when it is supported on
`S`. -/
theorem mem_baseChange_coordinateSubspacePoint_iff (x : A ⊗[R] (Fin N → R)) :
    x ∈ (coordinateSubspacePoint R S).toSubmodule.baseChange A ↔
      ∀ i ∉ S, TensorProduct.piScalarRight R A A (Fin N) x i = 0 := by
  -- restriction to `Sᶜ` commutes with the identifications of `A ⊗[R] Rᴺ` and
  -- `A ⊗[R] R^(Sᶜ)` with `Aᴺ` and `A^(Sᶜ)`
  have h (i : {i // i ∉ S}) : TensorProduct.piScalarRight R A A _
      ((LinearMap.funLeft R R (Subtype.val : {i // i ∉ S} → Fin N)).baseChange A x) i =
        TensorProduct.piScalarRight R A A (Fin N) x i := by
    induction x with
    | tmul a v => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  rw [coordinateSubspacePoint, toSubmodule_ofSurjective,
    ← LinearMap.ker_baseChange_of_surjective A _
      (LinearMap.funLeft_surjective_of_injective R R _ Subtype.val_injective), LinearMap.mem_ker,
    ← (TensorProduct.piScalarRight R A A {i // i ∉ S}).map_eq_zero_iff, funext_iff, Subtype.forall]
  exact forall₂_congr fun i hi ↦ by rw [h, Pi.zero_apply]

/-- **The orbit point `g · F_S`.** For an invertible matrix `g` over `A` and a set `S` of
coordinates, the image under `g` of the coordinate subspace `F_S ⊆ Aᴺ` of the vectors supported on
`S`, as a point of the Grassmannian of quotients of rank `#Sᶜ` of `A ⊗[R] Rᴺ ≅ Aᴺ`. It is the
translate of `coordinateSubspacePoint R S` by `g` for the standard representation of `GL_N`, and the
kernel of `v ↦ (g⁻¹ v)|_(Sᶜ)` (`mem_grassmannianOrbitPoint_iff`). -/
noncomputable def grassmannianOrbitPoint (g : GL (Fin N) A) :
    G(Sᶜ.card, A ⊗[R] (Fin N → R); A) :=
  letI := standardComodule R N
  Comodule.grassmannianOrbitPoint (coordinateSubspacePoint R S) ((pointsMulEquiv N).symm g)

/-- The orbit point `g · F_S` is the translate of `F_S` by `g` for the standard representation. -/
theorem grassmannianOrbitPoint_def (g : GL (Fin N) A) :
    letI := standardComodule R N
    grassmannianOrbitPoint R S g =
      Comodule.grassmannianOrbitPoint (coordinateSubspacePoint R S) ((pointsMulEquiv N).symm g) :=
  (rfl)

variable {R S}

/-- A vector lies in `g · F_S` exactly when `g⁻¹` carries it to a vector supported on `S`. -/
theorem mem_grassmannianOrbitPoint_iff (g : GL (Fin N) A) (x : A ⊗[R] (Fin N → R)) :
    x ∈ (grassmannianOrbitPoint R S g).toSubmodule ↔
      ∀ i ∉ S, ((↑g⁻¹ : Matrix (Fin N) (Fin N) A) *ᵥ
        TensorProduct.piScalarRight R A A (Fin N) x) i = 0 := by
  let := standardComodule R N
  let e := TensorProduct.piScalarRight R A A (Fin N)
  -- in coordinates, the point of `GL_N` given by `g` acts through `g`
  have hg (y : A ⊗[R] (Fin N → R)) :
      e (Comodule.endOfPoint (Fin N → R) ((pointsMulEquiv N).symm g).ofConv y) =
        (↑g : Matrix (Fin N) (Fin N) A) *ᵥ e y := by
    have h := LinearMap.congr_fun (piScalarRight_comp_endOfPoint R N ((pointsMulEquiv N).symm g)) y
    rwa [← pointsMulEquiv_apply, MulEquiv.apply_symm_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply] at h
  rw [grassmannianOrbitPoint, Comodule.toSubmodule_grassmannianOrbitPoint, Submodule.mem_map]
  refine ⟨?_, fun hx ↦ ⟨e.symm ((↑g⁻¹ : Matrix (Fin N) (Fin N) A) *ᵥ e x), ?_, e.injective ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    rw [hg, GeneralLinearGroup.inv_mulVec_mulVec]
    exact (mem_baseChange_coordinateSubspacePoint_iff y).1 hy
  · rwa [mem_baseChange_coordinateSubspacePoint_iff, LinearEquiv.apply_symm_apply]
  · rw [hg, LinearEquiv.apply_symm_apply, GeneralLinearGroup.mulVec_inv_mulVec]

/-- The vector `g eⱼ` lies in `g · F_S` for `j ∈ S`. -/
theorem piScalarRight_symm_mulVec_single_mem_grassmannianOrbitPoint (g : GL (Fin N) A) {j : Fin N}
    (hj : j ∈ S) :
    (TensorProduct.piScalarRight R A A (Fin N)).symm
        ((↑g : Matrix (Fin N) (Fin N) A) *ᵥ Pi.single j 1) ∈
      (grassmannianOrbitPoint R S g).toSubmodule := by
  rw [mem_grassmannianOrbitPoint_iff, LinearEquiv.apply_symm_apply,
    GeneralLinearGroup.inv_mulVec_mulVec]
  exact fun i hi ↦ Pi.single_eq_of_ne (by rintro rfl; exact hi hj) _

/-- **The fibres of the orbit map.** Two invertible matrices `g` and `g'` carry `F_S` to the same
submodule exactly when `g⁻¹ g'` stabilizes `F_S`, that is, when its `(i, j)` entry vanishes for
`i ∉ S` and `j ∈ S`. -/
theorem grassmannianOrbitPoint_eq_iff (g g' : GL (Fin N) A) :
    grassmannianOrbitPoint R S g = grassmannianOrbitPoint R S g' ↔
      ∀ i ∉ S, ∀ j ∈ S, (↑(g⁻¹ * g') : Matrix (Fin N) (Fin N) A) i j = 0 := by
  constructor
  · intro h i hi j hj
    -- `g' eⱼ` lies in `g' · F_S = g · F_S`
    have hx := piScalarRight_symm_mulVec_single_mem_grassmannianOrbitPoint (R := R) g' hj
    rw [← h, mem_grassmannianOrbitPoint_iff, LinearEquiv.apply_symm_apply,
      Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul] at hx
    simpa [Matrix.mulVec_single_one] using hx i hi
  · intro h
    refine (Grassmannian.eq_of_le fun x hx ↦ ?_).symm
    rw [mem_grassmannianOrbitPoint_iff] at hx ⊢
    intro i hi
    set v := TensorProduct.piScalarRight R A A (Fin N) x
    have hv : (↑g⁻¹ : Matrix (Fin N) (Fin N) A) *ᵥ v =
        (↑(g⁻¹ * g') : Matrix (Fin N) (Fin N) A) *ᵥ ((↑g'⁻¹ : Matrix (Fin N) (Fin N) A) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel_right]
    rw [hv, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · rw [h i hi j hj, zero_mul]
    · rw [hx j hj, mul_zero]

/-- **Naturality of the orbit point.** Base change along `f : A →ₐ[R] B` carries `g · F_S` to
`f(g) · F_S`. -/
@[simp]
theorem map_grassmannianOrbitPoint (f : A →ₐ[R] B) (g : GL (Fin N) A) :
    map f (grassmannianOrbitPoint R S g) =
      grassmannianOrbitPoint R S (Matrix.GeneralLinearGroup.map (f : A →+* B) g) := by
  let := standardComodule R N
  rw [grassmannianOrbitPoint, grassmannianOrbitPoint, Comodule.map_grassmannianOrbitPoint,
    mapValue_pointsMulEquiv_symm_apply]

/-- **Orbit points are monotone in the coordinate set.** For `S ⊆ T`, `g · F_S ⊆ g · F_T`. -/
theorem grassmannianOrbitPoint_mono {T : Finset (Fin N)} (hST : S ⊆ T) (g : GL (Fin N) A) :
    (grassmannianOrbitPoint R S g).toSubmodule ≤ (grassmannianOrbitPoint R T g).toSubmodule := by
  intro x hx
  rw [mem_grassmannianOrbitPoint_iff] at hx ⊢
  exact fun i hi ↦ hx i fun h ↦ hi (hST h)

/-- **Matrices fixing a coordinate subspace pointwise do not move it.** If `h` fixes the standard
basis vectors `eⱼ` for `j ∈ S`, then `g h · F_S = g · F_S`. -/
theorem grassmannianOrbitPoint_mul_of_forall_mulVec_single (g h : GL (Fin N) A)
    (hh : ∀ j ∈ S, (↑h : Matrix (Fin N) (Fin N) A) *ᵥ Pi.single j 1 = Pi.single j 1) :
    grassmannianOrbitPoint R S (g * h) = grassmannianOrbitPoint R S g := by
  rw [grassmannianOrbitPoint_eq_iff, _root_.mul_inv_rev, inv_mul_cancel_right]
  intro i hi j hj
  -- the `j`th column of `h⁻¹` is `h⁻¹ eⱼ = h⁻¹ (h eⱼ) = eⱼ`
  have h' := GeneralLinearGroup.inv_mulVec_eq_of_mulVec_eq (hh j hj)
  rw [Matrix.mulVec_single_one_eq_single_one_iff] at h'
  rw [h' i, Matrix.one_apply_ne (by rintro rfl; exact hi hj)]

end OrbitPoint

section Lift

variable {R : Type u} [CommRing R] {N : ℕ} {S U : Finset (Fin N)} {A : Type v} [CommRing A]
  [Algebra R A]

/-- **Chart points are translated orbit points, relative to a fixed subspace.** Let `g` be an
invertible matrix and `U ⊆ S`. A point `W` containing the vectors `g eⱼ` for `j ∈ U`, in the chart
at vectors `g e_(σ i)`, is `g h · F_S` for some invertible matrix `h` fixing the
`eⱼ` for `j ∈ U`. -/
theorem exists_grassmannianOrbitPoint_mul_eq_of_mem_chart (hUS : U ⊆ S) (g : GL (Fin N) A)
    (W : G(Sᶜ.card, A ⊗[R] (Fin N → R); A)) (σ : Fin Sᶜ.card → Fin N)
    (hW : W ∈ chart A fun i ↦ (TensorProduct.piScalarRight R A A (Fin N)).symm
      ((↑g : Matrix (Fin N) (Fin N) A) *ᵥ Pi.single (σ i) 1))
    (hU : ∀ j ∈ U, (TensorProduct.piScalarRight R A A (Fin N)).symm
      ((↑g : Matrix (Fin N) (Fin N) A) *ᵥ Pi.single j 1) ∈ W.toSubmodule) :
    ∃ h : GL (Fin N) A, grassmannianOrbitPoint R S (g * h) = W ∧
      ∀ j ∈ U, (↑h : Matrix (Fin N) (Fin N) A) *ᵥ Pi.single j 1 = Pi.single j 1 := by
  let e := TensorProduct.piScalarRight R A A (Fin N)
  let φ := (chartEquiv A _ ⟨W, hW⟩).val
  have hφW (x : A ⊗[R] (Fin N → R)) : φ x = 0 ↔ x ∈ W.toSubmodule := by
    rw [← LinearMap.mem_ker, ker_chartEquiv_apply]
  -- `ψ = φ ∘ g` has kernel `g⁻¹ W`, sends `e_(σ i)` to `eᵢ`, and kills the `eⱼ`, `j ∈ U`
  obtain ⟨k, hk, hkU⟩ := LinearMap.exists_linearEquiv_forall_eq_zero_iff S U hUS rfl σ
    (φ ∘ₗ e.symm.toLinearMap ∘ₗ (↑g : Matrix (Fin N) (Fin N) A).mulVecLin)
    (fun i ↦ (chartEquiv A _ ⟨W, hW⟩).property i) fun j hj ↦ (hφW _).mpr (hU j hj)
  let h : GL (Fin N) A :=
    (GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv k))⁻¹
  have hh (v : Fin N → A) : (↑h⁻¹ : Matrix (Fin N) (Fin N) A) *ᵥ v = k v := by
    rw [inv_inv, ← Matrix.mulVecLin_apply, ← GeneralLinearGroup.toLin_apply,
      MulEquiv.apply_symm_apply]
    exact congrFun (LinearMap.GeneralLinearGroup.coe_ofLinearEquiv k) v
  refine ⟨h, Grassmannian.ext ?_, fun j hj ↦ ?_⟩
  · ext x
    rw [mem_grassmannianOrbitPoint_iff, _root_.mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, hh, hk, ← hφW]
    -- unfold the composite `ψ = φ ∘ e⁻¹ ∘ g` applied to `g⁻¹ (e x)`
    change φ (e.symm ((↑g : Matrix (Fin N) (Fin N) A) *ᵥ
      ((↑g⁻¹ : Matrix (Fin N) (Fin N) A) *ᵥ e x))) = 0 ↔ φ x = 0
    rw [GeneralLinearGroup.mulVec_inv_mulVec, LinearEquiv.symm_apply_apply]
  · -- `h eⱼ = h (h⁻¹ eⱼ) = eⱼ`, as `h⁻¹ eⱼ = k eⱼ = eⱼ`
    conv_lhs => rw [← hkU j hj, ← hh]
    rw [GeneralLinearGroup.mulVec_inv_mulVec]

/-- **Points of a chart at basis vectors are orbit points.** Let `b` be a basis of
`A ⊗[R] Rᴺ ≅ Aᴺ`. A point of the Grassmannian over `A` in the chart at the vectors `b (σ i)` is
`g · F_S` for some invertible matrix `g` over `A`. -/
theorem _root_.Module.Basis.exists_grassmannianOrbitPoint_eq_of_mem_chart
    (b : Basis (Fin N) A (A ⊗[R] (Fin N → R)))
    (σ : Fin Sᶜ.card → Fin N) {W : G(Sᶜ.card, A ⊗[R] (Fin N → R); A)} (hW : W ∈ chart A (b ∘ σ)) :
    ∃ g : GL (Fin N) A, grassmannianOrbitPoint R S g = W := by
  let e := TensorProduct.piScalarRight R A A (Fin N)
  -- the matrix `g₀` with columns `e (b j)`
  let g₀ : GL (Fin N) A := (Pi.basisFun A (Fin N)).toGL (b.equivFun.symm.trans e)
  have hg₀ (j : Fin N) : e.symm ((↑g₀ : Matrix (Fin N) (Fin N) A) *ᵥ Pi.single j 1) = b j := by
    rw [Basis.val_toGL_basisFun_mulVec]
    simp
  obtain ⟨h, hh, -⟩ := exists_grassmannianOrbitPoint_mul_eq_of_mem_chart (Finset.empty_subset S)
    g₀ W σ (by simpa only [e, hg₀, Function.comp_def] using hW)
    fun _ hj ↦ (Finset.notMem_empty _ hj).elim
  exact ⟨g₀ * h, hh⟩

/-- **Relative lifts exist Zariski-locally.** Let `g` be an invertible matrix, `U ⊆ S`, and `W` a
point of the Grassmannian containing the vectors `g eⱼ` for `j ∈ U`. There are finitely many
elements of `A` generating the unit ideal such that, for each of them `c`, the image of `W` over
`A[1/c]` is `g h · F_S` for an invertible matrix `h` fixing the `eⱼ` for `j ∈ U`. -/
theorem exists_span_eq_top_forall_exists_grassmannianOrbitPoint_mul_eq (hUS : U ⊆ S)
    (g : GL (Fin N) A) (W : G(Sᶜ.card, A ⊗[R] (Fin N → R); A))
    (hU : ∀ j ∈ U, (TensorProduct.piScalarRight R A A (Fin N)).symm
      ((↑g : Matrix (Fin N) (Fin N) A) *ᵥ Pi.single j 1) ∈ W.toSubmodule) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ c ∈ s,
      ∃ h : GL (Fin N) (Localization.Away c),
        grassmannianOrbitPoint R S
            (GeneralLinearGroup.map (algebraMap A (Localization.Away c)) g * h) =
          map (IsScalarTower.toAlgHom R A (Localization.Away c)) W ∧
        ∀ j ∈ U, (↑h : Matrix (Fin N) (Fin N) (Localization.Away c)) *ᵥ Pi.single j 1 =
          Pi.single j 1 := by
  let e := TensorProduct.piScalarRight R A A (Fin N)
  let v : Fin N → A ⊗[R] (Fin N → R) :=
    fun j ↦ e.symm ((↑g : Matrix (Fin N) (Fin N) A) *ᵥ Pi.single j 1)
  have hv : W.toSubmodule ⊔ Submodule.span A (Set.range v) = ⊤ := by
    apply (Submodule.eq_top_iff_forall_basis_mem
      ((Pi.basisFun A (Fin N)).map
        ((GeneralLinearGroup.toLin g).toLinearEquiv.trans e.symm))).mpr
    intro j
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    refine ⟨j, ?_⟩
    simp [v, Basis.map_apply]
  have h := iSup_chartLocus_eq_top W v hv
  rw [Ideal.iSup_eq_span, Ideal.span_eq_top_iff_finite] at h
  obtain ⟨s, hs, hspan⟩ := h
  refine ⟨s, hspan, fun c hc ↦ ?_⟩
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs hc)
  let f := IsScalarTower.toAlgHom R A (Localization.Away c)
  -- the images of the vectors `g eⱼ` over `A[1/c]` are the vectors `f(g) eⱼ`
  have hf (j : Fin N) : f.toLinearMap.rTensor (Fin N → R)
      (e.symm ((↑g : Matrix (Fin N) (Fin N) A) *ᵥ Pi.single j 1)) =
      (TensorProduct.piScalarRight R (Localization.Away c) (Localization.Away c) (Fin N)).symm
        ((↑(GeneralLinearGroup.map (algebraMap A (Localization.Away c)) g) :
          Matrix (Fin N) (Fin N) (Localization.Away c)) *ᵥ Pi.single j 1) := by
    rw [LinearEquiv.eq_symm_apply, TensorProduct.piScalarRight_rTensor A,
      LinearEquiv.apply_symm_apply]
    ext i
    simp [f]
  have hW := (map_mem_chart_iff_rTensor f W (v ∘ y)).mpr <|
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hy)
      (IsLocalization.Away.algebraMap_isUnit c)
  simp only [Function.comp_apply, v, hf] at hW
  refine exists_grassmannianOrbitPoint_mul_eq_of_mem_chart hUS _ _ y hW fun j hj ↦ ?_
  rw [← hf]
  exact rTensor_mem_map f (hU j hj)

variable (R S) in
/-- **Relative lifts exist fppf-locally.** Let `g` be an invertible matrix, `U ⊆ S`, and `W` a
point of the Grassmannian of quotients of rank `#Sᶜ` of `A ⊗[R] Rᴺ` containing the vectors `g eⱼ`
for `j ∈ U`. After a faithfully flat, finitely presented extension `φ : A → B`, the point `W`
becomes `φ(g) h · F_S` for an invertible matrix `h` fixing the `eⱼ` for `j ∈ U`. -/
theorem exists_faithfullyFlat_grassmannianOrbitPoint_mul_eq (hUS : U ⊆ S) (g : GL (Fin N) A)
    (W : G(Sᶜ.card, A ⊗[R] (Fin N → R); A))
    (hU : ∀ j ∈ U, (TensorProduct.piScalarRight R A A (Fin N)).symm
      ((↑g : Matrix (Fin N) (Fin N) A) *ᵥ Pi.single j 1) ∈ W.toSubmodule) :
    ∃ (B : CommAlgCat.{v} R) (φ : A →ₐ[R] B) (h : GL (Fin N) B),
      φ.toRingHom.FaithfullyFlat ∧ φ.toRingHom.FinitePresentation ∧
        grassmannianOrbitPoint R S (GeneralLinearGroup.map (φ : A →+* B) g * h) = map φ W ∧
        ∀ j ∈ U, (↑h : Matrix (Fin N) (Fin N) B) *ᵥ Pi.single j 1 = Pi.single j 1 := by
  obtain ⟨s, hs, h⟩ := exists_span_eq_top_forall_exists_grassmannianOrbitPoint_mul_eq hUS g W hU
  choose h hh hhU using h
  let L : s → Type v := fun c ↦ Localization.Away (c : A)
  let φ : A →ₐ[R] ∀ c, L c := AlgHom.pi fun c ↦ IsScalarTower.toAlgHom R A (L c)
  -- the matrix over the product whose components are the local lifts
  let H : GL (Fin N) (∀ c, L c) := (GeneralLinearGroup.piEquiv L).symm fun c ↦ h c c.property
  have hH (c : s) : GeneralLinearGroup.map (Pi.evalAlgHom R L c : (∀ c, L c) →+* L c) H =
      h c c.property := by
    ext i j
    simp [H, GeneralLinearGroup.map_apply, GeneralLinearGroup.piEquiv_symm_apply]
  obtain ⟨hflat, hfp⟩ := AlgHom.faithfullyFlat_finitePresentation_pi_localizationAway R s hs
  refine ⟨CommAlgCat.of R (∀ c, L c), φ, H, hflat, hfp, ?_, fun j hj ↦ ?_⟩
  · refine eq_of_forall_map_evalAlgHom fun c ↦ ?_
    have hg : GeneralLinearGroup.map (Pi.evalAlgHom R L c : (∀ c, L c) →+* L c)
        (GeneralLinearGroup.map (φ : A →+* ∀ c, L c) g) =
          GeneralLinearGroup.map (algebraMap A (L c)) g := by
      ext i j
      simp [φ, GeneralLinearGroup.map_apply]
    rw [map_grassmannianOrbitPoint, map_mul, hH, hg, ← Grassmannian.map_comp]
    -- evaluating the product map `φ` at `c` is the localization map
    exact hh c c.property
  · -- the `j`th column of `H` is the family of the `j`th columns of the local lifts
    apply Matrix.mulVec_single_one_eq_single_one_iff.mpr
    intro i
    funext c
    have hc := Matrix.mulVec_single_one_eq_single_one_iff.mp (hhU c c.property j hj) i
    have he := congrArg (fun M : GL (Fin N) (L c) ↦ (↑M : Matrix (Fin N) (Fin N) (L c)) i j) (hH c)
    have hOne := GeneralLinearGroup.map_apply (Pi.evalRingHom L c) i j
      (1 : GL (Fin N) (∀ c, L c))
    simp only [map_one, GeneralLinearGroup.coe_one] at hOne
    exact he.trans (hc.trans hOne)

variable (R S) in
/-- **Points of the Grassmannian lift to `GL_N` fppf-locally.** Every point `W` of the
Grassmannian of quotients of rank `#Sᶜ` of `A ⊗[R] Rᴺ` becomes an orbit point `g · F_S` after a
faithfully flat, finitely presented extension of `A`: the product of the localizations of a finite
Zariski cover of `Spec A` by standard charts. -/
theorem exists_faithfullyFlat_grassmannianOrbitPoint_eq
    (W : G(Sᶜ.card, A ⊗[R] (Fin N → R); A)) :
    ∃ (B : CommAlgCat.{v} R) (φ : A →ₐ[R] B) (g : GL (Fin N) B),
      φ.toRingHom.FaithfullyFlat ∧ φ.toRingHom.FinitePresentation ∧
        grassmannianOrbitPoint R S g = map φ W := by
  obtain ⟨B, φ, g, hflat, hfp, hg, -⟩ := exists_faithfullyFlat_grassmannianOrbitPoint_mul_eq R S
    (Finset.empty_subset S) 1 W fun _ h ↦ (Finset.notMem_empty _ h).elim
  exact ⟨B, φ, g, hflat, hfp, by rwa [map_one, one_mul] at hg⟩

end Lift

section Quotient

open Opposite

variable (R : Type u) [CommRing R] {N : ℕ} (S : Finset (Fin N))

variable {R} in
/-- The orbit point `g · F_S` of a point `g` of `GL_N` with values in `A`, as an `A`-valued point
of the Grassmannian scheme over `Spec R`. -/
private noncomputable def grassmannianOrbitHom {A : CommAlgCat.{u} R}
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) :
    (algSpec (.of R)).obj (op A) ⟶ Over.mk (Grassmannian.toSpec R (Fin N → R) Sᶜ.card) :=
  Over.homMk (toSchemeHom (grassmannianOrbitPoint R S (pointsMulEquiv N g)))
    (toSchemeHom_toSpec _)

variable {R S} in
private theorem grassmannianOrbitHom_mapValue {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) :
    grassmannianOrbitHom S (AlgHom.mapValue (H := coordinateHopfAlgebra R N) φ.hom g) =
      (algSpec (.of R)).map φ.op ≫ grassmannianOrbitHom S g := by
  refine Over.OverMorphism.ext ?_
  -- `φ` is `CommAlgCat.ofHom φ.hom` up to eta, the form `algSpec_map_left_ofAlgHom` rewrites
  change toSchemeHom _ = ((algSpec (.of R)).map (CommAlgCat.ofHom φ.hom).op).left ≫ toSchemeHom _
  rw [algSpec_map_left_ofAlgHom, pointsMulEquiv_mapValue, ← map_grassmannianOrbitPoint]
  exact toSchemeHom_map _ _

variable {R S} in
private theorem grassmannianOrbitHom_eq_iff {α : Type*} [LinearOrder α] {w : Fin N → α}
    (hw : ∀ i j, w i < w j ↔ i ∉ S ∧ j ∈ S) {A : CommAlgCat.{u} R}
    (g g' : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) :
    grassmannianOrbitHom S g = grassmannianOrbitHom S g' ↔
      g⁻¹ * g' ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w) A := by
  refine Iff.trans ?_
    (mem_weightParabolicDefiningPointsSubgroup_iff_blockTriangular R w (A := A) (g⁻¹ * g')).symm
  rw [map_mul, map_inv]
  refine ⟨fun h ↦ ?_, fun h ↦ Over.OverMorphism.ext ?_⟩
  · have h := toSchemeHom_injective (congrArg Over.Hom.left h)
    rw [grassmannianOrbitPoint_eq_iff] at h
    intro i j hij
    have hij := (hw i j).mp (OrderDual.toDual_lt_toDual.mp hij)
    exact h i hij.1 j hij.2
  · refine congrArg toSchemeHom ((grassmannianOrbitPoint_eq_iff _ _).mpr fun i hi j hj ↦ ?_)
    exact h (OrderDual.toDual_lt_toDual.mpr ((hw i j).mpr ⟨hi, hj⟩))

/-- **The orbit map of `F_S` on functors of points.** A point `g` of `GL_N` with values in an
`R`-algebra `A` is sent to the point `g · F_S` of the Grassmannian scheme of quotients of rank `#Sᶜ`
of `Rᴺ`. -/
noncomputable def grassmannianOrbitPoints :
    HopfAlgebra.pointsPresheaf (coordinateHopfAlgebra R N) ⋙ uliftFunctor.{u + 1, u} ⟶
      (CommAlgCat.pointsSheaf (Over.mk (Grassmannian.toSpec R (Fin N → R) Sᶜ.card))).obj where
  app A := ↾fun g ↦ ULift.up (grassmannianOrbitHom S g.down)
  naturality A B χ := by
    ext ⟨g⟩
    exact congrArg ULift.up (grassmannianOrbitHom_mapValue χ.unop.unop g)

/-- The orbit map of `F_S` sends a point `g` of `GL_N` to the morphism classifying `g · F_S`. -/
theorem grassmannianOrbitPoints_app_apply (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A.unop.unop) :
    ((grassmannianOrbitPoints R S).app A (ULift.up g)).down.left =
      toSchemeHom (grassmannianOrbitPoint R S (pointsMulEquiv N g)) :=
  (rfl)

/-- **The orbit map is an fppf epimorphism.** Every point of the Grassmannian lifts to `GL_N`
after a faithfully flat, finitely presented extension of its value algebra
(`exists_faithfullyFlat_grassmannianOrbitPoint_eq`). -/
instance isLocallySurjective_grassmannianOrbitPoints :
    Presheaf.IsLocallySurjective (CommAlgCat.fppfTopology R) (grassmannianOrbitPoints R S) where
  imageSieve_mem {U} y := by
    obtain ⟨y⟩ := y
    obtain ⟨W, hW⟩ := (schemeHomEquiv R (Fin N → R) Sᶜ.card U.unop).surjective
      ⟨y.left, Over.w y⟩
    obtain ⟨B, φ, g, hflat, hfp, hg⟩ := exists_faithfullyFlat_grassmannianOrbitPoint_eq R S W
    refine GrothendieckTopology.superset_covering _ ?_
      (CommAlgCat.generate_singleton_op_mem_fppfTopology (CommAlgCat.ofHom φ) hflat hfp)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    refine ⟨ULift.up ((pointsMulEquiv N).symm g), congrArg ULift.up (Over.OverMorphism.ext ?_)⟩
    -- unfold the orbit map and the restriction of points of the sheaf (`pointsSheaf_obj_map`)
    change toSchemeHom (grassmannianOrbitPoint R S (pointsMulEquiv N ((pointsMulEquiv N).symm g))) =
      ((algSpec (.of R)).map (CommAlgCat.ofHom φ).op).left ≫ y.left
    rw [MulEquiv.apply_symm_apply, hg, algSpec_map_left_ofAlgHom, toSchemeHom_map,
      ← coe_schemeHomEquiv_apply, hW]
    -- The subtype projection of ⟨y.left, Over.w y⟩ is y.left.
    rfl

variable {α : Type*} [LinearOrder α] (w : Fin N → α) (hw : ∀ i j, w i < w j ↔ i ∉ S ∧ j ∈ S)

/-- The orbit map of `F_S`, descended to the fppf homogeneous quotient `GL_N / P_w` by the
weight parabolic of a weight `w` cutting out the stabilizer of `F_S`. -/
noncomputable def fppfHomogeneousQuotientToGrassmannian :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w) ⟶
      CommAlgCat.pointsSheaf (Over.mk (Grassmannian.toSpec R (Fin N → R) Sᶜ.card)) :=
  (CommHopfAlgCat.fppfHomogeneousQuotientHomEquiv _ _ _).symm
    ⟨grassmannianOrbitPoints R S, fun _ g n ↦ congrArg ULift.up
      ((grassmannianOrbitHom_eq_iff hw _ _).mpr (by simp))⟩

/-- The descended orbit map restricts to the orbit map along the quotient projection. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientToGrassmannian :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w) ≫
      (fppfHomogeneousQuotientToGrassmannian R S w hw).hom = grassmannianOrbitPoints R S :=
  CommHopfAlgCat.fppfHomogeneousQuotientHomEquiv_symm_apply _ _ _ _ _

instance isIso_fppfHomogeneousQuotientToGrassmannian :
    IsIso (fppfHomogeneousQuotientToGrassmannian R S w hw) :=
  CommHopfAlgCat.isIso_fppfHomogeneousQuotientHomEquiv_symm _ _ _ _ _ fun _ g g' h ↦
    (grassmannianOrbitHom_eq_iff hw g g').mp (congrArg ULift.down h)

/-- **`GL_N / P` is the Grassmannian.** Over every commutative ring `R`, let `S` be a set of
coordinates and `w` a weight whose weight parabolic `P_w` is the stabilizer of the coordinate
subspace `F_S` spanned by the `e_i` with `i ∈ S`, that is, `w i < w j` exactly when `i ∉ S` and
`j ∈ S`. Then `g ↦ g · F_S` identifies the fppf homogeneous quotient `GL_N / P_w` with the sheaf
of points of the Grassmannian scheme of quotients of rank `#Sᶜ` of `Rᴺ`. -/
noncomputable def fppfHomogeneousQuotientIsoGrassmannian :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w) ≅
      CommAlgCat.pointsSheaf (Over.mk (Grassmannian.toSpec R (Fin N → R) Sᶜ.card)) :=
  asIso (fppfHomogeneousQuotientToGrassmannian R S w hw)

@[simp]
theorem fppfHomogeneousQuotientIsoGrassmannian_hom :
    (fppfHomogeneousQuotientIsoGrassmannian R S w hw).hom =
      fppfHomogeneousQuotientToGrassmannian R S w hw :=
  (rfl)

variable {n : ℕ} in
/-- **`GL_(n+1)/P_({a}ᶜ)` is a Grassmannian.** The maximal standard parabolic `P_({a}ᶜ)`, whose
Levi label omits only the simple reflection `a`, is the stabilizer of the coordinate subspace
spanned by `e₀, …, e_a`. So `GL_(n+1)/P_({a}ᶜ)` is the Grassmannian of quotients of `R^(n+1)` of
rank `n - a`, that is, of the direct summands of rank `a + 1`. -/
noncomputable def fppfHomogeneousQuotientStandardWeightIsoGrassmannian (a : Fin n) :
    CommHopfAlgCat.fppfHomogeneousQuotient (coordinateHopfAlgebra R (n + 1))
        (weightParabolicDefiningHopfIdeal R (standardWeight ({a}ᶜ : Finset (Fin n)))) ≅
      CommAlgCat.pointsSheaf (Over.mk (Grassmannian.toSpec R (Fin (n + 1) → R) (n - a))) :=
  fppfHomogeneousQuotientIsoGrassmannian R _ _ (standardWeight_compl_singleton_lt_iff a) ≪≫
    eqToIso (congrArg (fun r ↦ CommAlgCat.pointsSheaf
        (Over.mk (Grassmannian.toSpec R (Fin (n + 1) → R) r)))
      (by simp [Finset.card_compl, Fin.card_Iic]))

variable {n : ℕ} in
/-- The isomorphism `GL_(n+1)/P_({a}ᶜ) ≅ Gr(n - a, R^(n+1))` is the orbit map of the coordinate
subspace spanned by `e₀, …, e_a`, followed by the identification of its quotient rank
`#(Iic a)ᶜ` with `n - a`. -/
@[simp]
theorem fppfHomogeneousQuotientStandardWeightIsoGrassmannian_hom (a : Fin n) :
    (fppfHomogeneousQuotientStandardWeightIsoGrassmannian R a).hom =
      fppfHomogeneousQuotientToGrassmannian R _ _ (standardWeight_compl_singleton_lt_iff a) ≫
        eqToHom (congrArg (fun r ↦ CommAlgCat.pointsSheaf
            (Over.mk (Grassmannian.toSpec R (Fin (n + 1) → R) r)))
          (by simp [Finset.card_compl, Fin.card_Iic])) :=
  (rfl)

end Quotient

end TauCeti.GeneralLinear
