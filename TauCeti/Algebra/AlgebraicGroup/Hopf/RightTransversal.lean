/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.AlgebraicGroup.Hopf.RestrictTranslation
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.RingTheory.Idempotents.Connected.Pi

/-!
# Right transversals of a subgroup of an affine group scheme

Let `N → L` be a homomorphism from an affine monoid scheme to an affine group scheme over `R`, with
coordinate rings `D` and `C`, and let `f : C → D` be the restriction of functions. This file defines
when a finite family `s i` of `R`-points of `L` is a right transversal of `N`: the map
`N × ι → L`, `(n, i) ↦ n * s i`, is an isomorphism, so that `L` is the disjoint union of the cosets
`N * s i`. Functions on `L`, with values in any module, are then families of functions on `N`.

For a finite group `Γ` that acts on an affine group scheme `N`, the elements of `Γ` are a right
transversal of `N` in `N ⋊ Γ` (`TauCeti.ConstantGroup.IsSplitExtension.isRightTransversal`).

## Main definitions

* `BialgHom.IsRightTransversal`: the condition above.
* `BialgHom.IsRightTransversal.algEquiv`: the coordinate ring of `L` is `ι → D`.
* `BialgHom.IsRightTransversal.extendByZero`: the extension by zero of a function on `N` from the
  coset `N * s i` to `L`.
* `BialgHom.IsRightTransversal.tensorEquiv`: the functions on `L` with values in a module `M` are
  the families of functions on `N` with values in `M`.

## Main results

* `BialgHom.IsRightTransversal.tensor_ext`: functions on `L` are equal if they agree on each coset.
* `BialgHom.IsRightTransversal.rTensor_comp_comul_comp_extendByZero`,
  `BialgHom.IsRightTransversal.lTensor_comp_comul_comp_extendByZero`: extension by zero from a coset
  commutes with the left translations by `N`, and extension by zero from `N` commutes with the right
  translations by `N`.
* `BialgHom.IsRightTransversal.bijective_map_comp_comul`: restriction to `N` and evaluation at the
  points `s i` give a product decomposition of the coordinate ring of `L`.
* `BialgHom.IsRightTransversal.mul_injective`: over a nontrivial algebra, `n * s i` determines `n`
  and `i`.
* `BialgHom.IsRightTransversal.exists_mul_eq`: over an algebra with connected spectrum, each point
  of `L` lies in one of the cosets.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.6, for the case of a semidirect product.
-/

public section

open TensorProduct WithConv

namespace BialgHom

variable {R C D ι : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
  [Bialgebra R D]

/-- **Right transversals.** Let `N → L` be a homomorphism with restriction of functions
`f : C → D`. The points `s i` of `L` are a right transversal of `N` if `x ↦ (i ↦ (n ↦ x (n * s i)))`
is a bijection from the functions on `L` to the families of functions on `N`. For a finite `ι` this
says that the map `N × ι → L`, `(n, i) ↦ n * s i`, is an isomorphism. -/
def IsRightTransversal (f : C →ₐc[R] D) (s : ι → WithConv (C →ₐ[R] R)) : Prop :=
  Function.Bijective fun (x : C) (i : ι) ↦ f.restrictMulRight (s i) x

variable {f : C →ₐc[R] D} {s : ι → WithConv (C →ₐ[R] R)}

/-- The definition of a right transversal. -/
theorem isRightTransversal_iff : f.IsRightTransversal s ↔
    Function.Bijective fun (x : C) (i : ι) ↦ f.restrictMulRight (s i) x :=
  .rfl

/-- The identity of `L` is a right transversal of `L` in `L`. -/
theorem isRightTransversal_id [Unique ι] :
    (BialgHom.id R C).IsRightTransversal fun _ : ι ↦ 1 :=
  isRightTransversal_iff.mpr ⟨fun x y h ↦ by simpa using congrFun h default,
    fun y ↦ ⟨y default, funext fun i ↦ by simp [Unique.eq_default i]⟩⟩

namespace IsRightTransversal

variable (hs : f.IsRightTransversal s)

/-- If the points `s i` are a right transversal of `N`, then a function on `L` is a family of
functions on `N`. -/
noncomputable def algEquiv : C ≃ₐ[R] (ι → D) :=
  .ofBijective (AlgHom.pi fun i ↦ f.restrictMulRight (s i)) (isRightTransversal_iff.mp hs)

/-- The component at `i` of the function `x` on `L` is `n ↦ x (n * s i)`. -/
@[simp]
theorem algEquiv_apply (x : C) (i : ι) : hs.algEquiv x i = f.restrictMulRight (s i) x :=
  (rfl)

/-- The component at `i` of `algEquiv`, as a linear map, is `x ↦ (n ↦ x (n * s i))`. -/
@[simp]
theorem proj_comp_toLinearMap_algEquiv (i : ι) :
    LinearMap.proj i ∘ₗ hs.algEquiv.toLinearMap = (f.restrictMulRight (s i)).toLinearMap :=
  LinearMap.ext fun x ↦ hs.algEquiv_apply x i

/-- The function on `L` given by a family `y` of functions on `N` is `n * s i ↦ y i n`. -/
@[simp]
theorem restrictMulRight_algEquiv_symm (y : ι → D) (i : ι) :
    f.restrictMulRight (s i) (hs.algEquiv.symm y) = y i := by
  rw [← hs.algEquiv_apply, AlgEquiv.apply_symm_apply]

section ExtendByZero

/-- **Extension by zero.** A function `y` on `N` gives the function on `L` which is `n * s i ↦ y n`
on the coset `N * s i` and `0` on the other cosets. -/
noncomputable def extendByZero (i : ι) : D →ₗ[R] C :=
  letI := Classical.decEq ι
  hs.algEquiv.symm.toLinearMap ∘ₗ LinearMap.single R (fun _ : ι ↦ D) i

/-- The restrictions of `extendByZero i y` to the cosets of `N`. -/
@[simp]
theorem restrictMulRight_extendByZero [DecidableEq ι] (i j : ι) (y : D) :
    f.restrictMulRight (s j) (hs.extendByZero i y) = if j = i then y else 0 := by
  rw [extendByZero, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    restrictMulRight_algEquiv_symm, LinearMap.single_apply]
  -- `extendByZero` uses the classical decidability of equality on `ι`; `convert` identifies it with
  -- the given one.
  convert Pi.single_apply i y j

/-- The restrictions of `extendByZero i y` to the cosets of `N`, as linear maps in `y`. -/
theorem restrictMulRight_comp_extendByZero [DecidableEq ι] (i j : ι) :
    (f.restrictMulRight (s j)).toLinearMap ∘ₗ hs.extendByZero i = if j = i then .id else 0 := by
  ext y
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, restrictMulRight_extendByZero]
  split_ifs <;> simp

/-- If `s i` is the identity, then the coset `N * s i` is `N`, and `extendByZero i y` restricts to
`y` on `N`. -/
@[simp]
theorem apply_extendByZero {i : ι} (hi : s i = 1) (y : D) : f (hs.extendByZero i y) = y := by
  classical
  simpa [hi] using hs.restrictMulRight_extendByZero i i y

/-- The function `extendByZero i 1` is the indicator function of the coset `N * s i`, and its
product with `x` is the extension by zero of the restriction of `x`. -/
theorem extendByZero_restrictMulRight (i : ι) (x : C) :
    hs.extendByZero i (f.restrictMulRight (s i) x) = x * hs.extendByZero i 1 := by
  classical
  refine hs.algEquiv.injective (funext fun j ↦ ?_)
  simp only [algEquiv_apply, map_mul, restrictMulRight_extendByZero]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]

/-- If `s i` is the identity, then extending the restriction of `x` to `N` by zero multiplies `x` by
the indicator function of `N`. -/
theorem extendByZero_apply {i : ι} (hi : s i = 1) (x : C) :
    hs.extendByZero i (f x) = x * hs.extendByZero i 1 := by
  simpa [hi] using hs.extendByZero_restrictMulRight i x

/-- If `s i` is the identity, then `extendByZero i y` has the same value at the identity as `y`. -/
theorem counit_comp_extendByZero {i : ι} (hi : s i = 1) :
    Coalgebra.counit ∘ₗ hs.extendByZero i = Coalgebra.counit (R := R) (A := D) := by
  ext y
  rw [LinearMap.comp_apply, ← CoalgHomClass.counit_comp_apply f, hs.apply_extendByZero hi]

end ExtendByZero

section Tensor

variable [Finite ι] {M : Type*} [AddCommMonoid M] [Module R M]

variable (M) in
/-- An element of `M ⊗ C`, that is, a function on `L` with values in `M`, is a family of functions
on `N` with values in `M`. -/
noncomputable def tensorEquiv : M ⊗[R] C ≃ₗ[R] (ι → M ⊗[R] D) := by
  classical
  let := Fintype.ofFinite ι
  exact (hs.algEquiv.toLinearEquiv.lTensor M).trans (piRight R R M fun _ : ι ↦ D)

/-- The component at `i` of a function `l ↦ t l` on `L` is `n ↦ t (n * s i)`. -/
@[simp]
theorem tensorEquiv_apply (t : M ⊗[R] C) (i : ι) :
    hs.tensorEquiv M t i = (f.restrictMulRight (s i)).toLinearMap.lTensor M t := by
  induction t with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul m x => simp [tensorEquiv]

/-- The function on `L` with values in `M` given by a family `t` of functions on `N` is
`n * s i ↦ t i n`. -/
@[simp]
theorem lTensor_restrictMulRight_tensorEquiv_symm (t : ι → M ⊗[R] D) (i : ι) :
    (f.restrictMulRight (s i)).toLinearMap.lTensor M ((hs.tensorEquiv M).symm t) = t i := by
  rw [← hs.tensorEquiv_apply, LinearEquiv.apply_symm_apply]

include hs in
/-- Two functions on `L` with values in `M` are equal if they agree on each coset `N * s i`. -/
theorem tensor_ext {t t' : M ⊗[R] C}
    (h : ∀ i, (f.restrictMulRight (s i)).toLinearMap.lTensor M t =
      (f.restrictMulRight (s i)).toLinearMap.lTensor M t') : t = t' :=
  (hs.tensorEquiv M).injective <| funext fun i ↦ by simpa using h i

/-- Extension by zero commutes with the left translations by `N`. -/
theorem rTensor_comp_comul_comp_extendByZero (i : ι) :
    (f.toCoalgHom : C →ₗ[R] D).rTensor C ∘ₗ Coalgebra.comul ∘ₗ hs.extendByZero i =
      (hs.extendByZero i).lTensor D ∘ₗ Coalgebra.comul := by
  classical
  refine LinearMap.ext fun y ↦ hs.tensor_ext fun j ↦ ?_
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.lTensor_comp_apply, hs.restrictMulRight_comp_extendByZero,
    ← CoalgHom.toLinearMap_eq_ofClass, toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap,
    ← f.comul_restrictMulRight, restrictMulRight_extendByZero]
  split_ifs <;> simp

/-- The indicator function `e` of `N`, which is `extendByZero i 1` if `s i = 1`, satisfies
`e p * e (p * q) = e p * e q` for points `p`, `q` of `L`, by left invariance under `N`. -/
private theorem apply_mul_apply_mul_extendByZero_one {i : ι} (hi : s i = 1) {A : Type*}
    [CommSemiring A] [Algebra R A] (p q : WithConv (C →ₐ[R] A)) :
    p.ofConv (hs.extendByZero i 1) * (p * q).ofConv (hs.extendByZero i 1) =
      p.ofConv (hs.extendByZero i 1) * q.ofConv (hs.extendByZero i 1) := by
  let L : D ⊗[R] C →ₗ[R] A := LinearMap.mul' R A ∘ₗ
    TensorProduct.map (p.ofConv.toLinearMap ∘ₗ hs.extendByZero i) q.ofConv.toLinearMap
  have hL (t : C ⊗[R] C) : p.ofConv (hs.extendByZero i 1) *
      Algebra.TensorProduct.lift p.ofConv q.ofConv (fun _ _ ↦ .all ..) t =
        L ((f.toCoalgHom : C →ₗ[R] D).rTensor C t) := by
    induction t with
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul a b => simp [L, hs.extendByZero_apply hi, mul_left_comm, mul_assoc]
  have h := LinearMap.congr_fun (hs.rTensor_comp_comul_comp_extendByZero i) 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [AlgHom.convMul_apply, hL, h]
  simp [L, Algebra.TensorProduct.one_def]

/-- The indicator function of `N` is invariant under right translation by points `n` of `N`. -/
private theorem mul_mapDomain_apply_extendByZero_one {i : ι} (hi : s i = 1) {A : Type*}
    [CommSemiring A] [Algebra R A] (l : WithConv (C →ₐ[R] A)) (n : WithConv (D →ₐ[R] A)) :
    (l * f.mapDomain n).ofConv (hs.extendByZero i 1) = l.ofConv (hs.extendByZero i 1) := by
  have key := hs.apply_mul_apply_mul_extendByZero_one (A := A) hi
  have hn : (f.mapDomain n).ofConv (hs.extendByZero i 1) = 1 := by
    rw [mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
      hs.apply_extendByZero hi, map_one]
  have h1 : (1 : WithConv (C →ₐ[R] A)).ofConv (hs.extendByZero i 1) = 1 := by
    rw [AlgHom.convOne_apply, ← LinearMap.comp_apply, hs.counit_comp_extendByZero hi,
      Bialgebra.counit_one, map_one]
  -- The inverse of `n` in `L` lies in `N`, so `l * n` lies in `N` if and only if `l` does.
  have hn' := key (f.mapDomain n) (f.mapDomain n)⁻¹
  rw [mul_inv_cancel, hn, h1, one_mul, one_mul] at hn'
  have ha := key l (f.mapDomain n)
  have hb := key (l * f.mapDomain n) (f.mapDomain n)⁻¹
  rw [mul_inv_cancel_right, ← hn', mul_one] at hb
  rw [hn, mul_one, mul_comm, hb] at ha
  exact ha

/-- If `s i` is the identity, then extension by zero from `N` to `L` commutes with the right
translations by `N`. -/
theorem lTensor_comp_comul_comp_extendByZero {i : ι} (hi : s i = 1) :
    (f.toCoalgHom : C →ₗ[R] D).lTensor C ∘ₗ Coalgebra.comul ∘ₗ hs.extendByZero i =
      (hs.extendByZero i).rTensor D ∘ₗ Coalgebra.comul := by
  let T : C ⊗[R] C →ₐ[R] C ⊗[R] D := Algebra.TensorProduct.map (.id R C) (f : C →ₐ[R] D)
  have hT (t : C ⊗[R] C) : (f.toCoalgHom : C →ₗ[R] D).lTensor C t = T t := by
    induction t with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b => simp [T]
  -- The indicator function of `N` is invariant under right translations by `N`.
  have he : T (Coalgebra.comul (R := R) (hs.extendByZero i 1)) = hs.extendByZero i 1 ⊗ₜ 1 := by
    have h := hs.mul_mapDomain_apply_extendByZero_one hi
      (toConv (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] D))
      (toConv Algebra.TensorProduct.includeRight)
    have hΔ := AlgHom.toConv_comp_comulAlgHom T
    rw [Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
      AlgHom.comp_id] at hΔ
    rw [mapDomain_apply, ofConv_toConv, ← hΔ] at h
    simpa using h
  have hmul (t : C ⊗[R] C) : T t * hs.extendByZero i 1 ⊗ₜ 1 =
      (hs.extendByZero i).rTensor D (TensorProduct.map (f : C →ₗ[R] D) (f : C →ₗ[R] D) t) := by
    induction t with
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul a b => simp [T, hs.extendByZero_apply hi]
  ext y
  have hy := hs.extendByZero_apply hi (hs.extendByZero i y)
  rw [hs.apply_extendByZero hi] at hy
  simp only [LinearMap.comp_apply]
  rw [hT, hy, Bialgebra.comul_mul, map_mul, he, hmul, CoalgHomClass.map_comp_comul_apply,
    hs.apply_extendByZero hi]

include hs in
/-- **The product decomposition given by a right transversal.** The map
`C → D ⊗ (ι → R)`, `x ↦ ((n, i) ↦ x (n * s i))`, is bijective. -/
theorem bijective_map_comp_comul :
    Function.Bijective (TensorProduct.map (f.toCoalgHom : C →ₗ[R] D)
      (LinearMap.pi fun i ↦ (s i).ofConv.toLinearMap) ∘ₗ Coalgebra.comul) := by
  classical
  let := Fintype.ofFinite ι
  refine ((piScalarRight R R D ι).bijective.of_comp_iff' _).mp ?_
  convert isRightTransversal_iff.mp hs using 1
  funext x i
  rw [Function.comp_apply, LinearMap.comp_apply, restrictMulRight_apply,
    TauCeti.HopfAlgebra.rightTranslationAlgHom_apply]
  induction Coalgebra.comul (R := R) x with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul a b => simp

end Tensor

include hs in
/-- **Uniqueness of the coset.** Let the points `s i` be a right transversal of `N` in `L`, and let
`A` be nontrivial. Then a point of `L` in `A` is `n * s i` for at most one pair of a point `n` of
`N` in `A` and an `i`. -/
theorem mul_injective {A : Type*} [CommSemiring A] [Algebra R A] [Nontrivial A] :
    Function.Injective fun p : WithConv (D →ₐ[R] A) × ι ↦
      f.mapDomain p.1 * AlgHom.mapValue (Algebra.ofId R A) (s p.2) := by
  classical
  rintro ⟨n, i⟩ ⟨n', i'⟩ h
  have h' (y : ι → D) : n.ofConv (y i) = n'.ofConv (y i') := by
    have hy := congrArg (fun p ↦ p.ofConv (hs.algEquiv.symm y)) h
    dsimp only at hy
    rwa [← toConv_ofConv n, ← toConv_ofConv n', ← toConv_comp_restrictMulRight,
      ← toConv_comp_restrictMulRight, ofConv_toConv, ofConv_toConv, AlgHom.comp_apply,
      AlgHom.comp_apply, restrictMulRight_algEquiv_symm, restrictMulRight_algEquiv_symm] at hy
  obtain rfl : i' = i := by
    by_contra hne
    simpa [hne] using h' (Pi.single i 1)
  exact Prod.ext (WithConv.ext (AlgHom.ext fun d ↦ h' fun _ ↦ d)) rfl

include hs in
/-- **Points in connected algebras.** Let the points `s i` be a right transversal of `N` in `L`. If
the spectrum of `A` is connected, then each point of `L` in `A` is `n * s i` for some `i` and some
point `n` of `N` in `A`. -/
theorem exists_mul_eq [Finite ι] {A : Type*} [CommRing A] [Algebra R A]
    [ConnectedSpace (PrimeSpectrum A)] (g : WithConv (C →ₐ[R] A)) :
    ∃ (n : WithConv (D →ₐ[R] A)) (i : ι),
      f.mapDomain n * AlgHom.mapValue (Algebra.ofId R A) (s i) = g := by
  obtain ⟨i, n, hi⟩ :=
    (g.ofConv.comp hs.algEquiv.symm.toAlgHom).exists_eq_comp_piEvalAlgHom_of_connected
  refine ⟨toConv n, i, ?_⟩
  rw [← toConv_comp_restrictMulRight]
  ext c
  simpa using (DFunLike.congr_fun hi (hs.algEquiv c)).symm

end IsRightTransversal

end BialgHom
