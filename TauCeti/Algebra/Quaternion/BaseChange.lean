/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import TauCeti.Algebra.Quaternion.Map
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.BrauerGroup.BaseChange
public import TauCeti.Algebra.BrauerGroup.ULift
public import TauCeti.Algebra.Quaternion.BrauerClass
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Base change of quaternion algebras

Extending scalars in a quaternion algebra amounts to applying the algebra map to its three
parameters. The equivalence `TauCeti.QuaternionAlgebra.baseChange` identifies
`S ⊗[R] ℍ[R,a,b,c]` with `ℍ[S,algebraMap R S a,algebraMap R S b,algebraMap R S c]`.
It lets quaternion algebras and their splitting isomorphisms be transported along extensions.
The construction works over arbitrary commutative rings, including in characteristic two.

The formula `baseChange_tmul` sends a pure tensor to the scalar multiple of the coefficientwise
image `TauCeti.QuaternionAlgebra.map`. The inverse formula `baseChange_symm_mk` expands a
quaternion in the basis `1, i, j, k`.
For the two-parameter notation, `baseChangeTwoParams` gives the equivalence directly with
`ℍ[S,algebraMap R S a,algebraMap R S b]`.

The coefficientwise map is also available as a homomorphism of `R`-algebras `mapAlgHom`, which
satisfies `IsBaseChange` (`isBaseChange_mapAlgHom`). Its target parameters are any elements of `S`
equal to the images of `a`, `b` and `c`, so it applies to the two-parameter notation too.

An isomorphism `ℍ[R,a,b,c] ≃ ℍ[R,d,e,g]` extends along a ring homomorphism `f : R →+* S` by
`baseChangeCongr`, which agrees with it on the quaternions coming from `R`. So isomorphic quaternion
algebras stay isomorphic when `f` is applied to the parameters (`nonempty_algEquiv_map`).

When `2` is invertible in `R`, the norm form can be extended to `S` too. The equivalence
`baseChange` is then an isometry onto the norm form of the extended algebra
(`TauCeti.QuaternionAlgebra.baseChangeNormForm`). For the two-parameter notation this is
`TauCeti.QuaternionAlgebra.equivalent_baseChange_normForm`.

Over fields in which `2` is invertible, the Brauer class of a quaternion algebra is therefore
carried by scalar extension to the class with the same parameters
(`TauCeti.BrauerGroup.baseChange_quaternionClass`), and the quaternion pairing on square classes
is carried to the pairing of the pushed-forward square classes
(`TauCeti.BrauerGroup.baseChange_quaternionClassOnSquareClasses`). The same holds for the
identification of the Brauer group of `K` with that of its universe lift `ULift K`
(`TauCeti.BrauerGroup.uliftEquiv_quaternionClass` and
`TauCeti.BrauerGroup.uliftEquiv_quaternionClassOnSquareClasses`).
-/

public section

open scoped Quaternion TensorProduct

namespace TauCeti.QuaternionAlgebra

variable {R S : Type*} [CommRing R] [CommRing S]

variable (R S) [Algebra R S] (a b c : R)

section MapAlgHom

variable {a' b' c' : S} (ha : algebraMap R S a = a') (hb : algebraMap R S b = b')
  (hc : algebraMap R S c = c')

/-- The coefficientwise map `TauCeti.QuaternionAlgebra.map` along the algebra map `R → S`, as a
homomorphism of `R`-algebras. It exhibits its target as the base change of `ℍ[R,a,b,c]`
(`TauCeti.QuaternionAlgebra.isBaseChange_mapAlgHom`). -/
def mapAlgHom : ℍ[R,a,b,c] →ₐ[R] ℍ[S,a',b',c'] :=
  { map a b c (algebraMap R S) ha hb hc with
    commutes' r := by
      rw [IsScalarTower.algebraMap_apply R S ℍ[S,a',b',c']]
      ext <;> simp [_root_.QuaternionAlgebra.algebraMap_eq] }

/-- `mapAlgHom` applies the algebra map to the coefficients. -/
@[simp]
theorem mapAlgHom_apply (q : ℍ[R,a,b,c]) :
    mapAlgHom R S a b c ha hb hc q = map a b c (algebraMap R S) ha hb hc q :=
  (rfl)

end MapAlgHom

private noncomputable def baseChangeHom :
    S ⊗[R] ℍ[R,a,b,c] →ₐ[S]
      ℍ[S,algebraMap R S a,algebraMap R S b,algebraMap R S c] :=
  AlgHom.liftEquiv R S _ _ (mapAlgHom R S a b c rfl rfl rfl)

private theorem baseChangeHom_tmul (s : S) (q : ℍ[R,a,b,c]) :
    baseChangeHom R S a b c (s ⊗ₜ[R] q) = s • map a b c (algebraMap R S) rfl rfl rfl q := by
  rw [baseChangeHom, AlgHom.liftEquiv_tmul, mapAlgHom_apply]

/-- Extending scalars in a quaternion algebra applies the algebra map to its parameters. -/
noncomputable def baseChange :
    S ⊗[R] ℍ[R,a,b,c] ≃ₐ[S]
      ℍ[S,algebraMap R S a,algebraMap R S b,algebraMap R S c] := by
  let g := baseChangeHom R S a b c
  -- The underlying linear equivalence uses Mathlib's `QuaternionAlgebra.linearEquivTuple`
  -- and `TensorProduct.piScalarRight`; `AlgHom.liftEquiv` supplies multiplicativity.
  let e := (LinearEquiv.baseChange R S _ _
      (_root_.QuaternionAlgebra.linearEquivTuple a b c)).trans
    ((TensorProduct.piScalarRight R S S (Fin 4)).trans
      (_root_.QuaternionAlgebra.linearEquivTuple
        (algebraMap R S a) (algebraMap R S b) (algebraMap R S c)).symm)
  have h : g.toLinearMap = e.toLinearMap := by
    ext : 2
    ext <;> simp [g, baseChangeHom_tmul, e, Algebra.smul_def, mul_comm,
      _root_.QuaternionAlgebra.equivTuple]
  have he : (g : _ → _) = e := congrArg DFunLike.coe h
  exact AlgEquiv.ofBijective g (he.symm ▸ e.bijective)

-- The equivalence retains the scalar-extension homomorphism as its forward map.
private theorem baseChange_toAlgHom :
    (baseChange R S a b c).toAlgHom = baseChangeHom R S a b c := by
  exact AlgEquiv.toAlgHom_ofBijective _ _

/-- Base change sends a pure tensor to the scalar multiple of the coefficientwise image. -/
@[simp]
theorem baseChange_tmul (s : S) (q : ℍ[R,a,b,c]) :
    baseChange R S a b c (s ⊗ₜ[R] q) = s • map a b c (algebraMap R S) rfl rfl rfl q := by
  rw [← AlgEquiv.coe_toAlgHom, baseChange_toAlgHom, baseChangeHom_tmul]

/-- The coefficientwise map exhibits `ℍ[S,a',b',c']` as the base change to `S` of `ℍ[R,a,b,c]`, for
`a'`, `b'`, `c'` the images of `a`, `b`, `c`. -/
theorem isBaseChange_mapAlgHom {a' b' c' : S} (ha : algebraMap R S a = a')
    (hb : algebraMap R S b = b') (hc : algebraMap R S c = c') :
    IsBaseChange S (mapAlgHom R S a b c ha hb hc).toLinearMap := by
  subst ha hb hc
  exact .of_equiv (baseChange R S a b c).toLinearEquiv fun q ↦ by simp

/-- The inverse base-change equivalence expands a quaternion in the basis `1, i, j, k`. -/
@[simp]
theorem baseChange_symm_mk (w x y z : S) :
    (baseChange R S a b c).symm ⟨w, x, y, z⟩ =
      w ⊗ₜ[R] (1 : ℍ[R,a,b,c]) + x ⊗ₜ[R] ⟨0, 1, 0, 0⟩ +
        y ⊗ₜ[R] ⟨0, 0, 1, 0⟩ + z ⊗ₜ[R] ⟨0, 0, 0, 1⟩ := by
  apply (baseChange R S a b c).injective
  simp only [AlgEquiv.apply_symm_apply, map_add, baseChange_tmul, map_one, map_mk,
    map_zero]
  ext <;> simp

/-- **The norm form commutes with scalar extension.** The equivalence `baseChange` is an isometry
from the scalar extension of the norm form of `ℍ[R,a,b,c]` to the norm form of the quaternion
algebra over `S` with the extended parameters. -/
noncomputable def baseChangeNormForm [Invertible (2 : R)] :
    ((_root_.QuaternionAlgebra.normForm a b c).baseChange S).IsometryEquiv
      (_root_.QuaternionAlgebra.normForm (algebraMap R S a) (algebraMap R S b)
        (algebraMap R S c)) where
  __ := (baseChange R S a b c).toLinearEquiv
  map_app' x := by
    have h : (_root_.QuaternionAlgebra.normForm (algebraMap R S a) (algebraMap R S b)
        (algebraMap R S c)).comp (baseChange R S a b c).toLinearEquiv.toLinearMap =
          (_root_.QuaternionAlgebra.normForm a b c).baseChange S := by
      apply _root_.baseChange_ext
      intro q
      simp [Algebra.smul_def]
    exact DFunLike.congr_fun h x

/-- The isometry of the norm forms is the base-change equivalence of the algebras. -/
@[simp]
theorem baseChangeNormForm_apply [Invertible (2 : R)] (x : S ⊗[R] ℍ[R,a,b,c]) :
    baseChangeNormForm R S a b c x = baseChange R S a b c x := (rfl)

/-- The scalar extension of the norm form of `ℍ[R,a,b]` is isometric to the norm form of
`ℍ[S,algebraMap R S a,algebraMap R S b]`. -/
theorem equivalent_baseChange_normForm [Invertible (2 : R)] :
    ((_root_.QuaternionAlgebra.normForm a 0 b).baseChange S).Equivalent
      (_root_.QuaternionAlgebra.normForm (algebraMap R S a) 0 (algebraMap R S b)) := by
  have h : ((_root_.QuaternionAlgebra.normForm a 0 b).baseChange S).Equivalent _ :=
    ⟨baseChangeNormForm R S a 0 b⟩
  rwa [map_zero (algebraMap R S)] at h

/-- Scalar extension of the two-parameter quaternion algebra, with zero middle parameter. -/
noncomputable def baseChangeTwoParams :
    S ⊗[R] ℍ[R,a,b] ≃ₐ[S] ℍ[S,algebraMap R S a,algebraMap R S b] :=
  (baseChange R S a 0 b).trans
    (AlgEquiv.cast (A := fun t => ℍ[S,algebraMap R S a,t,algebraMap R S b])
      (map_zero (algebraMap R S)))

/-- Two-parameter base change applies the algebra map to each coefficient of a pure tensor. -/
@[simp]
theorem baseChangeTwoParams_tmul (s : S) (q : ℍ[R,a,b]) :
    baseChangeTwoParams R S a b (s ⊗ₜ[R] q) =
      s • ⟨algebraMap R S q.re, algebraMap R S q.imI,
        algebraMap R S q.imJ, algebraMap R S q.imK⟩ := by
  rw [baseChangeTwoParams, AlgEquiv.trans_apply, baseChange_tmul, map_smul]
  congr 1
  cases q
  rw [map_mk]
  generalize_proofs h
  generalize algebraMap R S 0 = t at h ⊢
  cases h
  rfl

/-- The inverse two-parameter base change expands a quaternion in the basis `1, i, j, k`. -/
@[simp]
theorem baseChangeTwoParams_symm_mk (w x y z : S) :
    (baseChangeTwoParams R S a b).symm ⟨w, x, y, z⟩ =
      w ⊗ₜ[R] (1 : ℍ[R,a,b]) + x ⊗ₜ[R] ⟨0, 1, 0, 0⟩ +
        y ⊗ₜ[R] ⟨0, 0, 1, 0⟩ + z ⊗ₜ[R] ⟨0, 0, 0, 1⟩ := by
  rw [baseChangeTwoParams, AlgEquiv.symm_trans_apply]
  convert baseChange_symm_mk R S a 0 b w x y z using 2
  generalize_proofs h
  generalize algebraMap R S 0 = t at h ⊢
  cases h
  rfl

end TauCeti.QuaternionAlgebra

/-! ### Extending isomorphisms along a ring homomorphism -/

namespace TauCeti.QuaternionAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] {a b c d e g : R} {a' b' c' d' e' g' : S}

/-- Two `S`-algebra homomorphisms out of `ℍ[S,a',b',c']` are equal if they agree on the quaternions
coming from `R` by the coefficientwise map. -/
theorem algHom_ext_map {A : Type*} [Ring A] [Algebra S A] (f : R →+* S) (ha : f a = a')
    (hb : f b = b') (hc : f c = c') {φ ψ : ℍ[S,a',b',c'] →ₐ[S] A}
    (h : ∀ q, φ (map a b c f ha hb hc q) = ψ (map a b c f ha hb hc q)) : φ = ψ :=
  _root_.QuaternionAlgebra.hom_ext
    (by simpa [_root_.QuaternionAlgebra.Basis.self] using h ⟨0, 1, 0, 0⟩)
    (by simpa [_root_.QuaternionAlgebra.Basis.self] using h ⟨0, 0, 1, 0⟩)

/-- The extension of an isomorphism `φ : ℍ[R,a,b,c] ≃ ℍ[R,d,e,g]` along a ring homomorphism
`f : R →+* S`. As in `TauCeti.QuaternionAlgebra.map`, the target parameters are any elements of `S`
equal to the images under `f`. On quaternions coming from `R` it is `φ`, by
`TauCeti.QuaternionAlgebra.baseChangeCongr_map`. -/
noncomputable def baseChangeCongr (f : R →+* S) (ha : f a = a') (hb : f b = b') (hc : f c = c')
    (hd : f d = d') (he : f e = e') (hg : f g = g') (φ : ℍ[R,a,b,c] ≃ₐ[R] ℍ[R,d,e,g]) :
    ℍ[S,a',b',c'] ≃ₐ[S] ℍ[S,d',e',g'] := by
  subst ha hb hc hd he hg
  -- For this algebra structure `algebraMap R S` is `f` by definition.
  letI := f.toAlgebra
  exact (baseChange R S a b c).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl φ).trans (baseChange R S d e g))

variable (f : R →+* S) (ha : f a = a') (hb : f b = b') (hc : f c = c') (hd : f d = d')
  (he : f e = e') (hg : f g = g') (φ : ℍ[R,a,b,c] ≃ₐ[R] ℍ[R,d,e,g])

/-- The extension of an isomorphism `φ` agrees with `φ` on the quaternions coming from `R`. -/
@[simp]
theorem baseChangeCongr_map (q : ℍ[R,a,b,c]) :
    baseChangeCongr f ha hb hc hd he hg φ (map a b c f ha hb hc q) =
      map d e g f hd he hg (φ q) := by
  subst ha hb hc hd he hg
  let := f.toAlgebra
  have h {a b c : R} (q : ℍ[R,a,b,c]) :
      map a b c f rfl rfl rfl q = baseChange R S a b c (1 ⊗ₜ[R] q) := by
    simpa only [RingHom.algebraMap_toAlgebra, one_smul] using (baseChange_tmul R S a b c 1 q).symm
  simp [baseChangeCongr, h, -baseChange_tmul]

/-- The extension of the identity is the identity. -/
@[simp]
theorem baseChangeCongr_refl :
    baseChangeCongr f ha hb hc ha hb hc AlgEquiv.refl = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective <| algHom_ext_map f ha hb hc fun q ↦ by simp

/-- The inverse of an extension is the extension of the inverse. -/
@[simp]
theorem baseChangeCongr_symm :
    (baseChangeCongr f ha hb hc hd he hg φ).symm =
      baseChangeCongr f hd he hg ha hb hc φ.symm :=
  AlgEquiv.coe_toAlgHom_injective <| algHom_ext_map f hd he hg fun q ↦ by
    simp [AlgEquiv.symm_apply_eq]

/-- Extending isomorphisms along a ring homomorphism is compatible with composition. -/
@[simp]
theorem baseChangeCongr_trans {p r s : R} {p' r' s' : S} (hp : f p = p') (hr : f r = r')
    (hs : f s = s') (ψ : ℍ[R,d,e,g] ≃ₐ[R] ℍ[R,p,r,s]) :
    (baseChangeCongr f ha hb hc hd he hg φ).trans (baseChangeCongr f hd he hg hp hr hs ψ) =
      baseChangeCongr f ha hb hc hp hr hs (φ.trans ψ) :=
  AlgEquiv.coe_toAlgHom_injective <| algHom_ext_map f ha hb hc fun q ↦ by simp

/-- The extension of an isomorphism over `R` preserves and reflects the quaternions with coordinates
in the image of `R`. -/
theorem baseChangeCongr_mem_range_map_iff {x : ℍ[S,a',b',c']} :
    baseChangeCongr f ha hb hc hd he hg φ x ∈ (map d e g f hd he hg).range ↔
      x ∈ (map a b c f ha hb hc).range := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨φ.symm y, ?_⟩
    rw [← baseChangeCongr_map f hd he hg ha hb hc, hy, ← baseChangeCongr_symm,
      AlgEquiv.symm_apply_apply]
  · rintro ⟨y, rfl⟩
    exact ⟨φ y, (baseChangeCongr_map f ha hb hc hd he hg φ y).symm⟩

include ha hb hc hd he hg in
/-- Isomorphic quaternion algebras `ℍ[R,a,b,c] ≃ ℍ[R,d,e,g]` stay isomorphic when a ring
homomorphism `f : R →+* S` is applied to the parameters. -/
theorem nonempty_algEquiv_map (h : Nonempty (ℍ[R,a,b,c] ≃ₐ[R] ℍ[R,d,e,g])) :
    Nonempty (ℍ[S,a',b',c'] ≃ₐ[S] ℍ[S,d',e',g']) :=
  h.map (baseChangeCongr f ha hb hc hd he hg)

end TauCeti.QuaternionAlgebra

namespace TauCeti.BrauerGroup

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [Invertible (2 : K)] [Invertible (2 : L)]

/-- **Scalar extension of a quaternion symbol**: the Brauer class of a quaternion algebra is
carried to the class with the same parameters viewed in the extension field. -/
@[simp]
theorem baseChange_quaternionClass (a b : Kˣ) :
    baseChange K L (quaternionClass a b) =
      quaternionClass (Units.map (algebraMap K L).toMonoidHom a)
        (Units.map (algebraMap K L).toMonoidHom b) := by
  rw [quaternionClass_def, baseChange_mk, quaternionClass_def]
  exact mk_eq_mk_of_algEquiv (QuaternionAlgebra.baseChangeTwoParams K L a b)

/-- **Scalar extension of the quaternion pairing on square classes**: the pairing of two square
classes is carried to the pairing of their images in the square-class group of the extension. -/
@[simp]
theorem baseChange_quaternionClassOnSquareClasses (x y : SquareClassGroup K) :
    baseChange K L (quaternionClassOnSquareClasses x y) =
      quaternionClassOnSquareClasses ((algebraMap K L).squareClassMap x)
        ((algebraMap K L).squareClassMap y) := by
  rw [← squareClass_toMul_out x, ← squareClass_toMul_out y]
  simp only [quaternionClassOnSquareClasses_squareClass, RingHom.squareClassMap_apply,
    baseChange_quaternionClass]

section ULift

universe w

variable (K : Type u) [Field K] [Invertible (2 : K)] [Invertible (2 : ULift.{w} K)]

/-- **A quaternion symbol in the Brauer group of a universe lift**: the identification
`TauCeti.BrauerGroup.uliftEquiv` carries the class of `(a, b)_K` to the class of the quaternion
algebra over `ULift K` with the same parameters. -/
@[simp]
theorem uliftEquiv_quaternionClass (a b : Kˣ) :
    uliftEquiv.{u, w} K (quaternionClass a b) =
      quaternionClass (Units.map (algebraMap K (ULift.{w} K)).toMonoidHom a)
        (Units.map (algebraMap K (ULift.{w} K)).toMonoidHom b) := by
  rw [quaternionClass_def, uliftEquiv_mk, quaternionClass_def]
  exact mk_eq_mk_of_algEquiv (QuaternionAlgebra.baseChangeTwoParams K (ULift.{w} K) a b)

/-- **The quaternion pairing on square classes in the Brauer group of a universe lift**: the
identification `TauCeti.BrauerGroup.uliftEquiv` carries the pairing of two square classes to the
pairing of their images in the square-class group of `ULift K`. -/
@[simp]
theorem uliftEquiv_quaternionClassOnSquareClasses (x y : SquareClassGroup K) :
    uliftEquiv.{u, w} K (quaternionClassOnSquareClasses x y) =
      quaternionClassOnSquareClasses ((algebraMap K (ULift.{w} K)).squareClassMap x)
        ((algebraMap K (ULift.{w} K)).squareClassMap y) := by
  rw [← squareClass_toMul_out x, ← squareClass_toMul_out y]
  simp only [quaternionClassOnSquareClasses_squareClass, RingHom.squareClassMap_apply,
    uliftEquiv_quaternionClass]

end ULift

end TauCeti.BrauerGroup
