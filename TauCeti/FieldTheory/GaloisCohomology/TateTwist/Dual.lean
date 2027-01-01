/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.TateTwist.Basic
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Duality between the finite Tate twists

Let `K` be a field, `n` a natural number and `ℤ/n(j) = μₙ^{⊗j}` the finite Tate twists of `K`
(`TauCeti.FiniteTateTwist K n j`). For integers with `i + j = k` the multiplication
`ℤ/n(i) × ℤ/n(j) → ℤ/n(k)` identifies `ℤ/n(i)` with the Galois module of homomorphisms from `ℤ/n(j)`
to `ℤ/n(k)`, on which `g` acts by `φ ↦ g ∘ φ ∘ g⁻¹` (`TauCeti.InternalHom`).

For `k = 1` and `n` invertible in `K`, where `ℤ/n(1) = μₙ`, this is the identification

```text
ℤ/n(1 - j) ≃ Hom(ℤ/n(j), μₙ)
```

of the twist of weight `1 - j` with the Kummer dual of the twist of weight `j`. It is the
identification through which Tate duality for local and global fields relates the cohomology of
`ℤ/n(j)` and `ℤ/n(1 - j)`.

## Main definitions

* `TauCeti.FiniteTateTwist.toInternalHom`: the equivariant map `ℤ/n(i) → Hom(ℤ/n(j), ℤ/n(k))` for
  `i + j = k`.
* `TauCeti.FiniteTateTwist.toKummerCoeff`: the equivariant map `ℤ/n(1) → μₙ`.
* `TauCeti.FiniteTateTwist.toKummerDual`: the equivariant map `ℤ/n(i) → Hom(ℤ/n(j), μₙ)` for
  `i + j = 1`.
* `TauCeti.FiniteTateTwist.invariantsEquivKummerDual`: the induced isomorphism on `H⁰`.

## Main results

* `TauCeti.FiniteTateTwist.toInternalHom_bijective`,
  `TauCeti.FiniteTateTwist.toKummerDual_bijective`: these maps are bijective.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.2.6), for
  the dual `Hom(A, μₙ)` in local duality.
-/

public section

noncomputable section

namespace TauCeti.FiniteTateTwist

open ContCohomology tensorZPow

variable {K : Type*} [Field K] {n : ℕ} {i j k : ℤ}

/-- **`Hom(ℤ/n(j), ℤ/n(k)) = ℤ/n(i)` for `i + j = k`**, as Galois modules: an element `x` of
`ℤ/n(i)` corresponds to the multiplication `y ↦ x * y`. -/
def toInternalHom (h : i + j = k) :
    FiniteTateTwist K n i →+[AbsoluteGaloisGroup K]
      InternalHom (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) (FiniteTateTwist K n k) where
  toFun x := .of _ (homEquiv h x).toAddMonoidHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
  map_smul' g x := by
    ext y : 2
    rw [MonoidHom.id_apply, InternalHom.smul_of, homAction_apply]
    obtain ⟨y, rfl⟩ := MulAction.surjective g y
    rw [inv_smul_smul]
    simp only [LinearMap.toAddMonoidHom_coe, homEquiv_smul_smul]

/-- The homomorphism attached to `x ∈ ℤ/n(i)` is the multiplication by `x`. -/
@[simp]
theorem toInternalHom_apply (h : i + j = k) (x : FiniteTateTwist K n i)
    (y : FiniteTateTwist K n j) :
    (toInternalHom h x).toAddMonoidHom y = homEquiv h x y :=
  (rfl)

/-- Every homomorphism `ℤ/n(j) → ℤ/n(k)` is the multiplication by a unique element of `ℤ/n(i)`, for
`i + j = k`. -/
theorem toInternalHom_bijective (h : i + j = k) :
    Function.Bijective (toInternalHom (K := K) (n := n) h) := by
  refine ⟨fun x y hxy ↦ (homEquiv h).injective (LinearMap.ext fun z ↦ ?_), fun φ ↦ ?_⟩
  · simpa using congrArg (fun φ ↦ φ.toAddMonoidHom z) hxy
  · refine ⟨(homEquiv h).symm (φ.toAddMonoidHom.toZModLinearMap n), ?_⟩
    ext y : 2
    simp

variable [NeZero (n : K)]

variable (K n) in
/-- The identification `ℤ/n(1) = μₙ`, as an equivariant homomorphism. -/
def toKummerCoeff : FiniteTateTwist K n 1 →+[AbsoluteGaloisGroup K] KummerCoeff K n :=
  { (oneEquiv (ZMod n) (KummerCoeff K n)).symm.toAddMonoidHom with
    map_smul' := oneEquiv_symm_smul }

/-- The map `ℤ/n(1) → μₙ` is the inverse of `TauCeti.tensorZPow.oneEquiv`. -/
@[simp]
theorem toKummerCoeff_apply (x : FiniteTateTwist K n 1) :
    toKummerCoeff K n x = (oneEquiv (ZMod n) (KummerCoeff K n)).symm x :=
  (rfl)

/-- The equivariant map `ℤ/n(1) → μₙ` is bijective. -/
theorem toKummerCoeff_bijective : Function.Bijective (toKummerCoeff K n) :=
  (oneEquiv (ZMod n) (KummerCoeff K n)).symm.bijective

/-- **The Kummer dual of `ℤ/n(j)` is `ℤ/n(i)` for `i + j = 1`**, as Galois modules: an element `x`
of `ℤ/n(i)` corresponds to the homomorphism `ℤ/n(j) → μₙ = ℤ/n(1)`, `y ↦ x * y`. -/
def toKummerDual (h : i + j = 1) :
    FiniteTateTwist K n i →+[AbsoluteGaloisGroup K]
      InternalHom (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) (KummerCoeff K n) :=
  (InternalHom.postcomp (AbsoluteGaloisGroup K) (toKummerCoeff K n)).comp (toInternalHom h)

/-- The Kummer dual pairing of `ℤ/n(i)` and `ℤ/n(j)` is the multiplication
`ℤ/n(i) × ℤ/n(j) → ℤ/n(1)` followed by `ℤ/n(1) = μₙ`. -/
@[simp]
theorem toKummerDual_apply (h : i + j = 1) (x : FiniteTateTwist K n i) (y : FiniteTateTwist K n j) :
    (toKummerDual h x).toAddMonoidHom y =
      (oneEquiv (ZMod n) (KummerCoeff K n)).symm (homEquiv h x y) := by
  simp [toKummerDual]

/-- In a trivialization `e` of `μₙ`, the Kummer dual pairing of `ℤ/n(i)` and `ℤ/n(j)` is the
multiplication of coordinates. -/
theorem toKummerDual_apply_eq (h : i + j = 1) (x : FiniteTateTwist K n i)
    (y : FiniteTateTwist K n j) (e : ZMod n ≃ₗ[ZMod n] KummerCoeff K n) :
    (toKummerDual h x).toAddMonoidHom y = e (x.val e * y.val e) := by
  rw [toKummerDual_apply, oneEquiv_symm_apply _ e, val_homEquiv_apply]

/-- Every homomorphism `ℤ/n(j) → μₙ` is the multiplication by a unique element of `ℤ/n(i)`, for
`i + j = 1`. -/
theorem toKummerDual_bijective (h : i + j = 1) :
    Function.Bijective (toKummerDual (K := K) (n := n) h) :=
  (InternalHom.postcomp_bijective toKummerCoeff_bijective).comp
    (toInternalHom_bijective h)

/-- The invariants of `ℤ/n(i)` are the invariants of the Kummer dual of `ℤ/n(j)`, for
`i + j = 1`. -/
def invariantsEquivKummerDual (h : i + j = 1) :
    H0 (AbsoluteGaloisGroup K) (FiniteTateTwist K n i) ≃+
      H0 (AbsoluteGaloisGroup K)
        (InternalHom (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) (KummerCoeff K n)) :=
  .ofBijective (explicitCoeff0 _ _ (toKummerDual h))
    (explicitCoeff0_bijective _ _ (toKummerDual_bijective h))

/-- The isomorphism on invariants is the restriction of `toKummerDual`. -/
@[simp]
theorem coe_invariantsEquivKummerDual (h : i + j = 1)
    (x : H0 (AbsoluteGaloisGroup K) (FiniteTateTwist K n i)) :
    (invariantsEquivKummerDual h x : InternalHom _ _ _) =
      toKummerDual h (x : FiniteTateTwist K n i) :=
  coe_explicitCoeff0 _ _ _ x

/-- The inverse of the isomorphism on invariants is the restriction of the inverse of
`toKummerDual`. -/
@[simp]
theorem toKummerDual_coe_invariantsEquivKummerDual_symm (h : i + j = 1)
    (φ : H0 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) (FiniteTateTwist K n j) (KummerCoeff K n))) :
    toKummerDual h ((invariantsEquivKummerDual h).symm φ : FiniteTateTwist K n i) =
      (φ : InternalHom _ _ _) := by
  rw [← coe_invariantsEquivKummerDual, AddEquiv.apply_symm_apply]

end TauCeti.FiniteTateTwist
