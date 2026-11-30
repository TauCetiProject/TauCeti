/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.DualNumber

/-!
# The dual-number nonflat test point

We use Mathlib’s `DualNumber`, the square-zero extension model of `k[ε]/(ε²)`.
By the affine criterion `Flat.SpecMap_iff`, we show that
`DualNumber.specAugmentation` is a closed immersion but is not flat over a nontrivial
commutative ring. The inclusion of the `ε`-ideal becomes zero after tensoring with the
augmentation module, although its source remains nonzero.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open scoped DualNumber

namespace DualNumber

variable (k : Type*) [CommRing k]

/-- The map `Spec k → Spec k[ε]` induced by the projection onto the constant term. -/
noncomputable def specAugmentation : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k[ε]) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)

/-- The map `specAugmentation` is the spectrum of the constant-term projection `fstHom`. -/
theorem specAugmentation_eq_specMap :
    specAugmentation k = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) := by
  exact Eq.refl _

/-- On global sections, `specAugmentation` is the constant-term projection via `Scheme.ΓSpecIso`. -/
@[simp]
theorem specAugmentation_appTop :
    (Scheme.ΓSpecIso (CommRingCat.of k[ε])).inv ≫ (specAugmentation k).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom =
    CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom := by
  rw [specAugmentation_eq_specMap, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- `specAugmentation` is a closed immersion because the constant-term projection is surjective. -/
instance : IsClosedImmersion (specAugmentation k) :=
  IsClosedImmersion.spec_of_surjective _ TrivSqZeroExt.fst_surjective

/-- The `k[ε]`-algebra structure on `k` via the constant-term projection `fstHom`. -/
@[instance_reducible]
def algebra : Algebra k[ε] k :=
  (TrivSqZeroExt.fstHom k k k).toRingHom.toAlgebra

attribute [local instance] algebra

/-- The scalar map for `DualNumber.algebra` takes the constant term. -/
@[simp]
theorem algebra_algebraMap_apply (x : k[ε]) : algebraMap k[ε] k x = x.fst := by
  exact Eq.refl _

/-- The inclusion of `(ε)` becomes the zero map after tensoring with `k` via the augmentation. -/
theorem span_eps_subtype_rTensor_eq_zero : (Ideal.span ({ε} : Set k[ε])).subtype.rTensor k = 0 := by
  apply TensorProduct.ext'
  intro x a
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp x.property
  apply (TensorProduct.lid k[ε] k).injective
  simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.zero_apply,
    TensorProduct.lid_tmul, map_zero, hy, Algebra.smul_def, map_mul, algebra_algebraMap_apply,
    fst_eps, zero_mul]

/-- Over a nontrivial commutative ring, the augmentation base change of `(ε)` is nontrivial.
The `[Nontrivial k]` assumption is necessary: for the zero ring the tensor module is trivial.
Commutativity is required by the tensor and affine-scheme APIs used here. -/
theorem nontrivial_span_eps_tensor [Nontrivial k] :
    Nontrivial ((Ideal.span ({ε} : Set k[ε])) ⊗[k[ε]] k) := by
  let I := Ideal.span ({ε} : Set k[ε])
  let e : I := ⟨ε, Ideal.mem_span_singleton_self _⟩
  let coeff : I →ₗ[k[ε]] k :=
    { toFun := fun x ↦ (x : k[ε]).snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro r x
        have hx : (x : k[ε]).fst = 0 :=
          fst_eq_zero_iff_eps_dvd.mpr (Ideal.mem_span_singleton.mp x.property)
        have h : (r * (x : k[ε])).snd = r.fst * (x : k[ε]).snd := by
          rw [snd_mul, hx, mul_zero, add_zero]
        exact h }
  let eval : I ⊗[k[ε]] k →ₗ[k[ε]] k := (LinearMap.mul' k[ε] k).comp (coeff.rTensor k)
  have he : eval (e ⊗ₜ[k[ε]] (1 : k)) = 1 := by
    simp only [eval, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_one]
    exact snd_eps
  refine ⟨⟨e ⊗ₜ[k[ε]] (1 : k), 0, fun h ↦ one_ne_zero (α := k) ?_⟩⟩
  rw [← he, h, map_zero]

/-- For nontrivial commutative `k`, `specAugmentation` is not flat. The `[Nontrivial k]`
assumption is necessary: for the zero ring, augmentation is an isomorphism and hence flat.
Commutativity is required by the tensor and affine-scheme APIs used here. -/
theorem not_flat_specAugmentation [Nontrivial k] : ¬ Flat (specAugmentation k) := by
  intro h
  have : Module.Flat k[ε] k :=
    RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp h)
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := k)
    (Ideal.span ({ε} : Set k[ε])).subtype Subtype.val_injective
  rw [span_eps_subtype_rTensor_eq_zero k] at hi
  have := nontrivial_span_eps_tensor k
  obtain ⟨x, y, hxy⟩ := exists_pair_ne ((Ideal.span ({ε} : Set k[ε])) ⊗[k[ε]] k)
  exact hxy (hi (by rw [LinearMap.zero_apply, LinearMap.zero_apply]))

end DualNumber
