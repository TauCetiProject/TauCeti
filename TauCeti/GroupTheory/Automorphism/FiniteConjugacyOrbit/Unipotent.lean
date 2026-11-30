/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit

/-!
# Abelianization unipotent representations

For an additive homomorphism `a` from a group `G` to a module `H`, the shears
`(v, t) ↦ (v + t • a γ, t)` of `H × k` form a unipotent representation
`TauCeti.shearRep a` of `G`. It is an extension of the trivial representation `k` by the trivial
representation `H`, and it splits exactly when `a = 0`. When `a ≠ 0` and `H` is torsion-free it
has infinite image.

If an automorphism `α` of `G` is matched by a linear automorphism `β` of `H` with
`a ∘ α = β ∘ a`, then conjugation by `β × 1` carries `shearRep a` to `shearRep a ∘ α`. For the
abelianization map `G → k ⊗ G^{ab}` every automorphism is matched in this way, so the conjugacy
class of the abelianization unipotent representation `TauCeti.abelianizationShearRep k G` is
fixed by every automorphism of `G`. In particular it has finite conjugacy orbit under every group
of automorphisms, although by `TauCeti.infinite_range_shearRep` its image is infinite whenever the
abelianization map is nonzero and `k ⊗ G^{ab}` is torsion-free.

## Main definitions

* `TauCeti.shear`: the shear `(v, t) ↦ (v + t • c, t)` of `H × k`.
* `TauCeti.shearRep`: the unipotent representation `γ ↦ shear (a γ)`.
* `TauCeti.abelianizationShearRep`: the case of the abelianization map to `k ⊗ G^{ab}`.

## Main results

* `TauCeti.shearRep_comp_eq_conj`: matched automorphisms act on `shearRep a` by conjugation.
* `TauCeti.exists_shearRep_fixed_iff`: an invariant complement to `H` exists only for `a = 0`.
* `TauCeti.infinite_range_shearRep`: infinite image when `a ≠ 0` and `H` is torsion-free.
* `TauCeti.hasFiniteConjugacyOrbitUnder_abelianizationShearRep`: the class of the
  abelianization unipotent representation is fixed by all automorphisms, so its orbit is finite.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Example 10.1.6(3) and Remark 10.2.7.
-/

public section

namespace TauCeti

open MonoidHom _root_.MulAction TensorProduct

section Shear

variable {k H : Type*} [CommRing k] [AddCommGroup H] [Module k H]

variable (k) in
/-- The shear `(v, t) ↦ (v + t • c, t)` of `H × k`. -/
def shear (c : H) : (H × k) ≃ₗ[k] (H × k) where
  toFun p := (p.1 + p.2 • c, p.2)
  invFun p := (p.1 - p.2 • c, p.2)
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, add_smul]
      abel
    · simp
  map_smul' r p := by
    ext <;> simp [smul_add, mul_smul]
  left_inv p := by simp
  right_inv p := by simp

@[simp]
theorem shear_apply (c : H) (p : H × k) : shear k c p = (p.1 + p.2 • c, p.2) :=
  (rfl)

theorem shear_zero : shear k (0 : H) = 1 := by
  ext p <;> simp

theorem shear_add (c d : H) : shear k (c + d) = shear k c * shear k d := by
  ext p
  · simp only [mul_apply_eq_comp, shear_apply, smul_add]
    abel
  · simp [mul_apply_eq_comp]

/-- Conjugating a shear by `β × 1` shears along the image under `β`. -/
theorem prodCongr_mul_shear (β : H ≃ₗ[k] H) (c : H) :
    β.prodCongr (LinearEquiv.refl k k) * shear k c =
      shear k (β c) * β.prodCongr (LinearEquiv.refl k k) := by
  ext p <;> simp [mul_apply_eq_comp]

variable {G : Type*} [Group G] (a : G →* Multiplicative H)

variable (k) in
/-- **The shear representation** `γ ↦ ((v, t) ↦ (v + t • a γ, t))` of an additive homomorphism
`a` from `G` to `H`, a unipotent representation on `H × k`. -/
def shearRep : G →* ((H × k) ≃ₗ[k] (H × k)) where
  toFun γ := shear k (Multiplicative.toAdd (a γ))
  map_one' := by simp [shear_zero]
  map_mul' x y := by simp [shear_add]

theorem shearRep_eq (γ : G) : shearRep k a γ = shear k (Multiplicative.toAdd (a γ)) :=
  (rfl)

@[simp]
theorem shearRep_apply (γ : G) (p : H × k) :
    shearRep k a γ p = (p.1 + p.2 • Multiplicative.toAdd (a γ), p.2) :=
  (rfl)

/-- If `β` matches the automorphism `α` of `G` on `H`, conjugation by `β × 1` carries
`shearRep a` to `shearRep a ∘ α`. -/
theorem shearRep_comp_eq_conj (α : MulAut G) (β : H ≃ₗ[k] H)
    (hβ : ∀ γ, Multiplicative.toAdd (a (α γ)) = β (Multiplicative.toAdd (a γ))) :
    (shearRep k a).comp α.toMonoidHom =
      (MulAut.conj (β.prodCongr (LinearEquiv.refl k k))).toMonoidHom.comp (shearRep k a) := by
  ext1 γ
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [shearRep_eq, shearRep_eq, prodCongr_mul_shear, mul_inv_cancel_right, hβ]

/-- **The shear representation splits only when `a = 0`**: a vector `(v₀, 1)` spanning an
invariant complement to `H` exists exactly when `a` vanishes. -/
theorem exists_shearRep_fixed_iff :
    (∃ v₀ : H, ∀ γ, shearRep k a γ (v₀, 1) = (v₀, 1)) ↔ a = 1 := by
  constructor
  · rintro ⟨v₀, hv₀⟩
    ext γ
    simpa using congrArg Prod.fst (hv₀ γ)
  · rintro rfl
    exact ⟨0, fun γ ↦ by simp⟩

/-- For a torsion-free `H`, the shear representation of a nonzero `a` has infinite image. -/
theorem infinite_range_shearRep [Module.IsTorsionFree ℤ H] (ha : a ≠ 1) :
    (Set.range (shearRep k a)).Infinite := by
  obtain ⟨γ, hγ⟩ : ∃ γ, a γ ≠ 1 := not_forall.mp fun h ↦ ha (MonoidHom.ext h)
  have hx : Multiplicative.toAdd (a γ) ≠ 0 := fun h0 ↦ hγ (by
    simpa using congrArg Multiplicative.ofAdd h0)
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ ↦ shearRep k a (γ ^ n))
    (fun m n hmn ↦ ?_) fun n ↦ Set.mem_range_self _
  have h : (shearRep k a (γ ^ m) (0, 1)).1 = (shearRep k a (γ ^ n) (0, 1)).1 := by
    simp only at hmn
    rw [hmn]
  rw [shearRep_apply, shearRep_apply] at h
  simp only [zero_add, one_smul, map_zpow, toAdd_zpow] at h
  have h' : (m - n) • Multiplicative.toAdd (a γ) = 0 := by
    simpa [sub_smul, sub_eq_zero] using h
  by_contra hmn'
  exact hx ((isRegular_iff_ne_zero.2 (sub_ne_zero.2 hmn')).smul_eq_zero_iff_right.1 h')

end Shear

section Abelianization

variable (k G : Type*) [CommRing k] [Group G]

/-- The abelianization map `G → k ⊗ G^{ab}`, `γ ↦ 1 ⊗ [γ]`. -/
def abelianizationToTensor :
    G →* Multiplicative (k ⊗[ℤ] Additive (Group.Abelianization G)) where
  toFun γ := Multiplicative.ofAdd ((1 : k) ⊗ₜ Additive.ofMul (Group.Abelianization.of γ))
  map_one' := by simp
  map_mul' x y := by simp [TensorProduct.tmul_add]

@[simp]
theorem toAdd_abelianizationToTensor (γ : G) :
    Multiplicative.toAdd (abelianizationToTensor k G γ) =
      (1 : k) ⊗ₜ Additive.ofMul (Group.Abelianization.of γ) :=
  (rfl)

/-- **The abelianization unipotent representation** `U_G(γ)(v, t) = (v + t a(γ), t)` on
`(k ⊗ G^{ab}) × k`, for the abelianization map `a`. -/
abbrev abelianizationShearRep :
    G →* (((k ⊗[ℤ] Additive (Group.Abelianization G)) × k) ≃ₗ[k]
      ((k ⊗[ℤ] Additive (Group.Abelianization G)) × k)) :=
  shearRep k (abelianizationToTensor k G)

/-- The linear automorphism of `k ⊗ G^{ab}` induced by an automorphism of `G`. -/
noncomputable def abelianizationTensorAut (α : MulAut G) :
    (k ⊗[ℤ] Additive (Group.Abelianization G)) ≃ₗ[k] (k ⊗[ℤ] Additive (Group.Abelianization G)) :=
  (MulEquiv.toAdditive α.abelianizationCongr).toIntLinearEquiv.baseChange ℤ k _ _

/-- Every automorphism of `G` is matched on `k ⊗ G^{ab}` by the induced linear automorphism. -/
theorem toAdd_abelianizationToTensor_apply (α : MulAut G) (γ : G) :
    Multiplicative.toAdd (abelianizationToTensor k G (α γ)) =
      abelianizationTensorAut k G α (Multiplicative.toAdd (abelianizationToTensor k G γ)) := by
  simp [abelianizationTensorAut]

/-- **The conjugacy class of the abelianization unipotent representation is fixed by every
automorphism of `G`.** -/
theorem smul_conjugacyClass_abelianizationShearRep (α : MulAut G) :
    α • (abelianizationShearRep k G).conjugacyClass =
      (abelianizationShearRep k G).conjugacyClass := by
  rw [ConjugacyClass.smul_conjugacyClass, conjugacyClass_eq_iff]
  exact ⟨_, shearRep_comp_eq_conj _ α.symm _ (toAdd_abelianizationToTensor_apply k G α.symm)⟩

/-- The abelianization unipotent representation has finite conjugacy orbit under every group of
automorphisms. -/
theorem hasFiniteConjugacyOrbitUnder_abelianizationShearRep (H : Subgroup (MulAut G)) :
    HasFiniteConjugacyOrbitUnder H (abelianizationShearRep k G) := by
  have htop : stabilizer H (abelianizationShearRep k G).conjugacyClass = ⊤ :=
    eq_top_iff.2 fun φ _ ↦ mem_stabilizer_iff.2 <| by
      rw [Subgroup.smul_def]
      exact smul_conjugacyClass_abelianizationShearRep k G φ
  rw [hasFiniteConjugacyOrbitUnder_iff_finiteIndex, htop]
  infer_instance

end Abelianization

end TauCeti
