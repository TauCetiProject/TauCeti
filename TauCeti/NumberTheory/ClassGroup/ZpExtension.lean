/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.ZpExtension
public import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
public import TauCeti.RingTheory.ClassGroup.RelNorm
import TauCeti.RingTheory.ClassGroup.Galois

/-!
# Norm and extension of ideal classes between the layers of a `ℤ_p`-extension

Let `L / K` be a `ℤ_p`-extension of a number field `K`, with layers `K = K₀ ⊂ K₁ ⊂ ⋯`, where
`[Kₙ : K] = pⁿ`. Each layer is a number field. For `n ≤ m` the inclusion `Kₙ ⊆ Kₘ` induces two
homomorphisms between the ideal class groups of the rings of integers:

* the **layer norm** `ClassGroup (𝓞 Kₘ) →* ClassGroup (𝓞 Kₙ)`
  (`TauCeti.ZpExtension.layerNorm`), the relative ideal norm `Ideal.relNorm` on ideal classes;
* the **layer extension** `ClassGroup (𝓞 Kₙ) →* ClassGroup (𝓞 Kₘ)`
  (`TauCeti.ZpExtension.layerExtend`), extension of ideals `I ↦ I 𝓞 Kₘ` on ideal classes.

Norms go down the tower and extensions go up. Iwasawa theory follows the `p`-parts of these class
groups along the tower: their inverse limit along the norms and their direct limit along the
extensions are its basic arithmetic modules. The two maps are related by

* `norm ∘ extend = p ^ (m - n)` (`TauCeti.ZpExtension.layerNorm_layerExtend`), and
* `extend ∘ norm = ν_{m,n}` (`TauCeti.ZpExtension.layerExtend_layerNorm_eq_prod_pow`), where, for
  a topological generator `γ` of `Γ = Gal(L / K)`, the norm element
  `ν_{m,n} = ∑_{i < p^(m-n)} γ ^ (i pⁿ)` of the group ring acts on `ClassGroup (𝓞 Kₘ)` through the
  restrictions of `γ ^ (i pⁿ)` to `Kₘ`. Written multiplicatively, `ν_{m,n}` is a product.

Both maps are transitive along `Kₙ ⊆ Kₘ ⊆ Kₖ`.

## Main definitions

* `TauCeti.ZpExtension.layerNorm`: the norm `ClassGroup (𝓞 Kₘ) →* ClassGroup (𝓞 Kₙ)`.
* `TauCeti.ZpExtension.layerExtend`: the extension `ClassGroup (𝓞 Kₙ) →* ClassGroup (𝓞 Kₘ)`.

## Main results

* `TauCeti.ZpExtension.layerNorm_mk0`, `TauCeti.ZpExtension.layerExtend_mk0`: the two maps on the
  class of a nonzero ideal are the relative norm and the extension of that ideal.
* `TauCeti.ZpExtension.layerNorm_layerExtend`: norming an extended class raises it to the power
  `p ^ (m - n)`.
* `TauCeti.ZpExtension.layerExtend_layerNorm`: extending the norm of a class gives the product of
  its conjugates under `Gal(Kₘ / Kₙ)`.
* `TauCeti.ZpExtension.layerExtend_layerNorm_eq_prod_pow`: the same product, indexed by the powers
  `γ ^ (i pⁿ)`, `i < p ^ (m - n)`, of a topological generator `γ`.
* `TauCeti.ZpExtension.layerNorm_layerNorm`, `TauCeti.ZpExtension.layerExtend_layerExtend`:
  transitivity.

## References

* R. Sharifi, *Iwasawa theory* (lecture notes), Definition 3.2.3 and Remark 2.4.3.
* L. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, §13.1.
-/

public section

open NumberField
open scoped nonZeroDivisors

namespace TauCeti

namespace ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
  (E : ZpExtension p K L)

/-- For `n ≤ m` and `γ ∈ Gal(L / K)`, the restriction of `γ ^ (i pⁿ)` to `Kₘ` fixes `Kₙ`. -/
private theorem restrictNormal_pow_mul_pow_apply {n m : ℕ} (h : n ≤ m) (γ : Gal(L/K)) (i : ℕ)
    (x : E.layer n) :
    letI := E.layerAlgebra h
    (γ ^ (i * p ^ n)).restrictNormal (E.layer m) (algebraMap (E.layer n) (E.layer m) x) =
      algebraMap (E.layer n) (E.layer m) x := by
  let := E.layerAlgebra h
  have := E.isGalois
  apply Subtype.ext
  rw [← IntermediateField.algebraMap_apply, AlgEquiv.restrictNormal_commutes,
    IntermediateField.algebraMap_apply, coe_algebraMap_layerAlgebra]
  refine E.mem_layer_iff.mp x.property _ ⟨i * (E.galEquiv γ).toAdd, ?_⟩
  rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

/-- For a topological generator `γ` of `Gal(L / K)` and `n ≤ m`, the restrictions of the
`γ ^ (i pⁿ)` to `Kₘ` for `i < p ^ (m - n)` are pairwise distinct. -/
private theorem injOn_restrictNormal_pow_mul_pow {n m : ℕ} (h : n ≤ m) {γ : Gal(L/K)}
    (hγ : IsUnit (E.galEquiv γ).toAdd) :
    Set.InjOn (fun i : ℕ ↦ (γ ^ (i * p ^ n)).restrictNormal (E.layer m))
      (Finset.range (p ^ (m - n))) := by
  intro i hi j hj hij
  have hu := hγ.map (PadicInt.toZModPow (p := p) m)
  have hcast := congrArg (fun σ ↦ (E.layerGaloisEquiv m σ).toAdd) hij
  simp only [layerGaloisEquiv_restrictNormal, toAdd_ofAdd, map_pow, toAdd_pow, nsmul_eq_mul,
    map_mul, map_natCast] at hcast
  rw [hu.mul_left_inj, ZMod.natCast_eq_natCast_iff, ← Nat.sub_add_cancel h, pow_add] at hcast
  exact (Nat.ModEq.mul_right_cancel' (pow_ne_zero n (Fact.out : p.Prime).ne_zero) hcast)
    |>.eq_of_lt_of_lt (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

variable [NumberField K]

/-- Each layer of a `ℤ_p`-extension of a number field is a number field. -/
instance numberField_layer (n : ℕ) : NumberField (E.layer n) :=
  .of_module_finite K _

/-- The **layer norm** `ClassGroup (𝓞 Kₘ) →* ClassGroup (𝓞 Kₙ)` for `n ≤ m`: the relative norm
on ideal classes along the inclusion `Kₙ ⊆ Kₘ` (`TauCeti.ZpExtension.layerAlgebra`). -/
noncomputable def layerNorm {n m : ℕ} (h : n ≤ m) :
    ClassGroup (𝓞 (E.layer m)) →* ClassGroup (𝓞 (E.layer n)) :=
  letI := E.layerAlgebra h
  ClassGroup.relNorm (𝓞 (E.layer n))

/-- The **layer extension** `ClassGroup (𝓞 Kₙ) →* ClassGroup (𝓞 Kₘ)` for `n ≤ m`: extension of
ideals on ideal classes along the inclusion `Kₙ ⊆ Kₘ` (`TauCeti.ZpExtension.layerAlgebra`). -/
noncomputable def layerExtend {n m : ℕ} (h : n ≤ m) :
    ClassGroup (𝓞 (E.layer n)) →* ClassGroup (𝓞 (E.layer m)) :=
  letI := E.layerAlgebra h
  ClassGroup.extendedHom (𝓞 (E.layer n)) (𝓞 (E.layer m))

/-- The layer norm sends the class of a nonzero ideal `I` of `𝓞 Kₘ` to the class of its relative
norm `Ideal.relNorm (𝓞 Kₙ) I`. -/
@[simp]
theorem layerNorm_mk0 {n m : ℕ} (h : n ≤ m) (I : (Ideal (𝓞 (E.layer m)))⁰) :
    letI := E.layerAlgebra h
    E.layerNorm h (ClassGroup.mk0 I) = ClassGroup.mk0 (Ideal.relNorm0 (𝓞 (E.layer n)) I) :=
  letI := E.layerAlgebra h
  ClassGroup.relNorm_mk0 I

/-- The layer extension sends the class of a nonzero ideal `I` of `𝓞 Kₙ` to the class of its
extension `I 𝓞 Kₘ`. -/
@[simp]
theorem layerExtend_mk0 {n m : ℕ} (h : n ≤ m) (I : (Ideal (𝓞 (E.layer n)))⁰) :
    letI := E.layerAlgebra h
    E.layerExtend h (ClassGroup.mk0 I) =
      ClassGroup.mk0 (ClassGroup.extendedIdeal (𝓞 (E.layer n)) (𝓞 (E.layer m)) I) :=
  letI := E.layerAlgebra h
  ClassGroup.extendedHom_mk0 _ _ I

/-- **Norming an extended class is the power `p ^ (m - n)`**: for `n ≤ m` and an ideal class `c`
of `𝓞 Kₙ`, the norm from `Kₘ` of the extension of `c` to `Kₘ` is `c ^ p ^ (m - n)`. -/
@[simp]
theorem layerNorm_layerExtend {n m : ℕ} (h : n ≤ m) (c : ClassGroup (𝓞 (E.layer n))) :
    E.layerNorm h (E.layerExtend h c) = c ^ p ^ (m - n) := by
  let := E.layerAlgebra h
  rw [layerNorm, layerExtend, ClassGroup.relNorm_extendedHom,
    ← IsFractionRing.finrank_eq _ (E.layer n) _ (E.layer m), E.finrank_layerAlgebra h]

/-- **Extending the norm of a class gives the product of its conjugates**: for `n ≤ m` and an
ideal class `c` of `𝓞 Kₘ`, the extension to `Kₘ` of the norm of `c` to `Kₙ` is the product of
the images of `c` under `Gal(Kₘ / Kₙ)`. -/
theorem layerExtend_layerNorm {n m : ℕ} (h : n ≤ m) (c : ClassGroup (𝓞 (E.layer m))) :
    letI := E.layerAlgebra h
    E.layerExtend h (E.layerNorm h c) =
      ∏ σ : Gal(E.layer m/E.layer n), classGroupAction _ (E.layer m) σ c := by
  let := E.layerAlgebra h
  have := E.isGalois_layerAlgebra h
  rw [layerNorm, layerExtend, ClassGroup.extendedHom_relNorm _ Gal(E.layer m/E.layer n)]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  -- `σ` acts on `𝓞 Kₘ` by the restriction of its action on `Kₘ`.
  rw [classGroupAction_apply, RingEquiv.classGroupEquiv_def]
  exact congrArg (ClassGroup.mulEquiv · c) <| RingEquiv.ext fun _ ↦ RingOfIntegers.ext <| by
    rw [MulSemiringAction.toRingEquiv_apply_apply, RingOfIntegers.coe_smul',
      RingOfIntegers.mapRingEquiv_apply, MulSemiringAction.toRingEquiv_apply_apply]

/-- **Extending the norm of a class is the action of the norm element `ν_{m,n}`**: let `γ` be a
topological generator of `Gal(L / K)`, that is, its `p`-adic integer is a unit. For `n ≤ m` and an
ideal class `c` of `𝓞 Kₘ`, the extension to `Kₘ` of the norm of `c` to `Kₙ` is the product of the
images of `c` under the restrictions to `Kₘ` of `γ ^ (i pⁿ)` for `i < p ^ (m - n)`. -/
theorem layerExtend_layerNorm_eq_prod_pow {n m : ℕ} (h : n ≤ m) {γ : Gal(L/K)}
    (hγ : IsUnit (E.galEquiv γ).toAdd) (c : ClassGroup (𝓞 (E.layer m))) :
    E.layerExtend h (E.layerNorm h c) = ∏ i ∈ Finset.range (p ^ (m - n)),
      classGroupAction Gal(E.layer m/K) (E.layer m)
        ((γ ^ (i * p ^ n)).restrictNormal (E.layer m)) c := by
  classical
  let := E.layerAlgebra h
  have := E.isScalarTower_layerAlgebra h
  have := E.isGalois_layerAlgebra h
  -- Compare both products over their images in `Gal(Kₘ / K)`.
  let rs : Gal(E.layer m/E.layer n) →* Gal(E.layer m/K) := AlgEquiv.restrictScalarsHom K
  let g : ℕ → Gal(E.layer m/K) := fun i ↦ (γ ^ (i * p ^ n)).restrictNormal (E.layer m)
  have hrs : Function.Injective rs := AlgEquiv.restrictScalars_injective K
  have hg := E.injOn_restrictNormal_pow_mul_pow h hγ
  -- Each `g i` fixes `Kₙ`, so it comes from `Gal(Kₘ / Kₙ)`.
  have hsub : (Finset.range (p ^ (m - n))).image g ⊆ Finset.univ.image rs := by
    simp only [Finset.image_subset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact fun i _ ↦ ⟨.ofCommutes (g i).toRingEquiv (E.restrictNormal_pow_mul_pow_apply h γ i),
      AlgEquiv.ext fun _ ↦ by simp [rs]⟩
  -- Both images have `p ^ (m - n)` elements.
  have hcard : (Finset.univ.image rs).card ≤ ((Finset.range (p ^ (m - n))).image g).card := by
    rw [Finset.card_image_of_injective _ hrs, Finset.card_image_of_injOn hg, Finset.card_univ,
      Finset.card_range, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      E.finrank_layerAlgebra h]
  let F : Gal(E.layer m/K) → ClassGroup (𝓞 (E.layer m)) := fun τ ↦
    classGroupAction Gal(E.layer m/K) (E.layer m) τ c
  calc E.layerExtend h (E.layerNorm h c)
      = ∏ σ : Gal(E.layer m/E.layer n), F (rs σ) := by
        rw [layerExtend_layerNorm]
        refine Finset.prod_congr rfl fun σ _ ↦ ?_
        -- `σ` and its restriction of scalars act on `Kₘ` by the same ring automorphism.
        simp only [F, classGroupAction_apply]
        exact congrArg (fun e : E.layer m ≃+* E.layer m ↦ e.classGroupEquiv c) <|
          RingEquiv.ext fun _ ↦ by simp [rs]
    _ = ∏ τ ∈ Finset.univ.image rs, F τ := (Finset.prod_image fun σ _ τ _ h ↦ hrs h).symm
    _ = ∏ τ ∈ (Finset.range (p ^ (m - n))).image g, F τ := by
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
    _ = _ := Finset.prod_image hg

/-- **Transitivity of the layer norm** along `Kₙ ⊆ Kₘ ⊆ Kₖ`. -/
@[simp]
theorem layerNorm_layerNorm {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k)
    (c : ClassGroup (𝓞 (E.layer k))) :
    E.layerNorm hnm (E.layerNorm hmk c) = E.layerNorm (hnm.trans hmk) c := by
  let := E.layerAlgebra hnm
  let := E.layerAlgebra hmk
  let := E.layerAlgebra (hnm.trans hmk)
  have := E.isScalarTower_layerAlgebra_layerAlgebra hnm hmk
  exact ClassGroup.relNorm_relNorm (𝓞 (E.layer m)) c

/-- **Transitivity of the layer extension** along `Kₙ ⊆ Kₘ ⊆ Kₖ`. -/
@[simp]
theorem layerExtend_layerExtend {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k)
    (c : ClassGroup (𝓞 (E.layer n))) :
    E.layerExtend hmk (E.layerExtend hnm c) = E.layerExtend (hnm.trans hmk) c := by
  let := E.layerAlgebra hnm
  let := E.layerAlgebra hmk
  let := E.layerAlgebra (hnm.trans hmk)
  have := E.isScalarTower_layerAlgebra_layerAlgebra hnm hmk
  exact ClassGroup.extendedHom_comp_apply _ _ _ c

end ZpExtension

end TauCeti
