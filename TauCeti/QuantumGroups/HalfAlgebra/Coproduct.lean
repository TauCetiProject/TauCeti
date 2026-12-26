/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.Algebra.FreeAlgebra.BraidedCoproduct
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Normalization

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.FreeAlgebra.Grading
import TauCeti.Algebra.Group.AddChar.Nat
import TauCeti.Algebra.Star.Free
import TauCeti.Algebra.Coalgebra.Contraction
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearForm.TensorProduct.BilinMap

/-!
# The free braided coproduct for Lusztig's half

The free algebra on homogeneous generators has a coproduct into its bicharacter-twisted tensor
square. The coproduct sends each generator to the sum of its two inclusions, and the constant
term is its counit. We use any internal grading in which the free generators are homogeneous,
including the grading by multidegrees. The pairing uses the values of the bicharacter on pairs
of generator degrees.

Contraction against a simple generator in the first factor recovers the left skew derivative
for the transposed generator braiding. Contraction in the second factor recovers the right skew
derivative for the original braiding. For symmetric generator braiding the coproduct is adjoint
to multiplication for Lusztig's form with any generator norms, so the radical is a coideal when
the half algebra is projective over the base ring. The adjunction holds more generally for every
bilinear map into a commutative algebra that obeys Lusztig's recursion with arbitrary generator
norms, such as forms whose norms `(1 - qᵢ²)⁻¹` only exist after completing the base ring.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

open BraidedTensorProduct FreeAlgebra

variable {R I G : Type*} [CommSemiring R] [AddCommMonoid G] [DecidableEq G]
variable (𝒯 : G → Submodule R (FreeAlgebra R I)) [GradedAlgebra 𝒯]
variable {deg : I → G} (hι : ∀ i, ι R i ∈ 𝒯 (deg i))
variable (χ : AddChar G (AddChar G R))

local notation "A" => FreeAlgebra R I
local notation "C" => freeBraidedComul 𝒯 hι χ
local notation "δ" => freeBraidedComulLinear 𝒯 hι χ

section Pairing

variable [DecidableEq I]

local notation "T" => BraidedTensorProduct R 𝒯 𝒯 χ
local notation "ε" => (algebraMapInv : A →ₐ[R] R)
local notation "β" => fun i j => χ (deg i) (deg j)
local notation "βᵀ" => fun i j => χ (deg j) (deg i)
local notation "B" => freePairing (fun i j => χ (deg i) (deg j))

/-- Applying the generator's pairing functional to the first factor of the coproduct gives the
left skew derivative for the transposed generator braiding. -/
@[simp]
theorem freeBraidedComul_contract_left (i : I) (x : A) :
    TensorProduct.lid R A ((B (ι R i)).rTensor A (C x).toTensorProduct) = freeRemove βᵀ i x := by
  let p : T →ₗ[R] A := (TensorProduct.lid R A).toLinearMap ∘ₗ
    (B (ι R i)).rTensor A ∘ₗ (ofLinearEquiv 𝒯 𝒯 χ).symm.toLinearMap
  let e := augmentLeft 𝒯 𝒯 χ ε (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)
  have hp (a b : A) : p (tmul 𝒯 𝒯 χ a b) = B (ι R i) a • b := by simp [p]
  have hmul (j : I) (t : T) : p (C (ι R j) * t) =
      (if i = j then 1 else 0 : R) • e t + χ (deg j) (deg i) • (ι R j * p t) := by
    induction t using BraidedTensorProduct.inductionOn with
    | tmul a b =>
      rw [freeBraidedComul_ι, add_mul, tmul_one_mul_tmul,
        tmul_mul_tmul_of_mem_left 𝒯 𝒯 χ _ (hι j)]
      simp only [one_mul, map_add, hp,
        ← GradedAlgHom.coe_toAlgHom, rescale_toAlgHom_eq_diagScale 𝒯 hι,
        freePairing_ι_ι_mul, freePairing_ι_diagScale, e, augmentLeft_tmul,
        mul_smul, mul_smul_comm]
    | add a b ha hb =>
      simp only [mul_add, map_add, smul_add, ha, hb]
      abel
  suffices hpC : p (C x) = freeRemove βᵀ i x by simpa [p] using hpC
  induction x using FreeAlgebra.induction_ι_mul with
  | one =>
    rw [map_one, BraidedTensorProduct.one_def, hp]
    simp
  | smul a x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul j x hx =>
    -- The leftmost generator crosses the first tensor factor only in the second summand.
    rw [map_mul, hmul, hx, freeRemove_ι_mul]
    by_cases hij : i = j <;> simp [e, hij]

/-- Applying the generator's pairing functional to the second factor of the coproduct gives the
right skew derivative for the original generator braiding. -/
@[simp]
theorem freeBraidedComul_contract_right (i : I) (x : A) :
    TensorProduct.rid R A ((B (ι R i)).lTensor A (C x).toTensorProduct) =
      freeRemoveRight β i x := by
  let p : T →ₗ[R] A := (TensorProduct.rid R A).toLinearMap ∘ₗ
    (B (ι R i)).lTensor A ∘ₗ (ofLinearEquiv 𝒯 𝒯 χ).symm.toLinearMap
  let e := augmentRight 𝒯 𝒯 χ ε (fun _ _ => algebraMapInv_eq_zero_of_mem 𝒯 hι)
  have hp (a b : A) : p (tmul 𝒯 𝒯 χ a b) = B (ι R i) b • a := by simp [p]
  have hmul (j : I) (t : T) : p (t * C (ι R j)) =
      (if i = j then 1 else 0 : R) • e t + χ (deg i) (deg j) • (p t * ι R j) := by
    induction t using BraidedTensorProduct.inductionOn with
    | tmul a b =>
      rw [freeBraidedComul_ι, mul_add, tmul_mul_tmul_of_mem_right 𝒯 𝒯 χ a b (hι j),
        tmul_mul_one_tmul]
      simp only [mul_one, map_add, hp, ← GradedAlgHom.coe_toAlgHom,
        rescale_toAlgHom_eq_diagScale 𝒯 hι, freePairing_ι_diagScale,
        freePairing_ι_mul_ι, rightRescaleChar_apply, e, augmentRight_tmul,
        mul_smul, smul_mul_assoc, add_comm]
    | add a b ha hb =>
      simp only [add_mul, map_add, smul_add, ha, hb]
      abel
  suffices h : ∀ y : A, p (C (star y)) = freeRemoveRight β i (star y) by
    simpa [p] using h (star x)
  intro y
  induction y using FreeAlgebra.induction_ι_mul with
  | one =>
    rw [star_one, map_one, BraidedTensorProduct.one_def, hp]
    simp
  | smul a y hy => simp [FreeAlgebra.star_smul, hy]
  | add y z hy hz => simp [hy, hz]
  | ι_mul j y hy =>
    rw [star_mul, star_ι, map_mul, hmul, hy, freeRemoveRight_mul_ι]
    by_cases hij : i = j <;> simp [e, hij]

local notation "BB" => LinearMap.BilinForm.tmul B B

/-- The left skew derivative for the transposed generator braiding commutes with the coproduct
when applied in the first tensor factor. -/
theorem freeBraidedComul_freeRemove (i : I) (x : A) :
    (C (freeRemove βᵀ i x)).toTensorProduct =
      (freeRemove βᵀ i).toLinearMap.rTensor A (C x).toTensorProduct := by
  simp only [← freeBraidedComulLinear_apply 𝒯 hι χ]
  let f := B (ι R i)
  let contract := (TensorProduct.lid R A).toLinearMap ∘ₗ f.rTensor A
  have hc : contract ∘ₗ δ = (freeRemove βᵀ i).toLinearMap := LinearMap.ext fun z => by
    simpa only [contract, f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      freeBraidedComulLinear_apply, SigmaDerivation.coe_toLinearMap] using
      freeBraidedComul_contract_left 𝒯 hι χ i z
  have h : δ ∘ₗ (contract ∘ₗ δ) = (contract ∘ₗ δ).rTensor A ∘ₗ δ := by
    simpa only [contract, LinearMap.comp_assoc] using
      LinearMap.comp_lid_rTensor_of_coassoc δ (freeBraidedComulLinear_coassoc 𝒯 hι χ) f
  rw [hc] at h
  exact DFunLike.congr_fun h x

/-- The right skew derivative commutes with the coproduct when applied in the second tensor
factor. -/
theorem freeBraidedComul_freeRemoveRight (i : I) (x : A) :
    (C (freeRemoveRight β i x)).toTensorProduct =
      (freeRemoveRight β i).lTensor A (C x).toTensorProduct := by
  simp only [← freeBraidedComulLinear_apply 𝒯 hι χ]
  let f := B (ι R i)
  let contract := (TensorProduct.rid R A).toLinearMap ∘ₗ f.lTensor A
  have hc : contract ∘ₗ δ = freeRemoveRight β i := LinearMap.ext fun z => by
    simpa only [contract, f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      freeBraidedComulLinear_apply] using
      freeBraidedComul_contract_right 𝒯 hι χ i z
  have h : δ ∘ₗ (contract ∘ₗ δ) = (contract ∘ₗ δ).lTensor A ∘ₗ δ := by
    simpa only [contract, LinearMap.comp_assoc] using
      LinearMap.comp_rid_lTensor_of_coassoc δ (freeBraidedComulLinear_coassoc 𝒯 hι χ) f
  rw [hc] at h
  exact DFunLike.congr_fun h x

/-- **Multiplication is adjoint to the free braided coproduct** for every bilinear map `D` into a
commutative `R`-algebra that obeys Lusztig's recursion with generator norms `c i`:
if `D(1, z)` is the constant term of `z` and `D(θᵢ x, z) = c i · D(x, Lᵢ z)`, then
`D(x y, z) = D(x, z₍₁₎) D(y, z₍₂₎)`, where `z₍₁₎ ⊗ z₍₂₎` is the coproduct of `z`. -/
theorem mul_left_eq_tmul_freeBraidedComul_of_freeRemove
    (hχ : ∀ i j, χ (deg i) (deg j) = χ (deg j) (deg i)) {S : Type*} [CommSemiring S]
    [Algebra R S] (c : I → S) {D : A →ₗ[R] A →ₗ[R] S}
    (hone : ∀ z, D 1 z = algebraMap R S (algebraMapInv z))
    (hmul : ∀ i x z, D (ι R i * x) z = c i * D x (freeRemove β i z)) (x y z : A) :
    D (x * y) z = (LinearMap.BilinMap.tmul D D).compr₂ (LinearMap.mul' R S) (x ⊗ₜ[R] y)
      (C z).toTensorProduct := by
  set DD := (LinearMap.BilinMap.tmul D D).compr₂ (LinearMap.mul' R S)
  simp only [← freeBraidedComulLinear_apply 𝒯 hι χ]
  induction x using FreeAlgebra.induction_ι_mul generalizing z with
  | one =>
    have h : DD (1 ⊗ₜ[R] y) = D y ∘ₗ (TensorProduct.lid R A).toLinearMap ∘ₗ
        (ε).toLinearMap.rTensor A := by
      apply TensorProduct.ext'
      intro a b
      simp only [DD, LinearMap.compr₂_apply, LinearMap.BilinMap.tensorDistrib_tmul,
        LinearMap.mul'_apply, hone, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul]
      rw [map_smul, Algebra.smul_def]
    rw [one_mul, h, ← LinearMap.comp_apply, LinearMap.comp_assoc, LinearMap.comp_assoc,
      lid_rTensor_algebraMapInv_comp_freeBraidedComulLinear, LinearMap.comp_id]
  | smul a x hx => simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply,
      ← TensorProduct.smul_tmul', hx]
  | add x x' hx hx' => simp only [add_mul, map_add, LinearMap.add_apply, TensorProduct.add_tmul,
      hx, hx']
  | ι_mul i x hx =>
    have hβ : (freeRemove βᵀ i).toLinearMap = (freeRemove β i).toLinearMap :=
      congrArg (fun c => (freeRemove c i).toLinearMap) (funext fun j => funext (hχ · j))
    have hRemove : (C (freeRemove β i z)).toTensorProduct =
        (freeRemove β i).toLinearMap.rTensor A (C z).toTensorProduct := by
      have h := freeBraidedComul_freeRemove 𝒯 hι χ i z
      rw [← SigmaDerivation.coe_toLinearMap, hβ, SigmaDerivation.coe_toLinearMap] at h
      exact h
    have h : DD ((ι R i * x) ⊗ₜ[R] y) = LinearMap.mulLeft R (c i) ∘ₗ
        DD (x ⊗ₜ[R] y) ∘ₗ (freeRemove β i).toLinearMap.rTensor A := by
      apply TensorProduct.ext'
      intro a b
      simp [DD, hmul, mul_assoc]
    rw [mul_assoc, hmul, hx, freeBraidedComulLinear_apply 𝒯 hι χ, hRemove]
    simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply,
      freeBraidedComulLinear_apply 𝒯 hι χ] using (DFunLike.congr_fun h (δ z)).symm

/-- In Lusztig's form with generator norms `c`, multiplication is adjoint to the free braided
coproduct against the tensor product form: `B(x y, z) = (B ⊗ B)(x ⊗ y, Δ(z))`. Lusztig's form
itself is the case `c = 1` (`freePairingWithNorms_one`). -/
theorem freePairingWithNorms_mul_left_eq_tmul_freeBraidedComul (c : I → R)
    (hχ : ∀ i j, χ (deg i) (deg j) = χ (deg j) (deg i)) (x y z : A) :
    freePairingWithNorms β c (x * y) z =
      LinearMap.BilinForm.tmul (freePairingWithNorms β c) (freePairingWithNorms β c)
        (x ⊗ₜ[R] y) (C z).toTensorProduct := by
  rw [LinearMap.BilinForm.tmul_eq_compr₂_mul']
  exact mul_left_eq_tmul_freeBraidedComul_of_freeRemove 𝒯 hι χ hχ c
    (freePairingWithNorms_one_left _ c) (freePairingWithNorms_ι_mul_left _ c) x y z

end Pairing

section Radical

variable {K : Type*} [CommRing K] [DecidableEq I]
variable (𝒯 : G → Submodule K (FreeAlgebra K I)) [GradedAlgebra 𝒯]
variable (hι : ∀ i, ι K i ∈ 𝒯 (deg i))
variable (χ : AddChar G (AddChar G K))
variable (hχ : ∀ i j, χ (deg i) (deg j) = χ (deg j) (deg i))

local notation "β" => fun i j => χ (deg i) (deg j)
variable [Module.Projective K (Half (fun i j => χ (deg i) (deg j)) hχ)]

local notation "p" => AlgHom.toLinearMap (halfMk β hχ)
local notation "B" => halfPairing β hχ

/-- The coproduct of a radical vector vanishes after passing to the half algebra in
both factors. -/
theorem map_halfMk_freeBraidedComul_eq_zero {x : FreeAlgebra K I} (hx : x ∈ halfRadical β) :
    TensorProduct.map p p (freeBraidedComul 𝒯 hι χ x).toTensorProduct = 0 := by
  have hB := halfPairing_nondegenerate β hχ
  apply (hB.tmul hB).2
  intro t
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp [ht, hu]
  | tmul u v =>
    obtain ⟨a, rfl⟩ := halfMk_surjective β hχ u
    obtain ⟨b, rfl⟩ := halfMk_surjective β hχ v
    have he : LinearMap.BilinForm.tmul B B (halfMk β hχ a ⊗ₜ[K] halfMk β hχ b) ∘ₗ
        TensorProduct.map p p =
        (freePairing β).tmul (freePairing β) (a ⊗ₜ[K] b) := by
      apply TensorProduct.ext'
      intro u v
      simp
    have hax := (mem_halfRadical_iff_right (χ := β) hχ).mp hx (a * b)
    rw [← freePairingWithNorms_one,
      freePairingWithNorms_mul_left_eq_tmul_freeBraidedComul 𝒯 hι χ 1 hχ,
      freePairingWithNorms_one] at hax
    exact (DFunLike.congr_fun he _).trans hax

include hχ in
/-- The pairing radical is a coideal. Its coproduct lies in the sum of the images of
the radical tensored with the free algebra on either side. Its counit is zero by
`algebraMapInv_eq_zero_of_mem_halfRadical`. -/
theorem freeBraidedComul_mem_halfRadical_tensor_sup {x : FreeAlgebra K I} (hx : x ∈ halfRadical β) :
    (freeBraidedComul 𝒯 hι χ x).toTensorProduct ∈
      LinearMap.range ((halfRadical β).subtype.rTensor (FreeAlgebra K I)) ⊔
      LinearMap.range ((halfRadical β).subtype.lTensor (FreeAlgebra K I)) := by
  have hsurj : Function.Surjective p := halfMk_surjective β hχ
  have hex : Function.Exact (halfRadical β).subtype p := by
    rw [LinearMap.exact_iff, ker_halfMk, Submodule.range_subtype]
  rw [sup_comm, ← TensorProduct.map_ker hex hsurj hex hsurj]
  exact map_halfMk_freeBraidedComul_eq_zero 𝒯 hι χ hχ hx

end Radical

section Families

variable {K B : Type*} [CommRing K] [DecidableEq I] [Semiring B] [Algebra K B]

omit [DecidableEq G] in
/-- **The sum of two braided commuting families.** If `a` and `b` satisfy the relations of
Lusztig's radical for the bicharacter `ψ`, symmetric on generator degrees, the half algebra
is projective over the base ring, and `bⱼ aᵢ = ψ(αⱼ, αᵢ) aᵢ bⱼ`, then the family `aᵢ + bᵢ`
satisfies the relations of Lusztig's radical, as the radical is a coideal for the braided
coproduct. -/
theorem _root_.AddChar.lift_add_eq_zero_of_mem_halfRadical (ψ : AddChar G (AddChar G K))
    (hψ : ∀ i j, ψ (deg i) (deg j) = ψ (deg j) (deg i))
    [Module.Projective K (Half (fun i j => ψ (deg i) (deg j)) hψ)] {a b : I → B}
    (hab : ∀ i j, b j * a i = ψ (deg j) (deg i) • (a i * b j))
    (ha : ∀ x ∈ halfRadical (fun i j => ψ (deg i) (deg j)), FreeAlgebra.lift K a x = 0)
    (hb : ∀ x ∈ halfRadical (fun i j => ψ (deg i) (deg j)), FreeAlgebra.lift K b x = 0)
    {x : FreeAlgebra K I} (hx : x ∈ halfRadical (fun i j => ψ (deg i) (deg j))) :
    FreeAlgebra.lift K (a + b) x = 0 := by
  classical
  let 𝒰 := GradedAlgebra.wordSpan K (ι K) deg
  have hgen : ∀ i, ι K i ∈ 𝒰 (deg i) := GradedAlgebra.mem_wordSpan_self (ι K) deg
  let Φ := BraidedTensorProduct.lift 𝒰 𝒰 ψ (FreeAlgebra.lift K a) (FreeAlgebra.lift K b)
    fun _ _ _ hx _ hy => FreeAlgebra.lift_mul_lift_of_mem_grade 𝒰 hgen ψ hab hx hy
  have hΦ : FreeAlgebra.lift K (a + b) = Φ.comp (freeBraidedComul 𝒰 hgen ψ).toAlgHom :=
    FreeAlgebra.hom_ext (funext fun i => by simp [Φ, freeBraidedComul_toAlgHom])
  -- Both evaluations factor through the half algebra, hence so does the map on the tensor square.
  have hfactor (z : BraidedTensorProduct K 𝒰 𝒰 ψ) : Φ z =
      (LinearMap.mul' K B ∘ₗ TensorProduct.map (halfLift _ hψ (FreeAlgebra.lift K a) ha).toLinearMap
        (halfLift _ hψ (FreeAlgebra.lift K b) hb).toLinearMap)
        (TensorProduct.map (halfMk _ hψ).toLinearMap (halfMk _ hψ).toLinearMap
          z.toTensorProduct) := by
    induction z using BraidedTensorProduct.inductionOn with
    | tmul x y => simp [Φ]
    | add x y hx hy => rw [map_add, hx, hy, BraidedTensorProduct.toTensorProduct_add, map_add,
        map_add]
  rw [hΦ, AlgHom.comp_apply, hfactor, GradedAlgHom.coe_toAlgHom,
    map_halfMk_freeBraidedComul_eq_zero 𝒰 hgen ψ hψ hx, map_zero]

/-- The pointwise sum of two families satisfying Lusztig's radical relations satisfies the same
relations if the families commute across one another with the given symmetric braiding and
the half algebra is projective over the base ring. -/
theorem lift_add_eq_zero_of_mem_halfRadical (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i)
    [Module.Projective K (Half χ hχ)] {a b : I → B}
    (hab : ∀ i j, b j * a i = χ j i • (a i * b j))
    (ha : ∀ x ∈ halfRadical χ, FreeAlgebra.lift K a x = 0)
    (hb : ∀ x ∈ halfRadical χ, FreeAlgebra.lift K b x = 0)
    {x : FreeAlgebra K I} (hx : x ∈ halfRadical χ) :
    FreeAlgebra.lift K (a + b) x = 0 := by
  let ψ := AddChar.finsuppBichar χ
  let d (i : I) := Finsupp.single i (1 : ℕ)
  have hψ (i j : I) : ψ (d i) (d j) = χ i j := AddChar.finsuppBichar_single_single χ i j
  have h : (fun i j => ψ (d i) (d j)) = χ := funext fun i => funext (hψ i)
  have hsymm (i j : I) : ψ (d i) (d j) = ψ (d j) (d i) := by simpa only [hψ] using hχ i j
  have projective (c : I → I → K) (hc : ∀ i j, c i j = c j i) (hc_eq : c = χ) :
      Module.Projective K (Half c hc) := by
    subst c
    infer_instance
  have := projective _ hsymm h
  exact ψ.lift_add_eq_zero_of_mem_halfRadical hsymm
    (fun i j => by simpa only [hψ] using hab i j) (by rwa [h]) (by rwa [h]) (by rwa [h])

end Families

end TauCeti
