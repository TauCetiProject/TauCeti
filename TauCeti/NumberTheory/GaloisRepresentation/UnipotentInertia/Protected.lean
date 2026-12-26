/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Protected
public import TauCeti.NumberTheory.GaloisRepresentation.UnipotentInertia.AbsoluteGaloisGroup
public import TauCeti.RingTheory.Deformation.Problem.Charpoly
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.FieldTheory.Finite.Card
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.RingTheory.Deformation.Complete.StrictClass
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.Topology.LocallyConstant.Comap

/-!
# Lifts with unipotent inertia of a protected residual representation

Let `K` be a nonarchimedean local field with residue field of order `q` and absolute Galois group
`G_K`, and let `ρbar : G_K → GL₂(k)` be protected (`MonoidHom.IsProtectedAt`): inertia acts through
nontrivial unipotent matrices. Assume that the characteristic `p` of `k` does not divide `q`. This
file studies the lifts `ρ` of `ρbar` on which inertia still acts unipotently, in the sense that
every inertia element has characteristic polynomial `(X - 1) ^ 2`.

Let `τ` be a generator of tame inertia. The condition on all of inertia is equivalent to the single
equation `(ρ(τ) - 1) ^ 2 = 0`. The equation alone does not determine the characteristic polynomial
of `ρ(τ)`: over the dual numbers `k[ε]` the scalar matrix `1 + ε` satisfies it, and its trace is
`2 + 2 * ε`. Here `ρbar(τ)` is not scalar, so some
off-diagonal entry of `ρ(τ)` is a unit, and the Cayley–Hamilton theorem forces the trace of
`ρ(τ) - 1` to vanish.

A choice of basis over the coefficient ring `Λ` puts `ρbar(τ)` in the form `!![1, 1; 0, 1]`, and
then `ρbar` is inflated from the Iwasawa group `⟨σ, τ | σ τ σ⁻¹ = τ ^ q⟩`, in the normal form
`TauCeti.Deformation.IsUnipotentInertiaNormalForm`. Conjugation by the change of basis transports
the classification `TauCeti.Deformation.galoisUnipotentInertiaHomEquiv`. So for `p ≠ 2` the
continuous lifts of `ρbar` with unipotent inertia and a fixed determinant `ψ`, trivial on inertia,
are classified by `Λ⟦X₀, X₁, X₂⟧`, for any basis of the residual representation.

The Frobenius trace relation needs neither the normal form nor a fixed determinant, and it holds for
`p = 2`: the matrices `ρ(τ) - 1` and `ρ(φ)`, for `φ` an arithmetic Frobenius lift, satisfy the
hypotheses of `Matrix.mul_trace_sq_eq_of_mul_eq_smul_mul_fin_two`.

## Main definitions

* `MonoidHom.IsProtectedAt.unipotentInertiaProblem h ψ hψ`: the deformation problem of lifts of a
  protected representation, of any rank `n`, with determinant `ψ` such that every inertia element
  has characteristic polynomial `(X - 1) ^ n`.
* `MonoidHom.IsProtectedAt.unipotentInertiaHomEquiv`: the classification of the continuous lifts by
  `Λ⟦X₀, X₁, X₂⟧` attached to a normal form of `ρbar`.

## Main results

* `MonoidHom.IsProtectedAt.forall_charpoly_eq_iff_sub_one_sq_eq_zero` and its `_of_continuousLift`
  variant: every inertia element has characteristic polynomial `(X - 1) ^ 2` exactly when
  `(ρ(τ) - 1) ^ 2 = 0`, and
  `MonoidHom.IsProtectedAt.unipotentInertiaProblem_eq_unipotentAt_inf_fixedDet`: the corresponding
  equality of deformation problems.
* `MonoidHom.IsProtectedAt.exists_isUnipotentInertiaNormalForm`: the normal form of a protected
  representation.
* `MonoidHom.IsProtectedAt.exists_unipotentInertiaHomEquiv` and
  `MonoidHom.IsProtectedAt.nonempty_unipotentInertiaCorepresentableBy`: the framed deformation ring
  with unipotent inertia and determinant `ψ` is `Λ⟦X₀, X₁, X₂⟧`.
* `MonoidHom.IsProtectedAt.natCard_mul_trace_sq_eq`: a continuous lift with unipotent inertia
  satisfies `q * (tr ρ(φ))² = (1 + q)² * det ρ(φ)`.

## References

* CaptainSude, *Every elliptic curve over a CM number field is modular* (v1.0.0, 2026), Lemma 3.1
  and its proof, for coefficients of residue characteristic five, `q ≡ 1 mod 5` and `ρbar(σ) = 1`.
-/

public section

open CategoryTheory IsLocalRing Matrix Polynomial ValuativeRel
open TauCeti TauCeti.Deformation TauCeti.Deformation.CompleteLocalAlg

universe u v w x

namespace MonoidHom.IsProtectedAt

section Problem

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {G : Type w} [Group G] [TopologicalSpace G]
  {ρbar : G →* GL n k} {I : Subgroup G} (h : ρbar.IsProtectedAt I) (ψ : G →* Λˣ)
  (hψ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (ψ g))

/-- The *unipotent-inertia problem* at a protected place: the lifts `ρ` of the protected
representation `ρbar` of dimension `n` with determinant `ψ` such that every inertia element has
characteristic polynomial `(X - 1) ^ n`. -/
noncomputable def unipotentInertiaProblem : DeformationProblem Λ ρbar :=
  .charpolyOn I (fun _ ↦ (X - 1) ^ Fintype.card n)
      (fun g hg ↦ by simpa using (isProtectedAt_iff_charpoly.mp h).2 g hg) ⊓
    .fixedDet ψ hψ

/-- A lift satisfies the unipotent-inertia problem exactly when every inertia element has
characteristic polynomial `(X - 1) ^ n` and the determinant is `ψ`. -/
@[simp]
theorem mem_unipotentInertiaProblem_obj_iff {A : ArtinLocalAlg Λ k} {ρ : Lift ρbar A} :
    ρ ∈ (h.unipotentInertiaProblem ψ hψ).obj A ↔
      (∀ g ∈ I, (ρ g : Matrix n n A.obj.left).charpoly = (X - 1) ^ Fintype.card n) ∧
        ρ ∈ fixedDetLifts ρbar ψ A := by
  simp [unipotentInertiaProblem]

/-- A continuous lift to a complete coefficient ring satisfies the unipotent-inertia problem exactly
when every inertia element has characteristic polynomial `(X - 1) ^ n` and the determinant is
`ψ`. -/
theorem mem_unipotentInertiaProblem_continuousLiftSubfunctor_obj_iff {A : CompleteLocalAlg Λ k}
    {ρ : ContinuousLift ρbar A} :
    ρ ∈ (h.unipotentInertiaProblem ψ hψ).continuousLiftSubfunctor.obj A ↔
      (∀ g ∈ I, (ρ g : Matrix n n A.obj.left).charpoly = (X - 1) ^ Fintype.card n) ∧
        ∀ g, GeneralLinearGroup.det (ρ g) = Units.map (algebraMap Λ A.obj.left) (ψ g) := by
  rw [unipotentInertiaProblem, DeformationProblem.mem_inf_continuousLiftSubfunctor_obj_iff,
    DeformationProblem.mem_charpolyOn_continuousLiftSubfunctor_obj_iff,
    DeformationProblem.mem_fixedDet_continuousLiftSubfunctor_obj_iff]
  simp

/-- The unipotent-inertia problem does not depend on the basis: a continuous lift satisfies it
exactly when its conjugate by a matrix `Q` over `A` satisfies the problem for the conjugate of
`ρbar` by the reduction of `Q`. -/
theorem conj_mem_unipotentInertiaProblem_continuousLiftSubfunctor_obj_iff
    {ρbar' : G →* GL n k} (h' : ρbar'.IsProtectedAt I)
    (hψ' : ∀ g, GeneralLinearGroup.det (ρbar' g) = Units.map (algebraMap Λ k) (ψ g))
    {A : CompleteLocalAlg Λ k} (Q : GL n A.obj.left)
    (hQ : ∀ g, ρbar' g = GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) Q * ρbar g *
      (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) Q)⁻¹)
    {ρ : ContinuousLift ρbar A} :
    ρ.conj Q hQ ∈ (h'.unipotentInertiaProblem ψ hψ').continuousLiftSubfunctor.obj A ↔
      ρ ∈ (h.unipotentInertiaProblem ψ hψ).continuousLiftSubfunctor.obj A := by
  simp only [mem_unipotentInertiaProblem_continuousLiftSubfunctor_obj_iff,
    ContinuousLift.conj_apply, Units.val_mul, coe_units_inv, charpoly_units_conj, map_mul, map_inv,
    mul_inv_cancel_comm]

end Problem

/-- If the characteristic `p` of the field `k` is prime to the residue characteristic of `K`, it is
not zero, hence a prime number. -/
private theorem fact_prime_of_coprime_ringChar {k : Type*} [Field k]
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {p : ℕ} [CharP k p] (hp : p.Coprime (ringChar 𝓀[K])) : Fact p.Prime := by
  refine ⟨(CharP.char_is_prime_or_zero k p).resolve_right ?_⟩
  rintro rfl
  exact CharP.ringChar_ne_one ((Nat.coprime_zero_left _).mp hp)

section Local

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [CharP k p]
  {ρbar : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
  (h : ρbar.IsProtectedAt (inertiaSubgroup K)) (hp : p.Coprime (ringChar 𝓀[K]))

section Generator

variable {τ : inertiaSubgroup K}
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)

include h hp hτ in
/-- **Unipotent inertia is a condition at a tame generator.** Let `τ` generate tame inertia. A
rank-two lift `ρ` of a protected representation gives every inertia element the characteristic
polynomial `(X - 1) ^ 2` exactly when `(ρ(τ) - 1) ^ 2 = 0`. For the converse direction, some
off-diagonal entry of `ρ(τ)` is a unit because `ρbar(τ)` is a nontrivial unipotent matrix, so the
powers of `ρ(τ)`, which exhaust the image of inertia, have trace two. -/
theorem forall_charpoly_eq_iff_sub_one_sq_eq_zero {A : ArtinLocalAlg Λ k} (ρ : Lift ρbar A) :
    (∀ g ∈ inertiaSubgroup K,
        (ρ g : Matrix (Fin 2) (Fin 2) A.obj.left).charpoly = (X - 1) ^ 2) ↔
      ((ρ τ : Matrix (Fin 2) (Fin 2) A.obj.left) - 1) ^ 2 = 0 := by
  refine ⟨fun hρ ↦ by simpa [hρ τ τ.property] using
    (ρ τ : Matrix (Fin 2) (Fin 2) A.obj.left).aeval_self_charpoly, fun hρ g hg ↦ ?_⟩
  have : Fact p.Prime := fact_prime_of_coprime_ringChar (k := k) hp
  have hc := ρ.isLocallyConstant_residual
  -- The image of inertia is generated by `ρ(τ)`, which has finite order.
  let : TopologicalSpace (GL (Fin 2) A.obj.left) := ⊥
  have : DiscreteTopology (GL (Fin 2) A.obj.left) := ⟨rfl⟩
  have hI := map_inertiaSubgroup_eq_zpowers_of_discrete ρ.isLocallyConstant.continuous
    (ρ.wildInertiaSubgroup_le_ker (h.wildInertiaSubgroup_le_ker hc hp)
      (FiniteField.natCast_natCard_ne_zero hp k)) hτ
  have hmem : ρ g ∈ Subgroup.zpowers (ρ τ) := hI ▸ ⟨g, hg, rfl⟩
  have hfin : IsOfFinOrder (ρ τ) :=
    ρ.toMonoidHom.isOfFinOrder_of_finite_range ρ.isLocallyConstant.range_finite τ
  obtain ⟨m, hm⟩ := (hfin.mem_powers_iff_mem_zpowers).mpr hmem
  obtain ⟨i, j, hij, h0⟩ := h.exists_ne_apply_ne_zero τ.property
    (h.apply_ne_one_of_topologicalClosure_zpowers_eq_top hc hp hτ)
  have hu : IsUnit ((ρ τ : Matrix (Fin 2) (Fin 2) A.obj.left) i j) := by
    rwa [ArtinLocalAlg.isUnit_iff_augmentation_ne_zero, Lift.augmentation_apply_apply]
  rw [← hm, Units.val_pow_eq_pow_val]
  exact charpoly_pow_of_sub_one_sq_eq_zero_fin_two _ hij hu.isRegular.right hρ m

include hp hτ in
/-- For a protected representation of rank two, the condition on the characteristic polynomials of
inertia and the condition `(ρ(τ) - 1) ^ 2 = 0` at a generator `τ` of tame inertia are the same
deformation problem. -/
theorem charpolyOn_inertiaSubgroup_eq_unipotentAt :
    DeformationProblem.charpolyOn (Λ := Λ) (ρbar := ρbar) (inertiaSubgroup K)
        (fun _ ↦ (X - 1) ^ Fintype.card (Fin 2))
        (fun g hg ↦ by simpa using (isProtectedAt_iff_charpoly.mp h).2 g hg) =
      .unipotentAt Λ (τ : Field.absoluteGaloisGroup K) 2
        (by simpa using h.sub_one_pow_card_eq_zero τ.property) :=
  DeformationProblem.ext fun A ρ ↦ by
    simpa [-mem_inertiaSubgroup_iff] using h.forall_charpoly_eq_iff_sub_one_sq_eq_zero hp hτ ρ

include hp hτ in
/-- The unipotent-inertia problem of a protected representation of rank two consists of the lifts
`ρ` with `(ρ(τ) - 1) ^ 2 = 0` and determinant `ψ`, for any generator `τ` of tame inertia. -/
theorem unipotentInertiaProblem_eq_unipotentAt_inf_fixedDet
    (ψ : Field.absoluteGaloisGroup K →* Λˣ)
    (hψ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (ψ g)) :
    h.unipotentInertiaProblem ψ hψ =
      .unipotentAt Λ (τ : Field.absoluteGaloisGroup K) 2
        (by simpa using h.sub_one_pow_card_eq_zero τ.property) ⊓ .fixedDet ψ hψ := by
  rw [unipotentInertiaProblem, h.charpolyOn_inertiaSubgroup_eq_unipotentAt hp hτ]

include h hp hτ in
/-- Over a complete coefficient ring, a continuous rank-two lift `ρ` of a protected representation
gives every inertia element the characteristic polynomial `(X - 1) ^ 2` exactly when
`(ρ(τ) - 1) ^ 2 = 0`, for `τ` a generator of tame inertia. -/
theorem forall_charpoly_eq_iff_sub_one_sq_eq_zero_of_continuousLift {A : CompleteLocalAlg Λ k}
    (ρ : ContinuousLift ρbar A) :
    (∀ g ∈ inertiaSubgroup K,
        (ρ g : Matrix (Fin 2) (Fin 2) A.obj.left).charpoly = (X - 1) ^ 2) ↔
      ((ρ τ : Matrix (Fin 2) (Fin 2) A.obj.left) - 1) ^ 2 = 0 := by
  rw [← DeformationProblem.mem_unipotentAt_continuousLiftSubfunctor_obj_iff
    (h := by simpa using h.sub_one_pow_card_eq_zero τ.property),
    ← h.charpolyOn_inertiaSubgroup_eq_unipotentAt hp hτ,
    DeformationProblem.mem_charpolyOn_continuousLiftSubfunctor_obj_iff]
  simp [-mem_inertiaSubgroup_iff]

end Generator

section Trace

/-- Let `r : G_K → GL₂(R)` be trivial on wild inertia, and let `τ` be an inertia element with
`(r(τ) - 1) ^ 2 = 0` such that some off-diagonal entry of `r(τ)` is a unit. Then every arithmetic
Frobenius lift `φ` satisfies `q * (tr r(φ))² = (1 + q)² * det r(φ)`. -/
theorem _root_.TauCeti.IsArithFrobeniusLift.natCard_mul_trace_sq_eq
    {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ) {R : Type*} [CommRing R]
    {r : Field.absoluteGaloisGroup K →* GL (Fin 2) R} (hr : wildInertiaSubgroup K ≤ r.ker)
    {τ : Field.absoluteGaloisGroup K} (hτ : τ ∈ inertiaSubgroup K)
    (hN : ((r τ : Matrix (Fin 2) (Fin 2) R) - 1) ^ 2 = 0) {i j : Fin 2} (hij : i ≠ j)
    (hu : IsUnit ((r τ : Matrix (Fin 2) (Fin 2) R) i j)) :
    (Nat.card 𝓀[K] : R) * (r φ : Matrix (Fin 2) (Fin 2) R).trace ^ 2 =
      (1 + Nat.card 𝓀[K]) ^ 2 * (r φ : Matrix (Fin 2) (Fin 2) R).det := by
  refine mul_trace_sq_eq_of_mul_eq_smul_mul_fin_two (N := (r τ : Matrix (Fin 2) (Fin 2) R) - 1)
    hN (i := i) (j := j) (by simpa [one_apply_ne hij] using hu) ?_
  have hw : φ * τ * φ⁻¹ * (τ ^ Nat.card 𝓀[K])⁻¹ ∈ wildInertiaSubgroup K :=
    toTameQuotient_eq_one_iff.mp (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow,
        hφ.toTameQuotient_mul_toTameQuotient_mul_inv hτ, mul_inv_cancel])
  have hrel : r φ * r τ = r τ ^ Nat.card 𝓀[K] * r φ := by
    simpa [mul_inv_eq_iff_eq_mul] using MonoidHom.mem_ker.mp (hr hw)
  have hrel' := congrArg Units.val hrel
  rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val] at hrel'
  rwa [Nat.cast_smul_eq_nsmul, ← semiconjBy_one_add_one_add_pow_iff_of_sq_eq_zero hN,
    add_sub_cancel, SemiconjBy]

include h hp in
/-- **The trace relation at a protected place.** If a continuous lift `ρ` of a protected
representation has unipotent inertia, then every arithmetic Frobenius lift `φ` satisfies
`q * (tr ρ(φ))² = (1 + q)² * det ρ(φ)`. -/
theorem natCard_mul_trace_sq_eq {A : CompleteLocalAlg Λ k} {ρ : ContinuousLift ρbar A}
    (hρ : ∀ g ∈ inertiaSubgroup K,
      (ρ g : Matrix (Fin 2) (Fin 2) A.obj.left).charpoly = (X - 1) ^ 2)
    {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ) :
    (Nat.card 𝓀[K] : A.obj.left) * (ρ φ : Matrix (Fin 2) (Fin 2) A.obj.left).trace ^ 2 =
      (1 + Nat.card 𝓀[K]) ^ 2 * (ρ φ : Matrix (Fin 2) (Fin 2) A.obj.left).det := by
  have : Fact p.Prime := fact_prime_of_coprime_ringChar (k := k) hp
  obtain ⟨τ, hτ, hne⟩ := not_le_iff_exists_mem_notMem.mp h.not_le_ker
  obtain ⟨i, j, hij, h0⟩ := h.exists_ne_apply_ne_zero hτ hne
  refine hφ.natCard_mul_trace_sq_eq (r := ρ.toMonoidHom)
    (ρ.wildInertiaSubgroup_le_ker (h.wildInertiaSubgroup_le_ker ρ.isLocallyConstant_residual hp)
      (FiniteField.natCast_natCard_ne_zero hp k)) hτ ?_ hij ?_
  · simpa [hρ τ hτ] using (ρ τ : Matrix (Fin 2) (Fin 2) A.obj.left).aeval_self_charpoly
  · rw [CompleteLocalAlg.isUnit_iff_augmentation_ne_zero, ContinuousLift.coe_toMonoidHom]
    rwa [← ρ.map_augmentation_apply, GeneralLinearGroup.map_apply] at h0

include h hp in
/-- **The trace relation for the unipotent-inertia problem.** If a continuous lift `ρ` of a
protected representation has unipotent inertia and determinant `ψ`, then every arithmetic Frobenius
lift `φ` satisfies `q * (tr ρ(φ))² = (1 + q)² * ψ(φ)`. -/
theorem natCard_mul_trace_sq_eq_of_mem_unipotentInertiaProblem
    {ψ : Field.absoluteGaloisGroup K →* Λˣ}
    {hψ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (ψ g)}
    {A : CompleteLocalAlg Λ k} {ρ : ContinuousLift ρbar A}
    (hρ : ρ ∈ (h.unipotentInertiaProblem ψ hψ).continuousLiftSubfunctor.obj A)
    {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ) :
    (Nat.card 𝓀[K] : A.obj.left) * (ρ φ : Matrix (Fin 2) (Fin 2) A.obj.left).trace ^ 2 =
      (1 + Nat.card 𝓀[K]) ^ 2 * algebraMap Λ A.obj.left (ψ φ) := by
  rw [mem_unipotentInertiaProblem_continuousLiftSubfunctor_obj_iff, Fintype.card_fin] at hρ
  rw [h.natCard_mul_trace_sq_eq hp hρ.1 hφ, ← GeneralLinearGroup.val_det_apply, hρ.2 φ]
  simp

end Trace

section NormalForm

variable {σ : Field.absoluteGaloisGroup K} {τ : inertiaSubgroup K} (hσ : IsArithFrobeniusLift K σ)
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  {ψ : Field.absoluteGaloisGroup K →* Λˣ}

omit [CharP k p] in
/-- A homomorphism trivial on wild inertia factors through the projection to the Iwasawa group. -/
private theorem exists_apply_toIwasawaGroup_eq {M : Type*} [Group M]
    {f : Field.absoluteGaloisGroup K →* M} (hf : wildInertiaSubgroup K ≤ f.ker) :
    ∃ f' : IwasawaGroup K →* M, ∀ g, f' (toIwasawaGroup hσ τ hτ g) = f g :=
  ⟨MonoidHom.liftOfSurjective (toIwasawaGroup hσ τ hτ : Field.absoluteGaloisGroup K →* _)
    (isQuotientMap_toIwasawaGroup hσ hτ).surjective ⟨f, (ker_toIwasawaGroup hσ hτ).trans_le hf⟩,
    fun g ↦ MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f, _⟩ g⟩

include hp in
/-- When the inflation of `ρ'` to `G_K` is protected, its problem
`TauCeti.Deformation.galoisUnipotentInertiaProblem`, stated at the tame generator `τ`, is the
unipotent-inertia problem. -/
theorem _root_.TauCeti.Deformation.galoisUnipotentInertiaProblem_eq_unipotentInertiaProblem
    {ρ' : IwasawaGroup K →* GL (Fin 2) k} {χ : IwasawaGroup K →* Λˣ}
    (h' : (ρ'.comp (toIwasawaGroup hσ τ hτ :
      Field.absoluteGaloisGroup K →* IwasawaGroup K)).IsProtectedAt (inertiaSubgroup K))
    (hτ' : ((ρ' (iwasawaTau K) : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0)
    (hχ : ∀ g, GeneralLinearGroup.det (ρ' g) = Units.map (algebraMap Λ k) (χ g)) :
    galoisUnipotentInertiaProblem hσ hτ χ hτ' hχ =
      h'.unipotentInertiaProblem (χ.comp (toIwasawaGroup hσ τ hτ :
        Field.absoluteGaloisGroup K →* IwasawaGroup K)) fun g ↦ hχ (toIwasawaGroup hσ τ hτ g) :=
  DeformationProblem.ext fun A ρ ↦ by
    rw [mem_galoisUnipotentInertiaProblem_obj_iff, mem_unipotentInertiaProblem_obj_iff,
      ← h'.forall_charpoly_eq_iff_sub_one_sq_eq_zero hp hτ, Fintype.card_fin]

include h hp in
/-- **The normal form of a protected representation.** Let `Λ` be a Henselian local ring with
residue field `k` of characteristic not two, and let `ψ` be a lift of `det ρbar` trivial on inertia.
After conjugation by the reduction of a matrix `P` over `Λ`, the representation `ρbar` is inflated
from a representation `ρ'` of the Iwasawa group in the normal form
`TauCeti.Deformation.IsUnipotentInertiaNormalForm`, with determinant lifted by the character `χ`
whose inflation is `ψ`. -/
theorem exists_isUnipotentInertiaNormalForm [HenselianLocalRing Λ]
    (hk : Function.Surjective (algebraMap Λ k)) (h2 : (2 : k) ≠ 0) (hc : IsLocallyConstant ρbar)
    (hψI : inertiaSubgroup K ≤ ψ.ker)
    (hψc : ∀ A : ArtinLocalAlg Λ k,
      IsLocallyConstant ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp ψ))
    (hψ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (ψ g)) :
    ∃ (P : GL (Fin 2) Λ) (ρ' : IwasawaGroup K →* GL (Fin 2) k) (χ : IwasawaGroup K →* Λˣ)
      (δ z : Λ), IsUnipotentInertiaNormalForm ρ' χ δ z ∧
        (∀ g, ρ' (toIwasawaGroup hσ τ hτ g) = GeneralLinearGroup.map (algebraMap Λ k) P * ρbar g *
          (GeneralLinearGroup.map (algebraMap Λ k) P)⁻¹) ∧
        ∀ g, χ (toIwasawaGroup hσ τ hτ g) = ψ g := by
  have : Fact p.Prime := fact_prime_of_coprime_ringChar (k := k) hp
  have : IsLocalHom (algebraMap Λ k) := .of_surjective _ hk
  -- Normalise `ρbar(τ)` to the standard transvection, by a matrix lifted to `Λ`.
  obtain ⟨Pbar, hPbar⟩ := isConj_iff.mp
    (GeneralLinearGroup.isConj_upperRightHom_one_of_isNilpotent_sub_one
      (h.isNilpotent_sub_one _ τ.property)
      (h.apply_ne_one_of_topologicalClosure_zpowers_eq_top hc hp hτ))
  obtain ⟨P, rfl⟩ := GeneralLinearGroup.map_surjective (algebraMap Λ k) hk Pbar
  have hw := h.wildInertiaSubgroup_le_ker hc hp
  obtain ⟨ρ', hρ'⟩ := exists_apply_toIwasawaGroup_eq hσ hτ
    (f := (MulAut.conj (GeneralLinearGroup.map (algebraMap Λ k) P)).toMonoidHom.comp ρbar)
    (hw.trans (ker_comp_of_injective _ _ (MulAut.conj _).injective).ge)
  obtain ⟨χ, hχ⟩ := exists_apply_toIwasawaGroup_eq hσ hτ
    ((wildInertiaSubgroup_le_inertiaSubgroup K).trans hψI)
  have hq := isQuotientMap_toIwasawaGroup hσ hτ
  obtain ⟨δ, z, hn⟩ := Deformation.exists_isUnipotentInertiaNormalForm (ρbar := ρ') (χ := χ) hk h2
    (hq.isLocallyConstant_comp_iff.mp (by
      convert hc.comp (MulAut.conj (GeneralLinearGroup.map (algebraMap Λ k) P)) using 1
      exact funext hρ'))
    (by
      rw [← toIwasawaGroup_tameGenerator hσ hτ, hρ']
      exact (congrArg Units.val hPbar).trans (by simp))
    (fun A ↦ hq.isLocallyConstant_comp_iff.mp (by
      convert hψc A using 1
      exact funext fun g ↦
        congrArg (Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)) (hχ g)))
    (by rw [← toIwasawaGroup_tameGenerator hσ hτ, hχ]; exact hψI τ.property)
    (by
      rw [← toIwasawaGroup_frobenius hσ hτ, hρ', hχ, ← GeneralLinearGroup.val_det_apply,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_mul,
        map_inv, mul_inv_cancel_comm, hψ]
      simp)
  exact ⟨P, ρ', χ, δ, z, hn, hρ', hχ⟩

section Conj

variable {P : GL (Fin 2) Λ} {ρ' : IwasawaGroup K →* GL (Fin 2) k}
  (hP : ∀ g, ρ' (toIwasawaGroup hσ τ hτ g) = GeneralLinearGroup.map (algebraMap Λ k) P * ρbar g *
    (GeneralLinearGroup.map (algebraMap Λ k) P)⁻¹)

omit [CharP k p] in
include h hP in
/-- The inflation of `ρ'` to `G_K` is protected, being conjugate to `ρbar`. -/
private theorem isProtectedAt_comp_toIwasawaGroup :
    (ρ'.comp (toIwasawaGroup hσ τ hτ :
      Field.absoluteGaloisGroup K →* IwasawaGroup K)).IsProtectedAt (inertiaSubgroup K) := by
  rw [← isProtectedAt_conj_iff (GeneralLinearGroup.map (algebraMap Λ k) P)] at h
  convert h
  exact MonoidHom.ext hP

omit [CharP k p] in
include hP in
/-- `ρbar` is the conjugate of the inflation of `ρ'` by the reduction of the image of `P⁻¹` in
`GL₂(A)`. -/
private theorem apply_eq_conj_inv (A : CompleteLocalAlg Λ k) (g : Field.absoluteGaloisGroup K) :
    ρbar g = GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k)
        (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P)⁻¹ *
      (ρ'.comp (toIwasawaGroup hσ τ hτ : Field.absoluteGaloisGroup K →* IwasawaGroup K)) g *
      (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k)
        (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P)⁻¹)⁻¹ := by
  have hPA : GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k)
      (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P) =
        GeneralLinearGroup.map (algebraMap Λ k) P := by
    rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp, AlgHom.comp_algebraMap]
  rw [map_inv, hPA, MonoidHom.comp_apply, MonoidHom.coe_ofClass, hP]
  group

end Conj

end NormalForm

end Local

section Classification

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ] {k : Type u} [Field k] [Algebra Λ k]
  {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [CharP k p]
  {ρbar : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
  (h : ρbar.IsProtectedAt (inertiaSubgroup K)) (hp : p.Coprime (ringChar 𝓀[K]))
  {ψ : Field.absoluteGaloisGroup K →* Λˣ}
  (hψ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (ψ g))
  (hk : Function.Surjective (algebraMap Λ k))
  {σ : Field.absoluteGaloisGroup K} {τ : inertiaSubgroup K} (hσ : IsArithFrobeniusLift K σ)
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  {P : GL (Fin 2) Λ} {ρ' : IwasawaGroup K →* GL (Fin 2) k} {χ : IwasawaGroup K →* Λˣ} {δ z : Λ}
  (hn : IsUnipotentInertiaNormalForm ρ' χ δ z)
  (hP : ∀ g, ρ' (toIwasawaGroup hσ τ hτ g) = GeneralLinearGroup.map (algebraMap Λ k) P * ρbar g *
    (GeneralLinearGroup.map (algebraMap Λ k) P)⁻¹)
  (hχ : ∀ g, χ (toIwasawaGroup hσ τ hτ g) = ψ g)

include hχ hp in
/-- **The framed deformation ring with unipotent inertia, for a chosen normal form.** Let `P`
conjugate `ρbar` to the inflation of a representation `ρ'` in normal form, as provided by
`MonoidHom.IsProtectedAt.exists_isUnipotentInertiaNormalForm`. The continuous lifts of `ρbar` to `A`
with unipotent inertia and determinant `ψ` correspond to the morphisms `Λ⟦X₀, X₁, X₂⟧ ⟶ A`: the lift
attached to a morphism is the conjugate by `P⁻¹` of the one attached to it by
`TauCeti.Deformation.galoisUnipotentInertiaHomEquiv`
(`MonoidHom.IsProtectedAt.coe_unipotentInertiaHomEquiv_apply`). -/
noncomputable def unipotentInertiaHomEquiv (A : CompleteLocalAlg Λ k) :
    (mvPowerSeries Λ (Fin 3) hk ⟶ A) ≃
      {ρ : ContinuousLift ρbar A //
        ρ ∈ (h.unipotentInertiaProblem ψ hψ).continuousLiftSubfunctor.obj A} :=
  (galoisUnipotentInertiaHomEquiv hσ hτ hn hk A).trans <|
    (ContinuousLift.conjEquiv _ (apply_eq_conj_inv hσ hτ hP A)).subtypeEquiv fun ρ ↦ by
      obtain rfl : χ.comp (toIwasawaGroup hσ τ hτ :
        Field.absoluteGaloisGroup K →* IwasawaGroup K) = ψ := MonoidHom.ext hχ
      rw [galoisUnipotentInertiaProblem_eq_unipotentInertiaProblem hp hσ hτ
        (h.isProtectedAt_comp_toIwasawaGroup hσ hτ hP), ContinuousLift.conjEquiv_apply,
        conj_mem_unipotentInertiaProblem_continuousLiftSubfunctor_obj_iff]

variable {A B : CompleteLocalAlg Λ k} (φ : mvPowerSeries Λ (Fin 3) hk ⟶ A)

/-- The value at `g` of the lift attached to `φ : Λ⟦X₀, X₁, X₂⟧ ⟶ A` is the conjugate by `P⁻¹` of
the value of the lift attached to `φ` by
`TauCeti.Deformation.galoisUnipotentInertiaHomEquiv`. -/
theorem coe_unipotentInertiaHomEquiv_apply (g : Field.absoluteGaloisGroup K) :
    (h.unipotentInertiaHomEquiv hp hψ hk hσ hτ hn hP hχ A φ).val g =
      (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P)⁻¹ *
        (galoisUnipotentInertiaHomEquiv hσ hτ hn hk A φ).val g *
          GeneralLinearGroup.map (algebraMap Λ A.obj.left) P := by
  rw [unipotentInertiaHomEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  refine (DFunLike.congr_fun (ContinuousLift.conjEquiv_apply _ _ _) g).trans ?_
  rw [ContinuousLift.conj_apply, inv_inv]

/-- The correspondence `unipotentInertiaHomEquiv` is natural: composing with a morphism `f : A ⟶ B`
pushes the lift forward along `f`. -/
theorem unipotentInertiaHomEquiv_comp (f : A ⟶ B) :
    (h.unipotentInertiaHomEquiv hp hψ hk hσ hτ hn hP hχ B (φ ≫ f)).val =
      (h.unipotentInertiaHomEquiv hp hψ hk hσ hτ hn hP hχ A φ).val.map f := by
  ext1 g
  have hPf : GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left)
      (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P) =
        GeneralLinearGroup.map (algebraMap Λ B.obj.left) P := by
    rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp, AlgHom.comp_algebraMap]
  rw [ContinuousLift.map_apply, coe_unipotentInertiaHomEquiv_apply,
    coe_unipotentInertiaHomEquiv_apply, galoisUnipotentInertiaHomEquiv_comp,
    ContinuousLift.map_apply, map_mul, map_mul, map_inv, hPf]

include hp hk in
/-- **The framed deformation ring with unipotent inertia of a protected representation is
`Λ⟦X₀, X₁, X₂⟧`.** Let `Λ` be a complete Noetherian local ring with residue field `k` of
characteristic `p ≠ 2` prime to `q`, let `ρbar` be a locally constant protected representation of
`G_K` over `k`, and let `ψ` be a continuous lift of `det ρbar` to `Λ` trivial on inertia. The
continuous lifts of `ρbar` to `A` with unipotent inertia and determinant `ψ` correspond, naturally
in `A`, to the morphisms `Λ⟦X₀, X₁, X₂⟧ ⟶ A`. -/
theorem exists_unipotentInertiaHomEquiv (h2 : (2 : k) ≠ 0) (hc : IsLocallyConstant ρbar)
    (hψI : inertiaSubgroup K ≤ ψ.ker)
    (hψc : ∀ A : ArtinLocalAlg Λ k,
      IsLocallyConstant ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp ψ)) :
    ∃ e : ∀ A : CompleteLocalAlg Λ k, (mvPowerSeries Λ (Fin 3) hk ⟶ A) ≃
        {ρ : ContinuousLift ρbar A //
          ρ ∈ (h.unipotentInertiaProblem ψ hψ).continuousLiftSubfunctor.obj A},
      ∀ ⦃A B : CompleteLocalAlg Λ k⦄ (φ : mvPowerSeries Λ (Fin 3) hk ⟶ A) (f : A ⟶ B),
        (e B (φ ≫ f)).val = (e A φ).val.map f := by
  obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift K
  obtain ⟨τ, hτ⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K
  obtain ⟨P, ρ', χ, δ, z, hn, hP, hχ⟩ :=
    h.exists_isUnipotentInertiaNormalForm hp hσ hτ hk h2 hc hψI hψc hψ
  exact ⟨h.unipotentInertiaHomEquiv hp hψ hk hσ hτ hn hP hχ,
    fun _ _ ↦ h.unipotentInertiaHomEquiv_comp hp hψ hk hσ hτ hn hP hχ⟩

end Classification

section Corepresentable

/-! The functor of continuous lifts takes values in the universe of the coefficients only when the
local field lives there too, so the corepresentation fixes a single universe. -/

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ] {k : Type u} [Field k] [Algebra Λ k]
  {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [CharP k p]
  {ρbar : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
  (h : ρbar.IsProtectedAt (inertiaSubgroup K)) (hp : p.Coprime (ringChar 𝓀[K]))
  {ψ : Field.absoluteGaloisGroup K →* Λˣ}
  (hψ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (ψ g))
  (hk : Function.Surjective (algebraMap Λ k))

include hp in
/-- **The framed deformation ring with unipotent inertia of a protected representation is
`Λ⟦X₀, X₁, X₂⟧`**, as a corepresentation of the functor of continuous lifts of `ρbar` with unipotent
inertia and determinant `ψ` on `\hat{C}_Λ`. The hypotheses are those of
`MonoidHom.IsProtectedAt.exists_unipotentInertiaHomEquiv`. -/
theorem nonempty_unipotentInertiaCorepresentableBy (h2 : (2 : k) ≠ 0) (hc : IsLocallyConstant ρbar)
    (hψI : inertiaSubgroup K ≤ ψ.ker)
    (hψc : ∀ A : ArtinLocalAlg Λ k,
      IsLocallyConstant ((Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)).comp ψ)) :
    Nonempty ((h.unipotentInertiaProblem ψ hψ).continuousLiftSubfunctor.toFunctor.CorepresentableBy
      (mvPowerSeries Λ (Fin 3) hk)) := by
  obtain ⟨e, he⟩ := h.exists_unipotentInertiaHomEquiv hp hψ hk h2 hc hψI hψc
  exact ⟨{ homEquiv := fun {A} ↦ e A, homEquiv_comp := fun f φ ↦ Subtype.ext (he φ f) }⟩

end Corepresentable

end MonoidHom.IsProtectedAt
