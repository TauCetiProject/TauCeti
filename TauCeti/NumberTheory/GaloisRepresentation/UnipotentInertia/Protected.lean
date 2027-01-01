/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Protected
public import TauCeti.NumberTheory.GaloisRepresentation.UnipotentInertia.AbsoluteGaloisGroup
public import TauCeti.RingTheory.Deformation.Problem.Charpoly
public import TauCeti.RingTheory.Deformation.Problem.MinimallyRamified
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.FieldTheory.Finite.Card
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.RingTheory.Deformation.Complete.StrictClass
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.Topology.LocallyConstant.Basic

/-!
# Lifts with unipotent inertia of a protected residual representation

Let `K` be a nonarchimedean local field with residue field of order `q` and absolute Galois group
`G_K`, and let `ρbar : G_K → GL₂(k)` be locally constant and protected (`MonoidHom.IsProtectedAt`):
inertia acts through nontrivial unipotent matrices. Assume that the characteristic `p` of `k` does
not divide `q`. This file studies the lifts `ρ` of `ρbar` on which inertia still acts unipotently,
in the sense that every inertia element has characteristic polynomial `(X - 1) ^ 2`.

Let `τ` be a generator of tame inertia. The condition on all of inertia is equivalent to the single
equation `(ρ(τ) - 1) ^ 2 = 0`. The equation alone does not determine the characteristic polynomial
of `ρ(τ)`: over the dual numbers `k[ε]` the scalar matrix `1 + ε` satisfies it, and its trace
`2 + 2 * ε` differs from `2` when `p ≠ 2`. Here `ρbar(τ)` is not scalar, so some off-diagonal entry
of `ρ(τ)` is a unit, and the Cayley–Hamilton theorem forces the trace of `ρ(τ) - 1` to vanish.

Suppose that `p ≠ 2`, that the coefficient ring `Λ` is a Henselian local ring with residue field
`k`, and that `ψ` is a continuous lift of `det ρbar` to `Λ` trivial on inertia. A choice of basis
over `Λ` puts `ρbar(τ)` in the form `!![1, 1; 0, 1]`, and then `ρbar` is inflated from the Iwasawa
group `⟨σ, τ | σ τ σ⁻¹ = τ ^ q⟩`, in the normal form
`TauCeti.Deformation.IsUnipotentInertiaNormalForm`. Conjugation by the change of basis transports
the classification `TauCeti.Deformation.galoisUnipotentInertiaHomEquiv`. So if `Λ` is moreover
complete and Noetherian, the continuous lifts of `ρbar` with unipotent inertia and determinant `ψ`
are classified by `Λ⟦X₀, X₁, X₂⟧`, for any basis of the residual representation.

The Frobenius trace relation needs neither the normal form nor a fixed determinant, and it holds for
`p = 2`: it is the case of `TauCeti.IsArithFrobeniusLift.natCard_mul_trace_sq_eq` in which a unit
off-diagonal entry of `ρ(τ)` comes from a nonzero entry of `ρbar(τ)`.

## Main definitions

* `MonoidHom.IsProtectedAt.unipotentInertiaProblem h ψ hψ`: the deformation problem of lifts of a
  protected representation, of any rank `n`, with determinant `ψ` such that every inertia element
  has characteristic polynomial `(X - 1) ^ n`.
* `MonoidHom.IsProtectedAt.unipotentInertiaHomEquiv`: the classification of the continuous lifts by
  `Λ⟦X₀, X₁, X₂⟧` attached to a normal form of `ρbar`, and
  `MonoidHom.IsProtectedAt.unipotentInertiaCorepresentableBy`: the corresponding corepresentation of
  the functor of these lifts.

## Main results

* `MonoidHom.IsProtectedAt.forall_charpoly_eq_iff_sub_one_sq_eq_zero` and its `_of_continuousLift`
  variant: every inertia element has characteristic polynomial `(X - 1) ^ 2` exactly when
  `(ρ(τ) - 1) ^ 2 = 0`, and
  `MonoidHom.IsProtectedAt.unipotentInertiaProblem_eq_unipotentAt_inf_fixedDet`: the corresponding
  equality of deformation problems.
* `MonoidHom.IsProtectedAt.charpolyOn_inertiaSubgroup_eq_minimallyRamifiedAt` and
  `MonoidHom.IsProtectedAt.unipotentInertiaProblem_eq_minimallyRamifiedAt_inf_fixedDet`: the
  lifts with unipotent inertia are those minimally ramified, in the sense of Clozel–Harris–Taylor,
  at a generator of tame inertia.
* `MonoidHom.IsProtectedAt.exists_isUnipotentInertiaNormalForm`: the normal form of a protected
  representation.
* `MonoidHom.IsProtectedAt.unipotentInertiaHomEquiv_symm_apply`: the morphism classifying a lift
  `ρ` is the one classifying its conjugate by the change of basis `P` to the normal form, and its
  `_mvPowerSeriesX_zero`, `_one` and `_two` variants: the images of the variables are the
  coordinates of `P * ρ * P⁻¹`.
* `MonoidHom.IsProtectedAt.exists_unipotentInertiaHomEquiv` and
  `MonoidHom.IsProtectedAt.nonempty_unipotentInertiaCorepresentableBy`: the framed deformation ring
  with unipotent inertia and determinant `ψ` is `Λ⟦X₀, X₁, X₂⟧`.
* `MonoidHom.IsProtectedAt.natCard_mul_trace_sq_eq`: a continuous lift with unipotent inertia
  satisfies `q * (tr ρ(φ))² = (1 + q)² * det ρ(φ)`.

## References

* CaptainSude, *Every elliptic curve over a CM number field is modular* (v1.0.0, 2026), Lemma 3.1
  and its proof, for coefficients of residue characteristic five, `q ≡ 1 mod 5` and `ρbar(σ) = 1`.
* L. Clozel, M. Harris and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. IHÉS 108 (2008), Definition 2.4.14, for minimally
  ramified lifts.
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
@[simp high]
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
/-- **Unipotent inertia is a condition at a tame generator.** Let `τ` generate tame inertia. Away
from the residue characteristic, a rank-two lift `ρ` of a protected representation gives every
inertia element the characteristic polynomial `(X - 1) ^ 2` exactly when `(ρ(τ) - 1) ^ 2 = 0`. -/
theorem forall_charpoly_eq_iff_sub_one_sq_eq_zero {A : ArtinLocalAlg Λ k} (ρ : Lift ρbar A) :
    (∀ g ∈ inertiaSubgroup K,
        (ρ g : Matrix (Fin 2) (Fin 2) A.obj.left).charpoly = (X - 1) ^ 2) ↔
      ((ρ τ : Matrix (Fin 2) (Fin 2) A.obj.left) - 1) ^ 2 = 0 := by
  refine ⟨fun hρ ↦ by simpa [hρ τ τ.property] using
    (ρ τ : Matrix (Fin 2) (Fin 2) A.obj.left).aeval_self_charpoly, fun hρ g hg ↦ ?_⟩
  have : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero k (ne_zero_of_coprime_ringChar hp)⟩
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
    (h.apply_ne_one_of_topologicalClosure_zpowers_eq_top hc hp
      (topologicalClosure_zpowers_inertiaPadicTameCharacter_eq_top hp hτ))
  have hu : IsUnit ((ρ τ : Matrix (Fin 2) (Fin 2) A.obj.left) i j) := by
    rwa [ArtinLocalAlg.isUnit_iff_augmentation_ne_zero, Lift.augmentation_apply_apply]
  rw [← hm, Units.val_pow_eq_pow_val]
  exact charpoly_pow_of_sub_one_sq_eq_zero_fin_two _ hij hu.isRegular.right hρ m

include hp hτ in
/-- Away from the residue characteristic, for a protected representation of rank two, the condition
on the characteristic polynomials of inertia and the condition `(ρ(τ) - 1) ^ 2 = 0` at a generator
`τ` of tame inertia are the same deformation problem. -/
theorem charpolyOn_inertiaSubgroup_eq_unipotentAt :
    DeformationProblem.charpolyOn (Λ := Λ) (ρbar := ρbar) (inertiaSubgroup K)
        (fun _ ↦ (X - 1) ^ Fintype.card (Fin 2))
        (fun g hg ↦ by simpa using (isProtectedAt_iff_charpoly.mp h).2 g hg) =
      .unipotentAt Λ (τ : Field.absoluteGaloisGroup K) 2
        (by simpa using h.sub_one_pow_card_eq_zero τ.property) :=
  DeformationProblem.ext fun A ρ ↦ by
    simpa [-mem_inertiaSubgroup_iff] using h.forall_charpoly_eq_iff_sub_one_sq_eq_zero hp hτ ρ

include hp hτ in
/-- Away from the residue characteristic, the unipotent-inertia problem of a protected
representation of rank two consists of the lifts `ρ` with `(ρ(τ) - 1) ^ 2 = 0` and determinant `ψ`,
for any generator `τ` of tame inertia. -/
theorem unipotentInertiaProblem_eq_unipotentAt_inf_fixedDet
    (ψ : Field.absoluteGaloisGroup K →* Λˣ)
    (hψ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (ψ g)) :
    h.unipotentInertiaProblem ψ hψ =
      .unipotentAt Λ (τ : Field.absoluteGaloisGroup K) 2
        (by simpa using h.sub_one_pow_card_eq_zero τ.property) ⊓ .fixedDet ψ hψ := by
  rw [unipotentInertiaProblem, h.charpolyOn_inertiaSubgroup_eq_unipotentAt hp hτ]

include hp hτ in
/-- **Unipotent inertia is minimal ramification.** Away from the residue characteristic, for a
protected representation of rank two, the condition on the characteristic polynomials of inertia is
the condition that a lift be minimally ramified, in the sense of Clozel–Harris–Taylor, at a
generator `τ` of tame inertia. -/
theorem charpolyOn_inertiaSubgroup_eq_minimallyRamifiedAt :
    DeformationProblem.charpolyOn (Λ := Λ) (ρbar := ρbar) (inertiaSubgroup K)
        (fun _ ↦ (X - 1) ^ Fintype.card (Fin 2))
        (fun g hg ↦ by simpa using (isProtectedAt_iff_charpoly.mp h).2 g hg) =
      .minimallyRamifiedAt Λ (τ : Field.absoluteGaloisGroup K) :=
  DeformationProblem.ext fun A ρ ↦ by
    have : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero k (ne_zero_of_coprime_ringChar hp)⟩
    have hne := h.apply_ne_one_of_topologicalClosure_zpowers_eq_top ρ.isLocallyConstant_residual hp
      (topologicalClosure_zpowers_inertiaPadicTameCharacter_eq_top hp hτ)
    rw [h.charpolyOn_inertiaSubgroup_eq_unipotentAt hp hτ,
      DeformationProblem.minimallyRamifiedAt_eq_unipotentAt_fin_two _ hne]

include hp hτ in
/-- Away from the residue characteristic, the unipotent-inertia problem of a protected
representation of rank two consists of the lifts with determinant `ψ` that are minimally ramified
at a generator `τ` of tame inertia. -/
theorem unipotentInertiaProblem_eq_minimallyRamifiedAt_inf_fixedDet
    (ψ : Field.absoluteGaloisGroup K →* Λˣ)
    (hψ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (ψ g)) :
    h.unipotentInertiaProblem ψ hψ =
      .minimallyRamifiedAt Λ (τ : Field.absoluteGaloisGroup K) ⊓ .fixedDet ψ hψ := by
  rw [unipotentInertiaProblem, h.charpolyOn_inertiaSubgroup_eq_minimallyRamifiedAt hp hτ]

include h hp hτ in
/-- Over a complete coefficient ring, away from the residue characteristic of `K`, a continuous
rank-two lift `ρ` of a protected representation gives every inertia element the characteristic
polynomial `(X - 1) ^ 2` exactly when `(ρ(τ) - 1) ^ 2 = 0`, for `τ` a generator of tame inertia. -/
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

include h hp in
/-- **The trace relation at a protected place.** Away from the residue characteristic, if a
continuous rank-two lift `ρ` of a protected representation has unipotent inertia, then every
arithmetic Frobenius lift `φ` satisfies `q * (tr ρ(φ))² = (1 + q)² * det ρ(φ)`. -/
theorem natCard_mul_trace_sq_eq {A : CompleteLocalAlg Λ k} {ρ : ContinuousLift ρbar A}
    (hρ : ∀ g ∈ inertiaSubgroup K,
      (ρ g : Matrix (Fin 2) (Fin 2) A.obj.left).charpoly = (X - 1) ^ 2)
    {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ) :
    (Nat.card 𝓀[K] : A.obj.left) * (ρ φ : Matrix (Fin 2) (Fin 2) A.obj.left).trace ^ 2 =
      (1 + Nat.card 𝓀[K]) ^ 2 * (ρ φ : Matrix (Fin 2) (Fin 2) A.obj.left).det := by
  have : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero k (ne_zero_of_coprime_ringChar hp)⟩
  obtain ⟨τ, hτ, hne⟩ := not_le_iff_exists_mem_notMem.mp h.not_le_ker
  obtain ⟨i, j, hij, h0⟩ := h.exists_ne_apply_ne_zero hτ hne
  refine hφ.natCard_mul_trace_sq_eq (r := ρ.toMonoidHom)
    (ρ.wildInertiaSubgroup_le_ker (h.wildInertiaSubgroup_le_ker ρ.isLocallyConstant_residual hp)
      (FiniteField.natCast_natCard_ne_zero hp k)) hτ ?_ hij ?_
  · simpa [hρ τ hτ] using (ρ τ : Matrix (Fin 2) (Fin 2) A.obj.left).aeval_self_charpoly
  · rw [CompleteLocalAlg.isUnit_iff_augmentation_ne_zero, ContinuousLift.coe_toMonoidHom]
    rwa [← ρ.map_augmentation_apply, GeneralLinearGroup.map_apply] at h0

include h hp in
/-- **The trace relation for the unipotent-inertia problem.** Away from the residue characteristic,
if a continuous rank-two lift `ρ` of a protected representation has unipotent inertia and
determinant `ψ`, then every arithmetic Frobenius lift `φ` satisfies
`q * (tr ρ(φ))² = (1 + q)² * ψ(φ)`. -/
theorem natCard_mul_trace_sq_eq_of_mem_unipotentInertiaProblem_continuousLiftSubfunctor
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

include hp in
/-- Away from the residue characteristic, when the inflation of `ρ'` to `G_K` is protected, its
problem `TauCeti.Deformation.galoisUnipotentInertiaProblem`, stated at the tame generator `τ`, is
the unipotent-inertia problem. -/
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
residue field `k` of characteristic `p ≠ 2` prime to `q`, let `ρbar` be a locally constant protected
representation of `G_K` over `k`, and let `ψ` be a continuous lift of `det ρbar` to `Λ` trivial on
inertia. After conjugation by the reduction of a matrix `P` over `Λ`, the representation `ρbar` is
inflated from a representation `ρ'` of the Iwasawa group in the normal form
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
  have : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero k (ne_zero_of_coprime_ringChar hp)⟩
  have : IsLocalHom (algebraMap Λ k) := .of_surjective _ hk
  -- Normalise `ρbar(τ)` to the standard transvection, by a matrix lifted to `Λ`.
  obtain ⟨Pbar, hPbar⟩ := isConj_iff.mp (h.map_inertiaSubgroup_eq_zpowers_and_isConj hc hp
    (topologicalClosure_zpowers_inertiaPadicTameCharacter_eq_top hp hτ)).2
  obtain ⟨P, rfl⟩ := GeneralLinearGroup.map_surjective (algebraMap Λ k) hk Pbar
  have hw := h.wildInertiaSubgroup_le_ker hc hp
  obtain ⟨ρ', hρ', -⟩ := (existsUnique_comp_toIwasawaGroup_eq_iff hσ hτ
    ((MulAut.conj (GeneralLinearGroup.map (algebraMap Λ k) P)).toMonoidHom.comp ρbar)).mpr
    (hw.trans (ker_comp_of_injective _ _ (MulAut.conj _).injective).ge)
  replace hρ' (g) : ρ' (toIwasawaGroup hσ τ hτ g) = GeneralLinearGroup.map (algebraMap Λ k) P *
      ρbar g * (GeneralLinearGroup.map (algebraMap Λ k) P)⁻¹ := by
    simpa using DFunLike.congr_fun hρ' g
  obtain ⟨χ, hχ, -⟩ := (existsUnique_comp_toIwasawaGroup_eq_iff hσ hτ ψ).mpr
    ((wildInertiaSubgroup_le_inertiaSubgroup K).trans hψI)
  replace hχ (g) : χ (toIwasawaGroup hσ τ hτ g) = ψ g := by simpa using DFunLike.congr_fun hχ g
  have hq := isQuotientMap_toIwasawaGroup hσ hτ
  obtain ⟨δ, z, hn⟩ := Deformation.exists_isUnipotentInertiaNormalForm (ρbar := ρ') (χ := χ) hk h2
    (hq.isLocallyConstant_comp_iff.mp (by
      convert hc.comp (MulAut.conj (GeneralLinearGroup.map (algebraMap Λ k) P)) using 1
      exact funext hρ'))
    (by
      rw [← toIwasawaGroup_tameGenerator hσ hτ, hρ', hPbar]
      simp)
    (fun A ↦ hq.isLocallyConstant_comp_iff.mp (by
      convert hψc A using 1
      exact funext fun g ↦
        congrArg (Units.map (algebraMap Λ A.obj.left : Λ →* A.obj.left)) (hχ g)))
    (by rw [← toIwasawaGroup_tameGenerator hσ hτ, hχ]; exact hψI τ.property)
    (by
      rw [← toIwasawaGroup_frobenius hσ hτ, hρ', hχ]
      simp only [← GeneralLinearGroup.val_det_apply, map_mul, map_inv, mul_inv_cancel_comm, hψ,
        Units.coe_map, MonoidHom.coe_ofClass])
  exact ⟨P, ρ', χ, δ, z, hn, hρ', hχ⟩

section Conj

variable {P : GL (Fin 2) Λ} {ρ' : IwasawaGroup K →* GL (Fin 2) k}
  (hP : ∀ g, ρ' (toIwasawaGroup hσ τ hτ g) = GeneralLinearGroup.map (algebraMap Λ k) P * ρbar g *
    (GeneralLinearGroup.map (algebraMap Λ k) P)⁻¹)

omit [CharP k p] in
include h hP in
/-- The inflation to `G_K` of a representation `ρ'` conjugate to `ρbar` is protected. -/
private theorem isProtectedAt_comp_toIwasawaGroup :
    (ρ'.comp (toIwasawaGroup hσ τ hτ :
      Field.absoluteGaloisGroup K →* IwasawaGroup K)).IsProtectedAt (inertiaSubgroup K) := by
  rw [← isProtectedAt_conj_iff (GeneralLinearGroup.map (algebraMap Λ k) P)] at h
  convert h
  exact MonoidHom.ext hP

omit [CharP k p] in
include hP in
/-- Let `P` be a matrix over `Λ` whose reduction conjugates `ρbar` to the inflation of `ρ'`. Then
the reduction of the image of `P` in `GL₂(A)` does so too. -/
theorem _root_.TauCeti.Deformation.comp_toIwasawaGroup_apply_eq_conj (A : CompleteLocalAlg Λ k)
    (g : Field.absoluteGaloisGroup K) :
    (ρ'.comp (toIwasawaGroup hσ τ hτ : Field.absoluteGaloisGroup K →* IwasawaGroup K)) g =
      GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k)
          (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P) * ρbar g *
        (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k)
          (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P))⁻¹ := by
  rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, AlgHom.comp_algebraMap,
    MonoidHom.comp_apply, MonoidHom.coe_ofClass, hP]

include hp in
/-- Let the characteristic of `k` be prime to the residue characteristic of `K`, and let `P` be a
matrix over `Λ` whose reduction conjugates `ρbar` to the inflation of `ρ'`. A continuous lift of
`ρbar` to `A` satisfies the unipotent-inertia problem exactly when its conjugate by the image of `P`
in `GL₂(A)`, a lift of the inflation of `ρ'`, satisfies the problem
`TauCeti.Deformation.galoisUnipotentInertiaProblem`. -/
theorem conj_mem_galoisUnipotentInertiaProblem_continuousLiftSubfunctor_obj_iff
    {χ : IwasawaGroup K →* Λˣ} (hχ : ∀ g, χ (toIwasawaGroup hσ τ hτ g) = ψ g)
    (hτ' : ((ρ' (iwasawaTau K) : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0)
    (hχ' : ∀ g, GeneralLinearGroup.det (ρ' g) = Units.map (algebraMap Λ k) (χ g))
    (hψ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (ψ g))
    {A : CompleteLocalAlg Λ k} {ρ : ContinuousLift ρbar A} :
    ρ.conj (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P)
        (comp_toIwasawaGroup_apply_eq_conj hσ hτ hP A) ∈
          (galoisUnipotentInertiaProblem hσ hτ χ hτ' hχ').continuousLiftSubfunctor.obj A ↔
      ρ ∈ (h.unipotentInertiaProblem ψ hψ).continuousLiftSubfunctor.obj A := by
  obtain rfl : χ.comp (toIwasawaGroup hσ τ hτ :
    Field.absoluteGaloisGroup K →* IwasawaGroup K) = ψ := MonoidHom.ext hχ
  rw [galoisUnipotentInertiaProblem_eq_unipotentInertiaProblem hp hσ hτ
    (h.isProtectedAt_comp_toIwasawaGroup hσ hτ hP),
    conj_mem_unipotentInertiaProblem_continuousLiftSubfunctor_obj_iff]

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
/-- **The framed deformation ring with unipotent inertia, for a chosen normal form.** Let the
characteristic of `k` be prime to the residue characteristic of `K`, and let `P` conjugate `ρbar` to
the inflation of a representation `ρ'` in normal form, as provided by
`MonoidHom.IsProtectedAt.exists_isUnipotentInertiaNormalForm`. The continuous lifts of `ρbar` to `A`
with unipotent inertia and determinant `ψ` correspond to the morphisms `Λ⟦X₀, X₁, X₂⟧ ⟶ A`: the lift
attached to a morphism is the conjugate by `P⁻¹` of the one attached to it by
`TauCeti.Deformation.galoisUnipotentInertiaHomEquiv`
(`MonoidHom.IsProtectedAt.coe_unipotentInertiaHomEquiv_apply`). -/
noncomputable def unipotentInertiaHomEquiv (A : CompleteLocalAlg Λ k) :
    (mvPowerSeries Λ (Fin 3) hk ⟶ A) ≃
      {ρ : ContinuousLift ρbar A //
        ρ ∈ (h.unipotentInertiaProblem ψ hψ).continuousLiftSubfunctor.obj A} :=
  (galoisUnipotentInertiaHomEquiv hσ hτ hn hk A).trans <| Equiv.symm <|
    (ContinuousLift.conjEquiv _ (comp_toIwasawaGroup_apply_eq_conj hσ hτ hP A)).subtypeEquiv
      fun ρ ↦ by
        rw [ContinuousLift.conjEquiv_apply,
          h.conj_mem_galoisUnipotentInertiaProblem_continuousLiftSubfunctor_obj_iff hp hσ hτ hP hχ]

variable {A B : CompleteLocalAlg Λ k} (φ : mvPowerSeries Λ (Fin 3) hk ⟶ A)

/-- The value at `g` of the lift attached to `φ : Λ⟦X₀, X₁, X₂⟧ ⟶ A` is the conjugate by `P⁻¹` of
the value of the lift attached to `φ` by
`TauCeti.Deformation.galoisUnipotentInertiaHomEquiv`. -/
@[simp]
theorem coe_unipotentInertiaHomEquiv_apply (g : Field.absoluteGaloisGroup K) :
    (h.unipotentInertiaHomEquiv hp hψ hk hσ hτ hn hP hχ A φ).val g =
      (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P)⁻¹ *
        (galoisUnipotentInertiaHomEquiv hσ hτ hn hk A φ).val g *
          GeneralLinearGroup.map (algebraMap Λ A.obj.left) P := by
  rw [unipotentInertiaHomEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_symm,
    Equiv.subtypeEquiv_apply]
  refine (DFunLike.congr_fun (ContinuousLift.conjEquiv_symm_apply _ _ _) g).trans ?_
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
    coe_unipotentInertiaHomEquiv_apply, galoisUnipotentInertiaHomEquiv_comp]
  simp only [ContinuousLift.map_apply, map_mul, map_inv, hPf]

section Symm

variable (ρ : {ρ : ContinuousLift ρbar A //
  ρ ∈ (h.unipotentInertiaProblem ψ hψ).continuousLiftSubfunctor.obj A})

/-- The morphism `Λ⟦X₀, X₁, X₂⟧ ⟶ A` classifying a lift `ρ` of `ρbar` is the one attached by
`TauCeti.Deformation.galoisUnipotentInertiaHomEquiv` to the conjugate of `ρ` by `P`. -/
theorem unipotentInertiaHomEquiv_symm_apply :
    (h.unipotentInertiaHomEquiv hp hψ hk hσ hτ hn hP hχ A).symm ρ =
      (galoisUnipotentInertiaHomEquiv hσ hτ hn hk A).symm
        ⟨ρ.val.conj (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P)
            (comp_toIwasawaGroup_apply_eq_conj hσ hτ hP A),
          (h.conj_mem_galoisUnipotentInertiaProblem_continuousLiftSubfunctor_obj_iff hp hσ hτ hP hχ
            hn.coe_apply_iwasawaTau_sub_one_sq_eq_zero hn.det_residual_eq hψ).mpr ρ.property⟩ := by
  rw [unipotentInertiaHomEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.subtypeEquiv_apply]
  simp only [ContinuousLift.conjEquiv_apply]

/-- The morphism `Λ⟦X₀, X₁, X₂⟧ ⟶ A` classifying a lift `ρ` sends `X₀` to the upper left entry of
`P * ρ(τ) * P⁻¹ - 1`. -/
@[simp]
theorem unipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_zero :
    ((h.unipotentInertiaHomEquiv hp hψ hk hσ hτ hn hP hχ A).symm ρ).hom.left.hom
        (mvPowerSeriesX hk 0) =
      (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P * ρ.val τ *
          (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P)⁻¹ : GL (Fin 2) A.obj.left) 0 0 -
        1 := by
  rw [unipotentInertiaHomEquiv_symm_apply,
    galoisUnipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_zero, ContinuousLift.conj_apply]

/-- The morphism `Λ⟦X₀, X₁, X₂⟧ ⟶ A` classifying a lift `ρ` sends `X₁` to the upper right entry of
`P * ρ(τ) * P⁻¹`, minus one. -/
@[simp]
theorem unipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_one :
    ((h.unipotentInertiaHomEquiv hp hψ hk hσ hτ hn hP hχ A).symm ρ).hom.left.hom
        (mvPowerSeriesX hk 1) =
      (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P * ρ.val τ *
          (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P)⁻¹ : GL (Fin 2) A.obj.left) 0 1 -
        1 := by
  rw [unipotentInertiaHomEquiv_symm_apply,
    galoisUnipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_one, ContinuousLift.conj_apply]

/-- The morphism `Λ⟦X₀, X₁, X₂⟧ ⟶ A` classifying a lift `ρ` sends `X₂` to the quotient of the upper
right entries of `P * ρ(σ) * P⁻¹` and `P * ρ(τ) * P⁻¹`, minus `z`. -/
@[simp]
theorem unipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_two :
    ((h.unipotentInertiaHomEquiv hp hψ hk hσ hτ hn hP hχ A).symm ρ).hom.left.hom
        (mvPowerSeriesX hk 2) =
      Ring.inverse ((GeneralLinearGroup.map (algebraMap Λ A.obj.left) P * ρ.val τ *
          (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P)⁻¹ : GL (Fin 2) A.obj.left) 0 1) *
        (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P * ρ.val σ *
          (GeneralLinearGroup.map (algebraMap Λ A.obj.left) P)⁻¹ : GL (Fin 2) A.obj.left) 0 1 -
        algebraMap Λ A.obj.left z := by
  rw [unipotentInertiaHomEquiv_symm_apply,
    galoisUnipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_two, ContinuousLift.conj_apply,
    ContinuousLift.conj_apply]

end Symm

include hp hk in
/-- **The framed deformation ring with unipotent inertia of a protected representation is
`Λ⟦X₀, X₁, X₂⟧`.** Let `Λ` be a complete Noetherian local ring with residue field `k` of
characteristic `p ≠ 2` prime to `q`, let `ρbar` be a locally constant protected representation of
`G_K` over `k`, and let `ψ` be a continuous lift of `det ρbar` to `Λ` trivial on inertia. The
continuous lifts of `ρbar` to `A` with unipotent inertia and determinant `ψ` correspond, naturally
in `A`, to the morphisms `Λ⟦X₀, X₁, X₂⟧ ⟶ A`. The field `K` may live in another universe than the
coefficients, which the corepresentation
`MonoidHom.IsProtectedAt.nonempty_unipotentInertiaCorepresentableBy` does not allow. -/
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

section NormalForm

variable {σ : Field.absoluteGaloisGroup K} {τ : inertiaSubgroup K} (hσ : IsArithFrobeniusLift K σ)
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  {P : GL (Fin 2) Λ} {ρ' : IwasawaGroup K →* GL (Fin 2) k} {χ : IwasawaGroup K →* Λˣ} {δ z : Λ}
  (hn : IsUnipotentInertiaNormalForm ρ' χ δ z)
  (hP : ∀ g, ρ' (toIwasawaGroup hσ τ hτ g) = GeneralLinearGroup.map (algebraMap Λ k) P * ρbar g *
    (GeneralLinearGroup.map (algebraMap Λ k) P)⁻¹)
  (hχ : ∀ g, χ (toIwasawaGroup hσ τ hτ g) = ψ g) {A : CompleteLocalAlg Λ k}

/-- **The framed deformation ring with unipotent inertia, for a chosen normal form**, as a
corepresentation by `Λ⟦X₀, X₁, X₂⟧` of the functor of continuous lifts of `ρbar` with unipotent
inertia and determinant `ψ` on `\hat{C}_Λ`. Its bijections are
`MonoidHom.IsProtectedAt.unipotentInertiaHomEquiv`. -/
noncomputable def unipotentInertiaCorepresentableBy :
    (h.unipotentInertiaProblem ψ hψ).continuousLiftSubfunctor.toFunctor.CorepresentableBy
      (mvPowerSeries Λ (Fin 3) hk) where
  homEquiv {A} := h.unipotentInertiaHomEquiv hp hψ hk hσ hτ hn hP hχ A
  homEquiv_comp f φ :=
    Subtype.ext (h.unipotentInertiaHomEquiv_comp hp hψ hk hσ hτ hn hP hχ φ f)

/-- The bijections of `unipotentInertiaCorepresentableBy` are `unipotentInertiaHomEquiv`. -/
-- Use this lemma and the next one as named rewrites: `Subfunctor.toFunctor_obj` rewrites the
-- dependent type of `homEquiv` during simplification, so the left-hand sides fail simpNF.
theorem unipotentInertiaCorepresentableBy_homEquiv_apply (φ : mvPowerSeries Λ (Fin 3) hk ⟶ A) :
    (h.unipotentInertiaCorepresentableBy hp hψ hk hσ hτ hn hP hχ).homEquiv φ =
      h.unipotentInertiaHomEquiv hp hψ hk hσ hτ hn hP hχ A φ :=
  (rfl)

/-- The inverse bijections of `unipotentInertiaCorepresentableBy` are those of
`unipotentInertiaHomEquiv`. -/
theorem unipotentInertiaCorepresentableBy_homEquiv_symm_apply
    (ρ : {ρ : ContinuousLift ρbar A //
      ρ ∈ (h.unipotentInertiaProblem ψ hψ).continuousLiftSubfunctor.obj A}) :
    (h.unipotentInertiaCorepresentableBy hp hψ hk hσ hτ hn hP hχ).homEquiv.symm ρ =
      (h.unipotentInertiaHomEquiv hp hψ hk hσ hτ hn hP hχ A).symm ρ :=
  (rfl)

end NormalForm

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
  obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift K
  obtain ⟨τ, hτ⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K
  obtain ⟨P, ρ', χ, δ, z, hn, hP, hχ⟩ :=
    h.exists_isUnipotentInertiaNormalForm hp hσ hτ hk h2 hc hψI hψc hψ
  exact ⟨h.unipotentInertiaCorepresentableBy hp hψ hk hσ hτ hn hP hχ⟩

end Corepresentable

end MonoidHom.IsProtectedAt
