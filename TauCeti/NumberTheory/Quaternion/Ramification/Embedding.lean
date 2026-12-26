/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.Algebra.CentralSimple.Subfield
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Splitting
import TauCeti.NumberTheory.Quaternion.Ramification.Invariant
import TauCeti.NumberTheory.Quaternion.Ramification.Subfield

/-!
# Quadratic fields that embed in a quaternion algebra over a number field

Let `K/F` be a quadratic extension of number fields and `a`, `b` units of `F`. The field `K` embeds
in the quaternion algebra `ℍ[F,a,b]` if and only if no ramified place of `ℍ[F,a,b]` splits in `K`,
that is, the completion `F_v ⊗[F] K` is a field for every ramified place `v`.

One direction is local: an embedded field stays a field in the division algebra at a ramified place
(`TauCeti.NumberTheory.Quaternion.Ramification.Subfield`). For the other direction, `K` embeds as
soon as it splits `ℍ[F,a,b]`, and by the local criterion for splitting it is enough that the local
degrees of `K/F` kill the local invariants. At a ramified finite place the invariant is `1/2`, and
the local degrees above it are even because `F_v ⊗[F] K` is a field of degree `2` over `F_v`. A
ramified real place has no real place of `K` above it, because `ℝ ⊗[F] K` is a field of degree `2`
over `ℝ` and does not map to `ℝ`.

## Main results

* `TauCeti.QuaternionAlgebra.nonempty_algHom_iff_forall_isField_tensorProduct`: a quadratic
  extension `K/F` of number fields embeds in `ℍ[F,a,b]` if and only if `F_v ⊗[F] K` is a field for
  every place `v` of `F` at which `ℍ[F,a,b]` is ramified.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Proposition 14.6.7.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace TauCeti.ClassFieldTheory

open scoped Quaternion TensorProduct AdicCompletionExtension

namespace TauCeti.QuaternionAlgebra

/-- If `E ⊗[F] K` is a field, then `[K : F]` divides the degree over `E` of every common extension
`L` of `E` and `K`. -/
private theorem finrank_dvd_finrank_of_isField_tensorProduct {F E K L : Type*} [Field F] [Field E]
    [Field K] [Field L] [Algebra F E] [Algebra F K] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] (f : K →ₐ[F] L) (h : IsField (E ⊗[F] K)) :
    Module.finrank F K ∣ Module.finrank E L := by
  let : Field (E ⊗[F] K) := h.toField
  let g : E ⊗[F] K →ₐ[E] L :=
    Algebra.TensorProduct.lift (Algebra.ofId E L) f fun _ _ ↦ Commute.all _ _
  let : Algebra (E ⊗[F] K) L := g.toRingHom.toAlgebra
  have : IsScalarTower E (E ⊗[F] K) L := .of_algebraMap_eq fun x ↦ (g.commutes x).symm
  rw [← Module.finrank_baseChange (R := E) (S := F) (M' := K)]
  exact ⟨_, (Module.finrank_mul_finrank E (E ⊗[F] K) L).symm⟩

/-- **Quadratic subfields of a quaternion algebra over a number field.** A quadratic extension `K`
of a number field `F` embeds in `ℍ[F,a,b]` if and only if no ramified place of `ℍ[F,a,b]` splits in
`K`: the tensor product `F_v ⊗[F] K` is a field for every finite place `v` and `ℝ ⊗[F] K` is a field
for every real place at which `ℍ[F,a,b]` is ramified. -/
theorem nonempty_algHom_iff_forall_isField_tensorProduct {F K : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (hK : Module.finrank F K = 2) (a b : Fˣ) :
    Nonempty (K →ₐ[F] ℍ[F,(a : F),(b : F)]) ↔
      (∀ v : HeightOneSpectrum (𝓞 F), IsRamifiedAt a b v →
        IsField (v.adicCompletion F ⊗[F] K)) ∧
      (∀ w : {w : InfinitePlace F // w.IsReal}, IsRamifiedAtReal a b w →
        letI := (embedding_of_isReal w.property).toAlgebra
        IsField (ℝ ⊗[F] K)) := by
  classical
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  refine ⟨fun ⟨f⟩ ↦ ⟨fun v hv ↦ isField_tensorProduct_of_isRamifiedAt f hv,
    fun w hw ↦ isField_tensorProduct_of_isRamifiedAtReal f hw⟩, fun ⟨hfin, hreal⟩ ↦ ?_⟩
  refine (QuaternionAlgebra.isSplittingField_iff_nonempty_algHom hK).1 ?_
  refine (isSplittingField_iff_local F K (CSA.of F ℍ[F,(a : F),(b : F)])).2
    ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
  · rw [← BrauerGroup.quaternionClass_def, finiteInvAt_quaternionClass]
    split_ifs with h
    · -- The local degree is even, and twice the invariant `1/2` is zero.
      obtain ⟨m, hm⟩ := finrank_dvd_finrank_of_isField_tensorProduct
        (IsScalarTower.toAlgHom F K (w.adicCompletion K)) (hfin _ h)
      rw [hm, hK, mul_comm, mul_smul, two_nsmul, ← AddCircle.coe_add, add_halves,
        AddCircle.coe_period, smul_zero]
    · rw [smul_zero]
  · have hv : (w.comap (algebraMap F K)).IsReal := hw.comap _
    rw [← BrauerGroup.quaternionClass_def, infiniteInvAt_quaternionClass ⟨_, hv⟩, ite_eq_right]
    -- A real place of `K` above a ramified place would give a map `ℝ ⊗[F] K → ℝ`.
    intro h
    let : Algebra F ℝ := (embedding_of_isReal hv).toAlgebra
    let f : K →ₐ[F] ℝ :=
      { embedding_of_isReal hw with
        commutes' x := Complex.ofReal_injective <|
          (embedding_of_isReal_apply hw (algebraMap F K x)).trans <|
            (DFunLike.congr_fun (comap_embedding_of_isReal (algebraMap F K) hv) x).symm.trans
              (embedding_of_isReal_apply hv x).symm }
    have hdvd := finrank_dvd_finrank_of_isField_tensorProduct (E := ℝ) f (hreal ⟨_, hv⟩ h)
    rw [hK, Module.finrank_self] at hdvd
    exact absurd hdvd (by decide)

end TauCeti.QuaternionAlgebra
