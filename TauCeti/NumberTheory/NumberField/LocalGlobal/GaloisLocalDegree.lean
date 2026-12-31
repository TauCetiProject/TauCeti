/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.NumberTheory.NumberField.FiniteGaloisIntermediateField
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree

/-!
# Large local degrees at finite Galois levels

`FiniteGaloisIntermediateField.exists_le_forall_dvd_finrank_adicCompletion` enlarges a finite
Galois level in an extension of a number field containing primitive roots of unity of every
positive order. A prescribed nonzero natural number divides every local degree of the new
level above a given finite set of finite places.
This permits control of local indices while retaining the original field.

## References

* S. Iakovenko, *Representations of the Kottwitz gerbes*, Lemma 10.2, p. 30,
  [arXiv:2205.06510](https://arxiv.org/abs/2205.06510), for the application.
* `IsCyclotomicExtension.exists_forall_dvd_ramificationIdx_mul_inertiaDeg` for the
  cyclotomic level and the divisibility argument in a tower.
* `HasEnoughRootsOfUnity.exists_intermediateField_isCyclotomicExtension` for the
  intermediate field at that level.
-/

public section

open IsDedekindDomain NumberField
open scoped AdicCompletionExtension

namespace FiniteGaloisIntermediateField

universe u

/-- Let `F` be a number field, `Ω` an extension with primitive roots of unity of every positive
order and `K/F` a finite Galois subextension. For any nonzero natural number `n` and finite set
`S` of finite places of `F`, there is a finite Galois subextension `E/F` containing `K` such
that `n` divides `[E_w : F_v]` at every place `w` above every `v ∈ S`. -/
theorem exists_le_forall_dvd_finrank_adicCompletion
    {F : Type*} [Field F] [NumberField F] {Ω : Type u} [Field Ω] [Algebra F Ω]
    (K : FiniteGaloisIntermediateField F Ω)
    (hΩ : ∀ (m : ℕ) [NeZero m], HasEnoughRootsOfUnity Ω m) {n : ℕ} (hn : n ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ E ≥ K, ∀ v ∈ S, ∀ (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal],
      n ∣ Module.finrank (v.adicCompletion F) (w.adicCompletion E) := by
  obtain ⟨m, hm, h⟩ :=
    IsCyclotomicExtension.exists_forall_dvd_ramificationIdx_mul_inertiaDeg.{u} hn S
  have : NeZero m := ⟨hm⟩
  obtain ⟨L, -, _, -⟩ :=
    HasEnoughRootsOfUnity.exists_intermediateField_isCyclotomicExtension F (M := Ω) m
  have : NumberField L := IsCyclotomicExtension.numberField {m} F L
  have : IsGalois F L := IsCyclotomicExtension.isGalois {m} F L
  let C : FiniteGaloisIntermediateField F Ω := ⟨L⟩
  let E := K ⊔ C
  refine ⟨E, le_sup_left, fun v hv w _ => ?_⟩
  let i : L →ₐ[F] E := IntermediateField.inclusion ((le_iff C E).mp le_sup_right)
  let := i.toRingHom.toAlgebra
  let q := w.asIdeal.under (𝓞 L)
  rw [HeightOneSpectrum.finrank_adicCompletion]
  exact (h m hm dvd_rfl L v hv q).trans (mul_dvd_mul
    (Ideal.ramificationIdx_below_dvd q w.asIdeal) (Ideal.inertiaDeg_below_dvd q w.asIdeal))

end FiniteGaloisIntermediateField
