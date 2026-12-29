/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Pairing
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.RationalCocharacter
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.ScalarConjugation

/-!
# Descent of points and cocharacters to the fixed ring of an automorphism

Let `L` be a `k`-algebra which is a domain, and let `T = Spec H` be an affine group over `k` which
splits over `L`, such that `L ⊗[k] H` is torsion-free over `L`. The last condition is automatic if
`L` is a field. Let `X` be the group of characters of `T` over `L`. Then the points of `T` in `L`
are the homomorphisms `X → Lˣ`, and the cocharacters of `T` over `L` are the homomorphisms `X → ℤ`.
Suppose that `k` is the subring of `L` fixed by an automorphism `σ` of `L`, for instance `k = ℝ`,
`L = ℂ` and `σ` the complex conjugation. This file describes in the same terms what is defined over
`k`:

* the points of `T` in `k` are the homomorphisms `f : X → Lˣ` with `f (σ χ) = σ (f χ)`;
* the cocharacters of `T` over `k` are the homomorphisms `X → ℤ` which are invariant under `σ`.

## Main results

* `TauCeti.MultiplicativeType.exists_splitPointsMulEquiv_mapValue_ofId_eq_iff`: the points of `T`
  in `k`.
* `TauCeti.MultiplicativeType.cocharacterOfBialgHom_scalarConjCocharacter`: the action of `σ` on
  the coefficients of a cocharacter is the action of `σ` on `Hom(X, ℤ)`.
* `TauCeti.MultiplicativeType.cocharacterAut_eq_self_iff_exists_baseChangeCocharacter`: the
  cocharacters of `T` over `k`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12, Section e.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.MultiplicativeType

variable {k L H : Type*} [CommSemiring k] [CommRing L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H]

/-- **Descent of points.** Let `k` be the subring of `L` fixed by an automorphism `σ`. Suppose that
`L` has no zero divisors, that `L ⊗[k] H` is torsion-free over `L` and that `Spec H` splits over
`L`. A homomorphism `f` from the characters over `L` to `Lˣ` comes from a point of `Spec H` with
values in `k` if and only if `f (σ χ) = σ (f χ)` for all characters `χ`. -/
theorem exists_splitPointsMulEquiv_mapValue_ofId_eq_iff [NoZeroDivisors L]
    [Module.IsTorsionFree L (L ⊗[k] H)] (hsplit : SplitsOver k L H) {σ : L ≃ₐ[k] L}
    (hk : Function.Injective (algebraMap k L)) (hσ : {s | σ s = s} = Set.range (algebraMap k L))
    {f : CharacterGroup k L H →* Lˣ} :
    (∃ g : WithConv (H →ₐ[k] k),
        splitPointsMulEquiv L hsplit (AlgHom.mapValue (Algebra.ofId k L) g) = f) ↔
      ∀ χ, f (σ • χ) = Units.map (σ : L →* L) (f χ) := by
  have h := AlgHom.mem_mrange_mapValue_iff_mapValue_eq (H := H) (φ := Algebra.ofId k L) hk
    (τ := σ) hσ (f := (splitPointsMulEquiv L hsplit).symm f)
  simp only [MonoidHom.mem_mrange, MulEquiv.eq_symm_apply] at h
  rw [h, splitPointsMulEquiv_mapValue_algEquiv, MulEquiv.apply_symm_apply, MonoidHom.ext_iff]
  refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · rw [← h (σ • χ), MonoidHom.conjComp_apply_apply, MulDistribMulAction.toMulEquiv_symm_apply,
      inv_smul_smul]
  · rw [MonoidHom.conjComp_apply_apply, MulDistribMulAction.toMulEquiv_symm_apply, ← h,
      smul_inv_smul]

/-- **The action of `σ` on cocharacters.** Applying an automorphism `σ` of `L` to the coefficients
of a cocharacter `l` over `L` corresponds to the action of `σ` on `Hom(X, ℤ)`, where `X` is the
group of characters over `L`. -/
@[simp]
theorem cocharacterOfBialgHom_scalarConjCocharacter [ConnectedSpace (PrimeSpectrum L)]
    (σ : L ≃ₐ[k] L) (l : L ⊗[k] H →ₐc[L] L[T;T⁻¹]) :
    cocharacterOfBialgHom L (l.scalarConjCocharacter σ) =
      cocharacterAut H σ (cocharacterOfBialgHom L l) := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
  -- `σ` sends the value `Tⁿ` of `l` at `σ⁻¹ χ` to the value of the transported cocharacter at `χ`.
  have h := l.scalarConjCocharacter_smul σ (σ⁻¹ • χ).val
  rw [← ScalarAut.val_smul, smul_inv_smul, apply_characterGroup_val _ (σ⁻¹ • χ)] at h
  rw [cocharacterAut_apply_ofMul, cocharacterOfBialgHom_apply_eq_iff, groupLikeScalarTowerHom_self,
    h]
  simp only [T, AddMonoidAlgebra.mapRingEquiv_single, map_one]

/-- **Descent of cocharacters.** Let `k` be the subring of a domain `L` fixed by an automorphism
`σ`. Suppose that `L ⊗[k] H` is torsion-free over `L`, which is automatic if `L` is a field, and
that `Spec H` splits over `L`. A cocharacter over `L`, viewed as a homomorphism from the characters
over `L` to `ℤ`, is fixed by `σ` if and only if it comes from a morphism `𝔾ₘ → Spec H` over `k`. -/
theorem cocharacterAut_eq_self_iff_exists_baseChangeCocharacter [IsDomain L]
    [Module.IsTorsionFree L (L ⊗[k] H)] (hsplit : SplitsOver k L H) {σ : L ≃ₐ[k] L}
    (hk : Function.Injective (algebraMap k L)) (hσ : {s | σ s = s} = Set.range (algebraMap k L))
    {c : CocharacterGroup k L H} :
    cocharacterAut H σ c = c ↔
      ∃ l : H →ₐc[k] k[T;T⁻¹], cocharacterOfBialgHom L (l.baseChangeCocharacter L) = c := by
  constructor
  · intro h
    obtain ⟨l, rfl⟩ := cocharacterOfBialgHom_surjective (K := L) hsplit c
    rw [← cocharacterOfBialgHom_scalarConjCocharacter] at h
    obtain ⟨l₀, hl₀⟩ := (l.scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter k hk
      hσ).1 (cocharacterOfBialgHom_injective hsplit h)
    refine ⟨l₀.comp (Bialgebra.TensorProduct.lid k H).symm.toBialgHom, ?_⟩
    rw [← hl₀]
    refine congrArg _ (BialgHom.coe_toAlgHom_injective
      (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_)))
    simp
  · rintro ⟨l, rfl⟩
    rw [← cocharacterOfBialgHom_scalarConjCocharacter,
      BialgHom.scalarConjCocharacter_baseChangeCocharacter]

end TauCeti.MultiplicativeType
