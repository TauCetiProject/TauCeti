/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DecentPoint.Basic
import TauCeti.Algebra.Algebra.Equiv

/-!
# Decent points under extension of coefficients

Let `G = Spec H` be an affine group over `E`, let `σ` be an automorphism of an `E`-algebra `L`, and
let `B` be an `L`-algebra with an automorphism `τ` that extends `σ`. The image in `G(B)` of a decent
point `b ∈ G(L)` is decent of the same period, for the base change of its cocharacter. If `L → B` is
injective, then the converse holds: a point `b ∈ G(L)` and a cocharacter of `G_L` satisfy the
conditions of decency if their images over `B` do. For `B = A ⊗[E] L` the points of `G(B)` are those
that occur in the twisted centralizer of `b`, as a functor in the `E`-algebra `A`.

The last result descends a point that is only given over `L`. Let `b ∈ G(L)` be decent of period `r`
for `σ` and a unit `π` with `σ π = π`, and suppose that for `n ≠ 0` the equation `σ ^ r c = π ^ n c`
has only the solution `c = 0` in `L`. Then `b` is the image of a point over the subring of `L` fixed
by `σ ^ r`, and this point is decent of period `r`, with a cocharacter over the subring.

## Main results

* `TauCeti.IsDecentPoint.baseChange`: the image of a decent point is decent.
* `TauCeti.isDecentPoint_baseChange_iff`: for an injective extension, a point and a cocharacter over
  `L` are decent if and only if their images over `B` are.
* `TauCeti.IsDecentPoint.exists_isDecentPoint_mapValue_eq`: under the two assumptions on `π` above, a
  decent point of period `r` comes from a decent point over the subring fixed by `σ ^ r`.
-/

public section

open TensorProduct WithConv TauCeti.Cocharacter

namespace TauCeti

variable {E L H B : Type*} [CommSemiring E] [CommSemiring L] [Algebra E L] [Semiring H]
  [Bialgebra E H] [CommSemiring B] [Algebra E B] [Algebra L B] [IsScalarTower E L B]
  {σ : L ≃ₐ[E] L} {τ : B ≃ₐ[E] B} {π : Lˣ} {b : WithConv (H →ₐ[E] L)} {r : ℕ}
  {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}

/-- The map `G(L) → G(B)` commutes with twisted norms. -/
private theorem twistedNorm_mapValue_toAlgHom
    (hτ : ∀ x, τ (algebraMap L B x) = algebraMap L B (σ x)) :
    (AlgHom.mapValue (τ : B →ₐ[E] B)).twistedNorm r
        (AlgHom.mapValue (IsScalarTower.toAlgHom E L B) b) =
      AlgHom.mapValue (IsScalarTower.toAlgHom E L B)
        ((AlgHom.mapValue (σ : L →ₐ[E] L)).twistedNorm r b) := by
  refine (MonoidHom.map_twistedNorm _ (fun x ↦ ?_) r b).symm
  rw [AlgHom.mapValue_mapValue, AlgHom.mapValue_mapValue]
  congr 2
  ext y
  simp [hτ]

/-- **Decent points under extension of coefficients.** Let the automorphism `τ` of the `L`-algebra
`B` extend `σ`. If `b ∈ G(L)` is decent for `σ` and `π`, then its image in `G(B)` is decent for `τ`
and the image of `π`, with the same period and the base change of the cocharacter. -/
theorem IsDecentPoint.baseChange (h : IsDecentPoint σ π b r l)
    (hτ : ∀ x, τ (algebraMap L B x) = algebraMap L B (σ x)) :
    IsDecentPoint τ (Units.map (algebraMap L B) π)
      (AlgHom.mapValue (IsScalarTower.toAlgHom E L B) b) r
      ((l.baseChangeCocharacter B).comp
        (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv E L H B).symm.toBialgHom) where
  pos := h.pos
  scalarConjCocharacter_pow_eq := by
    rw [BialgHom.scalarConjCocharacter_baseChangeCocharacter_tower L
        (AlgEquiv.pow_apply_algebraMap_of_apply_algebraMap hτ r),
      h.scalarConjCocharacter_pow_eq]
  twistedNorm_eq := by
    rw [twistedNorm_mapValue_toAlgHom hτ, ← MulEquiv.eq_symm_apply,
      ← BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom_tower, ← h.twistedNorm_eq,
      MulEquiv.symm_apply_apply]

/-- **Decency can be checked after an injective extension of coefficients.** Let `L → B` be
injective, and let the automorphism `τ` of `B` extend `σ`. Then `b ∈ G(L)` is decent for `σ` and
`π`, with cocharacter `l`, if and only if its image in `G(B)` is decent for `τ` and the image of
`π`, with the base change of `l`. -/
theorem isDecentPoint_baseChange_iff (hB : Function.Injective (algebraMap L B))
    (hτ : ∀ x, τ (algebraMap L B x) = algebraMap L B (σ x)) :
    IsDecentPoint τ (Units.map (algebraMap L B) π)
      (AlgHom.mapValue (IsScalarTower.toAlgHom E L B) b) r
      ((l.baseChangeCocharacter B).comp
        (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv E L H B).symm.toBialgHom) ↔
      IsDecentPoint σ π b r l := by
  refine ⟨fun h ↦ ⟨h.pos, ?_, ?_⟩, fun h ↦ h.baseChange hτ⟩
  · apply BialgHom.baseChangeCocharacter_tower_injective L hB
    simpa only [BialgHom.scalarConjCocharacter_baseChangeCocharacter_tower L
      (AlgEquiv.pow_apply_algebraMap_of_apply_algebraMap hτ r)]
      using h.scalarConjCocharacter_pow_eq
  · have h' := h.twistedNorm_eq
    rw [twistedNorm_mapValue_toAlgHom hτ, ← MulEquiv.eq_symm_apply,
      ← BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom_tower] at h'
    exact (MulEquiv.eq_symm_apply _).1 (AlgHom.mapValue_injective hB h')

/-- **Descent of a decent point together with its decency.** Let `b` be decent of period `r` for `σ`
and `π`. Suppose that `σ` fixes `π` and that `σ ^ r c = π ^ n c` implies `c = 0` for `n ≠ 0`. Let
`ι : K → L` be injective with image the subring fixed by `σ ^ r`, and let `σ₀` and `π₀` be the
restriction of `σ` and the preimage of `π`. Then `b` is the image of a point of `G(K)` that is
decent of period `r` for `σ₀` and `π₀`, with a cocharacter over `K`. -/
theorem IsDecentPoint.exists_isDecentPoint_mapValue_eq {K : Type*} [CommSemiring K] [Algebra E K]
    {ι : K →ₐ[E] L} {σ₀ : K ≃ₐ[E] K} {π₀ : Kˣ} (h : IsDecentPoint σ π b r l) (hσ : σ π = π)
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0)
    (hι : Function.Injective ι) (hr : {x | (σ ^ r) x = x} = Set.range ι)
    (hσ₀ : ∀ x, σ (ι x) = ι (σ₀ x)) (hπ₀ : Units.map (ι : K →* L) π₀ = π) :
    ∃ (b₀ : WithConv (H →ₐ[E] K)) (l₀ : K ⊗[E] H →ₐc[K] LaurentPolynomial K),
      AlgHom.mapValue ι b₀ = b ∧ IsDecentPoint σ₀ π₀ b₀ r l₀ := by
  let := ι.toRingHom.toAlgebra
  have : IsScalarTower E K L := .of_algHom ι
  -- `ι` is the structure map of the `K`-algebra `L`.
  have hι' : ι = IsScalarTower.toAlgHom E K L := by
    ext x
    rw [IsScalarTower.coe_toAlgHom', RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
  rw [hι', IsScalarTower.coe_toAlgHom'] at hι hr
  simp only [hι', IsScalarTower.coe_toAlgHom'] at hσ₀
  replace hπ₀ : Units.map (algebraMap K L : K →* L) π₀ = π := by
    ext
    simp [← hπ₀, hι']
  rw [hι']
  obtain ⟨b₀, rfl⟩ := h.exists_mapValue_eq (K := K) hσ hπ hι hr
  obtain ⟨l₀, rfl⟩ := h.exists_baseChangeCocharacter_eq (K := K) hι hr
  subst hπ₀
  exact ⟨b₀, l₀, rfl, (isDecentPoint_baseChange_iff hι hσ₀).1 h⟩

end TauCeti
