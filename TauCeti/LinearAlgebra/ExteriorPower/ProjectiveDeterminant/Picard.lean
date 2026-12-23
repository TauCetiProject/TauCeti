/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.BaseChange
public import TauCeti.RingTheory.PicardGroup.TensorPower
import TauCeti.LinearAlgebra.Determinant.Projective.Operations
import TauCeti.LinearAlgebra.Determinant.Projective.TensorProduct
import TauCeti.LinearAlgebra.ExteriorPower.Determinant
import TauCeti.RingTheory.Ideal.LinearEquiv
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# The Picard class of the determinant line

The determinant line `TauCeti.projectiveDeterminant R P` of a finite projective module `P` defines a
class in the Picard group of `R`. This class depends only on the isomorphism class of `P`, turns
products into products, is trivial for free modules and is compatible with every scalar extension.

For modules of constant rank it is computed on tensor products and exterior powers by the formulas
known for free modules:

```text
[det (P ⊗ Q)] = [det P] ^ q * [det Q] ^ p            (P, Q of ranks p, q),
[det (⋀ᵏ P)] = [det P] ^ (p - 1).choose (k - 1)      (P of rank p, k ≥ 1).
```

For a free module these are the determinants of the induced endomorphisms. To pass to projective
modules, compare both lines with the corresponding line for `Rᵖ`: every pair of maps `Rᵖ → P → Rᵖ`
relates them by maps whose composites are powers of the determinant of `Rᵖ → Rᵖ`, and these
determinants generate the unit ideal (`LinearMap.span_projectiveDet_comp_eq_top`).

## Main results

* `TauCeti.mk_projectiveDeterminant_prod`: `[det (P × Q)] = [det P] * [det Q]`.
* `TauCeti.mk_projectiveDeterminant_tensorProduct`: the determinant of a tensor product.
* `TauCeti.mk_projectiveDeterminant_exteriorPower`: the determinant of an exterior power.
* `TauCeti.mk_projectiveDeterminant_baseChange`: compatibility with scalar extension.

## References

* C. A. Weibel, *The K-book*, §I.3, the determinant line bundle of a projective module.
-/

public section

open Module TensorProduct CommRing

namespace TauCeti

universe u

variable {R : Type u} [CommRing R] {P Q : Type*} [AddCommGroup P] [Module R P]
  [Module.Finite R P] [Module.Projective R P] [AddCommGroup Q] [Module R Q]
  [Module.Finite R Q] [Module.Projective R Q]

/-- Isomorphic modules have the same determinant class. -/
theorem mk_projectiveDeterminant_congr (e : P ≃ₗ[R] Q) :
    Pic.mk R (projectiveDeterminant R P) = Pic.mk R (projectiveDeterminant R Q) :=
  Pic.mk_eq_mk_iff.2 ⟨e.projectiveDeterminantCongr⟩

/-- The determinant class of a free module is trivial. -/
@[simp]
theorem mk_projectiveDeterminant_of_free {F : Type*} [AddCommGroup F] [Module R F]
    [Module.Finite R F] [Module.Free R F] : Pic.mk R (projectiveDeterminant R F) = 1 := by
  nontriviality R
  exact Pic.mk_eq_one_iff.2 ⟨(Module.finBasis R F).projectiveDeterminantEquiv⟩

/-- The determinant class of an invertible module is its own class. -/
@[simp]
theorem mk_projectiveDeterminant_of_invertible (L : Type*) [AddCommGroup L] [Module R L]
    [Module.Invertible R L] :
    Pic.mk R (projectiveDeterminant R L) = Pic.mk R L :=
  Pic.mk_eq_mk_iff.2 ⟨(LinearEquiv.ofEq _ _ (projectiveDeterminant_constantRank (r := 1)
    fun p ↦ Module.Invertible.rankAtStalk_eq_one (M := L) p)).trans (exteriorPower.oneEquiv R L)⟩

/-- **The determinant of a product**: `[det (P × Q)] = [det P] * [det Q]`. -/
@[simp]
theorem mk_projectiveDeterminant_prod : Pic.mk R (projectiveDeterminant R (P × Q)) =
    Pic.mk R (projectiveDeterminant R P) * Pic.mk R (projectiveDeterminant R Q) := by
  rw [← Pic.mk_tensor, Pic.mk_eq_mk_iff]
  exact ⟨(projectiveDeterminantProdEquiv R P Q).symm⟩

/-- **The determinant class commutes with scalar extension.** -/
theorem mk_projectiveDeterminant_baseChange (S : Type*) [CommRing S] [Algebra R S] :
    Pic.mk S (projectiveDeterminant S (S ⊗[R] P)) =
      Pic.mapAlgebra R S (Pic.mk R (projectiveDeterminant R P)) := by
  rw [Pic.mapAlgebra_apply, Pic.mk_eq_mk_iff]
  exact ⟨(projectiveDeterminantBaseChangeEquiv R P S).symm.trans
    ((Pic.mk.linearEquiv R _).symm.baseChange R S _ _)⟩

/-- **Comparing the determinant of a functorial construction with that of its value on `Rᵖ`.** Let
`P` have constant rank `p`, and let `M` and `M₀` have equal ranks. Suppose the maps `x : Rᵖ → P` and
`φ : P → Rᵖ` act by maps `G x : M₀ → M` and `G' φ : M → M₀` whose composite `G' φ ∘ G x` has
determinant `det (φ ∘ x) ^ e`. Then `[det M] = [det P] ^ e [det M₀]`.

Both sides are related to `(det Rᵖ)^{⊗ e} ⊗ det M₀` by maps whose composites are the scalars
`det (φ ∘ x) ^ e`, and these generate the unit ideal. -/
private theorem mk_det_of_functorial {p e : ℕ}
    (hP : ∀ q, rankAtStalk (R := R) P q = p) {M M₀ : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M] [AddCommGroup M₀] [Module R M₀]
    [Module.Finite R M₀] [Module.Projective R M₀]
    (hM : rankAtStalk (R := R) M₀ = rankAtStalk M)
    (G : ((Fin p → R) →ₗ[R] P) → M₀ →ₗ[R] M) (G' : (P →ₗ[R] Fin p → R) → M →ₗ[R] M₀)
    (h : ∀ φ x, LinearMap.projectiveDet (G' φ ∘ₗ G x) = LinearMap.projectiveDet (φ ∘ₗ x) ^ e) :
    Pic.mk R (projectiveDeterminant R M) =
      Pic.mk R (projectiveDeterminant R P) ^ e * Pic.mk R (projectiveDeterminant R M₀) := by
  have hF : rankAtStalk (R := R) (Fin p → R) = rankAtStalk P :=
    funext fun q ↦ (rankAtStalk_fin_fun p q).trans (hP q).symm
  let F := projectiveDeterminant R (Fin p → R)
  let D (x : (Fin p → R) →ₗ[R] P) := x.projectiveDeterminantMap hF
  let D' (φ : P →ₗ[R] Fin p → R) := φ.projectiveDeterminantMap hF.symm
  have hD (φ x) : D' φ ∘ₗ D x = LinearMap.projectiveDet (φ ∘ₗ x) • LinearMap.id := by
    rw [← LinearMap.projectiveDeterminantMap_comp, LinearMap.projectiveDeterminantMap_eq_smul_id]
  have hD' (φ x) : D x ∘ₗ D' φ = LinearMap.projectiveDet (φ ∘ₗ x) • LinearMap.id := by
    rw [← LinearMap.projectiveDeterminantMap_comp, LinearMap.projectiveDeterminantMap_eq_smul_id,
      LinearMap.projectiveDet_comp_comm hF.symm]
  -- `ε` trivializes the `e`-th power of the determinant of `Rᵖ`
  have hε : Nonempty ((⨂[R]^e F) ⊗[R] projectiveDeterminant R M₀ ≃ₗ[R]
      projectiveDeterminant R M₀) := by
    rw [← Pic.mk_eq_mk_iff, Pic.mk_tensor, Pic.mk_tensorPower, mk_projectiveDeterminant_of_free,
      one_pow, one_mul]
  obtain ⟨ε⟩ := hε
  rw [← Pic.mk_tensorPower, ← Pic.mk_tensor, Pic.mk_eq_mk_iff]
  have hspan : Ideal.span (Set.range fun z : (P →ₗ[R] Fin p → R) × ((Fin p → R) →ₗ[R] P) ↦
      LinearMap.projectiveDet (z.1 ∘ₗ z.2) ^ e) = ⊤ := by
    have := Ideal.span_pow_eq_top _ (LinearMap.span_projectiveDet_comp_eq_top hP) e
    rwa [← Set.range_comp] at this
  refine Module.nonempty_linearEquiv_of_span_eq_top
    (N := (⨂[R]^e F) ⊗[R] projectiveDeterminant R M₀)
    (s := fun φ x ↦ LinearMap.projectiveDet (φ ∘ₗ x) ^ e) hspan
    (u := fun x ↦ (G x).projectiveDeterminantMap hM ∘ₗ ε.toLinearMap)
    (v := fun φ ↦ ε.symm.toLinearMap ∘ₗ (G' φ).projectiveDeterminantMap hM.symm)
    (u' := fun x ↦ (PiTensorProduct.map fun _ ↦ D x).rTensor _)
    (v' := fun φ ↦ (PiTensorProduct.map fun _ ↦ D' φ).rTensor _) ?_ ?_ ?_ ?_ <;> intro φ x
  · have h' := LinearMap.projectiveDeterminantMap_comp (G' φ) (G x) hM.symm hM
    rw [LinearMap.projectiveDeterminantMap_eq_smul_id, h] at h'
    refine LinearMap.ext fun y ↦ ?_
    have := LinearMap.congr_fun h' (ε y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at this ⊢
    simp [← this]
  · have h' := LinearMap.projectiveDeterminantMap_comp (G x) (G' φ) hM hM.symm
    rw [LinearMap.projectiveDeterminantMap_eq_smul_id,
      LinearMap.projectiveDet_comp_comm hM.symm, h] at h'
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ ε.toLinearMap]
    simpa using h'.symm
  · rw [← LinearMap.rTensor_comp, ← PiTensorProduct.map_comp]
    have hpow := (PiTensorProduct.mapMultilinear R (fun _ : Fin e ↦ F) fun _ ↦ F).map_smul_univ
      (fun _ ↦ LinearMap.projectiveDet (φ ∘ₗ x)) fun _ ↦ LinearMap.id
    simp only [PiTensorProduct.mapMultilinear_apply, PiTensorProduct.map_id, Fin.prod_const] at hpow
    simp only [hD, hpow, RingHom.id_apply, LinearMap.rTensor_smul, LinearMap.rTensor_id]
  · rw [← LinearMap.rTensor_comp, ← PiTensorProduct.map_comp]
    have hpow := (PiTensorProduct.mapMultilinear R (fun _ : Fin e ↦ projectiveDeterminant R P)
      fun _ ↦ projectiveDeterminant R P).map_smul_univ
      (fun _ ↦ LinearMap.projectiveDet (φ ∘ₗ x)) fun _ ↦ LinearMap.id
    simp only [PiTensorProduct.mapMultilinear_apply, PiTensorProduct.map_id, Fin.prod_const] at hpow
    simp only [hD', hpow, RingHom.id_apply, LinearMap.rTensor_smul, LinearMap.rTensor_id]

/-- The case of `mk_projectiveDeterminant_tensorProduct` with `P` replaced by `Rᵖ` in one factor. -/
private theorem mk_det_tensorProduct_aux {p q : ℕ}
    (hP : ∀ x, rankAtStalk (R := R) P x = p) (hQ : ∀ x, rankAtStalk (R := R) Q x = q) :
    Pic.mk R (projectiveDeterminant R (P ⊗[R] Q)) = Pic.mk R (projectiveDeterminant R P) ^ q *
      Pic.mk R (projectiveDeterminant R ((Fin p → R) ⊗[R] Q)) :=
  mk_det_of_functorial hP
    (by ext x; simp only [rankAtStalk_tensorProduct, Pi.mul_apply, hP, rankAtStalk_fin_fun])
    (LinearMap.rTensor Q) (LinearMap.rTensor Q)
    (fun φ x ↦ by
      rw [← LinearMap.rTensor_comp, LinearMap.rTensor_def,
        LinearMap.projectiveDet_tensorProductMap (rankAtStalk_fin_fun p) hQ]
      simp)

/-- **The determinant of a tensor product**: `[det (P ⊗ Q)] = [det P] ^ q * [det Q] ^ p` in the
Picard group, for finite projective modules `P` and `Q` of constant ranks `p` and `q`. -/
theorem mk_projectiveDeterminant_tensorProduct {p q : ℕ} (hP : ∀ x, rankAtStalk (R := R) P x = p)
    (hQ : ∀ x, rankAtStalk (R := R) Q x = q) :
    Pic.mk R (projectiveDeterminant R (P ⊗[R] Q)) =
      Pic.mk R (projectiveDeterminant R P) ^ q * Pic.mk R (projectiveDeterminant R Q) ^ p := by
  rw [mk_det_tensorProduct_aux hP hQ,
    mk_projectiveDeterminant_congr (TensorProduct.comm R (Fin p → R) Q),
    mk_det_tensorProduct_aux hQ (rankAtStalk_fin_fun p),
    mk_projectiveDeterminant_of_free (F := (Fin q → R) ⊗[R] (Fin p → R)), mul_one]

/-- **The determinant of an exterior power**: `[det (⋀ᵏ P)] = [det P] ^ (p - 1).choose (k - 1)` in
the Picard group, for a finite projective module `P` of constant rank `p` and `k ≥ 1`. -/
theorem mk_projectiveDeterminant_exteriorPower {p k : ℕ}
    (hP : ∀ x, rankAtStalk (R := R) P x = p) (hk : 0 < k) :
    Pic.mk R (projectiveDeterminant R (⋀[R]^k P)) =
      Pic.mk R (projectiveDeterminant R P) ^ (p - 1).choose (k - 1) := by
  rw [mk_det_of_functorial (M := ⋀[R]^k P) (M₀ := ⋀[R]^k (Fin p → R))
    (e := (p - 1).choose (k - 1)) hP
    (by ext x; simp [_root_.exteriorPower.rankAtStalk_eq_choose, hP, rankAtStalk_fin_fun])
    (exteriorPower.map k) (exteriorPower.map k)
    (fun φ x ↦ by
      rw [← exteriorPower.map_comp,
        LinearMap.projectiveDet_exteriorPower_map (rankAtStalk_fin_fun p) _ hk]),
    mk_projectiveDeterminant_of_free (F := ⋀[R]^k (Fin p → R)), mul_one]

end TauCeti
