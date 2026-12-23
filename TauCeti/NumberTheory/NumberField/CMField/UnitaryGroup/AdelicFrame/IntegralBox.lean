/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic

/-!
# Integral points, scaled boxes and components of finite adelic matrices

Let `E` be a CM field. An integral point `u` of the finite adelic unitary group `U(ι)(𝔸_f)`
preserves every integral box `B_S` and every scaled box `t B_S`, so it carries the coset `z + t B_S`
to the coset `u z + t B_S`; if `u z` agrees with `z` at the places of `S`, it preserves the coset.

For a finite place `w`, the component at `w` of a finite adelic `m × r` matrix `x`, a vector indexed
by `m × r`, is the matrix `x_w` over `E_w` (`IsDedekindDomain.FiniteAdeleRing.matrixAt`). A pair
`(k, k')` of points of `U(n)(𝔸_f) × U(n')(𝔸_f)` acts on `n' × n` matrices by `x ↦ k' x k⁻¹`, and at
`w` by `x_w ↦ k'_w x_w k_w⁻¹`.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.matrixAt`: the component `x_w` of a finite adelic matrix.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.smul_mem_scaledIntegralBox_iff`: integral points preserve the
  scaled boxes.
* `TauCeti.finiteAdelicUnitaryGroup.indicator_scaledIntegralBox_inv_smul_sub`,
  `TauCeti.finiteAdelicUnitaryGroup.indicator_scaledIntegralBox_inv_smul_sub_of_forall_eq`: the
  action of an integral point on the indicators of the cosets of a scaled box.
* `TauCeti.adelicUnitaryGroup.matrixAt_smul_finitePart_onHom_ofFinite`: the action of `(k, k')` at a
  place `w` is `x_w ↦ k'_w x_w k_w⁻¹`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField Matrix
open scoped NumberField.AdeleRing Kronecker

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The component at a finite place `w` of a finite adelic `m × r` matrix, written as a vector
indexed by `m × r`. -/
def matrixAt {m r : Type*} (w : HeightOneSpectrum R) (x : m × r → FiniteAdeleRing R K) :
    Matrix m r (w.adicCompletion K) :=
  Matrix.of fun i b ↦ x (i, b) w

/-- The entries of the component `x_w` are the components at `w` of the entries of `x`. -/
@[simp]
theorem matrixAt_apply {m r : Type*} (w : HeightOneSpectrum R) (x : m × r → FiniteAdeleRing R K)
    (i : m) (b : r) : matrixAt w x i b = x (i, b) w :=
  (rfl)

end IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

namespace finiteAdelicUnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An integral point of the unitary group preserves every integral box. -/
theorem smul_mem_integralBox_iff {S : Set (HeightOneSpectrum (𝓞 E))}
    {u : finiteAdelicUnitaryGroup E ι} (hu : u ∈ integralAdelicUnitaryGroup E ι)
    {x : ι → 𝔸ᶠ[E]} : u • x ∈ integralBox S ↔ x ∈ integralBox S := by
  obtain ⟨g, hg⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hu
  rw [Subgroup.smul_def, ← hg, Units.smul_def, coe_integralGL, Matrix.smul_eq_mulVec]
  exact Matrix.GeneralLinearGroup.map_mulVec_mem_integralBox_iff g

/-- The action of the unitary group on vectors commutes with scalar multiplication by finite
ideles. -/
theorem units_smul_smul_comm (u : finiteAdelicUnitaryGroup E ι) (t : (𝔸ᶠ[E])ˣ)
    (x : ι → 𝔸ᶠ[E]) : t • u • x = u • t • x := by
  simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec_smul]

/-- An integral point of the unitary group preserves every scaled box. -/
theorem smul_mem_scaledIntegralBox_iff {S : Set (HeightOneSpectrum (𝓞 E))} {t : (𝔸ᶠ[E])ˣ}
    {u : finiteAdelicUnitaryGroup E ι} (hu : u ∈ integralAdelicUnitaryGroup E ι)
    {x : ι → 𝔸ᶠ[E]} : u • x ∈ scaledIntegralBox S t ↔ x ∈ scaledIntegralBox S t := by
  rw [mem_scaledIntegralBox, mem_scaledIntegralBox, units_smul_smul_comm,
    smul_mem_integralBox_iff hu]

/-- An integral point `u` carries the coset `z + t B_S` to the coset `u z + t B_S`. -/
theorem indicator_scaledIntegralBox_inv_smul_sub {S : Set (HeightOneSpectrum (𝓞 E))}
    (t : (𝔸ᶠ[E])ˣ) {u : finiteAdelicUnitaryGroup E ι} (hu : u ∈ integralAdelicUnitaryGroup E ι)
    (z x : ι → 𝔸ᶠ[E]) :
    (scaledIntegralBox (K := E) (ι := ι) S t : Set (ι → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ))
        (u⁻¹ • x - z) =
      (scaledIntegralBox (K := E) (ι := ι) S t : Set (ι → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ))
        (x - u • z) := by
  have h : u • (u⁻¹ • x - z) = x - u • z := by rw [smul_sub, smul_inv_smul]
  have hiff : u⁻¹ • x - z ∈ scaledIntegralBox (K := E) (ι := ι) S t ↔
      x - u • z ∈ scaledIntegralBox (K := E) (ι := ι) S t := by
    rw [← h, smul_mem_scaledIntegralBox_iff hu]
  classical
  simp only [Set.indicator_apply, SetLike.mem_coe, hiff]

/-- An integral point `u` with `u z` equal to `z` at the places of `S` preserves the coset
`z + t B_S`. -/
theorem indicator_scaledIntegralBox_inv_smul_sub_of_forall_eq
    {S : Set (HeightOneSpectrum (𝓞 E))} (t : (𝔸ᶠ[E])ˣ) {u : finiteAdelicUnitaryGroup E ι}
    (hu : u ∈ integralAdelicUnitaryGroup E ι) {z : ι → 𝔸ᶠ[E]}
    (hz : ∀ v ∈ S, ∀ i, (u • z) i v = z i v) (x : ι → 𝔸ᶠ[E]) :
    (scaledIntegralBox (K := E) (ι := ι) S t : Set (ι → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ))
        (u⁻¹ • x - z) =
      (scaledIntegralBox (K := E) (ι := ι) S t : Set (ι → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ))
        (x - z) := by
  rw [indicator_scaledIntegralBox_inv_smul_sub t hu]
  have hd := sub_mem_scaledIntegralBox_of_forall_eq (S := S) t hz
  have hiff : x - u • z ∈ scaledIntegralBox (K := E) (ι := ι) S t ↔
      x - z ∈ scaledIntegralBox (K := E) (ι := ι) S t := by
    rw [← sub_add_sub_cancel x (u • z) z, add_mem_cancel_right hd]
  classical
  simp only [Set.indicator_apply, SetLike.mem_coe, hiff]

end finiteAdelicUnitaryGroup

namespace adelicUnitaryGroup

variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- The action of `(k, k')` on `n' × n` matrices is `x ↦ k' x k⁻¹`, entry by entry. -/
theorem smul_finitePart_onHom_ofFinite_apply (k : finiteAdelicUnitaryGroup E n)
    (k' : finiteAdelicUnitaryGroup E n') (x : n' × n → 𝔸ᶠ[E]) (p : n' × n) :
    (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) • x) p =
      ∑ j, ∑ c, ((k' : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) p.1 j * x (j, c) *
        (((k⁻¹ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) c p.2 := by
  rw [Subgroup.smul_def, Units.smul_def, coe_finitePart_onHom_ofFinite, Matrix.smul_eq_mulVec,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, transpose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- At a place `w`, the action of `(k, k')` on `n' × n` matrices is `x_w ↦ k'_w x_w k_w⁻¹`. -/
theorem matrixAt_smul_finitePart_onHom_ofFinite (w : HeightOneSpectrum (𝓞 E))
    (k : finiteAdelicUnitaryGroup E n) (k' : finiteAdelicUnitaryGroup E n')
    (x : n' × n → 𝔸ᶠ[E]) :
    matrixAt w
        (finitePart E (pairSigns s' s) (onHom E s s' (ofFinite E s k, ofFinite E s' k')) • x) =
      (finiteAdelicUnitaryGroup.proj E n' w k' : Matrix n' n' (w.adicCompletion E)) * matrixAt w x *
        (finiteAdelicUnitaryGroup.proj E n w k⁻¹ : Matrix n n (w.adicCompletion E)) := by
  ext i b
  simp only [matrixAt_apply, smul_finitePart_onHom_ofFinite_apply, Matrix.mul_apply,
    finiteAdelicUnitaryGroup.proj_apply, Finset.sum_mul]
  rw [← FiniteAdeleRing.proj_apply (R := 𝓞 E) (K := E) w, map_sum, Finset.sum_comm]
  simp only [map_sum, map_mul, FiniteAdeleRing.proj_apply]

end adelicUnitaryGroup

end TauCeti
