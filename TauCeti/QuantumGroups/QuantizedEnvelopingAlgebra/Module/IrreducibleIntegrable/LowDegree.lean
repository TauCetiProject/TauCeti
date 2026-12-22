/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Comparison
import TauCeti.QuantumGroups.HalfAlgebra.Serre.Decomposition

/-!
# Weight multiplicities of `V(λ)` in low degree

Let `f` be Lusztig's algebra, graded by `Q⁺`, and let `V(λ)` be the integrable module of dominant
highest weight `λ`, for a generic parameter `q`. The kernel of `f → V(λ)`, `x ↦ x⁻ u_λ`, is
`∑ⱼ f θⱼ^(⟨λ, hⱼ⟩ + 1)`. In degree `γ` only the `j` with `γⱼ > ⟨λ, hⱼ⟩` contribute, so:

* if `γⱼ ≤ ⟨λ, hⱼ⟩` for every `j`, then `dim V(λ)_(λ - γ) = dim f_γ`;
* if `γⱼ ≤ ⟨λ, hⱼ⟩` for every `j ≠ i`, and `γ = δ + (⟨λ, hᵢ⟩ + 1) αᵢ`, then
  `dim V(λ)_(λ - γ) + dim f_δ = dim f_γ`.

The second statement uses that right multiplication by `θᵢ` on `f` is injective, which follows from
the decomposition `f = ⊕ₙ ker(Rᵢ) θᵢⁿ` for the right skew derivative `Rᵢ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.mul_halfGenerator_pow_injective`: `x ↦ x θᵢⁿ` is injective
  on `f` for generic `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.finrank_weightSpace_irreducibleIntegrable_of_le`,
  `TauCeti.QuantizedEnvelopingAlgebra.finrank_weightSpace_irreducibleIntegrable_add`: the two
  statements above.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.5 and §38.1.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)

local notation "𝒢" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

local notation "θ" => halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q)

/-! ### Right multiplication by a generator -/

/-- For generic `q`, right multiplication by `θᵢⁿ` is injective on Lusztig's algebra `f`. -/
theorem mul_halfGenerator_pow_injective (hq : IsGenericQuantumParameter q) (i : ι) (n : ℕ) :
    Function.Injective fun x : H => x * θ i ^ n := by
  have hgen (j : ι) : IsGenericQuantumParameter (q ^ D.symmetrizer j) :=
    hq.pow (D.symmetrizer_pos j)
  have hfac (j l : ι) (_ : j ≠ l) := quantumFactorial_ne_zero (hgen j) (D.serreLength j l)
  have hgeom (m : ℕ) : ∑ l ∈ Finset.range (m + 1), cartanBraiding D q i i ^ l ≠ 0 := by
    rw [cartanBraiding_self]
    exact fun h => ((hgen i).pow (by decide : 0 < 2)).pow_ne_one m.succ_pos
      (pow_eq_one_of_geom_sum_eq_zero h)
  let e := halfSerreEquivHalf D q hgen
  let d := halfSerreDecomposition D q hfac i hgeom
  have hd (c : ℕ →₀ LinearMap.ker (halfSerreRemoveRight D q hfac i)) :
      d (c.mapDomain (· + n)) = d c * halfSerreGenerator D q i ^ n := by
    simp only [d, halfSerreDecomposition_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.sum_mul]
    simp only [pow_add, mul_assoc]
  intro x y hxy
  obtain ⟨a, rfl⟩ := (d.trans e.toLinearEquiv).surjective x
  obtain ⟨b, rfl⟩ := (d.trans e.toLinearEquiv).surjective y
  have hθ : e (halfSerreGenerator D q i) = θ i := by
    rw [← halfSerreEquivHalf_symm_halfGenerator D q hgen i, AlgEquiv.apply_symm_apply]
  have h : e (d a * halfSerreGenerator D q i ^ n) = e (d b * halfSerreGenerator D q i ^ n) := by
    rw [map_mul, map_mul, map_pow, hθ]
    exact hxy
  rw [← hd, ← hd] at h
  rw [Finsupp.mapDomain_injective (add_left_injective n) (d.injective (e.injective h))]

/-! ### The kernel of `f → V(λ)` in a fixed degree -/

private theorem halfGenerator_pow_mem (i : ι) (n : ℕ) : θ i ^ n ∈ 𝒢 (Finsupp.single i n) := by
  simpa using SetLike.pow_mem_graded n (halfGenerator_mem_halfGradedPiece (cartanBraiding D q)
    (cartanBraiding_symm D q) i)

variable {lam mu : X} {γ : ι →₀ ℕ}

/-- The component of degree `γ` of an element of `∑ⱼ f θⱼ^(⟨λ, hⱼ⟩ + 1)` only sees the `j` with
`γⱼ > ⟨λ, hⱼ⟩`. -/
private theorem decompose_mem_of_mem_integrableKernel {T : Submodule K H}
    (h : ∀ (j : ι) (δ : ι →₀ ℕ), δ + Finsupp.single j ((D.coweight lam j).toNat + 1) = γ →
      ∀ y ∈ 𝒢 δ, y * θ j ^ ((D.coweight lam j).toNat + 1) ∈ T) {x : H}
    (hx : x ∈ integrableKernel D q lam) : (DirectSum.decompose 𝒢 x γ : H) ∈ T := by
  rw [integrableKernel_def] at hx
  induction hx using Submodule.iSup_induction' with
  | mem j x hx =>
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul, DirectSum.coe_decompose_mul_of_right_mem 𝒢 γ (halfGenerator_pow_mem j _)]
    split_ifs with hle
    · exact h j _ (tsub_add_cancel_of_le hle) _ (SetLike.coe_mem _)
    · exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact add_mem hx hy

/-- `f_γ → V(λ)_(λ - γ)`. -/
private noncomputable def pieceMap (lam : X) (γ : ι →₀ ℕ) :
    𝒢 γ →ₗ[K] IrreducibleIntegrable D q lam :=
  (negativeHalfSmul (highestVector D q lam)).domRestrict (𝒢 γ)

private theorem range_pieceMap (hq : IsGenericQuantumParameter q)
    (h : mu + Finsupp.linearCombination ℕ D.root γ = lam) :
    LinearMap.range (pieceMap (D := D) (q := q) lam γ) =
      weightSpace D q (IrreducibleIntegrable D q lam) mu := by
  rw [weightSpace_eq_map_negativeHalfSmul hq highestVector_mem_weightSpace e_smul_highestVector
    span_highestVector h, pieceMap,
    LinearMap.range_domRestrict]

private theorem mem_ker_pieceMap_iff (hq : q ≠ 0) (hlam : D.IsDominant lam) (x : 𝒢 γ) :
    x ∈ LinearMap.ker (pieceMap (D := D) (q := q) lam γ) ↔ (x : H) ∈ integrableKernel D q lam := by
  rw [LinearMap.mem_ker, pieceMap, LinearMap.domRestrict_apply, negativeHalfSmul_apply,
    negativeHalf_smul_highestVector_eq_zero_iff hq hlam]

/-- **The stable range**: `dim V(λ)_(λ - γ) = dim f_γ` when `γⱼ ≤ ⟨λ, hⱼ⟩` for every `j`. -/
theorem finrank_weightSpace_irreducibleIntegrable_of_le (hq : IsGenericQuantumParameter q)
    (hγ : ∀ j, (γ j : ℤ) ≤ D.coweight lam j)
    (h : mu + Finsupp.linearCombination ℕ D.root γ = lam) :
    finrank K (weightSpace D q (IrreducibleIntegrable D q lam) mu) = finrank K (𝒢 γ) := by
  have hlam : D.IsDominant lam := D.isDominant_iff.mpr fun j => (Nat.cast_nonneg _).trans (hγ j)
  rw [← range_pieceMap hq h]
  refine LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => ?_))
  have h0 := decompose_mem_of_mem_integrableKernel (γ := γ) (T := ⊥) (fun j δ hδ => ?_)
    ((mem_ker_pieceMap_iff hq.ne_zero hlam x).mp hx)
  · rw [DirectSum.decompose_coe, DirectSum.of_eq_same] at h0
    exact Subtype.ext ((Submodule.mem_bot K).mp h0)
  · have h1 := DFunLike.congr_fun hδ j
    rw [add_apply, Finsupp.single_eq_same] at h1
    have h2 := hγ j
    omega

/-- **One simple root beyond the stable range**: if `γⱼ ≤ ⟨λ, hⱼ⟩` for every `j ≠ i` and
`γ = δ + (⟨λ, hᵢ⟩ + 1) αᵢ`, then `dim V(λ)_(λ - γ) + dim f_δ = dim f_γ`. -/
theorem finrank_weightSpace_irreducibleIntegrable_add (hq : IsGenericQuantumParameter q)
    (hlam : D.IsDominant lam) {i : ι} (hγ : ∀ j ≠ i, (γ j : ℤ) ≤ D.coweight lam j) {δ : ι →₀ ℕ}
    (hδ : δ + Finsupp.single i ((D.coweight lam i).toNat + 1) = γ)
    (h : mu + Finsupp.linearCombination ℕ D.root γ = lam) :
    finrank K (weightSpace D q (IrreducibleIntegrable D q lam) mu) + finrank K (𝒢 δ) =
      finrank K (𝒢 γ) := by
  let r : H →ₗ[K] H := LinearMap.mulRight K (θ i ^ ((D.coweight lam i).toNat + 1))
  have hr : Function.Injective r := mul_halfGenerator_pow_injective hq i _
  have hker : (LinearMap.ker (pieceMap (D := D) (q := q) lam γ)).map (𝒢 γ).subtype =
      (𝒢 δ).map r := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun x hx => ?_)
      (Submodule.map_le_iff_le_comap.mpr fun y hy => ?_)
    · have h0 := decompose_mem_of_mem_integrableKernel (γ := γ) (T := (𝒢 δ).map r)
        (fun j ε hε y hy => ?_) ((mem_ker_pieceMap_iff hq.ne_zero hlam x).mp hx)
      · rwa [DirectSum.decompose_coe, DirectSum.of_eq_same] at h0
      · obtain rfl | hji := eq_or_ne j i
        · obtain rfl := add_right_cancel (hε.trans hδ.symm)
          exact ⟨y, hy, rfl⟩
        · have h1 := DFunLike.congr_fun hε j
          rw [add_apply, Finsupp.single_eq_same] at h1
          have h2 := hγ j hji
          omega
    · have hy' : r y ∈ 𝒢 γ := hδ ▸ SetLike.mul_mem_graded hy (halfGenerator_pow_mem i _)
      refine ⟨⟨r y, hy'⟩, (mem_ker_pieceMap_iff hq.ne_zero hlam _).mpr ?_, rfl⟩
      exact Submodule.smul_mem _ y (halfGenerator_pow_mem_integrableKernel D q lam i)
  rw [← range_pieceMap hq h, ← LinearMap.finrank_range_add_finrank_ker (pieceMap lam γ),
    ← Submodule.finrank_map_subtype_eq (𝒢 γ) (LinearMap.ker _), hker,
    (Submodule.equivMapOfInjective r hr (𝒢 δ)).finrank_eq]

end TauCeti.QuantizedEnvelopingAlgebra
