/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Quotient
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.Whittaker
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.VectorQuotient
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Corner

/-!
# The Fourier expansion of a cuspidal function on `GLₙ(𝔸)`

Let `K` be a number field with adeles `𝔸`, let `ψ` be a nontrivial continuous character of `𝔸`
trivial on `K`, and let `φ : GLₙ(𝔸) → ℂ` be a continuous function, invariant under left
multiplication by the mirabolic subgroup `{[[γ, ξ], [0, 1]]}` of `GLₙ(K)`, whose constant terms
along all the standard maximal parabolic subgroups vanish. The main result is the Fourier expansion
of Piatetski-Shapiro and Shalika

`φ(g) = ∑_γ W_φ([[γ, 0], [0, 1]] g)`, with `γ` in `Nₙ₋₁(K) \ GLₙ₋₁(K)`,

in terms of the Whittaker coefficient `W_φ`
(`TauCeti.GlobalNumberFields.whittakerCoefficient`), at every `g` where the series converges
absolutely. For cusp forms this convergence comes from their smoothness and growth; it is a
hypothesis here, and it is not proved in this file.

The term of `γ` depends only on its coset
(`TauCeti.GlobalNumberFields.whittakerCoefficient_leftCornerGL_map_zero_mul_eq_of_mk_eq`), and the
series is written for an arbitrary choice `σ` of representatives of the cosets.

The proof is by induction on `n`. The function `x ↦ φ([[1, x], [0, 1]] g)` on `𝔸ⁿ⁻¹ / Kⁿ⁻¹` is the
sum of its Fourier series. The coefficient for `ξ = 0` is a constant term, hence zero. For `ξ ≠ 0`
there is `s ∈ GLₙ₋₁(K)` with last row `ξ`, and the coefficient is the value at `[[s, 0], [0, 1]] g`
of the last column coefficient of `φ` (`TauCeti.GlobalNumberFields.lastColumnCoefficient`). By
induction this value is a sum over `Nₙ₋₂(K) \ GLₙ₋₂(K)`, and the two sums together are one over
`Nₙ₋₁(K) \ GLₙ₋₁(K)` (`TauCeti.UpperUnitriangularQuotient.lastRowEquiv`).

## Main results

* `TauCeti.GlobalNumberFields.hasSum_lastColumnCoefficient`: `φ(g)` is the sum over the nonzero
  vectors `ξ` over `K` of the last column coefficients of `φ` at `[[s, 0], [0, 1]] g`, where `s` has
  last row `ξ`, if this series converges absolutely.
* `TauCeti.GlobalNumberFields.hasSum_whittakerCoefficient`: the Fourier expansion of `φ` in terms of
  its Whittaker coefficient, if the series converges absolutely.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4, §1.
* I. I. Piatetski-Shapiro, *Multiplicity one theorems*, in *Automorphic Forms, Representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), 209–212.
* J. A. Shalika, *The multiplicity one theorem for `GLₙ`*, Ann. of Math. 100 (1974), 171–193, §5.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {ψ : AddChar 𝔸[K] Circle}

/-- The value `W_φ([[γ, 0], [0, 1]] g)`, for `γ ∈ GLₙ(K)`, depends only on the coset of `γ` in
`Nₙ(K) \ GLₙ(K)`. -/
theorem whittakerCoefficient_leftCornerGL_map_zero_mul_eq_of_mk_eq
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) {γ δ : GL (Fin n) K}
    (h : (Quotient.mk _ γ : UpperUnitriangularQuotient (Fin n) K) = Quotient.mk _ δ)
    (g : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ φ
        (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ) 0 * g) =
      whittakerCoefficient ψ φ
        (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) δ) 0 * g) := by
  obtain ⟨u, hu, rfl⟩ := UpperUnitriangularQuotient.mk_eq_mk_iff.1 h
  rw [← whittakerCoefficient_upperUnitriangularGroupMap_mul hK hφ
    (UpperUnitriangularGroup.lastColumnEquiv (⟨u, hu⟩, 0))
    (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) δ) 0 * g), ← mul_assoc]
  simp [Function.comp_def, ← Pi.zero_def]

/-- **The Fourier expansion of a cuspidal function along the last column.** Let `ψ` be a nontrivial
continuous character of `𝔸` trivial on `K`, and let `φ` be a continuous function on `GL (n + 2)`
over the adeles, invariant under the rational mirabolic subgroup and with vanishing constant terms
along the standard maximal parabolic subgroups. For each nonzero vector `ξ` over `K` let `s ξ` be an
invertible matrix over `K` with last row `ξ`. Then `φ g` is the sum over `ξ` of the last column
coefficients of `φ` at `[[s ξ, 0], [0, 1]] g`, if these are summable. -/
theorem hasSum_lastColumnCoefficient (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {φ : GL (Fin (n + 2)) 𝔸[K] → ℂ}
    (hc : Continuous φ) (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ)
    {s : {ξ : Fin (n + 1) → K // ξ ≠ 0} → GL (Fin (n + 1)) K}
    (hs : ∀ ξ, (s ξ).val.row (Fin.last n) = ξ) (g : GL (Fin (n + 2)) 𝔸[K])
    (hsum : Summable fun ξ ↦ lastColumnCoefficient ψ φ
      (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (s ξ)) 0 * g)) :
    HasSum (fun ξ ↦ lastColumnCoefficient ψ φ
      (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (s ξ)) 0 * g)) (φ g) := by
  have hcol := apply_leftCornerGL_one_map_mul hφ.upperUnitriangularGroupMap_mul
  set Λ := AddSubgroup.pi Set.univ fun _ : Fin (n + 1) ↦ AdeleRing.principalSubgroup (𝓞 K) K
  let a (ξ : Fin (n + 1) → K) : ℂ := Λ.quotientMean fun x ↦
    (ψ ((algebraMap K 𝔸[K] ∘ ξ) ⬝ᵥ x) : ℂ)⁻¹ * φ (leftCornerGL 1 x * g)
  have ha (ξ : {ξ : Fin (n + 1) → K // ξ ≠ 0}) : lastColumnCoefficient ψ φ
      (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (s ξ)) 0 * g) = a ξ := by
    rw [lastColumnCoefficient_leftCornerGL_map_zero_mul hK hφ, hs]
  have ha0 : ∀ ξ ∉ Set.range (Subtype.val : {ξ : Fin (n + 1) → K // ξ ≠ 0} → _), a ξ = 0 := by
    intro ξ hξ
    obtain rfl : ξ = 0 := by simpa using hξ
    simpa [a, Function.comp_def] using quotientMean_leftCornerGL_one_mul_eq_zero hcusp hcol g
  simp only [ha] at hsum ⊢
  have h := hasSum_addChar_dotProduct_mul_quotientMean hψ h1 hK
    (F := fun x ↦ φ (leftCornerGL 1 x * g))
    (hc.comp ((continuous_const.leftCornerGL continuous_id).mul continuous_const))
    (fun x y hy ↦ apply_leftCornerGL_add_mul_of_mem hcol 1 x hy g)
    ((Subtype.val_injective.summable_iff ha0).1 hsum) 0
  refine (Subtype.val_injective.hasSum_iff ha0).2 ?_
  simpa using h

/-- The term of the Fourier expansion of `φ` on `GL (n + 2)` for the coset with last row `ξ` and
remaining coset `p`, as a term of the expansion of the last column coefficient of `φ`. -/
private theorem whittakerCoefficient_leftCornerGL_map_zero_mul_eq_of_mk_eq_lastRowEquiv
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {φ : GL (Fin (n + 2)) 𝔸[K] → ℂ}
    (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 2)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g)
    {s : {ξ : Fin (n + 1) → K // ξ ≠ 0} → GL (Fin (n + 1)) K}
    (hs : ∀ ξ, (s ξ).val.row (Fin.last n) = ξ) {γ : GL (Fin (n + 1)) K}
    {p : UpperUnitriangularQuotient (Fin n) K} {ξ : {ξ : Fin (n + 1) → K // ξ ≠ 0}}
    (h : Quotient.mk _ γ = UpperUnitriangularQuotient.lastRowEquiv s hs (p, ξ))
    (g : GL (Fin (n + 2)) 𝔸[K]) :
    whittakerCoefficient ψ φ
        (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) γ) 0 * g) =
      whittakerCoefficient ψ φ
        (leftCornerGL (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) p.out) 0) 0 *
          (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (s ξ)) 0 * g)) := by
  rw [whittakerCoefficient_leftCornerGL_map_zero_mul_eq_of_mk_eq hK hφ
    (δ := leftCornerGL p.out 0 * s ξ) (by rw [h, ← UpperUnitriangularQuotient.lastRowEquiv_mk s hs,
      Quotient.out_eq]), ← mul_assoc]
  simp [Function.comp_def, ← Pi.zero_def]

/-- **The Fourier expansion of a cuspidal function on `GLₙ(𝔸)`.** Let `ψ` be a nontrivial
continuous character of `𝔸` trivial on `K`, and let `φ` be a continuous function on `GL (n + 1)`
over the adeles, invariant under the rational mirabolic subgroup and with vanishing constant terms
along the standard maximal parabolic subgroups. Let `σ` choose a representative in `GLₙ(K)` of every
coset in `Nₙ(K) \ GLₙ(K)`. If the series `∑_q W_φ([[σ q, 0], [0, 1]] g)` converges absolutely,
then its sum is `φ g`. -/
theorem hasSum_whittakerCoefficient (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ}
    (hc : Continuous φ) (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ)
    {σ : UpperUnitriangularQuotient (Fin n) K → GL (Fin n) K} (hσ : ∀ q, Quotient.mk _ (σ q) = q)
    (g : GL (Fin (n + 1)) 𝔸[K]) (hsum : Summable fun q ↦ whittakerCoefficient ψ φ
      (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (σ q)) 0 * g)) :
    HasSum (fun q ↦ whittakerCoefficient ψ φ
      (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (σ q)) 0 * g)) (φ g) := by
  induction n with
  | zero =>
    have := uniqueOfSubsingleton (Quotient.mk _ 1 : UpperUnitriangularQuotient (Fin 0) K)
    have h := hasSum_unique fun q ↦ whittakerCoefficient ψ φ
      (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (σ q)) 0 * g)
    rwa [Subsingleton.elim (GeneralLinearGroup.map _ _) 1, leftCornerGL_one_zero, one_mul,
      congrFun (whittakerCoefficient_fin_one ψ φ) g] at h
  | succ n ih =>
    have hcol := apply_leftCornerGL_one_map_mul hφ.upperUnitriangularGroupMap_mul
    choose s hs using fun ξ : {ξ : Fin (n + 1) → K // ξ ≠ 0} ↦
      exists_row_eq_of_ne_zero ξ.property (Fin.last n)
    set e := UpperUnitriangularQuotient.lastRowEquiv s hs
    let t (ξ) : GL (Fin (n + 2)) 𝔸[K] :=
      leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (s ξ)) 0
    -- the terms of the series for `φ`, indexed by the last row and the remaining coset
    have he (p : UpperUnitriangularQuotient (Fin n) K) (ξ) :
        whittakerCoefficient ψ φ
            (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K]) (σ (e (p, ξ)))) 0 * g) =
          whittakerCoefficient ψ φ (leftCornerGL (leftCornerGL
            (GeneralLinearGroup.map (algebraMap K 𝔸[K]) p.out) 0) 0 * (t ξ * g)) :=
      whittakerCoefficient_leftCornerGL_map_zero_mul_eq_of_mk_eq_lastRowEquiv hK
        hφ.upperUnitriangularGroupMap_mul hs (hσ (e (p, ξ))) g
    have hinner (ξ) : HasSum (fun p : UpperUnitriangularQuotient (Fin n) K ↦
        whittakerCoefficient ψ φ (leftCornerGL (GeneralLinearGroup.map (algebraMap K 𝔸[K])
          (σ (e (p, ξ)))) 0 * g)) (lastColumnCoefficient ψ φ (t ξ * g)) := by
      have h := ih (φ := fun h ↦ lastColumnCoefficient ψ φ (leftCornerGL h 0 * (t ξ * g)))
        ((continuous_lastColumnCoefficient hψ hK hc hcol).comp
          ((continuous_id.leftCornerGL continuous_const).mul continuous_const))
        (isLeftMirabolicInvariant_lastColumnCoefficient_leftCornerGL_zero_mul hK hφ _)
        (hasVanishingConstantTerms_lastColumnCoefficient_leftCornerGL_zero_mul hψ hK hc
          hφ.upperUnitriangularGroupMap_mul hcusp _) (σ := Quotient.out)
      simp only [← whittakerCoefficient_leftCornerGL_zero_mul hψ hK hc hcol] at h
      simp only [he]
      simpa using h Quotient.out_eq 1 (by
        simpa [Function.comp_def, he] using
          hsum.comp_injective (e.injective.comp (Prod.mk_left_injective ξ)))
    have htot := (e.summable_iff.2 hsum).hasSum
    have hs1 := ((Equiv.prodComm _ _).hasSum_iff.2 htot).prod_fiberwise hinner
    have := hasSum_lastColumnCoefficient hψ h1 hK hc hφ hcusp hs g hs1.summable
    rw [this.unique hs1]
    exact e.hasSum_iff.1 htot

end TauCeti.GlobalNumberFields
