/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.SkewHopfPairing.Compatible
public import TauCeti.Algebra.HopfAlgebra.Frobenius
public import TauCeti.Algebra.HopfAlgebra.SkewHopfPairing.Double.RMatrix

/-!
# The Drinfeld double of a finite-dimensional Hopf algebra

Evaluation is a skew-Hopf pairing of a finite-dimensional Hopf algebra `H` over a field with the
co-opposite `H*ᶜᵒᵖ` of its dual (`TauCeti.SkewHopfPairing.eval`). The double of this pairing is the
Drinfeld double `D(H)`. It is a Hopf algebra on the coalgebra `H ⊗ H*ᶜᵒᵖ`, it contains `H` and
`H*ᶜᵒᵖ` as Hopf subalgebras, and it is quasitriangular with R-matrix `Σ eᵢ ⊗ eⁱ`.

The Hopf structure, the inclusions `includeA` of `H` and `includeB` of `H*ᶜᵒᵖ`, and the universal
property `liftEquiv` are those of `TauCeti.SkewHopfPairing.Double`. By
`TauCeti.SkewHopfPairing.isCompatible_eval_iff`, a pair of algebra maps out of `H` and `H*ᶜᵒᵖ`
extends to `D(H)` exactly when it satisfies the exchange rule stated there. This file computes that
rule and the product in `D(H)` itself.

## Main definitions

* `TauCeti.DrinfeldDouble`: the Drinfeld double `D(H)`.
* `TauCeti.DrinfeldDouble.rMatrix`: the canonical R-matrix of `D(H)`.

## Main results

* `Coalgebra.Repr.drinfeldDouble_includeB_mul_includeA`: the exchange rule
  `f h = Σ h₂ f(h₃ · S⁻¹(h₁))` in `D(H)`.
* `Coalgebra.Repr.drinfeldDouble_pure_mul_pure`: the product
  `(a ⊗ p)(h ⊗ q) = Σ a h₂ ⊗ p(h₃ · S⁻¹(h₁)) q` of `D(H)`.
* `TauCeti.DrinfeldDouble.finrank_eq`: `dim D(H) = (dim H)²`.
* `TauCeti.DrinfeldDouble.coe_rMatrix_R`: the R-matrix is the image of the canonical element.
* `Module.Basis.drinfeldDouble_rMatrix_R_eq_sum`: the R-matrix is `Σ eᵢ ⊗ eⁱ` in any basis.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, §7.14.
* C. Kassel, *Quantum Groups*, Chapter IX.
-/

public noncomputable section

open scoped TensorProduct Coalgebra
open Coalgebra WithConv

namespace TauCeti

/-! ### The double -/

open SkewHopfPairing SkewHopfPairing.Double

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- The Drinfeld double `D(H)` of a finite-dimensional Hopf algebra `H` over a field: the double of
the evaluation pairing of `H` with `H*ᶜᵒᵖ`. It is a Hopf algebra with underlying coalgebra
`H ⊗ H*ᶜᵒᵖ`, in which `f h = Σ h₂ f(h₃ · S⁻¹(h₁))` for `h` in `H` and `f` in `H*`
(`Coalgebra.Repr.drinfeldDouble_includeB_mul_includeA`). -/
abbrev DrinfeldDouble : Type _ :=
  Double (R := k) (A := H) (B := Coop (ConvolutionDual k H)) (eval k H)

namespace DrinfeldDouble

variable {k H}

/-- The exchange rule of the Drinfeld double: `f h = Σ h₂ f(h₃ · S⁻¹(h₁))` for `h` in `H` and `f` in
`H*`. -/
theorem _root_.Coalgebra.Repr.drinfeldDouble_includeB_mul_includeA {h : H} {ι : Type*}
    (r : Repr k h ι) {κ : ι → Type*} (s : ∀ i, Repr k (r.right i) (κ i)) (f : ConvolutionDual k H) :
    (includeB (Coop.mk f) * includeA h : DrinfeldDouble k H) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        (includeA ((s i).left j) : DrinfeldDouble k H) *
          (includeB (Coop.mk (toConv (f.ofConv ∘ₗ LinearMap.mulLeft k ((s i).right j) ∘ₗ
            LinearMap.mulRight k (HopfAlgebra.inverseAntipode (antipode_bijective k H)
              (r.left i))))) : DrinfeldDouble k H) := by
  exact isCompatible_includeA_includeB.eval_mul_eq_sum (antipode_bijective k H) r s f

/-- The product of the Drinfeld double in coordinates:
`(a ⊗ p)(h ⊗ q) = Σ a h₂ ⊗ p(h₃ · S⁻¹(h₁)) q` for `a`, `h` in `H` and `p`, `q` in `H*`. This is
(7.47) of Etingof, Gelaki, Nikshych and Ostrik. -/
theorem _root_.Coalgebra.Repr.drinfeldDouble_pure_mul_pure {h : H} {ι : Type*}
    (r : Repr k h ι) {κ : ι → Type*} (s : ∀ i, Repr k (r.right i) (κ i)) (a : H)
    (p q : ConvolutionDual k H) :
    (pure a (Coop.mk p) * pure h (Coop.mk q) : DrinfeldDouble k H) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index,
        (pure (a * (s i).left j) (Coop.mk (toConv (p.ofConv ∘ₗ
          LinearMap.mulLeft k ((s i).right j) ∘ₗ LinearMap.mulRight k
            (HopfAlgebra.inverseAntipode (antipode_bijective k H) (r.left i))) * q)) :
              DrinfeldDouble k H) := by
  simp only [← includeA_mul_includeB, Coop.mk_mul, map_mul]
  rw [mul_assoc, ← mul_assoc (includeB _), r.drinfeldDouble_includeB_mul_includeA s]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

variable (k H) in
/-- The dimension of the Drinfeld double of `H` is `(dim H)²`. It has high priority as a simp lemma
because `TauCeti.SkewHopfPairing.Double.finrank_eq` also applies to its left side. -/
@[simp high]
theorem finrank_eq : Module.finrank k (DrinfeldDouble k H) = Module.finrank k H ^ 2 := by
  have h : Module.finrank k (Coop (ConvolutionDual k H)) = Module.finrank k H :=
    ((Coop.linearEquiv k _).trans (WithConv.linearEquiv k _)).finrank_eq.trans
      Subspace.dual_finrank_eq
  rw [Double.finrank_eq, h, sq]

variable (k H) in
/-- The canonical R-matrix `Σ eᵢ ⊗ eⁱ` of the Drinfeld double, for any basis `eᵢ` of `H`. -/
def rMatrix : RMatrix k (DrinfeldDouble k H) :=
  IsCanonicalElement.rMatrix (R := k) (A := H) (B := Coop (ConvolutionDual k H))
    (isCanonicalElement_eval k H)

/-- The canonical R-matrix of the Drinfeld double is the image of the canonical element of the
evaluation pairing. -/
@[simp]
theorem coe_rMatrix_R : ((rMatrix k H).R : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H) =
    Algebra.TensorProduct.map includeA includeB (evalTensor k H) :=
  IsCanonicalElement.coe_rMatrix_R _

/-- The inverse of the canonical R-matrix of the Drinfeld double is the image of `(S ⊗ id) c`, for
`c` the canonical element of the evaluation pairing. -/
@[simp]
theorem coe_rMatrix_R_inv : (↑(rMatrix k H).R⁻¹ : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H) =
    Algebra.TensorProduct.map includeA includeB
      (TensorProduct.map (HopfAlgebra.antipode k) .id (evalTensor k H)) :=
  IsCanonicalElement.coe_rMatrix_R_inv _

/-- In a basis `eᵢ` of `H`, the canonical R-matrix of the Drinfeld double is `Σ eᵢ ⊗ eⁱ`. -/
theorem _root_.Module.Basis.drinfeldDouble_rMatrix_R_eq_sum {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k H) :
    ((rMatrix k H).R : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H) =
      ∑ i, includeA (b i) ⊗ₜ[k] includeB (Coop.mk (toConv (b.coord i))) := by
  simp [b.evalTensor_eq_sum, map_sum]

/-- In a basis `eᵢ` of `H`, the inverse of the canonical R-matrix of the Drinfeld double is
`Σ S(eᵢ) ⊗ eⁱ`. -/
theorem _root_.Module.Basis.drinfeldDouble_rMatrix_R_inv_eq_sum {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k H) :
    (↑(rMatrix k H).R⁻¹ : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H) =
      ∑ i, includeA (HopfAlgebra.antipode k (b i)) ⊗ₜ[k]
        includeB (Coop.mk (toConv (b.coord i))) := by
  simp [b.evalTensor_eq_sum, map_sum]

end DrinfeldDouble

end TauCeti
