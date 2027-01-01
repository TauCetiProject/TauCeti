/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Basic

/-!
# The logarithm of the absolute values of the characters

Let `G = Spec H` be an affine group over `k`, let `A` be a commutative `k`-algebra, and let
`ν : Aˣ → ℝ_{>0}` be a homomorphism, such as the norm of a normed field or the idele norm. A point
`x ∈ G(A)` has a logarithm in the real vector space `a_G = Hom_ℤ(X*_k(G), ℝ)`, namely
```
⟨log x, χ⟩ = log ν(χ(x)).
```
This is a homomorphism `G(A) → a_G`. It is natural in `G`, and it is continuous when `ν` is
continuous and the characters of `G` are finitely generated. For the idele norm it is the
Harish-Chandra map `TauCeti.AdelicPoints.harishChandra`, and for the norm of a normed field it is
`TauCeti.RealCharacterSpace.logNorm`.

## Main declarations

* `TauCeti.RealCharacterSpace.logHom`: the homomorphism `G(A) → a_G`.
* `TauCeti.RealCharacterSpace.logHom_eq_one_iff`: its kernel.
* `TauCeti.RealCharacterSpace.logHom_mapDomain`: it is natural in `G`. In particular it is trivial
  on the image of a homomorphism `G → G'` along which all characters of `G'` become trivial
  (`TauCeti.RealCharacterSpace.logHom_mapDomain_eq_one`).
* `TauCeti.RealCharacterSpace.continuous_logHom`: it is continuous.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, p. 16.
-/

public section

noncomputable section

open WithConv
open scoped NNReal

namespace TauCeti.RealCharacterSpace

variable {k A : Type*} (H : Type*) [CommSemiring k] [Semiring H] [HopfAlgebra k H]
  [CommSemiring A] [Algebra k A] (ν : Aˣ →* ℝ≥0ˣ)

/-- The **logarithm** `G(A) → a_G` attached to a homomorphism `ν : Aˣ → ℝ_{>0}`, defined by
`⟨log x, χ⟩ = log ν(χ(x))` for every character `χ` of `G = Spec H`. As `a_G` is written
additively, it is a homomorphism to `Multiplicative a_G`. -/
def logHom : WithConv (H →ₐ[k] A) →* Multiplicative (RealCharacterSpace k H) where
  toFun x := .ofAdd <| mk (fun χ ↦ Real.log (ν (χ.characterValue A x) : ℝ≥0)) fun χ ψ ↦ by
    rw [GroupLike.characterValue_mul, map_mul, NNReal.log_units_mul]
  map_one' := congrArg Multiplicative.ofAdd (ext fun χ ↦ by simp)
  map_mul' x y := congrArg Multiplicative.ofAdd <| ext fun χ ↦ by
    simp only [mk_apply, toAdd_ofAdd, add_apply, map_mul, NNReal.log_units_mul]

variable {H}

/-- `⟨log x, χ⟩ = log ν(χ(x))`. -/
@[simp]
theorem logHom_apply (x : WithConv (H →ₐ[k] A)) (χ : GroupLike k H) :
    (logHom H ν x).toAdd χ = Real.log (ν (χ.characterValue A x) : ℝ≥0) :=
  mk_apply _ _ χ

/-- The logarithm of a point `x` vanishes exactly when `ν(χ(x)) = 1` for every character `χ`. -/
theorem logHom_eq_one_iff {x : WithConv (H →ₐ[k] A)} :
    logHom H ν x = 1 ↔ ∀ χ : GroupLike k H, ν (χ.characterValue A x) = 1 := by
  rw [← toAdd_eq_zero]
  refine ⟨fun h χ ↦ ?_, fun h ↦ ext fun χ ↦ by simp [h χ]⟩
  refine Units.ext <| NNReal.coe_injective <| Real.eq_one_of_pos_of_log_eq_zero
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))) ?_
  rw [← logHom_apply, h, zero_apply]

/-- **Naturality of the logarithm.** For a homomorphism `G → G'` with coordinate map
`φ : H' → H`, the logarithm of the image of `x` is the image under `a(φ)` of the logarithm of
`x`. -/
theorem logHom_mapDomain {H' : Type*} [Semiring H'] [HopfAlgebra k H'] (φ : H' →ₐc[k] H)
    (x : WithConv (H →ₐ[k] A)) :
    logHom H' ν (φ.mapDomain x) = .ofAdd (map φ (logHom H ν x).toAdd) := by
  apply Multiplicative.toAdd.injective
  ext χ'
  rw [toAdd_ofAdd, map_apply, logHom_apply, logHom_apply, GroupLike.characterValue_mapDomain]

/-- The logarithm of `G'` is trivial on the image of a homomorphism `G → G'` along which every
character of `G'` pulls back to the trivial character. -/
theorem logHom_mapDomain_eq_one {H' : Type*} [Semiring H'] [HopfAlgebra k H'] {φ : H' →ₐc[k] H}
    (hφ : ∀ χ, φ.mapGroupLike χ = 1) (x : WithConv (H →ₐ[k] A)) :
    logHom H' ν (φ.mapDomain x) = 1 := by
  rw [logHom_mapDomain, ofAdd_eq_one]
  ext χ
  rw [map_apply, hφ, apply_one, zero_apply]

open TauCeti.PointTopology in
variable (H) {ν} in
/-- The logarithm is continuous when `ν` is continuous and the characters of `G` are finitely
generated. -/
@[fun_prop]
theorem continuous_logHom [TopologicalSpace A] [Group.FG (GroupLike k H)] (hν : Continuous ν) :
    Continuous (logHom H ν : WithConv (H →ₐ[k] A) →* _) := by
  refine continuous_ofAdd.comp (f := fun x ↦ (logHom H ν x).toAdd) (continuous_iff.2 fun χ ↦ ?_)
  simp only [logHom_apply]
  exact (NNReal.continuous_coe.comp <| Units.continuous_val.comp <|
    hν.comp χ.continuous_characterValue).log fun x ↦ by simp

end TauCeti.RealCharacterSpace
