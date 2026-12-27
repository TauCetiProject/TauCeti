/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace.Log.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.NNRealUnits
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
import TauCeti.Analysis.SpecialFunctions.Log.Basic

/-!
# Points of a diagonalizable group with prescribed positive character values

Let `G = Spec H` be a diagonalizable group over an integral domain `k`: the coordinate ring `H` is
spanned by the characters of `G`. Let `A` be a commutative `k`-algebra and `ι : ℝ_{>0} → Aˣ` a
homomorphism. For `a` in `a_G = Hom_ℤ(X*_k(G), ℝ)` there is a unique point `exp a` of `G(A)` with
```
χ (exp a) = ι (exp ⟨a, χ⟩)
```
for every character `χ`. This defines a homomorphism `a_G → G(A)`,
`TauCeti.RealCharacterSpace.expHom`. When `ι` is injective its values are exactly the points at
which every character takes a value in the image of `ι`. It is the companion of
`TauCeti.RealCharacterSpace.logHom`. For the inclusion of the positive real numbers in a normed
field over `ℝ`, the homomorphism is `TauCeti.RealCharacterSpace.expPoint`.

## Main declarations

* `TauCeti.RealCharacterSpace.expHom`: the homomorphism `a_G → G(A)`.
* `TauCeti.RealCharacterSpace.expHom_injective`: it is injective when `ι` is.
* `TauCeti.RealCharacterSpace.mem_range_expHom_iff`: its image.
* `TauCeti.RealCharacterSpace.logHom_expHom`: its composite with a logarithm.
* `TauCeti.RealCharacterSpace.mapDomain_expHom`: it is natural in `G`.
* `TauCeti.RealCharacterSpace.continuous_expHom`: it is continuous.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3.
-/

public section

noncomputable section

open Set WithConv
open scoped NNReal

namespace TauCeti.RealCharacterSpace

variable {k H A : Type*} [CommRing k] [NoZeroDivisors k] [Semiring H] [HopfAlgebra k H]
  [Module.IsTorsionFree k H] [CommSemiring A] [Algebra k A]

/-- The characters `χ ↦ ι (exp ⟨a, χ⟩)` of the group of characters of `G`, for `a ∈ a_G`. -/
private def expHomChar (ι : ℝ≥0ˣ →* Aˣ) :
    Multiplicative (RealCharacterSpace k H) →* (GroupLike k H →* Aˣ) where
  toFun a :=
    { toFun χ := ι (NNReal.expUnits (.ofAdd (a.toAdd χ)))
      map_one' := by rw [apply_one, ofAdd_zero, map_one, map_one]
      map_mul' χ ψ := by rw [apply_mul, ofAdd_add, map_mul, map_mul] }
  map_one' := MonoidHom.ext fun χ ↦ by
    rw [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_one, zero_apply, ofAdd_zero, map_one, map_one,
      one_apply]
  map_mul' a b := MonoidHom.ext fun χ ↦ by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_mul, add_apply, ofAdd_add, map_mul,
      mul_apply]

/-- The homomorphism `a_G → G(A)` attached to a homomorphism `ι : ℝ_{>0} → Aˣ`, for a diagonalizable
group `G = Spec H`: it sends `a` to the point with `χ (exp a) = ι (exp ⟨a, χ⟩)` for every character
`χ`. -/
def expHom (hH : Submodule.span k (range (GroupLike.val (R := k) (A := H))) = ⊤)
    (ι : ℝ≥0ˣ →* Aˣ) : Multiplicative (RealCharacterSpace k H) →* WithConv (H →ₐ[k] A) :=
  (BialgHom.mapDomain (BialgHom.ofClass (GroupLike.evaluationBialgEquiv k H hH).symm)).comp
    (DiagonalizableGroup.pointsMulEquiv.symm.toMonoidHom.comp (expHomChar ι))

variable (hH : Submodule.span k (range (GroupLike.val (R := k) (A := H))) = ⊤) (ι : ℝ≥0ˣ →* Aˣ)

/-- `χ (exp a) = ι (exp ⟨a, χ⟩)`. -/
@[simp]
theorem characterValue_expHom (a : Multiplicative (RealCharacterSpace k H)) (χ : GroupLike k H) :
    χ.characterValue A (expHom hH ι a) = ι (NNReal.expUnits (.ofAdd (a.toAdd χ))) :=
  Units.ext <| by simp [expHom, expHomChar]

variable {ι} in
/-- When `ι` is injective, the homomorphism `a_G → G(A)` is injective: the values of the characters
at `exp a` determine `a`. -/
theorem expHom_injective (hι : Function.Injective ι) : Function.Injective (expHom hH ι) := by
  refine fun a b h ↦ Multiplicative.toAdd.injective (ext fun χ ↦ ?_)
  have hχ := congrArg (χ.characterValue A) h
  rw [characterValue_expHom, characterValue_expHom] at hχ
  exact Multiplicative.ofAdd.injective (NNReal.expUnits.injective (hι hχ))

variable {ι} in
/-- When `ι` is injective, the points `exp a` are exactly the points at which every character takes
a value in the image of `ι`. -/
theorem mem_range_expHom_iff (hι : Function.Injective ι) {x : WithConv (H →ₐ[k] A)} :
    x ∈ (expHom hH ι).range ↔ ∀ χ : GroupLike k H, χ.characterValue A x ∈ ι.range := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨a, rfl⟩ χ
    exact ⟨_, (characterValue_expHom hH ι a χ).symm⟩
  choose t ht using h
  have hmul (χ ψ : GroupLike k H) : t (χ * ψ) = t χ * t ψ := hι <| by
    rw [map_mul, ht, ht, ht, GroupLike.characterValue_mul]
  let a : RealCharacterSpace k H := mk (fun χ ↦ Real.log (t χ : ℝ≥0)) fun χ ψ ↦ by
    rw [hmul, NNReal.log_units_mul]
  refine ⟨.ofAdd a, WithConv.ofConv_injective <| AlgHom.ext_of_span_groupLike hH fun χ ↦ ?_⟩
  rw [← GroupLike.val_characterValue, ← GroupLike.val_characterValue, characterValue_expHom,
    toAdd_ofAdd, mk_apply, ← NNReal.expUnits_symm_apply, ContinuousMulEquiv.apply_symm_apply, ht]

/-- If the homomorphism `ν` multiplies logarithms by `d` along `ι`, then the logarithm attached to
`ν` sends `exp a` to `d • a`. -/
theorem logHom_expHom {ν : Aˣ →* ℝ≥0ˣ} {d : ℝ}
    (hd : ∀ t : ℝ≥0ˣ, Real.log (ν (ι t) : ℝ≥0) = d * Real.log (t : ℝ≥0))
    (a : Multiplicative (RealCharacterSpace k H)) :
    logHom H ν (expHom hH ι a) = .ofAdd (d • a.toAdd) := by
  apply Multiplicative.toAdd.injective
  ext χ
  rw [logHom_apply, characterValue_expHom, hd, NNReal.coe_expUnits, Real.log_exp, toAdd_ofAdd,
    toAdd_ofAdd, smul_apply]

/-- **Naturality of the exponential.** For a homomorphism `G → G'` of diagonalizable groups with
coordinate map `φ : H' → H`, the image of `exp a` is the exponential of the image of `a`. -/
theorem mapDomain_expHom {H' : Type*} [Semiring H'] [HopfAlgebra k H'] [Module.IsTorsionFree k H']
    (hH' : Submodule.span k (range (GroupLike.val (R := k) (A := H'))) = ⊤) (ι : ℝ≥0ˣ →* Aˣ)
    (φ : H' →ₐc[k] H) (a : Multiplicative (RealCharacterSpace k H)) :
    φ.mapDomain (expHom hH ι a) = expHom hH' ι (.ofAdd (map φ a.toAdd)) :=
  WithConv.ofConv_injective <| AlgHom.ext_of_span_groupLike hH' fun χ' ↦ by
    rw [← GroupLike.val_characterValue, ← GroupLike.val_characterValue,
      GroupLike.characterValue_mapDomain, characterValue_expHom, characterValue_expHom,
      toAdd_ofAdd, map_apply]

open TauCeti.PointTopology in
variable {ι} in
/-- The homomorphism `a_G → G(A)` attached to a continuous homomorphism `ι` is continuous. -/
@[fun_prop]
theorem continuous_expHom [TopologicalSpace A] [IsTopologicalSemiring A] (hι : Continuous ι) :
    Continuous (expHom hH ι) := by
  refine (continuous_withConv_iff_groupLike hH).2 fun χ ↦ ?_
  simp only [← GroupLike.val_characterValue, characterValue_expHom]
  exact Units.continuous_val.comp <| hι.comp <| NNReal.expUnits.continuous.comp <|
    continuous_ofAdd.comp ((continuous_apply χ).comp continuous_toAdd)

end TauCeti.RealCharacterSpace
