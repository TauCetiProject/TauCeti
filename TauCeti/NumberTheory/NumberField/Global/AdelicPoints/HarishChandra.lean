/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.RealCharacterSpace
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NormOne

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Topology.Instances.NNReal

/-!
# The Harish-Chandra map of an adelic group

Let `K` be a number field and `G = Spec H` an affine group scheme over `K`, given by a Hopf
algebra `H`, with group of rational characters `X*_K(G)`, the group-like elements of `H`. The
**Harish-Chandra map** is the homomorphism
```
H_G : G(𝔸_K) → a_G = Hom_ℤ(X*_K(G), ℝ),    ⟨H_G(x), χ⟩ = log ‖χ(x)‖,
```
where `χ(x) ∈ 𝔸_K^×` is the value of the character `χ` at the adelic point `x`
(`GroupLike.characterValue`) and `‖·‖` is the idele norm. Since `a_G` is written additively and
`G(𝔸_K)` multiplicatively, `H_G` takes values in `Multiplicative a_G`.

Its kernel is the norm-one subgroup `G(𝔸_K)^1` (`TauCeti.AdelicPoints.normOne`). So `H_G`
vanishes on the rational points, by the product formula, and on every compact subgroup. It is
natural: for a homomorphism `G → G'` with coordinate map `φ : H' → H`, the map `φ_𝔸` it induces
on adelic points (`BialgHom.mapDomain`) satisfies `H_{G'} ∘ φ_𝔸 = a(φ) ∘ H_G`, where
`a(φ) : a_G → a_{G'}` is `TauCeti.RealCharacterSpace.map`. When `X*_K(G)` is finitely generated,
`H_G` is continuous for the vector space topology of `a_G`. For the multiplicative group, whose
characters are the powers of the coordinate `T`, it is the logarithm of the idele norm, and it is
continuous.

## Main declarations

* `TauCeti.AdelicPoints.harishChandra`: the Harish-Chandra map `H_G`, with
  `TauCeti.AdelicPoints.harishChandra_apply`: `⟨H_G(x), χ⟩ = log ‖χ(x)‖`.
* `TauCeti.AdelicPoints.ker_harishChandra`: its kernel is the norm-one subgroup.
* `TauCeti.AdelicPoints.harishChandra_diagonal`,
  `TauCeti.AdelicPoints.harishChandra_eq_one_of_isCompact`: it vanishes on rational points and on
  compact subgroups.
* `TauCeti.AdelicPoints.harishChandra_mapDomain`: naturality, `H_{G'} ∘ φ_𝔸 = a(φ) ∘ H_G`.
* `TauCeti.AdelicPoints.continuous_harishChandra`: continuity, for finitely generated
  characters.
* `TauCeti.AdelicPoints.harishChandra_laurentPolynomial`: for `𝔾ₘ`, the pairing with the
  coordinate character is the logarithm of the idele norm.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, p. 16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped NNReal LaurentPolynomial

namespace TauCeti.AdelicPoints

open GlobalNumberFields

variable (K H : Type*) [Field K] [NumberField K] [Semiring H] [HopfAlgebra K H]

/-- The **Harish-Chandra map** `H_G : G(𝔸_K) → a_G` of `G = Spec H`, defined by
`⟨H_G(x), χ⟩ = log ‖χ(x)‖` for every rational character `χ`, where `‖·‖` is the idele norm. As
`a_G` is written additively, it is a homomorphism to `Multiplicative a_G`. -/
def harishChandra : AdelicPoints (𝓞 K) K H →* Multiplicative (RealCharacterSpace K H) where
  toFun x := .ofAdd <| RealCharacterSpace.mk
    (fun χ ↦ Real.log (ideleNorm (χ.characterValue (AdeleRing (𝓞 K) K) x) : ℝ≥0)) fun χ ψ ↦ by
      rw [GroupLike.characterValue_mul, map_mul, Units.val_mul, NNReal.coe_mul,
        Real.log_mul (NNReal.coe_ne_zero.2 (Units.ne_zero _))
          (NNReal.coe_ne_zero.2 (Units.ne_zero _))]
  map_one' := by
    refine congrArg Multiplicative.ofAdd (RealCharacterSpace.ext fun χ ↦ ?_)
    simp
  map_mul' x y := by
    refine congrArg Multiplicative.ofAdd (RealCharacterSpace.ext fun χ ↦ ?_)
    simpa using Real.log_mul (NNReal.coe_ne_zero.2 (ideleNorm (χ.characterValue _ x)).ne_zero)
      (NNReal.coe_ne_zero.2 (ideleNorm (χ.characterValue _ y)).ne_zero)

variable {K H}

/-- `⟨H_G(x), χ⟩ = log ‖χ(x)‖`. -/
@[simp]
theorem harishChandra_apply (x : AdelicPoints (𝓞 K) K H) (χ : GroupLike K H) :
    (harishChandra K H x).toAdd χ =
      Real.log (ideleNorm (χ.characterValue (AdeleRing (𝓞 K) K) x) : ℝ≥0) :=
  RealCharacterSpace.mk_apply _ _ χ

/-- An adelic point lies in the kernel of the Harish-Chandra map exactly when every rational
character has value of idele norm one there. -/
theorem harishChandra_eq_one_iff {x : AdelicPoints (𝓞 K) K H} :
    harishChandra K H x = 1 ↔ ∀ χ : GroupLike K H, ideleNorm (χ.characterValue _ x) = 1 := by
  rw [← toAdd_eq_zero]
  refine ⟨fun h χ ↦ ?_, fun h ↦ RealCharacterSpace.ext fun χ ↦ ?_⟩
  · refine Units.ext <| NNReal.coe_injective <| Real.eq_one_of_pos_of_log_eq_zero
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))) ?_
    rw [← harishChandra_apply, h, RealCharacterSpace.zero_apply]
  · rw [harishChandra_apply, h χ, RealCharacterSpace.zero_apply]
    simp

variable (K H) in
/-- **The kernel of the Harish-Chandra map is the norm-one subgroup** `G(𝔸_K)^1`. -/
theorem ker_harishChandra : (harishChandra K H).ker = normOne K H := by
  ext x
  rw [MonoidHom.mem_ker, harishChandra_eq_one_iff, mem_normOne_iff]

/-- **The Harish-Chandra map vanishes on rational points**, by the product formula. -/
@[simp]
theorem harishChandra_diagonal (g : WithConv (H →ₐ[K] K)) :
    harishChandra K H (diagonal (𝓞 K) K H g) = 1 := by
  rw [← MonoidHom.mem_ker, ker_harishChandra]
  exact diagonal_mem_normOne g

/-- **The Harish-Chandra map vanishes on compact subgroups.** -/
theorem harishChandra_eq_one_of_isCompact {U : Subgroup (AdelicPoints (𝓞 K) K H)}
    (hU : IsCompact (U : Set (AdelicPoints (𝓞 K) K H))) {x : AdelicPoints (𝓞 K) K H}
    (hx : x ∈ U) : harishChandra K H x = 1 := by
  rw [← MonoidHom.mem_ker, ker_harishChandra]
  exact le_normOne_of_isCompact hU hx

/-- **Naturality of the Harish-Chandra map.** For a homomorphism `G → G'` with coordinate map
`φ : H' → H`, the induced map `φ_𝔸` on adelic points satisfies `H_{G'} ∘ φ_𝔸 = a(φ) ∘ H_G`. -/
theorem harishChandra_mapDomain {H' : Type*} [Semiring H'] [HopfAlgebra K H']
    (φ : H' →ₐc[K] H) (x : AdelicPoints (𝓞 K) K H) :
    harishChandra K H' (φ.mapDomain x) =
      .ofAdd (RealCharacterSpace.map φ (harishChandra K H x).toAdd) := by
  have hχ' (χ' : GroupLike K H') : χ'.characterValue (AdeleRing (𝓞 K) K) (φ.mapDomain x) =
      (φ.mapGroupLike χ').characterValue _ x :=
    Units.ext <| by simp
  apply Multiplicative.toAdd.injective
  ext χ'
  rw [toAdd_ofAdd, RealCharacterSpace.map_apply, harishChandra_apply, harishChandra_apply, hχ']

variable (K H) in
/-- **Continuity of the Harish-Chandra map.** When the rational characters of `G` are finitely
generated, `H_G` is continuous for the vector space topology of `a_G`. -/
@[fun_prop]
theorem continuous_harishChandra [Group.FG (GroupLike K H)] : Continuous (harishChandra K H) := by
  have h (χ : GroupLike K H) : Continuous fun x ↦ (harishChandra K H x).toAdd χ := by
    simp only [harishChandra_apply]
    refine Real.continuousOn_log.comp_continuous ?_ fun x ↦ NNReal.coe_ne_zero.2 (Units.ne_zero _)
    exact NNReal.continuous_coe.comp <| Units.continuous_val.comp <|
      continuous_ideleNorm.comp χ.continuous_characterValue
  exact continuous_ofAdd.comp (f := fun x ↦ (harishChandra K H x).toAdd)
    (RealCharacterSpace.continuous_iff.2 h)

/-- **The Harish-Chandra map of `𝔾ₘ`.** For the multiplicative group, whose adelic points are the
ideles through `TauCeti.MultiplicativeGroup.pointsMulEquiv`, the pairing of `H_G(x)` with the
coordinate character `T` is the logarithm of the idele norm of `x`. -/
theorem harishChandra_laurentPolynomial (x : AdelicPoints (𝓞 K) K K[T;T⁻¹]) :
    (harishChandra K K[T;T⁻¹] x).toAdd (MultiplicativeGroup.groupLikeT K) =
      Real.log (ideleNorm (MultiplicativeGroup.pointsMulEquiv x) : ℝ≥0) := by
  rw [harishChandra_apply, MultiplicativeGroup.characterValue_groupLikeT]

end TauCeti.AdelicPoints
