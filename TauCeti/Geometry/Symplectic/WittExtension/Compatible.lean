/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.LinearAlgebra.SesquilinearForm.SymplecticNormal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# An explicit extension from an isotropic subspace, by a tamed complex structure

Let `ω` be a symplectic form on a real vector space `V`, let `J` be a complex structure tamed by
`ω`, and write `g(u, v) = ω(u, J v)` for the associated bilinear form. Let `ι : E → V` be an
injective linear map from a finite-dimensional space whose image `W` is isotropic,
`ω(ι a, ι b) = 0`. This file splits `V` explicitly along `W`, by formulas built only from `ω`,
`J`, `ι` and the inverse of the Gram map of `g` along `ι`, and uses the splitting to write down
the linear extension of Witt's theorem with prescribed tangent and symplectic normal data.

**The splitting.** The Gram map `a ↦ (b ↦ g(ι b, ι a))` is a linear isomorphism
`E ≃ Dual E` (`TauCeti.SymplecticForm.Tames.gramEquiv`), since `g(v, v) > 0` for `v ≠ 0`.
Composing its inverse with `v ↦ (b ↦ g(ι b, v))` gives the coefficient map
`τ : V → E` of the projection onto `W` which is orthogonal for `g`
(`TauCeti.SymplecticForm.Tames.projCoeff`): `g(ι b, ι (τ v)) = g(ι b, v)` for all `b`. The
**normal part** (`TauCeti.SymplecticForm.Tames.normalPart`)

`ν v = v - ι (τ v) + J (ι (τ (J v)))`

removes the components of `v` along `W` and along `J W`, so that every vector decomposes as
`v = ι (τ v) - J (ι (τ (J v))) + ν v`. The normal part is `ω`-orthogonal to `W`, and when `ω` is
compatible with `J` also to `J W`. On the `ω`-orthogonal `W^ω` it differs from the identity by a
vector of `W`, so `[u] ↦ ν u` is a well-defined section of the quotient map
`W^ω → W^ω ⧸ W` onto the symplectic normal space (`LinearMap.SymplecticNormal`)
(`TauCeti.SymplecticForm.Tames.normalLift`): it is isometric for the induced form, and its values
are orthogonal to `W` and, for compatible `J`, to `J W`.

**The extension.** Let `(V', ω', J', ι')` be a second set of such data, `f : E ≃ E'` a linear
isomorphism, `c` a real number and `S` a linear map of symplectic normal spaces with
`ω'(S x, S y) = c ω(x, y)` for the induced forms. The **isotropic extension**
(`TauCeti.SymplecticForm.Tames.isotropicExtension`) is the linear map `A : V → V'` given on the
three summands by

* `A (ι a) = ι' (f a)`;
* `A (J (ι a)) = J' (ι' (M a))`, where `M` is the unique linear map with
  `g'(ι' (f b), ι' (M a)) = c g(ι b, ι a)` (`TauCeti.SymplecticForm.Tames.gramTransport`);
* `A (ν v) = ν' (S [ν v])`, the section of `W'^ω → W'^ω ⧸ W'` applied to `S`.

It maps `W^ω` into `W'^ω` and induces `S` on symplectic normal spaces
(`TauCeti.SymplecticForm.Tames.mk_isotropicExtension`), and it is a linear isomorphism when
`c ≠ 0` and `S` is bijective (`TauCeti.SymplecticForm.Tames.bijective_isotropicExtension`). For
compatible complex structures, `A` multiplies the symplectic forms by `c`,
`ω'(A u, A v) = c ω(u, v)` (`TauCeti.SymplecticForm.Compatible.apply_isotropicExtension`). The
existence of such an extension is Witt's theorem with prescribed normal data
(`LinearMap.IsAlt.exists_linearEquiv_extend_symplecticNormal`); the point here is the formula.
Here `A` is an explicit composite of `ω`, `J`, `ι`, `ι'`, `f`, `S` and the inverses of the Gram
maps.
This is the form needed to choose the extension consistently along an isotropic submanifold, where
these data vary with the base point; an extension chosen pointwise by Witt's theorem is not
controlled from one point to the next.

## Main definitions

* `TauCeti.SymplecticForm.Tames.gramEquiv`: the Gram isomorphism `E ≃ Dual E` of `g` along `ι`.
* `TauCeti.SymplecticForm.Tames.projCoeff`: the coefficient map of the `g`-orthogonal projection
  onto the image of `ι`.
* `TauCeti.SymplecticForm.Tames.normalPart`: the component of a vector orthogonal to `W` and
  `J W`.
* `TauCeti.SymplecticForm.Tames.normalLift`: the section `W^ω ⧸ W → W^ω`, `[u] ↦ ν u`.
* `TauCeti.SymplecticForm.Tames.gramTransport`: the map `M : E → E'` prescribing `A` on `J W`.
* `TauCeti.SymplecticForm.Tames.isotropicExtension`: the extension `A : V → V'` of the tangent
  map `f` and the normal map `S`.

## Main results

* `TauCeti.SymplecticForm.finrank_symplecticNormal_range_add_two_mul_finrank`: for an injective
  `ι` with isotropic image `W`, `dim (W^ω ⧸ W) + 2 dim E = dim V`.
* `TauCeti.SymplecticForm.Tames.sub_add_normalPart_eq_self`: the decomposition
  `ι (τ v) - J (ι (τ (J v))) + ν v = v`.
* `TauCeti.SymplecticForm.Tames.mk_normalLift`, `TauCeti.SymplecticForm.Tames.apply_normalLift`:
  `[u] ↦ ν u` is an isometric section of `W^ω → W^ω ⧸ W`.
* `TauCeti.SymplecticForm.Compatible.apply_isotropicExtension`: `ω'(A u, A v) = c ω(u, v)`.
* `TauCeti.SymplecticForm.Tames.mk_isotropicExtension`: `A` induces `S` on symplectic normal
  spaces.
* `TauCeti.SymplecticForm.Tames.bijective_isotropicExtension`: `A` is bijective when `c ≠ 0` and
  `S` is.

## References

* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the splitting `W ⊕ J W ⊕ (W ⊕ J W)^ω` along an isotropic subspace).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.4 (the analogous splitting for isotropic submanifolds of symplectic manifolds).
-/

public section

noncomputable section

open Module Function

namespace TauCeti.SymplecticForm

variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V} {ι : E →ₗ[ℝ] V}

/-- For an injective `ι : E → V` with isotropic image `W`, the symplectic normal space has
dimension `dim V - 2 dim E`: `dim (W^ω ⧸ W) + 2 dim E = dim V`. -/
theorem finrank_symplecticNormal_range_add_two_mul_finrank [FiniteDimensional ℝ V]
    (hι : Injective ι) (hιω : ∀ a b, ω (ι a) (ι b) = 0) :
    finrank ℝ (LinearMap.SymplecticNormal ω.toBilinForm (LinearMap.range ι)) + 2 * finrank ℝ E =
      finrank ℝ V := by
  rw [← LinearMap.finrank_range_of_inj hι]
  exact LinearMap.finrank_symplecticNormal_add_two_mul_finrank
    (LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1 ω.separatingLeft))
    (Module.finrank_self ℝ) (by
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_orthogonalBilin_range.2 fun a ↦ hιω a b)

namespace Tames

/-! ### The Gram map and the orthogonal projection onto the image -/

section Projection

variable [FiniteDimensional ℝ E] (hJ : ω.Tames J) (hι : Injective ι)
include hJ hι

omit [FiniteDimensional ℝ E] in
/-- The Gram map `a ↦ (b ↦ ω(ι b, J (ι a)))` is injective, since `ω(v, J v) > 0` for `v ≠ 0`. -/
private theorem injective_gram :
    Injective ((ω.associatedBilinForm J).compl₁₂ ι ι).flip := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  by_contra hne
  exact (hJ (ι a) ((map_ne_zero_iff ι hι).2 hne)).ne' (by simpa using LinearMap.congr_fun ha a)

/-- The **Gram isomorphism** `E ≃ Dual E` of the bilinear form `g(u, v) = ω(u, J v)` along an
injective linear map `ι : E → V`: it sends `a` to `b ↦ g(ι b, ι a)`. It is invertible because a
tamed `J` makes `g(v, v)` positive for `v ≠ 0`. -/
def gramEquiv : E ≃ₗ[ℝ] Module.Dual ℝ E :=
  LinearMap.linearEquivOfInjective _ (injective_gram hJ hι) Subspace.dual_finrank_eq.symm

@[simp]
theorem gramEquiv_apply (a b : E) : hJ.gramEquiv hι a b = ω (ι b) (J (ι a)) := by
  simp [gramEquiv, LinearMap.linearEquivOfInjective_apply]

/-- The coefficient map `τ : V → E` of the projection onto the image of `ι` which is orthogonal for
`g(u, v) = ω(u, J v)`: `τ v` is the unique `a` with `g(ι b, ι a) = g(ι b, v)` for all `b`
(`TauCeti.SymplecticForm.Tames.projCoeff_eq_iff`). -/
def projCoeff : V →ₗ[ℝ] E :=
  (hJ.gramEquiv hι).symm.toLinearMap ∘ₗ ((ω.associatedBilinForm J).compl₁₂ ι LinearMap.id).flip

theorem projCoeff_apply (v : V) :
    hJ.projCoeff hι v =
      (hJ.gramEquiv hι).symm (((ω.associatedBilinForm J).compl₁₂ ι LinearMap.id).flip v) :=
  (rfl)

/-- The Gram isomorphism sends `τ v` to the functional `b ↦ g(ι b, v)`. -/
theorem gramEquiv_projCoeff (v : V) (b : E) :
    hJ.gramEquiv hι (hJ.projCoeff hι v) b = ω (ι b) (J v) := by
  simp [projCoeff]

/-- The defining property of `τ`: `g(ι b, ι (τ v)) = g(ι b, v)` for all `b`. -/
@[simp]
theorem apply_projCoeff (v : V) (b : E) :
    ω (ι b) (J (ι (hJ.projCoeff hι v))) = ω (ι b) (J v) := by
  rw [← gramEquiv_apply hJ hι, gramEquiv_projCoeff]

/-- `τ v` is the unique `a` with `g(ι b, ι a) = g(ι b, v)` for all `b`. -/
theorem projCoeff_eq_iff {v : V} {a : E} :
    hJ.projCoeff hι v = a ↔ ∀ b, ω (ι b) (J (ι a)) = ω (ι b) (J v) := by
  refine ⟨fun h b ↦ h ▸ hJ.apply_projCoeff hι v b, fun h ↦ (hJ.gramEquiv hι).injective ?_⟩
  ext b
  rw [gramEquiv_projCoeff, gramEquiv_apply, h]

/-- `τ v = 0` exactly when `v` is `g`-orthogonal to the image of `ι`. -/
theorem projCoeff_eq_zero_iff {v : V} :
    hJ.projCoeff hι v = 0 ↔ ∀ b, ω (ι b) (J v) = 0 := by
  rw [hJ.projCoeff_eq_iff hι]
  simp [eq_comm]

/-- The projection fixes the image of `ι`: `τ (ι a) = a`. -/
@[simp]
theorem projCoeff_apply_self (a : E) : hJ.projCoeff hι (ι a) = a :=
  (hJ.projCoeff_eq_iff hι).2 fun _ ↦ rfl

/-- `τ (J u) = 0` exactly when `u` is `ω`-orthogonal to the image of `ι`. -/
theorem projCoeff_apply_J_eq_zero_iff {u : V} :
    hJ.projCoeff hι (J u) = 0 ↔ ∀ b, ω (ι b) u = 0 := by
  simp only [projCoeff_eq_zero_iff, J.apply_apply, ω.apply_neg, neg_eq_zero]

/-- For an isotropic image, `J (ι a)` is `g`-orthogonal to the image: `τ (J (ι a)) = 0`. -/
theorem projCoeff_apply_J (hιω : ∀ a b, ω (ι a) (ι b) = 0) (a : E) :
    hJ.projCoeff hι (J (ι a)) = 0 :=
  (hJ.projCoeff_apply_J_eq_zero_iff hι).2 fun b ↦ hιω b a

/-- A vector `ω`-orthogonal to the image of `ι` is sent by `J` to a vector `g`-orthogonal to it:
`τ (J u) = 0` for `u ∈ W^ω`. -/
theorem projCoeff_apply_J_of_mem {u : V}
    (hu : u ∈ (LinearMap.range ι).orthogonalBilin ω.toBilinForm) :
    hJ.projCoeff hι (J u) = 0 :=
  (hJ.projCoeff_apply_J_eq_zero_iff hι).2 (Submodule.mem_orthogonalBilin_range.1 hu)

/-! ### The normal part -/

/-- The **normal part** `ν v = v - ι (τ v) + J (ι (τ (J v)))` of a vector: it removes the
`g`-orthogonal component `ι (τ v)` of `v` along the image `W` of `ι` and the component
`-J (ι (τ (J v)))` along `J W`; the latter is the `g`-orthogonal projection onto `J W` when `J` is
compatible with `ω`. For isotropic `W` the result is `ω`-orthogonal to `W`, and also to `J W` when
`J` is compatible with `ω`. -/
def normalPart : V →ₗ[ℝ] V :=
  LinearMap.id - ι ∘ₗ hJ.projCoeff hι + J.toLinearMap ∘ₗ ι ∘ₗ hJ.projCoeff hι ∘ₗ J.toLinearMap

theorem normalPart_apply (v : V) :
    hJ.normalPart hι v = v - ι (hJ.projCoeff hι v) + J (ι (hJ.projCoeff hι (J v))) :=
  (rfl)

/-- Every vector is the sum of its components along `W`, along `J W` and of its normal part:
`ι (τ v) - J (ι (τ (J v))) + ν v = v`. -/
theorem sub_add_normalPart_eq_self (v : V) :
    ι (hJ.projCoeff hι v) - J (ι (hJ.projCoeff hι (J v))) + hJ.normalPart hι v = v := by
  rw [normalPart_apply]
  abel

/-- On `W^ω` the normal part differs from the identity by a vector of `W`: `ν u = u - ι (τ u)`. -/
theorem normalPart_apply_of_mem {u : V}
    (hu : u ∈ (LinearMap.range ι).orthogonalBilin ω.toBilinForm) :
    hJ.normalPart hι u = u - ι (hJ.projCoeff hι u) := by
  simp [normalPart_apply, projCoeff_apply_J_of_mem hJ hι hu]

variable (hιω : ∀ a b, ω (ι a) (ι b) = 0)
include hιω

/-- The normal part vanishes on the image of `ι`. -/
@[simp]
theorem normalPart_apply_self (a : E) : hJ.normalPart hι (ι a) = 0 := by
  simp [normalPart_apply, projCoeff_apply_J hJ hι hιω]

/-- The normal part vanishes on the image of `J ∘ ι`. -/
@[simp]
theorem normalPart_apply_J (a : E) : hJ.normalPart hι (J (ι a)) = 0 := by
  simp [normalPart_apply, projCoeff_apply_J hJ hι hιω, J.apply_apply]

/-- The normal part is `g`-orthogonal to the image of `ι`: `τ (ν v) = 0`. -/
@[simp]
theorem projCoeff_normalPart (v : V) : hJ.projCoeff hι (hJ.normalPart hι v) = 0 := by
  simp [normalPart_apply, projCoeff_apply_J hJ hι hιω]

/-- `J` of the normal part is `g`-orthogonal to the image of `ι`: `τ (J (ν v)) = 0`. -/
@[simp]
theorem projCoeff_apply_J_normalPart (v : V) :
    hJ.projCoeff hι (J (hJ.normalPart hι v)) = 0 := by
  simp [normalPart_apply, J.apply_apply, projCoeff_apply_J hJ hι hιω]

/-- The normal part is idempotent. -/
@[simp]
theorem normalPart_normalPart (v : V) :
    hJ.normalPart hι (hJ.normalPart hι v) = hJ.normalPart hι v := by
  conv_rhs => rw [← hJ.sub_add_normalPart_eq_self hι (hJ.normalPart hι v)]
  rw [projCoeff_normalPart hJ hι hιω, projCoeff_apply_J_normalPart hJ hι hιω]
  simp

/-- The normal part is `ω`-orthogonal to the image of `ι`. -/
theorem apply_normalPart_eq_zero (b : E) (v : V) : ω (ι b) (hJ.normalPart hι v) = 0 :=
  (hJ.projCoeff_apply_J_eq_zero_iff hι).1 (projCoeff_apply_J_normalPart hJ hι hιω v) b

theorem normalPart_mem_orthogonalBilin (v : V) :
    hJ.normalPart hι v ∈ (LinearMap.range ι).orthogonalBilin ω.toBilinForm :=
  Submodule.mem_orthogonalBilin_range.2 fun b ↦ hJ.apply_normalPart_eq_zero hι hιω b v

/-! ### The section of the symplectic normal space -/

/-- The **normal lift** `[u] ↦ ν u`, a section of the quotient map `W^ω → W^ω ⧸ W` onto the
symplectic normal space of the isotropic image `W` of `ι`
(`TauCeti.SymplecticForm.Tames.mk_normalLift`). It is well defined because `ν` vanishes on `W`. -/
def normalLift :
    LinearMap.SymplecticNormal ω.toBilinForm (LinearMap.range ι) →ₗ[ℝ]
      (LinearMap.range ι).orthogonalBilin ω.toBilinForm :=
  Submodule.liftQ _
    ((hJ.normalPart hι).codRestrict _ (hJ.normalPart_mem_orthogonalBilin hι hιω) ∘ₗ
      Submodule.subtype _) fun u hu ↦ by
    obtain ⟨a, ha⟩ := hu
    rw [Submodule.subtype_apply] at ha
    ext
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.codRestrict_apply, ← ha,
      normalPart_apply_self hJ hι hιω, Submodule.coe_zero]

@[simp]
theorem coe_normalLift_mk (u : (LinearMap.range ι).orthogonalBilin ω.toBilinForm) :
    (hJ.normalLift hι hιω (Submodule.Quotient.mk u) : V) = hJ.normalPart hι u := by
  simp [normalLift]

/-- The normal lift is `g`-orthogonal to the image of `ι`: `τ (normalLift x) = 0`. -/
@[simp]
theorem projCoeff_normalLift (x : LinearMap.SymplecticNormal ω.toBilinForm (LinearMap.range ι)) :
    hJ.projCoeff hι (hJ.normalLift hι hιω x) = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H u => rw [coe_normalLift_mk, projCoeff_normalPart hJ hι hιω]

/-- The normal lift is a section of the quotient map onto the symplectic normal space. -/
@[simp]
theorem mk_normalLift (x : LinearMap.SymplecticNormal ω.toBilinForm (LinearMap.range ι)) :
    Submodule.Quotient.mk (hJ.normalLift hι hιω x) = x := by
  induction x using Submodule.Quotient.induction_on with
  | H u =>
    rw [Submodule.Quotient.eq]
    refine ⟨-hJ.projCoeff hι u, ?_⟩
    rw [map_sub, Submodule.subtype_apply, Submodule.subtype_apply, coe_normalLift_mk,
      normalPart_apply_of_mem hJ hι u.property, map_neg]
    abel

/-- The normal lift is isometric for the form induced on the symplectic normal space. -/
@[simp]
theorem apply_normalLift (x y : LinearMap.SymplecticNormal ω.toBilinForm (LinearMap.range ι)) :
    ω (hJ.normalLift hι hιω x) (hJ.normalLift hι hιω y) =
      ω.isRefl.symplecticNormalForm _ x y := by
  have h := ω.isRefl.symplecticNormalForm_mk (W := LinearMap.range ι) (hJ.normalLift hι hιω x)
    (hJ.normalLift hι hιω y)
  rw [mk_normalLift, mk_normalLift] at h
  exact h.symm

/-- The **normal class** `v ↦ [ν v]` in the symplectic normal space; on `W^ω` it is the quotient
map (`TauCeti.SymplecticForm.Tames.normalClass_apply_of_mem`). -/
def normalClass : V →ₗ[ℝ] LinearMap.SymplecticNormal ω.toBilinForm (LinearMap.range ι) :=
  Submodule.mkQ _ ∘ₗ
    (hJ.normalPart hι).codRestrict _ (hJ.normalPart_mem_orthogonalBilin hι hιω)

theorem normalClass_apply (v : V) :
    hJ.normalClass hι hιω v =
      Submodule.Quotient.mk ⟨hJ.normalPart hι v, hJ.normalPart_mem_orthogonalBilin hι hιω v⟩ := by
  rw [normalClass, LinearMap.comp_apply, Submodule.mkQ_apply]
  exact congrArg _ (Subtype.ext (LinearMap.codRestrict_apply _ _ v))

@[simp]
theorem normalLift_normalClass (v : V) :
    (hJ.normalLift hι hιω (hJ.normalClass hι hιω v) : V) = hJ.normalPart hι v := by
  rw [normalClass_apply, coe_normalLift_mk]
  exact hJ.normalPart_normalPart hι hιω v

theorem normalClass_apply_of_mem {u : V}
    (hu : u ∈ (LinearMap.range ι).orthogonalBilin ω.toBilinForm) :
    hJ.normalClass hι hιω u = Submodule.Quotient.mk ⟨u, hu⟩ := by
  rw [normalClass_apply]
  conv_rhs => rw [← hJ.mk_normalLift hι hιω (Submodule.Quotient.mk ⟨u, hu⟩)]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  simp

/-- The normal lift is a right inverse of the normal class: `normalClass (normalLift x) = x`. -/
@[simp]
theorem normalClass_normalLift
    (x : LinearMap.SymplecticNormal ω.toBilinForm (LinearMap.range ι)) :
    hJ.normalClass hι hιω (hJ.normalLift hι hιω x) = x := by
  rw [hJ.normalClass_apply_of_mem hι hιω (hJ.normalLift hι hιω x).property, mk_normalLift]

@[simp]
theorem normalClass_apply_self (a : E) : hJ.normalClass hι hιω (ι a) = 0 := by
  simp [normalClass, normalPart_apply_self hJ hι hιω]

@[simp]
theorem normalClass_apply_J (a : E) : hJ.normalClass hι hιω (J (ι a)) = 0 := by
  simp [normalClass, normalPart_apply_J hJ hι hιω]

end Projection

/-! ### The isotropic extension -/

section Extension

variable {V' E' : Type*} [AddCommGroup V'] [Module ℝ V'] [AddCommGroup E'] [Module ℝ E']
  {ω' : SymplecticForm V'} {J' : AlmostComplexStructure V'} {ι' : E' →ₗ[ℝ] V'}
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (hJ : ω.Tames J) (hJ' : ω'.Tames J')
  (hι : Injective ι) (hι' : Injective ι') (f : E ≃ₗ[ℝ] E') (c : ℝ)

/-- The **Gram transport** `M : E → E'` of `f` with factor `c`: the unique linear map with
`g'(ι' (f b), ι' (M a)) = c g(ι b, ι a)` for all `a` and `b`
(`TauCeti.SymplecticForm.Tames.gramTransport_eq_iff`), where `g = ω(·, J ·)` and
`g' = ω'(·, J' ·)`. It is `c` times the inverse of the adjoint of `f` for the Gram forms. -/
def gramTransport : E →ₗ[ℝ] E' :=
  (hJ'.gramEquiv hι').symm.toLinearMap ∘ₗ (c • f.symm.toLinearMap.dualMap) ∘ₗ
    (hJ.gramEquiv hι).toLinearMap

theorem gramTransport_apply (a : E) :
    gramTransport hJ hJ' hι hι' f c a =
      (hJ'.gramEquiv hι').symm (c • f.symm.toLinearMap.dualMap (hJ.gramEquiv hι a)) :=
  (rfl)

/-- The defining property of the Gram transport. -/
@[simp]
theorem apply_gramTransport (a b : E) :
    ω' (ι' (f b)) (J' (ι' (gramTransport hJ hJ' hι hι' f c a))) = c * ω (ι b) (J (ι a)) := by
  rw [← gramEquiv_apply hJ' hι', gramTransport]
  simp

/-- The Gram transport is characterized by its defining property. -/
theorem gramTransport_eq_iff {a : E} {a' : E'} :
    gramTransport hJ hJ' hι hι' f c a = a' ↔
      ∀ b, ω' (ι' (f b)) (J' (ι' a')) = c * ω (ι b) (J (ι a)) := by
  refine ⟨fun h b ↦ h ▸ apply_gramTransport hJ hJ' hι hι' f c a b, fun h ↦ ?_⟩
  refine (hJ'.gramEquiv hι').injective (LinearMap.ext fun b' ↦ ?_)
  obtain ⟨b, rfl⟩ := f.surjective b'
  rw [gramEquiv_apply, gramEquiv_apply, apply_gramTransport, h]

variable (hιω : ∀ a b, ω (ι a) (ι b) = 0) (hιω' : ∀ a b, ω' (ι' a) (ι' b) = 0)
  (S : LinearMap.SymplecticNormal ω.toBilinForm (LinearMap.range ι) →ₗ[ℝ]
    LinearMap.SymplecticNormal ω'.toBilinForm (LinearMap.range ι'))

/-- The **isotropic extension** `A : V → V'` of a linear isomorphism `f : E ≃ E'` between the
sources of two isotropic embeddings `ι`, `ι'` and of a linear map `S` of their symplectic normal
spaces, with conformal factor `c`. With the splittings `V = W ⊕ J W ⊕ N` and
`V' = W' ⊕ J' W' ⊕ N'` given by the tamed complex structures `J` and `J'`, where `N` and `N'` are
the images of the normal parts `ν` and `ν'` (these are `(W ⊕ J W)^ω` and `(W' ⊕ J' W')^ω'` when
`J` and `J'` are compatible with `ω` and `ω'`), it is `ι a ↦ ι' (f a)` on `W`,
`J (ι a) ↦ J' (ι' (M a))` on `J W` for the Gram transport `M`, and `ν u ↦ ν' (S [u])` on the
normal summand:

`A v = ι' (f (τ v)) - J' (ι' (M (τ (J v)))) + ν' (S [ν v])`.

It induces `S` on symplectic normal spaces
(`TauCeti.SymplecticForm.Tames.mk_isotropicExtension`). When `J` and `J'` are compatible with
`ω` and `ω'`, it multiplies the symplectic forms by `c` when `S` does
(`TauCeti.SymplecticForm.Compatible.apply_isotropicExtension`). -/
def isotropicExtension : V →ₗ[ℝ] V' :=
  ι' ∘ₗ f.toLinearMap ∘ₗ hJ.projCoeff hι -
    J'.toLinearMap ∘ₗ ι' ∘ₗ gramTransport hJ hJ' hι hι' f c ∘ₗ hJ.projCoeff hι ∘ₗ J.toLinearMap +
    Submodule.subtype _ ∘ₗ hJ'.normalLift hι' hιω' ∘ₗ S ∘ₗ hJ.normalClass hι hιω

theorem isotropicExtension_apply (v : V) :
    isotropicExtension hJ hJ' hι hι' f c hιω hιω' S v =
      ι' (f (hJ.projCoeff hι v)) -
        J' (ι' (gramTransport hJ hJ' hι hι' f c (hJ.projCoeff hι (J v)))) +
        hJ'.normalLift hι' hιω' (S (hJ.normalClass hι hιω v)) :=
  (rfl)

/-- The isotropic extension extends `f`: `A (ι a) = ι' (f a)`. -/
@[simp]
theorem isotropicExtension_apply_self (a : E) :
    isotropicExtension hJ hJ' hι hι' f c hιω hιω' S (ι a) = ι' (f a) := by
  simp [isotropicExtension_apply, projCoeff_apply_J hJ hι hιω, normalClass_apply_self hJ hι hιω]

/-- The isotropic extension sends `J (ι a)` to `J' (ι' (M a))`, for the Gram transport `M`. -/
@[simp]
theorem isotropicExtension_apply_J (a : E) :
    isotropicExtension hJ hJ' hι hι' f c hιω hιω' S (J (ι a)) =
      J' (ι' (gramTransport hJ hJ' hι hι' f c a)) := by
  simp [isotropicExtension_apply, projCoeff_apply_J hJ hι hιω, normalClass_apply_J hJ hι hιω,
    J.apply_apply]

/-- The isotropic extension sends the normal lift of `x` to the normal lift of `S x`. -/
@[simp]
theorem isotropicExtension_normalLift
    (x : LinearMap.SymplecticNormal ω.toBilinForm (LinearMap.range ι)) :
    isotropicExtension hJ hJ' hι hι' f c hιω hιω' S (hJ.normalLift hι hιω x) =
      hJ'.normalLift hι' hιω' (S x) := by
  rw [isotropicExtension_apply,
    projCoeff_apply_J_of_mem hJ hι (hJ.normalLift hι hιω x).property, normalClass_normalLift]
  simp [projCoeff_normalLift hJ hι hιω]

/-- The isotropic extension maps the `ω`-orthogonal `W^ω` of the image of `ι` into the
`ω'`-orthogonal of the image of `ι'`. -/
theorem isotropicExtension_mem_orthogonalBilin {u : V}
    (hu : u ∈ (LinearMap.range ι).orthogonalBilin ω.toBilinForm) :
    isotropicExtension hJ hJ' hι hι' f c hιω hιω' S u ∈
      (LinearMap.range ι').orthogonalBilin ω'.toBilinForm := by
  simp only [isotropicExtension_apply, projCoeff_apply_J_of_mem hJ hι hu, map_zero, sub_zero]
  exact add_mem (Submodule.mem_orthogonalBilin_range.2 fun e ↦ hιω' e _)
    (hJ'.normalLift hι' hιω' _).property

/-- **The isotropic extension induces `S` on symplectic normal spaces**: for `u ∈ W^ω`, the class
of `A u` in `W'^ω ⧸ W'` is `S [u]`. -/
theorem mk_isotropicExtension (u : (LinearMap.range ι).orthogonalBilin ω.toBilinForm) :
    (Submodule.Quotient.mk
        ⟨isotropicExtension hJ hJ' hι hι' f c hιω hιω' S u,
          isotropicExtension_mem_orthogonalBilin hJ hJ' hι hι' f c hιω hιω' S u.property⟩ :
        LinearMap.SymplecticNormal ω'.toBilinForm (LinearMap.range ι')) =
      S (Submodule.Quotient.mk u) := by
  rw [← mk_normalLift hJ' hι' hιω' (S (Submodule.Quotient.mk u)), Submodule.Quotient.eq]
  refine ⟨f (hJ.projCoeff hι u), ?_⟩
  simp only [map_sub, Submodule.subtype_apply]
  rw [isotropicExtension_apply, projCoeff_apply_J_of_mem hJ hι u.property,
    normalClass_apply_of_mem hJ hι hιω u.property]
  simp

/-- **The isotropic extension is a linear isomorphism** when `c ≠ 0` and `S` is bijective: it
maps the three summands `W`, `J W` and the normal summand bijectively onto the corresponding
summands of `V'`. -/
theorem bijective_isotropicExtension (hc : c ≠ 0) (hSb : Bijective S) :
    Bijective (isotropicExtension hJ hJ' hι hι' f c hιω hιω' S) := by
  have hMi : Injective (gramTransport hJ hJ' hι hι' f c) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ (hJ.gramEquiv hι).injective ?_
    ext b
    have h := apply_gramTransport hJ hJ' hι hι' f c a b
    rw [ha] at h
    simpa [hc] using h.symm
  have hM : Bijective (gramTransport hJ hJ' hι hι' f c) :=
    ⟨hMi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank f.finrank_eq).1 hMi⟩
  have hτ (v : V) :
      hJ'.projCoeff hι' (isotropicExtension hJ hJ' hι hι' f c hιω hιω' S v) =
        f (hJ.projCoeff hι v) := by
    simp [isotropicExtension_apply, projCoeff_apply_J hJ' hι' hιω']
  have hJτ (v : V) :
      hJ'.projCoeff hι' (J' (isotropicExtension hJ hJ' hι hι' f c hιω hιω' S v)) =
        gramTransport hJ hJ' hι hι' f c (hJ.projCoeff hι (J v)) := by
    simp [isotropicExtension_apply, J'.apply_apply, projCoeff_apply_J hJ' hι' hιω',
      projCoeff_apply_J_of_mem hJ' hι' (hJ'.normalLift hι' hιω' _).property]
  have hν (v : V) :
      hJ'.normalClass hι' hιω' (isotropicExtension hJ hJ' hι hι' f c hιω hιω' S v) =
        S (hJ.normalClass hι hιω v) := by
    simp [isotropicExtension_apply, normalClass_apply_self hJ' hι' hιω',
      normalClass_apply_J hJ' hι' hιω']
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun v' ↦ ?_⟩
  · have h₁ : hJ.projCoeff hι v = 0 := f.injective (by rw [← hτ, hv, map_zero, map_zero])
    have h₂ : hJ.projCoeff hι (J v) = 0 := hMi (by rw [← hJτ, hv, map_zero, map_zero, map_zero])
    have h₃ : hJ.normalClass hι hιω v = 0 := hSb.1 (by rw [← hν, hv, map_zero, map_zero])
    rw [← hJ.sub_add_normalPart_eq_self hι v, ← normalLift_normalClass hJ hι hιω, h₁, h₂, h₃]
    simp
  · obtain ⟨a, ha⟩ := hM.2 (hJ'.projCoeff hι' (J' v'))
    obtain ⟨x, hx⟩ := hSb.2 (hJ'.normalClass hι' hιω' v')
    refine ⟨ι (f.symm (hJ'.projCoeff hι' v')) - J (ι a) + hJ.normalLift hι hιω x, ?_⟩
    rw [map_add, map_sub, isotropicExtension_apply_self, isotropicExtension_apply_J,
      isotropicExtension_normalLift, ha, hx, f.apply_symm_apply, normalLift_normalClass,
      sub_add_normalPart_eq_self]

end Extension

end Tames

/-- The form `ω` on the splitting `V = W ⊕ J W ⊕ (W ⊕ J W)^ω`: for vectors `n`, `n₂` orthogonal
to `W` and `J W`,
`ω(ι a - J (ι b) + n, ι a₂ - J (ι b₂) + n₂) = g(ι a₂, ι b) - g(ι a, ι b₂) + ω(n, n₂)`. -/
private theorem apply_sub_add (hJ : ω.Invariant J) (hιω : ∀ a b, ω (ι a) (ι b) = 0)
    {a b a₂ b₂ : E} {n n₂ : V} (hn : ∀ e, ω (ι e) n = 0)
    (hJn : ∀ e, ω (J (ι e)) n = 0) (hn₂ : ∀ e, ω (ι e) n₂ = 0)
    (hJn₂ : ∀ e, ω (J (ι e)) n₂ = 0) :
    ω (ι a - J (ι b) + n) (ι a₂ - J (ι b₂) + n₂) =
      ω (ι a₂) (J (ι b)) - ω (ι a) (J (ι b₂)) + ω n n₂ := by
  have h₁ : ω (J (ι b)) (ι a₂) = -ω (ι a₂) (J (ι b)) := (ω.neg_eq _ _).symm
  have h₂ : ω (J (ι b)) (J (ι b₂)) = 0 := by rw [(ω.invariant_iff J).1 hJ, hιω]
  have h₃ : ω n (ι a₂) = 0 := by rw [← ω.neg_eq, hn, neg_zero]
  have h₄ : ω n (J (ι b₂)) = 0 := by rw [← ω.neg_eq, hJn, neg_zero]
  have h₅ := hιω a a₂
  have h₆ := hn₂ a
  have h₇ := hJn₂ b
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⊢
  linear_combination h₅ - h₁ + h₃ + h₂ - h₄ + h₆ - h₇

/-! ### Compatible complex structures -/

namespace Compatible

section Normal

variable [FiniteDimensional ℝ E] (hJ : ω.Compatible J) (hι : Injective ι)
  (hιω : ∀ a b, ω (ι a) (ι b) = 0)
include hJ hι hιω

/-- For a compatible complex structure, the normal part is `ω`-orthogonal to `J W`. -/
theorem apply_J_normalPart_eq_zero (b : E) (v : V) :
    ω (J (ι b)) (hJ.tames.normalPart hι v) = 0 := by
  rw [hJ.invariant.apply_apply_eq_neg, ← hJ.tames.apply_projCoeff hι,
    Tames.projCoeff_normalPart hJ.tames hι hιω]
  simp

/-- For a compatible complex structure, the normal lift is `ω`-orthogonal to `J W`. -/
theorem apply_J_normalLift_eq_zero (b : E)
    (x : LinearMap.SymplecticNormal ω.toBilinForm (LinearMap.range ι)) :
    ω (J (ι b)) (hJ.tames.normalLift hι hιω x) = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H u => rw [Tames.coe_normalLift_mk, hJ.apply_J_normalPart_eq_zero hι hιω]

/-- Every vector is `ι (τ v) - J (ι (τ (J v)))` plus its normal part, and the form `ω` pairs two
vectors through these components. -/
private theorem apply_eq (u v : V) :
    ω u v = ω (ι (hJ.tames.projCoeff hι v)) (J (ι (hJ.tames.projCoeff hι (J u)))) -
      ω (ι (hJ.tames.projCoeff hι u)) (J (ι (hJ.tames.projCoeff hι (J v)))) +
      ω (hJ.tames.normalPart hι u) (hJ.tames.normalPart hι v) := by
  conv_lhs =>
    rw [← hJ.tames.sub_add_normalPart_eq_self hι u, ← hJ.tames.sub_add_normalPart_eq_self hι v]
  exact apply_sub_add hJ.invariant hιω (fun e ↦ hJ.tames.apply_normalPart_eq_zero hι hιω e u)
    (fun e ↦ hJ.apply_J_normalPart_eq_zero hι hιω e u)
    (fun e ↦ hJ.tames.apply_normalPart_eq_zero hι hιω e v)
    (fun e ↦ hJ.apply_J_normalPart_eq_zero hι hιω e v)

end Normal

section Extension

variable {V' E' : Type*} [AddCommGroup V'] [Module ℝ V'] [AddCommGroup E'] [Module ℝ E']
  {ω' : SymplecticForm V'} {J' : AlmostComplexStructure V'} {ι' : E' →ₗ[ℝ] V'}
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] (hJ : ω.Compatible J) (hJ' : ω'.Compatible J')
  (hι : Injective ι) (hι' : Injective ι') (hιω : ∀ a b, ω (ι a) (ι b) = 0)
  (hιω' : ∀ a b, ω' (ι' a) (ι' b) = 0) (f : E ≃ₗ[ℝ] E') {c : ℝ}
  {S : LinearMap.SymplecticNormal ω.toBilinForm (LinearMap.range ι) →ₗ[ℝ]
    LinearMap.SymplecticNormal ω'.toBilinForm (LinearMap.range ι')}

/-- The form `ω'` on two values of the isotropic extension, computed through the splitting of `V'`
along the image of `ι'`. -/
private theorem apply_isotropicExtension_eq (u v : V) :
    ω' (Tames.isotropicExtension hJ.tames hJ'.tames hι hι' f c hιω hιω' S u)
        (Tames.isotropicExtension hJ.tames hJ'.tames hι hι' f c hιω hιω' S v) =
      ω' (ι' (f (hJ.tames.projCoeff hι v)))
          (J' (ι' (Tames.gramTransport hJ.tames hJ'.tames hι hι' f c
            (hJ.tames.projCoeff hι (J u))))) -
        ω' (ι' (f (hJ.tames.projCoeff hι u)))
          (J' (ι' (Tames.gramTransport hJ.tames hJ'.tames hι hι' f c
            (hJ.tames.projCoeff hι (J v))))) +
        ω' (hJ'.tames.normalLift hι' hιω' (S (hJ.tames.normalClass hι hιω u)))
          (hJ'.tames.normalLift hι' hιω' (S (hJ.tames.normalClass hι hιω v))) := by
  rw [Tames.isotropicExtension_apply, Tames.isotropicExtension_apply]
  exact apply_sub_add hJ'.invariant hιω'
    (Submodule.mem_orthogonalBilin_range.1 (hJ'.tames.normalLift hι' hιω' _).property)
    (fun e ↦ hJ'.apply_J_normalLift_eq_zero hι' hιω' e _)
    (Submodule.mem_orthogonalBilin_range.1 (hJ'.tames.normalLift hι' hιω' _).property)
    (fun e ↦ hJ'.apply_J_normalLift_eq_zero hι' hιω' e _)

/-- **The isotropic extension is conformally symplectic.** If `S` multiplies the forms induced
on the symplectic normal spaces by `c`, then so does the isotropic extension on `V`:
`ω'(A u, A v) = c ω(u, v)`. -/
theorem apply_isotropicExtension
    (hS : ∀ x y, ω'.isRefl.symplecticNormalForm _ (S x) (S y) =
      c * ω.isRefl.symplecticNormalForm _ x y) (u v : V) :
    ω' (Tames.isotropicExtension hJ.tames hJ'.tames hι hι' f c hιω hιω' S u)
        (Tames.isotropicExtension hJ.tames hJ'.tames hι hι' f c hιω hιω' S v) =
      c * ω u v := by
  rw [apply_isotropicExtension_eq hJ hJ' hι hι' hιω hιω' f u v, apply_eq hJ hι hιω u v,
    ← Tames.normalLift_normalClass hJ.tames hι hιω u,
    ← Tames.normalLift_normalClass hJ.tames hι hιω v]
  simp only [Tames.apply_gramTransport, Tames.apply_normalLift, hS]
  ring

end Extension

end Compatible

end TauCeti.SymplecticForm
