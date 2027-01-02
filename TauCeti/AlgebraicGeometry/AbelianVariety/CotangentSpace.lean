/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The cotangent space of an abelian variety and its exterior powers

Let `A` be an abelian variety over a field `K`. Its cotangent space at zero is the `K`-vector space
`𝔪₀ / 𝔪₀²`, and its tangent space `T₀A` is the dual space (`AbelianVariety.tangentSpaceEquivDual`).
This file defines the pullback of cotangent vectors along a homomorphism, and identifies the
exterior powers of the cotangent space with spaces of alternating forms on `T₀A`:

`⋀ⁿ (𝔪₀ / 𝔪₀²) ≃ {alternating n-forms on T₀A}`, `ω₁ ∧ ⋯ ∧ ωₙ ↦ ((v₁, …, vₙ) ↦ det ⟨vⱼ, ωᵢ⟩)`.

In degree `n = dim A`, these are the invariant volume forms of `A`.

## Main definitions

* `AbelianVariety.CotangentSpace`: the cotangent space at zero.
* `AbelianVariety.cotangentSpaceMap`: the pullback of cotangent vectors along a homomorphism.
* `AbelianVariety.exteriorPowerCotangentEquiv`: elements of the exterior powers of the cotangent
  space as alternating forms on the tangent space.

## Main results

* `AbelianVariety.finrank_cotangentSpace_eq_finrank_tangentSpace`: tangent and cotangent spaces have
  the same dimension.
* `AbelianVariety.cotangentSpaceMap_apply`, `AbelianVariety.cotangentSpaceMap_toCotangent`: the
  pullback of cotangent vectors is induced by the pullback of germs at zero.
* `AbelianVariety.cotangentSpaceMap_mulBy`, `AbelianVariety.map_cotangentSpaceMap_mulBy`: pulling
  back along multiplication by `m` is multiplication by `m` on the cotangent space, and by `mⁿ` on
  its `n`-th exterior power.
* `AbelianVariety.exteriorPower_cotangentSpace_eq_zero_of_finrank_lt`: the exterior powers of the
  cotangent space vanish above the dimension of the tangent space.
* `AbelianVariety.exteriorPowerCotangentEquiv_map`: pulling back along a homomorphism corresponds
  to composing the alternating form with the tangent map.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Module exteriorPower

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

noncomputable section

/-- The cotangent space of an abelian variety `A` over `K` at zero, the `K`-vector space
`𝔪₀ / 𝔪₀²` for the local ring of `A` at its zero point. -/
abbrev CotangentSpace (A : AbelianVariety K) : Type u :=
  ZariskiCotangentSpace A.toScheme A.zeroPoint

/-- The cotangent space of an abelian variety is finite-dimensional. -/
instance finiteDimensional_cotangentSpace (A : AbelianVariety K) :
    FiniteDimensional K A.CotangentSpace :=
  (Module.finite_dual_iff K).1 A.tangentSpaceEquivDual.finiteDimensional

/-- The cotangent space has the same dimension as the tangent space. -/
theorem finrank_cotangentSpace_eq_finrank_tangentSpace (A : AbelianVariety K) :
    finrank K A.CotangentSpace = finrank K A.TangentSpace := by
  rw [A.tangentSpaceEquivDual.finrank_eq, Subspace.dual_finrank_eq]

variable {A B C : AbelianVariety K}

/-- The exterior powers of the cotangent space vanish in degrees above the dimension of the tangent
space. -/
theorem exteriorPower_cotangentSpace_eq_zero_of_finrank_lt {n : ℕ}
    (hn : finrank K A.TangentSpace < n) (α : ⋀[K]^n A.CotangentSpace) : α = 0 :=
  eq_zero_of_finrank_lt n (by rwa [finrank_cotangentSpace_eq_finrank_tangentSpace]) α

/-- The pullback of cotangent vectors at zero along a homomorphism of abelian varieties. -/
def cotangentSpaceMap (f : A ⟶ B) : B.CotangentSpace →ₗ[K] A.CotangentSpace :=
  ((Hom.toSchemeHom f).stalkAlgHom K (toSchemeHom_zeroPoint f)).cotangentSpaceMap

/-- The pullback of cotangent vectors along `f` is the map of cotangent spaces induced by the
pullback of germs at zero. -/
theorem cotangentSpaceMap_apply (f : A ⟶ B) (m : B.CotangentSpace) :
    cotangentSpaceMap f m = IsLocalRing.cotangentSpaceMap (stalkMapZeroPoint f).hom m := by
  rw [cotangentSpaceMap, AlgHom.coe_cotangentSpaceMap]
  refine IsLocalRing.cotangentSpaceMap_congr_apply ?_ m
  rw [Scheme.Hom.toRingHom_stalkAlgHom, stalkMapZeroPoint_eq_stalkCongr_comp,
    TopCat.Presheaf.stalkCongr_hom]

/-- The pullback along `f` of the class of a germ `x` vanishing at zero is the class of the pullback
of `x`. -/
@[simp]
theorem cotangentSpaceMap_toCotangent (f : A ⟶ B)
    (x : IsLocalRing.maximalIdeal (B.toScheme.presheaf.stalk B.zeroPoint)) :
    cotangentSpaceMap f (Ideal.toCotangent _ x) =
      Ideal.toCotangent (IsLocalRing.maximalIdeal (A.toScheme.presheaf.stalk A.zeroPoint))
        ⟨(stalkMapZeroPoint f).hom x, map_nonunit (stalkMapZeroPoint f).hom x x.property⟩ := by
  rw [cotangentSpaceMap_apply, IsLocalRing.cotangentSpaceMap_toCotangent]

/-- The tangent map is dual to the pullback of cotangent vectors. -/
-- Not `@[simp]`: `tangentSpaceEquivDual_apply` already simplifies the left-hand side.
theorem tangentSpaceEquivDual_tangentSpaceMap_apply (f : A ⟶ B) (v : A.TangentSpace)
    (m : B.CotangentSpace) :
    B.tangentSpaceEquivDual (tangentSpaceMap f v) m =
      A.tangentSpaceEquivDual v (cotangentSpaceMap f m) := by
  rw [tangentSpaceEquivDual_tangentSpaceMap, Scheme.Hom.tangentMap_eq_dualMap,
    LinearMap.dualMap_apply, cotangentSpaceMap]

/-- Cotangent vectors are determined by their pairings with tangent vectors. -/
theorem cotangentSpace_ext {m m' : A.CotangentSpace}
    (h : ∀ v, A.tangentSpaceEquivDual v m = A.tangentSpaceEquivDual v m') : m = m' :=
  sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff K (m - m')).1 fun φ ↦ by
    simpa [sub_eq_zero] using h (A.tangentSpaceEquivDual.symm φ)

@[simp]
theorem cotangentSpaceMap_id (A : AbelianVariety K) :
    cotangentSpaceMap (𝟙 A) = LinearMap.id :=
  LinearMap.ext fun m ↦ cotangentSpace_ext fun v ↦ by
    rw [← tangentSpaceEquivDual_tangentSpaceMap_apply, tangentSpaceMap_id, LinearMap.id_apply,
      LinearMap.id_apply]

@[simp]
theorem cotangentSpaceMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    cotangentSpaceMap (f ≫ g) = cotangentSpaceMap f ∘ₗ cotangentSpaceMap g :=
  LinearMap.ext fun m ↦ cotangentSpace_ext fun v ↦ by
    rw [← tangentSpaceEquivDual_tangentSpaceMap_apply, tangentSpaceMap_comp_apply,
      LinearMap.comp_apply, tangentSpaceEquivDual_tangentSpaceMap_apply,
      tangentSpaceEquivDual_tangentSpaceMap_apply]

/-- The pullback of cotangent vectors along multiplication by `m` is multiplication by `m`. -/
@[simp]
theorem cotangentSpaceMap_mulBy (A : AbelianVariety K) (m : ℤ) :
    cotangentSpaceMap (mulBy A m) = m • LinearMap.id :=
  LinearMap.ext fun x ↦ cotangentSpace_ext fun v ↦ by
    rw [← tangentSpaceEquivDual_tangentSpaceMap_apply, tangentSpaceMap_mulBy_apply, map_zsmul,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, map_zsmul]

/-- **Pullback along multiplication by `m` on exterior powers**: `[m]^* ω = mⁿ ω` for `ω` in the
`n`-th exterior power of the cotangent space. In degree `n = dim A` these are the invariant volume
forms of `A`. -/
-- Not `@[simp]`: `cotangentSpaceMap_mulBy` already simplifies the left-hand side.
theorem map_cotangentSpaceMap_mulBy (A : AbelianVariety K) (m : ℤ) (n : ℕ) :
    map n (cotangentSpaceMap (mulBy A m)) = m ^ n • LinearMap.id := by
  rw [cotangentSpaceMap_mulBy, ← Int.cast_smul_eq_zsmul K, map_smul_eq_pow_smul, map_id,
    ← Int.cast_pow]
  exact LinearMap.ext fun x ↦ Int.cast_smul_eq_zsmul K (m ^ n) x

/-! ### Exterior powers of the cotangent space as alternating forms -/

variable (A) in
/-- **Exterior powers of the cotangent space are alternating forms on the tangent space**:
`ω₁ ∧ ⋯ ∧ ωₙ` corresponds to the form `(v₁, …, vₙ) ↦ det ⟨vⱼ, ωᵢ⟩`
(`exteriorPowerCotangentEquiv_ιMulti_apply`). -/
def exteriorPowerCotangentEquiv (n : ℕ) :
    ⋀[K]^n A.CotangentSpace ≃ₗ[K] A.TangentSpace [⋀^Fin n]→ₗ[K] K :=
  toDualAlternatingEquiv.trans
    (AlternatingMap.domLCongr K K (Fin n) K A.tangentSpaceEquivDual.symm)

/-- The value of the alternating form of an element of the exterior power is its pairing with the
wedge product of the tangent vectors, regarded as functionals. -/
theorem exteriorPowerCotangentEquiv_apply {n : ℕ} (ω : ⋀[K]^n A.CotangentSpace)
    (v : Fin n → A.TangentSpace) :
    A.exteriorPowerCotangentEquiv n ω v =
      pairingDual K A.CotangentSpace n (ιMulti K n (A.tangentSpaceEquivDual ∘ v)) ω := by
  rw [exteriorPowerCotangentEquiv, LinearEquiv.trans_apply, AlternatingMap.domLCongr_apply,
    LinearEquiv.symm_symm, AlternatingMap.compLinearMap_apply, toDualAlternatingEquiv_apply]
  simp only [LinearEquiv.coe_toLinearMap, Function.comp_def]

/-- The alternating form of `ω₁ ∧ ⋯ ∧ ωₙ` is `(v₁, …, vₙ) ↦ det ⟨vⱼ, ωᵢ⟩`. -/
@[simp]
theorem exteriorPowerCotangentEquiv_ιMulti_apply {n : ℕ} (ω : Fin n → A.CotangentSpace)
    (v : Fin n → A.TangentSpace) :
    A.exteriorPowerCotangentEquiv n (ιMulti K n ω) v =
      (Matrix.of fun i j ↦ A.tangentSpaceEquivDual (v j) (ω i)).det := by
  rw [exteriorPowerCotangentEquiv_apply, pairingDual_ιMulti_ιMulti]
  rfl

/-- **Pullback of alternating forms.** The pullback along a homomorphism `f` of an element of an
exterior power of the cotangent space corresponds to the composite of its alternating form with the
tangent map of `f`. -/
theorem exteriorPowerCotangentEquiv_map (f : A ⟶ B) {n : ℕ} (ω : ⋀[K]^n B.CotangentSpace) :
    A.exteriorPowerCotangentEquiv n (map n (cotangentSpaceMap f) ω) =
      (B.exteriorPowerCotangentEquiv n ω).compLinearMap (tangentSpaceMap f) := by
  ext v
  have h : (fun i ↦ (cotangentSpaceMap f).dualMap ((A.tangentSpaceEquivDual ∘ v) i)) =
      B.tangentSpaceEquivDual ∘ fun i ↦ tangentSpaceMap f (v i) :=
    funext fun i ↦ LinearMap.ext fun m ↦
      (tangentSpaceEquivDual_tangentSpaceMap_apply f (v i) m).symm
  rw [exteriorPowerCotangentEquiv_apply, ← toDualAlternatingEquiv_apply, toDualAlternatingEquiv_map,
    AlternatingMap.compLinearMap_apply, AlternatingMap.compLinearMap_apply, h,
    toDualAlternatingEquiv_apply, exteriorPowerCotangentEquiv_apply]

/-- **The alternating form of a wedge product with a pullback.** Let `f : A ⟶ B` be a homomorphism
and let the tangent vectors `w j` at zero of `A` have image zero in the tangent space of `B`. For
`x` pulled back along `f`, the form of `x ∧ y` takes on the vectors `v i` followed by the `w j` the
product of the values of the form of `x` on the `v i` and of the form of `y` on the `w j`. -/
theorem exteriorPowerCotangentEquiv_wedge_map_append (f : A ⟶ B) {k l : ℕ}
    (x : ⋀[K]^k B.CotangentSpace) (y : ⋀[K]^l A.CotangentSpace) (v : Fin k → A.TangentSpace)
    (w : Fin l → A.TangentSpace) (hw : ∀ j, tangentSpaceMap f (w j) = 0) :
    A.exteriorPowerCotangentEquiv (k + l)
        (wedge K A.CotangentSpace k l (map k (cotangentSpaceMap f) x) y) (Fin.append v w) =
      A.exteriorPowerCotangentEquiv k (map k (cotangentSpaceMap f) x) v *
        A.exteriorPowerCotangentEquiv l y w := by
  have ha : A.tangentSpaceEquivDual ∘ Fin.append v w =
      Fin.append (A.tangentSpaceEquivDual ∘ v) (A.tangentSpaceEquivDual ∘ w) := by
    ext i : 1
    induction i using Fin.addCases <;> simp
  rw [exteriorPowerCotangentEquiv_apply, exteriorPowerCotangentEquiv_apply,
    exteriorPowerCotangentEquiv_apply, ha]
  refine pairingDual_ιMulti_append_wedge_map _ _ _ (fun j ↦ LinearMap.ext fun m ↦ ?_) x y
  rw [LinearMap.comp_apply, Function.comp_apply, ← tangentSpaceEquivDual_tangentSpaceMap_apply,
    hw, map_zero, LinearMap.zero_apply]

end

end TauCeti.AlgebraicGeometry.AbelianVariety
