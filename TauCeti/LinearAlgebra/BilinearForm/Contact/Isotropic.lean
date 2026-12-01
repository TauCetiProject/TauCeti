/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Contact.Legendrian
public import TauCeti.LinearAlgebra.SesquilinearForm.SymplecticNormal
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# The linear normal form of a contact covector along an isotropic subspace

Let `a` be a covector on a finite-dimensional space `V` which is contact for an alternating form
`B` (`Module.Dual.IsContact`), with Reeb vector `r = a.reebVector B`. A linear map `f : U → V` is
**isotropic** (`Module.Dual.IsIsotropic`) when it is injective, takes values in `ker a`, and `B`
vanishes on its image. This is the linear algebra of an isotropic submanifold `N` of a contact
manifold `(M, α)` at a point `x`: `f = dι_x`, `a = α_x` and `B = dα_x`. The Legendrian maps
(`Module.Dual.IsLegendrian`) are the isotropic maps of the largest possible dimension
(`Module.Dual.isLegendrian_iff_isIsotropic`).

The linear model is `(U × U^* × K) × S`, for a space `S` with a nondegenerate alternating form
`ω`, with coordinates `((q, p, z), w)`, carrying

`((q, p, z), w) ↦ z` (`TauCeti.isotropicContactCovector`) and
`(((q, p, z), w), ((q', p', z'), w')) ↦ p' q - p q' + ω w w'`
(`TauCeti.isotropicContactBilinForm`):

the one-jet model `dz`, `dq ∧ dp` of `TauCeti.jetContactCovector` and
`TauCeti.jetContactBilinForm` with the symplectic space `(S, ω)` added in the kernel of the
covector. The covector is contact exactly when `ω` is nondegenerate
(`TauCeti.isContact_isotropicContactCovector_iff`), and the zero section
`q ↦ ((q, 0, 0), 0)` is isotropic. This is the model, at a point, of a neighbourhood of an isotropic
submanifold `N`: `U = T_x N`, `U^* × K` is the part of the normal space detected by the contact
pairing `v ↦ (dα (dι ·) v, α v)` (`Module.Dual.contactPairing`), and `S` is the conformal
symplectic normal space, the quotient by `T_x N` of its Levi orthogonal in `ker α_x`.

This file proves that every isotropic map has this normal form, realizing a prescribed lift of the
symplectic normal data. Let `t : S → V` take values in the Levi orthogonal of `f`,
`B (f u) (t w) = 0` and `a (t w) = 0`, with `B (t w) (t w') = ω w w'`. Then there is a linear
`s : U^* → V` with `a (s p) = 0`, `B (f u) (s p) = p u` and `B (t w) (s p) = 0`
(`Module.Dual.IsIsotropic.exists_contactPairing_eq_and_apply_eq_zero`), and for every such `s`
the map

`((q, p, z), w) ↦ f (q + ℓ p) + s p + t w + z r`, where `p' (ℓ p) = -½ B (s p) (s p')`,

(`Module.Dual.isotropicJetMap`, the one-jet normal form `Module.Dual.jetMap` of `f` plus `t`)
pulls `a` back to `dz` and `B` back to `dq ∧ dp + ω`. If moreover
`2 dim U + dim S + 1 = dim V`, it is a linear equivalence
(`Module.Dual.IsIsotropic.exists_linearEquiv_isotropicContact`). It is an explicit formula in
`f`, `s`, `t`, `B` and `r`, with no choice of basis, and it uses that `2` is invertible in `K`.

The canonical choice of normal data is the symplectic normal space
`W^⊥ ⧸ W` of `W = f(U)` in `(ker a, B)` (`LinearMap.SymplecticNormal`), with its induced form
(`LinearMap.IsRefl.symplecticNormalForm`). For every linear section `l` of the quotient map
`W^⊥ → W^⊥ ⧸ W`, the normal form with `S = W^⊥ ⧸ W` and `t` given by `l` exists
(`Module.Dual.IsIsotropic.exists_linearEquiv_symplecticNormal`): it restricts to `f` on the zero
section, pulls back `a` and `B` to the model, and sends `(0, w)` to a representative of `w`. So
it induces the identity on symplectic normal spaces. This is the pointwise first-order input of
the isotropic neighbourhood theorem of contact geometry, in which normal forms along two isotropic
submanifolds are compared through an isomorphism of their conformal symplectic normal bundles.
Unlike the extension of a prescribed normal map by Witt's theorem
(`LinearMap.IsAlt.exists_linearEquiv_extend_symplecticNormal_of_hyperplane`), the normal form here
is an explicit formula in its data.

## Main declarations

* `Module.Dual.IsIsotropic`: isotropic linear maps.
* `TauCeti.isotropicContactCovector`, `TauCeti.isotropicContactBilinForm`: the linear model.
* `TauCeti.isContact_isotropicContactCovector_iff`: the model is contact exactly when `ω` is
  nondegenerate.
* `Module.Dual.isotropicJetMap`: the explicit normal form.
* `Module.Dual.IsIsotropic.exists_linearEquiv_isotropicContact`: the linear normal form along an
  isotropic subspace, for prescribed normal data.
* `Module.Dual.IsIsotropic.exists_linearEquiv_symplecticNormal`: the normal form with the
  symplectic normal space as normal data.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the conformal symplectic normal bundle and the isotropic neighbourhood
  theorem).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

open Module

namespace Module.Dual

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  {a : Module.Dual K V} {B : LinearMap.BilinForm K V} {f : U →ₗ[K] V}

/-- A linear map `f : U → V` is **isotropic** for a covector `a` and a bilinear form `B` on `V`
when it is injective, takes values in `ker a`, and `B` vanishes on its image. For an isotropic
submanifold `N` of a contact manifold `(M, α)`, the differential of the inclusion at `x` is
isotropic for `α_x` and `dα_x`. -/
structure IsIsotropic (a : Module.Dual K V) (B : LinearMap.BilinForm K V) (f : U →ₗ[K] V) :
    Prop where
  /-- An isotropic map is injective. -/
  injective : Function.Injective f
  /-- An isotropic map takes values in `ker a`. -/
  apply_eq_zero (u : U) : a (f u) = 0
  /-- The bilinear form vanishes on the image of an isotropic map. -/
  apply_apply_eq_zero (u u' : U) : B (f u) (f u') = 0

/-- A Legendrian map is isotropic. -/
theorem IsLegendrian.isIsotropic (hf : a.IsLegendrian B f) : a.IsIsotropic B f :=
  ⟨hf.injective, hf.apply_eq_zero, hf.apply_apply_eq_zero⟩

/-- **Legendrian maps are the isotropic maps of maximal dimension**: a linear map is Legendrian
exactly when it is isotropic and `2 dim U + 1 = dim V`. -/
theorem isLegendrian_iff_isIsotropic :
    a.IsLegendrian B f ↔ a.IsIsotropic B f ∧ 2 * finrank K U + 1 = finrank K V :=
  ⟨fun hf ↦ ⟨hf.isIsotropic, hf.two_mul_finrank_add_one⟩,
    fun ⟨hf, hd⟩ ↦ ⟨hf.injective, hf.apply_eq_zero, hf.apply_apply_eq_zero, hd⟩⟩

/-- **The dimension bound for isotropic maps.** If `a` is contact for `B`, an isotropic map has a
source of dimension at most `(dim V - 1) / 2`. -/
theorem IsIsotropic.two_mul_finrank_add_one_le [FiniteDimensional K V] (h : a.IsContact B)
    (hf : a.IsIsotropic B f) : 2 * finrank K U + 1 ≤ finrank K V := by
  have hle := h.two_mul_finrank_add_one_le (W := LinearMap.range f)
    (by rintro _ ⟨u, rfl⟩; exact LinearMap.mem_ker.2 (hf.apply_eq_zero u))
    (by rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩; exact hf.apply_apply_eq_zero u u')
  rwa [LinearMap.finrank_range_of_inj hf.injective] at hle

/-- The contact pairing of an isotropic map vanishes on its image. -/
theorem IsIsotropic.contactPairing_apply (hf : a.IsIsotropic B f) (u : U) :
    a.contactPairing B f (f u) = 0 :=
  Prod.ext (LinearMap.ext fun u' ↦ by simpa using hf.apply_apply_eq_zero u' u)
    (by simpa using hf.apply_eq_zero u)

end Module.Dual

namespace TauCeti

section Model

variable (K U S : Type*) [CommRing K] [AddCommGroup U] [Module K U] [AddCommGroup S] [Module K S]

/-- The **isotropic contact covector** `dz` on `(U × U^* × K) × S`, with coordinates
`((q, p, z), w)`: the one-jet contact covector `TauCeti.jetContactCovector` on the first factor. -/
def isotropicContactCovector : Module.Dual K ((U × Module.Dual K U × K) × S) :=
  jetContactCovector K U ∘ₗ LinearMap.fst K _ S

@[simp]
theorem isotropicContactCovector_apply (x : (U × Module.Dual K U × K) × S) :
    isotropicContactCovector K U S x = x.1.2.2 := by
  simp [isotropicContactCovector]

variable {S} (ω : LinearMap.BilinForm K S)

/-- The **isotropic contact bilinear form** `dq ∧ dp + ω` on `(U × U^* × K) × S`, with coordinates
`((q, p, z), w)`: `(((q, p, z), w), ((q', p', z'), w')) ↦ p' q - p q' + ω w w'`. It is the sum of
the one-jet contact bilinear form `TauCeti.jetContactBilinForm` on the first factor and `ω` on the
second. -/
def isotropicContactBilinForm : LinearMap.BilinForm K ((U × Module.Dual K U × K) × S) :=
  (jetContactBilinForm K U).compl₁₂ (LinearMap.fst K _ S) (LinearMap.fst K _ S) +
    ω.compl₁₂ (LinearMap.snd K _ S) (LinearMap.snd K _ S)

@[simp]
theorem isotropicContactBilinForm_apply (x y : (U × Module.Dual K U × K) × S) :
    isotropicContactBilinForm K U ω x y = jetContactBilinForm K U x.1 y.1 + ω x.2 y.2 :=
  (rfl)

variable {K U ω}

/-- The isotropic contact bilinear form of an alternating form is alternating. -/
theorem isAlt_isotropicContactBilinForm (hω : ω.IsAlt) :
    (isotropicContactBilinForm K U ω).IsAlt := fun x ↦ by
  rw [isotropicContactBilinForm_apply, isAlt_jetContactBilinForm K U x.1, hω x.2, add_zero]

end Model

variable {K U S : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup S] [Module K S]
  {ω : LinearMap.BilinForm K S}

/-- **The isotropic model is contact exactly when `ω` is nondegenerate.** On the kernel of the
covector the model form is the sum of the one-jet form, which is nondegenerate there, and `ω`. -/
theorem isContact_isotropicContactCovector_iff :
    (isotropicContactCovector K U S).IsContact (isotropicContactBilinForm K U ω) ↔
      ω.Nondegenerate := by
  have hJ := (isContact_jetContactCovector K U).nondegenerate_restrict
  have hne : isotropicContactCovector K U S ≠ 0 := fun h0 ↦ by
    simpa using LinearMap.congr_fun h0 ((0, 0, 1), 0)
  -- Vectors of the kernel of the model are pairs of a kernel vector of `dz` and a vector of `S`.
  have hz (x : (U × Module.Dual K U × K) × S)
      (hx : x ∈ LinearMap.ker (isotropicContactCovector K U S)) :
      x.1 ∈ LinearMap.ker (jetContactCovector K U) := by
    simpa using hx
  have hy (y : LinearMap.ker (jetContactCovector K U)) :
      ((y.val, 0) : (U × Module.Dual K U × K) × S) ∈
        LinearMap.ker (isotropicContactCovector K U S) := by
    simpa using (jetContactCovector_apply K U y.val).symm.trans (LinearMap.mem_ker.1 y.property)
  rw [Module.Dual.isContact_def, and_iff_right hne]
  refine ⟨fun ⟨hl, hr⟩ ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩,
    fun ⟨hl, hr⟩ ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have := hl ⟨(0, w), by simp⟩ fun y ↦ by simp [hw]
    simpa using congrArg (fun x ↦ x.val.2) this
  · have := hr ⟨(0, w), by simp⟩ fun y ↦ by simp [hw]
    simpa using congrArg (fun x ↦ x.val.2) this
  · have h1 := hJ.1 ⟨x.val.1, hz _ x.property⟩ fun y ↦ by
      simpa using hx ⟨(y.val, 0), hy y⟩
    have h2 := hl x.val.2 fun w ↦ by simpa using hx ⟨(0, w), by simp⟩
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) h2)
  · have h1 := hJ.2 ⟨x.val.1, hz _ x.property⟩ fun y ↦ by
      simpa using hx ⟨(y.val, 0), hy y⟩
    have h2 := hr x.val.2 fun w ↦ by simpa using hx ⟨(0, w), by simp⟩
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) h2)

/-- The Reeb vector of the isotropic model is `∂_z = ((0, 0, 1), 0)`. -/
@[simp]
theorem reebVector_isotropicContactCovector [FiniteDimensional K U] [FiniteDimensional K S]
    (hω : ω.Nondegenerate) :
    (isotropicContactCovector K U S).reebVector (isotropicContactBilinForm K U ω) =
      ((0, 0, 1), 0) :=
  (isContact_isotropicContactCovector_iff.2 hω).eq_reebVector_iff.2 ⟨by simp, fun w _ ↦ by simp⟩
    |>.symm

/-- The zero section `q ↦ ((q, 0, 0), 0)` of the isotropic model is isotropic. -/
theorem isIsotropic_isotropicContactCovector_inl_comp_inl :
    (isotropicContactCovector K U S).IsIsotropic (isotropicContactBilinForm K U ω)
      (LinearMap.inl K _ S ∘ₗ LinearMap.inl K U (Module.Dual K U × K)) where
  injective := LinearMap.inl_injective.comp LinearMap.inl_injective
  apply_eq_zero _ := by simp
  apply_apply_eq_zero _ _ := by simp

end TauCeti

namespace Module.Dual

open TauCeti

variable {K U V S : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup S] [Module K S] {a : Module.Dual K V} {B : LinearMap.BilinForm K V}
  {f : U →ₗ[K] V} {ω : LinearMap.BilinForm K S} {s : Module.Dual K U →ₗ[K] V} {t : S →ₗ[K] V}

/-! ### Sections of the contact pairing orthogonal to the normal data -/

/-- If `t : S → V` takes values in the Levi orthogonal of an isotropic map `f` and pulls `B` back
to a nondegenerate form, then `f` and `t` together embed `U × S` into `ker a`. -/
theorem IsIsotropic.injective_coprod (hB : B.IsAlt) (hf : a.IsIsotropic B f)
    (ht : ∀ w, a.contactPairing B f (t w) = 0) (htt : ∀ w w', B (t w) (t w') = ω w w')
    (hω : ω.Nondegenerate) : Function.Injective (f.coprod t) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have htf (w : S) (u : U) : B (t w) (f u) = 0 := by
    rw [← hB.neg_eq, neg_eq_zero]
    simpa using LinearMap.congr_fun (congrArg Prod.fst (ht w)) u
  -- Pairing with `t w'` kills `f x.1` and leaves `ω w' x.2`.
  have h2 : x.2 = 0 := hω.2 x.2 fun w' ↦ by
    simpa [htf, htt] using congrArg (B (t w')) hx
  have h1 : f x.1 = 0 := by simpa [h2] using hx
  exact Prod.ext (hf.injective (h1.trans (map_zero f).symm)) h2

/-- **Sections of the contact pairing orthogonal to prescribed normal data.** Let `f` be isotropic
for a contact covector `a` of an alternating form `B`, and let `t : S → V` take values in the Levi
orthogonal of `f` and pull `B` back to a nondegenerate form `ω`. Then there is a linear
`s : U^* → V` with `a (s p) = 0`, `B (f u) (s p) = p u` and `B (t w) (s p) = 0`. -/
theorem IsIsotropic.exists_contactPairing_eq_and_apply_eq_zero [FiniteDimensional K V]
    (hB : B.IsAlt) (h : a.IsContact B) (hf : a.IsIsotropic B f)
    (ht : ∀ w, a.contactPairing B f (t w) = 0) (htt : ∀ w w', B (t w) (t w') = ω w w')
    (hω : ω.Nondegenerate) :
    ∃ s : Module.Dual K U →ₗ[K] V,
      (∀ p, a.contactPairing B f (s p) = (p, 0)) ∧ ∀ w p, B (t w) (s p) = 0 := by
  -- `f` and `t` embed `U × S` into `ker a`, so every functional on `U × S` extends to `ker a`.
  set g : U × S →ₗ[K] LinearMap.ker a := (f.coprod t).codRestrict _ fun x ↦ by
    simpa [hf.apply_eq_zero] using congrArg Prod.snd (ht x.2)
  have hg : Function.Injective g := fun x y hxy ↦
    hf.injective_coprod hB ht htt hω (congrArg Subtype.val hxy)
  obtain ⟨R, hR⟩ := g.dualMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (LinearMap.dualMap_surjective_of_injective hg))
  -- The functionals on `ker a` are represented by `B`, which is nondegenerate there.
  have hN := h.nondegenerate_restrict.flip
  set T := ((B.restrict (LinearMap.ker a)).flip.toDual hN).symm
  have key (x : U × S) (φ : Module.Dual K (U × S)) : B (f x.1 + t x.2) (T (R φ)) = φ x := by
    have h1 := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hN) (R φ) (g x)
    have h2 := LinearMap.congr_fun (LinearMap.congr_fun hR φ) x
    rw [LinearMap.comp_apply, LinearMap.dualMap_apply, LinearMap.id_apply] at h2
    rw [LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply, h2] at h1
    rw [← h1]
    simp [g, T]
  refine ⟨(LinearMap.ker a).subtype ∘ₗ T.toLinearMap ∘ₗ R ∘ₗ (LinearMap.fst K U S).dualMap,
    fun p ↦ Prod.ext (LinearMap.ext fun u ↦ ?_) ?_, fun w p ↦ ?_⟩
  · simpa using key (u, 0) ((LinearMap.fst K U S).dualMap p)
  · simp
  · simpa using key (0, w) ((LinearMap.fst K U S).dualMap p)

/-! ### The explicit normal form -/

section IsotropicJetMap

variable [FiniteDimensional K U]

variable (a B f s t) in
/-- The **isotropic normal form** of `f` built from linear maps `s : U^* → V` and `t : S → V`:

`((q, p, z), w) ↦ f (q + ℓ p) + s p + t w + z r`,

where `r` is the Reeb vector of `a` and `ℓ p ∈ U` is determined by
`p' (ℓ p) = -½ B (s p) (s p')`. It is the one-jet normal form `Module.Dual.jetMap` of `f` on the
first factor plus `t` on the second. When `f` is isotropic, `s` is a section of the contact
pairing over `U^* × {0}` and `t` lifts symplectic normal data orthogonally to `s`, it pulls `a`
and `B` back to the isotropic model (`Module.Dual.IsIsotropic.apply_isotropicJetMap`,
`Module.Dual.IsIsotropic.apply_isotropicJetMap_isotropicJetMap`). -/
noncomputable def isotropicJetMap : (U × Module.Dual K U × K) × S →ₗ[K] V :=
  a.jetMap B f s ∘ₗ LinearMap.fst K _ S + t ∘ₗ LinearMap.snd K _ S

theorem isotropicJetMap_apply (x : (U × Module.Dual K U × K) × S) :
    a.isotropicJetMap B f s t x = a.jetMap B f s x.1 + t x.2 :=
  (rfl)

/-- The isotropic normal form restricts to `f` on the zero section. -/
@[simp]
theorem isotropicJetMap_inl_inl (q : U) : a.isotropicJetMap B f s t ((q, 0, 0), 0) = f q := by
  simp [isotropicJetMap_apply]

/-- The isotropic normal form restricts to `t` on the normal factor `S`. -/
@[simp]
theorem isotropicJetMap_inr (w : S) : a.isotropicJetMap B f s t (0, w) = t w := by
  simp [isotropicJetMap_apply, jetMap_apply]

variable (hs : ∀ p, a.contactPairing B f (s p) = (p, 0)) (ht : ∀ w, a.contactPairing B f (t w) = 0)
include hs ht

/-- The isotropic normal form pulls `a` back to `dz`. -/
theorem IsIsotropic.apply_isotropicJetMap [FiniteDimensional K V] (h : a.IsContact B)
    (hf : a.IsIsotropic B f) (x : (U × Module.Dual K U × K) × S) :
    a (a.isotropicJetMap B f s t x) = x.1.2.2 := by
  have hsa : a (s x.1.2.1) = 0 := by simpa using congrArg Prod.snd (hs x.1.2.1)
  have hta : a (t x.2) = 0 := by simpa using congrArg Prod.snd (ht x.2)
  simp [isotropicJetMap_apply, jetMap_apply, hf.apply_eq_zero, hsa, hta, h.apply_reebVector]

/-- The isotropic normal form carries the contact pairing to the projection
`((q, p, z), w) ↦ (p, z)`. -/
theorem IsIsotropic.contactPairing_isotropicJetMap [FiniteDimensional K V] (hB : B.IsAlt)
    (h : a.IsContact B) (hf : a.IsIsotropic B f) (x : (U × Module.Dual K U × K) × S) :
    a.contactPairing B f (a.isotropicJetMap B f s t x) = x.1.2 := by
  rw [isotropicJetMap_apply, jetMap_apply, map_add, map_add, map_add, hf.contactPairing_apply,
    zero_add, hs, ht, add_zero, map_smul]
  refine Prod.ext (LinearMap.ext fun u ↦ ?_) ?_
  · simp [h.apply_reebVector_right hB]
  · simp [h.apply_reebVector]

/-- **The isotropic normal form pulls `B` back to `dq ∧ dp + ω`.** The Reeb vector is
`B`-orthogonal to everything, `B (f u) (s p) = p u`, the normal data `t` is orthogonal to `f` and
to `s`, and the correction `ℓ` cancels the values `B (s p) (s p')`. -/
theorem IsIsotropic.apply_isotropicJetMap_isotropicJetMap [FiniteDimensional K V]
    [NeZero (2 : K)] (hB : B.IsAlt) (h : a.IsContact B) (hf : a.IsIsotropic B f)
    (hts : ∀ w p, B (t w) (s p) = 0) (htt : ∀ w w', B (t w) (t w') = ω w w')
    (x y : (U × Module.Dual K U × K) × S) :
    B (a.isotropicJetMap B f s t x) (a.isotropicJetMap B f s t y) =
      isotropicContactBilinForm K U ω x y := by
  have hsB (u : U) (p : Module.Dual K U) : B (f u) (s p) = p u := by
    simpa using LinearMap.congr_fun (congrArg Prod.fst (hs p)) u
  have hsB' (u : U) (p : Module.Dual K U) : B (s p) (f u) = -p u := by
    rw [← hB.neg_eq, hsB]
  have htB (u : U) (w : S) : B (f u) (t w) = 0 := by
    simpa using LinearMap.congr_fun (congrArg Prod.fst (ht w)) u
  have htB' (u : U) (w : S) : B (t w) (f u) = 0 := by
    rw [← hB.neg_eq, htB, neg_zero]
  have hst (p : Module.Dual K U) (w : S) : B (s p) (t w) = 0 := by
    rw [← hB.neg_eq, hts, neg_zero]
  have hβ : B (s y.1.2.1) (s x.1.2.1) = -B (s x.1.2.1) (s y.1.2.1) := (hB.neg_eq _ _).symm
  have h2 : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
  simp only [isotropicJetMap_apply, jetMap_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, hf.apply_apply_eq_zero, hsB, hsB', htB, htB', hst, hts, htt,
    h.apply_reebVector_left hB, h.apply_reebVector_right hB, apply_evalEquiv_symm_apply,
    LinearMap.compl₁₂_apply, smul_eq_mul, mul_zero, add_zero, zero_add,
    isotropicContactBilinForm_apply, jetContactBilinForm_apply]
  linear_combination (2 : K)⁻¹ * hβ - B (s x.1.2.1) (s y.1.2.1) * h2

/-- The isotropic normal form is injective when `ω` is nondegenerate, since it pulls `a` and `B`
back to the isotropic model, which is then contact. -/
theorem IsIsotropic.injective_isotropicJetMap [FiniteDimensional K V] [NeZero (2 : K)]
    (hB : B.IsAlt) (h : a.IsContact B) (hf : a.IsIsotropic B f)
    (hts : ∀ w p, B (t w) (s p) = 0) (htt : ∀ w w', B (t w) (t w') = ω w w')
    (hω' : ω.Nondegenerate) : Function.Injective (a.isotropicJetMap B f s t) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have hω : ω.IsAlt := fun w ↦ (htt w w).symm.trans (hB _)
  have hmodel := ((Module.Dual.isContact_iff_of_isRefl
    (isAlt_isotropicContactBilinForm (K := K) (U := U) hω).isRefl).1
      (isContact_isotropicContactCovector_iff.2 hω')).2
  refine hmodel x ?_ fun y _ ↦ ?_
  · rw [isotropicContactCovector_apply, ← hf.apply_isotropicJetMap hs ht h, hx, map_zero]
  · rw [← hf.apply_isotropicJetMap_isotropicJetMap hs ht hB h hts htt, hx, map_zero,
      LinearMap.zero_apply]

/-- The isotropic normal form is a linear isomorphism onto `V` when
`2 dim U + dim S + 1 = dim V`. -/
theorem IsIsotropic.bijective_isotropicJetMap [FiniteDimensional K V] [NeZero (2 : K)]
    [FiniteDimensional K S] (hB : B.IsAlt) (h : a.IsContact B) (hf : a.IsIsotropic B f)
    (hts : ∀ w p, B (t w) (s p) = 0) (htt : ∀ w w', B (t w) (t w') = ω w w')
    (hω' : ω.Nondegenerate) (hd : 2 * finrank K U + finrank K S + 1 = finrank K V) :
    Function.Bijective (a.isotropicJetMap B f s t) := by
  have hinj := hf.injective_isotropicJetMap hs ht hB h hts htt hω'
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [Module.finrank_prod, Module.finrank_prod_dual_prod_self, ← hd]
  omega

end IsotropicJetMap

/-! ### The normal form -/

/-- **Linear normal form along an isotropic subspace.** Let `a` be contact for an alternating form
`B` on a finite-dimensional space `V`, let `f : U → V` be isotropic, and let `t : S → V` take
values in the Levi orthogonal of `f` (`a (t w) = 0` and `B (f u) (t w) = 0`) and pull `B` back to
a nondegenerate form `ω` on `S`, which is then alternating. If `2 dim U + dim S + 1 = dim V`,
there is a linear equivalence `e : (U × U^* × K) × S ≃ V` which restricts to `f` on the zero
section and to `t` on `S`, pulls `a` back to `dz` and pulls `B` back to `dq ∧ dp + ω`. One such
equivalence is the explicit `Module.Dual.isotropicJetMap`. -/
theorem IsIsotropic.exists_linearEquiv_isotropicContact [FiniteDimensional K V] [NeZero (2 : K)]
    (hB : B.IsAlt) (h : a.IsContact B) (hf : a.IsIsotropic B f)
    (ht : ∀ w, a.contactPairing B f (t w) = 0) (htt : ∀ w w', B (t w) (t w') = ω w w')
    (hω' : ω.Nondegenerate) (hd : 2 * finrank K U + finrank K S + 1 = finrank K V) :
    ∃ e : ((U × Module.Dual K U × K) × S) ≃ₗ[K] V,
      e.toLinearMap ∘ₗ LinearMap.inl K _ S ∘ₗ LinearMap.inl K U _ = f ∧
        e.toLinearMap ∘ₗ LinearMap.inr K _ S = t ∧
          a ∘ₗ e.toLinearMap = isotropicContactCovector K U S ∧
            B.compl₁₂ e.toLinearMap e.toLinearMap = isotropicContactBilinForm K U ω := by
  have hfc := hf.injective_coprod hB ht htt hω'
  have : FiniteDimensional K U := Module.Finite.of_injective (f.coprod t ∘ₗ LinearMap.inl K U S)
    (hfc.comp LinearMap.inl_injective)
  have : FiniteDimensional K S := Module.Finite.of_injective (f.coprod t ∘ₗ LinearMap.inr K U S)
    (hfc.comp LinearMap.inr_injective)
  obtain ⟨s, hs, hts⟩ := hf.exists_contactPairing_eq_and_apply_eq_zero hB h ht htt hω'
  refine ⟨LinearEquiv.ofBijective _ (hf.bijective_isotropicJetMap hs ht hB h hts htt hω' hd),
    LinearMap.ext fun q ↦ ?_, LinearMap.ext fun w ↦ ?_, LinearMap.ext fun x ↦ ?_,
    LinearMap.ext₂ fun x y ↦ ?_⟩
  · exact isotropicJetMap_inl_inl q
  · exact isotropicJetMap_inr w
  · simpa using hf.apply_isotropicJetMap hs ht h x
  · simpa using hf.apply_isotropicJetMap_isotropicJetMap hs ht hB h hts htt x y

/-! ### The symplectic normal space as normal data -/

/-- **Linear normal form along an isotropic subspace, with the symplectic normal space as normal
data.** Let `a` be contact for an alternating form `B` on a finite-dimensional space `V`, let
`f : U → V` be isotropic, and let `W` be its image read in `ker a`. The symplectic normal space
`W^⊥ ⧸ W` of `W` for the restriction of `B` to `ker a` carries the induced form `ω_W`. For every
linear section `l` of the quotient map `W^⊥ → W^⊥ ⧸ W`, there is a linear equivalence
`e : (U × U^* × K) × (W^⊥ ⧸ W) ≃ V` which restricts to `f` on the zero section, sends `(0, w)` to
the representative `l w` of `w`, pulls `a` back to `dz` and pulls `B` back to `dq ∧ dp + ω_W`. In
particular `e` induces the identity on symplectic normal spaces. -/
theorem IsIsotropic.exists_linearEquiv_symplecticNormal [FiniteDimensional K V] [NeZero (2 : K)]
    (hB : B.IsAlt) (h : a.IsContact B) (hf : a.IsIsotropic B f)
    {W : Submodule K (LinearMap.ker a)}
    (hW : W = (LinearMap.range f).comap (LinearMap.ker a).subtype)
    (l : LinearMap.SymplecticNormal (B.domRestrict₁₂ (LinearMap.ker a) (LinearMap.ker a)) W →ₗ[K]
      W.orthogonalBilin (B.domRestrict₁₂ (LinearMap.ker a) (LinearMap.ker a)))
    (hl : ∀ w, Submodule.Quotient.mk (l w) = w) :
    ∃ e : ((U × Module.Dual K U × K) ×
        LinearMap.SymplecticNormal (B.domRestrict₁₂ (LinearMap.ker a) (LinearMap.ker a)) W) ≃ₗ[K]
          V,
      e.toLinearMap ∘ₗ LinearMap.inl K _ _ ∘ₗ LinearMap.inl K U _ = f ∧
        e.toLinearMap ∘ₗ LinearMap.inr K _ _ =
            (LinearMap.ker a).subtype ∘ₗ (W.orthogonalBilin _).subtype ∘ₗ l ∧
          a ∘ₗ e.toLinearMap = isotropicContactCovector K U _ ∧
            B.compl₁₂ e.toLinearMap e.toLinearMap =
              isotropicContactBilinForm K U
                ((hB.isRefl.domRestrict (LinearMap.ker a)).symplecticNormalForm W) := by
  have hNalt : (B.domRestrict₁₂ (LinearMap.ker a) (LinearMap.ker a)).IsAlt := fun x ↦ by
    simpa [LinearMap.domRestrict₁₂_apply] using hB x
  have hN := hB.isRefl.domRestrict (LinearMap.ker a)
  -- `B` is nondegenerate on `ker a`, and `W` is isotropic there.
  have hinj : Function.Injective (B.domRestrict₁₂ (LinearMap.ker a) (LinearMap.ker a)) :=
    (injective_iff_map_eq_zero _).2 fun x hx ↦ h.nondegenerate_restrict.1 x fun y ↦ by
      simpa [LinearMap.domRestrict₁₂_apply] using LinearMap.congr_fun hx y
  have hWle : W ≤ W.orthogonalBilin (B.domRestrict₁₂ (LinearMap.ker a) (LinearMap.ker a)) := by
    intro y hy x hx
    simp only [hW, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hy hx
    obtain ⟨u, hu⟩ := hy
    obtain ⟨u', hu'⟩ := hx
    simpa [LinearMap.domRestrict₁₂_apply, ← hu, ← hu'] using hf.apply_apply_eq_zero u' u
  have hω' : ((hN.symplecticNormalForm W)).Nondegenerate :=
    (hNalt.isAlt_symplecticNormalForm.isRefl.nondegenerate_iff_separatingLeft).2
      (LinearMap.separatingLeft_iff_linear_nontrivial.2 fun x hx ↦
        hN.injective_symplecticNormalForm hinj (finrank_self K) (hx.trans (map_zero _).symm))
  -- The representatives `l w` lie in the Levi orthogonal of `f` and pull `B` back to `ω_W`.
  have ht (w) : a.contactPairing B f
      (((LinearMap.ker a).subtype ∘ₗ (W.orthogonalBilin _).subtype ∘ₗ l) w) = 0 := by
    refine Prod.ext (LinearMap.ext fun u ↦ ?_) ?_
    · have := (l w).property ⟨f u, LinearMap.mem_ker.2 (hf.apply_eq_zero u)⟩ (by simp [hW])
      simpa [LinearMap.domRestrict₁₂_apply] using this
    · simp
  have htt (w w') : B (((LinearMap.ker a).subtype ∘ₗ (W.orthogonalBilin _).subtype ∘ₗ l) w)
      (((LinearMap.ker a).subtype ∘ₗ (W.orthogonalBilin _).subtype ∘ₗ l) w') =
        hN.symplecticNormalForm W w w' := by
    conv_rhs => rw [← hl w, ← hl w', LinearMap.IsRefl.symplecticNormalForm_mk]
    simp [LinearMap.domRestrict₁₂_apply]
  -- The dimension count `2 dim U + dim (W^⊥ ⧸ W) + 1 = dim V`.
  have hd : 2 * finrank K U + finrank K (LinearMap.SymplecticNormal
      (B.domRestrict₁₂ (LinearMap.ker a) (LinearMap.ker a)) W) + 1 = finrank K V := by
    have h1 := LinearMap.finrank_symplecticNormal_add_two_mul_finrank hinj (finrank_self K) hWle
    have h2 : finrank K W = finrank K U := by
      rw [hW, (Submodule.comapSubtypeEquivOfLe (p := LinearMap.range f) (q := LinearMap.ker a)
        (by rintro _ ⟨u, rfl⟩; exact LinearMap.mem_ker.2 (hf.apply_eq_zero u))).finrank_eq,
        LinearMap.finrank_range_of_inj hf.injective]
    have h3 := finrank_ker_add_one_of_ne_zero h.ne_zero
    omega
  exact hf.exists_linearEquiv_isotropicContact hB h ht htt hω' hd

end Module.Dual
