/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.WittVector.FrobeniusInverted
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.AlgebraicGeometry.Frobenius.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Frobenius-inverted Witt vectors do not see nilpotents

Let `X` be a scheme on which a prime `p` vanishes, `J` an ideal sheaf on `X` and
`ι : V(J) ⟶ X` its closed subscheme. Restricting Witt vectors to `V(J)` induces the map
`W(𝒪_X)[1/F] ⟶ ι_* W(𝒪_{V(J)})[1/F]` of sheaves of Frobenius-inverted Witt vectors
(`AlgebraicGeometry.Scheme.Hom.frobeniusInvertedWittVectorSheafMap` of `ι`). This file shows that it
is an isomorphism exactly when `J` is nil of bounded exponent over every affine open: for every
affine open `U` there is a `c` with `a ^ p ^ c = 0` for all `a ∈ J(U)`.

The exponent may depend on `U`. This is the difference with the isogeny convention, in which
restricting `WO_X ⟶ ι_* WO_{V(J)}` is an isomorphism up to bounded torsion exactly when a single
exponent works for all affine opens at once
(`AlgebraicGeometry.Scheme.IdealSheafData.isoModSerre_wittVectorSheafRestrict_iff`): an
isomorphism of sheaves is a local property, while being killed by one integer is not.

Consequently Frobenius-inverted Witt vectors do not see a nilpotent ideal sheaf, and on a locally
noetherian scheme they do not see the nilradical: `W(𝒪_X)[1/F] ⟶ ι_* W(𝒪_{X_red})[1/F]` is an
isomorphism. On a quasi-compact scheme this is the sheaf-level form of the insensitivity of
Frobenius-inverted Witt vector cohomology to nilpotents (Bhatt–Scholze, Lemma 11.43). For an
ideal sheaf that is nil but of unbounded exponent over some affine open the map is not an
isomorphism.

The proof is sectionwise. Over an affine open `U`, the inverse image `ι⁻¹ U` is affine, and the
map on sections is `W(f)[1/F]` for the surjection `f : Γ(X, U) → Γ(X, U) ⧸ J(U)`
(`AlgebraicGeometry.Scheme.Hom.frobeniusInvertedWittVectorSheafMap_app_comp_affineIso_hom`). By
`TauCeti.WittVector.FrobeniusInverted.map_injective_iff` it is bijective exactly when the kernel
`J(U)` is nil of bounded exponent. Isomorphisms of sheaves are detected on the basis of affine
opens (`TopCat.Sheaf.isIso_iff_isIso_basis`).

## Main results

* `isIso_frobeniusInvertedWittVectorSheafMap_subschemeι_iff` (in the namespace
  `AlgebraicGeometry.Scheme.IdealSheafData`): `W(𝒪_X)[1/F] ⟶ ι_* W(𝒪_{V(J)})[1/F]` is an
  isomorphism iff `J` is nil of bounded exponent over every affine open.
* `isIso_frobeniusInvertedWittVectorSheafMap_subschemeι_of_isNilpotent` (in the namespace
  `AlgebraicGeometry.Scheme.IdealSheafData`): it is an isomorphism for a nilpotent ideal sheaf.
* `AlgebraicGeometry.Scheme.isIso_frobeniusInvertedWittVectorSheafMap_nilradical_subschemeι`: on a
  locally noetherian scheme, `W(𝒪_X)[1/F] ⟶ ι_* W(𝒪_{X_red})[1/F]` is an isomorphism.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §11.5, Lemma 11.43.
* P. Berthelot, S. Bloch and H. Esnault, *On Witt vector cohomology for singular varieties*,
  Compos. Math. 143 (2007), Proposition 2.1.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable (p : ℕ) [hp : Fact p.Prime] {X : Scheme.{u}}

/-- Over an affine open `U`, the map `W(𝒪_X)[1/F] ⟶ ι_* W(𝒪_{V(J)})[1/F]` is bijective on
sections exactly when `J(U)` is nil of bounded exponent. -/
private theorem isIso_frobeniusInvertedWittVectorSheafMap_subschemeι_app_iff
    (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData) (U : X.AffineZariskiSite) :
    IsIso ((J.subschemeι.frobeniusInvertedWittVectorSheafMap p).hom.app (op U.toOpens)) ↔
      ∃ c : ℕ, ∀ a ∈ J.ideal ⟨U.toOpens, U.property⟩, a ^ p ^ c = 0 := by
  let eX := X.frobeniusInvertedWittVectorSheafAffineIso p U
  let eV := J.subscheme.frobeniusInvertedWittVectorSheafAffineIso p
    ⟨J.subschemeι ⁻¹ᵁ U.toOpens, U.property.preimage _⟩
  have h : ⇑eV.hom ∘ ⇑((J.subschemeι.frobeniusInvertedWittVectorSheafMap p).hom.app
      (op U.toOpens)) =
      ⇑(TauCeti.WittVector.FrobeniusInverted.map (J.subschemeι.app U.toOpens).hom) ∘ ⇑eX.hom :=
    funext fun x ↦ ConcreteCategory.congr_hom
      (J.subschemeι.frobeniusInvertedWittVectorSheafMap_app_comp_affineIso_hom p U) x
  -- Composing with the bijections `eX` and `eV` reduces the claim to `W(f)[1/F]`.
  refine ((ConcreteCategory.isIso_iff_bijective _).trans
    (((Function.Bijective.of_comp_iff'
      ((ConcreteCategory.isIso_iff_bijective eV.hom).1 inferInstance) _).symm.trans
      (congrArg Function.Bijective h).to_iff).trans
      (Function.Bijective.of_comp_iff _
        ((ConcreteCategory.isIso_iff_bijective eX.hom).1 inferInstance)))).trans ?_
  -- On sections, the map is `W(f)[1/F]` for the surjection `f : Γ(X, U) → Γ(V(J), ι⁻¹ U)`, whose
  -- kernel is `J(U)`.
  refine ⟨fun hb ↦ ?_, fun hc ↦ ⟨?_, TauCeti.WittVector.FrobeniusInverted.map_surjective _
    (J.subschemeι_app_surjective U)⟩⟩
  · rcases subsingleton_or_charP hX U.val with hU | hU
    · exact ⟨0, fun a _ ↦ Subsingleton.elim _ _⟩
    · rw [← ker_subschemeι_app]
      exact (TauCeti.WittVector.FrobeniusInverted.map_injective_iff _).1 hb.1
  · rcases subsingleton_or_charP hX U.val with hU | hU
    · -- Over the zero ring, every Frobenius-inverted Witt vector vanishes.
      intro z w _
      obtain ⟨n, x, y, rfl, rfl⟩ := RingHom.IterateColimit.exists_eq_mk₂ z w
      rw [Subsingleton.elim x y]
    · rw [← ker_subschemeι_app] at hc
      exact (TauCeti.WittVector.FrobeniusInverted.map_injective_iff _).2 hc

/-- **Frobenius-inverted Witt vectors do not see nilpotents of locally bounded exponent.** If `p`
vanishes on `X`, the map `W(𝒪_X)[1/F] ⟶ ι_* W(𝒪_{V(J)})[1/F]` induced by the closed subscheme
`ι : V(J) ⟶ X` is an isomorphism exactly when, over every affine open `U`, the ideal `J(U)` is nil
of bounded exponent: some `c` has `a ^ p ^ c = 0` for every `a ∈ J(U)`. -/
theorem isIso_frobeniusInvertedWittVectorSheafMap_subschemeι_iff (hX : (p : Γ(X, ⊤)) = 0)
    (J : X.IdealSheafData) :
    IsIso (J.subschemeι.frobeniusInvertedWittVectorSheafMap p) ↔
      ∀ U : X.affineOpens, ∃ c : ℕ, ∀ a ∈ J.ideal U, a ^ p ^ c = 0 := by
  refine ⟨fun _ U ↦ ?_, fun h ↦ TopCat.Sheaf.isIso_iff_isIso_basis
    (B := fun U : X.affineOpens ↦ U.val) X.isBasis_range_affineOpens
    fun U ↦ (isIso_frobeniusInvertedWittVectorSheafMap_subschemeι_app_iff p hX J
      ⟨U.val, U.property⟩).2 (h U)⟩
  have : IsIso ((sheafToPresheaf _ _).map (J.subschemeι.frobeniusInvertedWittVectorSheafMap p)) :=
    inferInstance
  exact (isIso_frobeniusInvertedWittVectorSheafMap_subschemeι_app_iff p hX J
    ⟨U.val, U.property⟩).1
    (NatIso.isIso_app_of_isIso
      ((sheafToPresheaf _ _).map (J.subschemeι.frobeniusInvertedWittVectorSheafMap p)) _)

/-- **Frobenius-inverted Witt vectors do not see a nilpotent ideal sheaf.** If `p` vanishes on `X`
and the ideal sheaf `J` is nilpotent, then `W(𝒪_X)[1/F] ⟶ ι_* W(𝒪_{V(J)})[1/F]` is an
isomorphism. -/
theorem isIso_frobeniusInvertedWittVectorSheafMap_subschemeι_of_isNilpotent
    (hX : (p : Γ(X, ⊤)) = 0) {J : X.IdealSheafData} (hJ : IsNilpotent J) :
    IsIso (J.subschemeι.frobeniusInvertedWittVectorSheafMap p) := by
  obtain ⟨n, hn⟩ := hJ
  -- `J ^ n = 0` and `n ≤ p ^ n`.
  exact (isIso_frobeniusInvertedWittVectorSheafMap_subschemeι_iff p hX J).2
    fun U ↦ ⟨n, fun _ ha ↦ pow_eq_zero_of_mem_ideal hn (Nat.lt_pow_self hp.out.one_lt).le U ha⟩

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme

variable (p : ℕ) [hp : Fact p.Prime] (X : Scheme.{u})

/-- **Frobenius-inverted Witt vectors do not see the nilradical.** On a locally noetherian scheme
`X` on which `p` vanishes, the map `W(𝒪_X)[1/F] ⟶ ι_* W(𝒪_{X_red})[1/F]` induced by the reduced
closed subscheme `ι : X_red ⟶ X`, cut out by the nilradical, is an isomorphism. -/
theorem isIso_frobeniusInvertedWittVectorSheafMap_nilradical_subschemeι [IsLocallyNoetherian X]
    (hX : (p : Γ(X, ⊤)) = 0) :
    IsIso (X.nilradical.subschemeι.frobeniusInvertedWittVectorSheafMap p) := by
  refine (X.nilradical.isIso_frobeniusInvertedWittVectorSheafMap_subschemeι_iff p hX).2 fun U ↦ ?_
  -- Over an affine open `U`, the nilradical of the noetherian ring `Γ(X, U)` is nilpotent.
  have := IsLocallyNoetherian.component_noetherian U
  obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical Γ(X, U)
  -- `n ≤ p ^ n`.
  exact ⟨n, fun _ ha ↦ Ideal.pow_eq_zero_of_mem hn (Nat.lt_pow_self hp.out.one_lt).le
    ((nilradical_ideal U).le ha)⟩

end AlgebraicGeometry.Scheme
