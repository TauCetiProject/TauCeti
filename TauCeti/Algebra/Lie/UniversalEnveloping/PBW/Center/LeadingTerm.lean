/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Center.Algebra
import TauCeti.LinearAlgebra.SymmetricAlgebra.DegreeFiltration

/-!
# Maps from the enveloping centre whose leading term is the symbol

Let `Φ : Z(U(L)) → S(L)^L` be a linear map that sends central elements of PBW degree below `n` to
invariants of degree below `n`, and that sends the symmetrization of every homogeneous invariant
`p` of degree `n` to `p` up to degree below `n`. Then `Φ` induces on associated graded pieces the
canonical symbol identification `Z_n / Z_{n-1} ≃ S^n(L)^L`
(`TauCeti.UniversalEnvelopingAlgebra.centerPBWGradedInvariantIso`): for a central element `z` of
PBW degree at most `n`, the degree-`n` homogeneous component of `Φ z` is the invariant attached to
the class of `z`. Read in the associated graded algebra of the centre, this is the canonical algebra
isomorphism `gr Z(U(L)) ≃ₐ S(L)^L`
(`TauCeti.UniversalEnvelopingAlgebra.centerPBWAssociatedGradedInvariantIso`) evaluated on the
symbol of `z`.

The Harish-Chandra–Chevalley isomorphisms `Z(U(L)) ≃ₐ S(L)^L`, semisimple and reductive, satisfy
both hypotheses; their instances are in the files defining them.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.sub_centerPBWGradedInvariantIso_mem_wordFiltrationPrevious`:
  `Φ z` agrees with the invariant attached to the class of `z` up to degree below `n`.
* `TauCeti.UniversalEnvelopingAlgebra.coe_decompose_eq_centerPBWGradedInvariantIso`: the degree-`n`
  homogeneous component of `Φ z` is the invariant attached to the class of `z`.
* `TauCeti.UniversalEnvelopingAlgebra.coe_decompose_eq_centerPBWAssociatedGradedInvariantIso`: the
  same component is the canonical isomorphism `gr Z(U(L)) ≃ₐ S(L)^L` at the symbol of `z`.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

open TauCeti.Algebra TauCeti.SymmetricAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "S" => _root_.SymmetricAlgebra R L

variable (Φ : Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L) →ₗ[R] lieInvariants R L L)
  (hΦ : ∀ {n : ℕ} {z : Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L)},
    (z : _root_.UniversalEnvelopingAlgebra R L) ∈ pbwFiltrationPrevious R L n →
    (Φ z : _root_.SymmetricAlgebra R L) ∈ wordFiltrationPrevious (_root_.SymmetricAlgebra.ι R L) n)
  (hlead : ∀ {n : ℕ} (hn : IsUnit (n.factorial : R)) (p : homogeneousSubmodule R L n)
    {z : Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L)},
    (z : _root_.UniversalEnvelopingAlgebra R L) = pbwHomogeneousSymmetrization R L n hn p →
    (Φ z : _root_.SymmetricAlgebra R L) - p ∈
      wordFiltrationPrevious (_root_.SymmetricAlgebra.ι R L) n)
include hΦ hlead

/-- **A map whose leading term is the symbol induces the symbol identification**: for a central
element `z` of PBW degree at most `n`, `Φ z` agrees with the homogeneous invariant attached to the
class of `z` by `Z_n / Z_{n-1} ≃ S^n(L)^L` up to degree below `n`. -/
theorem sub_centerPBWGradedInvariantIso_mem_wordFiltrationPrevious {n : ℕ}
    (hn : IsUnit (n.factorial : R)) (z : centerPBWFiltration R L n) :
    (Φ z : S) - centerPBWGradedInvariantIso R L n hn (Submodule.Quotient.mk z) ∈
      wordFiltrationPrevious (_root_.SymmetricAlgebra.ι R L) n := by
  set p := centerPBWGradedInvariantIso R L n hn (Submodule.Quotient.mk z)
  have hp := mem_homogeneousLieInvariant.mp p.property
  let w : Subalgebra.center R U :=
    ⟨pbwHomogeneousSymmetrization R L n hn ⟨p, hp.2⟩,
      pbwHomogeneousSymmetrization_mem_center R L n hn hp.1⟩
  -- `z` and the symmetrization `w` of its symbol have the same class
  have hzw : ((z : Subalgebra.center R U) : U) - w ∈ pbwFiltrationPrevious R L n := by
    have h : Submodule.Quotient.mk z = (centerPBWGradedInvariantIso R L n hn).symm p :=
      ((centerPBWGradedInvariantIso R L n hn).symm_apply_apply _).symm
    rw [centerPBWGradedInvariantIso_symm_apply, Submodule.Quotient.eq] at h
    have h' := mem_centerPBWFiltrationPrevious.mp (Submodule.mem_comap.mp h)
    rwa [Submodule.coe_subtype, Submodule.coe_sub, Subalgebra.coe_sub] at h'
  have h₁ := hΦ (z := (z : Subalgebra.center R U) - w) hzw
  have h₂ := hlead hn ⟨p, hp.2⟩ (z := w) rfl
  rw [map_sub, Subalgebra.coe_sub] at h₁
  convert add_mem h₁ h₂ using 1
  abel

/-- **The degree-`n` component of `Φ z` is the symbol of `z`**: for a central element `z` of PBW
degree at most `n`, the degree-`n` homogeneous component of `Φ z` is the invariant attached to the
class of `z` by `Z_n / Z_{n-1} ≃ S^n(L)^L`. -/
theorem coe_decompose_eq_centerPBWGradedInvariantIso {n : ℕ} (hn : IsUnit (n.factorial : R))
    (z : centerPBWFiltration R L n) :
    (DirectSum.decompose (homogeneousSubmodule R L) (Φ z : S) n : S) =
      centerPBWGradedInvariantIso R L n hn (Submodule.Quotient.mk z) :=
  coe_decompose_eq_of_sub_mem_wordFiltrationPrevious
    (mem_homogeneousLieInvariant.mp (SetLike.coe_mem _)).2
    (sub_centerPBWGradedInvariantIso_mem_wordFiltrationPrevious Φ hΦ hlead hn z)

/-- **`Φ` induces the canonical isomorphism `gr Z(U(L)) ≃ₐ S(L)^L`**: for a central element `z` of
PBW degree at most `n`, the degree-`n` homogeneous component of `Φ z` is the image of the symbol of
`z` under `TauCeti.UniversalEnvelopingAlgebra.centerPBWAssociatedGradedInvariantIso`. -/
theorem coe_decompose_eq_centerPBWAssociatedGradedInvariantIso
    (hR : ∀ n : ℕ, IsUnit (n.factorial : R)) {n : ℕ} (z : centerPBWFiltration R L n) :
    (DirectSum.decompose (homogeneousSubmodule R L) (Φ z : S) n : S) =
      centerPBWAssociatedGradedInvariantIso L hR
        ⟨centerPBWSymbol R L n (Submodule.Quotient.mk z),
          centerPBWSymbol_mem R L n (Submodule.Quotient.mk z)⟩ := by
  rw [centerPBWAssociatedGradedInvariantIso_symbol]
  exact coe_decompose_eq_centerPBWGradedInvariantIso Φ hΦ hlead (hR n) z

end TauCeti.UniversalEnvelopingAlgebra
