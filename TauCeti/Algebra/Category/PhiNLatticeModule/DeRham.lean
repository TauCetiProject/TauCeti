/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.Algebra.Category.PhiNLatticeModule.Filtration
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Tower
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.RingTheory.Perfectoid.BDeRham.AlgebraicClosure
public import TauCeti.RingTheory.Perfectoid.BDeRham.PadicComplex

/-!
# Filtered `(φ, N)`-modules over `ℂ_p`

Colmez and Nizioł's filtered `(φ, N)`-modules over `C` are the `(φ, N)`-modules with a lattice
`TauCeti.PhiNLatticeModule σ c A B` for the following coefficients. For a finite extension `K` of
`ℚ_p` inside the algebraic closure `PadicAlgCl p`, the field `C` is `ℂ_p`, and the maximal
unramified extension `Fⁿʳ` of the maximal unramified subfield `F` of `K` is the maximal unramified
extension `ℚ_p^{ur}` of `ℚ_p` inside `PadicAlgCl p`. So the coefficients are

* `L = ℚ_p^{ur}` (`TauCeti.maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)`) with its arithmetic
  Frobenius `σ` (`TauCeti.maximalUnramifiedFrobenius`), and `c = p`, so that `N φ = p φ N`;
* `A = B_dR⁺` and `B = B_dR`, Mathlib's `BDeRhamPlus 𝓞_ℂ_[p] p` and its fraction field
  `BDeRham 𝓞_ℂ_[p] p`, into which `PadicAlgCl p` embeds by `PadicAlgCl.toBDeRhamPlus`.

This is `TauCeti.DeRhamPhiNModule p`. An object is a finite-dimensional `ℚ_p^{ur}`-vector space
`M` with a bijective `σ`-semilinear Frobenius `φ`, a linear monodromy `N` with `N φ = p φ N`, and a
free full `B_dR⁺`-lattice in `B_dR ⊗ M`.

Filtered modules over `K` give such objects. Let `D` be a `K`-vector space with an exhaustive and
separated decreasing filtration `F`, for example `D = M_K` for a `(φ, N, G_K)`-module `M`, and let
`ε : PadicAlgCl p ⊗[K] D ≃ PadicAlgCl p ⊗[ℚ_p^{ur}] M` be a descent isomorphism, such as the one
given by semilinear Galois descent for a discrete action of `G_K`. Extending `ε` to `B_dR`
(`LinearEquiv.baseChangeOfTower`) and transporting the de Rham lattice
`Fil⁰ (B_dR ⊗[K] D) = ∑ᵢ t⁻ⁱ B_dR⁺ ⊗ F i` gives the object
`TauCeti.DeRhamPhiNModule.ofFilteredDescent`. The object does not depend on the uniformizer `t`
of `B_dR⁺` (`TauCeti.DeRhamPhiNModule.ofFilteredDescent_eq_of_irreducible`), for instance on the
choice of the system of `p`-power roots of unity defining Fontaine's `t = log [ε]`
(`TauCeti.PadicComplexInt.irreducible_bDeRhamLogarithm`), and it recovers the filtration:
`t⁻ⁱ ⊗ x` lies in it exactly when `x ∈ F i`. Maps of isocrystals compatible with filtered maps
over `PadicAlgCl p` give morphisms, and these are isomorphisms exactly when the filtered maps are
bijective and identify the filtrations.

## Main definitions

* `TauCeti.DeRhamPhiNModule p`: the category of filtered `(φ, N)`-modules over `ℂ_p`.
* `TauCeti.DeRhamPhiNModule.ofFilteredDescent`: the object attached to a filtered `K`-space with a
  descent isomorphism over `PadicAlgCl p`.
* `TauCeti.DeRhamPhiNModule.ofFilteredDescentHom`: the morphism attached to compatible maps.

## Main results

* `TauCeti.DeRhamPhiNModule.isNilpotent_monodromy`: the monodromy is nilpotent.
* `TauCeti.DeRhamPhiNModule.ofFilteredDescent_eq_of_irreducible`: the object does not depend on the
  uniformizer of `B_dR⁺` used to build it.
* `TauCeti.DeRhamPhiNModule.lattice_ofFilteredDescent`: the lattice is the image of
  `Fil⁰ (B_dR ⊗[K] D)`, for every uniformizer `t` of `B_dR⁺`.
* `TauCeti.DeRhamPhiNModule.zpow_neg_tmul_mem_lattice_ofFilteredDescent_iff`: the lattice
  recovers the filtration.
* `TauCeti.DeRhamPhiNModule.isIso_ofFilteredDescent_iff`: a morphism is an isomorphism exactly
  when the compatible map of filtered spaces is bijective and identifies every filtration step.

## References

* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II: The
  `C_st`-conjecture*, Duke Math. J. 174 (2025), §5.1 and §5.3.1.
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- **Filtered `(φ, N)`-modules over `ℂ_p`**, after Colmez and Nizioł: finite-dimensional vector
spaces `M` over the maximal unramified extension `ℚ_p^{ur}` of `ℚ_p` in `PadicAlgCl p`, with a
bijective Frobenius semilinear over the arithmetic Frobenius of `ℚ_p^{ur}`, a monodromy `N` with
`N φ = p φ N`, and a free full `B_dR⁺`-lattice in `B_dR ⊗[ℚ_p^{ur}] M`. -/
abbrev DeRhamPhiNModule :=
  PhiNLatticeModule.{u} (maximalUnramifiedFrobenius ℚ_[p] (PadicAlgCl p))
    (p : maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) (BDeRhamPlus 𝓞_ℂ_[p] p)
    (BDeRham 𝓞_ℂ_[p] p)

namespace DeRhamPhiNModule

variable {p}

/-- **The monodromy of a filtered `(φ, N)`-module over `ℂ_p` is nilpotent.** -/
theorem isNilpotent_monodromy (M : DeRhamPhiNModule.{u} p) : IsNilpotent M.monodromy :=
  PhiNLatticeModule.isNilpotent_monodromy (e := (p : ℚ_[p])) (fun h ↦ by
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt).ne' (mod_cast hp))
    (map_natCast _ p) M

variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {D D' : Type*} [AddCommGroup D]
  [Module K D] [AddCommGroup D'] [Module K D']
  {M M' : FiniteIsocrystal.{u} (maximalUnramifiedFrobenius ℚ_[p] (PadicAlgCl p))}
  (N : Module.End (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) M)
  (hN : ∀ x, N (M.frobenius x) =
    (p : maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) • M.frobenius (N x))
  (ε : PadicAlgCl p ⊗[K] D ≃ₗ[PadicAlgCl p]
    PadicAlgCl p ⊗[maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)] M)
  {t : BDeRhamPlus 𝓞_ℂ_[p] p} (ht : Irreducible t)
  {F : ℤ → Submodule K D} (hF : Antitone F) (hex : ⨆ i, F i = ⊤) (hsep : ⨅ i, F i = ⊥)

/-- **The filtered `(φ, N)`-module over `ℂ_p` of a filtered module with descent.** For a filtered
vector space `D` over `K` and a descent isomorphism
`ε : PadicAlgCl p ⊗[K] D ≃ PadicAlgCl p ⊗[ℚ_p^{ur}] M`, equip `M` with the monodromy `N` and the
image of the de Rham lattice `Fil⁰ (B_dR ⊗[K] D) = ∑ᵢ t⁻ⁱ B_dR⁺ ⊗ F i` under the extension of `ε`
to `B_dR`. Here `t` is any uniformizer of `B_dR⁺`, such as Fontaine's `t = log [ε]`
(`TauCeti.PadicComplexInt.irreducible_bDeRhamLogarithm`), and the object does not depend on it
(`TauCeti.DeRhamPhiNModule.ofFilteredDescent_eq_of_irreducible`). -/
noncomputable abbrev ofFilteredDescent : DeRhamPhiNModule.{u} p :=
  PhiNLatticeModule.ofFiltration N hN (ε.baseChangeOfTower (BDeRham 𝓞_ℂ_[p] p)) ht.ne_zero
    hF hex hsep

/-- `ofFilteredDescent` does not depend on the uniformizer of `B_dR⁺`. -/
theorem ofFilteredDescent_eq_of_irreducible {t' : BDeRhamPlus 𝓞_ℂ_[p] p} (ht' : Irreducible t') :
    ofFilteredDescent N hN ε ht hF hex hsep = ofFilteredDescent N hN ε ht' hF hex hsep :=
  PhiNLatticeModule.ofFiltration_eq_of_associated N hN _ ht.ne_zero hF hex hsep ht'.ne_zero
    (IsDiscreteValuationRing.associated_of_irreducible _ ht ht')

/-- The lattice of `ofFilteredDescent` is the image of the de Rham lattice
`Fil⁰ (B_dR ⊗[K] D) = ∑ᵢ t'⁻ⁱ B_dR⁺ ⊗ F i`, for any uniformizer `t'` of `B_dR⁺`, not only for the
one used to build the object. -/
theorem lattice_ofFilteredDescent {t' : BDeRhamPlus 𝓞_ℂ_[p] p} (ht' : Irreducible t') :
    (ofFilteredDescent N hN ε ht hF hex hsep).lattice =
      (filtrationLattice (BDeRham 𝓞_ℂ_[p] p) t' F).map
        ((ε.baseChangeOfTower (BDeRham 𝓞_ℂ_[p] p)).restrictScalars
          (BDeRhamPlus 𝓞_ℂ_[p] p)).toLinearMap := by
  rw [PhiNLatticeModule.lattice_ofFiltration, filtrationLattice_eq_of_associated
    (IsDiscreteValuationRing.associated_of_irreducible _ ht' ht)]

/-- **The lattice recovers the filtration**: for any uniformizer `t'` of `B_dR⁺`, the image of
`t'⁻ⁱ ⊗ x` lies in the lattice of `ofFilteredDescent` exactly when `x ∈ F i`. -/
theorem zpow_neg_tmul_mem_lattice_ofFilteredDescent_iff {t' : BDeRhamPlus 𝓞_ℂ_[p] p}
    (ht' : Irreducible t') {i : ℤ} {x : D} :
    ε.baseChangeOfTower (BDeRham 𝓞_ℂ_[p] p)
        ((algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p) t' ^ (-i)) ⊗ₜ[K] x) ∈
        (ofFilteredDescent N hN ε ht hF hex hsep).lattice ↔
      x ∈ F i := by
  rw [lattice_ofFilteredDescent N hN ε ht hF hex hsep ht',
    ← PhiNLatticeModule.lattice_ofFiltration N hN _ ht'.ne_zero hF hex hsep]
  exact PhiNLatticeModule.zpow_neg_tmul_mem_lattice_ofFiltration_iff N hN _ ht'.ne_zero hF hex hsep
    ht'.not_isUnit

variable (N' : Module.End (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) M')
  (hN' : ∀ x, N' (M'.frobenius x) =
    (p : maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) • M'.frobenius (N' x))
  (ε' : PadicAlgCl p ⊗[K] D' ≃ₗ[PadicAlgCl p]
    PadicAlgCl p ⊗[maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)] M')
  {G : ℤ → Submodule K D'} (hG : Antitone G) (hex' : ⨆ i, G i = ⊤) (hsep' : ⨅ i, G i = ⊥)

/-- **Morphisms from filtered maps.** A map of isocrystals `f` commuting with the monodromies, and
a filtered map `g : D → D'` whose scalar extension corresponds to that of `f` over `PadicAlgCl p`
under the descent isomorphisms, give a morphism of the filtered `(φ, N)`-modules over `ℂ_p`. -/
noncomputable def ofFilteredDescentHom (f : M ⟶ M') (g : D →ₗ[K] D')
    (hn : ∀ x, f.hom (N x) = N' (f.hom x))
    (he : ∀ z, f.hom.baseChange (PadicAlgCl p) (ε z) = ε' (g.baseChange (PadicAlgCl p) z))
    (hg : ∀ i, F i ≤ (G i).comap g) :
    ofFilteredDescent N hN ε ht hF hex hsep ⟶ ofFilteredDescent N' hN' ε' ht hG hex' hsep' :=
  PhiNLatticeModule.ofFiltrationHom N hN _ _ hF hex hsep N' hN' _ hG hex' hsep' f g hn
    (LinearEquiv.baseChange_baseChangeOfTower_apply he) hg

@[simp]
theorem hom_ofFilteredDescentHom (f : M ⟶ M') (g : D →ₗ[K] D')
    (hn : ∀ x, f.hom (N x) = N' (f.hom x))
    (he : ∀ z, f.hom.baseChange (PadicAlgCl p) (ε z) = ε' (g.baseChange (PadicAlgCl p) z))
    (hg : ∀ i, F i ≤ (G i).comap g) :
    (ofFilteredDescentHom N hN ε ht hF hex hsep N' hN' ε' hG hex' hsep' f g hn he hg).hom =
      f.hom :=
  PhiNLatticeModule.hom_ofFiltrationHom ..

variable {N hN ε ht hF hex hsep N' hN' ε' hG hex' hsep'}

/-- **Isomorphisms.** A morphism of filtered `(φ, N)`-modules over `ℂ_p` built from filtered
modules with descent is an isomorphism exactly when a map `g : D → D'` corresponding to it over
`PadicAlgCl p` is bijective and identifies every filtration step. -/
theorem isIso_ofFilteredDescent_iff
    (f : ofFilteredDescent N hN ε ht hF hex hsep ⟶ ofFilteredDescent N' hN' ε' ht hG hex' hsep')
    (g : D →ₗ[K] D')
    (he : ∀ z, f.hom.baseChange (PadicAlgCl p) (ε z) = ε' (g.baseChange (PadicAlgCl p) z)) :
    IsIso f ↔ Function.Bijective g ∧ ∀ i, F i = (G i).comap g :=
  PhiNLatticeModule.isIso_ofFiltration_iff ht.not_isUnit f g
    (LinearEquiv.baseChange_baseChangeOfTower_apply he)

end DeRhamPhiNModule

end TauCeti
