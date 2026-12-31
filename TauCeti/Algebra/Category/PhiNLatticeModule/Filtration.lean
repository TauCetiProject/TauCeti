/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.PhiNLatticeModule.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Filtration.Lattice
public import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# From a descended filtration to a Frobenius–monodromy module with lattice

The filtration of an arithmetic module lives on its descended space `D` over `K`, while
Frobenius and monodromy act on an isocrystal `M` over `L`. Given the comparison
`e : B ⊗[K] D ≃ₗ[B] B ⊗[L] M`, transport the degree-zero convolution lattice along `e`.
This requires no embedding of either coefficient field into the other.

For `A = B_dR⁺`, `B = B_dR` and `L = Fⁿʳ`, this is the passage from the filtered space
obtained by smooth descent to the geometric pair of Colmez and Nizioł, *On the cohomology
of p-adic analytic spaces, II: The C_st-conjecture*, §5.3.1. The input is the result of
descent. No action on the period rings is needed once the comparison is given.

* `TauCeti.PhiNLatticeModule.ofFiltration` equips the isocrystal with this lattice.
* `TauCeti.PhiNLatticeModule.ofFiltration_eq_of_associated` shows that the result depends on the
  parameter only up to a unit.
* `TauCeti.PhiNLatticeModule.zpow_neg_tmul_mem_lattice_ofFiltration_iff`
  recovers the steps for a nonunit.
* `TauCeti.PhiNLatticeModule.ofFiltrationHom` lifts compatible maps of
  isocrystals to the geometric pairs.
* `TauCeti.PhiNLatticeModule.isIso_ofFiltration_iff` detects isomorphisms for a nonunit.
-/

public section

open CategoryTheory TensorProduct Submodule

universe u

namespace TauCeti.PhiNLatticeModule

variable {E L K A B : Type*} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {c : L}
  [Field K] [CommRing A] [Field B] [Algebra K A] [Algebra A B] [Algebra K B]
  [IsScalarTower K A B] [FaithfulSMul A B]
  [Algebra L B] {D D' : Type*} [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D']
  {M M' : FiniteIsocrystal.{u} σ} (N : Module.End L M)
  (hN : ∀ x, N (M.frobenius x) = c • M.frobenius (N x))
  (e : B ⊗[K] D ≃ₗ[B] B ⊗[L] M) {ϖ : A} (hϖ : ϖ ≠ 0)
  {F : ℤ → Submodule K D} (hF : Antitone F) (hex : ⨆ i, F i = ⊤) (hsep : ⨅ i, F i = ⊥)

/-- Equip `M` with monodromy `N` and the image of `Fil⁰ (B ⊗ D)` under the period comparison.
The abbreviation keeps the original carrier and operators available to morphisms. -/
noncomputable abbrev ofFiltration : PhiNLatticeModule.{u} σ c A B := by
  haveI : Module.Finite B (B ⊗[K] D) := Module.Finite.equiv e.symm
  haveI : Module.Finite K D := .of_finite_tensorProduct_of_faithfullyFlat B
  haveI := isFullLattice_filtrationLattice (B := B) hϖ hF hex hsep
  haveI := free_filtrationLattice (B := B) hϖ hF hex hsep
  haveI := IsFullLattice.map (filtrationLattice B ϖ F) e
  haveI := Module.Free.of_equiv (equivMapOfInjective (e.toLinearMap.restrictScalars A)
    e.injective (filtrationLattice B ϖ F))
  exact { toFiniteIsocrystal := M
          monodromy := N
          monodromy_frobenius := hN
          lattice := (filtrationLattice B ϖ F).map (e.toLinearMap.restrictScalars A) }

@[simp]
theorem toFiniteIsocrystal_ofFiltration :
    (ofFiltration N hN e hϖ hF hex hsep).toFiniteIsocrystal = M := (rfl)

@[simp]
theorem frobenius_ofFiltration :
    (ofFiltration N hN e hϖ hF hex hsep).frobenius = M.frobenius := (rfl)

@[simp]
theorem monodromy_ofFiltration :
    (ofFiltration N hN e hϖ hF hex hsep).monodromy = N := (rfl)

/-- The lattice is the image of the convolution lattice under comparison. -/
theorem lattice_ofFiltration :
    (ofFiltration N hN e hϖ hF hex hsep).lattice =
      (filtrationLattice B ϖ F).map (e.restrictScalars A).toLinearMap := (rfl)

/-- `ofFiltration` depends on `ϖ` only up to a unit of `A`: for a discrete valuation ring `A` it is
the same for every uniformizer. -/
theorem ofFiltration_eq_of_associated {ϖ' : A} (hϖ' : ϖ' ≠ 0) (h : Associated ϖ ϖ') :
    ofFiltration N hN e hϖ hF hex hsep = ofFiltration N hN e hϖ' hF hex hsep := by
  -- `ϖ` enters the data of `ofFiltration` only through `filtrationLattice B ϖ F`; the other
  -- fields that mention it are proofs.
  simp only [ofFiltration, filtrationLattice_eq_of_associated h]

/-- Comparison identifies membership in the convolution lattice with membership in its image. -/
@[simp↓]
theorem apply_mem_lattice_ofFiltration_iff (z : B ⊗[K] D) :
    e z ∈ (ofFiltration N hN e hϖ hF hex hsep).lattice ↔ z ∈ filtrationLattice B ϖ F := by
  rw [lattice_ofFiltration, mem_map_equiv]
  simp

/-- Recover each filtration step by testing the corresponding scaled vectors in the lattice. -/
theorem zpow_neg_tmul_mem_lattice_ofFiltration_iff (hu : ¬IsUnit ϖ) {i : ℤ} {x : D} :
    e ((algebraMap A B ϖ ^ (-i)) ⊗ₜ[K] x) ∈ (ofFiltration N hN e hϖ hF hex hsep).lattice ↔
      x ∈ F i := by
  rw [apply_mem_lattice_ofFiltration_iff, zpow_neg_tmul_mem_filtrationLattice_iff hϖ hu hF]

variable (N' : Module.End L M') (hN' : ∀ x, N' (M'.frobenius x) = c • M'.frobenius (N' x))
  (e' : B ⊗[K] D' ≃ₗ[B] B ⊗[L] M') {G : ℤ → Submodule K D'}
  (hG : Antitone G) (hex' : ⨆ i, G i = ⊤) (hsep' : ⨅ i, G i = ⊥)

/-- Lift a monodromy-equivariant map of isocrystals whose comparison partner is filtered.
Compatibility is expressed on the common period realization. -/
noncomputable def ofFiltrationHom (f : M ⟶ M') (g : D →ₗ[K] D')
    (hn : ∀ x, f.hom (N x) = N' (f.hom x))
    (he : ∀ z, f.hom.baseChange B (e z) = e' (g.baseChange B z))
    (hg : ∀ i, F i ≤ (G i).comap g) : ofFiltration N hN e hϖ hF hex hsep ⟶
      ofFiltration N' hN' e' hϖ hG hex' hsep' := by
  refine ofHom f.hom f.hom_frobenius hn ?_
  rw [lattice_ofFiltration]
  rintro _ ⟨z, hz, rfl⟩
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply, he,
    apply_mem_lattice_ofFiltration_iff]
  exact baseChange_mem_filtrationLattice g hg hz

@[simp]
theorem hom_ofFiltrationHom (f : M ⟶ M') (g : D →ₗ[K] D')
    (hn : ∀ x, f.hom (N x) = N' (f.hom x))
    (he : ∀ z, f.hom.baseChange B (e z) = e' (g.baseChange B z))
    (hg : ∀ i, F i ≤ (G i).comap g) :
    (ofFiltrationHom N hN e hϖ hF hex hsep N' hN' e' hG hex' hsep' f g hn he hg).hom =
      f.hom := (rfl)

variable {N hN e hϖ hF hex hsep N' hN' e' hG hex' hsep'}

/-- Conversely, when the parameter is a nonunit, any descended map compatible with a
morphism of the geometric pairs preserves every filtration step. -/
theorem le_comap_of_hom_ofFiltration (hu : ¬IsUnit ϖ) (f : ofFiltration N hN e hϖ hF hex hsep ⟶
      ofFiltration N' hN' e' hϖ hG hex' hsep') (g : D →ₗ[K] D')
    (he : ∀ z, f.hom.baseChange B (e z) = e' (g.baseChange B z)) (i : ℤ) :
    F i ≤ (G i).comap g := by
  intro x hx
  have hz := f.baseChange_mem_lattice
    ((zpow_neg_tmul_mem_lattice_ofFiltration_iff N hN e hϖ hF hex hsep hu).mpr hx)
  rw [he, LinearMap.baseChange_tmul] at hz
  exact (zpow_neg_tmul_mem_lattice_ofFiltration_iff N' hN' e' hϖ hG hex' hsep' hu).mp hz

/-- A geometric morphism is an isomorphism exactly when its descended partner is
bijective and identifies every filtration step. -/
theorem isIso_ofFiltration_iff (hu : ¬IsUnit ϖ) (f : ofFiltration N hN e hϖ hF hex hsep ⟶
      ofFiltration N' hN' e' hϖ hG hex' hsep') (g : D →ₗ[K] D')
    (he : ∀ z, f.hom.baseChange B (e z) = e' (g.baseChange B z)) :
    IsIso f ↔ Function.Bijective g ∧ ∀ i, F i = (G i).comap g := by
  have hbij : Function.Bijective f.hom ↔ Function.Bijective g := by
    have comm : f.hom.baseChange B ∘ e = e' ∘ g.baseChange B := funext he
    rw [← LinearMap.baseChange_bijective_iff (A := B) (f := f.hom),
      ← LinearMap.baseChange_bijective_iff (A := B) (f := g),
      ← EquivLike.bijective_comp e, comm, EquivLike.comp_bijective]
  rw [isIso_iff, hbij]
  refine and_congr_right fun hg ↦ ⟨fun hf i ↦ ?_, fun h z ↦ ?_⟩
  · refine le_antisymm (le_comap_of_hom_ofFiltration hu f g he i) ?_
    intro x hx
    apply (zpow_neg_tmul_mem_lattice_ofFiltration_iff N hN e hϖ hF hex hsep hu).mp
    apply hf
    rw [he, LinearMap.baseChange_tmul]
    exact (zpow_neg_tmul_mem_lattice_ofFiltration_iff N' hN' e' hϖ hG hex' hsep' hu).mpr hx
  · let d := LinearEquiv.ofBijective g hg
    have hinv (i : ℤ) : G i ≤ (F i).comap d.symm.toLinearMap := by
      intro y hy
      rw [h i, mem_comap, mem_comap, LinearEquiv.coe_toLinearMap]
      have hd : g (d.symm y) = y := LinearEquiv.apply_ofBijective_symm_apply g y
      rwa [hd]
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [he, apply_mem_lattice_ofFiltration_iff, apply_mem_lattice_ofFiltration_iff]
    intro hw
    have hleft : d.symm.toLinearMap ∘ₗ g = LinearMap.id :=
      LinearMap.ext fun x ↦ LinearEquiv.ofBijective_symm_apply_apply g (h := hg) x
    have hmem := baseChange_mem_filtrationLattice d.symm.toLinearMap hinv hw
    rwa [LinearMap.baseChange_leftInverse hleft w] at hmem

end TauCeti.PhiNLatticeModule
