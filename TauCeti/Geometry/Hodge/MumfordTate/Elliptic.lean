/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Comodule
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Tautological
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Polarization
public import TauCeti.Geometry.Hodge.MumfordTate.HodgeGeneric
public import TauCeti.Geometry.Hodge.WeightOne.RiemannForm.Cohomological
import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.NoComplexMultiplication
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction

/-!
# Hodge-generic elliptic curves

Let `Λ` be a lattice of rank two with a complex structure on `ℝ ⊗ Λ`, so that `ℂ/Λ` is a
one-dimensional complex torus with a basis of periods `(1, τ)`. The Deligne torus acts on
`Λ ⊗ ℂ = H₁(ℂ/Λ, ℂ)` as on the tautological representation, so that the Mumford–Tate group of
`H₁(ℂ/Λ, ℚ)` is that of the tautological representation in the real basis `(1, τ)` of `ℂ`, computed
in `TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.NoComplexMultiplication`: it is all of
`GL₂` exactly when `τ` satisfies no rational quadratic equation. Passing to the dual gives the same
for `H¹`, and in rank two the group of similitudes of a polarization is `GL₂`. Hence the polarized
weight-one Hodge structure `H¹(E_τ)` of the elliptic curve `E_τ = ℂ / (ℤ + ℤ τ)` is Hodge generic
exactly when `τ` is not imaginary quadratic.

## Main results

* `TauCeti.AlmostComplexStructure.RiemannForm.mumfordTateHopfIdeal_homological`: the Mumford–Tate
  group of `H₁` of a one-dimensional complex torus is that of the tautological representation of
  the Deligne torus in a basis of periods.
* `TauCeti.AlmostComplexStructure.RiemannForm.isHodgeGeneric_cohomological_iff`: Hodge genericity
  of `H¹` of a one-dimensional complex torus with periods `(1, τ)`.
* `TauCeti.SiegelUpperHalfSpace.isHodgeGeneric_cohomological_siegelUpperHalfSpaceOneEquiv_iff`:
  Hodge genericity of `H¹(E_τ)`, for `E_τ` the fibre of the Siegel family over `τ`.

## References

* D. Masser, U. Zannier, *Abelian varieties isogenous to no Jacobian*, §1, p. 637, the paragraph
  preceding Theorem 1.1.
* J. S. Milne, *Shimura varieties and moduli*, Propositions 6.3–6.4 and Corollary 6.5,
  pp. 494–495.
-/

public section

open CategoryTheory WithConv TauCeti.DeligneTorus TauCeti.GeneralLinear
open scoped TensorProduct Matrix UpperHalfPlane

namespace TauCeti

namespace AlmostComplexStructure.RiemannForm

open Hodge

variable {Vℤ Vℚ Vℂ : Type*} [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable (J : AlmostComplexStructure (Realification Vℤ))

/-- The comparison of the complexification of the homology of a complex torus `ℂ/Λ` with `ℂ ⊗ ℂ`,
for a real isomorphism `Φ : ℝ ⊗ Λ ≃ ℂ`. -/
private noncomputable def complexPeriodEquiv (hℂ : IsBaseChange ℂ ιℂ)
    (Φ : Realification Vℤ ≃ₗ[ℝ] ℂ) : Vℂ ≃ₗ[ℂ] ℂ ⊗[ℝ] ℂ :=
  (realificationComplexEquiv hℂ).symm.trans (Φ.baseChange ℝ ℂ _ _)

/-- The comparison sends a lattice vector to its period. -/
private theorem complexPeriodEquiv_ι (hℂ : IsBaseChange ℂ ιℂ) (Φ : Realification Vℤ ≃ₗ[ℝ] ℂ)
    (v : Vℤ) : complexPeriodEquiv hℂ Φ (ιℂ v) = 1 ⊗ₜ[ℝ] Φ (1 ⊗ₜ v) := by
  simp [complexPeriodEquiv]

variable {J}

/-- The comparison carries `J` to multiplication by `i` on the second factor of `ℂ ⊗ ℂ`. -/
private theorem complexPeriodEquiv_latticeComplexification (hℂ : IsBaseChange ℂ ιℂ)
    {Φ : Realification Vℤ ≃ₗ[ℝ] ℂ} (hΦ : ∀ x, Φ (J x) = Complex.I * Φ x) (x : Vℂ) :
    tautologicalSplitting (complexPeriodEquiv hℂ Φ (J.latticeComplexification hℂ x)) =
      (Complex.I, -Complex.I) * tautologicalSplitting (complexPeriodEquiv hℂ Φ x) := by
  obtain ⟨y, rfl⟩ := (realificationComplexEquiv hℂ).surjective x
  rw [← realificationComplexEquiv_baseChange_apply]
  simp only [complexPeriodEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
  | tmul a v =>
    simp [hΦ]
    constructor <;> ring

/-- The splitting `ℂ ⊗ ℂ ≃ ℂ × ℂ` is complex linear for the first factor. -/
private theorem tautologicalSplitting_smul (c : ℂ) (v : ℂ ⊗[ℝ] ℂ) :
    tautologicalSplitting (c • v) = c • tautologicalSplitting v := by
  induction v using TensorProduct.inductionOn with
  | add v v' hv hv' => simp only [smul_add, map_add, hv, hv']
  | tmul a v => simp [TensorProduct.smul_tmul', mul_assoc]

/-- The comparison carries the action of the Deligne torus on the homological Hodge structure to
its action on the tautological representation. -/
private theorem complexPeriodEquiv_complexDeligneAction (hℂ : IsBaseChange ℂ ιℂ)
    {Φ : Realification Vℤ ≃ₗ[ℝ] ℂ} (hΦ : ∀ x, Φ (J x) = Complex.I * Φ x)
    (g : WithConv (S →ₐ[ℝ] ℂ)) (x : Vℂ) :
    letI := tautologicalComodule
    complexPeriodEquiv hℂ Φ ((homological J hℂ).complexDeligneAction g x) =
      Comodule.endOfPoint ℂ g.ofConv (complexPeriodEquiv hℂ Φ x) := by
  let _ := tautologicalComodule
  suffices h : (complexPeriodEquiv hℂ Φ).toLinearMap ∘ₗ
      (homological J hℂ).complexDeligneAction g =
      Comodule.endOfPoint ℂ g.ofConv ∘ₗ (complexPeriodEquiv hℂ Φ).toLinearMap from
    LinearMap.congr_fun h x
  have key {p q : ℤ} {v : ℂ ⊗[ℝ] ℂ} (hv : v ∈ hodgeComponent ℂ p q) :
      Comodule.endOfPoint ℂ g.ofConv v = (characterGroup ℂ (.ofAdd (-p, -q)) g : ℂ) • v := by
    have h := endOfPoint_rTensor_of_mem_hodgeComponent g hv
    have hid : LinearMap.rTensor ℂ (IsScalarTower.toAlgHom ℝ ℂ ℂ).toLinearMap v = v :=
      LinearMap.congr_fun (LinearMap.rTensor_id ℂ ℂ) v
    rwa [hid] at h
  refine (homological J hℂ).addHom_ext_of_piece fun p x hx ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    (homological J hℂ).complexDeligneAction_apply_of_mem g hx, map_smul]
  by_cases hp : p = -1
  · subst hp
    rw [homological_piece_neg_one, Module.End.mem_eigenspace_iff] at hx
    have hJ := complexPeriodEquiv_latticeComplexification hℂ hΦ x
    rw [hx, map_smul, tautologicalSplitting_smul] at hJ
    have h0 : (tautologicalSplitting (complexPeriodEquiv hℂ Φ x)).2 = 0 := by
      have h := congrArg Prod.snd hJ
      simp only [Prod.smul_snd, Prod.snd_mul, smul_eq_mul] at h
      have h2 : 2 * Complex.I * (tautologicalSplitting (complexPeriodEquiv hℂ Φ x)).2 = 0 := by
        linear_combination (1 : ℂ) * h
      exact (mul_eq_zero.mp h2).resolve_left (by simp)
    exact (key (p := -1) (q := 0) (mem_hodgeComponent_tautologicalComodule_iff.mpr
      ⟨fun h ↦ absurd rfl h, fun _ ↦ h0⟩)).symm
  by_cases hp0 : p = 0
  · subst hp0
    rw [homological_piece_zero, Module.End.mem_eigenspace_iff] at hx
    have hJ := complexPeriodEquiv_latticeComplexification hℂ hΦ x
    rw [hx, map_smul, tautologicalSplitting_smul] at hJ
    have h0 : (tautologicalSplitting (complexPeriodEquiv hℂ Φ x)).1 = 0 := by
      have h := congrArg Prod.fst hJ
      simp only [Prod.smul_fst, Prod.fst_mul, smul_eq_mul] at h
      have h2 : 2 * Complex.I * (tautologicalSplitting (complexPeriodEquiv hℂ Φ x)).1 = 0 := by
        linear_combination (-1 : ℂ) * h
      exact (mul_eq_zero.mp h2).resolve_left (by simp)
    exact (key (p := 0) (q := -1) (mem_hodgeComponent_tautologicalComodule_iff.mpr
      ⟨fun _ ↦ h0, fun h ↦ absurd rfl h⟩)).symm
  · rw [homological_piece_eq_bot J hℂ hp hp0, Submodule.mem_bot] at hx
    simp [hx]

/-- **The Mumford–Tate group of the first homology of a one-dimensional complex torus.** Let `J` be
a complex structure on the realification of a lattice `Λ` of rank two, and `Φ : ℝ ⊗ Λ ≃ ℂ` a
complex-linear isomorphism. In a basis `b₀` of `Λ` the Mumford–Tate group of the homological Hodge
structure on `Λ = H₁(ℂ/Φ(Λ))` is that of the tautological representation of the Deligne torus on
`ℂ` in the basis of periods `Φ(b₀ i)`. -/
theorem mumfordTateHopfIdeal_homological (hℚ : IsBaseChange ℚ ιℚ) (hℂ : IsBaseChange ℂ ιℂ)
    {Φ : Realification Vℤ ≃ₗ[ℝ] ℂ} (hΦ : ∀ x, Φ (J x) = Complex.I * Φ x)
    (b₀ : Module.Basis (Fin 2) ℤ Vℤ) (β : Module.Basis (Fin 2) ℝ ℂ)
    (hβ : ∀ i, β i = Φ (1 ⊗ₜ b₀ i)) :
    letI := tautologicalComodule
    (homological J hℂ).mumfordTateHopfIdeal hℚ (hℚ.basis b₀) =
      DeligneTorus.mumfordTateHopfIdeal (comoduleDeligneHom β) := by
  let _ := tautologicalComodule
  rw [HodgeStructureOn.mumfordTateHopfIdeal_eq_mumfordTateHopfIdeal_deligneHom]
  congr 1
  refine hom_ext_complexPoint_of_genericMatrix fun g i j ↦ ?_
  have hbasis (i : Fin 2) : complexPeriodEquiv hℂ Φ (rationalBasis hℚ hℂ (hℚ.basis b₀) i) =
      β.baseChange ℂ i := by
    rw [rationalBasis_apply, IsBaseChange.basis_apply, rationalToComplexMap_apply_ι,
      complexPeriodEquiv_ι, Module.Basis.baseChange_apply, hβ]
  have hmap : (rationalBasis hℚ hℂ (hℚ.basis b₀)).map (complexPeriodEquiv hℂ Φ) =
      β.baseChange ℂ := Module.Basis.eq_of_apply_eq fun i ↦ by
    rw [Module.Basis.map_apply, hbasis]
  have hR := congrFun₂ (Comodule.toMatrix_endOfPoint β g.ofConv) i j
  have hL := congrFun₂ ((homological J hℂ).map_genericMatrix_complexDelignePoint hℚ
    (hℚ.basis b₀) g) i j
  rw [Matrix.map_apply, HodgeStructureOn.complexDelignePoint_apply,
    ← rationalCoordinateMap_apply] at hL
  rw [hL, rationalCoordinateMap_comoduleDeligneHom_genericMatrix]
  refine Eq.trans ?_ hR
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← hbasis,
    ← complexPeriodEquiv_complexDeligneAction hℂ hΦ, ← hmap, Module.Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- **Hodge-generic one-dimensional complex tori.** Let `J` be a complex structure on the
realification of a lattice `Λ` of rank two, `Φ : ℝ ⊗ Λ ≃ ℂ` a complex-linear isomorphism, and
`(1, τ)` the periods of a basis of `Λ`. Any polarization of the weight-one Hodge structure on
`H¹ = Hom(Λ, ℤ)` is Hodge generic exactly when `τ` satisfies no rational quadratic equation. -/
theorem isHodgeGeneric_cohomological_iff [Module.Free ℤ Vℤ] [Module.Finite ℤ Vℤ]
    (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ}
    (P : Polarization (isBaseChange_dualLatticeMap hℂ) (cohomological J hℂ))
    {Φ : Realification Vℤ ≃ₗ[ℝ] ℂ} (hΦ : ∀ x, Φ (J x) = Complex.I * Φ x)
    (b₀ : Module.Basis (Fin 2) ℤ Vℤ) {τ : ℂ} (h0 : Φ (1 ⊗ₜ b₀ 0) = 1) (h1 : Φ (1 ⊗ₜ b₀ 1) = τ) :
    P.IsHodgeGeneric (isBaseChange_rationalDualLatticeMap hℚ) ↔
      ∀ c e f : ℚ, (c : ℂ) * τ ^ 2 + e * τ + f = 0 → c = 0 := by
  let β : Module.Basis (Fin 2) ℝ ℂ := (b₀.baseChange ℝ).map Φ
  have hβ (i : Fin 2) : β i = Φ (1 ⊗ₜ b₀ i) := by
    simp only [β, Module.Basis.map_apply, Module.Basis.baseChange_apply]
  rw [Polarization.isHodgeGeneric_iff_mumfordTateHopfIdeal_eq_bot odd_one (hℚ.basis b₀).dualBasis,
    ← mumfordTateHopfIdeal_comoduleDeligneHom_eq_bot_iff β (by rw [hβ, h0]) (by rw [hβ, h1]),
    ← mumfordTateHopfIdeal_homological hℚ hℂ hΦ b₀ β hβ, cohomological_def,
    HodgeStructureOn.mumfordTateHopfIdeal_dual]
  have hbij := ConcreteCategory.bijective_of_isIso (inverseTransposeCoordinateIso ℚ 2).hom
  refine ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := hbij.2 x
    have hy : y ∈ (⊥ : HopfIdeal ℚ (coordinateHopfAlgebra ℚ 2)) :=
      h ▸ HopfIdeal.mem_comapOfSurjective.mpr hx
    rw [HopfIdeal.mem_bot.mp hy, map_zero]
    exact zero_mem _
  · rw [HopfIdeal.mem_comapOfSurjective, h, HopfIdeal.mem_bot] at hx
    exact HopfIdeal.mem_bot.mpr (hbij.1 (hx.trans (map_zero _).symm))

end AlmostComplexStructure.RiemannForm

namespace SiegelUpperHalfSpace

open Hodge Hodge.StandardWeightOne AlmostComplexStructure.RiemannForm

/-- The real period isomorphism of the elliptic curve `ℂ / (ℤ + ℤ τ)`, with values in `ℂ`. -/
private noncomputable def ellipticPeriodEquiv (τ : ℍ) :
    Realification (StandardWeightOne.Lattice (Fin 1)) ≃ₗ[ℝ] ℂ :=
  (periodEquiv (siegelUpperHalfSpaceOneEquiv τ)).trans (LinearEquiv.funUnique (Fin 1) ℝ ℂ)

/-- **Hodge-generic elliptic curves.** For `τ` in the upper half plane, the fibre of the Siegel
family over `τ` is `E_τ = ℂ / (ℤ + ℤ τ)`. Its `H¹`, with any polarization, for instance the
principal one of `TauCeti.SiegelUpperHalfSpace.isRiemannForm`, is Hodge generic exactly when `τ`
satisfies no nonzero rational quadratic relation, that is when `E_τ` has no complex
multiplication. -/
theorem isHodgeGeneric_cohomological_siegelUpperHalfSpaceOneEquiv_iff (τ : ℍ)
    {Vℚ Vℂ : Type*} [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
    {ιℚ : StandardWeightOne.Lattice (Fin 1) →ₗ[ℤ] Vℚ}
    {ιℂ : StandardWeightOne.Lattice (Fin 1) →ₗ[ℤ] Vℂ} (hℚ : IsBaseChange ℚ ιℚ)
    {hℂ : IsBaseChange ℂ ιℂ}
    (P : Polarization (isBaseChange_dualLatticeMap hℂ)
      (cohomological (almostComplexStructure (siegelUpperHalfSpaceOneEquiv τ)) hℂ)) :
    P.IsHodgeGeneric (isBaseChange_rationalDualLatticeMap hℚ) ↔
      ∀ c e f : ℚ, (c : ℂ) * (τ : ℂ) ^ 2 + e * τ + f = 0 → c = 0 ∧ e = 0 ∧ f = 0 := by
  -- the basis `(1, τ)` of the lattice
  let b₀ : Module.Basis (Fin 2) ℤ (StandardWeightOne.Lattice (Fin 1)) :=
    (Pi.basisFun ℤ (Fin 1 ⊕ Fin 1)).reindex ((Equiv.sumComm _ _).trans finSumFinEquiv)
  have hperiod (v : StandardWeightOne.Lattice (Fin 1)) :
      ellipticPeriodEquiv τ (1 ⊗ₜ v) = τ * v (.inl 0) + v (.inr 0) := by
    simp [ellipticPeriodEquiv, siegelPeriodMatrix_def, Matrix.mulVec, dotProduct]
  have h0 : ellipticPeriodEquiv τ (1 ⊗ₜ b₀ 0) = 1 := by
    have : b₀ 0 = Pi.single (.inr 0) 1 := by
      rw [Module.Basis.reindex_apply, Pi.basisFun_apply]
      rfl
    simp [hperiod, this]
  have h1 : ellipticPeriodEquiv τ (1 ⊗ₜ b₀ 1) = τ := by
    have : b₀ 1 = Pi.single (.inl 0) 1 := by
      rw [Module.Basis.reindex_apply, Pi.basisFun_apply]
      rfl
    simp [hperiod, this]
  rw [isHodgeGeneric_cohomological_iff hℚ P (Φ := ellipticPeriodEquiv τ)
    (fun x ↦ by simp [ellipticPeriodEquiv]) b₀ h0 h1]
  refine ⟨fun h c e f hrel ↦ ?_, fun h c e f hrel ↦ (h c e f hrel).1⟩
  obtain rfl := h c e f hrel
  have he : e = 0 := by simpa [τ.im_ne_zero] using congrArg Complex.im hrel
  subst he
  simpa using hrel

end SiegelUpperHalfSpace

end TauCeti
