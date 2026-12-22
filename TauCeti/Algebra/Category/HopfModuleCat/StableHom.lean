/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.HopfModuleCat.Projective
public import TauCeti.Algebra.HopfAlgebra.Cointegral.DualBasis
public import TauCeti.Algebra.HopfAlgebra.Module.Hom
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.Projective
public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Linear

/-!
# Morphisms of the stable module category of a Hopf algebra

Let `H` be a Hopf algebra over a field `k` with bijective antipode, and `Λ` a left integral of `H`.
On the space `Hom_k(M, N)` of `k`-linear maps between two `H`-modules, `H` acts by Qi's action
`(h • g)(m) = ∑ h₂ • g(S⁻¹(h₁) • m)` (`TauCeti.BialgebraModule.LinHom`), whose fixed points are the
`H`-linear maps. Since `h * Λ = ε(h) Λ`, every `Λ • g` is fixed, so `g ↦ Λ • g` is a `k`-linear map
`TauCeti.HopfModuleCat.integralSmul` from `Hom_k(M, N)` to the morphisms `M ⟶ N`.

For a finite-dimensional Hopf algebra and a nonzero left integral `Λ`, its image consists exactly of
the morphisms factoring through a projective module
(`TauCeti.HopfModuleCat.factorsThrough_isProjective_iff`), that is, of the morphisms that vanish in
the stable module category `H-StMod`, the projective stable category of the abelian exact structure
on all `H`-modules. Hence

  `Hom_{H-StMod}(M, N) ≅ Hom_k(M, N)^H / Λ • Hom_k(M, N)`

(`TauCeti.HopfModuleCat.homQuotientEquivStableHom`), for all modules `M` and `N`,
finite-dimensional or not.

Both directions are elementary. A morphism `Λ • g` lifts along any surjection `p : P ⟶ N` from a
projective module: lift `g` to a `k`-linear `g'` with `p ∘ g' = g`, then `Λ • g' : M ⟶ P` lifts
`Λ • g`, because postcomposition with `p` is `H`-linear for Qi's action. Conversely, the identity
of a projective module `P` is of the form `Λ • g`: `P` is a retract of the free module `P →₀ H`
through `single p h ↦ h • p`, and that map is `Λ • g₀` for `g₀(single p h) = φ(h) • p`, where `φ`
is a left cointegral with `φ Λ = 1`, by the Frobenius dual-basis identity `∑ φ(S⁻¹(Λ₁) x) Λ₂ = x`
(`TauCeti.IsLeftCointegral.sum_apply_inverseAntipode_mul_smul`). The morphisms of the form
`Λ • g` form a two-sided ideal, so every morphism factoring through `P` is one of them.

## Main declarations

* `TauCeti.HopfModuleCat.integralSmul`: the morphism `Λ • g` attached to a `k`-linear map `g`.
* `TauCeti.HopfModuleCat.factorsThrough_integralSmul`: every `Λ • g` factors through a projective.
* `TauCeti.HopfModuleCat.projective_iff_exists_integralSmul_eq_id`: Higman's criterion; for a
  nonzero left integral `Λ` of a finite-dimensional Hopf algebra, a module is projective exactly
  when its identity is some `Λ • g`.
* `TauCeti.HopfModuleCat.factorsThrough_isProjective_iff` and
  `TauCeti.HopfModuleCat.projectiveStableFunctor_map_eq_zero_iff`: a morphism factors through a
  projective module, equivalently vanishes in `H-StMod`, exactly when it is some `Λ • g`.
* `TauCeti.HopfModuleCat.homQuotientEquivStableHom`: `Hom_{H-StMod}(M, N)` is the quotient of the
  `H`-linear maps by the `Λ • g`.

## References

* Y. Qi, *Hopfological algebra*, Compos. Math. 150 (2014), Lemma 5.4 and Corollary 5.5, in the
  case of the trivial module algebra `k`.
* M. Khovanov, *Hopfological algebra and categorification at a root of unity: the first steps*,
  J. Knot Theory Ramifications 25 (2016), Section 1.
-/

public noncomputable section

open CategoryTheory TauCeti.BialgebraModule

namespace TauCeti.HopfModuleCat

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
  (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H)) {Λ : H}

/-! ### Integral multiples as morphisms -/

section IntegralSmul

/-- Under Qi's action, a left integral multiple `Λ • f` of a linear map is `H`-linear. -/
private theorem linHomEquiv_integral_smul_apply_smul (hΛ : Λ ∈ leftIntegral k H)
    {M N : HopfModuleCat k H} (f : LinHom k H M N hS) (h : H) (m : M) :
    linHomEquiv k H M N hS (Λ • f) (h • m) = h • linHomEquiv k H M N hS (Λ • f) m :=
  (LinHom.forall_smul_eq_counit_smul_iff (Λ • f)).1
    (fun h' ↦ by rw [smul_smul, (mem_leftIntegral_iff.mp hΛ) h', smul_assoc]) h m

/-- The `H`-linear map `Λ • g` underlying `integralSmul`. -/
private def integralSmulAux (hΛ : Λ ∈ leftIntegral k H) {M N : HopfModuleCat k H}
    (g : M →ₗ[k] N) : M →ₗ[H] N where
  toFun := linHomEquiv k H M N hS (Λ • (linHomEquiv k H M N hS).symm g)
  map_add' := map_add _
  map_smul' := linHomEquiv_integral_smul_apply_smul hS hΛ _

variable (M N : HopfModuleCat k H)

/-- For a left integral `Λ`, the morphism `Λ • g : M ⟶ N` attached to a `k`-linear map
`g : M → N`, where `Λ` acts by Qi's action `(h • g)(m) = ∑ h₂ • g(S⁻¹(h₁) • m)`
(`TauCeti.BialgebraModule.LinHom`). It is `H`-linear because `h * Λ = ε(h) Λ`. -/
def integralSmul (hΛ : Λ ∈ leftIntegral k H) : (M →ₗ[k] N) →ₗ[k] (M ⟶ N) where
  toFun g := ofHom (integralSmulAux hS hΛ g)
  map_add' g g' := by
    ext m
    simp [integralSmulAux]
  map_smul' c g := by
    ext m
    simp [integralSmulAux, smul_comm Λ c]

variable {M N}

/-- `integralSmul` is Qi's action of `Λ` on the linear map. -/
@[simp]
theorem integralSmul_hom_apply (hΛ : Λ ∈ leftIntegral k H) (g : M →ₗ[k] N) (m : M) :
    (integralSmul hS M N hΛ g).hom m =
      linHomEquiv k H M N hS (Λ • (linHomEquiv k H M N hS).symm g) m :=
  (rfl)

/-- `integralSmul` in any finite representation `∑ᵢ Λ₁ᵢ ⊗ Λ₂ᵢ` of the coproduct of `Λ`:
`(Λ • g)(m) = ∑ᵢ Λ₂ᵢ • g(S⁻¹(Λ₁ᵢ) • m)`. -/
theorem integralSmul_hom_apply_eq_sum (hΛ : Λ ∈ leftIntegral k H) {ι : Type*}
    (𝓡 : Coalgebra.Repr k Λ ι) (g : M →ₗ[k] N) (m : M) :
    (integralSmul hS M N hΛ g).hom m =
      ∑ i ∈ 𝓡.index, 𝓡.right i • g (HopfAlgebra.inverseAntipode hS (𝓡.left i) • m) := by
  simp [integralSmul_hom_apply, linHomEquiv_smul_apply_eq_sum 𝓡]

/-- Precomposing `Λ • g` with a morphism `a` gives `Λ • (g ∘ a)`. -/
@[simp]
theorem comp_integralSmul (hΛ : Λ ∈ leftIntegral k H) {M' : HopfModuleCat k H} (a : M' ⟶ M)
    (g : M →ₗ[k] N) :
    a ≫ integralSmul hS M N hΛ g = integralSmul hS M' N hΛ (g ∘ₗ a.hom.restrictScalars k) := by
  have hpre : (linHomEquiv k H M' N hS).symm (g ∘ₗ a.hom.restrictScalars k) =
      linHomPrecomp N hS a.hom ((linHomEquiv k H M N hS).symm g) := by
    ext
    simp
  ext m
  rw [hom_comp, LinearMap.comp_apply, integralSmul_hom_apply, integralSmul_hom_apply, hpre,
    ← (linHomPrecomp N hS a.hom).map_smul, linHomEquiv_linHomPrecomp_apply]

/-- Postcomposing `Λ • g` with a morphism `b` gives `Λ • (b ∘ g)`. -/
@[simp]
theorem integralSmul_comp (hΛ : Λ ∈ leftIntegral k H) {N' : HopfModuleCat k H}
    (g : M →ₗ[k] N) (b : N ⟶ N') :
    integralSmul hS M N hΛ g ≫ b = integralSmul hS M N' hΛ (b.hom.restrictScalars k ∘ₗ g) := by
  have hpost : (linHomEquiv k H M N' hS).symm (b.hom.restrictScalars k ∘ₗ g) =
      linHomPostcomp M hS b.hom ((linHomEquiv k H M N hS).symm g) := by
    ext
    simp
  ext m
  rw [hom_comp, LinearMap.comp_apply, integralSmul_hom_apply, integralSmul_hom_apply, hpost,
    ← (linHomPostcomp M hS b.hom).map_smul, linHomEquiv_linHomPostcomp_apply]

end IntegralSmul

/-! ### Integral multiples factor through projectives -/

section FactorsThrough

/-- When `H` is small in the universe of `k`, every morphism `Λ • g` factors through a projective
module: it lifts along a surjection from a projective module onto `N`. -/
theorem factorsThrough_integralSmul [Small.{u} H] (hΛ : Λ ∈ leftIntegral k H)
    {M N : HopfModuleCat k H} (g : M →ₗ[k] N) :
    (isProjective (HopfModuleCat k H)).FactorsThrough (integralSmul hS M N hΛ g) := by
  let p := Projective.π N
  have hp : Function.Surjective (p.hom.restrictScalars k) :=
    (ModuleCat.epi_iff_surjective (R := H) p).1 inferInstance
  obtain ⟨s, hs⟩ := (p.hom.restrictScalars k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hp)
  have hg : integralSmul hS M N hΛ g = integralSmul hS M _ hΛ (s ∘ₗ g) ≫ p := by
    rw [integralSmul_comp, ← LinearMap.comp_assoc, hs, LinearMap.id_comp]
  rw [hg]
  exact ObjectProperty.factorsThrough_comp _ (Projective.projective_over N) _ _

end FactorsThrough

/-! ### The identity of a projective module is an integral multiple -/

section Projective

variable {P : Type*} [AddCommGroup P] [Module k P] [Module H P] [IsScalarTower k H P]

/-- For a left cointegral `φ` normalizing the left integral `Λ`, Qi's action of `Λ` on the
`k`-linear map `(P →₀ H) → P`, `single p h ↦ φ(h) • p`, gives the `H`-linear combination map
`single p h ↦ h • p`. -/
private theorem integral_smul_linearCombination_mapRange {φ : Module.Dual k H}
    (hφ : IsLeftCointegral φ) (hΛ : Λ ∈ leftIntegral k H) (hφΛ : φ Λ = 1) :
    linHomEquiv k H (P →₀ H) P hS (Λ • (linHomEquiv k H (P →₀ H) P hS).symm
        (Finsupp.linearCombination k id ∘ₗ Finsupp.mapRange.linearMap φ)) =
      (Finsupp.linearCombination H id).restrictScalars k := by
  let 𝓡 := Coalgebra.Repr.arbitrary k Λ
  refine Finsupp.lhom_ext fun p h ↦ ?_
  have hsum := hφ.sum_apply_inverseAntipode_mul_smul hΛ hφΛ hS 𝓡 h
  simp only [linHomEquiv_smul_apply_eq_sum 𝓡, LinearEquiv.apply_symm_apply, Finsupp.smul_single,
    LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
    Finsupp.linearCombination_single, LinearMap.coe_restrictScalars, smul_eq_mul, id]
  conv_rhs => rw [← hsum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_assoc, smul_comm]

end Projective

/-- For a nonzero left integral `Λ` of a finite-dimensional Hopf algebra, the identity of a
projective module `P` is of the form `Λ • g` for some `k`-linear `g : P → P`. -/
theorem exists_integralSmul_eq_id [FiniteDimensional k H] (hΛ : Λ ∈ leftIntegral k H)
    (hΛ0 : Λ ≠ 0) (P : HopfModuleCat k H) [Projective P] :
    ∃ g : P →ₗ[k] P, integralSmul hS P P hΛ g = 𝟙 P := by
  have := Module.Finite.small k H
  obtain ⟨φ, hφ, hφΛ⟩ := exists_isLeftCointegral_apply_eq_one hΛ hΛ0
  -- `P` is a retract of the free module `P →₀ H` through `single p h ↦ h • p`.
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ((projective_iff_module_projective P).1 ‹_›)
  let g₀ := (linHomEquiv k H (P →₀ H) P hS).symm
    (Finsupp.linearCombination k id ∘ₗ Finsupp.mapRange.linearMap φ)
  refine ⟨linHomEquiv k H P P hS (linHomPrecomp P hS s g₀), ?_⟩
  ext m
  rw [integralSmul_hom_apply, LinearEquiv.symm_apply_apply, ← map_smul,
    linHomEquiv_linHomPrecomp_apply, integral_smul_linearCombination_mapRange hS hφ hΛ hφΛ]
  exact LinearMap.congr_fun hs m

/-- A Hopf-algebra form of **Higman's criterion**: for a nonzero left integral `Λ` of a
finite-dimensional Hopf algebra, a module `P` is projective exactly when its identity is `Λ • g` for
some `k`-linear `g : P → P`. -/
theorem projective_iff_exists_integralSmul_eq_id [FiniteDimensional k H]
    (hΛ : Λ ∈ leftIntegral k H) (hΛ0 : Λ ≠ 0) (P : HopfModuleCat k H) :
    Projective P ↔ ∃ g : P →ₗ[k] P, integralSmul hS P P hΛ g = 𝟙 P := by
  have := Module.Finite.small k H
  refine ⟨fun _ ↦ exists_integralSmul_eq_id hS hΛ hΛ0 P, fun ⟨g, hg⟩ ↦ ?_⟩
  obtain ⟨Q, hQ, i, p, h⟩ :=
    (ObjectProperty.factorsThrough_iff _ _).1 (factorsThrough_integralSmul hS hΛ g)
  have : Projective Q := hQ
  exact Retract.projective ⟨i, p, (h.symm.trans hg)⟩

/-! ### The stable module category -/

section Stable

variable [FiniteDimensional k H]

/-- **Null morphisms of the stable module category.** For a nonzero left integral `Λ` of a
finite-dimensional Hopf algebra, a morphism of `H`-modules factors through a projective module
exactly when it is `Λ • g` for some `k`-linear map `g`. -/
theorem factorsThrough_isProjective_iff (hΛ : Λ ∈ leftIntegral k H) (hΛ0 : Λ ≠ 0)
    {M N : HopfModuleCat k H} (f : M ⟶ N) :
    (isProjective (HopfModuleCat k H)).FactorsThrough f ↔
      ∃ g : M →ₗ[k] N, integralSmul hS M N hΛ g = f := by
  have := Module.Finite.small k H
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ factorsThrough_integralSmul hS hΛ g⟩
  obtain ⟨P, hP, a, b, rfl⟩ := (ObjectProperty.factorsThrough_iff _ f).1 hf
  have : Projective P := hP
  obtain ⟨g, hg⟩ := exists_integralSmul_eq_id hS hΛ hΛ0 P
  refine ⟨b.hom.restrictScalars k ∘ₗ g ∘ₗ a.hom.restrictScalars k, ?_⟩
  rw [← integralSmul_comp, ← comp_integralSmul, hg, Category.comp_id]

/-- A morphism of `H`-modules vanishes in the stable module category `H-StMod` exactly when it is
`Λ • g` for some `k`-linear map `g`, for any nonzero left integral `Λ`. -/
theorem projectiveStableFunctor_map_eq_zero_iff (hΛ : Λ ∈ leftIntegral k H) (hΛ0 : Λ ≠ 0)
    {M N : HopfModuleCat k H} (f : M ⟶ N) :
    (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor.map f = 0 ↔
      ∃ g : M →ₗ[k] N, integralSmul hS M N hΛ g = f := by
  rw [ExactStructure.projectiveStableFunctor_map_eq_zero_iff,
    ← factorsThrough_isProjective_iff hS hΛ hΛ0]
  have h : (ExactStructure.abelian (HopfModuleCat k H)).isProjective =
      isProjective (HopfModuleCat k H) := by
    ext X
    exact ExactStructure.abelian_isProjective_iff X
  rw [h]

/-- The morphisms `M ⟶ N` in the ideal of `H-StMod` are the images of `g ↦ Λ • g`. -/
theorem homSubmodule_projectiveStableIdeal (hΛ : Λ ∈ leftIntegral k H) (hΛ0 : Λ ≠ 0)
    (M N : HopfModuleCat k H) :
    (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableIdeal.homSubmodule k M N =
      LinearMap.range (integralSmul hS M N hΛ) := by
  ext f
  rw [MorphismIdeal.mem_homSubmodule, ExactStructure.mem_projectiveStableIdeal_iff,
    LinearMap.mem_range, ← projectiveStableFunctor_map_eq_zero_iff hS hΛ hΛ0,
    ExactStructure.projectiveStableFunctor_map_eq_zero_iff]

variable (M N : HopfModuleCat k H)

/-- **Morphisms of the stable module category** (Qi, Corollary 5.5). For a nonzero left integral
`Λ` of a finite-dimensional Hopf algebra, the morphisms `M ⟶ N` of `H-StMod` are the `H`-linear
maps modulo the integral multiples `Λ • g` of `k`-linear maps `g : M → N`. -/
def homQuotientEquivStableHom (hΛ : Λ ∈ leftIntegral k H) (hΛ0 : Λ ≠ 0) :
    ((M ⟶ N) ⧸ LinearMap.range (integralSmul hS M N hΛ)) ≃ₗ[k]
      ((ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor.obj M ⟶
        (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor.obj N) :=
  Submodule.quotEquivOfEq _ _ (homSubmodule_projectiveStableIdeal hS hΛ hΛ0 M N).symm ≪≫ₗ
    (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableIdeal.homLinearEquiv k M N

variable {M N}

/-- `homQuotientEquivStableHom` sends the class of a morphism to its image in `H-StMod`. -/
@[simp]
theorem homQuotientEquivStableHom_mk (hΛ : Λ ∈ leftIntegral k H) (hΛ0 : Λ ≠ 0) (f : M ⟶ N) :
    homQuotientEquivStableHom hS M N hΛ hΛ0 (Submodule.Quotient.mk f) =
      (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor.map f := by
  simp [homQuotientEquivStableHom]

end Stable

end TauCeti.HopfModuleCat
