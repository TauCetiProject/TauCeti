/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coefficients
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import all TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import all TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.AlgebraicTopology.Singular.Coefficients.Disk
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Local homology coordinates under changes of chart and coefficients

The coefficient identification coming from a chart without a chosen orientation
is natural in the coefficients. Conjugate a local homology isomorphism by these
coordinates in the source and target. If the isomorphism is natural in a module
of coefficients, the conjugate is an automorphism of every module, determined
by its value on the free generator. Thus a change of chart acts by a single
unit for all modules over a ring, and by a common sign for integral modules.
When the ring has no nontrivial units, as for the field of two elements, the
local coordinates agree. Invariance of domain gives the same conclusions for
continuous injections between equidimensional manifolds.
-/

public section

noncomputable section

open CategoryTheory Limits Module AlgebraicTopology Set

universe w v u

namespace TauCeti

section Coefficients

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' : C}
  (ψ : R ⟶ R')

variable {M E : Type w} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : OpenPartialHomeomorph M E)
  {x : M} (hx : x ∈ φ.source) {n : ℕ}

/-- The coordinate on local homology at a point in any chart of the right dimension
commutes with coefficient maps, including in dimension zero. -/
@[reassoc]
lemma localHomologySingletonIso_hom_coefficient_naturality (hn : finrank ℝ E = n) :
    (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ n ≫
        (localHomologySingletonIso R' φ hx hn).hom =
      (localHomologySingletonIso R φ hx hn).hom ≫ ψ := by
  subst n
  rw [localHomologySingletonIso_hom, localHomologySingletonIso_hom, eqToHom_refl,
    Category.id_comp, eqToHom_refl, Category.id_comp]
  -- Generalize the equality selecting the rank-zero or successor isomorphism.
  let p := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))
  let e (A : C) (k : ℕ) : finrank ℝ E = k → (p.singularHomology A k ≅ A) :=
    Nat.casesOn (motive := fun i ↦ finrank ℝ E = i → (p.singularHomology A i ≅ A)) k
      (singularHomologyComplSingletonIsoOfFinrankEqZero A φ hx)
      (fun _ ↦ singularHomologyComplSingletonIsoOfFinrankEq A φ hx)
  have ht (A : C) : e A (finrank ℝ E) rfl = singularHomologyComplSingletonFinrankIso A φ hx :=
    by rfl'
  suffices ∀ (k : ℕ) (h : finrank ℝ E = k),
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k ≫
        (e R' k h).hom = (e R k h).hom ≫ ψ by
    rw [← ht, ← ht]
    exact this _ rfl
  rintro (_ | k) h
  · exact singularHomologyComplSingletonIsoOfFinrankEqZero_hom_coefficient_naturality ψ φ hx h
  · dsimp [e]
    rw [singularHomologyComplSingletonIsoOfFinrankEq_hom,
      singularHomologyComplSingletonIsoOfFinrankEq_hom,
      singularHomologyComplSingletonIso_hom_coefficient_naturality_assoc,
      Category.assoc, Category.assoc, ← NatTrans.naturality_assoc,
      reducedSingularHomologyTopCatSphereIso_hom_coefficient_naturality]

end Coefficients

section Transition

variable {M N E F : Type w} [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

/-- A family of local homology isomorphisms natural in the coefficients acts, in
chart coordinates, by a single unit of the coefficient ring on all modules. -/
theorem exists_unit_smul_localHomologySingletonIso {K : Type w} [Ring K]
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source)
    (θ : OpenPartialHomeomorph N F) {y : N} (hy : y ∈ θ.source)
    (e : ∀ R : ModuleCat.{w} K, localHomology R {x} n ≅ localHomology R {y} n)
    (he : ∀ {R R' : ModuleCat.{w} K} (ψ : R ⟶ R'),
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ n ≫
        (e R').hom = (e R).hom ≫
          (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of N))).singularHomologyCoefficientMap ψ n) :
    ∃ u : Kˣ, ∀ (R : ModuleCat.{w} K)
      (z : (localHomology R {x} n : ModuleCat.{w} K)),
      (localHomologySingletonIso R θ hy hF).hom ((e R).hom z) =
        (u : K) • (localHomologySingletonIso R φ hx hE).hom z := by
  -- Read the given isomorphism in the two local coordinate systems.
  let k (R : ModuleCat.{w} K) : R ≅ R :=
    (localHomologySingletonIso R φ hx hE).symm ≪≫ e R ≪≫ localHomologySingletonIso R θ hy hF
  have hk {R R' : ModuleCat.{w} K} (ψ : R ⟶ R') : ψ ≫ (k R').hom = (k R).hom ≫ ψ := by
    apply (cancel_epi (localHomologySingletonIso R φ hx hE).hom).1
    simp only [k, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← localHomologySingletonIso_hom_coefficient_naturality_assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, ← Category.assoc, he ψ, Category.assoc,
      localHomologySingletonIso_hom_coefficient_naturality]
  -- Test on the free module and use the morphism sending one to v.
  let A := ModuleCat.of K K
  let a : K := (k A).hom (1 : K)
  have h (R : ModuleCat.{w} K) (v : R) : (k R).hom v = a • v := by
    have hc := ConcreteCategory.congr_hom (hk (ModuleCat.ofHom (LinearMap.toSpanSingleton K R v)))
      (1 : K)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hc
    change (k R).hom ((1 : K) • v) = a • v at hc
    rwa [one_smul] at hc
  have hu : IsUnit a := by
    let b : K := (k A).inv (1 : K)
    refine ⟨⟨a, b, ?_, ?_⟩, rfl⟩
    · change a • (k A).inv (1 : K) = (1 : K)
      rw [← h, ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
    · change b • (k A).hom (1 : K) = (1 : K)
      rw [← map_smul]
      change (k A).hom (b * 1 : K) = (1 : K)
      rw [mul_one, show b = (k A).inv (1 : K) from rfl, ← ConcreteCategory.comp_apply,
        Iso.inv_hom_id, ConcreteCategory.id_apply]
  refine ⟨hu.unit, fun R z ↦ ?_⟩
  have hc := h R ((localHomologySingletonIso R φ hx hE).hom z)
  simp only [k, Iso.trans_hom, Iso.symm_hom, ConcreteCategory.comp_apply,
    Iso.hom_inv_id_apply] at hc
  exact hc

variable [ChartedSpace E M] [ChartedSpace F N]

omit [T1Space M] [T1Space N]

/-- Every change of chart acts by a single unit on all coefficient modules.
In particular its action is a common sign on all abelian groups. -/
theorem exists_unit_smul_localHomology_chart (K : Type w) [Ring K]
    (e : OpenPartialHomeomorph M N) {x : M} (hx : x ∈ e.source) :
    letI := ChartedSpace.t1Space E M
    letI := ChartedSpace.t1Space F N
    ∃ u : Kˣ, ∀ (R : ModuleCat.{w} K) (z : (localHomology R {x} n : ModuleCat.{w} K)),
      (localHomologySingletonIso R (chartAt F (e x)) (mem_chart_source F (e x)) hF).hom
        ((singularHomologyComplSingletonIsoOfChart R e hx n).hom z) =
      (u : K) • (localHomologySingletonIso R (chartAt E x) (mem_chart_source E x) hE).hom z := by
  have := ChartedSpace.t1Space E M
  have := ChartedSpace.t1Space F N
  exact exists_unit_smul_localHomologySingletonIso hE hF _ (mem_chart_source E x) _
    (mem_chart_source F (e x)) (fun R ↦ singularHomologyComplSingletonIsoOfChart R e hx n)
    (fun ψ ↦ singularHomologyComplSingletonIsoOfChart_hom_coefficient_naturality e hx ψ n)

/-- A continuous injection between manifolds of equal dimensions acts by a single
unit on the local homology at a point for all coefficient modules. -/
theorem exists_unit_smul_localHomology_injective (K : Type w) [Ring K]
    (j : C(M, N)) (hj : Function.Injective j) (x : M) :
    letI := ChartedSpace.t1Space E M
    letI := ChartedSpace.t1Space F N
    ∃ u : Kˣ, ∀ (R : ModuleCat.{w} K) (z : (localHomology R {x} n : ModuleCat.{w} K)),
      (localHomologySingletonIso R (chartAt F (j x)) (mem_chart_source F (j x)) hF).hom
        (localHomologyMap R j (S := {x}) (T := {j x}) (fun _ h ↦ hj h) n z) =
      (u : K) • (localHomologySingletonIso R (chartAt E x) (mem_chart_source E x) hE).hom z := by
  have := ChartedSpace.t1Space E M
  have := ChartedSpace.t1Space F N
  have hx : j ⁻¹' {j x} ⊆ {x} := fun _ h ↦ hj h
  have hi (R : ModuleCat.{w} K) :=
    isIso_localHomologyMap_singleton_of_isOpenEmbedding R j
      (j.continuous.isOpenEmbedding_of_injective hj (hE.trans hF.symm)) (a := x) rfl hx n
  refine exists_unit_smul_localHomologySingletonIso hE hF _ (mem_chart_source E x) _
    (mem_chart_source F (j x)) (fun R ↦ asIso (localHomologyMap R j hx n)) ?_
  intro R R' ψ
  rw [asIso_hom, asIso_hom, localHomologyMap_def, localHomologyMap_def,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap]

variable {K : Type w} [Ring K] [Subsingleton Kˣ] (R : ModuleCat.{w} K) (eR : R ≃ₗ[K] K)

/-- In particular, the mod-two local degree is unchanged by excision in any chart. -/
theorem localHomologySingletonLinearEquiv_chart (e : OpenPartialHomeomorph M N)
    {x : M} (hx : x ∈ e.source) (z : (localHomology R {x} n : ModuleCat.{w} K)) :
    letI := ChartedSpace.t1Space E M
    letI := ChartedSpace.t1Space F N
    localHomologySingletonLinearEquiv R hF eR (e x)
      ((singularHomologyComplSingletonIsoOfChart R e hx n).hom z) =
    localHomologySingletonLinearEquiv R hE eR x z := by
  obtain ⟨u, hu⟩ := exists_unit_smul_localHomology_chart hE hF K e hx
  have he := hu R z
  rw [Subsingleton.elim u 1, Units.val_one, one_smul] at he
  exact congrArg eR he

/-- A continuous injection between equidimensional manifolds preserves local mod-two
coordinates under the map of punctured pairs. -/
theorem localHomologySingletonLinearEquiv_injective (j : C(M, N))
    (hj : Function.Injective j) (x : M)
    (z : (localHomology R {x} n : ModuleCat.{w} K)) :
    letI := ChartedSpace.t1Space E M
    letI := ChartedSpace.t1Space F N
    localHomologySingletonLinearEquiv R hF eR (j x)
      (localHomologyMap R j (S := {x}) (T := {j x}) (fun _ h ↦ hj h) n z) =
    localHomologySingletonLinearEquiv R hE eR x z := by
  obtain ⟨u, hu⟩ := exists_unit_smul_localHomology_injective hE hF K j hj x
  have he := hu R z
  rw [Subsingleton.elim u 1, Units.val_one, one_smul] at he
  exact congrArg eR he

end Transition

end TauCeti
end
