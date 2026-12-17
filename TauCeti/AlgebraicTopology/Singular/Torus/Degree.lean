/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.Pi
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Transpose
public import TauCeti.AlgebraicTopology.Singular.Torus.AddCircle
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology

/-!
# The degree of a self-map of a torus is the determinant on first homology

Let `Tⁿ = Fin n → ℝ / pℤ` be the torus of `n` additive circles, `p > 0`. Its top homology
`Hₙ(Tⁿ; ℤ)` is free of rank one, so a continuous map `g : Tⁿ → Tⁿ` acts on it by an integer, the
*degree* of `g`. This file proves that the degree is the determinant of the action `g_*` of `g` on
`H₁(Tⁿ; ℤ) ≅ ℤⁿ`:

`g_* z = det (g_* : H₁(Tⁿ; ℤ) → H₁(Tⁿ; ℤ)) • z` for every `z ∈ Hₙ(Tⁿ; ℤ)`

(`AddCircle.singularHomologyMap_pi_eq_det_smul`), and the same for every space homeomorphic to
`Tⁿ` (`ContinuousMap.singularHomologyMap_eq_det_smul_of_homeomorph`). The map `g` is arbitrary:
it need not be a homomorphism, nor a homeomorphism. For a homeomorphism, `g_*` is invertible on
`H₁`, so its determinant, the degree, is a unit of `ℤ`, that is `±1`. For an integer matrix `A`,
the map `x ↦ A • x` acts on `H₁(Tⁿ; ℤ) = ℤⁿ` by `A`, so it has degree `det A`
(`Matrix.singularHomologyMap_smulVecHom_eq_det_smul`): the swap of the two circles of `T²` has
degree `-1`.

For continuous homomorphisms of tori the naturality of the Pontryagin isomorphism
`⋀ⁿ H₁(Tⁿ) ≅ Hₙ(Tⁿ)` (`TopCat.pontryaginExteriorPower_naturality`) already computes the action on
`Hₙ`. An arbitrary map is not a homomorphism, and the proof goes through cohomology, where the cup
product is natural for all continuous maps:

* the cup product identifies `Hⁿ(Tⁿ; ℤ)` with `⋀ⁿ H¹(Tⁿ; ℤ)`
  (`AddCircle.bijective_singularCupExteriorPower_pi`), so `g^*` acts on `Hⁿ(Tⁿ; ℤ)` as
  `⋀ⁿ g^* = det (g^*)` (`TopCat.singularCohomologyMap_eq_det_smul_of_surjective`,
  `AddCircle.singularCohomologyMap_pi_eq_det_smul`);
* by the universal coefficient theorem `g^*` on `H¹(Tⁿ; ℤ)` is the transpose of `g_*` on
  `H₁(Tⁿ; ℤ)`, so the two have the same determinant (`TopCat.det_singularCohomologyMap_one`);
* the Kronecker pairing `⟨g^* x, z⟩ = ⟨x, g_* z⟩` transports the scalar action on `Hⁿ(Tⁿ; ℤ)` to
  the free module `Hₙ(Tⁿ; ℤ)`
  (`TopCat.singularHomologyMap_eq_smul_of_singularCohomologyMap_eq_smul`).

On the two-torus this is the input for intersection numbers of curves: a self-map of a torus
multiplies the class of `H₂` by the determinant of its action on `H₁`.

## Main results

* `AddCircle.singularCohomologyMap_pi_eq_det_smul`: a self-map of `Tⁿ` acts on `Hⁿ(Tⁿ; ℤ)` by the
  determinant of its action on `H¹(Tⁿ; ℤ)`.
* `AddCircle.singularHomologyMap_pi_eq_det_smul`: a self-map of `Tⁿ` acts on `Hₙ(Tⁿ; ℤ)` by the
  determinant of its action on `H₁(Tⁿ; ℤ)`.
* `ContinuousMap.singularHomologyMap_eq_det_smul_of_homeomorph`: the same for a self-map of any
  space homeomorphic to `Tⁿ`.
* `Matrix.det_singularHomologyMap_smulVecHom`, `Matrix.singularHomologyMap_smulVecHom_eq_det_smul`:
  the map `x ↦ A • x` of an integer matrix has determinant `det A` on `H₁(Tⁿ; ℤ)`, and acts on
  `Hₙ(Tⁿ; ℤ)` by `det A`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 3.16 (the cohomology ring of a torus is an exterior algebra) and Section 3.1,
  Theorem 3.2 (the universal coefficient theorem).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti

universe w

namespace AddCircle

-- The cohomology of the torus is developed with the linear structure `ModuleCat.instLinear` of
-- `ModuleCat ℤ`; instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

variable (p : ℝ) [Fact (0 < p)]

/-- **A self-map of a torus acts on top cohomology by its determinant on `H¹`.** For every
continuous map `g` of the torus `Tⁿ = Fin n → ℝ / pℤ` to itself, the pullback `g^*` is
multiplication on `Hⁿ(Tⁿ; ℤ)` by the determinant of `g^*` on `H¹(Tⁿ; ℤ)`. -/
theorem singularCohomologyMap_pi_eq_det_smul {n : ℕ}
    (g : TopCat.of (Fin n → AddCircle p) ⟶ TopCat.of (Fin n → AddCircle p))
    (x : (TopCat.of (Fin n → AddCircle p)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) n) :
    TopCat.singularCohomologyMap g n x =
      LinearMap.det (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ)) g 1).hom • x :=
  -- The general statement is for the `Module ℤ` action of the cohomology object, which agrees
  -- with the `AddCommGroup` `zsmul` of the statement by `int_smul_eq_zsmul`.
  (TopCat.singularCohomologyMap_eq_det_smul_of_surjective (singularCup_self_pi p n)
    ((nonempty_basis_singularCohomology_pi p n 1).some.reindex
      (finCongr (Nat.choose_one_right n)))
    (surjective_singularCupExteriorPower_pi p n n) g x).trans (int_smul_eq_zsmul _ _ _)

/-- **The degree of a self-map of a torus is its determinant on first homology.** For every
continuous map `g` of the torus `Tⁿ = Fin n → ℝ / pℤ` to itself, `g_*` is multiplication on
`Hₙ(Tⁿ; ℤ)` by the determinant of `g_*` on `H₁(Tⁿ; ℤ)`. -/
theorem singularHomologyMap_pi_eq_det_smul {n : ℕ}
    (g : TopCat.of (Fin n → AddCircle p) ⟶ TopCat.of (Fin n → AddCircle p))
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ _)).obj
      (TopCat.of (Fin n → AddCircle p))) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ _)).map g z =
      LinearMap.det (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).map g).hom •
        z := by
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  rw [← TopCat.det_singularCohomologyMap_one]
  -- As in `singularCohomologyMap_pi_eq_det_smul`, the general statements are for the `Module ℤ`
  -- actions, which agree with `zsmul` by `int_smul_eq_zsmul`.
  exact (TopCat.singularHomologyMap_eq_smul_of_singularCohomologyMap_eq_smul _
    (fun _ _ ↦ ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _))
    (fun x ↦ (singularCohomologyMap_pi_eq_det_smul p g x).trans (int_smul_eq_zsmul _ _ _).symm)
    z).trans (int_smul_eq_zsmul _ _ _)

end AddCircle

namespace ContinuousMap

/-- **The degree of a self-map of a space homeomorphic to a torus is its determinant on first
homology.** If `X` is homeomorphic to the torus `Fin n → ℝ / pℤ`, then every continuous map
`g : X → X` acts on `Hₙ(X; ℤ)` as multiplication by the determinant of its action on
`H₁(X; ℤ)`. -/
theorem singularHomologyMap_eq_det_smul_of_homeomorph {X : Type} [TopologicalSpace X] {n : ℕ}
    {p : ℝ} [Fact (0 < p)] (g : C(X, X)) (hX : Nonempty (X ≃ₜ (Fin n → AddCircle p)))
    (z : ((singularChains ℤ).obj (TopCat.of X)).homology n) :
    singularHomologyMap ℤ n g z = LinearMap.det (singularHomologyMap ℤ 1 g) • z := by
  -- `singularHomologyMap` is the map of the singular homology functor with coefficients
  -- `ModuleCat.of ℤ ℤ`, which is the monoidal unit `𝟙_ (ModuleCat ℤ)` of the torus statements.
  revert z
  change ∀ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ _)).obj (TopCat.of X),
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ _)).map (TopCat.ofHom g) z =
      LinearMap.det (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).map
        (TopCat.ofHom g)).hom • z
  intro z
  obtain ⟨e⟩ := hX
  -- Conjugate `g` by `e` to the self-map `g'` of the torus.
  let E : TopCat.of (Fin n → AddCircle p) ≅ TopCat.of X := (TopCat.isoOfHomeo e).symm
  let g' := E.hom ≫ TopCat.ofHom g ≫ E.inv
  have hg : TopCat.ofHom g = E.inv ≫ g' ≫ E.hom := by simp [g']
  let H := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).mapIso E).toLinearEquiv
  have hH : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).map (TopCat.ofHom g)).hom =
      H.toLinearMap ∘ₗ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).map g').hom ∘ₗ
        H.symm.toLinearMap := by
    rw [hg, Functor.map_comp, Functor.map_comp]
    -- `H` and `H.symm` are the maps of `E.hom` and `E.inv`.
    rfl
  rw [hH, LinearMap.det_conj, hg, Functor.map_comp, Functor.map_comp, ModuleCat.comp_apply,
    ModuleCat.comp_apply, AddCircle.singularHomologyMap_pi_eq_det_smul, map_zsmul,
    ← ModuleCat.comp_apply, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    ModuleCat.id_apply]

end ContinuousMap

namespace Matrix

open ContinuousMap (singularHomologyMap)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- An integer matrix `A` acts on `H₁(Tⁱ; ℤ) ≅ ℤⁱ` by `A` through the map `x ↦ A • x` of the torus
`Tⁱ = ι → ℝ / pℤ`, so the determinant of this action is `det A`. -/
theorem det_singularHomologyMap_smulVecHom (A : Matrix ι ι ℤ) (hp : p ≠ 0) :
    LinearMap.det (singularHomologyMap ℤ 1 (A.smulVecHom (AddCircle p)).toContinuousMap) =
      A.det := by
  let e := torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ hp
  have h : e.toLinearMap ∘ₗ singularHomologyMap ℤ 1 (A.smulVecHom (AddCircle p)).toContinuousMap
      ∘ₗ e.symm.toLinearMap = toLin' A := by
    refine LinearMap.ext fun v ↦ ?_
    have hv := torusFirstHomologyEquiv_homologyMap_smulVecHom A hp (e.symm v)
    rw [LinearEquiv.apply_symm_apply] at hv
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, toLin'_apply', mulVecLin_apply]
    exact hv
  rw [← LinearMap.det_conj _ e, h, Matrix.toLin'_apply', Matrix.det_mulVecLin]

/-- **An integer matrix acts on the top homology of a torus by its determinant.** For `p > 0` and
an integer matrix `A` of size `n`, the map `x ↦ A • x` of the torus `Tⁿ = Fin n → ℝ / pℤ` is
multiplication by `det A` on `Hₙ(Tⁿ; ℤ)`. For instance the swap of the two circles of `T²` acts
by `-1`, the sign of the transposition, where the permanent of its matrix would be `1`. -/
theorem singularHomologyMap_smulVecHom_eq_det_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    [Fact (0 < p)] (z : ((singularChains ℤ).obj (TopCat.of (Fin n → AddCircle p))).homology n) :
    singularHomologyMap ℤ n (A.smulVecHom (AddCircle p)).toContinuousMap z = A.det • z := by
  rw [ContinuousMap.singularHomologyMap_eq_det_smul_of_homeomorph _ ⟨Homeomorph.refl _⟩,
    det_singularHomologyMap_smulVecHom A (Fact.out : 0 < p).ne']

end Matrix
