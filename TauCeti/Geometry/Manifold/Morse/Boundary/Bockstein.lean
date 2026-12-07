/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex
import TauCeti.Algebra.Homology.Linear
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Change of coefficients and the Bockstein map in Morse cohomology

Let `f` be a Morse function on a compact boundaryless manifold, `X` an adapted pseudo-gradient and
`𝔬` orientations of its unstable manifolds, and suppose that the integral Morse boundary squares to
zero, so that the Morse cochain complexes `C^*_M(f; R) = Hom_ℤ(CM_*(f; ℤ), R)`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplex`) are defined for every ring `R`.

**Change of coefficients.** A ring homomorphism `φ : R →+* S` acts on cochains by postcomposition,
`a ↦ φ ∘ a`. This map is `φ`-semilinear, so it is a cochain map from `C^*_M(f; R)` to the
restriction of scalars of `C^*_M(f; S)` along `φ`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplexCoeffMap`). Restriction of scalars is
exact, so it commutes with cohomology, and the cochain map induces the **change of coefficients**
`H^n_M(f; R) → H^n_M(f; S)` on Morse cohomology, a `φ`-semilinear map
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap`). For a cocycle `a`, the cochain
`φ ∘ a` is again a cocycle
(`TauCeti.IsAdaptedPseudoGradient.exists_iCycles_eq_toIntLinearMap_comp_iCycles`), and the change
of coefficients sends the class of `a` to the class of `φ ∘ a`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap_homologyπ`). The change of
coefficients is functorial: it is the identity along the identity ring homomorphism, and along a
composite `ψ.comp φ` it is the change along `φ` followed by the change along `ψ`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap_id` and
`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap_comp`, with the cochain-level
`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplexCoeffMap_id_f_apply` and
`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplexCoeffMap_comp_f_apply`).

**The Bockstein map.** For `n ≠ 0`, the coefficient sequence `0 → ℤ --n--> ℤ → ℤ/n → 0` stays
exact after applying `Hom_ℤ(CM_k(f; ℤ), -)`, because the integral Morse chains are free. So

`0 → C^*_M(f; ℤ) --n--> C^*_M(f; ℤ) --ρ--> C^*_M(f; ℤ/n) → 0`

is a short exact sequence of cochain complexes of abelian groups
(`TauCeti.IsAdaptedPseudoGradient.shortExact_signedMorseBocksteinShortComplex`), where `ρ` is the
reduction modulo `n`. Its connecting map is the **Bockstein map**
`β : H^i_M(f; ℤ/n) → H^{i+1}_M(f; ℤ)` (`TauCeti.IsAdaptedPseudoGradient.signedMorseBockstein`). It
sends the class of a cocycle `ā` to the class of `(1/n) δa` for an integral lift `a` of `ā`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBockstein_homologyπ`). The long exact cohomology
sequence of the coefficient sequence reads

`H^i_M(f; ℤ) --n--> H^i_M(f; ℤ) --ρ--> H^i_M(f; ℤ/n) --β--> H^{i+1}_M(f; ℤ) --n--> H^{i+1}_M(f; ℤ)`

(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap_eq_zero_iff`,
`TauCeti.IsAdaptedPseudoGradient.signedMorseBockstein_eq_zero_iff` and
`TauCeti.IsAdaptedPseudoGradient.exists_signedMorseBockstein_eq_iff`): the integral classes which
reduce to zero are the multiples of `n`, the classes modulo `n` which are reductions of integral
classes are those with vanishing Bockstein, and the Bocksteins are the integral classes killed by
`n`. So the Bockstein map measures the `n`-torsion of integral Morse cohomology. This is the Morse
counterpart of the Bockstein map of singular cohomology, `TopCat.singularCohomologyBockstein`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplexCoeffMap`: change of coefficients on
  Morse cochains along a ring homomorphism.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap`: change of coefficients on Morse
  cohomology.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBocksteinShortComplex`: the short exact sequence of
  Morse cochain complexes of `0 → ℤ --n--> ℤ → ℤ/n → 0`.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBockstein`: the Bockstein map
  `H^i_M(f; ℤ/n) → H^{i+1}_M(f; ℤ)`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_iCycles_eq_toIntLinearMap_comp_iCycles`: change of
  coefficients on cocycles.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap_homologyπ`: change of coefficients
  on classes of cocycles.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap_id` and
  `TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap_comp`: functoriality of the
  change of coefficients.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseBockstein_homologyπ`: the Bockstein map on classes
  of cocycles.
* `TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap_eq_zero_iff`,
  `TauCeti.IsAdaptedPseudoGradient.signedMorseBockstein_eq_zero_iff` and
  `TauCeti.IsAdaptedPseudoGradient.exists_signedMorseBockstein_eq_iff`: the long exact cohomology
  sequence of the coefficient sequence.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.E (Bockstein
  homomorphisms).
-/

public section

open CategoryTheory
open scoped ContDiff Manifold

universe u v

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {𝔬 : MorseOrientation f X}
  {hf : IsMorse 𝓘(ℝ, E) f}
  (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)

/-! ### Change of coefficients -/

section ChangeOfCoefficients

variable {R S : Type v} [Ring R] [Ring S] (φ : R →+* S)

variable (hX 𝔬 hf) in
/-- **Change of coefficients on Morse cochains.** A ring homomorphism `φ : R →+* S` sends a Morse
cochain `a : CM_n(f; ℤ) → R` to `φ ∘ a`. These maps commute with the coboundaries `δa = a ∘ ∂`, so
they form a cochain map from the Morse cochain complex with coefficients in `R` to the restriction
of scalars along `φ` of the Morse cochain complex with coefficients in `S`. -/
noncomputable def signedMorseCochainComplexCoeffMap :
    hX.signedMorseCochainComplex 𝔬 hf R hsq ⟶
      ((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj
        (hX.signedMorseCochainComplex 𝔬 hf S hsq) where
  f n := ModuleCat.semilinearMapAddEquiv φ _ _
    ({ toFun a := φ.toAddMonoidHom.toIntLinearMap ∘ₗ a
       map_add' a b := by ext; simp
       map_smul' r a := by ext; simp } :
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) →ₛₗ[φ]
        (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] S))
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [Functor.mapHomologicalComplex_obj_d, signedMorseCochainComplex_d,
      signedMorseCochainComplex_d]
    -- Both sides send a cochain `a` to `φ ∘ a ∘ ∂`, by definition of the composites.
    exact ModuleCat.hom_ext (LinearMap.ext fun a ↦ LinearMap.ext fun c ↦ rfl)

/-- The change of coefficients along `φ` sends a Morse cochain `a` to `φ ∘ a`. -/
-- `simp` writes the terms of the restriction of scalars of a complex as the restrictions of scalars
-- of its terms, so the target of the morphism applied is named in that form.
@[simp]
theorem signedMorseCochainComplexCoeffMap_f_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ConcreteCategory.hom
        (Y := (ModuleCat.restrictScalars φ).obj ((hX.signedMorseCochainComplex 𝔬 hf S hsq).X n))
        ((hX.signedMorseCochainComplexCoeffMap 𝔬 hf hsq φ).f n) a =
      φ.toAddMonoidHom.toIntLinearMap ∘ₗ a :=
  (rfl)

-- Not `@[simp]`: `signedMorseCochainComplexCoeffMap_f_apply` already rewrites the left-hand side.
/-- The change of coefficients along the identity ring homomorphism fixes every Morse cochain. -/
theorem signedMorseCochainComplexCoeffMap_id_f_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ConcreteCategory.hom
        (Y := (ModuleCat.restrictScalars (RingHom.id R)).obj
          ((hX.signedMorseCochainComplex 𝔬 hf R hsq).X n))
        ((hX.signedMorseCochainComplexCoeffMap 𝔬 hf hsq (RingHom.id R)).f n) a = a :=
  (rfl)

-- Not `@[simp]`: `signedMorseCochainComplexCoeffMap_f_apply` already rewrites both sides.
/-- The change of coefficients along a composite `ψ.comp φ` of ring homomorphisms is the change of
coefficients along `φ` followed by the change of coefficients along `ψ`. -/
theorem signedMorseCochainComplexCoeffMap_comp_f_apply {T : Type v} [Ring T] (ψ : S →+* T)
    (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ConcreteCategory.hom
        (Y := (ModuleCat.restrictScalars (ψ.comp φ)).obj
          ((hX.signedMorseCochainComplex 𝔬 hf T hsq).X n))
        ((hX.signedMorseCochainComplexCoeffMap 𝔬 hf hsq (ψ.comp φ)).f n) a =
      ConcreteCategory.hom
        (Y := (ModuleCat.restrictScalars ψ).obj ((hX.signedMorseCochainComplex 𝔬 hf T hsq).X n))
        ((hX.signedMorseCochainComplexCoeffMap 𝔬 hf hsq ψ).f n)
        (ConcreteCategory.hom
          (Y := (ModuleCat.restrictScalars φ).obj ((hX.signedMorseCochainComplex 𝔬 hf S hsq).X n))
          ((hX.signedMorseCochainComplexCoeffMap 𝔬 hf hsq φ).f n) a) :=
  (rfl)

variable (hX 𝔬 hf) in
/-- **Change of coefficients on Morse cohomology.** The map `H^n_M(f; R) → H^n_M(f; S)` induced by
a ring homomorphism `φ : R →+* S`, as a morphism of `R`-modules into the restriction of scalars of
`H^n_M(f; S)` along `φ`, that is, as a `φ`-semilinear map. Restriction of scalars is exact, so it
commutes with cohomology. -/
noncomputable def signedMorseCohomologyCoeffMap (n : ℕ) :
    (hX.signedMorseCochainComplex 𝔬 hf R hsq).homology n ⟶
      (ModuleCat.restrictScalars φ).obj ((hX.signedMorseCochainComplex 𝔬 hf S hsq).homology n) :=
  HomologicalComplex.homologyMap (hX.signedMorseCochainComplexCoeffMap 𝔬 hf hsq φ) n ≫
    ((ModuleCat.restrictScalars φ).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app _

/-- The change of coefficients is the map induced on cohomology by the cochain map
`signedMorseCochainComplexCoeffMap`, followed by the identification of the cohomology of the
restriction of scalars of `C^*_M(f; S)` with the restriction of scalars of its cohomology. -/
theorem signedMorseCohomologyCoeffMap_apply {n : ℕ}
    (y : (hX.signedMorseCochainComplex 𝔬 hf R hsq).homology n) :
    hX.signedMorseCohomologyCoeffMap 𝔬 hf hsq φ n y =
      ((ModuleCat.restrictScalars φ).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app _
        (HomologicalComplex.homologyMap (hX.signedMorseCochainComplexCoeffMap 𝔬 hf hsq φ) n y) :=
  (rfl)

/-- **Change of coefficients on cocycles.** For a cocycle `z` of the Morse cochain complex with
coefficients in `R`, the cochain `φ ∘ z` is a cocycle with coefficients in `S`: its coboundary is
`φ ∘ z ∘ ∂ = φ ∘ δz = 0`. -/
theorem exists_iCycles_eq_toIntLinearMap_comp_iCycles {n : ℕ}
    (z : (hX.signedMorseCochainComplex 𝔬 hf R hsq).cycles n) :
    ∃ z' : (hX.signedMorseCochainComplex 𝔬 hf S hsq).cycles n,
      (hX.signedMorseCochainComplex 𝔬 hf S hsq).iCycles n z' =
        φ.toAddMonoidHom.toIntLinearMap ∘ₗ
          (hX.signedMorseCochainComplex 𝔬 hf R hsq).iCycles n z := by
  have h0 := (signedMorseCochainComplex_d_apply hsq n _).symm.trans
    ((hX.signedMorseCochainComplex 𝔬 hf R hsq).moduleCat_d_iCycles_apply n (n + 1) z)
  exact ⟨_, HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ (n + 1) (by simp)
    ((signedMorseCochainComplex_d_apply hsq n _).trans
      (LinearMap.ext fun c ↦ (congrArg φ (LinearMap.congr_fun h0 c)).trans (map_zero φ)))⟩

/-- **Change of coefficients on classes.** If the cocycle `z'` with coefficients in `S` is the
cocycle `z` with coefficients in `R` composed with `φ`, the change of coefficients sends the class
of `z` to the class of `z'`. -/
theorem signedMorseCohomologyCoeffMap_homologyπ {n : ℕ}
    (z : (hX.signedMorseCochainComplex 𝔬 hf R hsq).cycles n)
    (z' : (hX.signedMorseCochainComplex 𝔬 hf S hsq).cycles n)
    (h : (hX.signedMorseCochainComplex 𝔬 hf S hsq).iCycles n z' =
      φ.toAddMonoidHom.toIntLinearMap ∘ₗ (hX.signedMorseCochainComplex 𝔬 hf R hsq).iCycles n z) :
    hX.signedMorseCohomologyCoeffMap 𝔬 hf hsq φ n
        ((hX.signedMorseCochainComplex 𝔬 hf R hsq).homologyπ n z) =
      (hX.signedMorseCochainComplex 𝔬 hf S hsq).homologyπ n z' := by
  -- The change of coefficients of a class is restriction of scalars applied to the class map of
  -- the cochains with coefficients in `S`, at the cocycle `cyclesMap z` transported along the
  -- identification `mapCyclesIso` of the cocycles.
  have key := congrArg (fun g ↦ g z)
    (congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyπ_naturality_assoc
      (hX.signedMorseCochainComplexCoeffMap 𝔬 hf hsq φ) n
      (((ModuleCat.restrictScalars.{max u v} φ).mapHomologicalComplexCompHomologyFunctorIso _
        n).hom.app (hX.signedMorseCochainComplex 𝔬 hf S hsq))))
  rw [Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app] at key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key
  rw [signedMorseCohomologyCoeffMap, ModuleCat.comp_apply]
  refine key.trans (congrArg _ ?_)
  -- The transported cocycle is `z'`, since both have underlying cochain `φ ∘ z`.
  refine (hX.signedMorseCochainComplex 𝔬 hf S hsq).moduleCat_iCycles_injective n ?_
  have hi := congrArg (fun g ↦ ModuleCat.Hom.hom g
      (HomologicalComplex.cyclesMap (hX.signedMorseCochainComplexCoeffMap 𝔬 hf hsq φ) n z))
    (Functor.mapCyclesIso_hom_comp_map_iCycles (ModuleCat.restrictScalars.{max u v} φ)
      (ComplexShape.up ℕ) n (hX.signedMorseCochainComplex 𝔬 hf S hsq))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
  refine hi.trans ?_
  rw [h]
  -- The cochain map sends `iCycles z` to `φ ∘ iCycles z`
  -- (`signedMorseCochainComplexCoeffMap_f_apply`).
  exact congrArg (fun g ↦ ModuleCat.Hom.hom g z)
    (HomologicalComplex.cyclesMap_i (hX.signedMorseCochainComplexCoeffMap 𝔬 hf hsq φ) n)

/-- **Change of coefficients along the identity.** The change of coefficients along the identity
ring homomorphism is the identity of Morse cohomology. -/
theorem signedMorseCohomologyCoeffMap_id {n : ℕ}
    (y : (hX.signedMorseCochainComplex 𝔬 hf R hsq).homology n) :
    hX.signedMorseCohomologyCoeffMap 𝔬 hf hsq (RingHom.id R) n y = y := by
  obtain ⟨z, rfl⟩ := (hX.signedMorseCochainComplex 𝔬 hf R hsq).moduleCat_homologyπ_surjective n y
  exact signedMorseCohomologyCoeffMap_homologyπ hsq _ z z rfl

/-- **Change of coefficients along a composite.** The change of coefficients along a composite
`ψ.comp φ` of ring homomorphisms is the change of coefficients along `φ` followed by the change of
coefficients along `ψ`. -/
theorem signedMorseCohomologyCoeffMap_comp {T : Type v} [Ring T] (ψ : S →+* T) {n : ℕ}
    (y : (hX.signedMorseCochainComplex 𝔬 hf R hsq).homology n) :
    hX.signedMorseCohomologyCoeffMap 𝔬 hf hsq (ψ.comp φ) n y =
      hX.signedMorseCohomologyCoeffMap 𝔬 hf hsq ψ n
        (hX.signedMorseCohomologyCoeffMap 𝔬 hf hsq φ n y) := by
  obtain ⟨z, rfl⟩ := (hX.signedMorseCochainComplex 𝔬 hf R hsq).moduleCat_homologyπ_surjective n y
  -- The cocycles `φ ∘ z` and `(ψ.comp φ) ∘ z`.
  obtain ⟨z₁, hz₁⟩ := exists_iCycles_eq_toIntLinearMap_comp_iCycles hsq φ z
  obtain ⟨z₂, hz₂⟩ := exists_iCycles_eq_toIntLinearMap_comp_iCycles hsq (ψ.comp φ) z
  rw [signedMorseCohomologyCoeffMap_homologyπ hsq φ z z₁ hz₁,
    signedMorseCohomologyCoeffMap_homologyπ hsq (ψ.comp φ) z z₂ hz₂]
  -- Both cocycles have underlying cochain `ψ ∘ φ ∘ z`.
  exact (signedMorseCohomologyCoeffMap_homologyπ hsq ψ z₁ z₂
    (hz₂.trans (congrArg (ψ.toAddMonoidHom.toIntLinearMap ∘ₗ ·) hz₁.symm))).symm

end ChangeOfCoefficients

/-! ### The Bockstein map -/

section Bockstein

variable (n : ℕ)

variable (hX 𝔬 hf) in
/-- The sequence `C^*_M(f; ℤ) --n--> C^*_M(f; ℤ) --ρ--> C^*_M(f; ℤ/n)` of Morse cochain complexes of
abelian groups, where `ρ` is the reduction of the coefficients modulo `n`, induced by the
coefficient sequence `0 → ℤ --n--> ℤ → ℤ/n → 0`. -/
noncomputable abbrev signedMorseBocksteinShortComplex :
    ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk ((n : ℤ) • 𝟙 (hX.signedMorseCochainComplex 𝔬 hf ℤ hsq))
    (hX.signedMorseCochainComplexCoeffMap 𝔬 hf hsq (Int.castRingHom (ZMod n))) <| by
      refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun
        (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} →₀ ℤ) →ₗ[ℤ] ℤ) ↦
          ?_)
      -- In degree `k` the composite sends a cochain `a` to the reduction `ρ ∘ (n • a)` of `n • a`
      -- by definition of the composite, and this is `n • (ρ ∘ a) = 0`.
      exact (signedMorseCochainComplexCoeffMap_f_apply hsq _ k ((n : ℤ) • a)).trans
        (LinearMap.ext fun c ↦ by simp :
          (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap ∘ₗ ((n : ℤ) • a) = 0)

/-- The first map of the Bockstein sequence induces multiplication by `n` on cohomology. -/
private theorem homologyMap_signedMorseBocksteinShortComplex_f_apply {i : ℕ}
    (y : (hX.signedMorseCochainComplex 𝔬 hf ℤ hsq).homology i) :
    HomologicalComplex.homologyMap (hX.signedMorseBocksteinShortComplex 𝔬 hf hsq n).f i y =
      n • y := by
  rw [HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id, natCast_zsmul]
  simp

variable [NeZero n]

/-- **The Bockstein sequence is short exact.** Since the integral Morse chains are free abelian
groups, `Hom_ℤ(CM_k(f; ℤ), -)` keeps the coefficient sequence `0 → ℤ --n--> ℤ → ℤ/n → 0` exact, so
`0 → C^*_M(f; ℤ) --n--> C^*_M(f; ℤ) --ρ--> C^*_M(f; ℤ/n) → 0` is a short exact sequence of cochain
complexes. -/
theorem shortExact_signedMorseBocksteinShortComplex :
    (hX.signedMorseBocksteinShortComplex 𝔬 hf hsq n).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k ↦ ?_
  -- In degree `k` the sequence is `Hom_ℤ(C, ℤ) --n--> Hom_ℤ(C, ℤ) → Hom_ℤ(C, ℤ/n)` for the free
  -- abelian group `C` on the critical points of index `k`; additive maps on `C` are determined by,
  -- and can be prescribed through, their values on the critical points.
  let ρ := (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap
  have hinj (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} →₀ ℤ)
      →ₗ[ℤ] ℤ) (h : (n : ℤ) • a = 0) : a = 0 :=
    LinearMap.ext fun c ↦ by
      simpa [NeZero.ne n] using LinearMap.congr_fun h c
  have hexact (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} →₀ ℤ)
      →ₗ[ℤ] ℤ) (h : ρ ∘ₗ a = 0) : ∃ b, (n : ℤ) • b = a := by
    refine ⟨Finsupp.linearCombination ℤ fun p ↦ a (Finsupp.single p 1) / n,
      Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_⟩
    have hp : (n : ℤ) ∣ a (Finsupp.single p 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (LinearMap.congr_fun h (Finsupp.single p 1))
    simpa using Int.mul_ediv_cancel' hp
  have hsurj (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} →₀ ℤ)
      →ₗ[ℤ] ZMod n) : ∃ b, ρ ∘ₗ b = a :=
    ⟨Finsupp.linearCombination ℤ fun p ↦ ((a (Finsupp.single p 1)).cast : ℤ),
      Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring (by simp [ρ])⟩
  -- By definition, the maps of the sequence in degree `k` are `a ↦ n • a` and `a ↦ ρ ∘ a`, so the
  -- three facts above apply to them directly.
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · -- A cochain reducing to zero modulo `n` is divisible by `n`.
    exact (ShortComplex.moduleCat_exact_iff _).2 fun a ha ↦ hexact a ha
  · -- Multiplication by `n` is injective on integral cochains.
    refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun a ha ↦ ?_)
    exact hinj a ha
  · -- Every cochain modulo `n` lifts to an integral cochain.
    exact (ModuleCat.epi_iff_surjective _).2 fun a ↦ hsurj a

variable (hX 𝔬 hf) in
/-- **The Bockstein map** `H^i_M(f; ℤ/n) → H^j_M(f; ℤ)`, for `i + 1 = j`: the connecting map of the
short exact sequence `0 → C^*_M(f; ℤ) --n--> C^*_M(f; ℤ) → C^*_M(f; ℤ/n) → 0` of Morse cochain
complexes, as a morphism of abelian groups. -/
noncomputable def signedMorseBockstein (i j : ℕ) (hij : i + 1 = j) :
    (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))).obj
        ((hX.signedMorseCochainComplex 𝔬 hf (ZMod n) hsq).homology i) ⟶
      (hX.signedMorseCochainComplex 𝔬 hf ℤ hsq).homology j :=
  (Functor.mapHomologicalComplexCompHomologyFunctorIso
      (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))) _ i).inv.app _ ≫
    (hX.shortExact_signedMorseBocksteinShortComplex hsq n).δ i j hij

/-- **The Bockstein map on classes.** Let `z` be a cocycle of degree `i` with coefficients in
`ℤ/n`, `a` an integral cochain lifting it, and `b` an integral cocycle of degree `j` with
`n • b = δa`. Then the Bockstein map sends the class of `z` to the class of `b`. -/
theorem signedMorseBockstein_homologyπ {i j : ℕ} (hij : i + 1 = j)
    (z : (hX.signedMorseCochainComplex 𝔬 hf (ZMod n) hsq).cycles i)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] ℤ)
    (ha : (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap ∘ₗ a =
      (hX.signedMorseCochainComplex 𝔬 hf (ZMod n) hsq).iCycles i z)
    (b : (hX.signedMorseCochainComplex 𝔬 hf ℤ hsq).cycles j)
    (hb : (n : ℤ) • (hX.signedMorseCochainComplex 𝔬 hf ℤ hsq).iCycles j b =
      (hX.signedMorseCochainComplex 𝔬 hf ℤ hsq).d i j a) :
    hX.signedMorseBockstein 𝔬 hf hsq n i j hij
        ((hX.signedMorseCochainComplex 𝔬 hf (ZMod n) hsq).homologyπ i z) =
      (hX.signedMorseCochainComplex 𝔬 hf ℤ hsq).homologyπ j b := by
  -- Transported to the restriction of scalars, the class of `z` is the class of the cocycle `z`
  -- seen through the identification `mapCyclesIso` of the cocycles.
  have h₁ := Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_apply
    (ModuleCat.restrictScalars.{u} (Int.castRingHom (ZMod n))) (ComplexShape.up ℕ) i
    (hX.signedMorseCochainComplex 𝔬 hf (ZMod n) hsq) z
  have h₂ := Functor.mapCyclesIso_inv_comp_iCycles_apply
    (ModuleCat.restrictScalars.{u} (Int.castRingHom (ZMod n))) (ComplexShape.up ℕ) i
    (hX.signedMorseCochainComplex 𝔬 hf (ZMod n) hsq) z
  -- The Bockstein map is the connecting map after this transport, and `a` lifts the transported
  -- cocycle.
  exact (congrArg (ConcreteCategory.hom
      ((hX.shortExact_signedMorseBocksteinShortComplex hsq n).δ i j hij)) h₁).trans
    ((hX.shortExact_signedMorseBocksteinShortComplex hsq n).moduleCat_δ_homologyπ i j hij _ a
      (ha.trans h₂.symm) b hb)

/-- The Bockstein map is the connecting map of the Bockstein sequence after the identification of
the restriction of scalars of the cohomology of `C^*_M(f; ℤ/n)` with the cohomology of its
restriction of scalars. -/
theorem signedMorseBockstein_eq_δ {i j : ℕ} (hij : i + 1 = j)
    (x : (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))).obj
      ((hX.signedMorseCochainComplex 𝔬 hf (ZMod n) hsq).homology i)) :
    hX.signedMorseBockstein 𝔬 hf hsq n i j hij x =
      (hX.shortExact_signedMorseBocksteinShortComplex hsq n).δ i j hij
        ((Functor.mapHomologicalComplexCompHomologyFunctorIso
          (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))) _ i).inv.app _ x) :=
  (rfl)

/-- **Exactness at `H^i_M(f; ℤ)` after multiplication by `n`.** An integral class reduces to zero
modulo `n` exactly when it is divisible by `n`. -/
theorem signedMorseCohomologyCoeffMap_eq_zero_iff {i : ℕ}
    (y : (hX.signedMorseCochainComplex 𝔬 hf ℤ hsq).homology i) :
    hX.signedMorseCohomologyCoeffMap 𝔬 hf hsq (Int.castRingHom (ZMod n)) i y = 0 ↔
      ∃ y', n • y' = y := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    ((hX.shortExact_signedMorseBocksteinShortComplex hsq n).homology_exact₂ i)
  rw [signedMorseCohomologyCoeffMap_apply]
  constructor
  · intro h
    obtain ⟨y', hy'⟩ := hex y ((ModuleCat.mono_iff_injective _).1 inferInstance
      (h.trans (map_zero _).symm))
    exact ⟨y', (homologyMap_signedMorseBocksteinShortComplex_f_apply hsq n y').symm.trans hy'⟩
  · rintro ⟨y', rfl⟩
    refine (congrArg _ ?_).trans (map_zero _)
    rw [← homologyMap_signedMorseBocksteinShortComplex_f_apply, ← ModuleCat.comp_apply,
      ← HomologicalComplex.homologyMap_comp, ShortComplex.zero,
      HomologicalComplex.homologyMap_zero]
    simp

/-- **Exactness at `H^i_M(f; ℤ/n)`.** A class modulo `n` is the reduction of an integral class
exactly when its Bockstein vanishes. -/
theorem signedMorseBockstein_eq_zero_iff {i j : ℕ} (hij : i + 1 = j)
    (x : (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))).obj
      ((hX.signedMorseCochainComplex 𝔬 hf (ZMod n) hsq).homology i)) :
    hX.signedMorseBockstein 𝔬 hf hsq n i j hij x = 0 ↔
      ∃ y, hX.signedMorseCohomologyCoeffMap 𝔬 hf hsq (Int.castRingHom (ZMod n)) i y = x := by
  have hS := hX.shortExact_signedMorseBocksteinShortComplex hsq n
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₃ i j hij) _
      ((signedMorseBockstein_eq_δ hsq n hij x).symm.trans h)
    refine ⟨y, ?_⟩
    rw [signedMorseCohomologyCoeffMap_apply]
    exact (congrArg _ hy).trans (Iso.inv_hom_id_app_apply _ _ _)
  · rintro ⟨y, rfl⟩
    rw [signedMorseBockstein_eq_δ, signedMorseCohomologyCoeffMap_apply, Iso.hom_inv_id_app_apply,
      ← ModuleCat.comp_apply, hS.comp_δ]
    simp

/-- **Exactness at `H^j_M(f; ℤ)` before multiplication by `n`.** The Bocksteins of classes modulo
`n` are exactly the integral classes killed by `n`. -/
theorem exists_signedMorseBockstein_eq_iff {i j : ℕ} (hij : i + 1 = j)
    (y : (hX.signedMorseCochainComplex 𝔬 hf ℤ hsq).homology j) :
    (∃ x, hX.signedMorseBockstein 𝔬 hf hsq n i j hij x = y) ↔ n • y = 0 := by
  have hS := hX.shortExact_signedMorseBocksteinShortComplex hsq n
  constructor
  · rintro ⟨x, rfl⟩
    rw [signedMorseBockstein_eq_δ, ← homologyMap_signedMorseBocksteinShortComplex_f_apply,
      ← ModuleCat.comp_apply, hS.δ_comp]
    simp
  · intro h
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₁ i j hij) y
      ((homologyMap_signedMorseBocksteinShortComplex_f_apply hsq n y).trans h)
    refine ⟨(Functor.mapHomologicalComplexCompHomologyFunctorIso
      (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))) _ i).hom.app _ x, ?_⟩
    rw [signedMorseBockstein_eq_δ, Iso.hom_inv_id_app_apply]
    exact hx

end Bockstein

end IsAdaptedPseudoGradient

end TauCeti
