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

Let `f` be a Morse function on a compact boundaryless manifold, `X` a Morse–Smale adapted
pseudo-gradient and `𝔬` orientations of its unstable manifolds, with Morse cochain complexes
`C^*_M(f; R) = Hom_ℤ(CM_*(f; ℤ), R)`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex`) for every ring `R`.

**Change of coefficients.** A ring homomorphism `φ : R →+* S` acts on cochains by postcomposition,
`a ↦ φ ∘ a`. This map is `φ`-semilinear, so it is a cochain map from `C^*_M(f; R)` to the
restriction of scalars of `C^*_M(f; S)` along `φ`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexCoeffMap`). Restriction of
scalars is exact, so it commutes with cohomology, and the cochain map induces the **change of
coefficients** `H^n_M(f; R) → H^n_M(f; S)` on Morse cohomology, a `φ`-semilinear map
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap`). For a cocycle `a`,
the cochain `φ ∘ a` is again a cocycle
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_iCycles_eq_toIntLinearMap_comp_iCycles`), and
the change of coefficients sends the class of `a` to the class of `φ ∘ a`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_homologyπ`). The change
of coefficients is functorial: it is the identity along the identity ring homomorphism, and along a
composite `ψ.comp φ` it is the change along `φ` followed by the change along `ψ`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_id` and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_comp`, with the
cochain-level
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexCoeffMap_id_f_apply` and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexCoeffMap_comp_f_apply`).

**The Bockstein map.** For `n ≠ 0`, the coefficient sequence `0 → ℤ --n--> ℤ → ℤ/n → 0` stays
exact after applying `Hom_ℤ(CM_k(f; ℤ), -)`, because the integral Morse chains are free. So

`0 → C^*_M(f; ℤ) --n--> C^*_M(f; ℤ) --ρ--> C^*_M(f; ℤ/n) → 0`

is a short exact sequence of cochain complexes of abelian groups
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.shortExact_signedMorseBocksteinShortComplex`), where
`ρ` is the reduction modulo `n`. Its connecting map is the **Bockstein map**
`β : H^i_M(f; ℤ/n) → H^{i+1}_M(f; ℤ)`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein`). It sends the class of a
cocycle `ā` to the class of `(1/n) δa` for an integral lift `a` of `ā`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein_homologyπ`). The long exact
cohomology sequence of the coefficient sequence reads

`H^i_M(f; ℤ) --n--> H^i_M(f; ℤ) --ρ--> H^i_M(f; ℤ/n) --β--> H^{i+1}_M(f; ℤ) --n--> H^{i+1}_M(f; ℤ)`

(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_eq_zero_iff`,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein_eq_zero_iff` and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_signedMorseBockstein_eq_iff`): the integral
classes which reduce to zero are the multiples of `n`, the classes modulo `n` which are reductions
of integral classes are those with vanishing Bockstein, and the Bocksteins are the integral classes
killed by `n`. So the Bockstein map measures the `n`-torsion of integral Morse cohomology. This is
the Morse counterpart of the Bockstein map of singular cohomology,
`TopCat.singularCohomologyBockstein`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexCoeffMap`: change of
  coefficients on Morse cochains along a ring homomorphism.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap`: change of
  coefficients on Morse cohomology.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBocksteinShortComplex`: the short exact
  sequence of Morse cochain complexes of `0 → ℤ --n--> ℤ → ℤ/n → 0`.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein`: the Bockstein map
  `H^i_M(f; ℤ/n) → H^{i+1}_M(f; ℤ)`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_iCycles_eq_toIntLinearMap_comp_iCycles`:
  change of coefficients on cocycles.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_homologyπ`: change of
  coefficients on classes of cocycles.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_id` and
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_comp`: functoriality
  of the change of coefficients.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein_homologyπ`: the Bockstein map
  on classes of cocycles.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCohomologyCoeffMap_eq_zero_iff`,
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBockstein_eq_zero_iff` and
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_signedMorseBockstein_eq_iff`: the long exact
  cohomology sequence of the coefficient sequence.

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
  {hf : IsMorse 𝓘(ℝ, E) f} (hMS : hX.IsMorseSmale)

namespace IsMorseSmale

/-! ### Change of coefficients -/

section ChangeOfCoefficients

variable {R S : Type v} [Ring R] [Ring S] (φ : R →+* S)

variable (𝔬 hf) in
/-- **Change of coefficients on Morse cochains.** A ring homomorphism `φ : R →+* S` sends a Morse
cochain `a : CM_n(f; ℤ) → R` to `φ ∘ a`. These maps commute with the coboundaries `δa = a ∘ ∂`, so
they form a cochain map from the Morse cochain complex with coefficients in `R` to the restriction
of scalars along `φ` of the Morse cochain complex with coefficients in `S`. -/
noncomputable def signedMorseCochainComplexCoeffMap :
    hMS.signedMorseCochainComplex 𝔬 hf R ⟶
      ((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj
        (hMS.signedMorseCochainComplex 𝔬 hf S) where
  f n := ModuleCat.semilinearMapAddEquiv φ _ _
    ({ toFun a := φ.toAddMonoidHom.toIntLinearMap ∘ₗ a
       map_add' a b := by ext; simp
       map_smul' r a := by ext; simp } :
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) →ₛₗ[φ]
        (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] S))
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [Functor.mapHomologicalComplex_obj_d, IsMorseSmale.signedMorseCochainComplex_d,
      IsMorseSmale.signedMorseCochainComplex_d]
    -- Both sides send a cochain `a` to `φ ∘ a ∘ ∂`, by definition of the composites.
    exact ModuleCat.hom_ext (LinearMap.ext fun a ↦ LinearMap.ext fun c ↦ rfl)

/-- The change of coefficients along `φ` sends a Morse cochain `a` to `φ ∘ a`. -/
-- `simp` writes the terms of the restriction of scalars of a complex as the restrictions of scalars
-- of its terms, so the target of the morphism applied is named in that form.
@[simp]
theorem signedMorseCochainComplexCoeffMap_f_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ConcreteCategory.hom
        (Y := (ModuleCat.restrictScalars φ).obj ((hMS.signedMorseCochainComplex 𝔬 hf S).X n))
        ((hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ).f n) a =
      φ.toAddMonoidHom.toIntLinearMap ∘ₗ a :=
  (rfl)

-- Not `@[simp]`: `signedMorseCochainComplexCoeffMap_f_apply` already rewrites the left-hand side.
/-- The change of coefficients along the identity ring homomorphism fixes every Morse cochain. -/
theorem signedMorseCochainComplexCoeffMap_id_f_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ConcreteCategory.hom
        (Y := (ModuleCat.restrictScalars (RingHom.id R)).obj
          ((hMS.signedMorseCochainComplex 𝔬 hf R).X n))
        ((hMS.signedMorseCochainComplexCoeffMap 𝔬 hf (RingHom.id R)).f n) a = a :=
  (rfl)

-- Not `@[simp]`: `signedMorseCochainComplexCoeffMap_f_apply` already rewrites both sides.
/-- The change of coefficients along a composite `ψ.comp φ` of ring homomorphisms is the change of
coefficients along `φ` followed by the change of coefficients along `ψ`. -/
theorem signedMorseCochainComplexCoeffMap_comp_f_apply {T : Type v} [Ring T] (ψ : S →+* T)
    (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ConcreteCategory.hom
        (Y := (ModuleCat.restrictScalars (ψ.comp φ)).obj
          ((hMS.signedMorseCochainComplex 𝔬 hf T).X n))
        ((hMS.signedMorseCochainComplexCoeffMap 𝔬 hf (ψ.comp φ)).f n) a =
      ConcreteCategory.hom
        (Y := (ModuleCat.restrictScalars ψ).obj ((hMS.signedMorseCochainComplex 𝔬 hf T).X n))
        ((hMS.signedMorseCochainComplexCoeffMap 𝔬 hf ψ).f n)
        (ConcreteCategory.hom
          (Y := (ModuleCat.restrictScalars φ).obj ((hMS.signedMorseCochainComplex 𝔬 hf S).X n))
          ((hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ).f n) a) :=
  (rfl)

variable (𝔬 hf) in
/-- **Change of coefficients on Morse cohomology.** The map `H^n_M(f; R) → H^n_M(f; S)` induced by
a ring homomorphism `φ : R →+* S`, as a morphism of `R`-modules into the restriction of scalars of
`H^n_M(f; S)` along `φ`, that is, as a `φ`-semilinear map. Restriction of scalars is exact, so it
commutes with cohomology. -/
noncomputable def signedMorseCohomologyCoeffMap (n : ℕ) :
    (hMS.signedMorseCochainComplex 𝔬 hf R).homology n ⟶
      (ModuleCat.restrictScalars φ).obj ((hMS.signedMorseCochainComplex 𝔬 hf S).homology n) :=
  HomologicalComplex.homologyMap (hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ) n ≫
    ((ModuleCat.restrictScalars φ).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app _

/-- The change of coefficients is the map induced on cohomology by the cochain map
`signedMorseCochainComplexCoeffMap`, followed by the identification of the cohomology of the
restriction of scalars of `C^*_M(f; S)` with the restriction of scalars of its cohomology. -/
theorem signedMorseCohomologyCoeffMap_apply {n : ℕ}
    (y : (hMS.signedMorseCochainComplex 𝔬 hf R).homology n) :
    hMS.signedMorseCohomologyCoeffMap 𝔬 hf φ n y =
      ((ModuleCat.restrictScalars φ).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app _
        (HomologicalComplex.homologyMap (hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ) n y) :=
  (rfl)

/-- **Change of coefficients on cocycles.** For a cocycle `z` of the Morse cochain complex with
coefficients in `R`, the cochain `φ ∘ z` is a cocycle with coefficients in `S`: its coboundary is
`φ ∘ z ∘ ∂ = φ ∘ δz = 0`. -/
theorem exists_iCycles_eq_toIntLinearMap_comp_iCycles {n : ℕ}
    (z : (hMS.signedMorseCochainComplex 𝔬 hf R).cycles n) :
    ∃ z' : (hMS.signedMorseCochainComplex 𝔬 hf S).cycles n,
      (hMS.signedMorseCochainComplex 𝔬 hf S).iCycles n z' =
        φ.toAddMonoidHom.toIntLinearMap ∘ₗ
          (hMS.signedMorseCochainComplex 𝔬 hf R).iCycles n z := by
  have h0 := (hMS.signedMorseCochainComplex_d_apply n _).symm.trans
    ((hMS.signedMorseCochainComplex 𝔬 hf R).moduleCat_d_iCycles_apply n (n + 1) z)
  exact ⟨_, HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ (n + 1) (by simp)
    ((hMS.signedMorseCochainComplex_d_apply n _).trans
      (LinearMap.ext fun c ↦ (congrArg φ (LinearMap.congr_fun h0 c)).trans (map_zero φ)))⟩

/-- **Change of coefficients on classes.** If the cocycle `z'` with coefficients in `S` is the
cocycle `z` with coefficients in `R` composed with `φ`, the change of coefficients sends the class
of `z` to the class of `z'`. -/
theorem signedMorseCohomologyCoeffMap_homologyπ {n : ℕ}
    (z : (hMS.signedMorseCochainComplex 𝔬 hf R).cycles n)
    (z' : (hMS.signedMorseCochainComplex 𝔬 hf S).cycles n)
    (h : (hMS.signedMorseCochainComplex 𝔬 hf S).iCycles n z' =
      φ.toAddMonoidHom.toIntLinearMap ∘ₗ (hMS.signedMorseCochainComplex 𝔬 hf R).iCycles n z) :
    hMS.signedMorseCohomologyCoeffMap 𝔬 hf φ n
        ((hMS.signedMorseCochainComplex 𝔬 hf R).homologyπ n z) =
      (hMS.signedMorseCochainComplex 𝔬 hf S).homologyπ n z' := by
  -- The change of coefficients of a class is restriction of scalars applied to the class map of
  -- the cochains with coefficients in `S`, at the cocycle `cyclesMap z` transported along the
  -- identification `mapCyclesIso` of the cocycles.
  have key := congrArg (fun g ↦ g z)
    (congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyπ_naturality_assoc
      (hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ) n
      (((ModuleCat.restrictScalars.{max u v} φ).mapHomologicalComplexCompHomologyFunctorIso _
        n).hom.app (hMS.signedMorseCochainComplex 𝔬 hf S))))
  rw [Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app] at key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key
  rw [signedMorseCohomologyCoeffMap, ModuleCat.comp_apply]
  refine key.trans (congrArg _ ?_)
  -- The transported cocycle is `z'`, since both have underlying cochain `φ ∘ z`.
  refine (hMS.signedMorseCochainComplex 𝔬 hf S).moduleCat_iCycles_injective n ?_
  have hi := congrArg (fun g ↦ ModuleCat.Hom.hom g
      (HomologicalComplex.cyclesMap (hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ) n z))
    (Functor.mapCyclesIso_hom_comp_map_iCycles (ModuleCat.restrictScalars.{max u v} φ)
      (ComplexShape.up ℕ) n (hMS.signedMorseCochainComplex 𝔬 hf S))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
  refine hi.trans ?_
  rw [h]
  -- The cochain map sends `iCycles z` to `φ ∘ iCycles z`
  -- (`signedMorseCochainComplexCoeffMap_f_apply`).
  exact congrArg (fun g ↦ ModuleCat.Hom.hom g z)
    (HomologicalComplex.cyclesMap_i (hMS.signedMorseCochainComplexCoeffMap 𝔬 hf φ) n)

/-- **Change of coefficients along the identity.** The change of coefficients along the identity
ring homomorphism is the identity of Morse cohomology. -/
theorem signedMorseCohomologyCoeffMap_id {n : ℕ}
    (y : (hMS.signedMorseCochainComplex 𝔬 hf R).homology n) :
    hMS.signedMorseCohomologyCoeffMap 𝔬 hf (RingHom.id R) n y = y := by
  obtain ⟨z, rfl⟩ := (hMS.signedMorseCochainComplex 𝔬 hf R).moduleCat_homologyπ_surjective n y
  exact hMS.signedMorseCohomologyCoeffMap_homologyπ _ z z rfl

/-- **Change of coefficients along a composite.** The change of coefficients along a composite
`ψ.comp φ` of ring homomorphisms is the change of coefficients along `φ` followed by the change of
coefficients along `ψ`. -/
theorem signedMorseCohomologyCoeffMap_comp {T : Type v} [Ring T] (ψ : S →+* T) {n : ℕ}
    (y : (hMS.signedMorseCochainComplex 𝔬 hf R).homology n) :
    hMS.signedMorseCohomologyCoeffMap 𝔬 hf (ψ.comp φ) n y =
      hMS.signedMorseCohomologyCoeffMap 𝔬 hf ψ n
        (hMS.signedMorseCohomologyCoeffMap 𝔬 hf φ n y) := by
  obtain ⟨z, rfl⟩ := (hMS.signedMorseCochainComplex 𝔬 hf R).moduleCat_homologyπ_surjective n y
  -- The cocycles `φ ∘ z` and `(ψ.comp φ) ∘ z`.
  obtain ⟨z₁, hz₁⟩ := hMS.exists_iCycles_eq_toIntLinearMap_comp_iCycles φ z
  obtain ⟨z₂, hz₂⟩ := hMS.exists_iCycles_eq_toIntLinearMap_comp_iCycles (ψ.comp φ) z
  rw [hMS.signedMorseCohomologyCoeffMap_homologyπ φ z z₁ hz₁,
    hMS.signedMorseCohomologyCoeffMap_homologyπ (ψ.comp φ) z z₂ hz₂]
  -- Both cocycles have underlying cochain `ψ ∘ φ ∘ z`.
  exact (hMS.signedMorseCohomologyCoeffMap_homologyπ ψ z₁ z₂
    (hz₂.trans (congrArg (ψ.toAddMonoidHom.toIntLinearMap ∘ₗ ·) hz₁.symm))).symm

end ChangeOfCoefficients

/-! ### The Bockstein map -/

section Bockstein

variable (n : ℕ)

variable (𝔬 hf) in
/-- The sequence `C^*_M(f; ℤ) --n--> C^*_M(f; ℤ) --ρ--> C^*_M(f; ℤ/n)` of Morse cochain complexes of
abelian groups, where `ρ` is the reduction of the coefficients modulo `n`, induced by the
coefficient sequence `0 → ℤ --n--> ℤ → ℤ/n → 0`. -/
noncomputable abbrev signedMorseBocksteinShortComplex :
    ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk ((n : ℤ) • 𝟙 (hMS.signedMorseCochainComplex 𝔬 hf ℤ))
    (hMS.signedMorseCochainComplexCoeffMap 𝔬 hf (Int.castRingHom (ZMod n))) <| by
      refine HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (LinearMap.ext fun
        (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = k} →₀ ℤ) →ₗ[ℤ] ℤ) ↦
          ?_)
      -- In degree `k` the composite sends a cochain `a` to the reduction `ρ ∘ (n • a)` of `n • a`
      -- by definition of the composite, and this is `n • (ρ ∘ a) = 0`.
      exact (hMS.signedMorseCochainComplexCoeffMap_f_apply _ k ((n : ℤ) • a)).trans
        (LinearMap.ext fun c ↦ by simp :
          (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap ∘ₗ ((n : ℤ) • a) = 0)

/-- The first map of the Bockstein sequence induces multiplication by `n` on cohomology. -/
private theorem homologyMap_signedMorseBocksteinShortComplex_f_apply {i : ℕ}
    (y : (hMS.signedMorseCochainComplex 𝔬 hf ℤ).homology i) :
    HomologicalComplex.homologyMap (hMS.signedMorseBocksteinShortComplex 𝔬 hf n).f i y =
      n • y := by
  rw [HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id, natCast_zsmul]
  simp

variable [NeZero n]

variable (𝔬 hf) in
/-- **The Bockstein sequence is short exact.** Since the integral Morse chains are free abelian
groups, `Hom_ℤ(CM_k(f; ℤ), -)` keeps the coefficient sequence `0 → ℤ --n--> ℤ → ℤ/n → 0` exact, so
`0 → C^*_M(f; ℤ) --n--> C^*_M(f; ℤ) --ρ--> C^*_M(f; ℤ/n) → 0` is a short exact sequence of cochain
complexes. -/
theorem shortExact_signedMorseBocksteinShortComplex :
    (hMS.signedMorseBocksteinShortComplex 𝔬 hf n).ShortExact := by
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

variable (𝔬 hf) in
/-- **The Bockstein map** `H^i_M(f; ℤ/n) → H^j_M(f; ℤ)`, for `i + 1 = j`: the connecting map of the
short exact sequence `0 → C^*_M(f; ℤ) --n--> C^*_M(f; ℤ) → C^*_M(f; ℤ/n) → 0` of Morse cochain
complexes, as a morphism of abelian groups. -/
noncomputable def signedMorseBockstein (i j : ℕ) (hij : i + 1 = j) :
    (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))).obj
        ((hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)).homology i) ⟶
      (hMS.signedMorseCochainComplex 𝔬 hf ℤ).homology j :=
  (Functor.mapHomologicalComplexCompHomologyFunctorIso
      (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))) _ i).inv.app _ ≫
    (hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n).δ i j hij

/-- **The Bockstein map on classes.** Let `z` be a cocycle of degree `i` with coefficients in
`ℤ/n`, `a` an integral cochain lifting it, and `b` an integral cocycle of degree `j` with
`n • b = δa`. Then the Bockstein map sends the class of `z` to the class of `b`. -/
theorem signedMorseBockstein_homologyπ {i j : ℕ} (hij : i + 1 = j)
    (z : (hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)).cycles i)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] ℤ)
    (ha : (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap ∘ₗ a =
      (hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)).iCycles i z)
    (b : (hMS.signedMorseCochainComplex 𝔬 hf ℤ).cycles j)
    (hb : (n : ℤ) • (hMS.signedMorseCochainComplex 𝔬 hf ℤ).iCycles j b =
      (hMS.signedMorseCochainComplex 𝔬 hf ℤ).d i j a) :
    hMS.signedMorseBockstein 𝔬 hf n i j hij
        ((hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)).homologyπ i z) =
      (hMS.signedMorseCochainComplex 𝔬 hf ℤ).homologyπ j b := by
  -- Transported to the restriction of scalars, the class of `z` is the class of the cocycle `z`
  -- seen through the identification `mapCyclesIso` of the cocycles.
  have h₁ := Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_apply
    (ModuleCat.restrictScalars.{u} (Int.castRingHom (ZMod n))) (ComplexShape.up ℕ) i
    (hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)) z
  have h₂ := Functor.mapCyclesIso_inv_comp_iCycles_apply
    (ModuleCat.restrictScalars.{u} (Int.castRingHom (ZMod n))) (ComplexShape.up ℕ) i
    (hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)) z
  -- The Bockstein map is the connecting map after this transport, and `a` lifts the transported
  -- cocycle.
  exact (congrArg (ConcreteCategory.hom
      ((hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n).δ i j hij)) h₁).trans
    ((hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n).moduleCat_δ_homologyπ i j hij _ a
      (ha.trans h₂.symm) b hb)

/-- The Bockstein map is the connecting map of the Bockstein sequence after the identification of
the restriction of scalars of the cohomology of `C^*_M(f; ℤ/n)` with the cohomology of its
restriction of scalars. -/
theorem signedMorseBockstein_eq_δ {i j : ℕ} (hij : i + 1 = j)
    (x : (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))).obj
      ((hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)).homology i)) :
    hMS.signedMorseBockstein 𝔬 hf n i j hij x =
      (hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n).δ i j hij
        ((Functor.mapHomologicalComplexCompHomologyFunctorIso
          (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))) _ i).inv.app _ x) :=
  (rfl)

/-- **Exactness at `H^i_M(f; ℤ)` after multiplication by `n`.** An integral class reduces to zero
modulo `n` exactly when it is divisible by `n`. -/
theorem signedMorseCohomologyCoeffMap_eq_zero_iff {i : ℕ}
    (y : (hMS.signedMorseCochainComplex 𝔬 hf ℤ).homology i) :
    hMS.signedMorseCohomologyCoeffMap 𝔬 hf (Int.castRingHom (ZMod n)) i y = 0 ↔
      ∃ y', n • y' = y := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    ((hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n).homology_exact₂ i)
  rw [signedMorseCohomologyCoeffMap_apply]
  constructor
  · intro h
    obtain ⟨y', hy'⟩ := hex y ((ModuleCat.mono_iff_injective _).1 inferInstance
      (h.trans (map_zero _).symm))
    exact ⟨y', (hMS.homologyMap_signedMorseBocksteinShortComplex_f_apply n y').symm.trans hy'⟩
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
      ((hMS.signedMorseCochainComplex 𝔬 hf (ZMod n)).homology i)) :
    hMS.signedMorseBockstein 𝔬 hf n i j hij x = 0 ↔
      ∃ y, hMS.signedMorseCohomologyCoeffMap 𝔬 hf (Int.castRingHom (ZMod n)) i y = x := by
  have hS := hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₃ i j hij) _
      ((hMS.signedMorseBockstein_eq_δ n hij x).symm.trans h)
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
    (y : (hMS.signedMorseCochainComplex 𝔬 hf ℤ).homology j) :
    (∃ x, hMS.signedMorseBockstein 𝔬 hf n i j hij x = y) ↔ n • y = 0 := by
  have hS := hMS.shortExact_signedMorseBocksteinShortComplex 𝔬 hf n
  constructor
  · rintro ⟨x, rfl⟩
    rw [signedMorseBockstein_eq_δ, ← homologyMap_signedMorseBocksteinShortComplex_f_apply,
      ← ModuleCat.comp_apply, hS.δ_comp]
    simp
  · intro h
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₁ i j hij) y
      ((hMS.homologyMap_signedMorseBocksteinShortComplex_f_apply n y).trans h)
    refine ⟨(Functor.mapHomologicalComplexCompHomologyFunctorIso
      (ModuleCat.restrictScalars (Int.castRingHom (ZMod n))) _ i).hom.app _ x, ?_⟩
    rw [signedMorseBockstein_eq_δ, Iso.hom_inv_id_app_apply]
    exact hx

end Bockstein

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
