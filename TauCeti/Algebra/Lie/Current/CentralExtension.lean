/-
Copyright (c) 2026 The Tau Ceti contributors and Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.ResidueCocycle
public import TauCeti.Algebra.Lie.Extension.Basic

/-!
# Maps between residue central extensions

For an invariant symmetric bilinear form `Φ` on a Lie algebra `L` over a commutative ring `R`, the
residue central extension of the formal current algebra `L((t)) = R⸨X⸩ ⊗[R] L` is Mathlib's
`LieAlgebra.ofTwoCocycle` of the residue cocycle `TauCeti.CurrentAlgebra.twoCocycleOfBilinear`. As
an `R`-module it is `L((t)) × R`; write `K` for the central element `(0, 1)`
(`LieAlgebra.ofTwoCocycle.centralElement`, defined for the extension of any Lie algebra by a
2-cocycle with trivial coefficients in `R`), which is central and nonzero over a nontrivial ring,
and every element is a current plus a multiple of `K`
(`LieAlgebra.ofTwoCocycle.ofProd_eq_add_smul_centralElement`). This file constructs the two
basic maps between such extensions, both instances of the morphisms of central extensions
`LieAlgebra.ofTwoCocycle.map`.

* **Level rescaling.** If `Ψ = r • Φ`, then the map which is the identity on currents and sends
  `K` to `r • K` is a Lie algebra morphism from the extension of `Φ` to that of `Ψ`
  (`TauCeti.CurrentAlgebra.levelHom`). When `r` is a unit it is an isomorphism
  (`TauCeti.CurrentAlgebra.levelEquiv`). At `r = 0` it is a morphism to the split extension of
  the zero form which kills `K`, so it is not injective unless `R` is trivial.
* **Polynomial currents.** The extension of the polynomial loop algebra by Mathlib's residue
  cocycle `LieAlgebra.LoopAlgebra.twoCocycleOfBilinear` embeds in the extension of formal currents
  by the inclusion `TauCeti.CurrentAlgebra.ofLoop` on currents and the identity on the centre
  (`TauCeti.CurrentAlgebra.ofLoopExtension`), which sends the central element of the polynomial
  extension to `K` (`TauCeti.CurrentAlgebra.ofLoopExtension_centralElement`).

It also identifies the negative currents `t⁻¹ L[t⁻¹]`, the elements `(u, 0)` with `u` a
polynomial current of negative order, as a Lie subalgebra of the extension
(`TauCeti.CurrentAlgebra.negativeLieSubalgebra`), together with the negative mode embeddings
`x ↦ (tᵐ ⊗ x, 0)` (`TauCeti.CurrentAlgebra.negativeSingle`): the residue cocycle vanishes on them.
Over every commutative ring, `TauCeti.CurrentAlgebra.negativeModeEquiv` identifies these currents
with `⨁ n : ℕ, L` through `TauCeti.CurrentAlgebra.negativeMode n` at signed mode `-n-1`;
`TauCeti.CurrentAlgebra.negativeModeCoeff` gives their coordinates.
For a coefficient basis `b`, the modes `t^m ⊗ b i` with `m < n` are a basis of the polynomial
currents of order below `n`, embedded in the extension
(`TauCeti.CurrentAlgebra.truncModeBasis`). For `n = 0` it gives a basis of the negative currents
indexed by label and mode (`TauCeti.CurrentAlgebra.negativeModeBasis`), with vector `(i,n)` the mode
`t^(-n-1) b i`, providing creation-operator labels for ordered PBW bases.
Over a field the vacuum module is free of rank one over its enveloping algebra
(`TauCeti.CurrentAlgebra.vacuumPBWEquiv`).

The isomorphism `levelEquiv` for a unit `u` does not identify the representations on which the
central elements act by `1`: pulling back along it a module on which `K` acts by `1` gives one on
which `K` acts by `u`.

The forms use Mathlib's residue convention `Res(f dg) Φ(x, y)`; the affine convention with level
form `κ` is the case `Φ = -κ`, and `-(r • κ) = r • (-κ)`, so rescaling the level form is rescaling
`Φ`. No degree derivation is adjoined.

## References

* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Chapter 7, for the affine central
  extension of a loop algebra and its normalisation by the level.
* F. K. Popov, [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA),
  `VOA/Foundations/PBWTheorem/VacuumBasis.lean`, `yMode_linearIndependent` and `negBasis`,
  revision faedf8eb9e3fe275d3ac09e645aac694e496e965; L. Rastelli for informal VOA background.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct DirectSum
open LieAlgebra LieModule.Cohomology
open LieAlgebra.ofTwoCocycle (centralElement)

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

local notation "C" => currentAlgebra R L
local notation "Z" => TrivialLieModule R C R

section Level

variable {Φ Ψ : LinearMap.BilinForm R L} (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)
  (hΨ : Ψ.lieInvariant L) (hΨs : Ψ.IsSymm)

local notation "cΦ" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "cΨ" => twoCocycleOfBilinear R L Ψ hΨ hΨs

/-- Rescaling the level of a residue central extension: if `Ψ = r • Φ`, the Lie algebra morphism
from the extension of `Φ` to that of `Ψ` which is the identity on currents and multiplies the
central coordinate by `r`, so that `K ↦ r • K`. -/
def levelHom {r : R} (h : Ψ = r • Φ) : ofTwoCocycle cΦ →ₗ⁅R⁆ ofTwoCocycle cΨ :=
  ofTwoCocycle.map cΦ LieHom.id (r • LinearMap.id) cΨ fun u v ↦ by
    subst h
    simp [twoCocycleOfBilinear_smul R L r Φ hΦ hΦs, smul_apply_apply]

/-- Level rescaling fixes the current coordinate and multiplies the central coordinate by `r`. -/
@[simp]
theorem levelHom_ofProd {r : R} (h : Ψ = r • Φ) (u : C) (z : Z) :
    levelHom hΦ hΦs hΨ hΨs h (ofProd cΦ (u, z)) = ofProd cΨ (u, r • z) := by
  simp [levelHom]

/-- The coordinates of the image under level rescaling. -/
@[simp]
theorem ofProd_symm_levelHom {r : R} (h : Ψ = r • Φ) (v : ofTwoCocycle cΦ) :
    (ofProd cΨ).symm (levelHom hΦ hΦs hΨ hΨs h v) =
      (((ofProd cΦ).symm v).1, r • ((ofProd cΦ).symm v).2) := by
  simp [levelHom]

/-- Level rescaling is the identity on the current coordinate. -/
theorem proj_levelHom {r : R} (h : Ψ = r • Φ) (v : ofTwoCocycle cΦ) :
    ofTwoCocycle.proj cΨ (levelHom hΦ hΦs hΨ hΨs h v) = ofTwoCocycle.proj cΦ v := by
  simp [levelHom]

/-- If `Ψ = u • Φ` for a unit `u`, the residue central extensions of `Φ` and `Ψ` are isomorphic
by the identity on currents and `K ↦ u • K`. -/
def levelEquiv {u : Rˣ} (h : Ψ = (u : R) • Φ) : ofTwoCocycle cΦ ≃ₗ⁅R⁆ ofTwoCocycle cΨ :=
  ofTwoCocycle.mapEquiv cΦ (LieEquiv.refl : C ≃ₗ⁅R⁆ C) (LinearEquiv.smulOfUnit u) cΨ fun v w ↦ by
    subst h
    simp [twoCocycleOfBilinear_smul R L (u : R) Φ hΦ hΦs, smul_apply_apply,
      LinearEquiv.smulOfUnit, Units.smul_def]

/-- The level isomorphism fixes the current coordinate and multiplies the central coordinate by
`u`. -/
@[simp]
theorem levelEquiv_ofProd {u : Rˣ} (h : Ψ = (u : R) • Φ) (v : C) (z : Z) :
    levelEquiv hΦ hΦs hΨ hΨs h (ofProd cΦ (v, z)) = ofProd cΨ (v, u • z) := by
  simp [levelEquiv, LinearEquiv.smulOfUnit]

/-- The coordinates of the image under the level isomorphism. -/
@[simp]
theorem ofProd_symm_levelEquiv {u : Rˣ} (h : Ψ = (u : R) • Φ) (v : ofTwoCocycle cΦ) :
    (ofProd cΨ).symm (levelEquiv hΦ hΦs hΨ hΨs h v) =
      (((ofProd cΦ).symm v).1, u • ((ofProd cΦ).symm v).2) := by
  simp [levelEquiv, LinearEquiv.smulOfUnit]

/-- The inverse level isomorphism multiplies the central coordinate by `u⁻¹`. -/
@[simp]
theorem levelEquiv_symm_ofProd {u : Rˣ} (h : Ψ = (u : R) • Φ) (v : C) (z : Z) :
    (levelEquiv hΦ hΦs hΨ hΨs h).symm (ofProd cΨ (v, z)) = ofProd cΦ (v, u⁻¹ • z) := by
  simp [levelEquiv, LinearEquiv.smulOfUnit]

/-- The level isomorphism is the level rescaling morphism of the unit. -/
@[simp]
theorem toLieHom_levelEquiv {u : Rˣ} (h : Ψ = (u : R) • Φ) :
    (levelEquiv hΦ hΦs hΨ hΨs h).toLieHom = levelHom hΦ hΦs hΨ hΨs h :=
  LieHom.ext fun v ↦ by
    obtain ⟨⟨w, z⟩, rfl⟩ := (ofProd cΦ).surjective v
    simp [Units.smul_def]

end Level

section Loop

variable [HasUniqueDiv R] (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L)
  (hΦs : Φ.IsSymm)

local notation "P" => LieAlgebra.loopAlgebra R ℤ L
local notation "cP" => LieAlgebra.LoopAlgebra.twoCocycleOfBilinear R ℤ L Φ hΦ hΦs
local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs

/-- The embedding of the residue central extension of the polynomial loop algebra, built from
Mathlib's residue cocycle, into that of formal currents: `ofLoop` on currents and the identity on
the centre `R`. -/
def ofLoopExtension : ofTwoCocycle cP →ₗ⁅R⁆ ofTwoCocycle c :=
  ofTwoCocycle.map cP (ofLoop R L)
    ((TrivialLieModule.equiv R C R).symm.toLinearMap ∘ₗ
      (TrivialLieModule.equiv R P R).toLinearMap) c fun u v ↦ by
    simp

/-- The polynomial embedding is `ofLoop` on currents and the identity on the centre. -/
@[simp]
theorem ofLoopExtension_ofProd (u : P) (z : TrivialLieModule R P R) :
    ofLoopExtension Φ hΦ hΦs (ofProd cP (u, z)) =
      ofProd c (ofLoop R L u,
        (TrivialLieModule.equiv R C R).symm (TrivialLieModule.equiv R P R z)) := by
  simp [ofLoopExtension]

/-- The coordinates of the image under the polynomial embedding. -/
@[simp]
theorem ofProd_symm_ofLoopExtension (v : ofTwoCocycle cP) :
    (ofProd c).symm (ofLoopExtension Φ hΦ hΦs v) =
      (ofLoop R L ((ofProd cP).symm v).1, (TrivialLieModule.equiv R C R).symm
        (TrivialLieModule.equiv R P R ((ofProd cP).symm v).2)) := by
  simp [ofLoopExtension]

/-- The polynomial embedding lies over `ofLoop`. -/
theorem proj_ofLoopExtension (v : ofTwoCocycle cP) :
    ofTwoCocycle.proj c (ofLoopExtension Φ hΦ hΦs v) = ofLoop R L (ofTwoCocycle.proj cP v) := by
  simp [ofLoopExtension]

/-- The polynomial embedding sends the central element `K` of the polynomial extension to the
central element `K` of the formal one. -/
@[simp]
theorem ofLoopExtension_centralElement :
    ofLoopExtension Φ hΦ hΦs (centralElement cP) = centralElement c := by
  apply (ofProd c).symm.injective
  simp

/-- The residue central extension of polynomial currents embeds in that of formal currents. -/
theorem ofLoopExtension_injective : Function.Injective (ofLoopExtension Φ hΦ hΦs) :=
  ofTwoCocycle.map_injective _ _ _ _ _ (ofLoop_injective R L)
    ((TrivialLieModule.equiv R C R).symm.injective.comp (TrivialLieModule.equiv R P R).injective)

end Loop

section Negative

variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs

/-- **The negative currents** `t⁻¹ L[t⁻¹]` as a Lie subalgebra of the residue central extension:
the elements `(u, 0)` with `u` a polynomial current of negative order. They form a Lie subalgebra
since the bracket of negative currents is negative and the residue cocycle vanishes on them. -/
def negativeLieSubalgebra : LieSubalgebra R (ofTwoCocycle c) where
  toSubmodule :=
    (truncSubmodule R L 0).map ((ofProdLinearEquiv c).toLinearMap ∘ₗ LinearMap.inl R C Z)
  lie_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨⁅u, v⁆, truncSubmodule_mono R L (by omega) (lie_mem_truncSubmodule R L hu hv), ?_⟩
    simp [bracket_ofTwoCocycle, coe_ofProdLinearEquiv, twoCochainOfBilinear_apply_apply,
      residuePairing_eq_zero_of_mem_truncSubmodule R L Φ hu hv (by omega)]

variable {Φ hΦ hΦs}

/-- The negative currents are the polynomial currents of order below `0`, embedded with central
coordinate zero. -/
theorem negativeLieSubalgebra_toSubmodule :
    (negativeLieSubalgebra Φ hΦ hΦs).toSubmodule =
      (truncSubmodule R L 0).map ((ofProdLinearEquiv c).toLinearMap ∘ₗ LinearMap.inl R C Z) :=
  (rfl)

/-- An element of the residue extension is a negative current exactly when its current
coordinate is a polynomial current of negative order and its central coordinate vanishes. -/
theorem mem_negativeLieSubalgebra {x : ofTwoCocycle c} :
    x ∈ negativeLieSubalgebra Φ hΦ hΦs ↔
      ((ofProd c).symm x).1 ∈ truncSubmodule R L 0 ∧ ((ofProd c).symm x).2 = 0 := by
  rw [← LieSubalgebra.mem_toSubmodule]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [coe_ofProdLinearEquiv] using hu
  · rintro ⟨hu, hz⟩
    refine ⟨_, hu, ?_⟩
    rw [← (ofProd c).apply_symm_apply x]
    simp [coe_ofProdLinearEquiv, ← hz]

/-- The element `(u, z)` is a negative current exactly when `u` is a polynomial current of
negative order and `z = 0`. -/
@[simp]
theorem ofProd_mem_negativeLieSubalgebra {u : C} {z : Z} :
    ofProd c (u, z) ∈ negativeLieSubalgebra Φ hΦ hΦs ↔ u ∈ truncSubmodule R L 0 ∧ z = 0 := by
  rw [mem_negativeLieSubalgebra, Equiv.symm_apply_apply]

variable (Φ hΦ hΦs) in
/-- **The `m`-th negative mode embedding** `x ↦ (tᵐ ⊗ x, 0)` into the Lie subalgebra of negative
currents `t⁻¹ L[t⁻¹]`, for `m < 0`. -/
def negativeSingle {m : ℤ} (hm : m < 0) : L →ₗ[R] negativeLieSubalgebra Φ hΦ hΦs :=
  ((ofProdLinearEquiv c).toLinearMap ∘ₗ LinearMap.inl R C Z ∘ₗ
      TensorProduct.mk R R⸨X⸩ L (HahnSeries.single m (1 : R))).codRestrict
    (negativeLieSubalgebra Φ hΦ hΦs).toSubmodule fun x ↦
      (LieSubalgebra.mem_toSubmodule (negativeLieSubalgebra Φ hΦ hΦs)).2
        ⟨HahnSeries.single m (1 : R) ⊗ₜ[R] x, single_tmul_mem_truncSubmodule R L hm 1 x, rfl⟩

/-- Coercion of `negativeSingle Φ hΦ hΦs hm x` to the residue central extension. -/
@[simp]
theorem coe_negativeSingle_apply {m : ℤ} (hm : m < 0) (x : L) :
    (negativeSingle Φ hΦ hΦs hm x : ofTwoCocycle c) =
      ofProd c (HahnSeries.single m (1 : R) ⊗ₜ[R] x, 0) := by
  rw [negativeSingle, LinearMap.codRestrict_apply]
  simp [coe_ofProdLinearEquiv]

/-- The `m`-th negative mode embedding is injective over every commutative ring. -/
theorem negativeSingle_injective {m : ℤ} (hm : m < 0) :
    Function.Injective (negativeSingle Φ hΦ hΦs hm) := fun x y h ↦ by
  have hc := congrArg (fun z : negativeLieSubalgebra Φ hΦ hΦs ↦
    coeff R L m (ofTwoCocycle.proj c (z : ofTwoCocycle c))) h
  simpa only [coe_negativeSingle_apply, ofTwoCocycle.proj_apply, Equiv.symm_apply_apply,
    coeff_tmul, HahnSeries.coeff_single_same, one_smul] using hc

variable (Φ hΦ hΦs) in
/-- The negative-mode embeddings span the whole negative-current Lie algebra, without a
coefficient basis or freeness hypothesis. -/
theorem span_negativeSingle_eq_top :
    Submodule.span R {z : negativeLieSubalgebra Φ hΦ hΦs |
      ∃ (m : ℤ) (hm : m < 0) (x : L), z = negativeSingle Φ hΦ hΦs hm x} = ⊤ := by
  let S := Submodule.span R {z : negativeLieSubalgebra Φ hΦ hΦs |
    ∃ (m : ℤ) (hm : m < 0) (x : L), z = negativeSingle Φ hΦ hΦs hm x}
  let f : C →ₗ[R] ofTwoCocycle c :=
    (ofProdLinearEquiv c).toLinearMap ∘ₗ LinearMap.inl R C Z
  let q := (negativeLieSubalgebra Φ hΦ hΦs).incl.toLinearMap
  have hle : truncSubmodule R L 0 ≤ (S.map q).comap f := by
    rw [truncSubmodule_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, x, rfl⟩
    refine ⟨negativeSingle Φ hΦ hΦs hm x,
      Submodule.subset_span ⟨m, hm, x, rfl⟩, ?_⟩
    simp only [q, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl]
    rw [coe_negativeSingle_apply]
    simp only [f, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearEquiv.coe_toLinearMap, coe_ofProdLinearEquiv]
  apply eq_top_iff.mpr
  intro z _
  obtain ⟨u, hu, hfu⟩ := (LieSubalgebra.mem_toSubmodule _).2 z.property
  obtain ⟨v, hv, hvu⟩ := hle hu
  exact (Subtype.ext (hvu.trans hfu) : v = z) ▸ hv

variable (Φ hΦ hΦs)

local notation "N" => negativeLieSubalgebra Φ hΦ hΦs

/-- The creation-mode embedding with natural index `n` and degree `n+1`. -/
def negativeMode (n : ℕ) : L →ₗ[R] N :=
  negativeSingle Φ hΦ hΦs (m := -(n : ℤ) - 1) (by omega)

/-- The natural-indexed embedding is the corresponding signed negative single. -/
theorem negativeMode_apply (n : ℕ) (x : L) :
    negativeMode Φ hΦ hΦs n x =
      negativeSingle Φ hΦ hΦs (m := -(n : ℤ) - 1) (by omega) x := (rfl)

/-- The coefficient at the negative index corresponding to a natural creation mode. -/
def negativeModeCoeff (n : ℕ) : N →ₗ[R] L :=
  coeff R L (-(n : ℤ) - 1) ∘ₗ
    (ofTwoCocycle.proj c).toLinearMap ∘ₗ (negativeLieSubalgebra Φ hΦ hΦs).incl.toLinearMap

/-- Extract a negative mode from the polynomial-current projection. -/
theorem negativeModeCoeff_apply (n : ℕ) (z : N) :
    negativeModeCoeff Φ hΦ hΦs n z =
      coeff R L (-(n : ℤ) - 1) ((ofTwoCocycle.proj c) (z : ofTwoCocycle c)) := (rfl)

/-- Coefficients distinguish different negative modes without freeness assumptions. -/
@[simp]
theorem negativeModeCoeff_negativeMode (i j : ℕ) (x : L) :
    negativeModeCoeff Φ hΦ hΦs i (negativeMode Φ hΦ hΦs j x) = if j = i then x else 0 := by
  simp only [negativeModeCoeff, negativeMode, LinearMap.comp_apply]
  by_cases h : j = i
  · subst j
    simp
  · simp [h, Ne.symm h]

private def negativeRecomposition : (⨁ _ : ℕ, L) →ₗ[R] N :=
  DirectSum.toModule R ℕ N (negativeMode Φ hΦ hΦs)

private theorem negativeModeCoeff_negativeRecomposition (x : ⨁ _ : ℕ, L) (i : ℕ) :
    negativeModeCoeff Φ hΦ hΦs i (negativeRecomposition Φ hΦ hΦs x) = x i := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j x =>
    rw [negativeRecomposition, ← DirectSum.lof_eq_of R ℕ (fun _ ↦ L), DirectSum.toModule_lof]
    rw [negativeModeCoeff_negativeMode]
    by_cases h : j = i
    · subst j
      simp only [ite_true, DirectSum.lof_apply]
    · simp [h, DirectSum.lof_eq_of, DirectSum.of_apply]
  | add x y hx hy => simp only [map_add, hx, hy, DirectSum.add_apply]

private theorem negativeRecomposition_injective :
    Function.Injective (negativeRecomposition Φ hΦ hΦs) := by
  intro x y h
  apply DirectSum.ext
  intro i
  simpa only [negativeModeCoeff_negativeRecomposition] using
    congrArg (negativeModeCoeff Φ hΦ hΦs i) h

private theorem negativeRecomposition_surjective :
    Function.Surjective (negativeRecomposition Φ hΦ hΦs) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_negativeSingle_eq_top Φ hΦ hΦs,
    Submodule.span_le]
  rintro z ⟨m, hm, x, rfl⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
  exact ⟨DirectSum.lof R ℕ (fun _ ↦ L) n x, by simp [negativeRecomposition, negativeMode]⟩

/-- The coefficient decomposition of negative polynomial currents. -/
def negativeModeEquiv : (⨁ _ : ℕ, L) ≃ₗ[R] N :=
  LinearEquiv.ofBijective (negativeRecomposition Φ hΦ hΦs)
    ⟨negativeRecomposition_injective Φ hΦ hΦs, negativeRecomposition_surjective Φ hΦ hΦs⟩

/-- The coefficient equivalence applies by finite recomposition. -/
theorem negativeModeEquiv_apply (x : ⨁ _ : ℕ, L) :
    negativeModeEquiv Φ hΦ hΦs x =
      DirectSum.toModule R ℕ N (negativeMode Φ hΦ hΦs) x := (rfl)

/-- The coefficient equivalence sends a summand to its negative mode. -/
@[simp]
theorem negativeModeEquiv_lof (n : ℕ) (x : L) :
    negativeModeEquiv Φ hΦ hΦs (DirectSum.lof R ℕ (fun _ ↦ L) n x) =
      negativeMode Φ hΦ hΦs n x := by
  simp only [negativeModeEquiv_apply, DirectSum.toModule_lof]

/-- Inverse coefficient decomposition recovers the corresponding current coefficient. -/
@[simp]
theorem negativeModeEquiv_symm_apply (z : N) (n : ℕ) :
    (negativeModeEquiv Φ hΦ hΦs).symm z n = negativeModeCoeff Φ hΦ hΦs n z := by
  have h := negativeModeCoeff_negativeRecomposition Φ hΦ hΦs
    ((negativeModeEquiv Φ hΦ hΦs).symm z) n
  simpa only [negativeRecomposition, ← negativeModeEquiv_apply,
    LinearEquiv.apply_symm_apply] using h.symm

end Negative

section ModeBasis

variable {ι : Type*} (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)
  (b : Module.Basis ι R L)

/-- **The mode basis of the polynomial currents of order below `n` in the residue extension**: the
modes `tᵐ ⊗ bᵢ` with `m < n`, embedded with central coordinate zero, for a basis `b` of the
coefficient module. -/
def truncModeBasis (n : ℤ) : Module.Basis {x : ℤ × ι // x.1 < n} R
    ((truncSubmodule R L n).map ((ofProdLinearEquiv (twoCocycleOfBilinear R L Φ hΦ hΦs)).toLinearMap
      ∘ₗ LinearMap.inl R C Z)) :=
  (truncBasis b n).map (Submodule.equivMapOfInjective
    ((ofProdLinearEquiv _).toLinearMap ∘ₗ LinearMap.inl R C Z)
    ((ofProdLinearEquiv _).injective.comp LinearMap.inl_injective) _)

/-- The member of index `(m, i)` of the mode basis is `tᵐ ⊗ bᵢ` with central coordinate zero. -/
@[simp]
theorem coe_truncModeBasis (n : ℤ) (x : {x : ℤ × ι // x.1 < n}) :
    (truncModeBasis Φ hΦ hΦs b n x : ofTwoCocycle (twoCocycleOfBilinear R L Φ hΦ hΦs)) =
      ofProd _ (HahnSeries.single x.val.1 (1 : R) ⊗ₜ[R] b x.val.2, 0) := by
  simp [truncModeBasis, coe_ofProdLinearEquiv]

end ModeBasis

section NegativeBasis

/-!
## A basis of negative currents indexed by label and mode

The mode basis `truncModeBasis` of the polynomial currents of order below `0` is reindexed.
Its label-first indexing adapts Popov’s negative complement basis at
faedf8eb9e3fe275d3ac09e645aac694e496e965,
`VOA/Foundations/PBWTheorem/VacuumBasis.lean`. Fedor K. Popov is the formal source;
Leonardo Rastelli is acknowledged for informal VOA background.
-/

variable {ι : Type*}
variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)
variable (b : Module.Basis ι R L)

/-- The index `(m, i)` of a mode of order `m < 0` corresponds to the label-first index `(i, n)`,
where `m = -(n+1)`. -/
private def negativeModeIndexEquiv : {x : ℤ × ι // x.1 < 0} ≃ ι ×ₗ ℕ where
  toFun x := toLex (x.val.2, (-x.val.1 - 1).toNat)
  invFun p := ⟨(-((ofLex p).2 : ℤ) - 1, (ofLex p).1), by dsimp only; omega⟩
  left_inv := by
    rintro ⟨⟨m, i⟩, hm⟩
    simp only [ofLex_toLex, Subtype.mk.injEq, Prod.mk.injEq, and_true]
    dsimp only at hm
    omega
  right_inv p := ofLex.injective (Prod.ext (by simp) (by simp))

/-- The negative-current basis with vector `(i, n)` equal to `negativeSingle` at mode
`-(n+1)` applied to `b i`. The lexicographic index orders the coefficient label first,
then the natural mode number, for ordered PBW monomials. -/
def negativeModeBasis :
    Module.Basis (ι ×ₗ ℕ) R (negativeLieSubalgebra Φ hΦ hΦs) :=
  ((truncModeBasis Φ hΦ hΦs b 0).reindex negativeModeIndexEquiv).map
    (LinearEquiv.ofEq _ _ negativeLieSubalgebra_toSubmodule.symm)

/-- The basis vector at label `i` and mode number `n` is the negative mode `-(n+1)` of `b i`. -/
@[simp]
theorem negativeModeBasis_apply (p : ι ×ₗ ℕ) :
    negativeModeBasis Φ hΦ hΦs b p =
      negativeSingle Φ hΦ hΦs (m := -((ofLex p).2 : ℤ) - 1) (by omega) (b (ofLex p).1) := by
  refine Subtype.ext ?_
  rw [negativeModeBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  simp [negativeModeIndexEquiv]

end NegativeBasis

end TauCeti.CurrentAlgebra
