/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.ResidueCocycle
public import TauCeti.Algebra.Lie.Extension.Basic

import Mathlib.LinearAlgebra.Finsupp.VectorSpace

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
A coefficient basis gives a basis indexed by label and natural mode number
(`TauCeti.CurrentAlgebra.negativeModeBasis`), with vector `(i,n)` the mode
`t^(-n-1) b i`; its ordered PBW monomials provide explicit vacuum words.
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
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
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

end Negative

section NegativeBasis

/-!
## A basis of negative currents indexed by label and mode

The coefficient-extraction proof adapts Popov’s `yMode_linearIndependent` and negative
complement basis at faedf8eb9e3fe275d3ac09e645aac694e496e965,
`VOA/Foundations/PBWTheorem/VacuumBasis.lean`. Fedor K. Popov is the formal source;
Leonardo Rastelli is acknowledged for informal VOA background. The destination retains its
canonical residue extension and `negativeSingle`; no new affine carrier is introduced.
-/

variable {ι : Type*}
variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)
variable (b : Module.Basis ι R L)

/-- The basis vector `b i` in the negative current mode `-(n+1)`. -/
private def negativeMode (p : ι ×ₗ ℕ) : negativeLieSubalgebra Φ hΦ hΦs :=
  negativeSingle Φ hΦ hΦs (m := -((ofLex p).2 : ℤ) - 1) (by omega) (b (ofLex p).1)

private def negativeCoefficients : negativeLieSubalgebra Φ hΦ hΦs →ₗ[R] (ℤ →₀ L) :=
  (TensorProduct.equivFinsuppOfBasisLeft (AddMonoidAlgebra.basis ℤ R)).toLinearMap ∘ₗ
    trunc R L 0 ∘ₗ (LieAlgebra.ofTwoCocycle.proj (twoCocycleOfBilinear R L Φ hΦ hΦs)).toLinearMap ∘ₗ
      (negativeLieSubalgebra Φ hΦ hΦs).incl.toLinearMap

private theorem negativeCoefficients_negativeMode (p : ι ×ₗ ℕ) :
    negativeCoefficients Φ hΦ hΦs (negativeMode Φ hΦ hΦs b p) =
      Finsupp.single (-((ofLex p).2 : ℤ) - 1) (b (ofLex p).1) := by
  ext m
  change TensorProduct.equivFinsuppOfBasisLeft (AddMonoidAlgebra.basis ℤ R)
    (trunc R L 0 (LieAlgebra.ofTwoCocycle.proj (twoCocycleOfBilinear R L Φ hΦ hΦs)
      (negativeMode Φ hΦ hΦs b p))) m = _
  rw [equivFinsuppOfBasisLeft_trunc, negativeMode, coe_negativeSingle_apply,
    LieAlgebra.ofTwoCocycle.proj_apply, Equiv.symm_apply_apply, coeff_tmul]
  by_cases hm : m = -((ofLex p).2 : ℤ) - 1
  · subst m
    have hn : -((ofLex p).2 : ℤ) - 1 < 0 := by omega
    simp [hn]
  · simp [hm]

/-- The negative modes of a coefficient basis are linearly independent. -/
private theorem linearIndependent_negativeMode : LinearIndependent R (negativeMode Φ hΦ hΦs b) := by
  have h := Finsupp.linearIndependent_single (R := R) (φ := fun _ : ℤ => ι)
    (fun _ i => b i) (fun _ => b.linearIndependent)
  have hinj : Function.Injective
      (fun p : ι ×ₗ ℕ => (⟨-((ofLex p).2 : ℤ) - 1, (ofLex p).1⟩ : Σ _ : ℤ, ι)) := by
    intro p q hpq
    simp only [Sigma.mk.injEq] at hpq
    obtain ⟨hn, hi⟩ := hpq
    have hi' := eq_of_heq hi
    apply ofLex.injective
    apply Prod.ext hi'
    exact_mod_cast (show ((ofLex p).2 : ℤ) = (ofLex q).2 by omega)
  apply LinearIndependent.of_comp (negativeCoefficients Φ hΦ hΦs)
  simpa only [Function.comp_def, negativeCoefficients_negativeMode] using h.comp _ hinj

private theorem negativeSingle_mem_span_negativeMode {m : ℤ} (hm : m < 0) (x : L) :
    negativeSingle Φ hΦ hΦs hm x ∈
      Submodule.span R (Set.range (negativeMode Φ hΦ hΦs b)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
  have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨toLex (i, n), rfl⟩
  | zero => simpa only [map_zero] using Submodule.zero_mem _
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul r x _ hx => simpa only [map_smul] using Submodule.smul_mem _ r hx

/-- All negative polynomial currents are spanned by the negative modes of a coefficient basis. -/
private theorem span_negativeMode_eq_top :
    Submodule.span R (Set.range (negativeMode Φ hΦ hΦs b)) = ⊤ := by
  let S := Submodule.span R (Set.range (negativeMode Φ hΦ hΦs b))
  let c := twoCocycleOfBilinear R L Φ hΦ hΦs
  let f : currentAlgebra R L →ₗ[R] LieAlgebra.ofTwoCocycle c :=
    (LieAlgebra.ofProdLinearEquiv c).toLinearMap ∘ₗ
      LinearMap.inl R (currentAlgebra R L) (TrivialLieModule R (currentAlgebra R L) R)
  let q := (negativeLieSubalgebra Φ hΦ hΦs).incl.toLinearMap
  have hle : truncSubmodule R L 0 ≤ (S.map q).comap f := by
    rw [truncSubmodule_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, x, rfl⟩
    refine ⟨negativeSingle Φ hΦ hΦs hm x,
      negativeSingle_mem_span_negativeMode Φ hΦ hΦs b hm x, ?_⟩
    change (negativeSingle Φ hΦ hΦs hm x : LieAlgebra.ofTwoCocycle c) = _
    rw [coe_negativeSingle_apply]
    simp only [f, c, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearEquiv.coe_toLinearMap, coe_ofProdLinearEquiv]
  apply eq_top_iff.mpr
  intro z _
  have hz := (mem_negativeLieSubalgebra (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)).mp z.property
  let u := ((LieAlgebra.ofProd c).symm (z : LieAlgebra.ofTwoCocycle c)).1
  have hfu : f u = (z : LieAlgebra.ofTwoCocycle c) := by
    simp only [f, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearEquiv.coe_toLinearMap, coe_ofProdLinearEquiv]
    calc
      LieAlgebra.ofProd c (u, 0) =
          LieAlgebra.ofProd c ((LieAlgebra.ofProd c).symm (z : LieAlgebra.ofTwoCocycle c)) :=
        congrArg (LieAlgebra.ofProd c) (Prod.ext rfl hz.2.symm)
      _ = (z : LieAlgebra.ofTwoCocycle c) := Equiv.apply_symm_apply _ _
  have hzmap : (z : LieAlgebra.ofTwoCocycle c) ∈ S.map q := hfu ▸ hle hz.1
  obtain ⟨v, hv, hvz⟩ := hzmap
  have hvz' : v = z := Subtype.ext hvz
  exact hvz' ▸ hv

/-- The canonical negative-current basis indexed by coefficient label and natural mode number. -/
def negativeModeBasis :
    Module.Basis (ι ×ₗ ℕ) R (negativeLieSubalgebra Φ hΦ hΦs) :=
  Module.Basis.mk (linearIndependent_negativeMode Φ hΦ hΦs b)
    (span_negativeMode_eq_top Φ hΦ hΦs b).ge

private theorem negativeModeBasis_apply_aux (p : ι ×ₗ ℕ) :
    negativeModeBasis Φ hΦ hΦs b p = negativeMode Φ hΦ hΦs b p :=
  Module.Basis.mk_apply _ _ p

private theorem negativeMode_def (p : ι ×ₗ ℕ) :
    negativeMode Φ hΦ hΦs b p =
      negativeSingle Φ hΦ hΦs (m := -((ofLex p).2 : ℤ) - 1) (by omega) (b (ofLex p).1) := rfl

/-- The basis vector at label i and mode number n is the actual negative mode of b i. -/
@[simp]
theorem negativeModeBasis_apply (p : ι ×ₗ ℕ) :
    negativeModeBasis Φ hΦ hΦs b p =
      negativeSingle Φ hΦ hΦs (m := -((ofLex p).2 : ℤ) - 1) (by omega) (b (ofLex p).1) := by
  rw [negativeModeBasis_apply_aux, negativeMode_def]

end NegativeBasis

end TauCeti.CurrentAlgebra
