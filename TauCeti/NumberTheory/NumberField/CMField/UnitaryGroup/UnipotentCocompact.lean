/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient

/-!
# The rational unipotent elements of a splitting are cocompact

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames, and `D` a rational
isotropic splitting of `V` over `V₀` along `p`, with adelic unipotent elements `n(c, b)`
(`TauCeti.IsotropicSplitting.adelicUnipotent`). There is a compact set `K` in the adelic unitary
group `G(s)` such that every `n(c, b)` is moved into `K` by left multiplication with a rational
point `n(y, z)` of the unipotent radical
(`TauCeti.IsotropicSplitting.exists_isCompact_adelicUnipotent_mul_mem`). This is the cocompactness
of `E^{n₀ × p} × E^{p × p}` in the adelic matrices, transported along the group law
`n(y, z) n(c, b) = n(y + c, z + j y* ε c + b)`.

## Main results

* `TauCeti.IsotropicSplitting.continuous_unipotent`: the unipotent element `n(c, b)` of a
  splitting over a topological ring depends continuously on `(c, b)`.
* `TauCeti.IsotropicSplitting.continuous_adelicUnipotent`: so does the adelic unipotent element.
* `TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem`: there is a compact set
  of adelic matrices meeting every translate by a matrix over `E`.
* `TauCeti.IsotropicSplitting.exists_isCompact_adelicUnipotent_mul_mem`: the rational unipotent
  elements are cocompact in the unipotent radical.

## Attribution

Ported from `New.Space.Splitting.exists_isCompact_rat_mul_radicalElement_mem` in
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (Apache 2.0; descended from https://github.com/lsernau/grh-lean), where the adele
ring is a single ring and the compact sets come from a covolume-one lattice; here they come
entrywise from the compactness of `𝔸[E] / E`
(`TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_algebraMap_mem`).
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

/-! ### Continuity of the unipotent elements -/

namespace IsotropicSplitting

section Topological

variable {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [ContinuousStar R] {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype p] [DecidableEq p] {A : Matrix n n R} {A₀ : Matrix n₀ n₀ R}
  (D : IsotropicSplitting A A₀ p) [Invertible (2 : R)] {j : Rˣ} (hj : star (j : R) = -j)

/-- The unipotent element `n(c, b)` of a splitting over a topological ring depends continuously on
`(c, b)`. -/
theorem continuous_unipotent :
    Continuous fun x : Matrix n₀ p R × Matrix p p R ↦ D.unipotent hj x.1 x.2 := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · simp only [Function.comp_def, val_unipotent]
    fun_prop
  · simp only [← Subgroup.coe_inv, unipotent_inv, val_unipotent]
    fun_prop

end Topological

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ}
  (hj : star (j : E) = -j)

/-- The adelic unipotent element `n(c, b)` depends continuously on the adelic matrices `(c, b)`. -/
theorem continuous_adelicUnipotent :
    Continuous fun x : (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) ×
        (Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) ↦ D.adelicUnipotent hj x.1 x.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  -- In each component, `adelicUnipotent` is the unipotent element of the base-changed splitting,
  -- with the inverse of `2` transported from `E` as here.
  · let _ : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
    let _ : Invertible (2 : InfiniteAdeleRing E) :=
      (Invertible.map (algebraMap E (InfiniteAdeleRing E)) (2 : E)).copy _ (map_ofNat _ 2).symm
    refine (continuous_subtypeVal.comp ((D.infiniteSplitting.continuous_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj)).comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))).congr
      fun x ↦ ?_
    simp only [Function.comp_apply, adelicUnipotent_fst]
  · let _ : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
    let _ : Invertible (2 : 𝔸ᶠ[E]) :=
      (Invertible.map (algebraMap E 𝔸ᶠ[E]) (2 : E)).copy _ (map_ofNat _ 2).symm
    refine (continuous_subtypeVal.comp ((D.finiteSplitting.continuous_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj)).comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))).congr
      fun x ↦ ?_
    simp only [Function.comp_apply, adelicUnipotent_snd]

end IsotropicSplitting

/-! ### A compact set of adelic matrices meeting every rational translate -/

namespace GlobalNumberFields

variable (E : Type*) [Field E] [NumberField E] (ι κ : Type*)

/-- There is a compact set `C` of adelic matrices, given by their archimedean and finite
components, such that every adelic matrix `M` has a translate `M + q` by a matrix `q` over `E`
in `C`. -/
theorem exists_isCompact_forall_exists_add_map_mem :
    ∃ C : Set (Matrix ι κ (InfiniteAdeleRing E) × Matrix ι κ 𝔸ᶠ[E]), IsCompact C ∧
      ∀ M : Matrix ι κ (InfiniteAdeleRing E) × Matrix ι κ 𝔸ᶠ[E], ∃ q : Matrix ι κ E,
        (M.1 + q.map (algebraMap E _), M.2 + q.map (algebraMap E _)) ∈ C := by
  -- Entrywise, `C` is a compact set of representatives of `𝔸[E] / E`.
  obtain ⟨D, hD, hcover⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem E
  let split (a : Matrix ι κ 𝔸[E]) :
      Matrix ι κ (InfiniteAdeleRing E) × Matrix ι κ 𝔸ᶠ[E] :=
    (Matrix.of fun i j ↦ (a i j).1, Matrix.of fun i j ↦ (a i j).2)
  refine ⟨split '' Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ D,
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ hD).image (by fun_prop), fun M ↦ ?_⟩
  let a : Matrix ι κ 𝔸[E] := fun i j ↦ (M.1 i j, M.2 i j)
  choose q hq using fun i j ↦ hcover (a i j)
  refine ⟨-Matrix.of q, fun i j ↦ a i j - algebraMap E 𝔸[E] (q i j), fun i _ j _ ↦ hq i j, ?_⟩
  ext i j <;> simp [split, a, sub_eq_add_neg, AdeleRing.algebraMap_fst_def,
    AdeleRing.algebraMap_snd_def]

end GlobalNumberFields

/-! ### Cocompactness of the rational unipotent elements -/

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ}
  (hj : star (j : E) = -j)

/-- **The rational unipotent elements are cocompact.** For a rational splitting `D` of `V` over
`V₀`, there is a compact set `K ⊆ G(s)` such that for every adelic unipotent element `n(c, b)`
some adelic unipotent element `n(y, z)` that is a rational point of `V` has
`n(y, z) n(c, b) ∈ K`. -/
theorem exists_isCompact_adelicUnipotent_mul_mem :
    ∃ K : Set (adelicUnitaryGroup E s), IsCompact K ∧
      ∀ (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
        (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]),
        ∃ (y : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
          (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]),
          D.adelicUnipotent hj y z ∈ V.rationalPoints ∧
            D.adelicUnipotent hj y z * D.adelicUnipotent hj c b ∈ K := by
  -- Move first `x₀ c`, then the second parameter of the product, into compact sets by matrices
  -- over `E`; `n(x₀⁻¹ γ, δ)` is a rational point for `γ`, `δ` over `E`.
  obtain ⟨C, hC, hcoverC⟩ := GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem E n₀ p
  obtain ⟨B, hB, hcoverB⟩ := GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem E p p
  let X₁ : Matrix n₀ n₀ (InfiniteAdeleRing E) := V₀.frame.1
  let X₂ : Matrix n₀ n₀ 𝔸ᶠ[E] := V₀.frame.2
  let φ (x : (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) ×
      (Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])) : adelicUnitaryGroup E s :=
    D.adelicUnipotent hj (X₁⁻¹ * x.1.1, X₂⁻¹ * x.1.2) x.2
  have hφ : Continuous φ := (D.continuous_adelicUnipotent hj).comp
    (f := fun x : (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) ×
        (Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) ↦
      ((X₁⁻¹ * x.1.1, X₂⁻¹ * x.1.2), x.2)) (by fun_prop)
  refine ⟨φ '' C ×ˢ B, (hC.prod hB).image hφ, fun c b ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hcoverC (X₁ * c.1, X₂ * c.2)
  let y : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E] :=
    (X₁⁻¹ * γ.map (algebraMap E _), X₂⁻¹ * γ.map (algebraMap E _))
  obtain ⟨δ, hδ⟩ := hcoverB
    (algebraMap E (InfiniteAdeleRing E) j •
        (y.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) * c.1) + b.1,
      algebraMap E 𝔸ᶠ[E] j • (y.2ᴴ * c.2) + b.2)
  dsimp only at hγ hδ
  refine ⟨y, (δ.map (algebraMap E _), δ.map (algebraMap E _)),
    D.adelicUnipotent_mem_rationalPoints hj γ δ, _, Set.mk_mem_prod hγ hδ, ?_⟩
  -- The parameters of the product are those that were moved into `C` and `B`.
  have hX₁ : X₁⁻¹ * X₁ = 1 := by rw [← Matrix.coe_units_inv, Units.inv_mul]
  have hX₂ : X₂⁻¹ * X₂ = 1 := by rw [← Matrix.coe_units_inv, Units.inv_mul]
  rw [adelicUnipotent_mul_adelicUnipotent]
  simp only [φ]
  congr 1
  · ext : 1 <;> simp only [Matrix.mul_add, ← Matrix.mul_assoc, hX₁, hX₂, Matrix.one_mul] <;>
      exact add_comm _ _
  · ext : 1 <;> dsimp only <;> abel

end IsotropicSplitting

end TauCeti
