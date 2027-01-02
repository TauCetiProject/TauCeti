/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Involution
public import TauCeti.GroupTheory.FixedSubgroup.Lang
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Cartan.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Unramified

/-!
# The Chevalley involution and the Cartan decomposition

Let `O` be a discrete valuation ring with fraction field `K`, and `𝒢` the split semisimple Chevalley
group scheme of a Chevalley datum. By the Cartan decomposition, `𝒢(K)` is the union of the double
cosets `𝒢(O) π^l 𝒢(O)` of the cocharacters `l` of the split torus. The Chevalley involution `τ` maps
`𝒢(O)` to itself and inverts the torus. So `τ g⁻¹` lies in the double coset of `g` for every `g`.
This is the condition on `τ` in Gelfand's trick. Unlike the opposition by the longest Weyl element,
`τ` needs no assumption on the type or the isogeny class.

Let `φ` be an endomorphism of `O` that extends to `K`, and `σ` a symmetry of the Dynkin diagram with
graph automorphism `γ_σ`. For the simply connected group, `τ` commutes with the maps
`F = γ_σ ∘ 𝒢(φ)`. Suppose that `φ` fixes a uniformizer and that, for some `n` with `σ ^ n = 1`,
every element of `O` has the form `x - φⁿ x` and every unit has the form `x / φⁿ x` for a unit `x`.
Then the Cartan decomposition of `TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Unramified`
gives the same condition for the fixed points of `F` in `𝒢(K)` and in `𝒢(O)`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.exists_chevalleyInvolution_inv_eq_mul_mul`:
  `τ g⁻¹ ∈ 𝒢(O) g 𝒢(O)` for every `g ∈ 𝒢(K)`.
* `TauCeti.DynkinType.exists_chevalleyInvolution_inv_eq_mul_mul_of_chevalleyGraphAut_map_eq`:
  `τ g⁻¹ ∈ 𝒢(O)^F g 𝒢(O)^F` for every `g ∈ 𝒢(K)^F`, under these hypotheses on `φ`.

## References

* J. Tits, *Reductive groups over local fields*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
  {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- The homomorphism `𝒢(O) → 𝒢(K)`. -/
local notation "φ" => GeneralLinear.IntegralPointsPresentation.map (pointsPresentation D O)
  (pointsPresentation D K) (algebraMap O K)

/-- Let `g = f(a) T(s) f(b)`, for the map `f : D.points A → D.points B` of a change of value rings.
The Chevalley involution sends `g⁻¹` into the double coset of `g` for the image of `f`, because it
inverts `T(s)` and commutes with `f`. -/
private theorem chevalleyInvolution_inv_map_mul_torusPoints_mul_map {A B : Type*} [CommRing A]
    [CommRing B] (f : A →+* B) (a b : D.points A) (s : Fin t.rank → Bˣ) :
    let F := (D.pointsPresentation A).map (D.pointsPresentation B) f
    D.chevalleyInvolution B (F a * D.torusPoints B s * F b)⁻¹ =
      F (D.chevalleyInvolution A b⁻¹ * a⁻¹) * (F a * D.torusPoints B s * F b) *
        F (b⁻¹ * D.chevalleyInvolution A a⁻¹) := by
  intro F
  have h (k : D.points A) : D.chevalleyInvolution B (F k) = F (D.chevalleyInvolution A k) :=
    D.chevalleyInvolution_map f k
  simp only [mul_inv_rev, map_mul, map_inv, h, chevalleyInvolution_torusPoints, inv_inv]
  group

/-- **Gelfand's double coset condition for a split Chevalley group.** Let `O` be a discrete
valuation ring with fraction field `K`, and `τ` the Chevalley involution. Then `τ g⁻¹` lies in
`𝒢(O) g 𝒢(O)` for every `g ∈ 𝒢(K)`. -/
theorem exists_chevalleyInvolution_inv_eq_mul_mul (g : D.points K) :
    ∃ a ∈ (φ).range, ∃ b ∈ (φ).range, D.chevalleyInvolution K g⁻¹ = a * g * b := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hp0 : algebraMap O K p ≠ 0 := by simpa using hp.ne_zero
  obtain ⟨l, -, k, k', rfl⟩ :=
    D.exists_eq_map_mul_torusPoints_zpow_mul_map hp (Units.val_mk0 hp0) g
  exact ⟨φ (D.chevalleyInvolution O k'⁻¹ * k⁻¹), ⟨_, rfl⟩,
    φ (k'⁻¹ * D.chevalleyInvolution O k⁻¹), ⟨_, rfl⟩,
    D.chevalleyInvolution_inv_map_mul_torusPoints_mul_map _ k k' _⟩

end TauCeti.DynkinType.ChevalleyDatum

namespace TauCeti.DynkinType

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}
  (hσ : σ ∈ t.diagramSymmetry)
  {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- The graph–field map `F = γ_σ ∘ 𝒢(φ)` on the points over `A`. -/
local notation "Φ[" A ", " φ "]" => MonoidHom.comp
  (MulEquiv.toMonoidHom (chevalleyGraphAut ht hσ A))
  (GeneralLinear.IntegralPointsPresentation.map (ChevalleyDatum.pointsPresentation
    (scChevalleyDatum t ht) A) (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) A) φ)

/-- The map `𝒢(O) → 𝒢(K)`. -/
local notation "ι" => GeneralLinear.IntegralPointsPresentation.map
  (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) O)
  (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) K) (algebraMap O K)

/-- **Gelfand's double coset condition for the fixed points of a graph–Frobenius map.** Let `O` be a
discrete valuation ring with fraction field `K` and with a uniformizer fixed by the endomorphism `φ`
of `O`. Let `σ ^ n = 1`, and suppose that `x ↦ x - φⁿ x` is surjective on `O` and `x ↦ x / φⁿ x` on
the units of `O`. Then the Chevalley involution sends `g⁻¹` into `𝒢(O)^F g 𝒢(O)^F` for every
`g ∈ 𝒢(K)^F`. -/
theorem exists_chevalleyInvolution_inv_eq_mul_mul_of_chevalleyGraphAut_map_eq
    {φ : O →+* O} {φK : K →+* K} (hφ : ∀ x, φK (algebraMap O K x) = algebraMap O K (φ x))
    {p : O} (hp : Irreducible p) (hφp : φ p = p) {n : ℕ} (hn : σ ^ n = 1)
    (hadd : Function.Surjective fun x ↦ x - φ^[n] x)
    (hmul : Function.Surjective (MonoidHom.commutatorMap (Units.map (φ : O →* O))^[n]))
    {g : (t.scChevalleyDatum ht).points K} (hg : Φ[K, φK] g = g) :
    ∃ a ∈ (fixedSubgroup Φ[O, φ]).map ι, ∃ b ∈ (fixedSubgroup Φ[O, φ]).map ι,
      (t.scChevalleyDatum ht).chevalleyInvolution K g⁻¹ = a * g * b := by
  let D := t.scChevalleyDatum ht
  have hp0 : algebraMap O K p ≠ 0 := by simpa using hp.ne_zero
  obtain ⟨l, -, -, k, k', hk, hk', rfl⟩ :=
    t.exists_eq_map_mul_torusPoints_zpow_mul_map_of_chevalleyGraphAut_map_eq ht hσ hφ hp hφp
      (Units.val_mk0 hp0) hn hadd hmul hg
  have hτ {x} (hx : x ∈ fixedSubgroup Φ[O, φ]) :
      D.chevalleyInvolution O x ∈ fixedSubgroup Φ[O, φ] := by
    rw [mem_fixedSubgroup] at hx ⊢
    rw [← t.chevalleyInvolution_chevalleyGraphAut_comp_map ht hσ, hx]
  rw [← mem_fixedSubgroup] at hk hk'
  exact ⟨_, ⟨D.chevalleyInvolution O k'⁻¹ * k⁻¹, mul_mem (hτ (inv_mem hk')) (inv_mem hk), rfl⟩,
    _, ⟨k'⁻¹ * D.chevalleyInvolution O k⁻¹, mul_mem (inv_mem hk') (hτ (inv_mem hk)), rfl⟩,
    D.chevalleyInvolution_inv_map_mul_torusPoints_mul_map _ k k' _⟩

end TauCeti.DynkinType
