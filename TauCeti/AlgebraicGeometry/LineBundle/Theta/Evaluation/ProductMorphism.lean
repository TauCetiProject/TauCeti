/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.ProductCoordinates
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.Cover

/-!
# Morphisms through theta coordinates of product type

Let `X` and `Y` be schemes over a valuation ring `O` with fraction field `ℂ`, with analytic
families of complex points `φ z` and `φ_Y z`. Let `N` on `X` and `M` on `Y` have homogeneous
coordinates `θ z` and `θ' z` at these points, with `M` a projective embedding, and let a line
bundle `L` on `X` have theta coordinates of a positive type `D` along `φ`, for which the products
`θ'_b θ_i ^ k` are theta functions. If these products are the theta coordinates of a line bundle
on a scheme `P` over `X` satisfying the hypotheses of
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.preimage_iSup_nonvanishingLocus_le`, then there is a
morphism `ψ : X ⟶ Y` over `O` with `φ z ≫ ψ = φ_Y z` and `[L] = ψ^* [M] · [N] ^ k`.

The cover lemma gives sections `t (b, i)` of `L` with theta evaluations `γ θ'_b θ_i ^ k` and no
common zero; these products are homogeneous coordinates at the points `φ z`, so
`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_hom_of_isHomogeneousCoordinates_mul` applies.

## Main results

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_hom_of_hasThetaCoordinates`.

## References

* Adapted from `New.Variety.exists_hom_of_hasThetaCoords` in `src/Lib/Shimura/ArcExtension.lean`
  of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0), which passes through a section of the graph instead.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace TauCeti.AlgebraicGeometry.HasThetaCoordinates

open SchemePointTopology

variable {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Algebra O ℂ]
  [IsFractionRing O ℂ] {X P Y : Scheme.{0}} [X.Over (Spec (.of O))] [P.Over (Spec (.of O))]
  [Y.Over (Spec (.of O))]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {Λ₀ : Submodule ℤ V} [DiscreteTopology Λ₀] [IsZLattice ℝ Λ₀]
  {φ : V → Points (R := ℂ) (X ↘ Spec (.of O))} {φ' : V → Points (R := ℂ) (P ↘ Spec (.of O))}
  {φY : V → Points (R := ℂ) (Y ↘ Spec (.of O))}
  {L : InvertibleSheaf X} {N : InvertibleSheaf X} {M : InvertibleSheaf Y} {Q : P.Modules}
  [SheafOfModules.isInvertible P Q] {ι₁ ι κ : Type} [Finite ι₁] [Finite ι] [Finite κ]
  {r : ι₁ → Γ(L.obj, ⊤)} {s : ι → Γ(N.obj, ⊤)} {s' : κ → Γ(M.obj, ⊤)} {s'' : κ × ι → Γ(Q, ⊤)}
  {D : AppellHumbertData Λ₀} {ϑ : V → ι₁ → ℂ} {θ : V → ι → ℂ} {θ' : V → κ → ℂ}

/-- **A morphism through theta coordinates of product type.** Let `L` on the reduced scheme `X`
have theta coordinates `ϑ` of positive type `D` along an analytic family of complex points `φ z`,
periodic under `Λ₀` and dense, with the translation lifts of
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_iSup_nonvanishingLocus_le`.
Let `N` on `X` have homogeneous coordinates `θ z` at `φ z` for sections `s i` without common
zero, and `M` on `Y` homogeneous coordinates `θ' z` at points `φ_Y z` for sections `s' b` whose
projective map is a closed immersion. If the products `θ'_b θ_i ^ k`, `0 < k`, are theta
coordinates of type `D` of a line bundle `Q` on `P` along points `φ' z` over the `φ z`, for a
universally closed `π : P ⟶ X` with the data of `preimage_iSup_nonvanishingLocus_le`, then there
is `ψ : X ⟶ Y` over `O` with `φ z ≫ ψ = φ_Y z` and `[L] = ψ^* [M] · [N] ^ k`. -/
theorem exists_hom_of_hasThetaCoordinates [IsReduced X]
    (hφ : ∀ z, IsAnalyticFamilyAt φ z) (hL : ∀ (l : Λ₀) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates L.obj r (fun z ↦ (φ z).val) D ϑ) (hϑ : ∀ z, ∃ i, ϑ z i ≠ 0)
    (hr : ⨆ i, L.obj.nonvanishingLocus (r i) = ⊤)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    (hD : D.IsPositive) {n : ℕ} (hn : IsUnit (n : O))
    (hnL : ∀ a ∈ D.riemannForm.dualSubmodule Λ₀, n • a ∈ Λ₀)
    {g : V → (X ⟶ X)} {Λ : V → Γ(L.obj, ⊤) → Γ(L.obj, ⊤)}
    (hΛ : ∀ a ∈ D.riemannForm.dualSubmodule Λ₀, (g a).IsSectionLift L.obj L.obj (Λ a))
    (hg : ∀ a ∈ D.riemannForm.dualSubmodule Λ₀, ∀ z, (φ z).val ≫ g a = (φ (z + a)).val)
    (hu : ∀ a ∈ D.riemannForm.dualSubmodule Λ₀, ∃ u : O, ∀ t, u • Λ a (Λ (-a) t) = t)
    (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
    (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (hN : ∀ z, (φ z).val.IsHomogeneousCoordinates N.obj s
      fun i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (θ z i))
    (hs' : ⨆ b, M.obj.nonvanishingLocus (s' b) = ⊤)
    [IsClosedImmersion (M.projectiveMap s'
      ((Scheme.ΓSpecIso (.of O)).inv ≫ (Y ↘ Spec (.of O)).appTop).hom hs')]
    (hθ' : ∀ z, ∃ b, θ' z b ≠ 0)
    (hM : ∀ z, (φY z).val.IsHomogeneousCoordinates M.obj s'
      fun b ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (θ' z b))
    {k : ℕ} (hk : 0 < k)
    (π : P ⟶ X) [UniversallyClosed π] (hπ : ∀ z, (φ' z).val ≫ π = (φ z).val)
    (hφ' : ∀ z, IsAnalyticFamilyAt φ' z) (hL' : ∀ (l : Λ₀) (z : V), φ' (z + l) = φ' z)
    (hs'' : ⨆ q, Q.nonvanishingLocus (s'' q) = ⊤)
    (h'' : HasThetaCoordinates Q s'' (fun z ↦ (φ' z).val) D fun z q ↦ θ' z q.1 * θ z q.2 ^ k)
    (ν : P ⟶ P) (hν : ∀ z, (φ' z).val ≫ ν = (φ' (n • z)).val) {T : V → (P ⟶ P)}
    (hT : ∀ a ∈ D.riemannForm.dualSubmodule Λ₀, ∀ z, (φ' z).val ≫ T a = (φ' (z + a)).val)
    (hTπ : ∀ a ∈ D.riemannForm.dualSubmodule Λ₀, T a ≫ π = π ≫ g a)
    {N' Nν Qν : P.Modules} [SheafOfModules.isInvertible P N']
    [SheafOfModules.isInvertible P Nν] [SheafOfModules.isInvertible P Qν]
    {Φπ : Γ(L.obj, ⊤) → Γ(N', ⊤)} (hΦπ : π.IsSectionLift L.obj N' Φπ)
    {Φ₁ : Γ(N', ⊤) → Γ(Nν, ⊤)} (hΦ₁ : ν.IsSectionLift N' Nν Φ₁)
    {Φ₂ : Γ(Q, ⊤) → Γ(Qν, ⊤)} (hΦ₂ : ν.IsSectionLift Q Qν Φ₂)
    {m : ℕ} (hm : 0 < m)
    (w : Nν ⊗ TauCeti.tensorPow Q m ≅ Qν ⊗ TauCeti.tensorPow N' m) :
    ∃ ψ : X ⟶ Y, ψ ≫ Y ↘ Spec (.of O) = X ↘ Spec (.of O) ∧ (∀ z, (φ z).val ≫ ψ = (φY z).val) ∧
      LineBundleClass.mk L =
        LineBundleClass.pullback ψ (LineBundleClass.mk M) * LineBundleClass.mk N ^ k := by
  classical
  -- the products `θ'_b θ_i ^ k` do not all vanish at any point
  have hθ'' (z : V) : ∃ q : κ × ι, θ' z q.1 * θ z q.2 ^ k ≠ 0 := by
    obtain ⟨b, hb⟩ := hθ' z
    obtain ⟨i, hi⟩ := hθ z
    exact ⟨(b, i), mul_ne_zero hb (pow_ne_zero k hi)⟩
  -- sections `t (b, i)` of `L` with theta evaluation `γ * θ'_b * θ_i ^ k`, without common zero
  obtain ⟨q₀, hq₀⟩ := hθ'' 0
  obtain ⟨γ, hγ, hex, hW⟩ := exists_ne_zero_forall_iSup_nonvanishingLocus_le hφ hL h hϑ hd hD hn
    hnL hΛ hg hu (f := fun q z ↦ θ' z q.1 * θ z q.2 ^ k) (fun q ↦ h''.mem_thetaSpace q)
    ⟨q₀, fun h0 ↦ hq₀ (congrFun h0 0)⟩
  choose t ht using hex
  have htop : ⨆ q, L.obj.nonvanishingLocus (t q) = ⊤ := by
    have hle := hW t ht _ (le_iSup fun q ↦ L.obj.nonvanishingLocus (t q)) fun a ha ↦
      preimage_iSup_nonvanishingLocus_le hφ' hL' hd π hπ h hϑ hr h'' hθ'' hs''
      (fun q z ↦ congrFun (ht q) z) ν hν (hnL a ha) (T a) (hT a ha) (g a) (hTπ a ha) hΦπ hΦ₁
      hΦ₂ hm w
    rw [hr] at hle
    exact top_le_iff.1 hle
  -- glue the morphism from the coordinates `γ θ'_b` of `φ_Y z` and `θ_i` of `φ z`
  have hγu : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).inv γ) := (IsUnit.mk0 γ hγ).map _
  exact InvertibleSheaf.exists_hom_of_isHomogeneousCoordinates_mul (X ↘ Spec (.of O))
    (Y ↘ Spec (.of O)) M s' hs' L t k (fun z ↦ (φ z).val) (fun z ↦ (φY z).val)
    (fun z ↦ (φY z).property.trans (φ z).property.symm)
    (fun z b ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (γ * θ' z b))
    (fun z i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (θ z i))
    (fun z ↦ by simpa only [map_mul, IsUnit.unit_spec] using (hM z).units_mul hγu.unit)
    (fun z ↦ by simpa [ht, map_mul, map_pow, mul_assoc] using
      h.isHomogeneousCoordinates_thetaEval z t)
    (hd.mono (by rintro _ ⟨z, rfl⟩; exact Set.mem_iUnion.2 ⟨z, _, rfl⟩)) htop N s hs hN hk

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
