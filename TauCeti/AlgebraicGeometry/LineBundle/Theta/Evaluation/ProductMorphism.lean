/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.ProductCoordinates

/-!
# Morphisms through theta coordinates of product type

Let `X` and `Y` be schemes over a valuation ring `O` with fraction field `ℂ`, with `X` reduced. Let
`φ z` be complex points of `X`, dense in `X`, and let `φ_Y z` be a family of complex points of
`Y`. Let `N` on `X` and `M` on `Y` have homogeneous coordinates `θ z` and `θ' z` at these points,
for sections without common zero, with `M` a projective embedding, and let a line bundle `L` on `X`
have theta coordinates of a positive type `D` along `φ`, for sections without common zero. Suppose
that the products `θ'_b θ_i ^ k` are theta coordinates of type `D` of a line bundle on a scheme `P`
along analytic, periodic points `φ' z` over the `φ z`, and that the remaining hypotheses of
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_thetaEval_eq_mul_iSup_eq_top` hold: a unit
`n` of `O` that carries the dual lattice into the lattice, for each `a` in the dual lattice a
translation of `P` by `a` over a morphism `g a` of `X` and a lift of `g a` to `L` inverse up to a
unit to that of `g (-a)`, and the isomorphism `w` of
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.preimage_iSup_nonvanishingLocus_le`. Then there is a
morphism `ψ : X ⟶ Y` over `O` with `φ z ≫ ψ = φ_Y z` and `[L] = ψ^* [M] · [N] ^ k`.

By `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_thetaEval_eq_mul_iSup_eq_top`, there are
sections `t (b, i)` of `L` with theta evaluations `γ θ'_b θ_i ^ k`, `γ ≠ 0`, and no common zero;
these products are homogeneous coordinates at the points `φ z`, so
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
have theta coordinates `ϑ` of positive type `D` along complex points `φ z` with dense image.
Let `N` on `X` have homogeneous coordinates `θ z` at `φ z` for sections `s i` without common
zero, and `M` on `Y` homogeneous coordinates `θ' z` at points `φ_Y z` for sections `s' b` whose
projective map is a closed immersion. If the products `θ'_b θ_i ^ k` are theta coordinates of type
`D` of a line bundle `Q` on `P` along analytic points `φ' z`, periodic under `Λ₀`, over the
`φ z` for a closed map `π : P ⟶ X`, with the translations `T a` over `g a`, the lifts `Λ a` of the
`g a` to `L` and the other hypotheses of
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_thetaEval_eq_mul_iSup_eq_top`, then there is
`ψ : X ⟶ Y` over `O` with `φ z ≫ ψ = φ_Y z` and `[L] = ψ^* [M] · [N] ^ k`. -/
theorem exists_hom_of_hasThetaCoordinates [IsReduced X]
    (h : HasThetaCoordinates L.obj r (fun z ↦ (φ z).val) D ϑ)
    (hr : ⨆ i, L.obj.nonvanishingLocus (r i) = ⊤)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    (hD : D.IsPositive) {n : ℕ} (hn : IsUnit (n : O))
    (hnL : ∀ a ∈ D.riemannForm.dualSubmodule Λ₀, n • a ∈ Λ₀)
    {g : V → (X ⟶ X)} {Λ : V → Γ(L.obj, ⊤) → Γ(L.obj, ⊤)}
    (hΛ : ∀ a ∈ D.riemannForm.dualSubmodule Λ₀, (g a).IsSectionLift L.obj L.obj (Λ a))
    (hu : ∀ a ∈ D.riemannForm.dualSubmodule Λ₀, ∃ u : O, ∀ t, u • Λ a (Λ (-a) t) = t)
    (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
    (hN : ∀ z, (φ z).val.IsHomogeneousCoordinates N.obj s
      fun i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (θ z i))
    (hs' : ⨆ b, M.obj.nonvanishingLocus (s' b) = ⊤)
    [IsClosedImmersion (M.projectiveMap s'
      ((Scheme.ΓSpecIso (.of O)).inv ≫ (Y ↘ Spec (.of O)).appTop).hom hs')]
    (hM : ∀ z, (φY z).val.IsHomogeneousCoordinates M.obj s'
      fun b ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (θ' z b))
    {k : ℕ} (π : P ⟶ X) (hπc : IsClosedMap π) (hπ : ∀ z, (φ' z).val ≫ π = (φ z).val)
    (hφ' : ∀ z, IsAnalyticFamilyAt φ' z) (hL' : ∀ (l : Λ₀) (z : V), φ' (z + l) = φ' z)
    (hs'' : ⨆ q, Q.nonvanishingLocus (s'' q) = ⊤)
    (h'' : HasThetaCoordinates Q s'' (fun z ↦ (φ' z).val) D fun z q ↦ θ' z q.1 * θ z q.2 ^ k)
    (ν : P ⟶ P) (hν : ∀ z, (φ' z).val ≫ ν = (φ' (n • z)).val) {T : V → (P ⟶ P)}
    (hT : ∀ a ∈ D.riemannForm.dualSubmodule Λ₀, ∀ z, (φ' z).val ≫ T a = (φ' (z + a)).val)
    (hTπ : ∀ a ∈ D.riemannForm.dualSubmodule Λ₀, T a ≫ π = π ≫ g a)
    {N' Nν Qν : P.Modules} {Φπ : Γ(L.obj, ⊤) → Γ(N', ⊤)} (hΦπ : π.IsSectionLift L.obj N' Φπ)
    {Φ₁ : Γ(N', ⊤) → Γ(Nν, ⊤)} (hΦ₁ : ν.IsSectionLift N' Nν Φ₁)
    {Φ₂ : Γ(Q, ⊤) → Γ(Qν, ⊤)} (hΦ₂ : ν.IsSectionLift Q Qν Φ₂)
    {m : ℕ} (hm : 0 < m)
    (w : Nν ⊗ TauCeti.tensorPow Q m ≅ Qν ⊗ TauCeti.tensorPow N' m) :
    ∃ ψ : X ⟶ Y, ψ ≫ Y ↘ Spec (.of O) = X ↘ Spec (.of O) ∧ (∀ z, (φ z).val ≫ ψ = (φY z).val) ∧
      LineBundleClass.mk L =
        LineBundleClass.pullback ψ (LineBundleClass.mk M) * LineBundleClass.mk N ^ k := by
  -- sections `t (b, i)` of `L` with theta evaluation `γ * θ'_b * θ_i ^ k`, without common zero
  obtain ⟨γ, t, hγ, ht, htop⟩ := exists_thetaEval_eq_mul_iSup_eq_top h hr hd hD hn hnL hΛ hu π
    hπc hπ hφ' hL' h'' hs'' ν hν hT hTπ hΦπ hΦ₁ hΦ₂ hm w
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
    (hd.mono (by rintro _ ⟨z, rfl⟩; exact Set.mem_iUnion.2 ⟨z, _, rfl⟩)) htop N s hs hN

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
