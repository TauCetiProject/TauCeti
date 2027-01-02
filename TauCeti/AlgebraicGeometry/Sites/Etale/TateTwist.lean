/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.ExtendScalars
public import TauCeti.AlgebraicGeometry.Sites.Etale.CoefficientChange
public import TauCeti.AlgebraicGeometry.Sites.Etale.RootsOfUnity
public import TauCeti.CategoryTheory.Sites.Preadditive

/-!
# The Tate twist `Λ(1)` of étale sheaves of modules

Let `S` be a scheme and `Λ` a commutative ring, killed by `n = ringChar Λ`; typically `Λ` is
finite, and `n ≥ 1`. The **Tate twist** `Λ(1)` is the étale sheaf of `Λ`-modules
`Λ ⊗ μ_n` on `S`: the sheafification of `U ↦ Λ ⊗[ℤ] μ_n(U)`, where `μ_n` is the sheaf of `n`-th
roots of unity (`AlgebraicGeometry.Scheme.muEtale`). As `n` kills both `Λ` and `μ_n`, the tensor
product over `ℤ` is the tensor product over `ℤ/n` of SGA 4, Exposé IX. The definition carries no
hypothesis on `S`.

If `n` is invertible on `S`, then `μ_n` is étale locally the constant sheaf `ℤ/n`, and so `Λ(1)`
is étale locally the constant sheaf `Λ`: it is a finite lisse sheaf of rank one, whose stalks at
geometric points are free of rank one. A root `ζ` of the cyclotomic polynomial `Φ_n` in
`Γ(S, 𝒪_S)`, for instance a primitive `n`-th root of unity over a separably closed field,
trivializes it: `a ↦ a ⊗ ζ` is an isomorphism from the constant sheaf `Λ` to `Λ(1)`.

Two degenerate cases pin the definition down. For `Λ = ℤ/n`, or any quotient ring of `ℤ`, nothing
is twisted away: the sheaf of abelian groups underlying `Λ(1)` is `μ_n`. If instead `S` is reduced
of characteristic `p` and `n` is a power of `p`, then `μ_n` and hence `Λ(1)` are zero.

## Main declarations

* `AlgebraicGeometry.Scheme.etaleTateTwistOne S Λ`: the Tate twist `Λ(1) = Λ ⊗ μ_n`.
* `AlgebraicGeometry.Scheme.isLocallyConstantIn_etaleTateTwistOne`,
  `AlgebraicGeometry.Scheme.isFiniteLisse_etaleTateTwistOne`,
  `AlgebraicGeometry.Scheme.nonempty_etaleStalk_etaleTateTwistOne_iso`: if `n` is invertible on
  `S`, then `Λ(1)` is étale locally the constant sheaf `Λ`, so it is finite lisse with stalks
  isomorphic to `Λ`.
* `AlgebraicGeometry.Scheme.constantSheafIsoEtaleTateTwistOne`: the trivialization of `Λ(1)` by a
  root of `Φ_n`.
* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackEtaleTateTwistOneIso`: `Λ(1)` is stable under
  étale inverse image.
* `AlgebraicGeometry.Scheme.etaleTateTwistOneIsoMuEtale`: for a quotient ring `Λ` of `ℤ`, the
  sheaf of abelian groups underlying `Λ(1)` is `μ_n`.
* `AlgebraicGeometry.Scheme.isZero_etaleTateTwistOne_of_natCast_eq_zero`: `Λ(1)` vanishes on a
  reduced scheme of characteristic `p` when `n` is a power of `p`.

## References

* A. Grothendieck, M. Artin, J.-L. Verdier, *SGA 4*, Exposé IX, §3, for the sheaves `μ_n` and
  their tensor powers.
* [Stacks Project, Section 59.28 (03PK)](https://stacks.math.columbia.edu/tag/03PK), for `μ_n`.
-/

public section

universe u

open CategoryTheory Limits Polynomial

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u}) (Λ : Type u) [CommRing Λ]

/-- **The Tate twist `Λ(1)`.** For a commutative ring `Λ` with `n = ringChar Λ`, the étale sheaf
of `Λ`-modules `Λ ⊗ μ_n` on `S`: the sheafification of `U ↦ Λ ⊗[ℤ] μ_n(U)`. Since `n` kills `Λ`
and `μ_n`, this is `Λ ⊗_{ℤ/n} μ_n`. -/
@[expose] noncomputable def etaleTateTwistOne : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ) :=
  (Sheaf.composeAndSheafify _ (AddCommGrpCat.extendScalars Λ)).obj (muEtale S (ringChar Λ))

/-- `Λ(1)` is the sheafified extension of scalars of `μ_n` along `ℤ → Λ`. -/
lemma etaleTateTwistOne_def : etaleTateTwistOne S Λ =
    (Sheaf.composeAndSheafify _ (AddCommGrpCat.extendScalars Λ)).obj (muEtale S (ringChar Λ)) :=
  (rfl)

section Invertible

variable [IsInvertibleOn (ringChar Λ) S]

/-- **`Λ(1)` is étale locally constant of rank one.** If `n = ringChar Λ` is invertible on `S`,
then `Λ(1)` is étale locally isomorphic to the constant sheaf `Λ`. -/
theorem isLocallyConstantIn_etaleTateTwistOne :
    (etaleTateTwistOne S Λ).IsLocallyConstantIn (smallEtaleTopology S)
      fun M : ModuleCat.{u} Λ ↦ Nonempty (M ≅ ModuleCat.of Λ Λ) :=
  (isLocallyConstantIn_muEtale S (ringChar Λ)).composeAndSheafify (A := AddCommGrpCat.{u})
    (B := ModuleCat.{u} Λ) (AddCommGrpCat.extendScalarsAdj Λ) fun _ hM ↦ by
      rw [ObjectProperty.singleton_iff] at hM
      subst hM
      exact ⟨AddCommGrpCat.extendScalarsObjZModIso (ringChar.Nat.cast_ringChar)⟩

/-- **`Λ(1)` is finite lisse.** If `n = ringChar Λ` is invertible on `S`, then `Λ(1)` is a finite
lisse étale sheaf of `Λ`-modules. -/
theorem isFiniteLisse_etaleTateTwistOne : (etaleTateTwistOne S Λ).IsFiniteLisse :=
  (isLocallyConstantIn_etaleTateTwistOne S Λ).mono fun _ ⟨e⟩ ↦
    Module.Finite.equiv e.symm.toLinearEquiv

/-- **The stalks of `Λ(1)` are free of rank one.** If `n = ringChar Λ` is invertible on `S`, then
the stalk of `Λ(1)` at every geometric point of `S` is isomorphic to `Λ`. -/
theorem nonempty_etaleStalk_etaleTateTwistOne_iso {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) :
    Nonempty ((TauCeti.AlgebraicGeometry.Scheme.etaleStalk Λ s).obj (etaleTateTwistOne S Λ) ≅
      ModuleCat.of Λ Λ) := by
  obtain ⟨M, ⟨e⟩, ⟨e'⟩⟩ :=
    (isLocallyConstantIn_etaleTateTwistOne S Λ).exists_sheafFiber_iso (pointSmallEtale s)
  exact ⟨e' ≪≫ e⟩

variable {S Λ} in
/-- **A root of `Φ_n` trivializes `Λ(1)`.** If `n = ringChar Λ` is invertible on `S` and `ζ` is an
`n`-th root of unity of `Γ(S, 𝒪_S)` which is a root of the cyclotomic polynomial `Φ_n`, then
`a ↦ a ⊗ ζ` is an isomorphism from the constant sheaf `Λ` to `Λ(1)`: it is the extension of
scalars of the trivialization `ℤ/n ≅ μ_n`, `c ↦ ζ ^ c`. -/
noncomputable def constantSheafIsoEtaleTateTwistOne (ζ : rootsOfUnity (ringChar Λ) Γ(S, ⊤))
    (hζ : (cyclotomic (ringChar Λ) Γ(S, ⊤)).IsRoot ((ζ : Γ(S, ⊤)ˣ) : Γ(S, ⊤))) :
    (constantSheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ) ≅
      etaleTateTwistOne S Λ :=
  (constantSheaf _ _).mapIso
      (AddCommGrpCat.extendScalarsObjZModIso ringChar.Nat.cast_ringChar).symm ≪≫
    ((Sheaf.constantSheafCompComposeAndSheafifyIso _ (AddCommGrpCat.extendScalars Λ)).app _).symm ≪≫
    (Sheaf.composeAndSheafify _ (AddCommGrpCat.extendScalars Λ)).mapIso
      (constantSheafZModIsoMuEtale ζ hζ)

variable {S Λ} in
/-- The trivialization of `Λ(1)` by `ζ` is the identification of the constant sheaf `Λ` with the
sheafified extension of scalars of the constant sheaf `ℤ/n`, followed by the extension of scalars
of `c ↦ ζ ^ c`. -/
lemma constantSheafIsoEtaleTateTwistOne_hom (ζ : rootsOfUnity (ringChar Λ) Γ(S, ⊤))
    (hζ : (cyclotomic (ringChar Λ) Γ(S, ⊤)).IsRoot ((ζ : Γ(S, ⊤)ˣ) : Γ(S, ⊤))) :
    (constantSheafIsoEtaleTateTwistOne ζ hζ).hom =
      (constantSheaf _ _).map
          (AddCommGrpCat.extendScalarsObjZModIso ringChar.Nat.cast_ringChar).inv ≫
        (Sheaf.constantSheafCompComposeAndSheafifyIso _ (AddCommGrpCat.extendScalars Λ)).inv.app _ ≫
        (Sheaf.composeAndSheafify _ (AddCommGrpCat.extendScalars Λ)).map (zmodToMuEtale ζ) := by
  rw [← constantSheafZModIsoMuEtale_hom ζ hζ]
  rfl

variable {S Λ} in
/-- **Changing the root rescales the trivialization.** Replacing `ζ` by `ζ ^ k` multiplies the
trivialization `Λ ≅ Λ(1)`, `a ↦ a ⊗ ζ`, by `k`. -/
lemma constantSheafIsoEtaleTateTwistOne_pow_hom (ζ : rootsOfUnity (ringChar Λ) Γ(S, ⊤))
    (hζ : (cyclotomic (ringChar Λ) Γ(S, ⊤)).IsRoot ((ζ : Γ(S, ⊤)ˣ) : Γ(S, ⊤))) (k : ℕ)
    (hζk : (cyclotomic (ringChar Λ) Γ(S, ⊤)).IsRoot (((ζ ^ k : rootsOfUnity _ _) : Γ(S, ⊤)ˣ) :
      Γ(S, ⊤))) :
    (constantSheafIsoEtaleTateTwistOne (ζ ^ k) hζk).hom =
      k • (constantSheafIsoEtaleTateTwistOne ζ hζ).hom := by
  have : (Sheaf.composeAndSheafify (smallEtaleTopology S)
      (AddCommGrpCat.extendScalars Λ)).Additive :=
    Adjunction.left_adjoint_additive
      (Sheaf.adjunction (smallEtaleTopology S) (AddCommGrpCat.extendScalarsAdj Λ))
  rw [constantSheafIsoEtaleTateTwistOne_hom, constantSheafIsoEtaleTateTwistOne_hom,
    zmodToMuEtale_pow, Functor.map_nsmul, Preadditive.comp_nsmul, Preadditive.comp_nsmul]
  -- The two sides agree after unfolding the target `etaleTateTwistOne S Λ` of the morphisms.
  rfl

end Invertible

section Pullback

variable {X Y : Scheme.{u}}

/-- **`Λ(1)` is stable under étale inverse image.** For an étale morphism `j : X ⟶ Y`, the inverse
image of `Λ(1)` on `Y` is `Λ(1)` on `X`: inverse image commutes with the sheafified extension of
scalars and sends `μ_n` on `Y` to `μ_n` on `X`. -/
noncomputable def Hom.smallEtalePullbackEtaleTateTwistOneIso (j : X ⟶ Y) [Etale j] :
    (j.smallEtalePullback (ModuleCat.{u} Λ)).obj (etaleTateTwistOne Y Λ) ≅
      etaleTateTwistOne X Λ :=
  (j.smallEtaleBaseChange.composeAndSheafifyCompSheafPullbackIso (A := AddCommGrpCat.{u})
      (B := ModuleCat.{u} Λ) (AddCommGrpCat.extendScalarsAdj Λ)).app
      (muEtale Y (ringChar Λ)) ≪≫
    (Sheaf.composeAndSheafify _ (AddCommGrpCat.extendScalars Λ)).mapIso
      (j.smallEtalePullbackMuEtaleIso (ringChar Λ))

/-- The identification of the inverse image of `Λ(1)` with `Λ(1)` is the exchange of inverse image
with sheafified extension of scalars, followed by the extension of scalars of the identification
of the inverse image of `μ_n` with `μ_n`. -/
lemma Hom.smallEtalePullbackEtaleTateTwistOneIso_hom (j : X ⟶ Y) [Etale j] :
    (j.smallEtalePullbackEtaleTateTwistOneIso Λ).hom =
      (j.smallEtaleBaseChange.composeAndSheafifyCompSheafPullbackIso (A := AddCommGrpCat.{u})
          (B := ModuleCat.{u} Λ) (AddCommGrpCat.extendScalarsAdj Λ)).hom.app
          (muEtale Y (ringChar Λ)) ≫
        (Sheaf.composeAndSheafify _ (AddCommGrpCat.extendScalars Λ)).map
          (j.smallEtalePullbackMuEtaleIso (ringChar Λ)).hom :=
  (rfl)

end Pullback

section Degenerate

/-- **For `Λ = ℤ/n`, the sheaf `Λ(1)` is `μ_n`.** If `ℤ → Λ` is surjective, so that `Λ` is
`ℤ/n` for `n = ringChar Λ`, then the unit `μ_n ⟶ Λ ⊗ μ_n`, `x ↦ 1 ⊗ x`, of the sheafified
extension of scalars is an isomorphism. -/
theorem isIso_adjunction_unit_app_muEtale (hΛ : Function.Surjective (Int.cast : ℤ → Λ)) :
    IsIso ((Sheaf.adjunction (smallEtaleTopology S) (AddCommGrpCat.extendScalarsAdj Λ)).unit.app
      (muEtale S (ringChar Λ))) := by
  refine Sheaf.isIso_adjunction_unit_app_of_isIso _ _ _ fun U ↦
    AddCommGrpCat.isIso_extendScalarsAdj_unit_app hΛ _ fun k hk x ↦ ?_
  -- A section of `μ_n` is an `n`-th root of unity, and `k` is a multiple of `n`.
  obtain ⟨m, rfl⟩ := (CharP.intCast_eq_zero_iff Λ (ringChar Λ) k).mp hk
  rw [mul_comm, mul_zsmul, natCast_zsmul]
  refine (congrArg (m • ·) (?_ : ringChar Λ • x = 0)).trans (zsmul_zero m)
  -- By `muEtale_obj`, the sections of `μ_n` over `U` are `Additive (rootsOfUnity n Γ(U, 𝒪_U))`.
  exact TauCeti.nsmul_additive_rootsOfUnity_eq_zero (M := Γ(U.unop.left, ⊤)) (ringChar Λ) x

/-- **For `Λ = ℤ/n`, the sheaf of abelian groups underlying `Λ(1)` is `μ_n`.** If `ℤ → Λ` is
surjective, so that `Λ` is `ℤ/n` for `n = ringChar Λ`, then forgetting the `Λ`-module structure
of `Λ(1) = Λ ⊗ μ_n` gives back `μ_n`; the inverse sends `x` to `1 ⊗ x`. -/
noncomputable def etaleTateTwistOneIsoMuEtale (hΛ : Function.Surjective (Int.cast : ℤ → Λ)) :
    (sheafCompose (smallEtaleTopology S) (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).obj
      (etaleTateTwistOne S Λ) ≅ muEtale S (ringChar Λ) :=
  have := isIso_adjunction_unit_app_muEtale S Λ hΛ
  (asIso ((Sheaf.adjunction (smallEtaleTopology S) (AddCommGrpCat.extendScalarsAdj Λ)).unit.app
    (muEtale S (ringChar Λ)))).symm

/-- The inverse of `etaleTateTwistOneIsoMuEtale` is the unit `μ_n ⟶ Λ ⊗ μ_n`. -/
@[simp]
lemma etaleTateTwistOneIsoMuEtale_inv (hΛ : Function.Surjective (Int.cast : ℤ → Λ)) :
    (etaleTateTwistOneIsoMuEtale S Λ hΛ).inv =
      (Sheaf.adjunction (smallEtaleTopology S) (AddCommGrpCat.extendScalarsAdj Λ)).unit.app
        (muEtale S (ringChar Λ)) :=
  (rfl)

/-- **`Λ(1)` vanishes in characteristic `p` when `n` is a power of `p`.** On a reduced scheme on
which the prime `p` vanishes, `μ_{p^j}` is zero, and so is `Λ(1)` for `ringChar Λ = p ^ j`; the
theorems above, which need `n` invertible, do not apply. -/
theorem isZero_etaleTateTwistOne_of_natCast_eq_zero [IsReduced S] (p j : ℕ) [Fact p.Prime]
    (hp : (p : Γ(S, ⊤)) = 0) (hΛ : ringChar Λ = p ^ j) : IsZero (etaleTateTwistOne S Λ) := by
  rw [etaleTateTwistOne_def, hΛ]
  exact Functor.map_isZero _ (isZero_muEtale_prime_pow_of_natCast_eq_zero S p j hp)

end Degenerate

end AlgebraicGeometry.Scheme
