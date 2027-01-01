/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Glue
public import TauCeti.AlgebraicGeometry.ModularCurve.Normal
public import TauCeti.AlgebraicGeometry.ModularCurve.YFull
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Normal

/-!
# Coarse moduli schemes of normal moduli problems are normal

Let `𝒫` be a relatively representable moduli problem over `Ell/B` which is affine over `Ell/B`.
Katz and Mazur (KM 8.1.2) prove that if `𝒫` is normal, then so is its coarse moduli scheme `M(𝒫)`
(`TauCeti.AlgebraicGeometry.CoarseModuliData.isNormalScheme_M`). Here `𝒫` is normal in the sense of
`TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.IsNormal`: the simultaneous moduli schemes
`𝕄(𝒫, δ)` are normal for the rigidifiers `δ` which are representable and étale over `Ell/B`.

Where a rigidifier `δ` with an action of a finite group `G`, transitive on geometric points, is
étale and surjective over `Ell/B`, the coarse moduli scheme is the quotient `𝕄(𝒫, δ)/G`
(`TauCeti.AlgebraicGeometry.ModuliProblem.isCoarseAtlas_projection`), and a quotient of a normal
scheme by a finite group is normal. Every coarse moduli scheme of `𝒫` is isomorphic to this one.
Where some `N ≥ 3` is invertible on `B`, the naive problem `[Γ(N)]` with the action of `GL₂(ℤ/N)`
is such a rigidifier, and `𝕄(𝒫, [Γ(N)])` is the representing scheme of `𝒫` over `Y_full(N)`.

Over an arbitrary base `B`, the coarse moduli scheme is glued from coarse moduli schemes over
`B[1/3]` and `B[1/4]`
(`TauCeti.AlgebraicGeometry.ModuliProblem.exists_isPullback_basicOpen_three_four`). Over `B[1/N]`,
the rigidifier `[Γ(N)]` is represented by `Y_full(N)` over `B[1/N]`, which also represents `[Γ(N)]`
over `Ell/B` (`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveRepresentableByOfBasicOpen`).
This problem is étale over `Ell/B`, though not surjective unless `N` is invertible on `B`, so the
normality of `𝒫` over `Ell/B` applies to it directly, without restricting `𝒫` to `B[1/N]`.

## Main results

* `TauCeti.AlgebraicGeometry.CoarseModuliData.isNormalScheme_M_of_actsTransitivelyOnGeometricPoints`
  : the coarse moduli scheme is normal if `𝕄(𝒫, δ)` is, for a rigidifier `δ` as above.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isNormalScheme_M_of_natCast_ne_zero`: where some
  `N ≥ 3` is invertible on `B`, the coarse moduli scheme is normal if `𝕄(𝒫, [Γ(N)])` is.
* `TauCeti.AlgebraicGeometry.CoarseModuliData.isNormalScheme_M`: **KM 8.1.2**, the coarse moduli
  scheme of a normal problem is normal.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 8.1.2.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry.CoarseModuliData

open ModuliProblem InvariantQuotient

variable {B : Scheme.{u}} {P : ModuliProblem B} (C : CoarseModuliData P) (D : P.RelRepData)
  (hD : D.HasProperty @IsAffineHom)

include hD

/-- **Normality of the coarse moduli scheme, from one rigidifier.** Let `δ` be a problem
represented by an elliptic curve `U` over an affine `B`-scheme, étale and surjective over `Ell/B`,
with an action of a finite group `G` transitive on geometric points. If the representing scheme
`𝕄(𝒫, δ) = 𝒫_U` is normal, then every coarse moduli scheme of `𝒫` is normal. -/
theorem isNormalScheme_M_of_actsTransitivelyOnGeometricPoints {Q : ModuliProblem B} {G : Type v}
    [Group G] [Finite G] {ρ : G →* Aut Q} (DQ : Q.RelRepData) (he : DQ.HasProperty @Etale)
    (hs : DQ.HasProperty @Surjective) (hρ : ActsTransitivelyOnGeometricPoints ρ) {U : EllObj B}
    (RQ : Q.RepresentableBy U) [IsAffineHom U.structureMap] [IsNormalScheme (D.rep U).left] :
    IsNormalScheme C.M := by
  let R := D.tensorRepresentableBy RQ
  have := isAffineHom_baseChangeFunctor_obj_rep_structureMap D hD U
  let C₀ := (isCoarseAtlas_projection R DQ he hs hρ (hasInvariantAffineCover_of_isAffineHom _
    (simultaneousBaseAction_asIso_hom_comp_structureMap R ρ))).coarseModuliData
  -- the base of `U.baseChangeFunctor.obj T` is `T.left`, by definition of `baseChangeFunctor`
  have : IsNormalScheme (U.baseChangeFunctor.obj (D.rep U)).base :=
    inferInstanceAs (IsNormalScheme (D.rep U).left)
  -- the scheme of `C₀` is the quotient, by `IsCoarseAtlas.coarseModuliData_M`
  have : IsNormalScheme C₀.M :=
    inferInstanceAs (IsNormalScheme (quotient (simultaneousBaseAction R ρ)))
  exact .of_isOpenImmersion (C.mapIso C₀ (Iso.refl P)).hom

/-- **Normality of the coarse moduli scheme where some `N ≥ 3` is invertible.** If `N ≥ 3` is
invertible on `B` and the representing scheme `𝕄(𝒫, [Γ(N)])` of `𝒫` over `Y_full(N)` is normal,
then every coarse moduli scheme of `𝒫` is normal. -/
theorem isNormalScheme_M_of_natCast_ne_zero {N : ℕ} (h3 : 3 ≤ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0)
    [IsNormalScheme (D.rep (EllObj.yFull B N h3)).left] : IsNormalScheme C.M :=
  have : NeZero N := ⟨by omega⟩
  have : Finite (GL (Fin 2) (ZMod N))ᵐᵒᵖ :=
    have : Finite (GL (Fin 2) (ZMod N)) :=
      inferInstanceAs (Finite (Matrix (Fin 2) (Fin 2) (ZMod N))ˣ)
    .of_equiv _ MulOpposite.opEquiv
  C.isNormalScheme_M_of_actsTransitivelyOnGeometricPoints D hD (gammaNaiveRelRepData (N := N))
    hasProperty_etale_gammaNaiveRelRepData (hasProperty_surjective_gammaNaiveRelRepData hN)
    actsTransitivelyOnGeometricPoints_gammaNaiveAction (gammaNaiveRepresentableBy B h3)

omit hD in
/-- Over `B[1/N]`, for `N ≥ 3`, the simultaneous moduli scheme `𝕄(𝒫, [Γ(N)])` of the restriction
of a normal problem `𝒫` is normal: it is `𝕄(𝒫, δ)` for the rigidifier `δ = [Γ(N)]` over `Ell/B`,
which is represented by `Y_full(N)` over `B[1/N]` and is étale over `Ell/B`. -/
private theorem isNormalScheme_rep_restrict_yFull (hn : D.IsNormal) {N : ℕ} (h3 : 3 ≤ N) :
    IsNormalScheme ((D.restrict (B.basicOpen (N : Γ(B, ⊤))).ι).rep
      (EllObj.yFull (B.basicOpen (N : Γ(B, ⊤))) N h3)).left :=
  have : NeZero N := ⟨by omega⟩
  D.isNormal_def.mp hn (gammaNaiveRepresentableByOfBasicOpen (gammaNaiveRepresentableBy _ h3))
    (gammaNaiveRelRepData (N := N)) hasProperty_etale_gammaNaiveRelRepData

/-- **Coarse moduli schemes of normal problems are normal** (Katz–Mazur 8.1.2). Let `𝒫` be a
relatively representable moduli problem over `Ell/B` which is affine over `Ell/B`. If `𝒫` is normal,
then every coarse moduli scheme of `𝒫` is a normal scheme. Nothing is assumed about `B`. -/
theorem isNormalScheme_M (hn : D.IsNormal) : IsNormalScheme C.M := by
  obtain ⟨C', C₁, C₂, ι₁, ι₂, -, e₁, e₂, -⟩ := exists_isPullback_basicOpen_three_four D hD
  have := isNormalScheme_rep_restrict_yFull D hn (N := 3) le_rfl
  have := isNormalScheme_rep_restrict_yFull D hn (N := 4) (Nat.le_succ 3)
  have := C₁.isNormalScheme_M_of_natCast_ne_zero _ (hD.restrict _) le_rfl
    B.natCast_residueField_basicOpen_natCast_ne_zero
  have := C₂.isNormalScheme_M_of_natCast_ne_zero _ (hD.restrict _) (N := 4) (Nat.le_succ 3)
    B.natCast_residueField_basicOpen_natCast_ne_zero
  have : IsOpenImmersion ι₁ := MorphismProperty.of_isPullback e₁.flip inferInstance
  have : IsOpenImmersion ι₂ := MorphismProperty.of_isPullback e₂.flip inferInstance
  have : IsNormalScheme C'.M := .of_forall_exists_isOpenImmersion fun x ↦ by
    have hx : C'.structureMap x ∈ B.basicOpen ((3 : ℕ) : Γ(B, ⊤)) ⊔
        B.basicOpen ((4 : ℕ) : Γ(B, ⊤)) := by
      rw [B.basicOpen_natCast_sup_basicOpen_natCast_eq_top (by norm_num)]
      trivial
    rcases hx with hx | hx
    · refine ⟨_, ι₁, inferInstance, inferInstance, ?_⟩
      rw [Scheme.Pullback.range_fst_of_isPullback e₁, Scheme.Opens.range_ι]
      exact hx
    · refine ⟨_, ι₂, inferInstance, inferInstance, ?_⟩
      rw [Scheme.Pullback.range_fst_of_isPullback e₂, Scheme.Opens.range_ι]
      exact hx
  exact .of_isOpenImmersion (C.mapIso C' (Iso.refl P)).hom

end TauCeti.AlgebraicGeometry.CoarseModuliData
