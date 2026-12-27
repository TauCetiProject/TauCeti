/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.One

/-!
# The moduli problem `[Γ₀(N)]`

Following Katz and Mazur, a `[Γ₀(N)]`-structure on an elliptic curve `E` over a scheme `S` is a
cyclic subgroup of `E` of order `N`: a finite locally free subgroup scheme of rank `N` which,
fppf-locally on `S`, is the divisor `[P] + [2P] + ⋯ + [NP]` of a point `P` of exact order `N`
(`EllipticCurveGeom.IsCyclicSubgroup`). Like `[Γ₁(N)]`, this is meaningful over every base,
including bases on which `N` is not invertible.

An arrow `(E'/S') ⟶ (E/S)` of `Ell/B` exhibits `E'` as the base change of `E`, and the inverse
image of a cyclic subgroup of `E` along it is a cyclic subgroup of `E'` of the same order
(`EllipticCurveGeom.IsCyclicSubgroup.comap`). Inverse images of ideal sheaves are functorial, so
the `[Γ₀(N)]`-structures form a moduli problem over `Ell/B` (`ModuliProblem.gammaZero`).

A point `P` of exact order `N` generates the cyclic subgroup `⟨P⟩ = [P] + ⋯ + [NP]`, and this
construction commutes with base change. It is therefore a morphism of moduli problems
`[Γ₁(N)] ⟶ [Γ₀(N)]`, `(E, P) ↦ (E, ⟨P⟩)` (`ModuliProblem.gammaOneToGammaZero`).

Multiplying `P` by a unit modulo `N` leaves the generated subgroup unchanged, so this morphism
is invariant under the diamond operators on `[Γ₁(N)]`.

For `N = 1` the only cyclic subgroup of order one is the zero section
(`EllipticCurveGeom.isCyclicSubgroup_one_iff`), so `[Γ₀(1)]` is the trivial moduli problem
(`ModuliProblem.gammaZeroOneIso`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZero B N`: the moduli problem `[Γ₀(N)]` over
  `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroEquiv`: the `[Γ₀(N)]`-structures on an
  object `(E/S)` of `Ell/B` are the ideal sheaves on `E` cutting out cyclic subgroups of order
  `N`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneToGammaZero`: the morphism `[Γ₁(N)] ⟶ [Γ₀(N)]`
  sending a point of exact order `N` to the cyclic subgroup it generates.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroOneIso`: `[Γ₀(1)]` is the trivial moduli
  problem.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroEquiv_map`: the pull-back of a
  `[Γ₀(N)]`-structure along an arrow of `Ell/B` is the inverse image of its ideal sheaf.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroEquiv_gammaOneToGammaZero_app`: the image of
  a `[Γ₁(N)]`-structure `P` in `[Γ₀(N)]` is the divisor `[P] + ⋯ + [NP]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneDiamondHom_gammaOneToGammaZero`: forgetting
  the generator is invariant under diamonds, also on each object
  (`gammaOneDiamondHom_app_gammaOneToGammaZero_app`).
* `TauCeti.AlgebraicGeometry.ModuliProblem.exists_cover_gammaOneToGammaZero`: every
  `[Γ₀(N)]`-structure lifts to a `[Γ₁(N)]`-structure fppf-locally on the base. In terms of covering
  sieves this is `exists_mem_fppfTopology_gammaOneToGammaZero`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.4 (the moduli problem
  `[Γ₀(N)]`) and Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}}

namespace ModuliProblem

variable (B) (N : ℕ)

/-- **The moduli problem `[Γ₀(N)]`** over `Ell/B` (Katz–Mazur, §3.4). A `[Γ₀(N)]`-structure on an
object `(E/S)` of `Ell/B` is a cyclic subgroup of `E` of order `N`, recorded by its ideal sheaf
(`gammaZeroEquiv`), and it pulls back along an arrow of `Ell/B` by inverse image
(`gammaZeroEquiv_map`). -/
noncomputable def gammaZero : ModuliProblem B where
  obj X := ULift.{u + 1}
    {I : X.unop.curve.carrier.IdealSheafData // X.unop.curve.IsCyclicSubgroup I N}
  map φ := TypeCat.ofHom fun I ↦
    ⟨⟨I.down.val.comap φ.unop.total, I.down.property.comap φ.unop.isPullback φ.unop.zero_total⟩⟩
  map_id X := by
    ext I : 5
    exact Scheme.IdealSheafData.comap_id _
  map_comp φ ψ := by
    ext I : 5
    exact Scheme.IdealSheafData.comap_comp _ _ _

variable {B N}

/-- The `[Γ₀(N)]`-structures on an object `(E/S)` of `Ell/B` are the ideal sheaves on `E`
cutting out cyclic subgroups of order `N`. -/
noncomputable def gammaZeroEquiv (X : EllObj B) :
    (gammaZero B N).obj (op X) ≃
      {I : X.curve.carrier.IdealSheafData // X.curve.IsCyclicSubgroup I N} :=
  Equiv.ulift

/-- The pull-back of a `[Γ₀(N)]`-structure along an arrow `φ` of `Ell/B` is the inverse image of
its ideal sheaf along the morphism of total spaces of `φ`. -/
@[simp]
theorem gammaZeroEquiv_map {X Y : EllObj B} (φ : X ⟶ Y) (α : (gammaZero B N).obj (op Y)) :
    (gammaZeroEquiv X ((gammaZero B N).map φ.op α)).val = (gammaZeroEquiv Y α).val.comap φ.total :=
  (rfl)

/-- Two morphisms into `[Γ₀(N)]` agree if they give the same ideal sheaf on every object. -/
@[ext]
theorem gammaZero_hom_ext {P : ModuliProblem B} {f g : P ⟶ gammaZero B N}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)),
      (gammaZeroEquiv X (f.app (op X) α)).val = (gammaZeroEquiv X (g.app (op X) α)).val) :
    f = g := by
  ext ⟨X⟩ α
  exact (gammaZeroEquiv X).injective (Subtype.ext (h X α))

variable (B N) in
/-- **The cyclic subgroup generated by a point of exact order `N`**, as a morphism of moduli
problems `[Γ₁(N)] ⟶ [Γ₀(N)]`: it sends a point `P` of exact order `N` on `E` to the cyclic
subgroup `⟨P⟩ = [P] + ⋯ + [NP]` (`gammaZeroEquiv_gammaOneToGammaZero_app`). -/
noncomputable def gammaOneToGammaZero : gammaOne B N ⟶ gammaZero B N where
  app X := TypeCat.ofHom fun P ↦ (gammaZeroEquiv X.unop).symm
    ⟨X.unop.curve.multiplesDivisor (gammaOneEquiv X.unop P).val N,
      (gammaOneEquiv X.unop P).property.isCyclicSubgroup_multiplesDivisor⟩
  naturality X Y φ := by
    ext P : 3
    -- Both sides are divisors `[Q] + ⋯ + [NQ]`: on the left `Q` is the pull-back of `P`, on the
    -- right the divisor of `P` is pulled back, and `multiplesDivisor_pointsPullback` equates them.
    have h := gammaOneEquiv_map (N := N) φ.unop P
    rw [Quiver.Hom.op_unop] at h
    exact (gammaZeroEquiv _).injective <| Subtype.ext <|
      (congrArg (fun Q ↦ Y.unop.curve.multiplesDivisor Q N) h).trans
        (EllipticCurveGeom.multiplesDivisor_pointsPullback φ.unop.isPullback φ.unop.zero_total _ N)

/-- The image of a `[Γ₁(N)]`-structure `P` under `gammaOneToGammaZero` is the divisor
`[P] + ⋯ + [NP]`. -/
@[simp]
theorem gammaZeroEquiv_gammaOneToGammaZero_app (X : EllObj B) (P : (gammaOne B N).obj (op X)) :
    (gammaZeroEquiv X ((gammaOneToGammaZero B N).app (op X) P)).val =
      X.curve.multiplesDivisor (gammaOneEquiv X P).val N :=
  (rfl)

/-- Every cyclic subgroup is fppf-locally generated by a point of exact order `N`. The local
generators live on the chosen base changes of the original curve. -/
theorem exists_cover_gammaOneToGammaZero {X : EllObj B} (a : (gammaZero B N).obj (op X)) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage X.base, ∀ i,
      ∃ P : (gammaOne B N).obj (op (X.baseChangeFunctor.obj (Over.mk (𝒰.f i)))),
        (gammaOneToGammaZero B N).app _ P =
          (gammaZero B N).map (X.baseChangeFunctorHom (Over.mk (𝒰.f i))).op a := by
  obtain ⟨𝒰, h𝒰⟩ := (gammaZeroEquiv X a).property.exists_cover
  refine ⟨𝒰, fun i ↦ ?_⟩
  obtain ⟨E, g, hg, h₀, P, hP, hI⟩ := h𝒰 i
  let Y : EllObj B := ⟨𝒰.X i, 𝒰.f i ≫ X.structureMap, E⟩
  let p : Y ⟶ X := ⟨𝒰.f i, rfl, g, hg, h₀⟩
  let b := (gammaOneEquiv Y).symm ⟨P, hP⟩
  have hb : (gammaOneToGammaZero B N).app _ b = (gammaZero B N).map p.op a := by
    apply (gammaZeroEquiv Y).injective
    apply Subtype.ext
    rw [gammaZeroEquiv_gammaOneToGammaZero_app, gammaZeroEquiv_map]
    simpa only [b, Equiv.apply_symm_apply] using hI.symm
  refine ⟨(gammaOne B N).map (EllObj.isoBaseChange p).inv.op b, ?_⟩
  rw [NatTrans.naturality_apply, hb, ← Functor.map_comp_apply, ← op_comp,
    EllObj.isoBaseChange_inv_comp]

/-- Every cyclic subgroup is generated by a point of exact order `N` after pull-back along any arrow
of `Ell/B` whose morphism of bases belongs to a suitable fppf covering sieve. This is
`exists_cover_gammaOneToGammaZero` in terms of sieves. -/
theorem exists_mem_fppfTopology_gammaOneToGammaZero {X : EllObj B}
    (a : (gammaZero B N).obj (op X)) :
    ∃ R ∈ Scheme.fppfTopology X.base, ∀ ⦃Y : EllObj B⦄ (f : Y ⟶ X), R f.base →
      ∃ P : (gammaOne B N).obj (op Y),
        (gammaOneToGammaZero B N).app _ P = (gammaZero B N).map f.op a := by
  obtain ⟨𝒰, h𝒰⟩ := exists_cover_gammaOneToGammaZero a
  refine ⟨Sieve.ofArrows _ 𝒰.f, Precoverage.generate_mem_toGrothendieck 𝒰.mem₀, fun Y f hf ↦ ?_⟩
  obtain ⟨i, k, hk⟩ := Sieve.ofArrows.exists hf
  obtain ⟨P, hP⟩ := h𝒰 i
  let l := EllObj.Hom.lift (X.baseChangeFunctorHom (Over.mk (𝒰.f i))) f k
    (by rw [EllObj.baseChangeFunctorHom_base]; exact hk.symm)
  have hl : l ≫ X.baseChangeFunctorHom (Over.mk (𝒰.f i)) = f := EllObj.Hom.lift_comp ..
  refine ⟨(gammaOne B N).map l.op P, ?_⟩
  rw [NatTrans.naturality_apply, hP, ← Functor.map_comp_apply, ← op_comp, hl]

/-- Forgetting the generator is invariant under the diamond operators:
`P` and `aP` generate the same cyclic subgroup. -/
@[reassoc (attr := simp)]
theorem gammaOneDiamondHom_gammaOneToGammaZero (a : (ZMod N)ˣ) :
    gammaOneDiamondHom a ≫ gammaOneToGammaZero B N = gammaOneToGammaZero B N := by
  refine gammaZero_hom_ext fun X α ↦ ?_
  simp only [NatTrans.comp_app, comp_apply,
    gammaZeroEquiv_gammaOneToGammaZero_app, gammaOneEquiv_gammaOneDiamondHom_app]
  exact EllipticCurveGeom.multiplesDivisor_zpow (gammaOneEquiv X α).property.pow_eq_one (by simp)

/-- On each object, forgetting the generator after applying `⟨a⟩` gives the same subgroup. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem gammaOneDiamondHom_app_gammaOneToGammaZero_app (a : (ZMod N)ˣ) (Y : (EllObj B)ᵒᵖ) :
    (gammaOneDiamondHom a).app Y ≫ (gammaOneToGammaZero B N).app Y =
      (gammaOneToGammaZero B N).app Y := by
  rw [← NatTrans.comp_app, gammaOneDiamondHom_gammaOneToGammaZero]

/-- An elliptic curve over a base scheme has exactly one level-one cyclic subgroup. -/
noncomputable instance (X : (EllObj B)ᵒᵖ) : Unique ((gammaZero B 1).obj X) where
  default := (gammaZeroEquiv X.unop).symm ⟨_, EllipticCurveGeom.isCyclicSubgroup_one_iff.mpr rfl⟩
  uniq α := (gammaZeroEquiv X.unop).injective <| Subtype.ext <| by
    simpa using EllipticCurveGeom.isCyclicSubgroup_one_iff.mp (gammaZeroEquiv X.unop α).property

/-- The moduli problem of a cyclic subgroup of order one is the trivial moduli problem. -/
noncomputable def gammaZeroOneIso (B : Scheme.{u}) : gammaZero B 1 ≅ 𝟙_ (ModuliProblem B) :=
  isoTensorUnitOfUnique _

end ModuliProblem

end TauCeti.AlgebraicGeometry
