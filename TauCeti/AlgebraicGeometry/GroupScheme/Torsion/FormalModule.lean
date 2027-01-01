/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.FormalGroup
public import TauCeti.RingTheory.FormalGroup.Module.Torsion.Hopf

/-!
# The torsion group schemes of a formal module

Let `ρ` be a formal `O`-module on a formal group law `F` over a complete local `O`-algebra `R`, and
let `a ∈ O` act by an isogeny. The `a`-torsion of `ρ` is the kernel of the action series `[a]`, a
finite locally free commutative group scheme `F[a] = Spec (R⟦X⟧ ⧸ ([a]))` over `Spec R`
(`TauCeti.FormalModule.torsionGroupScheme`). The monoid `O ⧸ (a)` acts on it. On the coordinate
Hopf algebras this action is additive, and zero acts trivially
(`TauCeti.FormalModule.toConv_torsionAction_add`,
`TauCeti.FormalModule.toConv_torsionAction_zero`).

There are homomorphisms between these group schemes whenever the scalars of both torsion levels act
by isogenies on their formal modules: the inclusion `F[a] → F[b]` for `a ∣ b`, if `b` also acts by
an isogeny; multiplication by `b` from `F[a b]` to `F[a]`, if `a b` also acts by an isogeny; and the
restriction `F[a] → G[a]` of a homomorphism of formal modules, if `a` also acts by an isogeny
on `G`.

If `O` is a discrete valuation ring with uniformizer `π` and residue field of cardinality
`q`, and `ρ` has height `h`, then `F[π ^ m]` has rank `q ^ (h m)`
(`TauCeti.FormalModule.finrank_torsionGroupScheme_pow`).

## Main definitions

* `TauCeti.FormalModule.torsionGroupScheme`: the `a`-torsion of a formal module.
* `TauCeti.FormalModule.torsionInclusion`, `TauCeti.FormalModule.torsionMul`,
  `TauCeti.FormalModule.Hom.torsionMap`: the homomorphisms between torsion group schemes.
* `TauCeti.FormalModule.torsionGroupSchemeAction`: the action of `O ⧸ (a)` on the `a`-torsion.

## Main results

* `TauCeti.FormalModule.finrank_torsionGroupScheme_pow`: the rank of the `π ^ m`-torsion.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer (1967), 158–183, §2.2.
* E. Viehmann and K. Ziegler, *Formal moduli of formal `O_K`-modules*, Astérisque 312 (2007),
  57–66, Definition 2.2 and the discussion of height, pp. 60–61.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Opposite

universe u v

namespace TauCeti

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  {F G : FormalGroup R}

namespace FormalModule

variable {O : Type v} [CommRing O] [Algebra O R] (ρ : FormalModule O F)

/-- The `a`-torsion `F[a] = Spec (R⟦X⟧ ⧸ ([a]))` of a formal module over a complete local ring `R`,
for a scalar `a` acting by an isogeny: a finite locally free commutative group scheme over `Spec R`.
For a formal module of finite height over a discrete valuation ring this applies to every
nonzero `a`, by `TauCeti.FormalModule.isIsogeny_act`. -/
abbrev torsionGroupScheme (a : O) [(ρ.act a).IsIsogeny] :
    FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) :=
  haveI := ρ.isComm
  (ρ.act a).kernelGroupScheme

/-- **The torsion group scheme of a formal module of height `h`** has rank `q ^ (h m)` at level
`π ^ m`, where `q` is the residue cardinality of `O`. -/
theorem finrank_torsionGroupScheme_pow [IsDomain O] [IsDiscreteValuationRing O] {π : O}
    (hπ : Irreducible π) {h : ℕ} (hρ : ρ.height = h) (m : ℕ) (x : PrimeSpectrum R) :
    letI := ρ.isIsogeny_act (hρ ▸ ENat.natCast_ne_top h) (pow_ne_zero m hπ.ne_zero)
    (ρ.torsionGroupScheme (π ^ m)).obj.obj.X.hom.finrank x =
      Nat.card (ResidueField O) ^ (h * m) := by
  have := ρ.isComm
  have := ρ.isIsogeny_act (hρ ▸ ENat.natCast_ne_top h) (pow_ne_zero m hπ.ne_zero)
  refine ((ρ.act (π ^ m)).finrank_kernelGroupScheme x).trans ?_
  rw [ρ.order_map_residue_act_pow hπ hρ m, ENat.toNat_natCast]

/-- For `a ∣ b`, the inclusion `F[a] → F[b]` of torsion group schemes. -/
def torsionInclusion {a b : O} [(ρ.act a).IsIsogeny] [(ρ.act b).IsIsogeny] (h : a ∣ b) :
    ρ.torsionGroupScheme a ⟶ ρ.torsionGroupScheme b :=
  haveI := ρ.isComm
  FormalGroupHom.kernelGroupSchemeMap (TorsionAlgebra.factorBialgHom ρ h)

theorem torsionInclusion_def {a b : O} [(ρ.act a).IsIsogeny] [(ρ.act b).IsIsogeny] (h : a ∣ b) :
    letI := ρ.isComm
    ρ.torsionInclusion h =
      FormalGroupHom.kernelGroupSchemeMap (TorsionAlgebra.factorBialgHom ρ h) := (rfl)

@[simp]
theorem torsionInclusion_refl (a : O) [(ρ.act a).IsIsogeny] :
    ρ.torsionInclusion (dvd_refl a) = 𝟙 _ := by
  have := ρ.isComm
  refine Eq.trans ?_ (FormalGroupHom.kernelGroupSchemeMap_id (ρ.act a))
  exact congrArg _ <| BialgHom.coe_toAlgHom_injective <| by simp

@[reassoc (attr := simp)]
theorem torsionInclusion_comp {a b c : O} [(ρ.act a).IsIsogeny] [(ρ.act b).IsIsogeny]
    [(ρ.act c).IsIsogeny] (hab : a ∣ b) (hbc : b ∣ c) :
    ρ.torsionInclusion hab ≫ ρ.torsionInclusion hbc = ρ.torsionInclusion (hab.trans hbc) := by
  have := ρ.isComm
  refine (FormalGroupHom.kernelGroupSchemeMap_comp _ _).trans ?_
  exact congrArg _ <| BialgHom.coe_toAlgHom_injective <| by simp

/-- Multiplication by `b` as a homomorphism `F[a b] → F[a]` of torsion group schemes. -/
def torsionMul (a b : O) [(ρ.act a).IsIsogeny] [(ρ.act (a * b)).IsIsogeny] :
    ρ.torsionGroupScheme (a * b) ⟶ ρ.torsionGroupScheme a :=
  haveI := ρ.isComm
  FormalGroupHom.kernelGroupSchemeMap (TorsionAlgebra.actMapBialgHom ρ a b)

theorem torsionMul_def (a b : O) [(ρ.act a).IsIsogeny] [(ρ.act (a * b)).IsIsogeny] :
    letI := ρ.isComm
    ρ.torsionMul a b =
      FormalGroupHom.kernelGroupSchemeMap (TorsionAlgebra.actMapBialgHom ρ a b) := (rfl)

/-- The multiplicative action of `O ⧸ (a)` on the `a`-torsion `F[a]` by endomorphisms of group
schemes: the class of `b` acts by multiplication by `b`, which on the coordinate ring
`R⟦X⟧ ⧸ ([a])` is `X ↦ [b](X)`. -/
def torsionGroupSchemeAction (a : O) [(ρ.act a).IsIsogeny] :
    O ⧸ Ideal.span {a} →* End (ρ.torsionGroupScheme a) where
  toFun x :=
    haveI := ρ.isComm
    .of (X := ρ.torsionGroupScheme a) (FormalGroupHom.kernelGroupSchemeMap (ρ.torsionAction a x))
  map_one' := by
    have := ρ.isComm
    rw [map_one]
    exact End.ext (FormalGroupHom.kernelGroupSchemeMap_id (ρ.act a))
  map_mul' x y := by
    have := ρ.isComm
    rw [mul_comm, map_mul]
    exact End.ext (FormalGroupHom.kernelGroupSchemeMap_comp _ _).symm

namespace Hom

variable {ρ} {τ : FormalModule O G} {H : FormalGroup R} {υ : FormalModule O H}

/-- A homomorphism `f : F → G` of formal modules restricts to a homomorphism `F[a] → G[a]` of
torsion group schemes. -/
def torsionMap (f : ρ.Hom τ) (a : O) [(ρ.act a).IsIsogeny] [(τ.act a).IsIsogeny] :
    ρ.torsionGroupScheme a ⟶ τ.torsionGroupScheme a :=
  haveI := ρ.isComm
  haveI := τ.isComm
  FormalGroupHom.kernelGroupSchemeMap (f.torsionBialgHom a)

theorem torsionMap_def (f : ρ.Hom τ) (a : O) [(ρ.act a).IsIsogeny] [(τ.act a).IsIsogeny] :
    letI := ρ.isComm
    letI := τ.isComm
    f.torsionMap a = FormalGroupHom.kernelGroupSchemeMap (f.torsionBialgHom a) := (rfl)

@[simp]
theorem torsionMap_id (a : O) [(ρ.act a).IsIsogeny] : (Hom.id ρ).torsionMap a = 𝟙 _ := by
  have := ρ.isComm
  rw [torsionMap, torsionBialgHom_id]
  exact FormalGroupHom.kernelGroupSchemeMap_id (ρ.act a)

/-- Torsion group schemes are functorial. -/
@[reassoc]
theorem torsionMap_comp (g : τ.Hom υ) (f : ρ.Hom τ) (a : O) [(ρ.act a).IsIsogeny]
    [(τ.act a).IsIsogeny] [(υ.act a).IsIsogeny] :
    (g.comp f).torsionMap a = f.torsionMap a ≫ g.torsionMap a := by
  have := ρ.isComm
  have := τ.isComm
  have := υ.isComm
  rw [torsionMap, torsionBialgHom_comp]
  exact (FormalGroupHom.kernelGroupSchemeMap_comp _ _).symm

/-- The maps induced on torsion by a homomorphism commute with the inclusions `F[a] → F[b]`. -/
@[reassoc]
theorem torsionMap_comp_torsionInclusion (f : ρ.Hom τ) {a b : O} (h : a ∣ b)
    [(ρ.act a).IsIsogeny] [(τ.act a).IsIsogeny] [(ρ.act b).IsIsogeny] [(τ.act b).IsIsogeny] :
    f.torsionMap a ≫ τ.torsionInclusion h = ρ.torsionInclusion h ≫ f.torsionMap b := by
  have := ρ.isComm
  have := τ.isComm
  refine (FormalGroupHom.kernelGroupSchemeMap_comp _ _).trans <| Eq.trans (congrArg _ ?_)
    (FormalGroupHom.kernelGroupSchemeMap_comp _ _).symm
  exact BialgHom.coe_toAlgHom_injective <| by simpa using f.torsionAlgebraMap_comp_factor h

/-- The maps induced on torsion by a homomorphism commute with multiplication by `b` from `F[a b]`
to `F[a]`. -/
@[reassoc]
theorem torsionMap_comp_torsionMul (f : ρ.Hom τ) (a b : O) [(ρ.act a).IsIsogeny]
    [(τ.act a).IsIsogeny] [(ρ.act (a * b)).IsIsogeny] [(τ.act (a * b)).IsIsogeny] :
    f.torsionMap (a * b) ≫ τ.torsionMul a b = ρ.torsionMul a b ≫ f.torsionMap a := by
  have := ρ.isComm
  have := τ.isComm
  refine (FormalGroupHom.kernelGroupSchemeMap_comp _ _).trans <| Eq.trans (congrArg _ ?_)
    (FormalGroupHom.kernelGroupSchemeMap_comp _ _).symm
  exact BialgHom.coe_toAlgHom_injective <| by simpa using f.torsionAlgebraMap_comp_actMap a b

end Hom

/-- The action of the class of `b` on `F[a]` is the restriction of the endomorphism `[b]`. -/
@[simp]
theorem torsionGroupSchemeAction_mk (a : O) [(ρ.act a).IsIsogeny] (b : O) :
    (ρ.torsionGroupSchemeAction a (Ideal.Quotient.mk _ b)).asHom = (ρ.actHom b).torsionMap a :=
  haveI := ρ.isComm
  congrArg FormalGroupHom.kernelGroupSchemeMap (ρ.torsionAction_mk a b)

end FormalModule

end TauCeti
