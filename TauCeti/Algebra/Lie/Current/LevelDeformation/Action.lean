/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.DividedDifference
public import TauCeti.Algebra.Lie.Current.LevelDeformation.Basic
public import TauCeti.Algebra.Lie.Derivation.InnerCorrection

/-!
# Group actions on the deformation in the level

Let `ĝ = L((t)) ⊕ R K` be the residue central extension of an invariant symmetric form `Φ`, and let
`A_ℏ` be the deformation of the completed enveloping algebra `Û_a` in the level
(`TauCeti.CurrentAlgebra.LevelDeformation`), the completion of `U(ĝ)` along the left ideals
`J_n + ℏⁿ U(ĝ)` for `ℏ = ι K - a`. This file extends group actions from `U(ĝ)` to `A_ℏ`, and
describes their first-order term in `ℏ`.

**The action.** Let a group `G` act on `U(ĝ)` by algebra automorphisms which fix `ι K` and are
continuous for the left ideals `J_n`. Then `G` acts on `A_ℏ` by algebra automorphisms and
homeomorphisms which fix `ℏ` (`TauCeti.CurrentAlgebra.levelDeformationAutHom`). The action of an
element is the unique continuous algebra endomorphism which fixes `ℏ` and has the given values on
the currents (`TauCeti.CurrentAlgebra.eq_levelDeformationAutHom`), and the specialization
`A_ℏ → Û_a` at `ℏ = 0` intertwines it with the action on `Û_a` which it induces
(`TauCeti.CurrentAlgebra.levelSpecialization_levelDeformationAutHom`).

**The first-order term.** If `L` and the modules of currents of order at least `n` are free, for
instance over a field, `ℏ` is regular and generates the kernel of the specialization. So for an
algebra endomorphism `α` of `A_ℏ` and a lift `x` in `A_ℏ` of an element of `Û_a` which `α` does not
move modulo `ℏ`, the class `(α x - x) / ℏ mod ℏ` in `Û_a` is defined. It is
`TauCeti.CurrentAlgebra.levelDividedDifference`, an instance of `AlgHom.dividedDifference`, and it
is continuous in `x` for continuous `α`
(`TauCeti.CurrentAlgebra.continuous_levelDividedDifference`).

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §8.1.4, for the deformation of the completed enveloping algebra at the critical level.
-/

public section

noncomputable section

open LieAlgebra TauCeti.UniversalEnvelopingAlgebra Topology
open LieAlgebra.ofTwoCocycle (centralElement centralElement_mem_center
  ofProd_eq_add_smul_centralElement)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

section Action

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} (a : R)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "E" => ofTwoCocycle c
local notation "UE" => UniversalEnvelopingAlgebra R E
local notation "ιE" => UniversalEnvelopingAlgebra.ι R (L := E)
local notation "ℏ" => ιE (centralElement c) - algebraMap R UE a

variable {G : Type*} [Group G]
  (ρ : G →* (UniversalEnvelopingAlgebra R (ofTwoCocycle (twoCocycleOfBilinear R L Φ hΦ hΦs)) ≃ₐ[R]
    UniversalEnvelopingAlgebra R (ofTwoCocycle (twoCocycleOfBilinear R L Φ hΦ hΦs))))
  (hK : ∀ g, ρ g (UniversalEnvelopingAlgebra.ι R (centralElement
    (twoCocycleOfBilinear R L Φ hΦ hΦs))) = UniversalEnvelopingAlgebra.ι R (centralElement _))
  (hρ : ∀ g (n : ℕ), ∃ m : ℕ, ∀ u ∈ orderSubmodule R L m,
    ρ g (UniversalEnvelopingAlgebra.ι R (ofProd (twoCocycleOfBilinear R L Φ hΦ hΦs) (u, 0))) ∈
      extensionOrderLeftIdeal Φ hΦ hΦs n)

/-- **Group actions on the deformation in the level.** If a group `G` acts on `U(ĝ)` by algebra
automorphisms which fix `ι K`, and for every `g` and `n` the element `g` carries the currents of
some order `m` into the left ideal `J_n`, then it acts on the completion
`A_ℏ = lim_n U(ĝ) / (J_n + ℏⁿ U(ĝ))` by the continuous extensions of these automorphisms. -/
def levelDeformationAutHom :
    G →* (LevelDeformation Φ hΦ hΦs a ≃ₐ[R] LevelDeformation Φ hΦ hΦs a) :=
  ModuleTower.limQuotientsAutHom (exists_forall_mul_mem_supPow_extensionOrderLeftIdeal Φ hΦ hΦs a) ρ
    fun g ↦ ModuleTower.exists_supPow_le_comap_supPow
      (extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs)
      (fun n ↦ (hρ g n).imp fun _ hm ↦ extensionOrderLeftIdeal_le_iff.2 hm)
      (by simp only [map_sub, RingHom.coe_coe, AlgEquiv.coe_toAlgHom, hK, AlgEquiv.commutes])

/-- The action on the deformation extends the action on `U(ĝ)`, along the canonical map
`U(ĝ) → A_ℏ` in the simp normal form `TauCeti.ModuleTower.toLimQuotients`. -/
@[simp]
theorem levelDeformationAutHom_toLimQuotients (g : G) (x : UE) :
    levelDeformationAutHom a ρ hK hρ g (ModuleTower.toLimQuotients _
        (ModuleTower.supPow_antitone (ℏ) (extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs)) x) =
      ModuleTower.toLimQuotients _
        (ModuleTower.supPow_antitone (ℏ) (extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs))
        (ρ g x) :=
  ModuleTower.limQuotientsAutHom_toLimQuotients _ _ _ g x

/-- The action on the deformation extends the action on `U(ĝ)`, along the canonical algebra map
`TauCeti.CurrentAlgebra.toLevelDeformation`. -/
theorem levelDeformationAutHom_toLevelDeformation (g : G) (x : UE) :
    levelDeformationAutHom a ρ hK hρ g (toLevelDeformation Φ hΦ hΦs a x) =
      toLevelDeformation Φ hΦ hΦs a (ρ g x) := by
  simp only [coe_toLevelDeformation, levelDeformationAutHom_toLimQuotients]

variable {a ρ hK hρ} in
/-- **The coordinates of the action on the deformation.** If `g` carries the left ideal
`J_m + ℏᵐ U(ĝ)` into `J_n + ℏⁿ U(ĝ)`, and `b ∈ U(ĝ)` represents the coordinate of `x` of index `m`,
the coordinate of `g x` of index `n` is the class of `g b`. -/
theorem limπ_levelDeformationAutHom {g : G} {x : LevelDeformation Φ hΦ hΦs a} {n m : ℕ}
    (hm : ModuleTower.supPow (fun k : ℕ ↦ extensionOrderLeftIdeal Φ hΦ hΦs k) (ℏ) m ≤
      (ModuleTower.supPow (fun k : ℕ ↦ extensionOrderLeftIdeal Φ hΦ hΦs k) (ℏ) n).comap
        ((ρ g : UE →ₐ[R] UE) : UE →+* UE).toSemilinearMap)
    {b : UE} (hb : ModuleTower.quotientsπ _ (ModuleTower.supPow_antitone (ℏ)
      (extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs)) m b =
        (levelDeformationTower Φ hΦ hΦs a).limπ m x) :
    (levelDeformationTower Φ hΦ hΦs a).limπ n (levelDeformationAutHom a ρ hK hρ g x) =
      ModuleTower.quotientsπ _ (ModuleTower.supPow_antitone (ℏ)
        (extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs)) n (ρ g b) := by
  rw [levelDeformationAutHom, ModuleTower.coe_limQuotientsAutHom]
  exact ModuleTower.limπ_limQuotientsMap _ _ _ _ hm hb

/-- The action fixes the deformation parameter. -/
@[simp]
theorem levelDeformationAutHom_levelParameter (g : G) :
    levelDeformationAutHom a ρ hK hρ g (levelParameter Φ hΦ hΦs a) =
      levelParameter Φ hΦ hΦs a := by
  rw [levelParameter_def, levelDeformationAutHom_toLevelDeformation, map_sub, hK,
    AlgEquiv.commutes]

/-- Each group element acts continuously on the deformation. -/
theorem continuous_levelDeformationAutHom (g : G) :
    Continuous (levelDeformationAutHom a ρ hK hρ g) :=
  ModuleTower.continuous_limQuotientsAutHom _ _ _ g

/-- The inverse of the action of each group element on the deformation is continuous. -/
theorem continuous_levelDeformationAutHom_symm (g : G) :
    Continuous (levelDeformationAutHom a ρ hK hρ g).symm :=
  ModuleTower.continuous_limQuotientsAutHom_symm _ _ _ g

variable {a ρ hK hρ} in
/-- **Uniqueness of the action on the deformation.** A continuous algebra endomorphism of `A_ℏ`
which fixes `ℏ` and agrees with the action of `g` on the image of every current is the action of
`g`. -/
theorem eq_levelDeformationAutHom {g : G}
    {φ : LevelDeformation Φ hΦ hΦs a →ₐ[R] LevelDeformation Φ hΦ hΦs a} (hφ : Continuous φ)
    (hℏ : φ (levelParameter Φ hΦ hΦs a) = levelParameter Φ hΦ hΦs a)
    (h : ∀ u : currentAlgebra R L, φ (toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (u, 0)))) =
      toLevelDeformation Φ hΦ hΦs a (ρ g (ιE (ofProd c (u, 0))))) :
    φ = (levelDeformationAutHom a ρ hK hρ g : _ →ₐ[R] _) := by
  have hφK : φ (toLevelDeformation Φ hΦ hΦs a (ιE (centralElement c))) =
      toLevelDeformation Φ hΦ hΦs a (ιE (centralElement c)) := by
    rw [toLevelDeformation_ι_centralElement, map_add, AlgHom.commutes, hℏ]
  have hU : φ.comp (toLevelDeformation Φ hΦ hΦs a) =
      (toLevelDeformation Φ hΦ hΦs a).comp (ρ g : UE →ₐ[R] UE) := by
    refine UniversalEnvelopingAlgebra.hom_ext R (LieHom.ext fun x ↦ ?_)
    obtain ⟨⟨u, z⟩, rfl⟩ := (ofProd c).surjective x
    simp only [ofProd_eq_add_smul_centralElement _ u z, LieHom.comp_apply, AlgHom.coe_toLieHom,
      AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, map_add, map_smul, h, hφK, hK]
  refine DFunLike.coe_injective ((denseRange_toLevelDeformation Φ hΦ hΦs a).equalizer hφ
    (continuous_levelDeformationAutHom a ρ hK hρ g) (funext fun x ↦ ?_))
  exact (AlgHom.congr_fun hU x).trans (levelDeformationAutHom_toLevelDeformation a ρ hK hρ g x).symm

variable {a ρ hK hρ} in
/-- **The specialization at `ℏ = 0` is equivariant.** Let `φ` be a continuous algebra endomorphism
of `Û_a` which, on the image of `U(ĝ)`, is induced by the action of `g` on `U(ĝ)`; for instance `φ`
is the extension `TauCeti.CurrentAlgebra.completedEnvelopingAutHom` of an induced action on
`U(ĝ) / (ι K - a)`. Then the specialization `A_ℏ → Û_a` intertwines the action of `g` with `φ`. -/
theorem levelSpecialization_levelDeformationAutHom {g : G}
    {φ : CompletedEnveloping Φ hΦ hΦs a →ₐ[R] CompletedEnveloping Φ hΦ hΦs a} (hφ : Continuous φ)
    (h : ∀ x, φ (toCompletedEnveloping Φ hΦ hΦs a (CentralQuotient.mk (centralElement c) a x)) =
      toCompletedEnveloping Φ hΦ hΦs a (CentralQuotient.mk (centralElement c) a (ρ g x)))
    (x : LevelDeformation Φ hΦ hΦs a) :
    levelSpecialization Φ hΦ hΦs a (levelDeformationAutHom a ρ hK hρ g x) =
      φ (levelSpecialization Φ hΦ hΦs a x) := by
  have hs := (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).continuous
  refine congrFun ((denseRange_toLevelDeformation Φ hΦ hΦs a).equalizer
    (hs.comp (continuous_levelDeformationAutHom a ρ hK hρ g)) (hφ.comp hs) (funext fun y ↦ ?_)) x
  simpa only [Function.comp_apply, levelDeformationAutHom_toLevelDeformation,
    levelSpecialization_toLevelDeformation] using (h y).symm

end Action

/-! ### The first-order term of an endomorphism -/

section Free

-- Over a field the two freeness conditions are found by instance search.
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L]
  [∀ n : ℕ, Module.Free R (orderSubmodule R L n)]
  {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}

/-- **The divided difference of an endomorphism of the deformation**: for an algebra endomorphism
`α` of `A_ℏ`, the linear map `x ↦ (α x - x) / ℏ mod ℏ` with values in `Û_a`, defined on the
subalgebra of the `x` in `A_ℏ` whose specialization in `Û_a` is that of `α x`. It is an instance of
`AlgHom.dividedDifference`, whose general lemmas apply. -/
abbrev levelDividedDifference
    (α : LevelDeformation Φ hΦ hΦs a →ₐ[R] LevelDeformation Φ hΦ hΦs a) :
    AlgHom.equalizer ((levelSpecialization Φ hΦ hΦs a).comp α) (levelSpecialization Φ hΦ hΦs a)
      →ₗ[R] CompletedEnveloping Φ hΦ hΦs a :=
  (levelSpecialization Φ hΦ hΦs a).dividedDifference (levelParameter Φ hΦ hΦs a)
    (isLeftRegular_levelParameter Φ hΦ hΦs a)
    (fun _ hx ↦ (levelSpecialization_eq_zero_iff.1 hx).imp fun _ ↦ Eq.symm) α

/-- The divided difference of a continuous endomorphism of the deformation is continuous. -/
theorem continuous_levelDividedDifference
    {α : LevelDeformation Φ hΦ hΦs a →ₐ[R] LevelDeformation Φ hΦ hΦs a} (hα : Continuous α) :
    Continuous (levelDividedDifference α) :=
  AlgHom.continuous_dividedDifference _ _ _ _ (isInducing_levelParameter_mul Φ hΦ hΦs a)
    (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).continuous hα

/-- **Conjugating the divided commutator by an action.** Let a monoid `G` act on `A_ℏ` by
algebra automorphisms `ρ g` which fix `ℏ` and induce automorphisms `ρ' g` of `Û_a`. Let `x` in `A_ℏ`
be a lift of an element of `Û_a` fixed by `G`, and let `δ` be the derivation
`y mod ℏ ↦ [x, y] / ℏ mod ℏ` of `Û_a`. Then
`ρ' g ∘ δ ∘ (ρ' g)⁻¹ = δ + ad (b g)` for the divided differences `b g = (ρ g x - x) / ℏ mod ℏ`, and
these elements satisfy the cocycle law `b (g h) = b g + ρ' g (b h)`. It is an instance of
`TauCeti.derivationLieAlgebra.isInnerCorrection_dividedDifference`. -/
theorem isInnerCorrection_levelDividedDifference {G : Type*} [Monoid G]
    {ρ : G →* (LevelDeformation Φ hΦ hΦs a ≃ₐ[R] LevelDeformation Φ hΦ hΦs a)}
    {ρ' : G →* (CompletedEnveloping Φ hΦ hΦs a ≃ₐ[R] CompletedEnveloping Φ hΦ hΦs a)}
    (hℏ : ∀ g, ρ g (levelParameter Φ hΦ hΦs a) = levelParameter Φ hΦ hΦs a)
    (hρ : ∀ g y, levelSpecialization Φ hΦ hΦs a (ρ g y) =
      ρ' g (levelSpecialization Φ hΦ hΦs a y))
    {x : LevelDeformation Φ hΦ hΦs a}
    (hx : ∀ g, x ∈ AlgHom.equalizer ((levelSpecialization Φ hΦ hΦs a).comp (ρ g).toAlgHom)
      (levelSpecialization Φ hΦ hΦs a))
    {δ : derivationLieAlgebra R (CompletedEnveloping Φ hΦ hΦs a)}
    (hδ : ∀ y, ∃ q, levelParameter Φ hΦ hΦs a * q = x * y - y * x ∧
      (δ : Module.End R _) (levelSpecialization Φ hΦ hΦs a y) =
        levelSpecialization Φ hΦ hΦs a q) :
    derivationLieAlgebra.IsInnerCorrection ((MulSemiringAction.toRingAut
        (CompletedEnveloping Φ hΦ hΦs a ≃ₐ[R] CompletedEnveloping Φ hΦ hΦs a) _).comp ρ') δ
      fun g ↦ levelDividedDifference (ρ g).toAlgHom ⟨x, hx g⟩ :=
  derivationLieAlgebra.isInnerCorrection_dividedDifference
    (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).surjective
    (levelParameter_mem_center Φ hΦ hΦs a) _ _ hℏ hρ hx hδ

end Free

end TauCeti.CurrentAlgebra
