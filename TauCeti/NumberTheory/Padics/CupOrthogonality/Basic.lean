/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.LinearFrobenius
public import TauCeti.RepresentationTheory.PeriodRing.Cocycle.Basic
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import Mathlib.RingTheory.Length
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import TauCeti.RepresentationTheory.PeriodRing.Cocycle.Comparison
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist

/-!
# Classes of Galois lattices, pairings and cup-orthogonal cocycles

Let `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])`, and let `O` be a `ℤ_[p]`-algebra. A Galois lattice
(`TauCeti.GaloisLattice`) is a finite free `O`-module with an `O`-linear action of `Γ`. Through
`j` the group `Γ` acts on `B_max` (`TauCeti.GaloisRep.BMax`), which gives the crystalline cocycles
(`Representation.periodCocycles`), the potentially crystalline lattices and the polynomials
killing an inertia element (`TauCeti.GaloisRep.IsPotentiallyMaxAdmissible`,
`TauCeti.GaloisRep.IsKilledBy`).

These are the cochain-level forms of the objects of Bloch–Kato theory (Bloch and Kato,
*L-functions and Tamagawa numbers of motives*, 1990). When `j` is an open embedding, the
crystalline cocycles of `L` represent the classes of `H¹_f(Γ, L)`. For a pairing `P` of `Y`
and `L` modulo `p ^ m`, `P.IsCupCoboundary a c` says that the cup product of the classes of `a`
and `c` through the form of `P` has zero image in `H²(Γ, (PadicAlgCl p)ˣ)`; for `j` an open
embedding this is equivalent, by Hilbert 90, to its vanishing in `H²(Γ, μ_{p^m})`. `cupOrthogonal`,
`dualDefect` and `HasCupExponent` measure how far `H¹_f(Γ, L)` is from being orthogonal under
these cup products to the `H¹_f(Γ, Y)` of the lattices `Y` of a class.

## Main definitions

* `TauCeti.GaloisLattice.tateDual`, `TauCeti.GaloisLattice.tensor`: `Hom_O(L, O(1))` and `Y ⊗_O L`.
* `TauCeti.GaloisLattice.crysCocycles`: the crystalline cocycles of a lattice, an `O`-submodule.
* `TauCeti.GaloisLattice.InClass`: the class of lattices given by admissibility along a filter,
  allowed Hodge–Tate jumps and polynomials that kill inertia elements.
* `TauCeti.GaloisRep.cyclotomicRep`: `O(1)`, the action of `Γ` on `O` by the cyclotomic character.
* `TauCeti.GaloisLattice.Pairing`: an `O(1)`-valued form on `Y ⊗ L`, equivariant modulo `p ^ m`,
  with a `ℤ_[p]`-linear form on `O`.
* `TauCeti.GaloisLattice.cupOrthogonal`: the functions `Γ → L` whose cup products with the
  crystalline cocycles of the lattices of a class are coboundaries.
* `TauCeti.GaloisLattice.dualDefect`: the length of the crystalline cocycles of `L` modulo those in
  `cupOrthogonal`.
* `TauCeti.GaloisLattice.HasCupExponent`: `p ^ e` carries the crystalline cocycles of `L` into
  `cupOrthogonal`.

## Main results

* `TauCeti.GaloisLattice.InClass.of_cyclotomicCharacter_zpow`: for `j` with open image and `O`
  integral over `ℤ_[p]`, if almost all `g` for `(𝓝 1).comap j ⊔ F` act on `L` by the `c`-th power
  of the cyclotomic character, then `L` lies in the class for `F` with jump `-c` and no killing
  condition.
* `TauCeti.GaloisLattice.Pairing.exists_crysCocycle`: when `O` has no `p`-torsion, the coboundary of
  the form of a pairing is `p ^ m` times a crystalline cocycle.
* `TauCeti.GaloisLattice.Pairing.isCupCoboundary_iff`: the cup product cochain is the coboundary of
  a locally constant `Γ → (PadicAlgCl p)ˣ`.
* `TauCeti.GaloisLattice.hasCupExponent_zero_iff`: cup exponent `0` means dual defect `0`.

## Provenance

Adapted from `New.Lift.GalLattice`, `New.Lift.InClass`, `New.Lift.Pairing`,
`New.Lift.Pairing.modPairing`, `New.Lift.Pairing.IsCupCoboundary`, `New.Lift.cupOrthogonal`,
`New.Lift.dualDefect` and `New.Lift.HasCupExponent` in
`src/Lib/ClassField/LocalDuality/CrystallineDuality.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.
-/

public section

open TensorProduct Filter Module
open scoped Topology TauCeti.Perfectoid.ACris

namespace TauCeti

universe u

/-- A Galois lattice over `O`: a finite free `O`-module, with a compatible `ℤ_[p]`-module
structure, and an `O`-linear representation of `Γ` on it. -/
structure GaloisLattice (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [Algebra ℤ_[p] O]
    (Γ : Type*) [Monoid Γ] where
  /-- The underlying module. -/
  Carrier : Type u
  /-- The underlying module is an abelian group. -/
  [addCommGroup : AddCommGroup Carrier]
  /-- The underlying module is an `O`-module. -/
  [moduleO : Module O Carrier]
  /-- The underlying module is a `ℤ_[p]`-module. -/
  [moduleZp : Module ℤ_[p] Carrier]
  /-- The two module structures are compatible. -/
  [isScalarTower : IsScalarTower ℤ_[p] O Carrier]
  /-- The underlying module is free over `O`. -/
  [free : Module.Free O Carrier]
  /-- The underlying module is finite over `O`. -/
  [finite : Module.Finite O Carrier]
  /-- The `O`-linear action of `Γ`. -/
  ρ : Representation O Γ Carrier

namespace GaloisRep

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O] {Γ : Type*} [Group Γ]

/-- The cyclotomic character `χ ∘ j` of `Γ`. -/
noncomputable def cyclotomicCharacterComp (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) :
    Γ →* ℤ_[p]ˣ :=
  (padicAlgClContinuousCyclotomicCharacter p ℚ_[p]).toMonoidHom.comp j

/-- The cyclotomic character of `Γ` at `γ` is that of `j γ`. -/
theorem cyclotomicCharacterComp_apply (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (γ : Γ) :
    cyclotomicCharacterComp j γ =
      _root_.cyclotomicCharacter (PadicAlgCl p) p (j γ).toRingEquiv := by
  rw [cyclotomicCharacterComp, MonoidHom.comp_apply]
  -- the monoid hom underlying a continuous monoid hom has the same values
  exact padicAlgClContinuousCyclotomicCharacter_apply (p := p) (K := ℚ_[p]) (j γ)

variable (O) in
/-- `O(1)`: the action of `Γ` on `O` by the cyclotomic character. -/
noncomputable def cyclotomicRep (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) :
    Representation O Γ O :=
  Representation.ofLinearCharacter
    ((Units.map (algebraMap ℤ_[p] O).toMonoidHom).comp (cyclotomicCharacterComp j))

/-- `γ` acts on `O(1)` by multiplication by `χ(j γ)`. -/
theorem cyclotomicRep_apply (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (γ : Γ) (x : O) :
    GaloisRep.cyclotomicRep O j γ x = (cyclotomicCharacterComp j γ : ℤ_[p]) • x := by
  rw [cyclotomicRep, Representation.ofLinearCharacter_apply, Algebra.smul_def, MonoidHom.comp_apply,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

end GaloisRep

namespace GaloisLattice

attribute [instance] addCommGroup moduleO moduleZp isScalarTower free finite

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [Algebra ℤ_[p] O] {Γ : Type*} [Group Γ]

instance : CoeSort (GaloisLattice p O Γ) (Type u) := ⟨Carrier⟩

variable (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (Y L : GaloisLattice p O Γ)

/-- The twisted dual `L^∨(1) = Hom_O(L, O(1))` of a lattice `L`. -/
noncomputable abbrev tateDual : GaloisLattice p O Γ :=
  ⟨L.Carrier →ₗ[O] O, L.ρ.linHom (GaloisRep.cyclotomicRep O j)⟩

/-- The tensor product `Y ⊗_O L` of two lattices, with the diagonal action of `Γ`. -/
noncomputable abbrev tensor : GaloisLattice p O Γ :=
  ⟨Y.Carrier ⊗[O] L.Carrier, Y.ρ.tprod L.ρ⟩

section Classes

open GaloisRep


/-- The crystalline cocycles of a lattice `L`: the cocycles `c : Γ → L` with `1 ⊗ c γ = γ y - y` in
`B_max ⊗ L` for one `y` and all `γ`, where `Γ` acts on `B_max` through `j`
(`Representation.periodCocycles`). They form an `O`-submodule. The cocycle identity is part of
the definition: it follows from the period condition when `L` is torsion free over `ℤ_[p]`, but
`B_max ⊗ L` does not see `p`-power torsion. -/
noncomputable def crysCocycles : Submodule O (Γ → L) :=
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  { carrier := {c | c ∈ (L.ρ.restrictScalars ℤ_[p]).periodCocycles (BMax p) ∧
      ∀ g h, c (g * h) = c g + L.ρ g (c h)}
    add_mem' := fun hc hd ↦ ⟨add_mem hc.1 hd.1, fun g h ↦ by
      rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, hc.2, hd.2, map_add]
      abel⟩
    zero_mem' := ⟨zero_mem _, fun g h ↦ by
      rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, map_zero, add_zero]⟩
    smul_mem' := fun o c hc ↦ ⟨Representation.smul_mem_periodCocycles _ hc.1 o fun g v ↦ by
      rw [Representation.restrictScalars_apply, Representation.restrictScalars_apply]
      exact map_smul (L.ρ g) o v, fun g h ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hc.2, map_smul, smul_add]⟩ }

/-- Membership in the crystalline cocycles. -/
theorem mem_crysCocycles_iff {c : Γ → L} :
    let := bMaxAction j
    have := smulCommClass_bMaxAction j
    c ∈ crysCocycles j L ↔ c ∈ (L.ρ.restrictScalars ℤ_[p]).periodCocycles (BMax p) ∧
      ∀ g h, c (g * h) = c g + L.ρ g (c h) := by
  unfold crysCocycles
  -- membership in a submodule given by a carrier set is membership in that set
  exact Iff.rfl

variable {j L} in
/-- The cocycle identity of a crystalline cocycle. -/
theorem map_mul_of_mem_crysCocycles {c : Γ → L} (hc : c ∈ crysCocycles j L) (g h : Γ) :
    c (g * h) = c g + L.ρ g (c h) :=
  ((mem_crysCocycles_iff j L).1 hc).2 g h

/-- The class of lattices given by a filter `F` on `Γ`, a relation `K` between elements of `Γ` and
polynomials over `O`, and finite sets `U g` of integers for the ring maps `g : O → ℂ_[p]`. A
lattice `Y` lies in the class if its periods fixed by almost all `γ` for `(𝓝 1).comap j ⊔ F` span
`B_max ⊗ Y`, if every Hodge–Tate jump of `Y` at a ring map `g` extending the inclusion
`ℤ_[p] → ℂ_[p]` lies in `U g`, and if `Q` kills `s` on `Y` (`TauCeti.GaloisRep.IsKilledBy`)
whenever `K s Q` holds and `j s` lies in inertia. For `K = ⊥` the last condition is empty. -/
def InClass (F : Filter Γ) (K : Γ → Polynomial O → Prop)
    (U : (O →+* ℂ_[p]) → Finset ℤ) : Prop :=
  (let := bMaxAction j
    have := smulCommClass_bMaxAction j
    Function.Surjective ((Y.ρ.restrictScalars ℤ_[p]).periodComparisonFilter (BMax p) ℤ_[p]
      ((𝓝 1).comap j ⊔ F))) ∧
    (∀ (g : O →+* ℂ_[p]), (∀ a : ℤ_[p], g (algebraMap ℤ_[p] O a) = algebraMap ℚ_[p] ℂ_[p] a) →
      ∀ u : ℤ, PadicComplex.hodgeTateJump j Y.ρ g u ≠ 0 → u ∈ U g) ∧
    ∀ (s : Γ) (Q : Polynomial O), K s Q →
      j s ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →
      IsKilledBy j (Y.ρ.restrictScalars ℤ_[p]) s 0 Q

variable {j Y} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
  {U : (O →+* ℂ_[p]) → Finset ℤ}

/-- A lattice lies in the class if its periods span along `(𝓝 1).comap j ⊔ F`, its jumps lie in
`U` and the polynomials of `K` kill it. -/
theorem InClass.mk
    (h_span : let := bMaxAction j
      have := smulCommClass_bMaxAction j
      Function.Surjective ((Y.ρ.restrictScalars ℤ_[p]).periodComparisonFilter (BMax p) ℤ_[p]
        ((𝓝 1).comap j ⊔ F)))
    (h_jump : ∀ (g : O →+* ℂ_[p]), (∀ a : ℤ_[p], g (algebraMap ℤ_[p] O a) =
      algebraMap ℚ_[p] ℂ_[p] a) → ∀ u : ℤ, PadicComplex.hodgeTateJump j Y.ρ g u ≠ 0 → u ∈ U g)
    (h_killed : ∀ (s : Γ) (Q : Polynomial O), K s Q →
      j s ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →
      IsKilledBy j (Y.ρ.restrictScalars ℤ_[p]) s 0 Q) :
    InClass j Y F K U :=
  ⟨h_span, h_jump, h_killed⟩

/-- The periods of a lattice in the class fixed by almost all `γ` for `(𝓝 1).comap j ⊔ F` span. -/
theorem InClass.periodComparisonFilter_surjective (h : InClass j Y F K U) :
    let := bMaxAction j
    have := smulCommClass_bMaxAction j
    Function.Surjective ((Y.ρ.restrictScalars ℤ_[p]).periodComparisonFilter (BMax p) ℤ_[p]
      ((𝓝 1).comap j ⊔ F)) :=
  h.1

/-- The jumps of a lattice in the class at a ring map `g` extending `ℤ_[p] → ℂ_[p]` lie in
`U g`. -/
theorem InClass.mem_of_hodgeTateJump_ne_zero (h : InClass j Y F K U)
    ⦃g : O →+* ℂ_[p]⦄ (hg : ∀ a : ℤ_[p], g (algebraMap ℤ_[p] O a) = algebraMap ℚ_[p] ℂ_[p] a)
    ⦃u : ℤ⦄ (hu : PadicComplex.hodgeTateJump j Y.ρ g u ≠ 0) : u ∈ U g :=
  h.2.1 g hg u hu

/-- If `K s Q` holds and `j s` lies in inertia, then `Q` kills `s` on a lattice in the class. -/
theorem InClass.isKilledBy (h : InClass j Y F K U) ⦃s : Γ⦄ ⦃Q : Polynomial O⦄ (hK : K s Q)
    (hs : j s ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) :
    IsKilledBy j (Y.ρ.restrictScalars ℤ_[p]) s 0 Q :=
  h.2.2 s Q hK hs

/-- The classes are antitone in the filter and in the killing relation, and monotone in the
sets of jumps. -/
theorem InClass.mono {F' : Filter Γ} {K' : Γ → Polynomial O → Prop}
    {U' : (O →+* ℂ_[p]) → Finset ℤ} (h : InClass j Y F K U) (hF : F' ≤ F)
    (hK : ∀ s Q, K' s Q → K s Q) (hU : ∀ g, U g ⊆ U' g) : InClass j Y F' K' U' := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  exact ⟨(Y.ρ.restrictScalars ℤ_[p]).periodComparisonFilter_surjective_of_le
    (sup_le_sup_left hF _) h.periodComparisonFilter_surjective,
    fun g hg u hu ↦ hU g (h.mem_of_hodgeTateJump_ne_zero hg hu),
    fun s Q hKQ hs ↦ h.isKilledBy (hK s Q hKQ) hs⟩

/-- A lattice in the class is potentially `B_max`-admissible. -/
theorem InClass.isPotentiallyMaxAdmissible (h : InClass j Y F K U) :
    IsPotentiallyMaxAdmissible j (Y.ρ.restrictScalars ℤ_[p]) := by
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  exact (isPotentiallyMaxAdmissible_iff_periodComparisonFilter_surjective j _).2
    ((Y.ρ.restrictScalars ℤ_[p]).periodComparisonFilter_surjective_of_le le_sup_left
      h.periodComparisonFilter_surjective)

/-- Let the image of `j` be open and `O` be integral over `ℤ_[p]`. If almost all `g` for
`(𝓝 1).comap j ⊔ F` act on `L` by `χ(j g) ^ c`, then `L` lies in `InClass j L F ⊥ U` for `U` the
constant `{-c}`. -/
theorem InClass.of_cyclotomicCharacter_zpow [Algebra.IsIntegral ℤ_[p] O]
    (hj : Set.range j ∈ 𝓝 1) (F : Filter Γ) (c : ℤ)
    (h_action : ∀ᶠ g in (𝓝 1).comap j ⊔ F, ∀ x : L,
      L.ρ g x = ((GaloisRep.cyclotomicCharacterComp j g ^ c : ℤ_[p]ˣ) : ℤ_[p]) • x) :
    InClass j L F ⊥ (fun _ ↦ {-c}) := by
  refine ⟨?_, fun γ hγ u hu ↦ ?_, fun _ _ hK _ ↦ hK.elim⟩
  · exact (Perfectoid.maxAdmissibleAlong_iff_periodComparisonFilter_surjective _ _ j).1
      (PadicComplexInt.maxAdmissibleAlong_of_cyclotomicCharacter_zpow
        (isPrimitiveRootSystem_periodRootSystem p) j (h_action.mono fun g hg x ↦ by
          rw [Representation.restrictScalars_apply, hg x,
            GaloisRep.cyclotomicCharacterComp_apply]))
  · have : Nontrivial O := γ.domain_nontrivial
    -- the values of `γ` are integral over `ℚ_[p]`, hence fixed near `1`
    have hfix (r : O) : ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r := by
      obtain ⟨P, hPm, hP⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p]) r
      have hcomp : (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]) =
          γ.comp (algebraMap ℤ_[p] O) := RingHom.ext fun a ↦ (hγ a).symm
      have hint : IsIntegral ℚ_[p] (γ r) := ⟨P.map (algebraMap ℤ_[p] ℚ_[p]), hPm.map _, by
        rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hP, map_zero]⟩
      exact (PadicComplex.mem_range_coe_iff_eventually_smul_eq.mp
        (PadicComplex.mem_range_coe_of_isIntegral hint)).comap j
    have hJ := PadicComplex.hasHodgeTateJumps_of_cyclotomic hj hfix
      (fun g ↦ algebraMap ℤ_[p] O ((GaloisRep.cyclotomicCharacterComp j g ^ c : ℤ_[p]ˣ) : ℤ_[p]))
      c (Eventually.of_forall fun g ↦ by
        rw [hγ, PadicComplex.twist_def, GaloisRep.cyclotomicCharacterComp_apply])
      (fun x ↦ (h_action.filter_mono le_sup_left).mono fun g hg ↦ by
        rw [hg x]
        exact (algebraMap_smul O _ x).symm)
    rw [PadicComplex.hasHodgeTateJumps_iff] at hJ
    rw [hJ u, Multiset.count_ne_zero] at hu
    exact Finset.mem_singleton.mpr (Multiset.eq_of_mem_replicate hu)

variable (j Y) in
/-- A pairing of `Y` and `L` modulo `p ^ m`: an `O`-linear form `ψ : Y ⊗ L → O(1)` whose reduction
modulo `p ^ m` is `Γ`-equivariant, together with a `ℤ_[p]`-linear form `f : O → ℤ_[p]`. -/
@[ext]
structure Pairing where
  /-- The exponent `m` of the modulus `p ^ m`. -/
  exponent : ℕ
  /-- The form `ψ : Y ⊗ L → O(1)`. -/
  integralForm : (tateDual j (tensor Y L)).Carrier
  /-- A `ℤ_[p]`-linear form `f : O → ℤ_[p]`. -/
  toZp : Module.Dual ℤ_[p] O
  /-- `ψ` is equivariant modulo `p ^ m`: its coboundary is divisible by `p ^ m`. -/
  exists_pow_smul_eq (γ : Γ) : ∃ φ, p ^ exponent • φ =
    (tateDual j (tensor Y L)).ρ γ integralForm - integralForm

variable {L} (P : Pairing j Y L)

/-- The pairing `(y, l) ↦ f (ψ (y ⊗ l))` modulo `p ^ m`. -/
noncomputable def Pairing.modPairing (y : Y) (l : L) : ZMod (p ^ P.exponent) :=
  PadicInt.toZModPow P.exponent (P.toZp (P.integralForm (y ⊗ₜ l)))

theorem Pairing.modPairing_def (y : Y) (l : L) :
    P.modPairing y l = PadicInt.toZModPow P.exponent (P.toZp (P.integralForm (y ⊗ₜ l))) :=
  -- by definition
  (rfl)

/-- `P.modPairing` is additive in the second argument. -/
theorem Pairing.modPairing_add_right (y : Y) (l l' : L) :
    P.modPairing y (l + l') = P.modPairing y l + P.modPairing y l' := by
  simp [Pairing.modPairing, tmul_add]

/-- `P.modPairing` vanishes at `0` in the second argument. -/
@[simp]
theorem Pairing.modPairing_zero_right (y : Y) : P.modPairing y 0 = 0 := by
  simp [Pairing.modPairing]

/-- A scalar of `O` moves from the second argument of `P.modPairing` to the first. -/
theorem Pairing.modPairing_smul_right (o : O) (y : Y) (l : L) :
    P.modPairing y (o • l) = P.modPairing (o • y) l := by
  rw [Pairing.modPairing, Pairing.modPairing, smul_tmul]

/-- `P.modPairing` is additive in the first argument. -/
theorem Pairing.modPairing_add_left (y y' : Y) (l : L) :
    P.modPairing (y + y') l = P.modPairing y l + P.modPairing y' l := by
  simp [Pairing.modPairing, add_tmul]

/-- `P.modPairing` is `ℤ_[p]`-linear in the first argument, through `ℤ_[p] → ℤ/p^m`. -/
theorem Pairing.modPairing_padicInt_smul_left (c : ℤ_[p]) (y : Y) (l : L) :
    P.modPairing (c • y) l = PadicInt.toZModPow P.exponent c * P.modPairing y l := by
  rw [Pairing.modPairing, Pairing.modPairing, ← algebraMap_smul O c y, ← smul_tmul', map_smul,
    algebraMap_smul, map_smul, smul_eq_mul, map_mul]

/-- `P.modPairing` is `ℤ_[p]`-linear in the second argument, through `ℤ_[p] → ℤ/p^m`. -/
theorem Pairing.modPairing_padicInt_smul_right (c : ℤ_[p]) (y : Y) (l : L) :
    P.modPairing y (c • l) = PadicInt.toZModPow P.exponent c * P.modPairing y l := by
  rw [← algebraMap_smul O c l, P.modPairing_smul_right, algebraMap_smul,
    P.modPairing_padicInt_smul_left]

/-- `P.modPairing` is equivariant for the cyclotomic twist: `ψ` is invariant modulo `p ^ m`. -/
theorem Pairing.modPairing_ρ (γ : Γ) (y : Y) (l : L) :
    P.modPairing (Y.ρ γ y) (L.ρ γ l) =
      PadicInt.toZModPow P.exponent (GaloisRep.cyclotomicCharacterComp j γ : ℤ_[p]) *
        P.modPairing y l := by
  obtain ⟨φ, hφ⟩ := P.exists_pow_smul_eq γ
  have h := LinearMap.congr_fun hφ (Y.ρ γ y ⊗ₜ L.ρ γ l)
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Representation.linHom_apply,
    Representation.tprod_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    Representation.inv_self_apply, GaloisRep.cyclotomicRep_apply] at h
  have h' := congrArg (fun x ↦ PadicInt.toZModPow P.exponent (P.toZp x)) h
  simp only [map_nsmul, map_sub, map_smul, smul_eq_mul, map_mul] at h'
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, eq_comm, sub_eq_zero] at h'
  rw [Pairing.modPairing, Pairing.modPairing]
  exact h'.symm



/-- When `O` has no `p`-torsion, the coboundary of the form `ψ` of a pairing is `p ^ m` times a
crystalline cocycle of `(Y ⊗ L)^∨(1)`. -/
theorem Pairing.exists_crysCocycle [Module.IsTorsionFree ℤ_[p] O] :
    ∃ c ∈ crysCocycles j (tateDual j (tensor Y L)), ∀ γ, p ^ P.exponent • c γ =
      (tateDual j (tensor Y L)).ρ γ P.integralForm - P.integralForm := by
  choose c hc using P.exists_pow_smul_eq
  have hp : ((p ^ P.exponent : ℕ) : ℤ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  -- `p ^ m` is injective on `Hom_O(Y ⊗ L, O)`, as `O` has no `p`-torsion
  have hinj (f : (tateDual j (tensor Y L)).Carrier) (hf : p ^ P.exponent • f = 0) : f = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    have hx := LinearMap.congr_fun hf x
    rw [LinearMap.smul_apply, LinearMap.zero_apply, ← Nat.cast_smul_eq_nsmul ℤ_[p]] at hx
    exact (smul_eq_zero.mp hx).resolve_left hp
  refine ⟨c, (mem_crysCocycles_iff j _).mpr ⟨?_, fun g h ↦ ?_⟩, hc⟩
  · let := bMaxAction j
    have := smulCommClass_bMaxAction j
    -- `p` is a unit of `B_max`, which is a `ℚ_[p]`-algebra
    have hunit : IsUnit (algebraMap ℤ_[p] (BMax p) ((p ^ P.exponent : ℕ) : ℤ_[p])) := by
      rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BMax p)]
      exact (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr hp)).map _
    refine Representation.mem_periodCocycles_of_smul_eq_coboundary _ hunit
      (v := P.integralForm) (funext fun γ ↦ ?_)
    rw [Pi.smul_apply, Representation.coboundary_apply, Representation.restrictScalars_apply,
      Nat.cast_smul_eq_nsmul, hc γ]
  · rw [← sub_eq_zero]
    refine hinj _ ?_
    rw [smul_sub, smul_add, ← map_nsmul ((tateDual j (tensor Y L)).ρ g), hc, hc, hc, map_mul,
      mul_apply_eq_comp, map_sub]
    abel

/-- The cup product cochain `(g, h) ↦ b(a(g), g c(h))` of `a : Γ → Y` and `c : Γ → L` under
`b = P.modPairing`, with values in `(PadicAlgCl p)ˣ` through `PadicAlgCl.zmodPowToUnits`. -/
noncomputable def Pairing.cupCochain (a : Γ → Y) (c : Γ → L) : Γ × Γ → Additive (PadicAlgCl p)ˣ :=
  fun q ↦ PadicAlgCl.zmodPowToUnits p P.exponent (P.modPairing (a q.1) (L.ρ q.1 (c q.2)))

theorem Pairing.cupCochain_apply (a : Γ → Y) (c : Γ → L) (g h : Γ) :
    P.cupCochain a c (g, h) =
      PadicAlgCl.zmodPowToUnits p P.exponent (P.modPairing (a g) (L.ρ g (c h))) :=
  -- by definition
  (rfl)

/-- The cup product cochain is additive in the second argument. -/
theorem Pairing.cupCochain_add_right (a : Γ → Y) (c d : Γ → L) :
    P.cupCochain a (c + d) = P.cupCochain a c + P.cupCochain a d := by
  funext q
  simp [Pairing.cupCochain, P.modPairing_add_right]

/-- The cup product cochain is additive in the first argument. -/
theorem Pairing.cupCochain_add_left (a b : Γ → Y) (c : Γ → L) :
    P.cupCochain (a + b) c = P.cupCochain a c + P.cupCochain b c := by
  funext q
  simp [Pairing.cupCochain, P.modPairing_add_left]

/-- The cup product cochain vanishes for `a = 0`. -/
@[simp]
theorem Pairing.cupCochain_zero_left (c : Γ → L) : P.cupCochain 0 c = 0 := by
  funext q
  simp [Pairing.cupCochain, Pairing.modPairing]

/-- The cup product cochain vanishes for `c = 0`. -/
@[simp]
theorem Pairing.cupCochain_zero_right (a : Γ → Y) : P.cupCochain a 0 = 0 := by
  funext q
  simp [Pairing.cupCochain]

/-- A scalar of `O` moves from the second argument of the cup product cochain to the first. -/
theorem Pairing.cupCochain_smul_right (o : O) (a : Γ → Y) (c : Γ → L) :
    P.cupCochain a (o • c) = P.cupCochain (o • a) c := by
  funext q
  simp only [Pairing.cupCochain, Pi.smul_apply, map_smul, P.modPairing_smul_right]

variable [TopologicalSpace Γ]

/-- The cup product cochain `P.cupCochain a c` is the coboundary of a continuous cochain
`Γ → (PadicAlgCl p)ˣ`. Here `Γ` acts on `(PadicAlgCl p)ˣ` through `j`, and `(PadicAlgCl p)ˣ`
carries the discrete topology; see `Pairing.isCupCoboundary_iff`. -/
def Pairing.IsCupCoboundary (a : Γ → Y) (c : Γ → L) : Prop :=
  let := MulSemiringAction.compHom (PadicAlgCl p) j
  let : MulDistribMulAction Γ (PadicAlgCl p)ˣ := Units.mulDistribMulActionRight
  let : TopologicalSpace (Additive (PadicAlgCl p)ˣ) := ⊥
  have : DiscreteTopology (Additive (PadicAlgCl p)ˣ) := ⟨rfl⟩
  P.cupCochain a c ∈ ContCohomology.B2 Γ (Additive (PadicAlgCl p)ˣ)

/-- `P.IsCupCoboundary a c` holds when the cup product cochain is the coboundary
`(g, h) ↦ j(g)(b(h)) / b(g h) * b(g)` of a locally constant `b : Γ → (PadicAlgCl p)ˣ`. -/
theorem Pairing.isCupCoboundary_iff (a : Γ → Y) (c : Γ → L) :
    P.IsCupCoboundary a c ↔ ∃ b : Γ → (PadicAlgCl p)ˣ, IsLocallyConstant b ∧
      ∀ g h, Units.map (j g).toRingEquiv.toMonoidHom (b h) / b (g * h) * b g =
        (P.cupCochain a c (g, h)).toMul := by
  let := MulSemiringAction.compHom (PadicAlgCl p) j
  let : MulDistribMulAction Γ (PadicAlgCl p)ˣ := Units.mulDistribMulActionRight
  let : TopologicalSpace (Additive (PadicAlgCl p)ˣ) := ⊥
  have : DiscreteTopology (Additive (PadicAlgCl p)ˣ) := ⟨rfl⟩
  -- `Γ` acts on `Additive (PadicAlgCl p)ˣ` through `j`, by definition of the actions above
  have hsmul (g : Γ) (u : (PadicAlgCl p)ˣ) :
      (g • Additive.ofMul u).toMul = Units.map (j g).toRingEquiv.toMonoidHom u :=
    Units.ext (rfl)
  have key (b : Γ → (PadicAlgCl p)ˣ) (g h : Γ) :
      (g • Additive.ofMul (b h) - Additive.ofMul (b (g * h)) + Additive.ofMul (b g)).toMul =
        Units.map (j g).toRingEquiv.toMonoidHom (b h) / b (g * h) * b g := by
    rw [toMul_add, toMul_sub, hsmul, toMul_ofMul, toMul_ofMul]
  unfold Pairing.IsCupCoboundary
  rw [ContCohomology.mem_B2_iff']
  constructor
  · rintro ⟨b, hb, hbd⟩
    refine ⟨fun g ↦ (b g).toMul, (IsLocallyConstant.iff_continuous b).2 hb |>.comp _,
      fun g h ↦ ?_⟩
    rw [← hbd g h]
    -- `Additive.ofMul ∘ Additive.toMul` is the identity
    exact (key _ g h).symm
  · rintro ⟨b, hb, hbd⟩
    refine ⟨fun g ↦ Additive.ofMul (b g), (hb.comp _).continuous, fun g h ↦ ?_⟩
    refine Additive.toMul.injective ?_
    rw [key, hbd g h]

variable (j) in
/-- The annihilator of a class `𝒬` of lattices under cup products: the `O`-module of functions
`c : Γ → L`, not assumed to be cocycles, such that for every lattice `Y` in `𝒬`, every pairing
`P` of `Y` and `L` and every crystalline cocycle `a` of `Y`, the cup product of `a` and `c` under
`P` is a coboundary. -/
def cupOrthogonal (𝒬 : GaloisLattice p O Γ → Prop) (L : GaloisLattice p O Γ) :
    Submodule O (Γ → L) where
  carrier := {c | ∀ (Y : GaloisLattice p O Γ) (P : Pairing j Y L), 𝒬 Y →
    ∀ a ∈ crysCocycles j Y, P.IsCupCoboundary a c}
  add_mem' {c d} hc hd Y P hY a ha := by
    have h₁ := hc Y P hY a ha
    have h₂ := hd Y P hY a ha
    unfold Pairing.IsCupCoboundary at *
    rw [P.cupCochain_add_right]
    exact add_mem h₁ h₂
  zero_mem' Y P _ a _ := by
    unfold Pairing.IsCupCoboundary
    rw [P.cupCochain_zero_right]
    exact zero_mem _
  smul_mem' o c hc Y P hY a ha := by
    -- the scalar moves to `a`, and `o • a` is again a crystalline cocycle
    have h := hc Y P hY (o • a) (Submodule.smul_mem _ o ha)
    unfold Pairing.IsCupCoboundary at *
    rw [P.cupCochain_smul_right]
    exact h

/-- Membership in `cupOrthogonal j 𝒬 L`. -/
theorem mem_cupOrthogonal_iff {𝒬 : GaloisLattice p O Γ → Prop} {c : Γ → L} :
    c ∈ cupOrthogonal j 𝒬 L ↔ ∀ (Y : GaloisLattice p O Γ) (P : Pairing j Y L), 𝒬 Y →
      ∀ a ∈ crysCocycles j Y, P.IsCupCoboundary a c :=
  -- membership in a submodule given by a carrier set is membership in that set
  Iff.rfl

variable (j) in
/-- The dual defect of `L` for `𝒬`: the length over `O` of the crystalline cocycles of `L` modulo
those orthogonal to `𝒬` under cup products. It is `0` exactly when all of them are orthogonal. -/
noncomputable def dualDefect (𝒬 : GaloisLattice p O Γ → Prop) (L : GaloisLattice p O Γ) : ℕ∞ :=
  Module.length O
    (crysCocycles j L ⧸ (cupOrthogonal j 𝒬 L).comap (crysCocycles j L).subtype)

/-- The defect is the length over `O` of the crystalline cocycles modulo `cupOrthogonal`. -/
theorem dualDefect_def (𝒬 : GaloisLattice p O Γ → Prop) (L : GaloisLattice p O Γ) :
    dualDefect j 𝒬 L = Module.length O
      (crysCocycles j L ⧸ (cupOrthogonal j 𝒬 L).comap (crysCocycles j L).subtype) := by
  rw [dualDefect]

/-- The defect vanishes exactly when every crystalline cocycle of `L` is orthogonal to `𝒬`. -/
theorem dualDefect_eq_zero_iff {𝒬 : GaloisLattice p O Γ → Prop} {L : GaloisLattice p O Γ} :
    dualDefect j 𝒬 L = 0 ↔ crysCocycles j L ≤ cupOrthogonal j 𝒬 L := by
  rw [dualDefect, Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff,
    Submodule.comap_subtype_eq_top]

variable (j) in
/-- The power `p ^ e` carries every crystalline cocycle of `L` into `cupOrthogonal j 𝒬 L`. -/
def HasCupExponent (𝒬 : GaloisLattice p O Γ → Prop) (L : GaloisLattice p O Γ) (e : ℕ) : Prop :=
  ∀ x ∈ crysCocycles j L, (p : O) ^ e • x ∈ cupOrthogonal j 𝒬 L

/-- `HasCupExponent j 𝒬 L e` holds when `p ^ e` carries every crystalline cocycle of `L` into
`cupOrthogonal j 𝒬 L`. -/
theorem hasCupExponent_iff {𝒬 : GaloisLattice p O Γ → Prop} {L : GaloisLattice p O Γ} {e : ℕ} :
    HasCupExponent j 𝒬 L e ↔ ∀ x ∈ crysCocycles j L, (p : O) ^ e • x ∈ cupOrthogonal j 𝒬 L := by
  rw [HasCupExponent]

/-- Cup exponent `0` means dual defect `0`: then every crystalline cocycle of `L` is
cup-orthogonal to `𝒬`. -/
theorem hasCupExponent_zero_iff {𝒬 : GaloisLattice p O Γ → Prop} {L : GaloisLattice p O Γ} :
    HasCupExponent j 𝒬 L 0 ↔ dualDefect j 𝒬 L = 0 := by
  rw [hasCupExponent_iff, dualDefect_eq_zero_iff]
  simp only [pow_zero, one_smul]
  exact ⟨fun h x hx ↦ h x hx, fun h x hx ↦ h hx⟩

/-- A larger power of `p` also carries the crystalline cocycles into `cupOrthogonal`. -/
theorem HasCupExponent.mono {𝒬 : GaloisLattice p O Γ → Prop} {L : GaloisLattice p O Γ}
    {e e' : ℕ} (h : HasCupExponent j 𝒬 L e) (h_le : e ≤ e') : HasCupExponent j 𝒬 L e' := by
  intro x hx
  rw [← Nat.sub_add_cancel h_le, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ (h x hx)

end Classes

end GaloisLattice

end TauCeti
